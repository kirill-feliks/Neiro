#/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Curator AI Pro v3 — персональный отбор фото, профиль Android / Termux.

Установка:
    pkg update && pkg install python python-pillow
    termux-setup-storage
Запуск:
    python curator.py            # меню
    python curator.py scan --source /storage/emulated/0/DCIM
    python curator.py rate
    python curator.py pick --threshold 7 --min 10 --max 40

Разделы файла:
    1. Настройки            4. Признаки и dhash      7. Действия (scan/rate/pick)
    2. Панель (ANSI)        5. Сканирование          8. CLI и меню
    3. База SQLite          6. Модель (ансамбль)
"""
from __future__ import annotations

import argparse
import base64
import bisect
import collections
import contextlib
import copy
import functools
import hashlib
import heapq
import html
import io
import itertools
import json
import math
import os
import pickle
import random
import secrets
import re
import select
import shutil
import signal
import sqlite3
import zlib
import subprocess
import sys
import threading
import time
import warnings
from array import array
from concurrent.futures import ThreadPoolExecutor
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from operator import mul
from pathlib import Path
from urllib.parse import parse_qs, quote, urlparse

try:                           # Termux/Linux: блокировки файлов
    import fcntl
except ImportError:            # pragma: no cover
    fcntl = None

try:
    from PIL import (Image, ImageChops, ImageFile, ImageFilter, ImageOps, ImageStat,
                     UnidentifiedImageError)
except ImportError:
    sys.exit("Нет Pillow. В Termux выполните:  pkg install python-pillow")

# ───────────────────────────── 1. Настройки ─────────────────────────────
FEATURE_VERSION = 1            # увеличьте, если меняете признаки
EXTENSIONS = {".jpg", ".jpeg", ".jpe", ".jfif", ".png", ".webp", ".bmp", ".tif", ".tiff"}
try:                                    # форматы, которые Pillow на этом телефоне умеет открывать
    Image.init()
    EXTENSIONS |= {e for e in (".avif", ".heic", ".heif") if e in Image.registered_extensions()}
except Exception:                       # без них просто остаёмся на базовом списке
    pass
STRONG_PLUS, STRONG_MINUS = 7.5, 3.5
LESSON_TOP, LESSON_NEW = 30, 10     # урок: лучшие по мнению модели + непохожие на всё оценённое (состав выбран опытом)
IGNORED_SCORE, IGNORED_WEIGHT = 3.0, 0.3      # увидели в «Лучших» и не скачали: слабое «не совсем» (числа из опыта)
LIKE_LINE = 5.5                # граница «нравится» для метрики точности
DUP_DISTANCE = 6               # сколько бит dhash могут отличаться у дубля
MIN_RATINGS = 12               # минимум оценок для первой модели
MAX_TRAIN = 15000              # потолок полного обучения: все ваши оценки
MAX_TRAIN_QUICK = 2500         # быстрое обучение: равномерная выборка из ВСЕХ оценок
KNN_MEMORY = 500               # сколько оценок помнит «сосед»
COACH_TEACH, COACH_BEST = 100, 30   # шаги цикла «Тренера»: оценки в 🎓 и проверки в ⭐
BEST_ONTHEFLY = 400            # «Лучшие»: столько фото без прогноза считаем сразу, больше — отдельной задачей
RETRAIN_EVERY = 40             # Android: реже запускаем тяжёлое обучение (верхняя граница)


def retrain_gap(total):
    """Сколько новых оценок ждать до автодообучения. Пока модель молодая, каждая оценка
    весит много, поэтому учим чаще; на большой базе реже, чтобы не нагружать телефон."""
    return 10 if total < 100 else 20 if total < 300 else 30 if total < 800 else RETRAIN_EVERY
RELAX_STEP, RELAX_FLOOR = 0.25, 5.5
BEST_DIR_NAME = "NEIRO_Best"     # сюда КОПИРУЮТСЯ лучшие фото; оригиналы не трогаются
SCORE_VERSION = 3              # версия смысла кэша прогнозов (2: вкус без штрафа за качество)
MIN_BEST_QUALITY = 4.0         # ниже — технический брак, в «Лучшие» не попадает
BROWSE_MODES = ("v_all", "v_liked", "v_disliked")   # режимы просмотра с кнопками «Назад/Дальше»
IMPORT_BATCH = 300             # сколько фото из выбранной папки добавлять за один раз
PHONE_VEC_SECONDS = 600        # векторы на телефоне: одна порция, потом очередь отдаётся обучению
MODEL_REV = 8                  # обучение стало умнее: модель прошлой версии умный режим один раз переучит сам
SMART_TICK = 15                # «Умный режим»: как часто решать, что делать дальше, сек
SMART_DEFAULTS = {"speed": "polite", "count": 50, "tags": 10, "hours": 12, "links": "", "total": 0, "take": 100, "floor": 4, "gate": 6, "strict": 60, "variety": 1, "sure": 0, "bulk": 1, "night": 1, "findgoal": 5}   # настройки поиска
NIGHT_HOURS = range(0, 4)       # в эти часы автопилот сам начинает ночную учёбу, если телефоном час не пользовались
SMART_TAG_REST = 3 * 86400     # недавно собранный тег отдыхает, пока есть другие
TASTY_LINE = 8.0               # «вкусное»: 👍 и 🔥, но не 👌
SURE = 0.95                    # «🎯 Режим 95%»: сколько из показанных должно понравиться
LIVE_LAST, LIVE_MIN = 600, 20   # по скольким последним оценкам видно, как сбываются прогнозы; со скольких судим о баллах
SURE_FROM, SURE_LAST = 30, 60  # самая узкая верхушка при проверке вслепую; по скольким вашим последним ответам режим себя проверяет
MIRROR_SIDE, MIRROR_FROM = 20, 30   # «Проверить себя»: столько лайков и столько дизлайков за раз; с какого числа ответов показывать итог
MIRROR_TOP = ((0.5, 0.5), (0.55, 0.66), (0.6, 0.73), (0.65, 0.785), (0.7, 0.83), (0.75, 0.873), (0.8, 0.91), (0.85, 0.94),
              (0.9, 0.968), (0.95, 0.989), (1.0, 1.0))      # сам с собой → потолок модели, см. mirror_top
MIRROR_REST = 12 * 3600        # только что оценённое не переспрашиваем: вы его ещё помните
BEST_GRID_TOP = 10             # сетка «Выбрать и скачать»: только верхние 10% рейтинга
NEAR_K = 5                     # модели, обученные раньше: сколько ближайших лайков смотреть
KERN_PROBE = 800               # по скольким из них подбираются настройки: быстрее в десятки раз, а выбор почти тот же
KERN_TRIAL = 2500              # сколько их при проверке вслепую
KERN_MARKS = 4000              # «островки вкуса»: с какими оценёнными фото сравнивать каждое новое. С 2500 до 4000: +0,3 пункта
CONFLICTS, CONFLICT_SIMILAR = 30, 0.97   # сколько спорных пар показать и насколько похожими они должны быть
SUPER = {"check": 20, "top": 10, "low": 4, "doubt": 4, "new": 2}     # «Супер-обучение»: из чего подход в 40 ответов. На оценках
#                                14 человек перепроверка спорных старых дала в 1,5–3 раза больше, чем столько же новых фото
DOUBT_LINE, DOUBT_SHARE, DOUBT_WEIGHT = 0.8, 0.10, 0.25      # старые оценки, с которыми модель вслепую спорит сильнее всего: какие,
#                                не больше какой доли и сколько весят, пока вы их не перепроверили. В самой программе на оценках 9 человек
#                                с 16% случайных нажатий это +0,35 пункта на новых фото; шире (20%) и слабее (0,1) дают столько же
SUPER_AHEAD = 10                 # столько следующих фото подхода страница держит уже загруженными
SUPER_QUIET = 15.0               # поправка баллов ждёт, пока вы столько секунд не отвечаете: иначе она тормозит сами ответы
SUPER_DEEP, SUPER_REST = 120, 3 * 3600      # после стольких ответов и через столько времени учиться целиком, а не быстро
PAGE_OLD, PAGE_KEEP = 600, 3 * 86400      # сохранённая страница сайта: после скольких секунд обновлять в фоне; до какого возраста показывать сразу
SITE_WAIT = 10.0                # сколько ждать страницу сайта, которую вы открыли
TRAIN_MUST = ("grid_btn", "p_btn", "nav_sites", "s_night", "y_open", "third_btn")      # эти шаги «Супер-обучение» за вас не сделает
TRAIN_LESSONS, TRAIN_LOW, TRAIN_TOP, TRAIN_DOUBT = 2, 40, 40, 30      # «Тренер»: сколько чего хватит на день
SUSPECTS = 60                  # сколько подозрительных оценок предлагать перепроверить
TAG_HELP = 0.35                # фото видела нейросеть: теги только подсказывают (поправка втрое меньше)
SMART_FREE_GB = 5              # меньше свободного места: сбор не запускается
SMART_FULL_NEW = 60            # новых оценок для полного обучения (при большой базе больше: full_gap)
SMART_FULL_HOURS = 2           # и не чаще этого
VEC_DAY = 200                  # днём ради меньшего числа оценённых фото просмотр не запускается
AUTO_PICK_HOURS = 20           # автопилот: раз в сколько часов отбирать лучшие новые фото
TAKE_WIDE, TAKE_ROUNDS, TAKE_SECONDS = 3, 8, 600   # перед отбором нейросеть смотрит втрое больше фото, чем просят
GOLD_LINE, GOLD_MIN = 9.5, 100  # эталоны (🔥): с какого балла и сколько их нужно, чтобы отдельный судья помогал, а не мешал
GOLD_SHARE = 0.5               # сила этого судьи: в полную силу верхушка скачет, а 🔥 в ней не больше (проверено на оценках 14 человек)
SWEEP_DIR = "_Отсев NEIRO"     # сюда уборка папки переносит лишнее; ничего не удаляется
MOOD_MAX = 1.0                 # больше чем на балл настроение оценку не сдвигает
FLOOR_PAIRS = 0.7              # модель угадывает хуже: слабые фото сама не убирает
AUTO_DIR = "Авто"              # одна папка автопилота в NEIRO_Best; раньше была своя на каждый день
AUTO_NAME = re.compile(r"(?:^|_)\d{2,3}_([0-9a-f]{16}|[0-9a-f]{6})_")     # отпечаток фото в имени копии
PLACES_STUCK = 30              # а столько, если прошлый сбор встречал почти одни повторы
PLACES_MORE, PLACES_DRY = 3, 10   # сколько своих мест автопилот добавляет к вашим ссылкам: всегда и когда новое кончается
JOB_NAMES = {"scan": "поиск новых фото", "import": "учёба на папках", "train": "обучение", "train-quick": "быстрое дообучение",
             "self": "самообучение", "diag": "проверка данных", "emb-import": "векторы фото", "vision": "визуальный индекс",
             "phone-vec": "нейросеть смотрит фото", "big-install": "установка сильной нейросети", "big-vec": "сильная нейросеть",
             "third-install": "установка третьей нейросети",
             "pick": "отбор лучших", "take": "отбор лучших", "save-best": "сохранение лучших", "scores": "прогнозы", "liked-search": "поиск по лайкам"}
VEC_JOBS = ("phone-vec", "big-vec")      # просмотр фото порциями: уступает обучению на ваших оценках
JUDGE_FIRST = 3600             # пока сборщик отбирает фото нейросетью, вторая очередь фото ждёт, но не дольше
SCORE_BANDS = (("9-11", "9–10"), ("8-9", "8–9"), ("7-8", "7–8"), ("5-7", "5–7"), ("0-5", "ниже 5"))      # кнопки баллов над списком фото
MARK_BANDS = (("wow", "🔥"), ("like", "👍"), ("mid", "👌"), ("bad", "👎"))      # и над «Моими оценками»
TOP_SHOW = 48                  # сколько фото в разделе «Топ»
SWEEP_PART = 60                # столько файлов уборка переносит за раз: между частями панель отвечает на кнопки
SLOW_NOTE = 2.0                # дольше этого один ответ панели попадает в журнал Termux
THUMBS_KEEP = 6000             # сколько миниатюр хранить: листать знакомые экраны можно без перекодирования
READY_REST, READY_IDLE, READY_OLD = 10, 300, 900      # готовые экраны: пауза между подсчётами, пока вы в панели и когда нет, предельный возраст
FINDER_LIMIT, FINDER_GIVEN = 800, 60      # больше сайтов за один поиск не проверяем; столько своих можно вставить
FINDER_TRIES = 3                # столько раз сама продолжу поиск, который оборвал телефон
FINDER_TIME = 40 * 60          # сколько искать новые сайты, если столько хороших не находится
SITES_FRESH = 60               # страница сайтов: обход всех фото не чаще раза в столько секунд
SITES_WHOLE = 20000            # столько знаков занимают все отмеченные ссылки вместе, не больше
# Почему сайт не подошёл: слова из ответа искателя → что показать человеку
FIND_WHY = (("там видео, а не", "Там видео, а не фото"), ("картинки не открываются", "Превью есть, но картинки не открываются"),
            ("не открыл|Адрес не найден", "Не открылись: сайт не работает или его не пускает ваш интернет"),
            ("превью на|из \\d+ превью", "Модели почти ничего не понравилось"),
            ("^превью", "Превью есть, но крупных фото за ними не нашла (в скобках самое большое)"),
            ("не вижу превью", "На странице нет превью: вход, скрипт или сайт не про фото"),
            ("robots|не пускает", "Не пускают программы"), ("безопасности", "Отсеяны по опасным словам"), ("", "Другое"))
JUDGED_FILE = "harvest_vectors.jsonl"
AUTO_PICK_FROM = 200           # пока оценённых моделью фото меньше, автопилоту выбирать не из чего
SCAN_EVERY, SCAN_FROM = 1800, 50  # пока идёт сбор: раз в полчаса скачанное попадает в панель, если его набралось столько (раз в час любое)
NIGHT_REST, NIGHT_DRY = 300, 2    # ночью сбор идёт подряд с такой передышкой, пока столько раз подряд не окажется почти пустым
NIGHT_FINISH = 3600            # за сколько секунд до утра ночь переходит к полному обучению
SMART_QUIET = 180              # сек без действий: можно менять рейтинг, пока открыты «Лучшие»
BIG_TOP = 1000                 # сильная нейросеть смотрит оценённые фото и столько лучших новых
PHONE_TOP = 1500               # быстрая нейросеть: новые и столько лучших по рейтингу, а не вся галерея
THIRD_SHARE = 0.3              # больше третьей нейросети не даём: доля, подобранная по шумным оценкам без предела, чаще вредила. Проверка в самой
#                                программе на 14 людях: +0,5 пункта точности без случайных нажатий, +0,7 при 16% таких нажатий, в верхних 5% +1,2 и +2,1
VEC_RATED = 3000               # оценённых фото с вектором хватает для обучения
VIEW_FROM = 600                # с такого числа оценок сравниваем взгляд «фото целиком» с прежним
VIEW_TOP = 600                 # столько лучших новых смотрим целиком заранее, чтобы после переключения рейтинг не просел
VEC_FROM = 1000                 # с такого числа просмотренных оценок нейросеть участвует в прогнозе, сколько бы их ни было всего
FAST_PAUSE = 3600              # сбор ждёт обучения быстрой нейросети не дольше этого
RUSH_MAX, RUSH_AGAIN = 45 * 60, 2 * 3600      # быстрая нейросеть готовится без перебоев не дольше первого, заново через второе
JUDGE_LOOK = 60                # раз в столько секунд сборщик проверяет, не переучилась ли модель на ваших новых оценках
LIVE_TAIL, LIVE_HOURS = 3_000_000, 24      # «Качается сейчас»: сколько байт с конца журнала читать и за сколько часов показывать
JUDGE_HOURS = 6                # сбор идёт дольше: перезапускаем, чтобы он судил новой моделью, а не той, что была в начале
VEC_RECENT = 1000              # последние оценки получают вектор всегда: на них модель учится новому
SITE_GALLERY = 40              # ❤ на обложке галереи: сколько кадров скачать
BACKUP_KEEP = 5                # сколько резервных копий базы хранить

Image.MAX_IMAGE_PIXELS = 120_000_000         # ограничиваем риск переполнения памяти на телефоне
warnings.simplefilter("ignore", Image.DecompressionBombWarning)

# ───────────────────────────── 2. Панель (ANSI) ─────────────────────────
COLOR = sys.stdout.isatty() and "NO_COLOR" not in os.environ
ANSI_RE = re.compile(r"\x1b\[[0-9;]*m")


def paint(text, code):
    return f"\x1b[{code}m{text}\x1b[0m" if COLOR else str(text)


def green(t): return paint(t, "32")
def red(t): return paint(t, "31")
def yellow(t): return paint(t, "33")
def cyan(t): return paint(t, "36")
def bold(t): return paint(t, "1")
def dim(t): return paint(t, "2")


def width():
    return max(36, min(shutil.get_terminal_size((50, 24)).columns, 72))


def bar(value, total, size=20, color=green):
    part = 0.0 if total <= 0 else max(0.0, min(1.0, value / total))
    full = int(round(part * size))
    return color("█" * full) + dim("░" * (size - full))


def spark(values):
    """Мини-график в одну строку."""
    if not values:
        return "—"
    blocks = "▁▂▃▄▅▆▇█"
    low, high = min(values), max(values)
    span = (high - low) or 1
    return "".join(blocks[int((v - low) / span * 7)] for v in values)


def box(title, lines):
    """Рамка с заголовком; длинные строки обрезаются по ширине экрана."""
    inner = width() - 4
    print(cyan("╭─ ") + bold(title) + " " +
          cyan("─" * max(0, inner - len(title) - 1) + "╮"))
    for line in lines:
        visible = ANSI_RE.sub("", line)
        if len(visible) > inner:
            line = visible = visible[:inner - 1] + "…"
        print(cyan("│ ") + line + " " * (inner - len(visible)) + cyan(" │"))
    print(cyan("╰" + "─" * (inner + 2) + "╯"))


JOB = {"file": None}            # сюда фоновый процесс пишет свой статус


def set_status(text):
    if JOB["file"]:
        try:
            JOB["file"].write_text(text, encoding="utf-8")
        except OSError:
            pass


def how_long(seconds):
    """Время словами: «1600:00» читали как часы, а это были минуты."""
    minutes = round(seconds / 60)
    if minutes < 1:
        return "меньше минуты"
    if minutes < 60:
        return f"≈{minutes} мин"
    return f"≈{minutes // 60} ч" + (f" {minutes % 60} мин" if minutes % 60 and minutes < 600 else "")


def day_time(ts):
    """Когда это было: «сегодня в 14:05», «вчера в 23:10», «31.12 в 09:00»."""
    then, now = time.localtime(ts), time.localtime(time.time())
    days = round((time.mktime((*now[:3], 12, 0, 0, 0, 0, -1)) - time.mktime((*then[:3], 12, 0, 0, 0, 0, -1))) / 86400)
    return ({0: "сегодня", 1: "вчера"}.get(days) or time.strftime("%d.%m", then)) + time.strftime(" в %H:%M", then)


def progress(done, total, started, label):
    if done % 250 == 0 or done == total or total < 250:
        set_status(f"{label}: {done} из {total}")
    elapsed = max(time.time() - started, 1e-6)
    speed = done / elapsed
    eta = (total - done) / speed if speed else 0
    text = (f"{label} {bar(done, total, 14)} {done}/{total} "
            + (f"{speed:.0f} фото/с" if speed >= 1 else f"1 фото за {1 / speed:.1f} с" if speed else "")
            + f", осталось {how_long(eta)}")
    print("\r" + text + "\x1b[K" if sys.stdout.isatty() else text,
          end="" if done < total else "\n", flush=True)


def preview(path):
    """Цветное превью прямо в терминале (символ ▀ = два пикселя)."""
    if not COLOR:
        return
    try:
        with Image.open(path) as img:
            img.draft("RGB", (256, 256))
            img = ImageOps.exif_transpose(img).convert("RGB")
            img.thumbnail((width() - 4, 40))
            w, h = img.width, img.height - img.height % 2
            px = img.load()
            for y in range(0, h, 2):
                row = []
                for x in range(w):
                    r, g, b = px[x, y]
                    r2, g2, b2 = px[x, y + 1]
                    row.append(f"\x1b[38;2;{r};{g};{b};48;2;{r2};{g2};{b2}m▀")
                print("  " + "".join(row) + "\x1b[0m")
    except Exception as exc:          # превью не должно ронять сессию
        print(dim(f"  превью недоступно: {exc}"))


def ask(prompt):
    """input(), который не падает при закрытом вводе."""
    try:
        return input(prompt).strip().lower()
    except EOFError:
        return "q"


# ───────────────────────────── 3. База SQLite ───────────────────────────
SCHEMA = """
CREATE TABLE IF NOT EXISTS photos(
    path TEXT PRIMARY KEY, size INTEGER, mtime INTEGER, ver INTEGER,
    feats BLOB, dhash TEXT, w INTEGER, h INTEGER, err TEXT);
CREATE INDEX IF NOT EXISTS photos_key ON photos(size, mtime);
CREATE INDEX IF NOT EXISTS photos_ready ON photos(path, ver) WHERE feats IS NOT NULL AND ver>0;
CREATE INDEX IF NOT EXISTS photos_broken ON photos(path) WHERE feats IS NULL;
CREATE INDEX IF NOT EXISTS photos_time ON photos(mtime, path);
CREATE TABLE IF NOT EXISTS ratings(
    fkey TEXT PRIMARY KEY, dhash TEXT, path TEXT, score REAL, feats BLOB,
    session INTEGER, ts REAL, pred REAL, origin TEXT, ver INTEGER);
CREATE TABLE IF NOT EXISTS ignored(dhash TEXT PRIMARY KEY, ts REAL);
CREATE TABLE IF NOT EXISTS offered(fkey TEXT PRIMARY KEY, kind TEXT, ts REAL);
CREATE TABLE IF NOT EXISTS meta(k TEXT PRIMARY KEY, v TEXT);
CREATE TABLE IF NOT EXISTS vision_embeddings(
    path TEXT PRIMARY KEY, size INTEGER, mtime INTEGER, embedding BLOB,
    model_id TEXT, ts REAL);
CREATE INDEX IF NOT EXISTS vision_model_idx ON vision_embeddings(model_id);
CREATE INDEX IF NOT EXISTS photos_dhash ON photos(dhash);
CREATE INDEX IF NOT EXISTS ratings_dhash ON ratings(dhash);
CREATE TABLE IF NOT EXISTS photo_vectors(
    dhash TEXT PRIMARY KEY, vec BLOB, model TEXT);
CREATE TABLE IF NOT EXISTS deep_vectors(
    dhash TEXT PRIMARY KEY, vec BLOB, again INTEGER);
CREATE TABLE IF NOT EXISTS third_vectors(
    dhash TEXT PRIMARY KEY, vec BLOB, model TEXT);
CREATE TABLE IF NOT EXISTS phone_vectors(
    dhash TEXT PRIMARY KEY, vec BLOB, model TEXT);
CREATE TABLE IF NOT EXISTS whole_vectors(
    dhash TEXT PRIMARY KEY, vec BLOB, model TEXT);
CREATE TABLE IF NOT EXISTS photo_tags(
    dhash TEXT, tag TEXT, PRIMARY KEY(dhash, tag));
CREATE INDEX IF NOT EXISTS photo_tags_tag ON photo_tags(tag);
CREATE TABLE IF NOT EXISTS photo_from(
    dhash TEXT PRIMARY KEY, site TEXT);
CREATE TABLE IF NOT EXISTS photo_shoot(
    dhash TEXT PRIMARY KEY, shoot TEXT);
CREATE TABLE IF NOT EXISTS best_copies(
    src_path TEXT, size INTEGER, mtime INTEGER, dest TEXT, score REAL, ts REAL,
    PRIMARY KEY(src_path, size, mtime));
"""


class Store:
    """Кэш, оценки и модель в одном файле. SQLite пишет атомарно."""

    def __init__(self, path):
        path.parent.mkdir(parents=True, exist_ok=True)
        self.path = str(path)
        self.db = sqlite3.connect(path, timeout=30, check_same_thread=False)
        self.db.execute("PRAGMA journal_mode=WAL")   # читать и писать разом
        self.db.execute("PRAGMA synchronous=NORMAL")
        self.db.execute("PRAGMA cache_size=-16384")  # около 16 МБ кэша SQLite
        self.db.execute("PRAGMA temp_store=MEMORY")
        self.db.execute("PRAGMA busy_timeout=30000")
        self.db.executescript(SCHEMA)
        self.db.commit()

    def get(self, key, default=None):
        row = self.db.execute("SELECT v FROM meta WHERE k=?", (key,)).fetchone()
        return json.loads(row[0]) if row else default

    def put(self, key, value):
        with self.db:
            self.db.execute("INSERT OR REPLACE INTO meta VALUES(?,?)",
                            (key, json.dumps(value)))

    def next_session(self):
        number = self.get("session", 0) + 1
        self.put("session", number)
        return number


def pack(vector):
    return array("f", vector).tobytes()


def unpack(blob):
    values = array("f")
    values.frombytes(blob)
    return values.tolist()


def legacy_file_key(size, mtime):
    """Old size/mtime key, retained only to recognize existing database ratings."""
    return f"{int(size)}:{int(mtime)}"


def file_key(size, mtime, path=None):
    """Path-aware identity; legacy keys remain readable without migration."""
    return legacy_file_key(size, mtime) if path is None else _path_key(int(size), int(mtime), os.fspath(path))


@functools.lru_cache(maxsize=200_000)     # ключи всей галереи нужны при каждом нажатии: считаем один раз
def _path_key(size, mtime, path):
    normalized = os.path.normcase(os.path.abspath(path))
    payload = f"{normalized}\\0{int(size)}\\0{int(mtime)}".encode(
        "utf-8", "surrogatepass")
    return "v2:" + hashlib.blake2b(payload, digest_size=16).hexdigest()


# ───────────────────────────── 4. Признаки ──────────────────────────────
NAMES = (
    ["яркость", "контраст", "тени", "средние тона", "света", "энтропия",
     "насыщенность", "разброс насыщ.", "красный", "зелёный", "синий",
     "разброс R", "разброс G", "разброс B", "красочность", "теплота",
     "резкость", "детализация", "пропорции", "разрешение", "вертикальность",
     "симметрия", "акцент в центре"]
    + ["гистограмма яркости"] * 8 + ["палитра"] * 12
    + ["гистограмма насыщ."] * 4 + ["свет по зонам"] * 9
    + ["детали по зонам"] * 9 + ["цветовая композиция"] * 48
)
IDX_BRIGHT, IDX_SHARP = 0, 16


def dhash(gray):
    """Перцептивный хэш 64 бита: сравниваем соседние пиксели 9x8."""
    px = gray.resize((9, 8), Image.Resampling.BILINEAR).tobytes()
    bits = 0
    for row in range(8):
        for col in range(8):
            bits = (bits << 1) | (px[row * 9 + col] > px[row * 9 + col + 1])
    return f"{bits:016x}"


if hasattr(int, "bit_count"):                 # Python 3.10+: вдвое быстрее
    def hamming(a, b):
        return (a ^ b).bit_count()
else:
    def hamming(a, b):
        return bin(a ^ b).count("1")


def percentile(hist, total, q):
    acc = 0
    for level, count in enumerate(hist):
        acc += count
        if acc >= total * q:
            return level
    return 255


def extract(path):
    """Возвращает (признаки, dhash, ширина, высота). Всё считает Pillow (C)."""
    with Image.open(path) as img:
        w, h = img.size
        if img.format != "JPEG" and w * h > 40_000_000:
            raise ValueError("слишком большое изображение для телефона")
        orientation = img.getexif().get(274, 1)
        if orientation in (5, 6, 7, 8):
            w, h = h, w
        img.draft("RGB", (320, 320))      # JPEG декодируется в 4–64 раза легче
        img = ImageOps.exif_transpose(img)
        if img.mode in ("RGBA", "LA", "P"):
            rgba = img.convert("RGBA")
            img = Image.alpha_composite(
                Image.new("RGBA", rgba.size, "white"), rgba)
        img = img.convert("RGB")
        img.thumbnail((256, 256))

    big_gray = img.convert("L")
    small = img.resize((64, 64), Image.Resampling.BILINEAR)
    gray = small.convert("L")
    hsv = small.convert("HSV")
    hue, sat, _ = hsv.split()
    total = 64 * 64

    lum, rgb, sats = ImageStat.Stat(gray), ImageStat.Stat(small), ImageStat.Stat(sat)
    lhist = gray.histogram()
    entropy = -sum(c / total * math.log2(c / total) for c in lhist if c)

    r, g, b = small.split()
    rg = ImageStat.Stat(ImageChops.difference(r, g))
    yb = ImageStat.Stat(ImageChops.difference(
        ImageChops.add(r, g, scale=2.0), b))
    colorful = (math.hypot(rg.stddev[0], yb.stddev[0])
                + 0.3 * math.hypot(rg.mean[0], yb.mean[0])) / 100

    lap = big_gray.filter(ImageFilter.Kernel(
        (3, 3), [0, 1, 0, 1, -4, 1, 0, 1, 0], scale=1, offset=128))
    edges = big_gray.filter(ImageFilter.FIND_EDGES)
    # обрезаем рамку: фильтры дают на краях артефакты
    inner = (1, 1, max(2, lap.width - 1), max(2, lap.height - 1))
    lap, edges = lap.crop(inner), edges.crop(inner)
    sharp = math.log1p(ImageStat.Stat(lap).var[0]) / 10
    detail = ImageStat.Stat(edges).mean[0] / 64

    mirror = ImageChops.difference(gray, ImageOps.mirror(gray))
    symmetry = 1 - ImageStat.Stat(mirror).mean[0] / 255
    center = ImageStat.Stat(gray.crop((16, 16, 48, 48))).mean[0]
    accent = (center - lum.mean[0]) / 255

    f = [lum.mean[0] / 255, lum.stddev[0] / 128,
         percentile(lhist, total, .05) / 255, percentile(lhist, total, .5) / 255,
         percentile(lhist, total, .95) / 255, entropy / 8,
         sats.mean[0] / 255, sats.stddev[0] / 128,
         *(m / 255 for m in rgb.mean), *(s / 128 for s in rgb.stddev),
         colorful, (rgb.mean[0] - rgb.mean[2]) / 255,
         sharp, detail,
         math.log(w / h), math.log1p(w * h / 1e6) / 4, float(h > w),
         symmetry, accent]

    f += [sum(lhist[i * 32:(i + 1) * 32]) / total for i in range(8)]
    mask = sat.point(lambda v: 255 if v > 40 else 0)   # серое не имеет оттенка
    hhist = hue.histogram(mask)
    f += [sum(hhist[i * 256 // 12:(i + 1) * 256 // 12]) / total
          for i in range(12)]
    shist = sat.histogram()
    f += [sum(shist[i * 64:(i + 1) * 64]) / total for i in range(4)]
    f += [v / 255 for v in gray.resize((3, 3), Image.Resampling.BOX).tobytes()]
    f += [v / 64 for v in edges.resize((3, 3), Image.Resampling.BOX).tobytes()]
    f += [v / 255 for v in small.resize((4, 4), Image.Resampling.BOX).tobytes()]
    return f, dhash(gray), w, h


def safe_extract(item):
    """Для потоков: ошибка одной картинки превращается в запись, а не в краш."""
    path, size, mtime = item
    try:
        return item, extract(path), None
    except (OSError, ValueError, SyntaxError, MemoryError,
            UnidentifiedImageError, Image.DecompressionBombError) as exc:
        return item, None, f"{type(exc).__name__}: {exc}"[:200]
    except Exception as exc:
        return item, None, f"неожиданно {type(exc).__name__}: {exc}"[:200]


# ───────────────────────────── 5. Сканирование ──────────────────────────
def walk(root, skip):
    """Обход без рекурсии; скрытые папки (.thumbnails) и свои папки мимо."""
    stack = [root]
    while stack:
        folder = stack.pop()
        try:
            with os.scandir(folder) as entries:
                for e in entries:
                    if e.name.startswith("."):
                        continue
                    if e.is_dir(follow_symlinks=False):
                        # папки на "_" служебные: прошлые отборы, мусор
                        if (not e.name.startswith("_")
                                and Path(e.path).resolve() not in skip):
                            stack.append(e.path)
                    elif os.path.splitext(e.name)[1].lower() in EXTENSIONS:
                        st = e.stat()
                        yield e.path, st.st_size, int(st.st_mtime)
        except OSError as exc:
            print(yellow(f"Нет доступа: {folder} ({exc.strerror})"))


def scan(app):
    source = app.source
    if not source.is_dir():
        print(red(f"Папка не найдена: {source}"))
        print("Выполните termux-setup-storage или укажите --source")
        return False
    db = app.store.db
    skip = {p.resolve() for p in (app.review, app.liked, app.disliked)}
    best_dir = getattr(app, "best_dir", None)
    if best_dir is not None:
        skip.add(best_dir.resolve())      # копии лучших — не новые кандидаты
    # User-provided label folders are training data, not gallery candidates.
    label_names = {"liked", "disliked", "unpleasure"}
    try:
        skip.update(p.resolve() for p in source.iterdir()
                    if p.is_dir() and p.name.casefold() in label_names)
    except OSError:
        pass
    known = {row[0]: row[1:] for row in
             db.execute("SELECT path,size,mtime,ver FROM photos")}
    seen, todo, cached, moved = set(), [], 0, 0
    for path, size, mtime in walk(str(source), skip):
        seen.add(path)
        if known.get(path) == (size, mtime, FEATURE_VERSION):
            cached += 1
            continue
        # файл переместили: берём готовые признаки по отпечатку и имени
        twin = None
        for row in db.execute(
                "SELECT path,feats,dhash,w,h,err FROM photos "
                "WHERE size=? AND mtime=? AND ver=?",
                (size, mtime, FEATURE_VERSION)):
            if os.path.basename(row[0]) == os.path.basename(path):
                twin = row
                break
        if twin:
            db.execute("INSERT OR REPLACE INTO photos VALUES(?,?,?,?,?,?,?,?,?)",
                       (path, size, mtime, FEATURE_VERSION, *twin[1:]))
            moved += 1
        else:
            todo.append((path, size, mtime))
    db.commit()

    started, done, broken = time.time(), 0, 0
    if todo:
        with ThreadPoolExecutor(app.workers) as pool:
            # порциями: память не растёт, Ctrl+C теряет максимум одну порцию
            for start in range(0, len(todo), 12):
                for item, result, error in pool.map(safe_extract,
                                                    todo[start:start + 12]):
                    feats, hsh, w, h = result or (None, None, 0, 0)
                    db.execute(
                        "INSERT OR REPLACE INTO photos VALUES(?,?,?,?,?,?,?,?,?)",
                        (*item, FEATURE_VERSION,
                         pack(feats) if feats else None, hsh, w, h, error))
                    done += 1
                    broken += error is not None
                    if done % 8 == 0 or done == len(todo):
                        progress(done, len(todo), started, "Скан")
                db.commit()
                if app.store.get("hurry"):        # вы нажали кнопку: остальное досмотрит следующий скан
                    break

    # Never delete stale index rows during a scan. Android storage permissions
    # and scoped-storage visibility can be temporarily incomplete; a partial
    # directory listing must not erase previously indexed metadata.
    prefix = str(source).rstrip("/") + "/"
    missing = sum(1 for p in known if p.startswith(prefix) and p not in seen)
    spent = time.time() - started
    try:
        bad = [r[0] for r in db.execute("SELECT path FROM photos WHERE feats IS NULL ORDER BY path")]
        listing = Path(app.db_path).parent / "broken_files.txt"
        listing.write_text("\n".join(bad) + ("\n" if bad else ""), encoding="utf-8")
    except (OSError, sqlite3.Error):
        pass
    box("Скан завершён", [
        f"Найдено фото:   {len(seen)}",
        f"Из кэша:        {green(cached)}  перемещённых: {moved}",
        f"Обработано:     {done}  ({done / spent if done and spent else 0:.0f}/с)",
        f"Битых:          {red(broken) if broken else 0}",
        f"Нет в текущем обходе (записи сохранены): {missing}",
    ])
    import_tags(app)                    # теги из файлов парсера (оригиналы не трогаются)
    return True


# ───────────────────────────── 6. Модель ────────────────────────────────
def dot(a, b):
    return sum(map(mul, a, b))


def clamp(v, low=0.0, high=10.0):
    return low if v < low else high if v > high else v


def cholesky_solve(a, b):
    """Решение симметричной положительно определённой системы a·x = b."""
    n = len(b)
    low = [[0.0] * n for _ in range(n)]
    for i in range(n):
        row = low[i]
        for j in range(i + 1):
            s = a[i][j] - dot(row[:j], low[j][:j])
            row[j] = math.sqrt(max(s, 1e-9)) if i == j else s / low[j][j]
    y = [0.0] * n
    for i in range(n):
        y[i] = (b[i] - dot(low[i][:i], y[:i])) / low[i][i]
    x = [0.0] * n
    for i in range(n - 1, -1, -1):
        x[i] = (y[i] - sum(low[k][i] * x[k] for k in range(i + 1, n))) / low[i][i]
    return x


def gram(rows, targets, weights):
    """Взвешенные суммы X'X и X'y (только нижний треугольник)."""
    d = len(rows[0]) if rows else 0
    a = [[0.0] * (i + 1) for i in range(d)]
    b = [0.0] * d
    for x, y, w in zip(rows, targets, weights):
        for i in range(d):
            wx = w * x[i]
            a[i] = [s + wx * v for s, v in zip(a[i], x)]
            b[i] += wx * y
    return a, b


def relevance(rows, targets, weights):
    """Насколько каждый признак связан с вашими оценками (модуль корреляции)."""
    if hasattr(rows, "shape"):                # таблица numpy: то же самое, но сразу
        import numpy as np
        w, y = np.asarray(weights, dtype=np.float64), np.asarray(targets, dtype=np.float64)
        dx, dy = rows - w @ rows / w.sum(), y - w @ y / w.sum()
        spread_x, spread_y = np.maximum(w @ dx ** 2, 1e-9), max(float(w @ dy ** 2), 1e-9)
        return (np.abs((w * dy) @ dx) / np.sqrt(spread_x * spread_y)).tolist()
    total = sum(weights)
    my = dot(weights, targets) / total
    dy = [y - my for y in targets]
    vy = sum(w * v * v for w, v in zip(weights, dy)) or 1e-9
    result = []
    for column in zip(*rows):
        mx = dot(weights, column) / total
        cov = sum(w * (x - mx) * v for w, x, v in zip(weights, column, dy))
        vx = sum(w * (x - mx) ** 2 for w, x in zip(weights, column)) or 1e-9
        result.append(abs(cov) / math.sqrt(vx * vy))
    return result


class Net:
    """Маленькая нейросеть: входы → 8 нейронов tanh → 1 выход + прямые связи."""

    def __init__(self, inputs=None, hidden=8, seed=0, state=None):
        if state:
            self.w, self.v, self.skip, self.b = state
            return
        rnd = random.Random(seed)
        scale = 1 / math.sqrt(inputs)
        self.w = [[rnd.uniform(-scale, scale) for _ in range(inputs)]
                  for _ in range(hidden)]
        self.v = [rnd.uniform(-.3, .3) for _ in range(hidden)]
        self.skip, self.b = [0.0] * inputs, 0.0

    def predict(self, x):
        h = [math.tanh(dot(row, x)) for row in self.w]
        return self.b + dot(self.v, h) + dot(self.skip, x)

    def many(self, rows):
        """То же, что predict, для таблицы numpy."""
        import numpy as np
        return self.b + np.tanh(rows @ np.asarray(self.w).T) @ np.asarray(self.v) + rows @ np.asarray(self.skip)

    def fit(self, rows, targets, weights, epochs, seed):
        rnd = random.Random(seed)
        order = list(range(len(rows)))
        mean_w = sum(weights) / len(weights)
        self.b = dot(weights, targets) / sum(weights)
        try:
            import numpy as np
        except ImportError:
            np = None
        if np is not None:
            data = np.asarray(rows, dtype=np.float64)
            w, v, skip, b = np.asarray(self.w), np.asarray(self.v), np.asarray(self.skip), self.b
            for epoch in range(epochs):
                rnd.shuffle(order)
                rate = 0.012 / (1 + 3 * epoch / epochs)
                keep = 1 - rate * 0.03
                for i in order:
                    x = data[i]
                    h = np.tanh(w @ x)
                    step = rate * clamp((b + float(v @ h) + float(skip @ x) - targets[i]) * weights[i] / mean_w, -1.0, 1.0)
                    back = step * v * (1 - h * h)
                    w *= keep
                    w -= back[:, None] * x
                    v = v * keep - step * h
                    skip = skip * keep - step * 0.3 * x
                    b -= step
            self.w, self.v, self.skip, self.b = w.tolist(), v.tolist(), skip.tolist(), float(b)
            return
        for epoch in range(epochs):
            rnd.shuffle(order)
            rate = 0.012 / (1 + 3 * epoch / epochs)
            keep = 1 - rate * 0.03                  # L2-регуляризация
            for i in order:
                x = rows[i]
                h = [math.tanh(dot(row, x)) for row in self.w]
                out = self.b + dot(self.v, h) + dot(self.skip, x)
                step = rate * clamp((out - targets[i]) * weights[i] / mean_w,
                                    -1.0, 1.0)
                for j, hj in enumerate(h):
                    back = step * self.v[j] * (1 - hj * hj)
                    self.w[j] = [p * keep - back * xi
                                 for p, xi in zip(self.w[j], x)]
                    self.v[j] = self.v[j] * keep - step * hj
                self.skip = [p * keep - step * 0.3 * xi
                             for p, xi in zip(self.skip, x)]
                self.b -= step

    def state(self):
        return [self.w, self.v, self.skip, self.b]


def weigh(z, rel, top):
    """Оставляет главные признаки и растягивает их по важности."""
    return [z[i] * rel[i] for i in top]


def knn_predict(x, memory, k=9):
    """Мнение по самым похожим оценённым фото (x и память уже взвешены)."""
    near = heapq.nsmallest(
        k, ((math.dist(x, m), y, w) for m, y, w in memory))
    num = den = 0.0
    for d, y, w in near:
        s = w / (d * d + 0.25)
        num += s * y
        den += s
    return num / den


def knn_many(rows, memory, k=9):
    """То же, что knn_predict, для таблицы numpy. Память: (признаки, оценки, веса) массивами."""
    import numpy as np
    known, y, w = memory
    gaps = np.maximum((rows ** 2).sum(1)[:, None] + (known ** 2).sum(1)[None, :] - 2 * rows @ known.T, 0.0)
    k = min(k, len(known))
    close = np.argpartition(gaps, k - 1, axis=1)[:, :k]
    pull = w[close] / (np.take_along_axis(gaps, close, 1) + 0.25)
    return (pull * y[close]).sum(1) / pull.sum(1)


class GBoost:
    """Небольшой бустинг по решающим деревьям: ловит сочетания признаков, которые линейная часть не видит.

    На ваших данных (7900 оценок, проверка по сериям и по времени) это даёт +3–4 пункта к ранжированию
    по сравнению с линейной моделью. Для обучения нужен numpy; предсказание — на чистом Python.
    """

    def __init__(self, trees=200, depth=4, rate=0.06, leaf=40, l2=2.0, bins=32,
                 colsample=0.6, rowsample=0.8, seed=0):
        self.trees, self.depth, self.rate, self.leaf, self.l2 = trees, depth, rate, leaf, l2
        self.bins, self.colsample, self.rowsample, self.seed = bins, colsample, rowsample, seed
        self.edges, self.forest, self.base = [], [], 0.0

    def fit(self, X, y, w):
        import numpy as np
        X = np.asarray(X, dtype=np.float64)
        y = np.asarray(y, dtype=np.float64)
        w = np.asarray(w, dtype=np.float64)
        n, d = X.shape
        nbins = self.bins + 1
        quantiles = np.linspace(0, 1, self.bins + 1)[1:-1]
        self.edges = [np.unique(np.quantile(X[:, j], quantiles)) for j in range(d)]
        B = np.empty((n, d), dtype=np.int32)
        for j in range(d):
            B[:, j] = np.searchsorted(self.edges[j], X[:, j], side="right")
        share = min(max(float((w * y).sum() / w.sum()), 1e-3), 1 - 1e-3)
        self.base = math.log(share / (1 - share))
        raw = np.full(n, self.base)
        rng = np.random.default_rng(self.seed)
        self.forest = []
        depth, slots = self.depth, 2 ** (self.depth + 1) - 1
        for _ in range(self.trees):
            prob = 1.0 / (1.0 + np.exp(-raw))
            grad = (prob - y) * w
            hess = np.maximum(prob * (1 - prob), 1e-6) * w
            rows = np.flatnonzero(rng.random(n) < self.rowsample)
            cols = np.sort(rng.choice(d, max(8, int(d * self.colsample)), replace=False))
            wide = len(cols)
            sub, gs, hs = B[np.ix_(rows, cols)], grad[rows], hess[rows]
            place = sub + np.arange(wide, dtype=np.int64) * nbins
            node = np.zeros(len(rows), dtype=np.int64)
            feat = np.full(slots, -1, dtype=np.int32)
            thr = np.zeros(slots, dtype=np.int32)

            def histogram(who, group, groups):
                """Суммы [градиент, вес, число фото] по ячейкам признаков для каждой группы фото."""
                size = groups * wide * nbins
                flat = (place[who] + (group * (wide * nbins))[:, None]).ravel()
                return np.stack([np.bincount(flat, weights=np.repeat(gs[who], wide), minlength=size),
                                 np.bincount(flat, weights=np.repeat(hs[who], wide), minlength=size),
                                 np.bincount(flat, minlength=size)]).reshape(3, groups, wide, nbins)

            alive, hist = np.zeros(1, dtype=np.int64), histogram(np.arange(len(rows)), node, 1)
            for level in range(depth):
                gl, hl, cl = hist.cumsum(3)
                gt, ht, ct = gl[:, :, -1:], hl[:, :, -1:], cl[:, :, -1:]
                gain = (gl ** 2 / (hl + self.l2) + (gt - gl) ** 2 / (ht - hl + self.l2)
                        - gt ** 2 / (ht + self.l2))
                gain[(cl < self.leaf) | (ct - cl < self.leaf)] = -1.0
                gain = gain.reshape(len(alive), -1)
                best = gain.argmax(1)
                good = gain[np.arange(len(alive)), best] > 1e-3
                split = alive[good]
                if not len(split):
                    break
                column = np.full(slots, -1, dtype=np.int64)
                column[split], thr[split] = best[good] // nbins, best[good] % nbins
                feat[split] = cols[column[split]]
                moving = np.flatnonzero(column[node] >= 0)
                here = node[moving]
                node[moving] = 2 * here + 1 + (sub[moving, column[here]] > thr[here])
                if level + 1 == depth:
                    break
                # считаем только меньшую из двух ветвей: вторая = родитель минус она
                count, left = np.bincount(node, minlength=slots), 2 * split + 1
                small = np.where(count[left] <= count[left + 1], left, left + 1)
                group = np.full(slots, -1, dtype=np.int64)
                group[small] = np.arange(len(small))
                who = np.flatnonzero(group[node] >= 0)
                part = histogram(who, group[node[who]], len(small))
                rest, is_left = hist[:, good] - part, (small == left)[None, :, None, None]
                hist = np.stack([np.where(is_left, part, rest), np.where(is_left, rest, part)], 2).reshape(3, -1, wide, nbins)
                alive = np.stack([left, left + 1], 1).ravel()
            g_sum = np.bincount(node, weights=gs, minlength=slots)
            h_sum = np.bincount(node, weights=hs, minlength=slots)
            tree = (feat, thr, -g_sum / (h_sum + self.l2) * self.rate)
            self.forest.append(tree)
            raw += self._apply(B, tree)
        return self

    def _apply(self, B, tree):
        import numpy as np
        feat, thr, leaf = (np.asarray(part) for part in tree)
        node = np.zeros(len(B), dtype=np.int32)
        for _ in range(self.depth):
            f = feat[node]
            moving = np.flatnonzero(f >= 0)
            if not len(moving):
                break
            node[moving] = 2 * node[moving] + 1 + (B[moving, f[moving]] > thr[node[moving]])
        return leaf[node]

    def logits(self, X):
        """Пакетный прогноз (нужен numpy): логиты «понравится» для многих фото сразу."""
        import numpy as np
        X = np.asarray(X, dtype=np.float64)
        B = np.empty(X.shape, dtype=np.int32)
        for j in range(X.shape[1]):
            B[:, j] = np.searchsorted(self.edges[j], X[:, j], side="right")
        raw = np.full(len(X), self.base)
        for tree in self.forest:
            raw += self._apply(B, tree)
        return raw

    def logit(self, x):
        """Прогноз для одного фото на чистом Python."""
        total, cache = self.base, {}
        for feat, thr, leaf in self.forest:
            node = 0
            for _ in range(self.depth):
                f = feat[node]
                if f < 0:
                    break
                b = cache.get(f)
                if b is None:
                    b = cache[f] = bisect.bisect_right(self.edges[f], x[f])
                node = 2 * node + 1 + (b > thr[node])
            total += leaf[node]
        return total

    def state(self):
        return {"depth": self.depth, "base": self.base, "ref": {k: v for k, v in (getattr(self, "ref", None) or {}).items() if k != "_np"} or None,
                "edges": [[round(float(v), 6) for v in e] for e in self.edges],
                "forest": [[[int(v) for v in f], [int(v) for v in t], [round(float(v), 6) for v in l]]
                           for f, t, l in self.forest]}

    @classmethod
    def from_state(cls, state):
        model = cls(depth=state["depth"])
        model.base, model.edges = state["base"], state["edges"]
        model.ref = state.get("ref")
        model.forest = [(f, t, l) for f, t, l in state["forest"]]
        return model


class Model:
    """Ансамбль: ridge + нейросети + k ближайших соседей (+ деревья, если они прошли проверку)."""

    def __init__(self, data):
        self.d = data
        self.nets = [Net(state=s) for s in data["nets"]]
        self.gb = GBoost.from_state(data["gb"]) if data.get("gb") else None
        self._np = None
        self._emb_w = self._emb_mean = self._emb_std = None
        self._phone, self._near, self._gold, self._memory = None, {}, {}, None
        if self.gb is not None and self.gb.ref:
            try:
                import numpy as np
                self._np = np
                self.gb.ref["_np"] = (np.asarray(self.gb.ref["like"], dtype=np.float64),
                                      np.asarray(self.gb.ref["dislike"], dtype=np.float64))
                self._mean = np.asarray(self.gb.ref["mean"])
                self._std = np.asarray(self.gb.ref["std"])
            except ImportError:
                self._np = None

    def scale(self, feats):
        return [clamp((v - m) / s, -4.0, 4.0)
                for v, m, s in zip(feats, self.d["mean"], self.d["std"])]

    def emb_score(self, dhash):
        """Мнение «нейросети, которая видит содержимое фото» (или None: векторов нет)."""
        emb = self.d.get("emb")
        if not emb or dhash is None:
            return None
        if emb.get("deep"):
            return self._strong([dhash])[0]
        if self._emb_w is None and not self._emb_np():
            return None
        vec = EMB_VECS.get(dhash)
        if vec is None or vec.shape[0] != self._emb_w.shape[0]:      # векторы другой нейросети: ждём «Обучить»
            return None
        np = self._np
        z = np.clip((vec.astype(np.float32) - self._emb_mean) / self._emb_std, -4, 4)
        return self._with_near(emb, "emb", EMB_VECS, vec, clamp(float(z @ self._emb_w) + emb["bias"]))

    def phone_score(self, dhash):
        """То же мнение по векторам, посчитанным на самом телефоне (фото без вектора из Colab)."""
        state = self.d.get("emb2")
        vec = PHONE_VECS.get(dhash) if state and dhash is not None else None
        if vec is None or vec.shape[0] != len(state["w"]):
            return None
        import numpy as np
        if self._phone is None:
            self._phone = tuple(np.asarray(state[k], dtype=np.float32) for k in ("w", "mean", "std"))
        w, mean, std = self._phone
        z = np.clip((vec.astype(np.float32) - mean) / std, -4, 4)
        return self._with_near(state, "emb2", PHONE_VECS, vec, clamp(float(z @ w) + state["bias"]))

    def _with_near(self, state, key, vectors, vec, linear):
        """Добавить сходство с ближайшими лайками и дизлайками (если оно прошло проверку при обучении)."""
        near = state.get("near")
        if state.get("kern"):
            return self._with_kernel(state, key, vectors, vec, linear)
        if not near:
            return linear
        import numpy as np
        if key not in self._near:
            mean = np.asarray(state["mean"], dtype=np.float32)
            refs = []
            for side in ("like", "dislike"):
                rows = [vectors[h] for h in (int(x, 16) for x in near[side])
                        if h in vectors and vectors[h].shape == mean.shape]
                refs.append(near_unit(np.stack(rows), mean) if len(rows) >= NEAR_K else None)
            self._near[key] = (mean, *refs)
        mean, like, dislike = self._near[key]
        if like is None or dislike is None:
            return linear
        unit = near_unit(vec[None, :], mean)
        gap = float(near_top(unit @ like.T)[0] - near_top(unit @ dislike.T)[0])
        return clamp((1 - near["share"]) * linear + near["share"] * clamp(near["a"] * gap + near["b"]))

    def _with_kernel(self, state, key, vectors, vec, linear):
        """Мнение «островков вкуса»: на какие именно ваши лайки и дизлайки похоже фото."""
        import numpy as np
        kern = state["kern"]
        if key not in self._near:
            mean = np.asarray(state["mean"], dtype=np.float32)
            rows = [vectors.get(int(h, 16)) for h in kern["marks"]]
            whole = all(v is not None and v.shape == mean.shape for v in rows)
            self._near[key] = (mean, near_unit(np.stack(rows), mean) if whole else None,
                               np.asarray(kern["w"], dtype=np.float64))
        mean, marks, weights = self._near[key]
        if marks is None:                         # часть образцов пропала из базы: остаётся линейная часть
            return linear
        row = np.exp(kern["gamma"] * ((marks @ near_unit(vec[None, :], mean)[0]).astype(np.float64) - 1))
        return clamp((1 - kern["mix"]) * linear + kern["mix"] * clamp(float(row @ weights) + kern["bias"]))

    def top_extra(self, hashes):
        """Поправка к порядку лучших: сходство с 🔥."""
        return [GOLD_SHARE * v for v in self.golds(hashes)] if self.d.get("gold") else [0.0] * len(hashes)

    def golds(self, hashes):
        """Насколько каждое фото похоже на ваши 🔥, 0..10."""
        key = lambda h: (h, h in EMB_VECS, h in PHONE_VECS, h in DEEP_VECS)     # нейросеть досмотрела фото: мнение уже другое
        new = [h for h in dict.fromkeys(hashes) if key(h) not in self._gold]
        if new:
            seen = [self._heads(self.d["gold"][name], "gold_" + name, vectors, new)
                    for name, vectors in (("emb", strong_eyes(self.d["gold"].get("emb"))), ("emb2", PHONE_VECS))
                    if self.d["gold"].get(name)]
            for h, *own in zip(new, *seen):
                own = [v for v in own if v is not None]
                self._gold[key(h)] = sum(own) / len(own) if own else 0.0
        return [self._gold[key(h)] for h in hashes]

    def gold(self, dhash):
        return self.golds([dhash])[0]

    def _emb_np(self):
        try:
            import numpy as np
        except ImportError:
            return False
        emb = self.d["emb"]
        self._np = np
        self._emb_w = np.asarray(emb["w"], dtype=np.float32)
        self._emb_mean = np.asarray(emb["mean"], dtype=np.float32)
        self._emb_std = np.asarray(emb["std"], dtype=np.float32)
        return True

    def predict(self, feats, dhash=None):
        """Возвращает (оценка 0..10, неуверенность)."""
        score, doubt = self._predict_seen(feats, dhash)
        return self._with_third([score], [dhash])[0], doubt

    def _with_third(self, scores, hashes):
        """Последнее слово третьей нейросети: поправка к общему баллу у тех фото, которые она видела."""
        state = self.d.get("third")
        if not state or not THIRD_VECS:
            return scores
        return add_third(scores, {i: v for i, v in enumerate(self._heads(state, "third", THIRD_VECS, hashes)) if v is not None}, state["share"])

    def _predict_seen(self, feats, dhash):
        """Балл без третьей нейросети."""
        score, doubt = self._predict_base(feats)
        opinions = {key: member(dhash) for key, member in (("emb", self.emb_score), ("emb2", self.phone_score))
                    if (self.d.get(key) or {}).get("share")}
        both = (self.d.get("emb") or {}).get("both")
        if both and opinions.get("emb") is not None and opinions.get("emb2") is not None:
            opinion = both["w"] * opinions["emb"] + (1 - both["w"]) * opinions["emb2"]
            return clamp((1 - both["share"]) * score + both["share"] * opinion), doubt
        for key, opinion in opinions.items():     # видела только одна сеть
            if opinion is not None:
                share = self.d[key]["share"]
                return clamp((1 - share) * score + share * opinion), doubt
        old = self.d.get("emb2old")
        opinion = self._heads(old, "old", CENTER_VECS, [dhash])[0] if old and dhash is not None else None
        if opinion is not None:
            return clamp((1 - old["share"]) * score + old["share"] * opinion), doubt
        return score, doubt

    def predict_many(self, feats, hashes):
        """То же, что predict для каждого фото, но пачкой: в несколько раз быстрее. Нужен numpy."""
        import numpy as np
        d = self.d
        X = np.asarray(feats, dtype=np.float64)
        z = np.clip((X - np.asarray(d["mean"])) / np.asarray(d["std"]), -4.0, 4.0)
        ridge = d["bias"] + z @ np.asarray(d["ridge"], dtype=np.float64)
        top = np.asarray(d["top"], dtype=np.int64)
        part = z[:, top]
        nets = [n.many(part) for n in self.nets]
        if self._memory is None:
            self._memory = tuple(np.asarray(c, dtype=np.float64) for c in zip(*d["memory"]))
        knn = knn_many(part * np.asarray(d["rel"], dtype=np.float64)[top], self._memory)
        parts = [ridge, sum(nets) / len(nets) if nets else ridge, knn]
        opinions = [ridge, knn, *nets]
        if self.gb is not None:
            trees = np.clip(d["gb_cal"][0] * gb_logits(self.gb, feats) + d["gb_cal"][1], 0.0, 10.0)
            parts.append(trees)
            opinions.append(trees)
        score = np.clip(sum(b * p for b, p in zip(d["blend"], parts)), 0.0, 10.0)
        doubt = np.std(opinions, axis=0)
        seen = {}
        for key, vectors in (("emb", EMB_VECS), ("emb2", PHONE_VECS)):
            if (d.get(key) or {}).get("share"):
                seen[key] = self._strong(hashes) if key == "emb" else self._heads(d[key], key, vectors, hashes)
        both, old = (d.get("emb") or {}).get("both"), d.get("emb2old")
        before = self._heads(old, "old", CENTER_VECS, hashes) if old else None
        for i in range(len(score)):
            got = [(key, own[i]) for key, own in seen.items() if own[i] is not None]
            if both and len(got) == 2:
                share, opinion = both["share"], both["w"] * got[0][1] + (1 - both["w"]) * got[1][1]
            elif got:
                share, opinion = d[got[0][0]]["share"], got[0][1]
            elif before and before[i] is not None:    # целиком ещё не посмотрено: верим прежнему взгляду
                share, opinion = old["share"], before[i]
            else:
                continue
            score[i] = clamp((1 - share) * score[i] + share * opinion)
        return list(zip(self._with_third(score.tolist(), hashes), doubt.tolist()))

    def _strong(self, hashes):
        """Мнение сильной нейросети. Фото без подробностей судит прежний судья, которому они не нужны."""
        state = self.d["emb"]
        out, old = self._heads(state, "emb", strong_eyes(state), hashes), state.get("old")
        rest = [i for i, v in enumerate(out) if v is None and hashes[i] in EMB_VECS] if old else []
        if rest:
            for i, v in zip(rest, self._heads(old, "emb_old", EMB_VECS, [hashes[i] for i in rest])):
                out[i] = v
        return out

    def _heads(self, state, key, vectors, hashes):
        """Мнение одной нейросети о пачке фото: [балл или None]."""
        import numpy as np
        size, out = len(state["w"]), [None] * len(hashes)
        rows = [i for i, h in enumerate(hashes) if h in vectors and vectors[h].shape[0] == size]
        if not rows:
            return out
        if state.get("near") and not state.get("kern"):      # модель старого образца: по одному
            one = self.emb_score if key == "emb" else self.phone_score
            for i in rows:
                out[i] = one(hashes[i])
            return out
        X = np.stack([vectors[hashes[i]] for i in rows]).astype(np.float32)
        w, mean, std = (np.asarray(state[k], dtype=np.float32) for k in ("w", "mean", "std"))
        value = np.clip(np.clip((X - mean) / std, -4, 4) @ w + state["bias"], 0.0, 10.0).astype(np.float64)
        kern = state.get("kern")
        if kern:
            self._with_kernel(state, key, vectors, X[0], 0.0)            # готовит образцы
            _mean, marks, weights = self._near[key]
            if marks is not None:
                K = np.exp(kern["gamma"] * (near_unit(X, mean) @ marks.T - 1)).astype(np.float64)
                value = np.clip((1 - kern["mix"]) * value
                                + kern["mix"] * np.clip(K @ weights + kern["bias"], 0.0, 10.0), 0.0, 10.0)
        for i, v in zip(rows, value.tolist()):
            out[i] = v
        return out

    def sees(self, dhash):
        """Есть ли у прогноза мнение нейросети об этом фото."""
        return bool(self.d.get("emb") and dhash in EMB_VECS or self.d.get("emb2") and dhash in PHONE_VECS
                    or self.d.get("third") and dhash in THIRD_VECS or self.d.get("emb2old") and dhash in CENTER_VECS)

    def _predict_base(self, feats):
        d = self.d
        z = self.scale(feats)
        ridge = d["bias"] + dot(d["ridge"], z)
        sub = [z[i] for i in d["top"]]
        nets = [n.predict(sub) for n in self.nets]
        knn = knn_predict(weigh(z, d["rel"], d["top"]), d["memory"])
        parts = [ridge, sum(nets) / len(nets) if nets else ridge, knn]
        opinions = [ridge, knn, *nets]
        if self.gb is not None and (self._np is not None or not self.gb.ref):
            row = list(feats)
            if self.gb.ref:                                   # сходство с вашими лайками и дизлайками
                row += sim_features(self.gb.ref, [feats])[0].tolist()
            trees = clamp(d["gb_cal"][0] * self.gb.logit(row) + d["gb_cal"][1])
            parts.append(trees)
            opinions.append(trees)
            score = dot(d["blend"], parts)
        elif self.gb is not None:                             # numpy нет: деревья пропускаем, доли остальных пересчитываем
            base = sum(d["blend"][:3]) or 1.0
            score = dot([b / base for b in d["blend"][:3]], parts)
        else:
            score = dot(d["blend"], parts)
        avg = sum(opinions) / len(opinions)
        doubt = math.sqrt(sum((o - avg) ** 2 for o in opinions) / len(opinions))
        return clamp(score), doubt

    def explain(self, feats, count=2):
        """Какие свойства тянут оценку вверх и вниз (по линейной части)."""
        groups = {}
        for name, w, z in zip(NAMES, self.d["ridge"], self.scale(feats)):
            groups[name] = groups.get(name, 0.0) + w * z
        ranked = sorted(groups.items(), key=lambda kv: kv[1])
        up = [n for n, v in reversed(ranked[-count:]) if v > 0.05]
        down = [n for n, v in ranked[:count] if v < -0.05]
        return up, down


def load_model(store):
    data = store.get("model")
    if data and data.get("emb"):
        try:
            emb_vectors(store)
        except Exception:
            pass
    if data and data.get("emb2"):
        try:
            phone_vectors(store, data.get("view") or "center")
        except Exception:
            pass
    if data and data.get("third"):
        try:
            third_vectors(store)
        except Exception:
            pass
    try:
        center_vectors(store, data or {})
    except Exception:
        pass
    return Model(data) if data and data.get("ver") == FEATURE_VERSION else None


def load_samples(store, quick=False):
    """Оценки с весами: контраст × свежесть × баланс классов.

    Раньше брались только последние 2500 оценок, и при большой базе старые оценки
    (папки Liked/Disliked, первые сессии) выпадали: модель училась на одних «спорных»
    кадрах из активного обучения, а метрика на них падала. Теперь полное обучение
    видит до MAX_TRAIN оценок, а быстрое — равномерную по содержимому выборку из всех.
    """
    rows = store.db.execute(
        "SELECT feats,score,ts,dhash,origin FROM ratings "
        "WHERE ver=? ORDER BY ts DESC LIMIT ?",
        (FEATURE_VERSION, MAX_TRAIN)).fetchall()
    if quick and len(rows) > MAX_TRAIN_QUICK:
        share = MAX_TRAIN_QUICK / len(rows)       # выбор по содержимому: устойчив к новым оценкам
        rows = [r for r in rows if zlib.crc32(str(r[3]).encode()) % 10000 < share * 10000]
    newest = max((r[2] or 0 for r in rows), default=0)
    liked = sum(r[1] >= LIKE_LINE for r in rows)
    disliked = len(rows) - liked
    samples = []
    for blob, score, ts, hsh, origin in rows:
        weight = 2.0 if score >= STRONG_PLUS or score <= STRONG_MINUS else 1.0
        # по времени, а не по числу запусков панели: иначе за неделю перезапусков старый вкус почти стирался
        weight *= max(0.7, 0.5 ** (max(0.0, (newest or 0) - (ts or 0)) / (365 * 86400)))
        side = liked if score >= LIKE_LINE else disliked
        if liked and disliked:
            weight *= clamp(math.sqrt(len(rows) / (2 * side)), 0.7, 2.0)
        if origin == "import":
            weight *= 0.7          # оценка из папки грубее вашей личной
        elif origin == "grid":
            weight *= 0.6          # «не отметил в сетке» слабее осознанного дизлайка
        samples.append((unpack(blob), float(score), weight, int(hsh, 16)))
    random.Random(0).shuffle(samples)     # в памяти «соседей» нужны все классы
    return samples


def bit_count(values):
    """Сколько единичных бит в каждом 64-битном числе (numpy)."""
    import numpy as np
    if hasattr(np, "bitwise_count"):
        return np.bitwise_count(values)
    table = np.asarray([bin(i).count("1") for i in range(256)], dtype=np.uint8)
    return table[values.view(np.uint8).reshape(-1, 8)].sum(1)


def make_folds(samples, k):
    """Дубли и серии кладём в один фолд, иначе точность будет «нарисованной»."""
    try:
        import numpy as np
    except ImportError:
        np = None
    if np is not None:                            # то же самое, но сравнение сразу со всеми: в десятки раз быстрее
        known, kinds, folds, n = np.zeros(len(samples), dtype=np.uint64), [], [], 0
        for _, _, _, hsh in samples:
            close = bit_count(known[:n] ^ np.uint64(hsh)) <= DUP_DISTANCE
            first = int(close.argmax()) if n else 0
            if n and close[first]:
                folds.append(kinds[first])
                continue
            fold = zlib.crc32(str(hsh).encode()) % k
            known[n] = hsh
            kinds.append(fold)
            folds.append(fold)
            n += 1
        return folds
    leaders, folds = [], []
    for _, _, _, hsh in samples:
        for leader, fold in leaders:
            if hamming(hsh, leader) <= DUP_DISTANCE:
                folds.append(fold)
                break
        else:
            # Фолд зависит от содержимого фото, а не от порядка оценок: новые оценки
            # не перетасовывают старые, поэтому метрики разных обучений сопоставимы.
            fold = zlib.crc32(str(hsh).encode()) % k
            leaders.append((hsh, fold))
            folds.append(fold)
    return folds


def top_features(rel, count=32):
    return heapq.nlargest(count, range(len(rel)), key=rel.__getitem__)


SPREAD_FROM = 1500                  # с какого числа оценок выгодно считать на нескольких ядрах
GB_TREES = 400                      # деревьев при полном обучении (быстрое — 100)


SIM_REF_CAP = 1000                  # сколько лайков и дизлайков хранить как «память» для признаков сходства
SIM_COLUMNS = 5


def _sim_norm(ref, rows):
    """Стандартизованные признаки → единичные векторы (numpy)."""
    import numpy as np
    z = np.clip((np.asarray(rows, dtype=np.float64) - np.asarray(ref["mean"])) / np.asarray(ref["std"]), -4, 4)
    norm = np.linalg.norm(z, axis=1, keepdims=True)
    return z / np.maximum(norm, 1e-9)


def _sim_columns(query, likes, dislikes):
    """5 признаков: ближайший лайк, средний из 5 ближайших лайков, то же для дизлайков и разница."""
    import numpy as np
    sl, sd = (np.partition(query @ known.T, -5, axis=1)[:, -5:] for known in (likes, dislikes))
    top_l, top_d = sl.mean(1), sd.mean(1)
    return np.c_[sl.max(1), top_l, sd.max(1), top_d, top_l - top_d]


def sim_features(ref, rows):
    """Сходство фото с вашими лайками и дизлайками (память модели). Нужен numpy."""
    import numpy as np
    cache = ref.get("_np")
    if cache is None:
        cache = ref["_np"] = (np.asarray(ref["like"], dtype=np.float64), np.asarray(ref["dislike"], dtype=np.float64))
    return _sim_columns(_sim_norm(ref, rows), *cache)


def gb_fit(feats, y, wt, indexes, trees):
    """Обучить деревья на выбранных оценках: «нравится» (≥5,5) против явных «не нравится» (≤3,5).

    Кроме числовых признаков деревья получают сходство с вашими лайками и дизлайками. Для обучающих фото оно
    считается по другой половине оценок (фото не сравнивается само с собой): так проверка остаётся честной.
    """
    import numpy as np
    idx = [i for i in indexes if y[i] >= LIKE_LINE or y[i] <= STRONG_MINUS]
    pos = sum(wt[i] for i in idx if y[i] >= LIKE_LINE)
    neg = sum(wt[i] for i in idx if y[i] < LIKE_LINE)
    if sum(y[i] >= LIKE_LINE for i in idx) < 20 or sum(y[i] < LIKE_LINE for i in idx) < 20:
        return None
    scale = neg / pos                                  # классы уравновешены по весу
    rows = np.asarray([feats[i] for i in idx], dtype=np.float64)
    labels = np.asarray([1 if y[i] >= LIKE_LINE else 0 for i in idx])
    ref = {"mean": rows.mean(0).tolist(), "std": np.maximum(rows.std(0), 1e-6).tolist()}
    unit = _sim_norm(ref, rows)
    half = np.arange(len(idx)) % 2 == 0
    extra = np.zeros((len(idx), SIM_COLUMNS))
    for mine, other in ((half, ~half), (~half, half)):
        likes, dislikes = unit[other & (labels == 1)], unit[other & (labels == 0)]
        if len(likes) < 5 or len(dislikes) < 5:
            return None
        extra[mine] = _sim_columns(unit[mine], likes, dislikes)
    keep_l, keep_d = np.flatnonzero(labels == 1), np.flatnonzero(labels == 0)
    keep_l = keep_l[:: max(1, -(-len(keep_l) // SIM_REF_CAP))]
    keep_d = keep_d[:: max(1, -(-len(keep_d) // SIM_REF_CAP))]
    ref["like"] = np.round(unit[keep_l], 3).tolist()
    ref["dislike"] = np.round(unit[keep_d], 3).tolist()
    # полное обучение: деревья глубже и мельче шаг (на ваших данных +0,9 пункта); быстрое — компактнее
    params = dict(depth=5, rate=0.04, leaf=30) if trees >= 300 else dict(depth=4, rate=0.1, leaf=40)
    model = GBoost(trees=trees, **params).fit(
        np.c_[rows, extra], labels.astype(float),
        [wt[i] * (scale if y[i] >= LIKE_LINE else 1.0) for i in idx])
    model.ref = ref
    return model


def gb_logits(model, rows):
    """Пакетный прогноз деревьев с признаками сходства."""
    import numpy as np
    rows = np.asarray(rows, dtype=np.float64)
    return model.logits(np.c_[rows, sim_features(model.ref, rows)])


HELPERS = {"off": False}            # помощник не справился: дальше считаем без них, чтобы не ждать каждый раз
THREAD_VARS = ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS")
THREAD_TEST = """
import time, numpy as np
a = np.random.default_rng(0).normal(size=(1500, 1500))
best = 9e9
for _ in range(3):
    began = time.perf_counter()
    np.linalg.solve(a.T @ a + 1500 * np.eye(1500), a[0])
    best = min(best, time.perf_counter() - began)
print(best)
"""


def free_cores():
    try:
        return len(os.sched_getaffinity(0))
    except (AttributeError, OSError):
        return os.cpu_count() or 1


def tune_threads(store):
    """Сколько потоков дать матрицам. numpy берёт все ядра, но медленные ядра телефона часто только тормозят быстрые.

    Измеряется один раз. Вызывать надо до первого import numpy: потом число потоков уже не изменить."""
    if "numpy" in sys.modules or any(os.environ.get(name) for name in THREAD_VARS):
        return
    cores, saved = free_cores(), store.get("matrix_threads") or {}
    if str(cores) not in saved:
        set_status("Подбираю самую быструю настройку счёта для этого телефона (один раз)…")
        took = {}
        for threads in sorted(n for n in {1, 2, 3, 4, 6, cores} if n <= cores):
            try:
                out = subprocess.run([sys.executable, "-c", THREAD_TEST], capture_output=True, text=True, timeout=60,
                                     env={**os.environ, **dict.fromkeys(THREAD_VARS, str(threads))})
                took[threads] = float(out.stdout)
            except (OSError, ValueError, subprocess.SubprocessError):
                pass
        best = min(took.values(), default=0)
        saved[str(cores)] = next((n for n, seconds in took.items() if seconds <= 1.05 * best), 0)
        store.put("matrix_threads", saved)
    if saved[str(cores)]:
        os.environ.update(dict.fromkeys(THREAD_VARS, str(saved[str(cores)])))


def spread(jobs, big=True):
    """Ответы независимых расчётов по порядку. Тяжёлые (big) считаются сразу на нескольких ядрах.

    Если система остановила помощника или он завис, его часть считается здесь: ответ будет в любом случае."""
    hands = min(4, free_cores() - 1, len(jobs)) if big and hasattr(os, "fork") and not HELPERS["off"] else 1
    if hands < 2:
        return [job() for job in jobs]
    out, pipes, began = {}, {}, time.time()
    for hand in range(1, hands):
        try:
            read, write = os.pipe()
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")           # Python предупреждает о потоках numpy: после fork они создаются заново
                pid = os.fork()
        except OSError:
            break
        if not pid:                                       # помощник: посчитал, отдал ответ, исчез
            try:
                os.closerange(3, write)                   # замок задачи и база остаются только у главного
                os.closerange(write + 1, 1024)
                with os.fdopen(write, "wb") as pipe:
                    pipe.write(pickle.dumps({n: jobs[n]() for n in range(hand, len(jobs), hands)}))
            finally:
                os._exit(0)
        os.close(write)
        pipes[hand] = (pid, read)
    try:
        for n in range(0, len(jobs), hands):
            out[n] = jobs[n]()
        limit = time.time() + 30 + 2 * (time.time() - began)
        for _pid, read in pipes.values():
            got = b""
            while select.select([read], [], [], max(0.0, limit - time.time()))[0]:
                part = os.read(read, 1 << 20)
                if not part:
                    break
                got += part
            try:
                out.update(pickle.loads(got))
            except Exception:                             # помощник не ответил целиком
                HELPERS["off"] = True
    finally:
        for pid, read in pipes.values():
            os.close(read)
            with contextlib.suppress(OSError):
                os.kill(pid, signal.SIGKILL)
            with contextlib.suppress(OSError):
                os.waitpid(pid, 0)
    return [out[n] if n in out else jobs[n]() for n in range(len(jobs))]


def gb_cross_check(feats, y, wt, folds, used, trees, final=False):
    """Прогноз деревьев «вслепую» по тем же фолдам, что и у остальных: (калибровка, прогнозы, деревья на всех оценках).

    Последние нужны только готовой модели (final): они считаются заодно, пока другие ядра заняты проверкой."""
    def fold_logits(fold):
        model = gb_fit(feats, y, wt, [i for i in range(len(y)) if folds[i] != fold], trees)
        return None if model is None else gb_logits(model, [feats[i] for i in range(len(y)) if folds[i] == fold]).tolist()

    def everything():
        model = gb_fit(feats, y, wt, list(range(len(y))), trees)
        return model.state() if model else None

    jobs = [functools.partial(fold_logits, fold) for fold in used] + ([everything] if final else [])
    got = spread(jobs, len(y) >= SPREAD_FROM)
    state, logits = got.pop() if final else None, [0.0] * len(y)
    if None in got:
        return None, None, None
    for fold, values in zip(used, got):
        for i, value in zip((i for i in range(len(y)) if folds[i] == fold), values):
            logits[i] = value
    # логит → шкала 0..10 прямой подгонкой (два числа), чтобы смешивать с остальными участниками
    total = sum(wt)
    mean_x = sum(w * x for w, x in zip(wt, logits)) / total
    mean_y = sum(w * t for w, t in zip(wt, y)) / total
    var = sum(w * (x - mean_x) ** 2 for w, x in zip(wt, logits))
    if var <= 1e-9:
        return None, None, None
    slope = sum(w * (x - mean_x) * (t - mean_y) for w, x, t in zip(wt, logits, y)) / var
    if slope <= 0:                                     # деревья не угадывают даже направление
        return None, None, None
    cal = [slope, mean_y - slope * mean_x]
    return cal, [clamp(cal[0] * x + cal[1]) for x in logits], state


SERIES_SIMILAR = 0.94           # векторы ближе этого = почти тот же кадр серии (в «Лучших» не подряд)
EMB_VECS: dict = {}              # отпечаток фото (int) → вектор из нейросети (numpy float32)
_EMB_COUNT = [-1]


def top_up(store, table, known, mark, model=None):
    """Дочитать в словарь векторы, которых в нём ещё нет. mark: какая база, сколько в таблице строк и какая последняя.

    Раньше после каждой задачи перечитывалась вся таблица, а словарь на это время пустел: его читают и другие потоки."""
    import numpy as np
    count, last = store.db.execute(f"SELECT COUNT(*),COALESCE(MAX(rowid),0) FROM {table}").fetchone()
    now, before = (store.path, table, count, last), mark[0]
    if now == before and (known or not count):
        return known

    def read(after):
        out, rows = {}, 0
        for hsh, blob, kind in store.db.execute(f"SELECT dhash,vec,{'model' if model else 'NULL'} FROM {table} WHERE rowid>?", (after,)):
            rows += 1
            try:
                if blob and kind == model:
                    out[int(hsh, 16)] = np.frombuffer(blob, dtype=np.float16)   # float16: 100 тыс. фото ≈ 150 МБ памяти
            except (ValueError, TypeError):
                continue
        return out, rows
    if known and isinstance(before, tuple) and before[:2] == now[:2] and last > before[3]:
        fresh, rows = read(before[3])
        if count == before[2] + rows - sum(code in known for code in fresh):      # строки добавились или обновились, пропавших нет
            known.update(fresh)
            mark[0] = now
            return known
    fresh, _rows = read(0)
    for code in [code for code in known if code not in fresh]:
        known.pop(code, None)
    known.update(fresh)
    mark[0] = now
    return known


def emb_vectors(store):
    """Загрузить векторы фото из базы (дочитываются только новые). Нужен numpy."""
    try:
        import numpy  # noqa: F401
    except ImportError:
        EMB_VECS.clear()
        return EMB_VECS
    deep_vectors(store)
    return top_up(store, "photo_vectors", EMB_VECS, _EMB_COUNT)


DEEP_VECS: dict = {}             # отпечаток фото (int) → подробности: что сильная нейросеть видит за несколько слоёв до итога
DEEP_BYTES = 2 * (768 + 256)     # столько отдаёт сильная нейросеть: обычный вектор и за ним подробности
_DEEP_COUNT = [-1]


def deep_vectors(store):
    return top_up(store, "deep_vectors", DEEP_VECS, _DEEP_COUNT)


THIRD_VECS: dict = {}            # отпечаток фото (int) → вектор третьей нейросети
_THIRD_COUNT = [-1]


def third_vectors(store):
    return top_up(store, "third_vectors", THIRD_VECS, _THIRD_COUNT)


def split_strong(blob):
    """Ответ сильной нейросети: (обычный вектор, подробности). Второе бывает пустым."""
    return (blob[:768 * 2], blob[768 * 2:]) if len(blob) == DEEP_BYTES else (blob, b"")


class DeepEyes:
    """Вектор сильной нейросети вместе с подробностями, с виду обычный словарь векторов."""

    def __contains__(self, dhash):
        return dhash in DEEP_VECS and dhash in EMB_VECS

    def __len__(self):
        return min(len(DEEP_VECS), len(EMB_VECS))

    def __getitem__(self, dhash):
        import numpy as np
        return np.concatenate([EMB_VECS[dhash], DEEP_VECS[dhash]])

    def get(self, dhash, default=None):
        return self[dhash] if dhash in self else default


EMB_DEEP = DeepEyes()


def strong_eyes(state):
    """Какими векторами пользуется этот судья: обычными или вместе с подробностями."""
    return EMB_DEEP if (state or {}).get("deep") else EMB_VECS


PHONE_VECS: dict = {}            # отпечаток фото (int) → вектор MobileCLIP, посчитанный на телефоне
_PHONE_COUNT = [-1]
CENTER_VECS: dict = {}           # прежний взгляд (средний квадрат) для фото, которые целиком ещё не посмотрены


# Как нейросеть телефона видит фото. center: только средний квадрат (у вертикального фото треть кадра, голова или ноги,
# пропадает). whole: фото целиком с полями. Векторы разные, поэтому лежат отдельно, и вид записан в самой модели.
PHONE_TABLES = {"center": "phone_vectors", "whole": "whole_vectors"}


def phone_view(store):
    """Каким видом пользуется нынешняя модель."""
    view = store.get("phone_view")
    return view if view in PHONE_TABLES else "center"


def save_model(store, data):
    store.put("model", data)
    store.put("phone_view", (data or {}).get("view") or "center")
    store.put("deep", bool(((data or {}).get("emb") or {}).get("deep")))
    store.put("model_stamp", (data or {}).get("stamp"))      # по ней сборщик видит, что модель новая


def eye(engine, view):
    """Та же нейросеть, но смотрит фото другим видом."""
    if view == "center":
        return engine
    twin = copy.copy(engine)
    twin.whole, twin.MODEL_ID = True, f"{engine.MODEL_ID}/{view}"
    return twin


def read_vectors(store, view):
    import numpy as np
    found = {}
    wanted = VisionEngine.MODEL_ID + ("" if view == "center" else f"/{view}")
    for hsh, blob in store.db.execute(f"SELECT dhash,vec FROM {PHONE_TABLES[view]} WHERE length(vec)>0 AND model=?", (wanted,)):
        try:
            found[int(hsh, 16)] = np.frombuffer(blob, dtype=np.float16)
        except (ValueError, TypeError):
            continue
    return found


def phone_vectors(store, view=None):
    """Векторы, посчитанные на телефоне. Хранятся отдельно: с векторами из Colab их смешивать нельзя."""
    try:
        import numpy as np  # noqa: F401
    except ImportError:
        PHONE_VECS.clear()
        return PHONE_VECS
    view = view if view in PHONE_TABLES else phone_view(store)
    return top_up(store, PHONE_TABLES[view], PHONE_VECS, _PHONE_COUNT, VisionEngine.MODEL_ID + ("" if view == "center" else f"/{view}"))


def night_active(store):
    """Идёт «Ночная учёба»: времени много, поэтому смотрим все оценённые и всю галерею, а не часть."""
    return bool((store.get("night") or {}).get("stage"))


def rated_for_vectors(store, done, everything=None):
    """Оценённые фото, которым нужен вектор: последние оценки и постоянная выборка из остальных."""
    db, paths = store.db, {}
    for hsh, path in db.execute(
            "SELECT r.dhash,r.path FROM ratings r WHERE r.dhash!='' AND r.path!='' UNION ALL "
            "SELECT p.dhash,p.path FROM photos p WHERE p.dhash IN (SELECT dhash FROM ratings)"):
        paths.setdefault(hsh, []).append(path)
    recent = {r[0] for r in db.execute(
        "SELECT dhash FROM ratings WHERE dhash!='' ORDER BY ts DESC LIMIT ?", (VEC_RECENT,))}
    # порядок случайный, но постоянный: доля лайков в выборке такая же, как у вас
    order = sorted(paths, key=lambda h: (h not in recent, zlib.crc32(h.encode())))
    everything = night_active(store) if everything is None else everything
    enough = len(paths) if everything else max(VEC_RATED, len(paths) * 2 // 5) - len(done & set(paths))
    todo = {}
    for h in order:                               # недавние идут первыми. Удалённые файлы место в выборке не занимают
        if len(todo) >= enough and h not in recent:
            break
        if h not in done and any(os.path.isfile(p) for p in paths[h]):
            todo[h] = paths[h]
    return todo, set(paths)


def phone_vector_targets(store):
    """Каким фото ещё нужен вектор: (оценённые, остальные). Оценённые первыми: без них нечему учиться.

    Остальные: новые, ещё без рейтинга, и PHONE_TOP лучших. Вся галерея заняла бы сутки, а низ рейтинга
    вы всё равно не увидите."""
    db = store.db
    done = {r[0] for r in db.execute(f"SELECT dhash FROM {PHONE_TABLES[phone_view(store)]}")}
    rated, all_rated = rated_for_vectors(store, done)
    night, model = night_active(store), store.get("model") or {}
    emb, lacking = model.get("emb"), bool(model.get("emb")) and not model.get("emb2")
    if not night and not lacking and len(rated) < VEC_DAY and len(done & all_rated) >= 300:
        rated = {}                                # пара уроков: подождут, пока накопится, или до ночи
    # Второй вектор фото с вектором ViT-L-14 нужен, только если проверка показала, что вдвоём сети точнее.
    # Днём его не считаем вовсе: рейтинг меняется после каждого обучения, и в «лучших» всегда новые сотни фото.
    if emb and not (night and emb.get("both")):
        done |= {r[0] for r in db.execute("SELECT dhash FROM photo_vectors")}
    limit = None if night else PHONE_TOP
    scores, fresh, known = load_scores(store), {}, {}
    for hsh, path in db.execute("SELECT dhash,path FROM photos WHERE feats IS NOT NULL AND dhash!='' "
                                "ORDER BY mtime DESC"):       # новые (из парсера) раньше старых
        if hsh not in all_rated:
            (known if path in scores else fresh).setdefault(hsh, []).append(path)
    top = sorted(known, key=lambda h: -max(scores[p][0] for p in known[h]))[:limit]
    rest = {h: fresh[h] for h in list(fresh)[:limit] if h not in done and h not in known}
    rest.update((h, known[h]) for h in top if h not in done)
    return rated, rest


def center_vectors(store, data):
    """После перехода на «фото целиком»: векторы прежнего взгляда там, где новых ещё нет. Иначе тысячи уже просмотренных фото
    разом остались бы без мнения нейросети. Держим и образцы, по которым прежний судья сравнивает."""
    old = data.get("emb2old")
    if not old:
        CENTER_VECS.clear()
    elif not CENTER_VECS:
        marks = {int(h, 16) for h in (old.get("kern") or {}).get("marks", ())}
        CENTER_VECS.update((h, vec) for h, vec in read_vectors(store, "center").items() if h in marks or h not in PHONE_VECS)
    return CENTER_VECS


def view_spare(store):
    """Сколько фото можно не досмотреть перед переходом: новые оценки идут всё время, ждать каждую незачем."""
    return max(50, store.db.execute("SELECT COUNT(DISTINCT dhash) FROM ratings").fetchone()[0] // 20)


def view_targets(store):
    """Что посмотреть целиком для проверки: выборка оценённых и лучшие новые. Пусто: проверка закончена или не нужна."""
    db, check = store.db, store.get("view_check") or {}
    total = db.execute("SELECT COUNT(DISTINCT dhash) FROM ratings WHERE dhash!=''").fetchone()[0]
    won = bool(check.get("win"))
    if phone_view(store) == "whole" or total < VIEW_FROM or check and not won and total < check["rated"] * 1.5:
        return {}
    done = {r[0] for r in db.execute("SELECT dhash FROM whole_vectors")}
    out, all_rated = rated_for_vectors(store, done, everything=won)
    scores, known = load_scores(store), {}
    for hsh, path in db.execute("SELECT dhash,path FROM photos WHERE feats IS NOT NULL AND dhash!=''"):
        if path in scores and hsh not in all_rated:
            known.setdefault(hsh, []).append(path)
    top = sorted(known, key=lambda h: -max(scores[p][0] for p in known[h]))[:PHONE_TOP if won else VIEW_TOP]
    return {**out, **{h: known[h] for h in top if h not in done}}


def choose_view(store, samples, y, wt, folds, used, final, verbose=False):
    """Каким видом учиться: сравниваем оба вслепую на одних и тех же ваших оценках."""
    view = phone_view(store)
    check = store.get("view_check") or {}
    if check.get("win") and view != "whole":               # победа уже есть: переходим, когда досмотрены ваши оценки
        return "whole" if len(view_targets(store)) <= view_spare(store) else view
    if view == "whole" or view_targets(store):
        return view
    total = store.db.execute("SELECT COUNT(DISTINCT dhash) FROM ratings WHERE dhash!=''").fetchone()[0]
    if check and total < check["rated"] * 1.5:            # уже проверяли, не помогло
        return view
    whole = read_vectors(store, "whole")
    center = read_vectors(store, "center")
    ids = [i for i, smp in enumerate(samples) if smp[3] in whole and smp[3] in center]
    if len(ids) < max(300, len(samples) // 3):            # сравнивать не на чем: вернёмся, когда оценок станет больше
        store.put("view_check", {"center": 0.5, "whole": 0.5, "n": len(ids), "rated": total, "win": False, "ts": time.time()})
        return view
    found = {}
    for name, vectors in (("center", center), ("whole", whole)):
        some = {samples[i][3]: vectors[samples[i][3]] for i in ids}
        own = emb_fit(samples, y, wt, folds, used, True, final, vectors=some)
        guess = [own["strict"][i] for i in ids] if own else [sum(y) / len(y)] * len(ids)
        found[name] = (sum(wt[i] * (g - y[i]) ** 2 for i, g in zip(ids, guess)), pair_rate(guess, [y[i] for i in ids]) or 0.5)
    win = found["whole"][0] < 0.995 * found["center"][0] and found["whole"][1] >= found["center"][1]
    store.put("view_check", {"center": round(found["center"][1], 4), "whole": round(found["whole"][1], 4),
                             "n": len(ids), "rated": total, "win": win, "ts": time.time()})
    if verbose:
        print(f"  фото целиком: {found['whole'][1]:.1%}, только центр: {found['center'][1]:.1%} "
              f"(на {len(ids)} оценках)", flush=True)
    if win and len(view_targets(store)) > view_spare(store):
        store.put("view_new", "look")                     # сравнивали на выборке; учиться целиком пока почти не на чем
        return view
    return "whole" if win else view


def view_line(store):
    """Строка про «фото целиком» для «Что с моделью»."""
    check = store.get("view_check")
    if phone_view(store) == "whole":
        return ("👁 Нейросеть смотрит фото целиком, а не только середину" + (
            f": на ваших оценках {check['center']:.1%} → {check['whole']:.1%}." if check else "."))
    if check and check["win"]:
        return (f"👁 Фото целиком нейросеть понимает лучше, чем середину: {check['center']:.1%} → {check['whole']:.1%} на ваших "
                f"оценках. Досматриваю так остальные, осталось {len(view_targets(store))}, потом перейду сама.")
    if check and check["whole"] == check["center"] == 0.5:      # нейросеть вкуса не добавляет ни так, ни так
        return ""
    if check:
        return (f"👁 Проверил взгляд на фото целиком: {check['whole']:.1%} против {check['center']:.1%} по середине. "
                "Модель от этого лучше не стала, оставил как было.")
    seen = store.db.execute("SELECT COUNT(*) FROM whole_vectors").fetchone()[0]
    left = len(view_targets(store)) if seen else 0
    return f"👁 Учусь смотреть фото целиком (голова и ноги тоже): осталось {left} фото, потом сравню на ваших оценках." if left else ""


def portion(store, until):
    """Смотреть ли дальше: время порции не вышло и никто не ждёт очереди."""
    return lambda: time.time() <= until and not store.get("hurry")


def phone_vector_index(app, seconds=PHONE_VEC_SECONDS, only=None):
    """Одна порция векторов на самом телефоне. Возвращает (посчитано, осталось оценённых, осталось остальных).

    only: {отпечаток: [пути]}, посмотреть именно эти фото."""
    import numpy as np
    engine, store = get_vision(app), app.store
    take_judged(store, Path(app.db_path).parent)
    view = phone_view(store)
    rated, rest = phone_vector_targets(store) if only is None else (only, {})
    trial = view_targets(store) if only is None else {}
    # днём проверка нового взгляда ждёт обычной работы; ночью идёт раньше остальной галереи: та за ночь не кончится
    groups = [(rated, view, 0), (trial, "whole", 1), (rest, view, 1)]
    if not night_active(store):
        groups[1:] = groups[:0:-1]
    started, made, left = time.time(), 0, [0, 0]
    more = portion(store, started + seconds)
    ready = {r[0]: r[1] for r in store.db.execute(
        "SELECT path,embedding FROM vision_embeddings WHERE model_id=?", (engine.MODEL_ID,))}
    total = sum(len(group) for group, _view, _kind in groups)
    before = 0
    for group, view, kind in groups:
        looker, table, buffer, work = eye(engine, view), PHONE_TABLES[view], [], []

        def flush():
            if buffer:
                with store.db:
                    store.db.executemany(f"INSERT OR REPLACE INTO {table} VALUES(?,?,?)", buffer)
                buffer.clear()
        for hsh, paths in group.items():
            path = next((p for p in paths if Path(p).is_file()), None)
            if path in ready and view == "center":
                buffer.append((hsh, np.frombuffer(ready[path], dtype=np.float32).astype(np.float16).tobytes(),
                               looker.MODEL_ID))
                made += 1
            elif path is not None:                # недоступный сейчас файл попробуем в другой раз
                work.append((hsh, path))
            elif group is trial:                  # а проверка из-за удалённых файлов ждать не должна
                buffer.append((hsh, b"", looker.MODEL_ID))
        flush()
        seen = 0
        for i, raw in _big_module().encode_ahead(looker, [w[1] for w in work], more):
            seen = i + 1
            if isinstance(raw, Exception):
                print(yellow(f"Вектор пропущен, {Path(work[i][1]).name}: {str(raw)[:100]}"))
                vec = b""                         # файл не читается: помечаем, чтобы не пробовать вечно
            else:
                vec = np.frombuffer(raw, dtype=np.float32).astype(np.float16).tobytes()
            buffer.append((work[i][0], vec, looker.MODEL_ID))
            made += bool(vec)
            if len(buffer) >= 20:
                flush()
                progress(before + seen, total, started, "Нейросеть смотрит фото")
        flush()
        left[kind] += len(work) - seen
        before += len(group)
        if group is trial and trial and seen == len(work):
            store.put("view_ready", True)         # можно сравнивать: панель запустит полное обучение
    return made, left[0], left[1]


def _big_module():
    """neiro_bigmodel.py рядом с панелью (по пути файла, как и парсер)."""
    import importlib.util
    if "neiro_bigmodel" not in sys.modules:
        spec = importlib.util.spec_from_file_location(
            "neiro_bigmodel", Path(__file__).resolve().parent / "neiro_bigmodel.py")
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        sys.modules["neiro_bigmodel"] = module
    return sys.modules["neiro_bigmodel"]


def big_vector_targets(store, third=False):
    """Что смотреть сильной нейросети: (оценённые для обучения, лучшие новые).

    Всю галерею незачем: она медленная. Третья быстрая, поэтому учится сразу на всех ваших оценках."""
    db, table, model_id = store.db, *(("third_vectors", _big_module().THIRD_ID) if third else ("photo_vectors", _big_module().MODEL_ID))
    done = {r[0] for r in db.execute(f"SELECT dhash FROM {table} WHERE model=?", (model_id,))}
    rated, all_rated = rated_for_vectors(store, done, everything=True if third else None)
    scores, hashes = load_scores(store), {}
    for path, hsh in db.execute("SELECT path,dhash FROM photos WHERE feats IS NOT NULL AND dhash!=''"):
        if path in scores and hsh not in all_rated:
            hashes.setdefault(hsh, []).append(path)
    limit = BIG_TOP if not night_active(store) else 3 * BIG_TOP if third else None
    top = sorted(hashes, key=lambda h: -max(scores[p][0] for p in hashes[h]))[:limit]
    return rated, {h: hashes[h] for h in top if h not in done}


def deep_targets(store):
    """Что сильная нейросеть видела до того, как научилась отдавать подробности: (оценённые, лучшие новые)."""
    db = store.db
    old = {r[0] for r in db.execute("SELECT dhash FROM photo_vectors WHERE length(vec)>0 AND model=? "
                                    "AND dhash NOT IN (SELECT dhash FROM deep_vectors)", (_big_module().MODEL_ID,))}
    if not old:
        return {}, {}
    rated, all_rated = rated_for_vectors(store, set(), everything=True)
    scores, rest = load_scores(store), {}
    for path, hsh in db.execute("SELECT path,dhash FROM photos WHERE feats IS NOT NULL AND dhash!=''"):
        if hsh in old and path in scores and hsh not in all_rated:
            rest.setdefault(hsh, []).append(path)
    top = sorted(rest, key=lambda h: -max(scores[p][0] for p in rest[h]))[:3 * BIG_TOP]
    return {h: paths for h, paths in rated.items() if h in old}, {h: rest[h] for h in top}


def choose_deep(store, samples, y, wt, folds, used, final, shoots, verbose=False):
    """Учить ли сильную нейросеть на подробностях: когда досмотрены ваши оценки и вслепую на них она не хуже."""
    have = [i for i, smp in enumerate(samples) if smp[3] in EMB_DEEP]
    if len(have) < vectors_needed(len(samples)):
        return False
    if store.get("deep"):
        return True
    check = store.get("deep_check") or {}
    if check and not check["win"] and len(samples) < 1.5 * check["rated"] or len(deep_targets(store)[0]) > view_spare(store):
        return False
    truth, rates = [y[i] for i in have], []
    for vectors in (EMB_VECS, EMB_DEEP):
        own = emb_fit(samples, y, wt, folds, used, True, final, vectors=vectors, shoots=shoots, spare=True)
        rates.append((pair_rate([own["strict"][i] for i in have], truth) or 0.5) if own else 0.5)
    win = rates[1] >= rates[0] - 0.001 and rates[1] > 0.56          # ничья в пользу подробностей: чужие оценки уже за них
    store.put("deep_check", {"short": round(rates[0], 4), "deep": round(rates[1], 4), "rated": len(samples), "n": len(have),
                             "win": win, "ts": time.time()})
    if verbose:
        print(f"  подробности сильной нейросети: {rates[0]:.1%} → {rates[1]:.1%} (на {len(have)} оценках)", flush=True)
    return win


def deep_line(store):
    """Строка про подробности для «Что с моделью»."""
    check = store.get("deep_check") or {}
    if store.get("deep"):
        return "🔬 Сильная нейросеть смотрит и на подробности кадра" + (
            f": на ваших оценках {check['short']:.1%} → {check['deep']:.1%}." if check else ".")
    if check and not check["win"]:
        return (f"🔬 Проверил подробности кадра: {check['deep']:.1%} против {check['short']:.1%} без них. "
                "Модель от этого лучше не стала, оставил как было.")
    if not _big_module().model_path().is_file():
        seen = store.db.execute("SELECT COUNT(*) FROM photo_vectors WHERE length(vec)>0").fetchone()[0]
        return ("🔬 Модель может видеть подробности кадра, для этого установите сильную нейросеть на телефон: "
                "«Ещё» → «Установить сильную нейросеть».") if seen >= 300 else ""
    left = len(deep_targets(store)[0])
    return (f"🔬 Сильная нейросеть научилась видеть подробности кадра. Ночью пересмотрит так ваши оценённые фото: "
            f"осталось {left}, потом модель переучится сама.") if left else ""


def big_vector_index(app, engine=None, seconds=PHONE_VEC_SECONDS, only=None):
    """Одна порция сильной нейросети. Пишет туда же, куда векторы из Colab: модель та же самая."""
    module, store = _big_module(), app.store
    other = store.db.execute("SELECT COUNT(*) FROM photo_vectors WHERE model!=?", (module.MODEL_ID,)).fetchone()[0]
    if other:                                     # на них держится нынешний прогноз: сами не удаляем
        raise RuntimeError(f"В базе {other} векторов другой нейросети из Colab. Сначала импортируйте файл "
                           "neiro_embeddings_L14.npz, он заменит их.")
    take_judged(store, Path(app.db_path).parent)
    rated, top = big_vector_targets(store) if only is None else (only, {})
    groups = [(rated, 0), (top, 1)]
    if (store.get("model") or {}).get("emb"):     # уже обучена на этих векторах: сначала свежие кандидаты
        groups.reverse()
    engine = engine or module.BigVision()
    if only is None and night_active(store):      # ночью важнее всего то, на чём модель учится
        again = deep_targets(store) if getattr(engine, "deep", None) is not None else ({}, {})
        groups = [(rated, 0), (again[0], 1), (top, 1), (again[1], 1)]
    started, made, left = time.time(), 0, [0, 0]
    work = []
    for group, kind in groups:
        for hsh, paths in group.items():
            path = next((p for p in paths if Path(p).is_file()), None)
            if path is not None:
                work.append((hsh, path, kind))
    seen = 0
    for i, vec in module.encode_ahead(engine, [w[1] for w in work], portion(store, started + seconds)):
        seen = i + 1
        if isinstance(vec, Exception):
            print(yellow(f"Вектор пропущен, {Path(work[i][1]).name}: {str(vec)[:100]}"))
            vec = b""
        hsh, (vec, deep) = work[i][0], split_strong(vec)
        with store.db:
            known = store.db.execute("SELECT length(vec) FROM photo_vectors WHERE dhash=?", (hsh,)).fetchone()
            if not known or not known[0]:
                store.db.execute("INSERT OR REPLACE INTO photo_vectors VALUES(?,?,?)", (hsh, vec, module.MODEL_ID))
            if deep or known and not vec:         # пустая запись: файл не читается, второй раз не пробуем
                store.db.execute("INSERT OR REPLACE INTO deep_vectors VALUES(?,?,?)", (hsh, deep, bool(known)))
        made += bool(vec)
        if seen % 5 == 0:
            progress(seen, len(work), started, "Сильная нейросеть смотрит фото")
    for _hsh, _path, kind in work[seen:]:
        left[kind] += 1
    return made, left[0], left[1]


def third_vector_index(app, engine=None, seconds=PHONE_VEC_SECONDS, only=None):
    """Одна порция третьей нейросети: сначала всё оценённое, на нём она учится, потом лучшие новые."""
    module, store = _big_module(), app.store
    rated, top = big_vector_targets(store, third=True) if only is None else (only, {})
    work = [(hsh, path, kind) for group, kind in ((rated, 0), (top, 1)) for hsh, paths in group.items()
            for path in [next((p for p in paths if Path(p).is_file()), None)] if path]
    if not work:
        return 0, 0, 0
    engine, started, made, seen = engine or module.ThirdVision(), time.time(), 0, 0
    for i, vec in module.encode_ahead(engine, [w[1] for w in work], portion(store, started + seconds)):
        seen = i + 1
        if isinstance(vec, Exception):            # пустая запись: файл не читается, второй раз не пробуем
            print(yellow(f"Вектор пропущен, {Path(work[i][1]).name}: {str(vec)[:100]}"))
            vec = b""
        with store.db:
            store.db.execute("INSERT OR REPLACE INTO third_vectors VALUES(?,?,?)", (work[i][0], vec, module.THIRD_ID))
        made += bool(vec)
        if seen % 20 == 0:
            progress(seen, len(work), started, "Третья нейросеть смотрит фото")
    left = [sum(kind == side for _hsh, _path, kind in work[seen:]) for side in (0, 1)]
    return made, left[0], left[1]


def third_line(store):
    """Строка про третью нейросеть для «Что с моделью»."""
    check, metrics = store.get("third_check") or {}, (store.get("model") or {}).get("metrics") or {}
    if (store.get("model") or {}).get("third"):
        return "👓 Третья нейросеть проверяет лучших" + (
            f": на ваших оценках {check['before']:.1%} → {check['after']:.1%}." if check.get("win") else f": доля {metrics.get('third') or 0:.0%}.")
    if check:
        return (f"👓 Третья нейросеть посмотрела ваши оценки, но точнее с ней не стало ({check['before']:.1%} → {check['after']:.1%}). "
                "Попробую снова при следующем обучении.")
    if not _big_module().third_path().is_file():
        return "👓 Можно добавить третью нейросеть: «Ещё» → «Установить третью нейросеть»."
    return "👓 Третья нейросеть установлена и смотрит ваши оценённые фото. Потом модель переучится сама."


def import_embeddings(store, path):
    """Прочитать файл векторов (npz, его делает tools/embed_photos.py). Только добавляет, ничего не удаляет."""
    import numpy as np
    with np.load(path, allow_pickle=False) as data:
        hashes, vecs = [str(h) for h in data["hashes"]], np.asarray(data["vecs"], dtype=np.float16)
        model = str(data["model"]) if "model" in data else ""
    if vecs.ndim != 2 or len(hashes) != len(vecs) or not len(hashes):
        raise ValueError("Файл векторов повреждён или пустой.")
    known = store.db.execute("SELECT vec, model FROM photo_vectors WHERE length(vec)>0 LIMIT 1").fetchone()
    replaced = bool(known) and (len(known[0]) != vecs.shape[1] * 2 or (model and known[1] and known[1] != model))
    rows = [(h.lower(), v.tobytes(), model) for h, v in zip(hashes, vecs)
            if len(h) == 16 and all(c in "0123456789abcdefABCDEF" for c in h)]
    if not rows:
        raise ValueError("В файле нет ни одного годного отпечатка фото.")
    with store.db:
        if replaced:          # другая нейросеть: старые векторы с новыми не смешиваются (их можно пересчитать)
            store.db.execute("DELETE FROM photo_vectors")
            store.db.execute("DELETE FROM deep_vectors")
            store.db.execute("DELETE FROM meta WHERE k='scores'")       # прежние баллы посчитаны по старым векторам
        store.db.executemany("INSERT OR REPLACE INTO photo_vectors VALUES(?,?,?)", rows)
    _EMB_COUNT[0] = -1
    return len(rows)


def fit_sums(X, y, w, rows=None, step=1500):
    """Суммы для взвешенной регрессии: (X'WX, X'Wy, X'W, вес, сумма y). X: таблица или функция «номера → строки».

    Порциями: копия всей матрицы телефону не по памяти. Корень из веса даёт произведение матрицы на саму себя:
    его numpy считает вдвое быстрее обычного."""
    import numpy as np
    rows = np.arange(len(y)) if rows is None else rows
    take = X if callable(X) else X.__getitem__
    size = take(rows[:1]).shape[1]
    total = [np.zeros((size, size)), np.zeros(size), np.zeros(size), 0.0, 0.0]
    for at in range(0, len(rows), step):
        here = rows[at:at + step]
        part, weight, target = take(here).astype(np.float64), w[here], w[here] * y[here]
        total[1] += part.T @ target
        total[2] += part.T @ weight
        part *= np.sqrt(weight)[:, None]
        total[0] += part.T @ part
        total[3] += float(weight.sum())
        total[4] += float(target.sum())
    return total


def ridge_solve(sums, lams):
    """Ridge по готовым суммам: [(коэффициенты, свободный член)] для каждой регуляризации."""
    import numpy as np
    square, target, ones, weight, summed = sums
    xm, ym, out = ones / weight, summed / weight, []
    a, b = square - weight * np.outer(xm, xm), target - weight * ym * xm
    for lam in lams:
        coef = np.linalg.solve(a + lam * np.eye(len(a)), b)
        out.append((coef, float(ym - xm @ coef)))
    return out


def linear_blind(X, yy, ww, fold, used, lams):
    """Прогнозы линейной части вслепую: {регуляризация: прогнозы}."""
    import numpy as np
    parts = {f: fit_sums(X, yy, ww, np.flatnonzero(fold == f)) for f in used}
    total = [sum(column) for column in zip(*parts.values())]
    out = {lam: np.full(len(yy), total[4] / total[3]) for lam in lams}
    for f, part in parts.items():
        here = fold == f
        train = [t - p for t, p in zip(total, part)]
        if train[3] > 1e-9 and here.any():
            for lam, (coef, bias) in zip(lams, ridge_solve(train, lams)):
                out[lam][here] = np.clip(X[here] @ coef + bias, 0, 10)
    return out


def near_unit(rows, mean):
    """Векторы относительно «среднего фото», единичной длины: так сходство заметнее."""
    import numpy as np
    rows = rows.astype(np.float32) - mean
    return rows / np.maximum(np.linalg.norm(rows, axis=1, keepdims=True), 1e-6)


def near_top(sims):
    """Среднее сходство с NEAR_K ближайшими в каждой строке."""
    import numpy as np
    return np.partition(sims, -NEAR_K, axis=1)[:, -NEAR_K:].mean(1)


def series_first(X):
    """Для каждого фото номер первого кадра той же серии (или свой)."""
    import numpy as np
    raw = X.astype(np.float32)
    raw /= np.maximum(np.linalg.norm(raw, axis=1, keepdims=True), 1e-6)
    first = np.arange(len(X))
    for at in range(0, len(X), 500):
        first[at:at + 500] = (raw[at:at + 500] @ raw.T > SERIES_SIMILAR).argmax(1)
    first = np.minimum(first, np.arange(len(X)))
    for i in range(len(X)):
        first[i] = first[first[i]]
    return first


SHOOT_MAX = 80                      # больше фото с одной страницы: это список тега, а не съёмка


def shoot_folds(store, samples, folds):
    """Съёмка целиком в одном фолде, для всех участников модели: (фолды, получилось ли).

    Раньше так проверялись только нейросети, а основа (признаки, деревья, соседи) узнавала соседние кадры той же съёмки.
    Её ошибка выходила нарисованной, и нейросети получали меньшую долю, чем заслужили: на съёмках целиком модель
    угадывала новые фото заметно хуже."""
    import numpy as np
    emb_vectors(store)
    phone_vectors(store)
    vectors = max((EMB_VECS, PHONE_VECS), key=lambda known: sum(smp[3] in known for smp in samples))
    have = [i for i, smp in enumerate(samples) if smp[3] in vectors]
    if len(have) < 300:
        return folds, False
    first = list(range(len(samples)))

    def root(i):
        while first[i] != i:
            first[i] = i = first[first[i]]
        return i

    def join(i, j):
        a, b = root(i), root(j)
        first[max(a, b)] = min(a, b)
    for n, lead in enumerate(series_first(np.stack([vectors[samples[i][3]] for i in have]))):
        join(have[n], have[lead])
    place, shoots = {smp[3]: i for i, smp in enumerate(samples)}, {}
    for hsh, shoot in store.db.execute("SELECT dhash,shoot FROM photo_shoot WHERE dhash IN (SELECT dhash FROM ratings)"):
        if int(hsh, 16) in place:
            shoots.setdefault(shoot, []).append(place[int(hsh, 16)])
    for group in shoots.values():
        for i in group[1:] if len(group) <= SHOOT_MAX else ():
            join(group[0], i)
    strict = [folds[root(i)] for i in range(len(samples))]
    if max(strict.count(f) for f in set(strict)) >= 0.5 * len(strict):      # почти всё «похоже»: такое деление бесполезно
        return folds, False
    return strict, True


def series_folds(X, fold):
    """Кадры одной серии — в один фолд: иначе проверка узнаёт соседний кадр, а не вкус."""
    import numpy as np
    strict = fold[series_first(X)]
    # почти всё «похоже» (однообразная база): такое деление бесполезно
    return strict if np.bincount(strict).max() < 0.5 * len(X) else fold


def kernel_blind(K, square, marks, yy, ww, fold, used, lams):
    """Прогнозы вслепую для нескольких регуляризаций сразу: {lam: прогнозы}.

    Образцы из проверяемого фолда не участвуют: лайков среди образцов больше, чем среди всех фото,
    и само попадание в образцы подсказывало бы ответ."""
    import numpy as np
    sums = lambda f: fit_sums(K, yy, ww, np.flatnonzero(fold == f))
    # Матрицы большие: в памяти только общая и одного фолда, а не всех пяти сразу (телефон).
    total = fit_sums(K, yy, ww, np.flatnonzero(np.isin(fold, used)))
    out = {lam: np.full(len(yy), total[4] / total[3]) for lam in lams}
    for f in used:
        gram_, target, ones, weight, summed = (t - p for t, p in zip(total, sums(f)))
        here = fold == f
        if weight <= 1e-9 or not here.any():
            continue
        avg, keep = summed / weight, np.flatnonzero(fold[marks] != f)
        gram_, near, side = gram_[np.ix_(keep, keep)], square[np.ix_(keep, keep)], (target - avg * ones)[keep]
        rows = K[np.ix_(here, keep)]
        for lam in lams:
            out[lam][here] = np.clip(rows @ np.linalg.solve(gram_ + lam * near, side) + avg, 0, 10)
    return out


def head_rows(X, mean, marks, gamma):
    import numpy as np
    unit = near_unit(X, mean)
    K = np.exp(gamma * (unit @ unit[marks].T - 1)).astype(np.float32)
    square = K[marks].astype(np.float64)
    square[np.diag_indices_from(square)] += 1e-3
    return K, square


def ignored_photos(store):
    """Отпечатки фото, которые вы видели в «Лучших», но не скачали и не оценили. Новые первыми."""
    return [int(r[0], 16) for r in store.db.execute(
        "SELECT dhash FROM ignored WHERE dhash NOT IN (SELECT dhash FROM ratings WHERE dhash IS NOT NULL) "
        "ORDER BY ts DESC LIMIT 3000")] if store is not None else []


def rating_days(store):
    """{отпечаток: день оценки}. Папки Liked/Disliked разложены не за один присест, у них настроения нет."""
    return {int(h, 16): time.strftime("%Y-%m-%d", time.localtime(ts)) for h, ts in store.db.execute(
        "SELECT dhash,ts FROM ratings WHERE origin!='import' AND ts>0")} if store is not None else {}


def day_moods(days, yy, blind):
    """Насколько строже или добрее обычного вы были в каждый из дней: {день: поправка к баллу}.

    Модель угадывает оценку, не видя её. Если за весь день вы ставили в среднем ниже, чем она ждала, дело
    в настроении, а не в фото. Дни, где мало оценок или они все одинаковые, не трогаем."""
    rows = {}
    for day, y, p in zip(days, yy, blind):
        if day:
            rows.setdefault(day, []).append((float(y), float(y) - float(p)))
    out = {}
    for day, got in rows.items():
        likes = sum(y >= LIKE_LINE for y, _r in got)
        if len(got) >= 30 and min(likes, len(got) - likes) >= 8:
            out[day] = round(clamp(sum(r for _y, r in got) / (len(got) + 30), -MOOD_MAX, MOOD_MAX), 3)
    middle = sum(out.values()) / len(out) if out else 0.0     # важна разница между днями, а не общий уровень
    return {day: round(v - middle, 3) for day, v in out.items()} if len(out) > 1 else {}


def head_state(X, yy, ww, hashes, lam, kern, vectors=None, ignored=()):
    """Обучить участника на всех оценках с уже выбранными настройками.

    Увиденное, но не скачанное участвует только здесь: на проверку точности оно не влияет."""
    import numpy as np
    rated = len(X)
    # не больше трети от настоящих оценок, чтобы догадки не перевесили ваши ответы
    weak = [h for h in ignored if h in vectors and vectors[h].shape == X[0].shape][:rated // 3] if ignored else []
    if weak:
        X = np.concatenate([X, np.stack([vectors[h] for h in weak]).astype(np.float64)])
        ww = np.concatenate([ww, np.full(len(weak), IGNORED_WEIGHT * float(np.median(ww)))])
        yy = np.concatenate([yy, np.full(len(weak), IGNORED_SCORE)])
        hashes = list(hashes) + weak
    mean, std = X.mean(0), np.maximum(X.std(0), 1e-6)
    Z = np.clip((X - mean) / std, -4, 4)
    # у судьи (mix = 1) линейной части нет: только сравнение с образцами
    coef, bias = ridge_solve(fit_sums(Z, yy, ww), (lam,))[0] if not kern or kern["mix"] < 1 else (np.zeros(len(mean)), 0.0)
    state = {"w": [round(float(v), 6) for v in coef], "bias": round(bias, 6),
             "mean": [round(float(v), 6) for v in mean], "std": [round(float(v), 6) for v in std],
             "lam": lam, "n": rated}
    if kern:
        marks = kernel_marks(yy, kern["count"])
        unit = near_unit(X, mean.astype(np.float32))
        near = lambda rows: np.exp(kern["gamma"] * (unit[rows] @ unit[marks].T - 1))
        gram_, target, ones, weight, summed = fit_sums(near, yy, ww)     # таблицу целиком не держим: не по памяти телефону
        avg = summed / weight
        gram_ += np.float32(kern["lam"]) * near(marks)
        gram_[np.diag_indices_from(gram_)] += kern["lam"] * 1e-3
        coef = np.linalg.solve(gram_, target - avg * ones)
        state["kern"] = {**kern, "bias": round(avg, 6), "w": [round(float(v), 7) for v in coef],
                         "marks": [f"{hashes[i]:016x}" for i in marks]}
    return state


def kernel_marks(yy, count):
    """Образцы для сравнения: лайков и дизлайков поровну (лайков обычно меньше)."""
    import numpy as np
    likes, others = np.flatnonzero(yy >= LIKE_LINE), np.flatnonzero(yy < LIKE_LINE)
    take = min(len(likes), max(count // 2, count - len(others)))
    return np.concatenate([likes[:take], others[:count - take]])


def best_share(base, opinion, y, wt, ids):
    """Доля участника по прогнозам вслепую: (доля, ошибка с ней, ошибка без него)."""
    errors = {share: sum(wt[i] * ((1 - share) * base[i] + share * opinion[i] - y[i]) ** 2 for i in ids)
              for share in (0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9)}
    share = min(errors, key=errors.get)
    return share, errors[share], errors[0.0]


def vectors_needed(total):
    """Сколько оценённых фото должна увидеть нейросеть, чтобы войти в модель."""
    return max(300, min(total // 3, VEC_FROM))


def third_fit(store, samples, y, wt, folds, used, quick, base, shoots):
    """Третья нейросеть поверх готового прогноза: её долю выбираем вслепую, когда остальные уже сказали своё.

    base: прогнозы остальных вслепую. None: ещё мало видела или с ней не точнее."""
    found = emb_fit(samples, y, wt, folds, used, quick, base, vectors=THIRD_VECS, ignored=ignored_photos(store), days=rating_days(store),
                    shoots=shoots, spare=True, soft=doubted(store))
    if not found:
        return None
    own, truth = found["strict"], [y[i] for i in found["strict"]]
    share = min(best_share(base, own, y, wt, own)[0], THIRD_SHARE)
    after = pair_rate([(1 - share) * base[i] + share * own[i] for i in own], truth) or 0.5
    win = share > 0
    if not quick:
        store.put("third_check", {"before": round(pair_rate([base[i] for i in own], truth) or 0.5, 4), "after": round(after, 4),
                                  "win": win, "n": len(own), "ts": time.time()})
    found["state"]["share"] = share
    return found if win else None


def add_third(rows, own, share):
    """Прогнозы вместе с мнением третьей нейросети там, где она фото видела."""
    return [clamp((1 - share) * v + share * own[i]) if i in own else v for i, v in enumerate(rows)]


def emb_fit(samples, y, wt, folds, used, quick, final, verbose=False, vectors=None, ignored=(), days=None, shoots=False, spare=False, soft=()):
    """Участник «нейросеть видит фото»: линейная часть + «островки вкуса» (ядро RBF).

    Настройки и доля выбираются на строгой проверке (серия целиком в одном фолде), поэтому узнавание
    соседнего кадра не засчитывается. Возвращает {state, blind, strict, plain} или None:
    strict/plain — собственные прогнозы вслепую на строгих и на обычных фолдах {номер: прогноз}.
    soft: сомнительные оценки; итоговая модель верит им меньше, а проверка вслепую нет, иначе она завышала бы себя.
    shoots: фолды уже делят по съёмкам. spare: если в модели участник не нужен, всё равно вернуть его с пометкой weak."""
    import numpy as np
    vectors = EMB_VECS if vectors is None else vectors
    if not vectors:
        return None
    have = [i for i, smp in enumerate(samples) if smp[3] in vectors]
    if len(have) < vectors_needed(len(samples)):
        return None
    liked = sum(y[i] >= LIKE_LINE for i in have)
    if liked < 40 or len(have) - liked < 40:
        return None
    X = np.stack([vectors[samples[i][3]] for i in have]).astype(np.float64)
    mean = X.mean(0)
    Z = np.clip((X - mean) / np.maximum(X.std(0), 1e-6), -4, 4)
    yy = np.asarray([y[i] for i in have], dtype=np.float64)
    ww = np.asarray([wt[i] for i in have], dtype=np.float64)
    fold = np.asarray([folds[i] for i in have])
    deep = vectors is EMB_DEEP
    strict = fold if shoots else series_folds(X[:, :768] if deep else X, fold)
    error = lambda pred: float((ww * (pred - yy) ** 2).sum())

    tried = linear_blind(Z, yy, ww, strict, used, (800.0,) if quick else (200.0, 800.0, 3000.0, 10000.0))
    lam = min(tried, key=lambda k: error(tried[k]))
    oof = tried[lam]

    def islands(count, gamma, lams, fold=strict):
        """Прогнозы «островков вкуса» вслепую: {регуляризация: прогнозы}."""
        marks = kernel_marks(yy, count)
        return kernel_blind(*head_rows(X, mean.astype(np.float32), marks, gamma), marks, yy, ww, fold, used, lams)

    def trial(count, gamma, lams):
        """Их лучшие смеси с линейной частью: [(ошибка, прогнозы, настройки)]."""
        return [(error(mixed), mixed, {"gamma": gamma, "lam": lam_k, "mix": mix})
                for lam_k, pred in islands(count, gamma, lams).items() for mix in (0.25, 0.5, 0.75, 1.0)
                for mixed in ((1 - mix) * tried[lam] + mix * pred,)]

    place = lambda row: row[0]
    widths = (0.25, 0.5, 1.0) if vectors is THIRD_VECS else (1.0, 2.0, 4.0)     # у третьей сети образцы сравниваются мягче
    if quick:
        found = trial(600, widths[1], (2.0,))
    else:                     # настройки ищем по малому числу образцов: выбор почти тот же, а считать в десятки раз меньше
        found = sorted((row for gamma in widths for row in trial(KERN_PROBE, gamma, (0.12, 0.5, 2.0, 8.0, 32.0))), key=place)
        if len(yy) > KERN_PROBE:                            # двух лучших с разной шириной проверяем на всех образцах
            first = found[0][2]
            second = next(row[2] for row in found if row[2]["gamma"] != first["gamma"])
            found = [row for kern in (first, second) for row in trial(KERN_TRIAL, kern["gamma"], (kern["lam"],))]
    err, mixed, kern = min(found, key=place, default=(float("inf"), None, None))
    if err < 0.99 * error(oof):
        oof, kern = mixed, {**kern, "count": 600 if quick else KERN_MARKS}
    else:
        kern = None
    # сами по себе векторы должны отличать лайки от дизлайков вслепую, иначе они не нужны
    if pair_rate(oof.tolist(), yy.tolist()) < 0.56:
        return None
    own = {i: float(p) for i, p in zip(have, oof)}
    share, err, base_err = best_share(final, own, y, wt, have)
    weak = share <= 0 or err > 0.98 * base_err              # выигрыш меньше 2%: не усложняем
    if weak and not spare:
        return None
    share = max(share, 0.6) if weak else share
    plain = own
    if (strict != fold).any():                              # то же на обычных фолдах: число сравнимо с прошлыми обучениями
        pred = linear_blind(Z, yy, ww, fold, used, (lam,))[lam]
        if kern:
            own_look = islands(600 if quick else KERN_TRIAL, kern["gamma"], (kern["lam"],), fold)[kern["lam"]]
            pred = (1 - kern["mix"]) * pred + kern["mix"] * own_look
        plain = {i: float(p) for i, p in zip(have, pred)}
    when = [(days or {}).get(samples[i][3]) for i in have]
    moods = day_moods(when, yy, oof)                        # проверка выше шла по вашим настоящим оценкам, без поправок
    calm = yy - np.asarray([moods.get(d, 0.0) for d in when])
    trust = np.asarray([DOUBT_WEIGHT if samples[i][3] in soft else 1.0 for i in have])
    state = {**head_state(X, calm, ww * trust, [samples[i][3] for i in have], lam, kern, vectors, ignored),
             "share": share, "mood": moods, **({"deep": True} if deep else {})}
    return {"state": state, "strict": own, "plain": plain, "weak": weak}


def mix_views(base, views, shares, both):
    """Основа и мнения нейросетей вместе, как в прогнозе: вдвоём, иначе главная сеть, иначе телефонная. views: {сеть: {номер: балл}}."""
    out = list(base)
    for i in range(len(out)):
        seen = [key for key in views if i in views[key]]
        if not seen:
            continue
        share, opinion = shares[seen[0]], views[seen[0]][i]
        if both and len(seen) == 2:
            share, opinion = both["share"], both["w"] * opinion + (1 - both["w"]) * views["emb2"][i]
        out[i] = clamp((1 - share) * out[i] + share * opinion)
    return out


def head_blind(samples, y, wt, folds, state, vectors, shoots=True):
    """Одна нейросеть вслепую с уже подобранными настройками: {номер: прогноз}."""
    import numpy as np
    have = [i for i, smp in enumerate(samples) if smp[3] in vectors and len(vectors[smp[3]]) == len(state["w"])]
    if len(have) < 300:
        return {}
    X = np.stack([vectors[samples[i][3]] for i in have]).astype(np.float32)
    yy, ww, fold = (np.asarray([column[i] for i in have]) for column in (y, wt, folds))
    fold = fold if shoots else series_folds(X[:, :768] if vectors is EMB_DEEP else X, fold)      # как в обучении: кадры одной серии вместе
    used, kern = np.unique(fold), state.get("kern")
    Z = np.clip((X.astype(np.float64) - X.mean(0)) / np.maximum(X.std(0), 1e-6), -4, 4)
    out = linear_blind(Z, yy, ww, fold, used, (state["lam"],))[state["lam"]]
    if kern:
        marks = kernel_marks(yy, KERN_TRIAL)
        near = kernel_blind(*head_rows(X, X.mean(0), marks, kern["gamma"]), marks, yy, ww, fold, used, (kern["lam"],))[kern["lam"]]
        out = (1 - kern["mix"]) * out + kern["mix"] * near
    return dict(zip(have, out.tolist()))


def note_progress(store, strict, y, seen):
    """Строка для шкалы «До 95%»: насколько чисты верхний 1% и верхние 5%, в скольких парах модель права. Всё вслепую."""
    rows = sorted(seen, key=lambda i: -strict[i])

    def top(share):
        best = rows[:max(SURE_FROM, int(len(rows) * share))]
        return round((sum(y[i] >= TASTY_LINE for i in best) + 1) / (len(best) + 2), 4)
    if len(rows) < 4 * SURE_FROM:
        return
    past = store.get("progress")
    if not past:                                  # первый замер сравниваем с прошлым полным обучением: проверка та же
        old = store.get("model") or {}
        past = [{**row, "ts": old.get("stamp") or 0} for row in scale_of(old.get("metrics") or {})]
    now, days = time.time(), {}
    for row in past:                              # от прошлых дней хватит последней строки, сегодня и вчера целиком
        days[row["ts"] if row["ts"] > now - 2 * 86400 else time.localtime(row["ts"])[:3]] = row
    store.put("progress", list(days.values())[-400:] + [
        {"ts": now, "n": len(y), "one": top(0.01), "five": top(0.05), "pairs": round(pair_rate(strict, y) or 0.5, 4)}])


def scale_of(metrics):
    """Числа шкалы из итогов полного обучения: [строка] или []."""
    steps, pairs = ((metrics.get("top") or {}).get("sure") or {}).get("steps"), (metrics.get("check") or {}).get("strict")
    near = lambda share: min(steps, key=lambda step: abs(step[2] - share))[1]
    return [{"one": near(0.01), "five": near(0.05), "pairs": pairs}] if steps and pairs else []


def signed(value):
    """Прибавка в пунктах: «+0,4», «−0,2» или «0»."""
    value = round(value * 100, 1)
    return f"{value:+.1f}".replace("-", "−").replace(".", ",") if value else "0"


def blind_again(store, data, samples):
    """После подхода: точность вслепую и подозрительные оценки заново, без полного обучения.

    Основа (признаки, деревья, соседи) берётся из последнего полного, а «зрение» проверяется на всех нынешних оценках."""
    import numpy as np
    saved = store.get("blind_base") or {}
    known = saved.get("v") or {}
    if not known or not any((data.get(key) or {}).get("share") for key in ("emb", "emb2")):
        return False
    codes, y, wt = [f"{smp[3]:016x}" for smp in samples], [smp[1] for smp in samples], [smp[2] for smp in samples]
    folds, shoots = shoot_folds(store, samples, [known[c][1] if c in known else smp[3] % 5 for c, smp in zip(codes, samples)])
    fresh = [i for i, code in enumerate(codes) if code not in known]      # основа этих фото ещё не видела: её прогноз и так вслепую
    # копия: деревья при загрузке дописывают в свои данные массивы, а data ещё сохранять
    plain = Model(copy.deepcopy({key: value for key, value in data.items() if key not in ("emb", "emb2", "emb2old", "third", "gold")}))
    guess = dict(zip(fresh, (row[0] for row in plain.predict_many([samples[i][0] for i in fresh], [0] * len(fresh))))) if fresh else {}
    base = [guess[i] if i in guess else known[code][0] for i, code in enumerate(codes)]
    views = {key: head_blind(samples, y, wt, folds, data[key], vectors, shoots)
             for key, vectors in (("emb", strong_eyes(data.get("emb"))), ("emb2", PHONE_VECS)) if (data.get(key) or {}).get("share")}
    views = {key: own for key, own in views.items() if own}
    if not views:
        return False
    strict = mix_views(base, views, {key: data[key]["share"] for key in views}, (data.get("emb") or {}).get("both"))
    if data.get("third"):
        strict = add_third(strict, head_blind(samples, y, wt, folds, data["third"], THIRD_VECS, shoots), data["third"]["share"])
    seen = sorted(set().union(*views.values()))
    metrics, scores = data["metrics"], np.asarray([strict[i] for i in seen])
    if metrics.get("check"):
        metrics["check"]["strict"] = pair_rate(strict, y)
    if metrics.get("top"):
        metrics["top"]["sure"] = sure_line(scores, np.asarray([y[i] >= TASTY_LINE for i in seen]))
    data["odds"] = odds_table(strict, y)
    note_progress(store, strict, y, seen)
    note_suspects(store, samples, y, strict)
    return True


def note_suspects(store, samples, y, strict):
    sure = set(store.get("confirmed") or [])      # уже перепроверенное не занимает места
    doubts = find_suspects(samples, y, strict, sure) if (pair_rate(strict, y) or 0) > 0.6 else []      # чем больше случайных нажатий, тем ниже и это число
    store.put("suspects", [h for h in dict.fromkeys(find_conflicts(samples, y) + doubts) if h not in sure])


def both_fit(big, phone, y, wt, final):
    """Две нейросети вместе: доля каждой, если вдвоём они хоть немного точнее лучшей из них.

    Раньше требовался 1%: у половины людей прибавка была меньше, и вторая сеть зря отключалась (минус 0,2 пункта)."""
    ids = [i for i in big["strict"] if i in phone["strict"]]
    if len(ids) < 300:
        return None
    alone, best = [], None
    for w in (0.0, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 1.0):
        mixed = {i: w * big["strict"][i] + (1 - w) * phone["strict"][i] for i in ids}
        share, err, _base = best_share(final, mixed, y, wt, ids)
        if w in (0.0, 1.0):
            alone.append(err)
        elif best is None or err < best[0]:
            best = (err, {"w": w, "share": share})
    return best[1] if best[0] < 0.998 * min(alone) else None


def gold_fit(samples, deep=False):
    """Отдельный судья: отличает ваши 🔥 от всего остального, в том числе от обычных лайков.

    Нужен только для порядка среди лучших: 10 от 8 общая модель отличает хуже, чем лайк от дизлайка."""
    import numpy as np
    out = {}
    for key, vectors in (("emb", EMB_DEEP if deep else EMB_VECS), ("emb2", PHONE_VECS)):
        rows = [smp for smp in samples if smp[3] in vectors]
        gold = np.asarray([10.0 if smp[1] >= GOLD_LINE else 0.0 for smp in rows])
        if (gold > 0).sum() < GOLD_MIN or (gold == 0).sum() < GOLD_MIN:
            continue
        out[key] = head_state(np.stack([vectors[r[3]] for r in rows]).astype(np.float64), gold, np.ones(len(rows)),
                              [r[3] for r in rows], 3000.0,
                              {"gamma": 4.0, "lam": 1.0, "mix": 1.0, "count": KERN_TRIAL}, vectors)
        if deep and key == "emb":
            out[key]["deep"] = True
    return out


def gold_blind(samples, rows, fold, deep=False):
    """Мнение такого судьи вслепую, по фолдам: для проверки верхушки."""
    import numpy as np
    total, seen = np.zeros(len(rows)), np.zeros(len(rows))
    for vectors in (EMB_DEEP if deep else EMB_VECS, PHONE_VECS):
        have = np.asarray([n for n, i in enumerate(rows) if samples[i][3] in vectors], dtype=np.int64)
        gold = np.asarray([10.0 if samples[rows[n]][1] >= GOLD_LINE else 0.0 for n in have])
        if (gold > 0).sum() < GOLD_MIN or (gold == 0).sum() < GOLD_MIN:
            continue
        X = np.stack([vectors[samples[rows[n]][3]] for n in have]).astype(np.float32)
        marks = kernel_marks(gold, KERN_TRIAL)
        total[have] += kernel_blind(*head_rows(X, X.mean(0), marks, 4.0), marks, gold, np.ones(len(have)), fold[have], np.unique(fold[have]), (1.0,))[1.0]
        seen[have] += 1
    return total / np.maximum(seen, 1)


def top_order(model, items, limit=400):
    """Лучшие первыми: общий балл плюс сходство с эталонами 🔥."""
    items = sorted(items, key=lambda i: -i["score"])
    if model is None or not model.d.get("gold"):
        return items
    best = items[:limit]
    extra = dict(zip((i["dhash"] for i in best), model.top_extra([i["dhash"] for i in best])))
    return sorted(best, key=lambda i: -(i["score"] + extra[i["dhash"]])) + items[limit:]


def odds_table(blind, y):
    """[[балл, шанс 👍/🔥 у фото с таким баллом]] по прогнозам вслепую. В отличие от calib это шанс самого фото, а не
    среднее по всем, кто выше: середнячок не прячется за спинами лучших."""
    ranked = sorted(zip(blind, y), key=lambda pair: -pair[0])
    size, bins = max(20, len(ranked) // 25), []
    for at in range(0, len(ranked), size):
        part = ranked[at:at + size]
        bins.append([sum(p for p, _t in part), sum(t >= TASTY_LINE for _p, t in part), len(part)])
        while len(bins) > 1 and bins[-1][1] / bins[-1][2] > bins[-2][1] / bins[-2][2]:
            last = bins.pop()                               # балл ниже, а шанс выше: это случайность, объединяем
            bins[-1] = [a + b for a, b in zip(bins[-1], last)]
    return [[round(p / n, 3), round(good / n, 3)] for p, good, n in bins]


def odds(model, score):
    """Шанс, что фото с таким баллом вам понравится, или None."""
    table = model.d.get("odds") if model else None
    if not table:
        return calib_rate(model.d.get("calib"), score) if model else None
    if score >= table[0][0]:
        return table[0][1]
    for (high, p_high), (low, p_low) in zip(table, table[1:]):
        if score >= low:
            return p_low + (p_high - p_low) * (score - low) / max(high - low, 1e-9)
    return table[-1][1]


def top_check(samples, y, blind, folds, batch=100, rounds=30, deep=False):
    """Что попадает в верхушку, если показывать пачками: всё вслепую, серии целиком в одном фолде.

    Возвращает {p5, p10, ndcg, gold10, before: то же без судьи, strict: {строгость: [заполнено мест, вкусных]},
    sure: черта «режима 95%»}."""
    import numpy as np
    vectors = max((EMB_VECS, PHONE_VECS), key=lambda v: sum(smp[3] in v for smp in samples))
    rows = [i for i, smp in enumerate(samples) if smp[3] in vectors]
    rows = [i for i in rows if vectors[samples[i][3]].shape == vectors[samples[rows[0]][3]].shape]
    if len(rows) < 3 * batch:
        return None
    fold = series_folds(np.stack([vectors[samples[i][3]] for i in rows]), np.asarray([folds[i] for i in rows]))
    judge = GOLD_SHARE * gold_blind(samples, rows, fold, deep)
    base, truth = np.asarray([blind[i] for i in rows]), np.asarray([y[i] for i in rows])
    good, gold = truth >= TASTY_LINE, truth >= GOLD_LINE
    gain, slope = good + 2.0 * gold, 1 / np.log2(np.arange(2, 12))
    # шанс для порога считаем по другим фолдам, иначе проверка подглядывала бы в ответы
    chance = np.zeros(len(rows))
    for f in np.unique(fold):
        table = Model({"nets": [], "odds": odds_table(base[fold != f].tolist(), truth[fold != f].tolist())})
        chance[fold == f] = [odds(table, p) for p in base[fold == f]]
    rnd = np.random.default_rng(1)
    picks = [rnd.choice(len(rows), batch, replace=False) for _ in range(rounds)]

    def rate(key):
        out = []
        for pick in picks:
            top = pick[np.argsort(-key[pick], kind="stable")][:10]
            ideal = np.sort(gain[pick])[::-1][:10] @ slope
            out.append((good[top[:5]].mean(), good[top].mean(), gold[top].mean(), gain[top] @ slope / max(ideal, 1e-9)))
        return dict(zip(("p5", "p10", "gold10", "ndcg"), np.mean(out, 0).round(3).tolist()))

    strict = {}
    for line in (50, 60, 70, 80, 90):
        shown = [good[[n for n in pick[np.argsort(-(base + judge)[pick], kind="stable")] if chance[n] * 100 >= line][:10]]
                 for pick in picks]
        count = sum(len(x) for x in shown)
        strict[str(line)] = [round(count / (10 * rounds), 3), round(sum(x.sum() for x in shown) / count, 3) if count else None]
    return {**rate(base + judge), "before": rate(base), "strict": strict, "sure": sure_line(base, good), "n": len(rows)}


def sure_line(scores, good):
    """Черта «режима 95%»: самая широкая верхушка, где нравятся SURE фото; если такой нет, самая узкая.

    Строгость по шансу так высоко не достаёт: у верхних 4% фото шанс общий, а у самых верхних промахов меньше.
    steps: [[балл от, доля удачных (чуть занижена: фото мало), доля прошедших]], узкие первыми."""
    import numpy as np
    order, steps, size = np.argsort(-scores, kind="stable"), [], SURE_FROM
    while size <= len(order) / 4:
        top = order[:size]
        steps.append([math.floor(float(scores[top[-1]]) * 1000) / 1000, round(float(good[top].sum() + 1) / (size + 2), 3), round(size / len(order), 4)])
        size = int(size * 1.5)
    if not steps:
        return None
    score, rate, share = next((step for step in reversed(steps) if step[1] >= SURE), steps[0])
    return {"score": score, "good": rate, "share": share, "steps": steps}


def asked_again(store):
    """Фото, которые вы оценили повторно. Ответ на них свежий, а прогноз старый, и спрашивали как раз о тех, где модель спорила:
    в проверку на новых фото они не годятся."""
    return {*(store.get("confirmed") or []), *(row[0] for row in store.get("mirror") or [])}


def live_rows(store):
    """Последние ваши оценки новых фото: [(балл, который модель дала до оценки, понравилось ли)]. Это проверка жизнью, а не старыми фото."""
    again, rows = asked_again(store), store.db.execute(
        "SELECT score,pred,dhash FROM ratings WHERE origin='manual' AND pred IS NOT NULL ORDER BY ts DESC")
    return list(itertools.islice(((pred, score >= STRONG_PLUS) for score, pred, code in rows if code not in again), LIVE_LAST))


def live_rates(store):
    """{кнопка баллов: (доля понравившихся, сколько оценено)}: правда ли из «9–10» нравится больше, чем из «7–8»."""
    out, rows = {}, live_rows(store)
    for key, _name in SCORE_BANDS:
        low, high = map(float, key.split("-"))
        own = [good for pred, good in rows if low <= round(pred, 1) < high]
        if len(own) >= LIVE_MIN:
            out[key] = (sum(own) / len(own), len(own))
    return out


def sure_rule(store, model):
    """Черта «режима 95%» с поправкой на жизнь: {score, good, share, liked, seen} или None (нужно полное обучение).

    У каждой верхушки проверка вслепую соединяется с тем, сколько фото с такими баллами вам понравилось на деле.
    Берём самую широкую, где выходит SURE, а если такой нет, самую верную. good: эта общая доля.
    liked из seen: сколько отобранных самим режимом фото вам понравилось."""
    found = (((model.d.get("metrics") if model else None) or {}).get("top") or {}).get("sure")
    if not found or not found.get("steps"):
        return None
    marks = dict(store.db.execute("SELECT dhash,score FROM ratings ORDER BY ts"))
    answers = [marks[code] >= TASTY_LINE for code in store.get("sure_picked") or [] if code in marks][-SURE_LAST:]
    rows, best = live_rows(store), []
    for score, blind, share in found["steps"]:
        own = [good for pred, good in rows if pred >= score][:SURE_LAST * 2]
        best.append(((sum(own) + blind * 40) / (len(own) + 40), share, score))      # один промах ещё ничего не значит
    top = found["share"]                          # шире, чем позволила проверка вслепую, не берём
    fit = [row for row in best if row[0] >= SURE - 0.005 and row[1] <= top] or [max((r for r in best if r[1] <= top), default=best[0])]
    rate, share, score = max(fit, key=lambda row: row[1])
    return {"score": score, "good": round(rate, 3), "share": share, "liked": sum(answers), "seen": len(answers)}


def sure_keep(model, items, rule):
    """Фото выше черты, о которых есть мнение нейросети (если она вообще участвует)."""
    plain = not (model.d.get("emb") or model.d.get("emb2"))
    return [i for i in items if i["score"] >= rule["score"] and (plain or model.sees(i["dhash"]))]


def sure_note(store, codes):
    """Запомнить, что показал «режим 95%»: по вашим оценкам этих фото он себя проверяет."""
    old = store.get("sure_picked") or []
    known = set(old)
    store.put("sure_picked", (old + [code for code in dict.fromkeys(codes) if code not in known])[-5000:])


def level_rates(scores, y):
    """{ступень: доля пар, где фото с такой вашей оценкой модель поставила выше 👎}: видно, где теряется точность."""
    out, bad = {}, [(p, 0.0) for p, t in zip(scores, y) if t <= STRONG_MINUS]
    for mark, low, high in (("🔥", GOLD_LINE, 99), ("👍", STRONG_PLUS, GOLD_LINE), ("👌", LIKE_LINE, STRONG_PLUS)):
        own = [(p, 10.0) for p, t in zip(scores, y) if low <= t < high]
        if min(len(own), len(bad)) >= 30:
            out[mark] = round(pair_rate(*zip(*own, *bad)), 3)
    return out


def growth_rate(samples, y, wt, folds, members):
    """(точность на половине ваших оценок, на всех): сколько дало последнее удвоение. Проверка одна и та же, вслепую."""
    import numpy as np
    key = max(members, key=lambda k: len(members[k]["strict"]))
    vectors, kern = PHONE_VECS if key == "emb2" else strong_eyes(members[key]["state"]), members[key]["state"].get("kern")
    rows = sorted(members[key]["strict"])
    if not kern or len(rows) < 1000:
        return None
    X = np.stack([vectors[samples[i][3]] for i in rows]).astype(np.float32)
    yy, ww = (np.asarray([column[i] for i in rows], dtype=np.float64) for column in (y, wt))
    fold = series_folds(X[:, :768] if vectors is EMB_DEEP else X, np.asarray([folds[i] for i in rows]))
    half, out = np.asarray([zlib.crc32(b"half%d" % samples[i][3]) % 2 == 0 for i in rows]), []
    for part, count in ((half, KERN_TRIAL // 2), (np.ones(len(rows), dtype=bool), KERN_TRIAL)):
        own = np.flatnonzero(part)
        marks = own[kernel_marks(yy[own], count)]
        blind = kernel_blind(*head_rows(X, X.mean(0), marks, kern["gamma"]), marks, yy, np.where(part, ww, 0.0), fold,
                             np.unique(fold), (kern["lam"],))[kern["lam"]]
        out.append(round(pair_rate(blind.tolist(), yy.tolist()), 4))
    return out


def renew_head(store, old, vectors, samples, days):
    """Тот же участник с теми же настройками, но на всех нынешних оценках. None: учить пока не на чем."""
    import numpy as np
    rows = [smp for smp in samples if smp[3] in vectors] if old else []
    if len(rows) < 300 or len(rows) < 0.9 * old["n"]:
        return None
    kern, soft = {k: old["kern"][k] for k in ("gamma", "lam", "mix", "count")} if old.get("kern") else None, doubted(store)
    state = head_state(np.stack([vectors[r[3]] for r in rows]).astype(np.float64),
                       np.asarray([r[1] - (old.get("mood") or {}).get(days.get(r[3]), 0.0) for r in rows]),
                       np.asarray([r[2] * (DOUBT_WEIGHT if r[3] in soft else 1.0) for r in rows]),
                       [r[3] for r in rows], old["lam"], kern, vectors, ignored_photos(store))
    return {**state, "share": old["share"], "mood": old.get("mood") or {},
            **{k: old[k] for k in ("both", "deep", "old") if old.get(k)}}


def refresh_heads(store):
    """Быстрое дообучение большой модели: «зрение» заново учится на ВСЕХ оценках, остальное сохраняется.

    Раньше быстрое обучение брало 2500 оценок и заменяло модель, обученную на всех: до следующего
    полного обучения прогноз становился хуже."""
    data = store.get("model") or {}
    if not data.get("full", bool(data.get("nets"))) or data.get("ver") != FEATURE_VERSION:
        return None
    emb_vectors(store)
    phone_vectors(store)
    third_vectors(store)
    until = time.time()
    samples, days = load_samples(store), rating_days(store)
    done = False
    for key, vectors in (("emb", strong_eyes(data.get("emb"))), ("emb2", PHONE_VECS), ("scout", PHONE_VECS), ("third", THIRD_VECS)):
        fresh = renew_head(store, data.get(key), vectors, samples, days)
        if fresh:
            if fresh.get("old"):                  # судья для фото без подробностей учится вместе со всеми
                fresh["old"] = renew_head(store, fresh["old"], EMB_VECS, samples, days) or fresh["old"]
            data[key], done = fresh, True
    if not done:
        return None
    try:
        set_status("Проверяю вслепую, насколько модель стала точнее…")
        blind_again(store, data, samples)
    except Exception as exc:                      # это проверка: дообучение из-за неё не падает
        print(yellow(f"  шкала не пересчитана: {type(exc).__name__}: {str(exc)[:80]}"))
    data.update(stamp=time.time(), until=until, count=len(samples),
                gold=gold_fit(samples, bool((data.get("emb") or {}).get("deep"))))
    save_model(store, data)
    return Model(data)


def full_gap(total):
    """Сколько новых оценок ждать до полного обучения. Быстрое каждый раз учится на всех оценках, а полное на большой
    базе занимает телефон на минуты и почти ничего не меняет: 3% от базы, от 60 до 300."""
    return int(max(SMART_FULL_NEW, min(300, 0.03 * total)))


def full_runs(store):
    """Полные обучения, точность которых можно сравнивать: проверенные тем же способом, что и последнее."""
    full = [p for p in (store.get("train_history", []) or []) if not p.get("quick")]
    return [p for p in full if p.get("check", 1) == full[-1].get("check", 1)]


def strict_note(store):
    """Почему процент вдруг стал ниже: проверка теперь не засчитывает кадры из знакомых съёмок."""
    full = [p for p in (store.get("train_history", []) or []) if not p.get("quick")]
    same = full_runs(store)
    if not full or len(same) == len(full) or len(same) > 6 or same[-1].get("check", 1) < 2:
        return ""
    return (f"ℹ Процент до {day_time(same[0]['ts'])} и после сравнивать нельзя: проверка стала строже. Раньше засчитывались "
            "и кадры из съёмок, которые модель уже видела, теперь только незнакомые съёмки. Меньшее число не значит, что она поглупела.")


def taught(model):
    """До какого времени оценки вошли в обучение. Поставленные, пока оно шло, в нём ещё не участвовали."""
    stamp = model.d.get("stamp") or 0
    return min(model.d.get("until") or stamp, stamp)


class Fresh:
    """Мгновенная поправка: насколько модель ошиблась на новых оценках, настолько поправляем похожие фото. Обучения ждать не нужно.

    Проверка на настоящих оценках (EVA): сразу после 40 новых оценок кадры из тех же съёмок угадываются 0,87–0,89
    вместо 0,71, остальные фото не хуже прежнего."""
    WIDTH, LAM, MOST = 3.0, 0.5, 300

    def __init__(self, model, store, nets=("emb", "emb2")):
        import numpy as np
        self.sides, self.count, self.last = {}, 0, taught(model)
        rows = store.db.execute(
            "SELECT dhash,score,feats,origin,ts FROM ratings WHERE ts>? AND ver=? AND dhash!='' AND feats IS NOT NULL "
            "AND origin!='import' ORDER BY ts DESC LIMIT ?", (self.last, FEATURE_VERSION, self.MOST)).fetchall()
        if not rows:
            return
        self.last = rows[0][4]
        for key, known, table in (("emb", EMB_VECS, "photo_vectors"), ("emb2", PHONE_VECS, PHONE_TABLES[model.d.get("view") or "center"])):
            state = model.d.get(key)
            if key not in nets or not (state or {}).get("share"):
                continue
            # подробности здесь не нужны: поправка должна работать и для фото, где их ещё нет
            size, here, vecs = len(state["w"]) - (256 if state.get("deep") else 0), [], []
            for row in rows:
                code = int(row[0], 16)
                if code not in known:             # фото посмотрели уже после того, как панель прочла векторы
                    found = store.db.execute(f"SELECT vec FROM {table} WHERE dhash=?", (row[0],)).fetchone()
                    if found and len(found[0]) == 2 * size:
                        known[code] = np.frombuffer(found[0], dtype=np.float16)
                if code in known and len(known[code]) == size:
                    here.append(row)
                    vecs.append(known[code])
            if not here:
                continue
            guess = model.predict_many([unpack(row[2]) for row in here], [int(row[0], 16) for row in here])
            missed = np.asarray([row[1] - score for row, (score, _doubt) in zip(here, guess)])
            mean = np.asarray(state["mean"][:size], dtype=np.float32)
            marks = near_unit(np.stack(vecs), mean)
            near = np.exp(self.WIDTH * ((marks @ marks.T).astype(np.float64) - 1))
            near[np.diag_indices(len(here))] += [self.LAM / (0.6 if row[3] == "grid" else 1.0) for row in here]
            self.sides[key] = (mean, marks, np.linalg.solve(near, missed))
            self.count = max(self.count, len(here))

    def shift(self, key, vecs):
        """Поправки к баллам фото с такими векторами."""
        import numpy as np
        mean, marks, pull = self.sides[key]
        return np.exp(self.WIDTH * ((near_unit(vecs, mean) @ marks.T).astype(np.float64) - 1)) @ pull

    def shifts(self, hashes):
        """{отпечаток: поправка} для фото, которые видела нейросеть."""
        import numpy as np
        out = {}
        for key, known in (("emb", EMB_VECS), ("emb2", PHONE_VECS)):
            if key not in self.sides:
                continue
            size = len(self.sides[key][0])
            todo = [h for h in hashes if h not in out and h in known and len(known[h]) == size]
            for at in range(0, len(todo), 1000):
                part = todo[at:at + 1000]
                out.update(zip(part, self.shift(key, np.stack([known[h] for h in part])).tolist()))
        return out


def find_conflicts(samples, y):
    """Почти одинаковые фото, где одному вы поставили лайк, а другому дизлайк: пары подряд, самые похожие первыми."""
    import numpy as np
    out = []
    for vectors in (EMB_VECS, PHONE_VECS):
        have = [i for i, smp in enumerate(samples) if smp[3] in vectors]
        likes, bads = [i for i in have if y[i] >= LIKE_LINE], [i for i in have if y[i] <= STRONG_MINUS]
        if not likes or not bads:
            continue
        unit = lambda rows: (lambda m: m / np.maximum(np.linalg.norm(m, axis=1, keepdims=True), 1e-6))(
            np.stack([vectors[samples[i][3]] for i in rows]).astype(np.float32))
        bad = unit(bads)
        for at in range(0, len(likes), 500):
            close = unit(likes[at:at + 500]) @ bad.T
            for i, j, sim in zip(likes[at:at + 500], close.argmax(1), close.max(1)):
                if sim >= CONFLICT_SIMILAR:
                    out.append((float(sim), f"{samples[i][3]:016x}", f"{samples[bads[j]][3]:016x}"))
        break                                     # хватает одной нейросети
    pairs = [h for _s, a, b in sorted(out, reverse=True)[:CONFLICTS] for h in (a, b)]
    return list(dict.fromkeys(pairs))


def find_suspects(samples, y, strict, sure=()):
    """Оценки, с которыми модель (не видевшая их) сильнее всего не согласна: часто это промахи пальцем."""
    order = sorted(range(len(y)), key=strict.__getitem__)
    out = []
    for place, i in enumerate(order):
        rank = place / max(1, len(order) - 1)
        doubt = 1 - rank if y[i] >= LIKE_LINE else rank if y[i] <= STRONG_MINUS else 0
        if doubt > DOUBT_LINE:
            out.append((round(doubt, 3), f"{samples[i][3]:016x}"))
    out = [row for row in sorted(out, reverse=True) if row[1] not in sure]
    return [h for _d, h in out[:max(SUSPECTS * 5, int(len(y) * DOUBT_SHARE))]]


def doubted(store):
    """Отпечатки оценок, похожих на случайное нажатие, которые вы ещё не перепроверили."""
    return {int(h, 16) for h in set(store.get("suspects") or []) - set(store.get("confirmed") or [])} if store is not None else set()


def calibration_table(final, y):
    """Как прогноз превращается в шанс понравиться: [[порог прогноза, доля лайков среди фото не ниже порога], …].

    Считается по прогнозам «вслепую» (на фото, которых модель не видела), поэтому цифры честные.
    """
    ranked = sorted(zip(final, y), key=lambda pair: -pair[0])
    total, table = len(ranked), []
    for share in (0.01, 0.02, 0.05, 0.1, 0.2, 0.35, 0.5, 0.75, 1.0):
        count = min(total, max(10, int(total * share)))
        top = ranked[:count]
        table.append([round(top[-1][0], 3), round(sum(t >= LIKE_LINE for _p, t in top) / count, 3)])
    return table


def calib_rate(table, score):
    """Доля лайков среди фото с таким прогнозом и выше (по таблице обучения) или None."""
    if not table:
        return None
    for threshold, rate in table:
        if score >= threshold:
            return rate
    return table[-1][1]


def blend_grid(members, quick):
    """Доли участников с шагом 0,1, сумма = 1. В быстром обучении сети не участвуют (доля 0)."""
    def walk(prefix, left, slots):
        if slots == 1:
            yield prefix + [left / 10]
            return
        top = left if not (quick and len(prefix) == 1) else 0
        for share in range(top + 1):
            yield from walk(prefix + [share / 10], left - share, slots - 1)
    return walk([], 10, members)


def pair_rate(scores, y):
    """Доля пар «лайк выше дизлайка» по всем оценкам (раньше бралось по 400, и число прыгало на ±3 пункта)."""
    ranked = sorted(zip(scores, y), key=lambda row: row[0])
    good = bad = wins = at = 0
    while at < len(ranked):
        end = at
        while end < len(ranked) and ranked[end][0] == ranked[at][0]:
            end += 1
        likes = sum(t >= LIKE_LINE for _p, t in ranked[at:end])
        wins += likes * (bad + (end - at - likes) / 2)
        good, bad, at = good + likes, bad + end - at - likes, end
    return wins / (good * bad) if good and bad else None


def train_check(store, samples, final, y, pairs, kind=1):
    """Почему число изменилось: сравнение с лучшим прошлым обучением на тех же фото, что были тогда."""
    when = {int(h, 16): ts for h, ts in store.db.execute(
        "SELECT dhash,MAX(ts) FROM ratings WHERE dhash!='' GROUP BY dhash")}

    def rate(keep):
        rows = [i for i, smp in enumerate(samples) if keep(smp[3])]
        likes = sum(y[i] >= LIKE_LINE for i in rows)
        if min(likes, len(rows) - likes) < 30:
            return None                           # мало данных: число было бы случайным
        return round(pair_rate([final[i] for i in rows], [y[i] for i in rows]), 3)

    seen = lambda h: h in EMB_VECS or h in PHONE_VECS
    out = {"seen": rate(seen), "unseen": rate(lambda h: not seen(h)),
           "no_vec": sum(not seen(smp[3]) for smp in samples), "n": len(samples)}
    past = [p for p in (store.get("train_history", []) or []) if not p.get("quick") and p.get("check", 1) == kind]
    best = max(past, key=lambda p: p["pairs"], default=None)
    if best and best["pairs"] > pairs:
        out.update(best=best["pairs"], best_ts=best["ts"], best_n=best["n"],
                   old=rate(lambda h: when.get(h, 0) <= best["ts"]),
                   new=rate(lambda h: when.get(h, 0) > best["ts"]))
    return out


def lesson_line(lessons):
    """Честная оценка по урокам: догадка всегда записана раньше ответа."""
    share = lambda x: x["top"][0] / x["top"][1] if x["top"][1] else None
    good, total = lessons[-1]["top"]
    text = f"Модель выбрала как лучшие {total} фото, вам понравились {good} ({good / total:.0%})." if total else ""
    known = [share(x) for x in lessons if share(x) is not None][-6:]
    if len(known) > 1:
        text += " По урокам: " + " → ".join(f"{x:.0%}" for x in known) + "."
    good, total = lessons[-1]["new"]
    return text + (f" Из {total} незнакомых понравились {good}." if total else "")


def mirror_rate(rows):
    """Насколько человек согласен сам с собой: (доля верных пар, погрешность) или None.

    Пары те же, что у модели: прошлый лайк должен снова оказаться выше прошлого дизлайка."""
    likes = sum(old >= LIKE_LINE for _hash, old, _new in rows)
    bads = len(rows) - likes
    if len(rows) < MIRROR_FROM or min(likes, bads) < MIRROR_FROM // 3:
        return None
    rate = pair_rate([new for _hash, _old, new in rows], [old for _hash, old, _new in rows])
    one, two, square = rate / (2 - rate), 2 * rate * rate / (1 + rate), rate * rate        # Хэнли и Макнил
    spread = (rate - square + (likes - 1) * (one - square) + (bads - 1) * (two - square)) / (likes * bads)
    return rate, max(2 * math.sqrt(max(spread, 0.0)), 1 / min(likes, bads))


def mirror_top(rate):
    """Какой выше всего может быть точность модели, если человек повторяет свои оценки в rate пар.

    Повторный ответ случаен дважды: плавала и старая оценка, и новая, да и кнопок всего четыре. У модели случайна только старая,
    поэтому её потолок выше. Посчитано на 400 тысячах фото с разбросом вкуса по нормальному закону."""
    for (low, one), (high, two) in zip(MIRROR_TOP, MIRROR_TOP[1:]):
        if rate <= high:
            return one + (two - one) * max(0.0, rate - low) / (high - low)
    return 1.0


def mirror_line(store):
    """Где потолок: человек против самого себя и модель против человека."""
    rows, metrics = store.get("mirror") or [], ((store.get("model") or {}).get("metrics")) or {}
    own, pairs = mirror_rate(rows), (metrics.get("check") or {}).get("strict") or metrics.get("pairs")
    if own is None:
        return ""
    rate, error = own
    top, low, high = (mirror_top(r) for r in (rate, rate - error, min(1.0, rate + error)))
    text = (f"🪞 Свои прошлые оценки вы повторили в {rate:.0%} ±{error:.0%} пар (повторно оценено {len(rows)} фото). Плавали оба ответа, и старый, и "
            f"новый, поэтому потолок модели выше: около {top:.0%} (от {low:.0%} до {high:.0%}).")
    if pairs:
        text += f" Модель сейчас угадывает {pairs:.0%}" + (
            ": на таких оценках она уже почти у потолка. Поднять его могут только более ровные ответы: исправленные старые оценки и «Пропустить», когда не уверены."
            if top - pairs <= 0.03 else f", запас ещё около {100 * (top - pairs):.0f} пунктов: его дают исправленные старые оценки и новые фото.")
    return text


def check_lines(metrics):
    """То же самое словами (для блока «Что с моделью»)."""
    c, lines = metrics.get("check") or {}, []
    if c.get("strict") is not None:
        lines.append(f"Самая строгая проверка, на незнакомых сериях фото: {c['strict']:.0%}.")
    top = metrics.get("top")
    if top:
        old = top["before"]
        lines.append(f"Верхушка пачки из 100 незнакомых фото: нравятся {top['p5'] * 5:.1f} из первых 5 и {top['p10'] * 10:.1f} из 10 "
                     f"(P@5 {top['p5']:.0%}, P@10 {top['p10']:.0%}, NDCG@10 {top['ndcg']:.2f}). Без судьи: "
                     f"P@10 {old['p10']:.0%}, NDCG@10 {old['ndcg']:.2f}.")
        lines.append("Строгость топа: " + "; ".join(
            f"{line}%: " + (f"заполнено {fill:.0%}, нравятся {good:.0%}" if good is not None else "пусто")
            for line, (fill, good) in top["strict"].items()) + ".")
        sure = top.get("sure")
        if sure:
            lines.append(f"🎯 Режим 95%: берёт верхние {sure['share']:.1%} фото, из таких вам нравились {sure['good']:.0%}. Чтобы набрать "
                         f"20 таких, надо выбирать примерно из {round(20 / sure['share'], -2):.0f} новых: чем больше выбор, тем точнее топ.")
    levels = metrics.get("levels")
    if levels:
        lines.append("Насколько верно ставит выше ваших 👎: " + ", ".join(f"{mark} {rate:.0%}" for mark, rate in levels.items()) + ".")
    growth = metrics.get("growth")
    if growth and growth[1] > growth[0]:
        lines.append(f"Рост от оценок: на половине ваших оценок {growth[0]:.1%}, на всех {growth[1]:.1%}. "
                     f"Ещё столько же оценок обычно добавляют не больше {growth[1] - growth[0]:.1%}.")
    if c.get("best", 0) - metrics["pairs"] >= 0.02:
        lines.append(f"Ранжирование {metrics['pairs']:.0%}, лучшее было {c['best']:.0%} "
                     f"({time.strftime('%d.%m', time.localtime(c['best_ts']))}, оценок тогда {c['best_n']}).")
        if c.get("old") is not None:
            text = f"На тех же старых фото сейчас {c['old']:.0%}"
            if c["best"] - c["old"] < 0.03:
                text += ": модель не стала хуже, число снизили новые, более трудные оценки"
            else:
                text += ": на них тоже стало хуже"
            lines.append(text + (f" (на новых {c['new']:.0%})." if c.get("new") is not None else "."))
    if c.get("n", 0) - c.get("no_vec", 0) < min(VEC_RATED, 0.9 * c.get("n", 0)):
        tail = (f" На фото с вектором {c['seen']:.0%}, без него {c['unseen']:.0%}."
                if c.get("seen") is not None and c.get("unseen") is not None else "")
        lines.append(f"Нейросеть ещё не видела {c['no_vec']} из {c['n']} оценённых фото.{tail} "
                     "Включите «Автопилот»: он досмотрит, сколько нужно для обучения.")
    return lines


def yes_no_rate(scores, y):
    """Доля верных ответов «понравится или нет».

    Прогноз сжат к середине, поэтому граница 5,5 балла для него не подходит. Ищем её на одной половине
    оценок, а считаем на другой, и наоборот: число остаётся честным."""
    def best_line(rows):
        rows = sorted(rows)
        right = best = sum(liked for _s, liked in rows)          # граница ниже всех: «да» всему
        line = rows[0][0] if rows else LIKE_LINE
        for n, (score, liked) in enumerate(rows):
            right += -1 if liked else 1
            after = rows[n + 1][0] if n + 1 < len(rows) else score + 1
            if right > best and after > score:
                best, line = right, (score + after) / 2
        return line
    rows = [(p, t >= LIKE_LINE) for p, t in zip(scores, y)]
    halves = rows[::2], rows[1::2]
    right = 0
    for own, other in (halves, halves[::-1]):
        line = best_line(own or other)
        right += sum((p >= line) == liked for p, liked in other)
    return right / len(rows)


def ridge_table(z, y, wt, folds, used, lams):
    """Линейная часть (numpy): (лучшая регуляризация, прогнозы вслепую, коэффициенты, свободный член)."""
    import numpy as np
    yy, ww, fold = np.asarray(y, dtype=np.float64), np.asarray(wt, dtype=np.float64), np.asarray(folds)
    tried = linear_blind(z, yy, ww, fold, used, lams)
    lam = min(lams, key=lambda value: float((ww * (tried[value] - yy) ** 2).sum()))
    coef, bias = ridge_solve(fit_sums(z, yy, ww), (lam,))[0]
    return lam, tried[lam].tolist(), coef.tolist(), bias


def ridge_plain(z, y, wt, folds, used, lams):
    """То же без numpy (медленно, но работает)."""
    d = len(z[0])
    parts = {}
    for fold in used:
        idx = [i for i, f in enumerate(folds) if f == fold]
        rows, targets, weights = [z[i] for i in idx], [y[i] for i in idx], [wt[i] for i in idx]
        parts[fold] = (*gram(rows, targets, weights), [dot(weights, column) for column in zip(*rows)],
                       sum(weights), dot(weights, targets))

    def solve(skip, lam):
        """Ridge без фолда skip; свободный член считается отдельно."""
        keep = [part for fold, part in parts.items() if fold != skip]
        sw = sum(part[3] for part in keep) or 1e-9
        xm = [sum(column) / sw for column in zip(*(part[2] for part in keep))]
        ym = sum(part[4] for part in keep) / sw
        a, b = [[0.0] * d for _ in range(d)], [0.0] * d
        for i in range(d):
            for j in range(i + 1):
                a[i][j] = a[j][i] = sum(part[0][i][j] for part in keep) - sw * xm[i] * xm[j]
            a[i][i] += lam
            b[i] = sum(part[1][i] for part in keep) - sw * xm[i] * ym
        w = cholesky_solve(a, b)
        return w, ym - dot(w, xm)

    best = (float("inf"), lams[0], [dot(wt, y) / sum(wt)] * len(y))
    for lam in lams if len(used) > 1 else ():
        pred = [0.0] * len(y)
        for fold in used:
            w, bias = solve(fold, lam)
            for i, f in enumerate(folds):
                if f == fold:
                    pred[i] = clamp(bias + dot(w, z[i]))
        best = min(best, (sum(wi * (p - t) ** 2 for wi, p, t in zip(wt, pred, y)), lam, pred), key=lambda row: row[0])
    return best[1], best[2], *solve(None, best[1])


def train(store, quick=False, verbose=True, samples=None, save=True):
    """Кросс-валидация → выбор регуляризации и долей ансамбля → финал."""
    until = time.time()
    if samples is None:
        samples = load_samples(store, quick)
    scores = [s[1] for s in samples]
    if len(samples) < MIN_RATINGS or max(scores) - min(scores) < 3:
        if verbose:
            print(yellow(f"Оценок: {len(samples)}. Для обучения нужно ≥{MIN_RATINGS} "
                         "и обязательно с плохими: выберите «2» и оцените "
                         "несколько десятков фото."))
        return None
    started = time.time()

    def stage(number, text):
        set_status(f"Обучение, шаг {number} из 4: {text}")
        if verbose:
            print(f"  {bar(number, 4, 10, cyan)} {text}", flush=True)

    stage(1, "нормализация признаков")
    feats = [s[0] for s in samples]
    y = [s[1] for s in samples]
    wt = [s[2] for s in samples]
    try:
        import numpy as np
    except ImportError:
        np = None
    if np is not None:
        table = np.asarray(feats, dtype=np.float64)
        mean, std = table.mean(0).tolist(), np.maximum(table.std(0), 0.03).tolist()
        z = np.clip((table - mean) / std, -4.0, 4.0)
    else:
        mean = [sum(c) / len(c) for c in zip(*feats)]
        std = [max(math.sqrt(sum((v - m) ** 2 for v in c) / len(c)), 0.03)
               for c, m in zip(zip(*feats), mean)]
        z = [[clamp((v - m) / s, -4.0, 4.0) for v, m, s in zip(f, mean, std)]
             for f in feats]

    folds, shoots = make_folds(samples, 5), False
    if store is not None and np is not None:
        try:
            folds, shoots = shoot_folds(store, samples, folds)
        except Exception as exc:                  # без деления по съёмкам обучение всё равно пройдёт
            print(yellow(f"  съёмки не разделены: {str(exc)[:80]}"))
    used = sorted(set(folds))
    k = len(used)
    center = dot(wt, y) / sum(wt)

    stage(2, "подбор ridge-регуляризации")
    oof = [[center] * len(y) for _ in range(3)]     # ridge, сеть, соседи
    lams = (30.0,) if quick or k < 2 else (10.0, 30.0, 100.0, 300.0)
    best_lam, oof[0], ridge, bias = (ridge_plain if np is None else ridge_table)(z, y, wt, folds, used, lams)

    epochs = max(8, min(60, 24000 // len(y)))
    stage(3, "проверка на отложенных фото")

    def fold_members(fold):
        """Сеть и соседи вслепую для одного фолда: (номера фото, прогнозы сети, прогнозы соседей)."""
        tr = [i for i in range(len(y)) if folds[i] != fold]
        te = [i for i in range(len(y)) if folds[i] == fold]
        rows, near = z[tr] if np is not None else [z[i] for i in tr], tr[:KNN_MEMORY]
        rel = relevance(rows, [y[i] for i in tr], [wt[i] for i in tr])
        top, net = top_features(rel), None
        if not quick:
            net = Net(len(top), seed=fold)
            net.fit(rows[:, top] if np is not None else [[row[j] for j in top] for row in rows],
                    [y[i] for i in tr], [wt[i] for i in tr], epochs, fold)
        if np is not None:
            part, pull = z[:, top], np.asarray(rel)[top]
            memory = part[near] * pull, np.asarray([y[i] for i in near]), np.asarray([wt[i] for i in near])
            return (te, np.clip(net.many(part[te]), 0.0, 10.0).tolist() if net else None,
                    knn_many(part[te] * pull, memory).tolist())
        memory = [(weigh(z[i], rel, top), y[i], wt[i]) for i in near]
        return (te, [clamp(net.predict([z[i][j] for j in top])) for i in te] if net else None,
                [knn_predict(weigh(z[i], rel, top), memory) for i in te])

    many = len(y) >= SPREAD_FROM
    for te, guess, near in spread([functools.partial(fold_members, fold) for fold in used], many and not quick) if k >= 2 else ():
        for n, i in enumerate(te):
            oof[1][i], oof[2][i] = guess[n] if guess else oof[0][i], near[n]

    # деревья: четвёртый участник; отключаются сами, если numpy нет или они не помогают
    gb_cal, gb_state, gb_trees = None, None, (100 if quick else GB_TREES)
    if k >= 2:
        try:
            gb_cal, gb_oof, gb_state = gb_cross_check(feats, y, wt, folds, used, gb_trees, final=True)
            if gb_cal:
                oof.append(gb_oof)
        except Exception as exc:                  # обучение не должно падать из-за деревьев
            gb_cal = None
            if verbose:
                print(yellow(f"  деревья пропущены: {str(exc)[:80]}"))

    # доли участников: перебор с шагом 0.1, сумма долей = 1
    best_blend, best_err = [1.0] + [0.0] * (len(oof) - 1), float("inf")
    # ошибка любой смеси складывается из попарных сумм: сами оценки перебирать для каждой смеси не нужно
    cross = [[sum(w * p * q for w, p, q in zip(wt, a, b)) for b in oof] for a in oof]
    aim = [sum(w * p * t for w, p, t in zip(wt, a, y)) for a in oof]
    for blend in blend_grid(len(oof), quick):
        err = sum(a * (sum(b * c for b, c in zip(blend, row)) - 2 * t) for a, row, t in zip(blend, cross, aim))
        if err < best_err - 1e-9:
            best_err, best_blend = err, blend
    final = [dot(best_blend, col) for col in zip(*oof)]
    if len(best_blend) == 4 and best_blend[3] == 0:
        best_blend, gb_cal = best_blend[:3], None      # деревья не пригодились — не храним

    emb_state = phone_state = None
    view = phone_view(store) if store is not None else "center"
    if store is not None and save and not quick and k >= 2:
        try:
            view = choose_view(store, samples, y, wt, folds, used, final, verbose)
        except Exception as exc:                  # проверка нового взгляда обучению не мешает
            print(yellow(f"  взгляд на фото целиком пропущен: {str(exc)[:80]}"))
    deep = bool(store is not None and store.get("deep"))
    if store is not None and save and not quick and k >= 2:
        try:
            emb_vectors(store)
            deep = choose_deep(store, samples, y, wt, folds, used, final, shoots, verbose)
        except Exception as exc:                  # без подробностей обучение пройдёт как раньше
            deep = False
            print(yellow(f"  подробности пропущены: {str(exc)[:80]}"))
    before_emb, members, scout, trouble = final, {}, None, {}   # оба вида векторов сравниваем с одной основой
    for key, name, loader, vectors in (("emb", "ViT-L-14", emb_vectors, EMB_DEEP if deep else EMB_VECS),
                                       ("emb2", "телефона", phone_vectors, PHONE_VECS)):
        try:
            if store is not None:
                loader(store, view) if key == "emb2" else loader(store)
            found = emb_fit(samples, y, wt, folds, used, quick, before_emb, vectors=vectors,
                            ignored=ignored_photos(store), days=rating_days(store), shoots=shoots, soft=doubted(store),
                            spare=key == "emb2" and "emb" in members) if k >= 2 else None
            if found and found["weak"]:           # рядом с сильной не нужна, но при сборе судит в разы быстрее
                scout = found["state"]
            elif found:
                members[key] = found
                if verbose:
                    print(f"  векторы {name}: доля в прогнозе {found['state']['share']:.0%} "
                          f"(на {found['state']['n']} фото)", flush=True)
        except Exception as exc:                  # векторы — бонус: обучение из-за них не падает
            print(yellow(f"  векторы {name} пропущены: {str(exc)[:80]}"))
            trouble[key] = str(exc)[:150] or type(exc).__name__
    if store is not None and save:
        store.put("vectors_trouble", trouble)
    both = both_fit(members["emb"], members["emb2"], y, wt, before_emb) if len(members) == 2 else None
    if both:
        members["emb"]["state"]["both"] = both
    shares = {key: found["state"]["share"] for key, found in members.items()}
    final, strict = (mix_views(before_emb, {key: found[kind] for key, found in members.items()}, shares, both) for kind in ("plain", "strict"))
    third = None
    if store is not None and k >= 2:
        try:
            third_vectors(store)
            third = third_fit(store, samples, y, wt, folds, used, quick, strict, shoots)
        except Exception as exc:                  # как и остальные векторы: обучение из-за них не падает
            print(yellow(f"  третья нейросеть пропущена: {str(exc)[:80]}"))
    if third:
        final, strict = (add_third(rows, third[kind], third["state"]["share"]) for rows, kind in ((final, "plain"), (strict, "strict")))
        if verbose:
            print(f"  третья нейросеть: доля в прогнозе {third['state']['share']:.0%} (на {third['state']['n']} фото)", flush=True)
    emb_state = members["emb"]["state"] if "emb" in members else None
    phone_state = members["emb2"]["state"] if "emb2" in members else None

    # метрики только по предсказаниям «вслепую»
    mae = sum(abs(p - t) for p, t in zip(final, y)) / len(y)
    avg = sum(y) / len(y)
    base = sum(abs(avg - t) for t in y) / len(y) or 1e-9
    accuracy = yes_no_rate(final, y)
    pairs = pair_rate(final, y)
    if pairs is None:
        pairs = 0.5
    check = train_check(store, samples, final, y, pairs, 2 if shoots else 1) if store is not None and not quick else None
 
    stage(4, "финальное обучение")
    rel = relevance(z, y, wt)
    top = top_features(rel)

    def whole_net(seed):
        net = Net(len(top), seed=100 + seed)
        net.fit(z[:, top] if np is not None else [[row[j] for j in top] for row in z], y, wt, epochs, seed)
        return net.state()
    nets = spread([functools.partial(whole_net, seed) for seed in range(0 if quick else 3)], many)
    if gb_cal and gb_state is None:                   # финальное обучение не вышло: возвращаемся к трём участникам
        best_blend, gb_cal = best_blend[:3], None
        final = [dot(best_blend, col) for col in zip(*oof[:3])]
    gb_state = gb_state if gb_cal else None
    metrics = {"n": len(y), "mae": mae, "base": base, "acc": accuracy,
               "pairs": pairs, "seconds": time.time() - started,
               "trees": round(best_blend[3], 2) if len(best_blend) == 4 else 0.0,
               "emb": emb_state["share"] if emb_state else 0.0,
               "emb2": phone_state["share"] if phone_state else 0.0,
               "third": third["state"]["share"] if third else 0.0}
    if check:
        metrics["check"] = {**check, "strict": pair_rate(strict, y)}
    data = {"ver": FEATURE_VERSION, "mean": mean, "std": std, "ridge": ridge,
            "bias": bias, "rel": rel, "top": top, "nets": nets,
            "blend": best_blend, "metrics": metrics, "count": len(y),
            "calib": calibration_table(final, y),
            **({"gb": gb_state, "gb_cal": gb_cal} if gb_state else {}),
            **({"emb": emb_state} if emb_state else {}),
            **({"emb2": phone_state} if phone_state else {}),
            **({"scout": scout} if scout else {}),
            **({"third": third["state"]} if third else {}),
            "gold": gold_fit(samples, deep) if members else {},
            "odds": odds_table(strict, y),
            "full": not quick, "stamp": time.time(), "until": until, "rev": MODEL_REV, "view": view,
            "memory": [(weigh(z[i], rel, top), y[i], wt[i])
                       for i in range(min(len(y), KNN_MEMORY))]}
    if members and check:
        try:
            metrics["levels"] = level_rates(final, y)
            metrics["growth"] = growth_rate(samples, y, wt, folds, members)
            top_metrics = top_check(samples, y, strict, folds, deep=deep)
            if top_metrics:
                metrics["top"] = top_metrics
            if save:
                store.put("blind_base", {"v": {f"{smp[3]:016x}": [round(p, 3), f] for smp, p, f in zip(samples, before_emb, folds)}})
                note_progress(store, strict, y, sorted(set().union(*(found["strict"] for found in members.values()))))
        except Exception as exc:                  # это только отчёт: обучение из-за него не падает
            print(yellow(f"  проверка верхушки пропущена: {str(exc)[:80]}"))
    before = store.get("model") or {} if store is not None else {}
    if emb_state and deep:                        # фото, где подробностей ещё нет, пусть судит прежний судья
        old = (before.get("emb") or {}).get("old") or (before.get("emb") if not (before.get("emb") or {}).get("deep") else None)
        if old:
            old = {k: v for k, v in old.items() if k not in ("both", "old")}
            emb_state["old"] = renew_head(store, old, EMB_VECS, samples, rating_days(store)) or old
    if not save:
        return Model(data)
    if view == "whole":                           # прежний судья остаётся для фото, которые целиком ещё не посмотрены
        old = before.get("emb2old") or ((before.get("emb2") or {}) if (before.get("view") or "center") == "center" else {})
        if old and not old.get("near"):
            data["emb2old"] = old
    if view != phone_view(store):                 # у нового взгляда своя очередь на просмотр
        store.put("view_new", True)
    save_model(store, data)
    store.put("last_train", {"ts": time.time(), "n": len(y), "quick": bool(quick),
                             "acc": accuracy, "pairs": pairs, "mae": mae, "base": base})
    store.put("train_history",
              (store.get("train_history", []) +
               [{"ts": int(time.time()), "n": len(y), "acc": round(accuracy, 3),
                 "pairs": round(pairs, 3), "quick": bool(quick), "check": 2 if shoots else 1}])[-60:])
    if not quick:
        if members:
            note_suspects(store, samples, y, strict)
        else:
            store.put("suspects", [])
        store.put("pairwise_history",
                  (store.get("pairwise_history", []) + [round(pairs * 100)])[-30:])
    return Model(data)


# ───────────────────────────── 7. Действия ──────────────────────────────
class App:
    def __init__(self, args):
        self.store = Store(Path(args.db).expanduser())
        shared = Path("/storage/emulated/0")
        default_home = ((shared / "JuicyVault") if (shared / "JuicyVault").is_dir()
                        else (shared / "Curator" if os.access(shared, os.W_OK)
                              else Path.home() / "Curator"))
        self.home = Path(args.home or self.store.get("home")
                         or default_home).expanduser().resolve()
        safe_source = shared / "JuicyVault" / "SAFE_PHOTOS"
        default_source = (safe_source if safe_source.is_dir() else
                          (shared / "DCIM" if shared.is_dir() else Path.cwd()))
        self.source = Path(args.source or self.store.get("source")
                           or default_source).expanduser().resolve()
        self.store.put("home", str(self.home))
        self.store.put("source", str(self.source))
        self.review = self.home / "review"
        self.best_dir = self.home / BEST_DIR_NAME      # создаётся при первом сохранении
        self.db_path = Path(args.db).expanduser()
        self.liked = self.home / "liked"
        self.disliked = self.home / "disliked"
        # Public, easy-to-find label folders inside the gallery root.
        # They are excluded from the normal gallery scan and never modify originals.
        def existing_label_folder(label, fallback):
            if self.source.is_dir():
                try:
                    match = next((p for p in self.source.iterdir()
                                  if p.is_dir() and p.name.casefold() == label.casefold()), None)
                    if match is not None:
                        return match
                except OSError:
                    pass
            return fallback
        self.public_liked = existing_label_folder("Liked", self.source / "Liked")
        self.public_disliked = existing_label_folder("Disliked", self.source / "Disliked")
        if self.source.is_dir():
            self.public_liked.mkdir(parents=True, exist_ok=True)
            self.public_disliked.mkdir(parents=True, exist_ok=True)
        self.status_file = Path(args.db).expanduser().with_suffix(".status")
        for folder in (self.review, self.liked, self.disliked):
            folder.mkdir(parents=True, exist_ok=True)
        self.focus = self.store.get("focus", "")     # где искать ("" = везде)
        self.workers = max(1, min(args.workers, 3))
        # Retained only for CLI compatibility; original files are never moved.
        self.move = False
        self.liked_from = (Path(args.liked_from).expanduser().resolve()
                           if args.liked_from else None)
        # Сначала сохраняем привычный путь проекта. Если там модели нет,
        # используем уже установленную MobileCLIP-S2 из штатного установщика.
        model_candidates = [
            Path(args.vision_model).expanduser() if args.vision_model else None,
            Path.home() / "curator_models" / "mobileclip_s2" / "vision_model_int8.onnx",
            self.source / "models" / "vision_model.onnx",
            self.home / "models" / "vision_model.onnx",
        ]
        self.vision_model = next(
            (p.resolve() for p in model_candidates if p is not None and p.is_file()),
            next((p.resolve() for p in model_candidates if p is not None),
                 self.home / "models" / "vision_model.onnx"))
        self.vision = None



# ─────────────────────── Vision Engine (optional ONNX) ──────────────────────
class VisionEngine:
    """MobileCLIP-S2 ONNX image encoder; outputs normalized 512D embeddings."""
    # Official Xenova MobileCLIP-S2 quantized ONNX variant.
    MODEL_ID = "mobileclip-s2-xenova-quantized-256"
    whole = False                                 # True: фото целиком с полями, а не средний квадрат (см. eye)
    EXPECTED_SHA256 = "16e40c4f6be7111ebc8230d0ae8dce6314a1e5e3ac010584e9c256e7acb7262d"
    def __init__(self, model_path):
        try:
            import numpy as np
            import onnxruntime as ort
        except ImportError as exc:
            raise RuntimeError("Для Vision Engine нужны numpy и onnxruntime. "
                               "Если onnxruntime недоступен в Termux, этот режим пока не запустится.") from exc
        if not model_path.is_file():
            raise RuntimeError(f"Не найден ONNX-файл визуальной модели: {model_path}")
        self.np = np
        # Не даём незнакомому или повреждённому файлу молча стать «моделью».
        digest = hashlib.sha256()
        with model_path.open("rb") as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                digest.update(chunk)
        if digest.hexdigest() != self.EXPECTED_SHA256:
            raise RuntimeError("SHA-256 MobileCLIP-S2 не совпадает с проверенной моделью.")
        available = set(ort.get_available_providers())
        providers = [p for p in ("NnapiExecutionProvider",
                                 "XnnpackExecutionProvider",
                                 "CPUExecutionProvider") if p in available]
        if not providers:
            providers = ["CPUExecutionProvider"]
        # Потоки и ускоритель подбираются измерением на этом телефоне; NEIRO_VISION_THREADS=2 — щадящий режим.
        self.session, self.crowd = _big_module().crowd_session(model_path, (1, 3, 256, 256), providers)
        inputs, outputs = self.session.get_inputs(), self.session.get_outputs()
        if not inputs or not outputs:
            raise RuntimeError("В ONNX-модели отсутствуют входы или выходы.")
        self.input_name = inputs[0].name
        self.output_name = outputs[0].name
        shape = inputs[0].shape
        if len(shape) != 4 or shape[1:] != [3, 256, 256]:
            raise RuntimeError(f"Неожиданный вход MobileCLIP: {shape}; ожидался [batch,3,256,256].")
        self.providers = self.session.get_providers()

    def encode(self, path):
        return self.infer(self.load(path))

    def load(self, path):
        np = self.np
        with Image.open(path) as im:
            # Decode JPEGs at reduced resolution where Pillow supports draft().
            # Thumbnail before RGB conversion keeps peak RAM bounded on Android.
            im.draft("RGB", (512, 512))
            im = ImageOps.exif_transpose(im)
            im.thumbnail((512, 512), Image.Resampling.BILINEAR)
            w, h = im.size
            if w < 1 or h < 1:
                raise ValueError("Изображение имеет нулевой размер.")
            if self.whole:                        # поля вместо обрезки: видно всё, пропорции фигуры не меняются
                side = max(w, h)
                field = Image.new("RGB", (side, side), (128, 128, 128))
                field.paste(im.convert("RGB"), ((side - w) // 2, (side - h) // 2))
                im = field
            else:
                side = min(w, h)
                left, top = (w - side) // 2, (h - side) // 2
                im = im.crop((left, top, left + side, top + side))
            im = im.resize((256, 256), Image.Resampling.BILINEAR).convert("RGB")
            x = np.asarray(im, dtype=np.float32) / 255.0
        # Xenova MobileCLIP-S2 preprocessor: rescale to [0,1], no mean/std normalization.
        return x.transpose(2, 0, 1)[None, ...].astype(np.float32)

    def infer(self, x):
        np = self.np
        out = self.session.run([self.output_name], {self.input_name: x})[0]
        vec = np.asarray(out, dtype=np.float32).reshape(-1)
        if vec.size != 512 or not np.isfinite(vec).all():
            raise RuntimeError(f"Некорректный эмбеддинг MobileCLIP: размер={vec.size}, конечные={bool(np.isfinite(vec).all())}")
        norm = float(np.linalg.norm(vec))
        if not math.isfinite(norm) or norm <= 1e-12:
            raise RuntimeError("Визуальная модель вернула нулевой или некорректный вектор")
        vec /= norm
        return array("f", vec.tolist()).tobytes()


def vision_status(app):
    """Почему «зрение» (MobileCLIP) работает или не работает. Ничего тяжёлого не запускает."""
    import importlib.util
    store, db = app.store, app.store.db
    out = {"numpy": importlib.util.find_spec("numpy") is not None,
           "onnxruntime": importlib.util.find_spec("onnxruntime") is not None,
           "model_path": str(app.vision_model), "model_file": Path(app.vision_model).is_file()}
    out["embedded"] = db.execute("SELECT COUNT(*) FROM vision_embeddings WHERE model_id=?",
                                 (VisionEngine.MODEL_ID,)).fetchone()[0]
    out["rated_total"] = db.execute(
        "SELECT COUNT(DISTINCT path) FROM ratings WHERE path IS NOT NULL "
        "AND origin IN ('import','manual')").fetchone()[0]
    out["rated_embedded"] = db.execute(
        "SELECT COUNT(DISTINCT r.path) FROM ratings r JOIN vision_embeddings v ON v.path=r.path "
        "WHERE v.model_id=? AND r.origin IN ('import','manual')", (VisionEngine.MODEL_ID,)).fetchone()[0]
    saved = store.get("diag_report")
    out["diag"] = saved.get("text") if isinstance(saved, dict) else None
    ranker = store.get("vision_ranker")
    out["ranker"] = ({"enabled": bool(ranker.get("enabled")), "n": ranker.get("n"),
                      "metrics": ranker.get("metrics")} if ranker else None)
    # Человеческий вывод и следующий шаг
    if not out["numpy"] or not out["onnxruntime"]:
        out["verdict"] = ("Зрение выключено: не установлен " +
                          ("numpy" if not out["numpy"] else "onnxruntime") +
                          ". Без него работают только простые признаки (цвет, резкость).")
        out["next"] = "Установите пакет в Termux (для onnxruntime ищите python-onnxruntime в tur-repo)."
    elif not out["model_file"]:
        out["verdict"] = "Нет файла визуальной модели."
        out["next"] = f"Положите ONNX-файл MobileCLIP-S2 сюда: {out['model_path']}"
    elif out["rated_total"] and out["rated_embedded"] < out["rated_total"] * 0.8:
        out["verdict"] = (f"Зрение включено, но проанализировано {out['rated_embedded']} из "
                          f"{out['rated_total']} ваших оценённых фото.")
        out["next"] = "Откройте «Ещё» → «Ручные инструменты» → «Визуальный индекс» (долго, идёт в фоне)."
    elif ranker is None:
        out["verdict"] = "Фото проанализированы, визуальная модель ещё не обучалась."
        out["next"] = "Нужно хотя бы по 12 лайков и дизлайков среди проанализированных фото."
    else:
        m = ranker.get("metrics") or {}
        pair = m.get("pairwise")
        plain = m.get("pairwise_plain")
        out["verdict"] = ("Зрение работает" if ranker.get("enabled") else
                          "Зрение пока не лучше случайного") + \
                         (f": ранжирование {pair:.0%} (проверка по целым сериям фото)" if pair is not None else "") + \
                         (f"; обычная проверка {plain:.0%}" if plain is not None else "")
        out["next"] = ("" if ranker.get("enabled") else
                       "Модель не прошла проверку (нужно ≥56%) и поэтому не влияет на результат.")
    return out


def data_diagnosis(app):
    """Что мешает модели: шум в оценках, перекос классов, здоровье визуальных признаков.

    Ничего не меняет: только читает базу и пишет отчёт (показывается в панели под «👁»).
    """
    store, db = app.store, app.store.db
    lines = []
    rows = db.execute("SELECT score,origin,dhash,path FROM ratings WHERE dhash IS NOT NULL").fetchall()
    def klass(score):
        return 1 if score >= LIKE_LINE else 0 if score <= STRONG_MINUS else None
    counts = {}
    for score, origin, _h, _p in rows:
        key = (origin if origin in ("manual", "import") else "other", klass(score))
        counts[key] = counts.get(key, 0) + 1
    def n(origin, k):
        return counts.get((origin, k), 0)
    middle = sum(v for (o, k), v in counts.items() if k is None)
    lines.append(f"Оценки: вручную 👍{n('manual', 1)} 👎{n('manual', 0)}, из папок 👍{n('import', 1)} 👎{n('import', 0)}, "
                 f"средних (4–5) {middle}.")
    # противоречия: почти одинаковые фото с противоположными оценками
    unique = {}
    for score, _o, h, _p in rows:
        k = klass(score)
        if k is not None:
            unique.setdefault(int(h, 16), set()).add(k)
    hashes = list(unique)
    parts, size = DUP_DISTANCE + 1, 64 // (DUP_DISTANCE + 1)
    mask = (1 << size) - 1
    buckets = [{} for _ in range(parts)]
    for i, value in enumerate(hashes):
        for idx in range(parts):
            chunk = (value >> (idx * size)) & mask if idx < parts - 1 else value >> (idx * size)
            buckets[idx].setdefault(chunk, []).append(i)
    pairs, conflicts = set(), 0
    for bucket in buckets:
        for members in bucket.values():
            if len(members) < 2 or len(members) > 400:
                continue
            for a in range(len(members)):
                for b in range(a + 1, len(members)):
                    i, j = members[a], members[b]
                    if (i, j) in pairs or hamming(hashes[i], hashes[j]) > DUP_DISTANCE:
                        continue
                    pairs.add((i, j))
                    if unique[hashes[i]] != unique[hashes[j]] or len(unique[hashes[i]]) > 1:
                        conflicts += 1
    share = 100 * conflicts / len(pairs) if pairs else 0
    identical = sum(len(v) > 1 for v in unique.values())
    lines.append(f"Противоречия: одинаковых фото с разными оценками {identical}; почти одинаковых пар {len(pairs)}, "
                 f"из них с противоположными оценками {conflicts} ({share:.0f}%). "
                 "Чем больше противоречий, тем ниже потолок точности.")
    # что отличает лайки от дизлайков среди простых признаков (AUC 0,5 = нет различия)
    feats = db.execute("SELECT feats,score FROM ratings WHERE ver=? AND feats IS NOT NULL "
                       "ORDER BY ts DESC LIMIT 6000", (FEATURE_VERSION,)).fetchall()
    data = [(unpack(blob), klass(score)) for blob, score in feats if klass(score) is not None]
    positives = sum(k for _f, k in data)
    if positives >= 30 and len(data) - positives >= 30:
        npos, nneg = positives, len(data) - positives
        seen_names, results = {}, []
        for index, name in enumerate(NAMES):
            seen_names[name] = seen_names.get(name, 0) + 1
            label = name if NAMES.count(name) == 1 else f"{name} №{seen_names[name]}"
            column = sorted((row[0][index], row[1]) for row in data)
            rank_sum, i = 0.0, 0
            while i < len(column):
                j = i
                while j + 1 < len(column) and column[j + 1][0] == column[i][0]:
                    j += 1
                average = (i + j) / 2 + 1
                rank_sum += average * sum(k for _v, k in column[i:j + 1])
                i = j + 1
            auc = (rank_sum - npos * (npos + 1) / 2) / (npos * nneg)
            results.append((abs(auc - 0.5), auc, label))
        results.sort(reverse=True)
        lines.append("Что отличает ваши лайки (простые признаки, 0,50 = нет различия):")
        for _gap, auc, label in results[:8]:
            lines.append(f"  {label}: {'у лайков выше' if auc > 0.5 else 'у лайков ниже'} ({auc:.2f})")
    # визуальные признаки
    try:
        import numpy as np
        emb = db.execute(
            "SELECT v.embedding,r.score,r.origin FROM vision_embeddings v JOIN ratings r ON r.path=v.path "
            "WHERE v.model_id=? AND r.origin IN ('manual','import') LIMIT 6000", (VisionEngine.MODEL_ID,)).fetchall()
    except ImportError:
        emb = []
        np = None
    samples = []
    if np is not None:
        for blob, score, origin in emb:
            vec = np.frombuffer(blob, dtype=np.float32)
            k = klass(score)
            if vec.size == 512 and np.isfinite(vec).all() and k is not None and np.linalg.norm(vec) > 1e-9:
                samples.append((vec / np.linalg.norm(vec), k, origin))
    if len(samples) >= 200:
        x = np.asarray([row[0] for row in samples], dtype=np.float32)
        y = np.asarray([row[1] for row in samples])
        rng = np.random.default_rng(1)
        idx = rng.choice(len(x), min(len(x), 1500), replace=False)
        sub = x[idx]
        sim = sub @ sub.T
        np.fill_diagonal(sim, -1)
        random_cos = float(np.mean(sim[sim > -1]))
        nearest = np.argmax(sim, axis=1)
        same = float(np.mean(y[idx][nearest] == y[idx]))
        p = float(y[idx].mean())
        chance = p * p + (1 - p) * (1 - p)
        lines.append(f"Визуальные признаки: средняя схожесть случайных фото {random_cos:.2f} "
                     "(около 1,0 было бы признаком сломанных векторов). "
                     f"Ближайший сосед по виду имеет ту же оценку в {same:.0%} случаев (случайно было бы {chance:.0%}).")
        for origin, label in (("manual", "только ваши оценки"), ("import", "только оценки из папок")):
            part = [(r[0], r[1], 1.0, i) for i, r in enumerate(samples) if r[2] == origin]
            if len(part) >= 200 and sum(r[1] for r in part) >= 20 and sum(1 - r[1] for r in part) >= 20:
                cv = _vision_cv(part)
                if cv:
                    lines.append(f"  Визуальная модель, {label}: {cv['pairwise']:.0%} (по целым сериям).")
    else:
        lines.append("Визуальных признаков для проверки пока мало (нужно ≥200 оценённых фото).")
    report = "\n".join(lines)
    store.put("diag_report", {"ts": time.time(), "text": report})
    return report


def _auc(rows):
    """Вероятность, что у случайного лайка прогноз выше, чем у случайного дизлайка (0,5 = случайно)."""
    good = [p for k, p, _ts in rows if k == 1]
    bad = [p for k, p, _ts in rows if k == 0]
    if len(good) < 12 or len(bad) < 12:
        return None
    if max(p for _k, p, _t in rows) - min(p for _k, p, _t in rows) < 0.05:
        return None                      # одинаковый прогноз у всех: оценка не имеет смысла
    bad.sort()                               # поиском, а не перебором всех пар: оценок уже тысячи
    wins = sum(bisect.bisect_left(bad, g) + bisect.bisect_right(bad, g) for g in good) / 2
    return wins / (len(good) * len(bad))


# ───────────────────────────── Теги фото ────────────────────────────────
TAG_ADJUST: dict[int, float] = {}     # отпечаток фото → поправка к прогнозу (если теги помогают)
TAG_SMOOTH = 5.0                      # «щепотка» среднего: тег с 1–2 фото почти ничего не весит
TAG_MIN_N = 3                         # тег учитывается, если встретился хотя бы на стольких оценённых фото
TAG_MAX_ADJ = 1.5                     # максимум ±1,5 балла из 10: теги подсказывают, но не решают
SITE_MIN = 10                         # со скольких оценок судим, нравится ли вам сайт
TAG_AUC_ON = 0.58                     # включаем только если на проверке теги реально различают лайки


def _logit(p):
    p = min(max(p, 1e-3), 1 - 1e-3)
    return math.log(p / (1 - p))


class _PidProc:
    """Парсер, запущенный прошлой панелью: управляем им по номеру процесса (как subprocess.Popen)."""

    def __init__(self, pid):
        self.pid, self.returncode = int(pid), None

    def poll(self):
        if self.returncode is None and not _harvest_module().pid_alive(self.pid):
            self.returncode = 0
        return self.returncode

    def terminate(self):
        try:
            os.kill(self.pid, signal.SIGTERM)
        except OSError:
            pass


def _harvest_module():
    """neiro_harvest.py лежит рядом с панелью; импортируем по пути файла, не завися от текущей папки."""
    import importlib.util
    cached = sys.modules.get("neiro_harvest")
    if cached is not None:
        return cached
    path = Path(__file__).resolve().parent / "neiro_harvest.py"
    spec = importlib.util.spec_from_file_location("neiro_harvest", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules["neiro_harvest"] = module
    try:
        spec.loader.exec_module(module)
    except Exception:
        sys.modules.pop("neiro_harvest", None)
        raise
    return module


HARVEST_NAME = re.compile(r"([a-zA-Z0-9-]+(?:\.[a-zA-Z0-9-]+)+)_\d{5,}_[0-9a-f]{8}\.\w+$")      # так парсер называет файлы


def web_addresses(text):
    """Адреса сайтов из любого текста: адрес могли вставить и без https://."""
    words = [w.strip("()<>\"'.…") for w in re.split(r"[\s,;›]+", str(text))]
    return list(dict.fromkeys(w if w.startswith(("http://", "https://")) else f"https://{w}" for w in words
                              if re.fullmatch(r"https?://[^/\s@]+(?:[/?#]\S*)?|(?:[\w-]+\.)+[^\W\d_]{2,}(?:[/?#]\S*)?", w)))


def site_host(url):
    """Имя сайта из адреса: «www.Site.com/page» → «site.com». Не адрес: пусто."""
    try:
        return urlparse(str(url or "")).netloc.lower().removeprefix("www.")
    except ValueError:
        return ""


def import_tags(app, quiet=False):
    """Теги и сайт из harvest_manifest.jsonl (их пишет парсер) → таблицы photo_tags и photo_from по отпечатку фото.

    Оригиналы не трогаем. Файл, которого сейчас нет в базе, пропускаем (не удаляем ничего).
    """
    try:
        harvest_module = _harvest_module()
    except Exception:
        return 0
    source, db = Path(app.source), app.store.db
    added, done = 0, app.store.get("tags_done2") or {}
    try:
        for root, dirs, files in os.walk(str(source)):
            if root[len(str(source)):].count(os.sep) >= 4:
                dirs[:] = []
            if harvest_module.MANIFEST not in files:
                continue
            rows = []
            known = dict(db.execute("SELECT path,dhash FROM photos WHERE dhash IS NOT NULL AND path>=? AND path<?",
                                    path_bounds(root.rstrip("/") + "/")))
            try:
                mark = [os.path.getsize(os.path.join(root, harvest_module.MANIFEST)), len(known)]
                if done.get(root) == mark:        # с прошлого раза здесь ничего не прибавилось
                    continue
                for line in (Path(root) / harvest_module.MANIFEST).read_text(
                        encoding="utf-8", errors="replace").splitlines():
                    try:
                        rows.append(json.loads(line))
                    except ValueError:
                        pass
            except OSError:
                continue
            tags_by_file = harvest_module.final_tags(rows)
            for row in rows:                      # страница, с которой взято фото: кадры одной съёмки
                hsh = known.get(os.path.join(root, str(row.get("file"))))
                if hsh and row.get("page"):
                    db.execute("INSERT OR REPLACE INTO photo_shoot VALUES(?,?)", (hsh, f"{zlib.crc32(str(row['page']).encode()):08x}"))
            sites = {row["file"]: site_host(row.get("start") or row.get("page")) for row in rows if row.get("file")}
            for name, site in sites.items():
                hsh = known.get(os.path.join(root, name))
                if not hsh:
                    continue
                if site:
                    db.execute("INSERT OR IGNORE INTO photo_from VALUES(?,?)", (hsh, site))
                for tag in tags_by_file.get(name, ()):
                    cur = db.execute("INSERT OR IGNORE INTO photo_tags VALUES(?,?)", (hsh, tag))
                    added += cur.rowcount
            done[root] = mark
        # Перенесённые и удалённые после оценки: имя файла парсера начинается с сайта.
        for path, hsh in db.execute("""SELECT path,dhash FROM photos WHERE dhash IS NOT NULL AND dhash NOT IN (SELECT dhash FROM photo_from)
                UNION ALL SELECT path,dhash FROM ratings WHERE dhash IS NOT NULL AND dhash NOT IN (SELECT dhash FROM photo_from)""").fetchall():
            name = HARVEST_NAME.search(path or "")
            if name:
                db.execute("INSERT OR IGNORE INTO photo_from VALUES(?,?)", (hsh, name[1].lower().removeprefix("www.")))
        db.commit()
        app.store.put("tags_done2", done)
    except (OSError, sqlite3.Error):
        return added
    if added and not quiet:
        print(f"Теги фото: добавлено {added}")
    return added


def _tag_rows(store):
    """Оценённые фото с тегами: [(dhash, понравилось 1/0, [теги])]. 👌 это не «понравилось»."""
    by_photo: dict[str, list] = {}
    for dh, tag in store.db.execute("SELECT dhash,tag FROM photo_tags"):
        by_photo.setdefault(dh, []).append(tag)
    rows, seen = [], set()
    for dh, score in store.db.execute("SELECT dhash,score FROM ratings WHERE dhash IS NOT NULL ORDER BY ts DESC"):
        if dh in seen or dh not in by_photo:
            continue
        seen.add(dh)
        rows.append((dh, int(score >= STRONG_PLUS), sorted(by_photo[dh])))
    return rows, by_photo


def _tag_effects(counts, base):
    """Вес тега = насколько ваша доля лайков на нём выше обычной (в логитах, со сглаживанием)."""
    effects = {}
    for tag, (n, likes) in counts.items():
        if n >= TAG_MIN_N:
            rate = (likes + TAG_SMOOTH * base) / (n + TAG_SMOOTH)
            effects[tag] = _logit(rate) - _logit(base)
    return effects


def tag_stats(app):
    """Статистика тегов + честная проверка: помогают ли они угадывать ваши оценки."""
    store = app.store
    total_tagged = store.db.execute("SELECT COUNT(DISTINCT dhash) FROM photo_tags").fetchone()[0]
    rows, by_photo = _tag_rows(store)
    out = {"tagged_photos": total_tagged, "tagged_rated": len(rows), "enabled": False,
           "auc": None, "base": None, "liked": [], "disliked": [], "rates": {}, "reason": ""}
    likes_total = sum(r[1] for r in rows)
    if len(rows) < 30 or likes_total < 8 or len(rows) - likes_total < 8:
        out["reason"] = (f"Пока мало оценённых фото с тегами ({len(rows)}). Скачайте фото парсером "
                         "(теги сохраняются сами), оцените хотя бы 60 из них — тогда появятся выводы.")
        return out
    base = likes_total / len(rows)
    out["base"] = base
    counts: dict[str, list] = {}
    keys: dict[tuple, list] = {}
    for _dh, label, tags in rows:
        key = tuple(tags)
        entry = keys.setdefault(key, [0, 0])
        entry[0] += 1
        entry[1] += label
        for tag in tags:
            cell = counts.setdefault(tag, [0, 0])
            cell[0] += 1
            cell[1] += label
    for tag, (n, likes) in counts.items():
        if n >= TAG_MIN_N:
            out["rates"][tag] = ((likes + TAG_SMOOTH * base) / (n + TAG_SMOOTH), n, likes)
    ordered = sorted(out["rates"].items(), key=lambda kv: -kv[1][0])
    out["liked"] = [(t, r, n, k) for t, (r, n, k) in ordered if r > base][:10]
    out["disliked"] = [(t, r, n, k) for t, (r, n, k) in reversed(ordered) if r < base][:10]
    # Проверка «без подглядывания»: фото той же серии (те же теги) не участвуют в оценке самого себя.
    held = []
    for _dh, label, tags in rows:
        m, k_likes = keys[tuple(tags)]
        effects = []
        for tag in tags:
            n, likes = counts[tag]
            n, likes = n - m, likes - k_likes
            if n >= TAG_MIN_N:
                rate = (likes + TAG_SMOOTH * base) / (n + TAG_SMOOTH)
                effects.append(_logit(rate) - _logit(base))
        if effects:
            held.append((label, sum(effects) / len(effects), 0))
    out["checked"] = len(held)
    out["auc"] = _auc(held) if len(held) >= 40 else None
    if out["auc"] is None:
        out["reason"] = "Для проверки нужно больше оценённых фото с разными тегами."
    elif out["auc"] >= TAG_AUC_ON:
        out["enabled"] = True
    else:
        out["reason"] = (f"Теги угадывают ваши оценки на {out['auc']:.0%} (50% = случайно): "
                         "это слабый признак, в прогноз они не добавляются.")
    return out


def refresh_tag_adjust(store, stats=None, app=None):
    """Пересчитать поправки за теги. Они включаются только после успешной проверки (см. tag_stats)."""
    TAG_ADJUST.clear()
    try:
        stats = stats or (tag_stats(app) if app is not None else None)
        if not stats or not stats.get("enabled"):
            return 0
        base = stats["base"]
        effects = {t: _logit(r) - _logit(base) for t, (r, _n, _k) in stats["rates"].items()}
        by_photo: dict[str, list] = {}
        for dh, tag in store.db.execute("SELECT dhash,tag FROM photo_tags"):
            if tag in effects:
                by_photo.setdefault(dh, []).append(effects[tag])
        for dh, values in by_photo.items():
            try:
                TAG_ADJUST[int(dh, 16)] = clamp(0.8 * sum(values) / len(values), -TAG_MAX_ADJ, TAG_MAX_ADJ,)
            except ValueError:
                pass
    except sqlite3.Error:
        TAG_ADJUST.clear()
    return len(TAG_ADJUST)


def tag_text(stats):
    """Текст блока «🏷 Теги»."""
    if not stats:
        return ""
    lines = [f"Фото с тегами: {stats['tagged_photos']}, из них вы оценили: {stats['tagged_rated']}."]
    if stats["base"] is None:
        lines.append(stats["reason"])
        return "\n".join(lines)
    base = stats["base"]
    lines.append(f"Обычно вам нравится {base:.0%} таких фото.")
    if stats["liked"]:
        lines.append("❤ Чаще нравятся: " + ", ".join(f"{t} {r:.0%} ({k}/{n})" for t, r, n, k in stats["liked"][:8]))
    if stats["disliked"]:
        lines.append("👎 Чаще не нравятся: " + ", ".join(f"{t} {r:.0%} ({k}/{n})" for t, r, n, k in stats["disliked"][:8]))
    if stats["auc"] is not None:
        verdict = ("✅ теги добавлены в прогноз (поправка не больше ±1,5 балла)" if stats["enabled"]
                   else "теги в прогноз не добавлены")
        lines.append(f"Проверка тегов на фото, которых модель не видела: {stats['auc']:.0%} (50% = случайно) — {verdict}.")
    if stats["reason"]:
        lines.append(stats["reason"])
    return "\n".join(lines)


def live_line(store):
    """«Как сбываются прогнозы»: сколько понравилось из фото с таким баллом и сколько модель обещала по проверке вслепую."""
    rows, rates, parts = live_rows(store), live_rates(store), []
    if not rates:
        return ""
    model = Model({"nets": [], "odds": (store.get("model") or {}).get("odds")})
    waited = lambda own: sum(odds(model, pred) for pred in own) / len(own) if model.d["odds"] and own else None
    for key, name in SCORE_BANDS:
        if key in rates:
            low, high = map(float, key.split("-"))
            (rate, n), hope = rates[key], waited([pred for pred, _good in rows if low <= round(pred, 1) < high])
            parts.append(f"{name}: понравилось {rate:.0%} (из {n})" + (f", ждала {hope:.0%}" if hope is not None else ""))
    text = "🎯 Как сбываются прогнозы, последние оценки новых фото: " + "; ".join(parts) + "."
    best = [(pred, good) for pred, good in rows if pred >= 7]
    if len(best) >= LIVE_MIN and waited([p for p, _g in best]) is not None:
        gap = waited([p for p, _g in best]) - sum(g for _p, g in best) / len(best)
        text += (" С баллом от 7 модель обещает заметно больше, чем выходит: её лучшие новые фото стоит оценивать чаще, это «Топ-48»." if gap >= 0.12 else
                 " С баллом от 7 обещания сбываются." if gap <= 0.05 else "")
    strong = sum(pred >= 8 for pred, _good in rows)
    if len(rows) >= 200 and strong < LIVE_MIN:
        text += f" С баллом 8 и выше среди последних {len(rows)} было только {strong}: самое вкусное из скачанного уже оценено, нужны новые сайты."
    return text


def model_health(app, window=150):
    """Честная картина: учится ли модель на самом деле, как ошибается и чего ей не хватает.

    Главное число считается по прогнозу, который модель сделала ДО вашей оценки (он хранится
    в базе вместе с оценкой), поэтому это проверка на фото, которых она не видела.
    """
    store, db = app.store, app.store.db
    again = asked_again(store)
    raw = [row[:3] for row in db.execute("SELECT score,pred,ts,dhash FROM ratings WHERE origin='manual' AND pred IS NOT NULL "
                                         "ORDER BY ts") if row[3] not in again]
    rows = [((1 if s >= LIKE_LINE else 0 if s <= STRONG_MINUS else None), p, ts) for s, p, ts in raw]
    rows = [r for r in rows if r[0] is not None]
    lines, advice = [], []
    manual_likes = db.execute("SELECT COUNT(*) FROM ratings WHERE origin='manual' AND score>=?", (LIKE_LINE,)).fetchone()[0]

    recent, before = rows[-window:], rows[-2 * window:-window]
    now, prev = _auc(recent), _auc(before)
    trend = None
    if now is not None:
        text = f"Честная проверка (прогноз до вашей оценки), последние {len(recent)} оценок: {now:.0%}"
        if prev is not None:
            diff = now - prev
            trend = "up" if diff >= 0.05 else "down" if diff <= -0.05 else "flat"
            word = {"up": "растёт ↑", "down": "падает ↓", "flat": "без заметных изменений"}[trend]
            text += f"; предыдущие {len(before)}: {prev:.0%} → {word}"
        lines.append(text + ".")
    else:
        lines.append("Честная проверка пока невозможна: нужно хотя бы по 12 ваших лайков и дизлайков, "
                     "оценённых при уже обученной модели.")
    # выигрыш от верхней части прогноза
    if now is not None and len(recent) >= 60:
        ordered = sorted(recent, key=lambda r: -r[1])
        top = ordered[:max(10, len(ordered) // 5)]
        low = ordered[-max(10, len(ordered) // 5):]
        top_share = sum(r[0] for r in top) / len(top)
        all_share = sum(r[0] for r in recent) / len(recent)
        lines.append(f"Когда модель считала фото лучшим (верхние 20%), вам нравилось {top_share:.0%}, "
                     f"в целом {all_share:.0%}: выигрыш ×{top_share / all_share:.1f}." if all_share else "")
        wrong_high = sum(1 for r in top if r[0] == 0)
        missed = sum(1 for r in low if r[0] == 1)
        lines.append(f"Ошибки: завысила {wrong_high} из {len(top)} «лучших» (вы поставили дизлайк); "
                     f"занизила {missed} из {len(low)} «худших» (вам они нравились).")
    # обучения
    full = full_runs(store)
    if strict_note(store):
        lines.append(strict_note(store))
    if len(full) >= 6:
        a = sum(p["pairs"] for p in full[-3:]) / 3
        b = sum(p["pairs"] for p in full[-6:-3]) / 3
        lines.append(f"Ранжирование по полным обучениям: последние 3 в среднем {a:.0%}, три до них {b:.0%}.")
    lines += check_lines(((store.get("model") or {}).get("metrics")) or {"pairs": 1.0})
    lines += [live_line(store), mirror_line(store), view_line(store), deep_line(store), third_line(store)]
    gold = store.db.execute("SELECT COUNT(DISTINCT dhash) FROM ratings WHERE score>=?", (GOLD_LINE,)).fetchone()[0]
    lines.append(f"🔥 Эталонов: {gold}. " + ("Отдельный судья по ним выбирает порядок среди лучших."
                 if (store.get("model") or {}).get("gold") else
                 f"С {GOLD_MIN} включится отдельный судья, который ищет именно «10 из 10»."))
    moods = ((store.get("model") or {}).get("emb") or (store.get("model") or {}).get("emb2") or {}).get("mood") or {}
    if moods and max(map(abs, moods.values())) >= 0.15:
        day = max(moods, key=lambda d: abs(moods[d]))
        lines.append(f"Настроение учтено: {day} вы ставили {'строже' if moods[day] < 0 else 'добрее'} обычного "
                     f"на {abs(moods[day]):.1f} балла. Дней с поправкой: {len(moods)}.")
    if store.get("lessons"):
        lines.append("🎓 Последний урок. " + lesson_line(store.get("lessons")))
    if full and len(full) < 6:
        lines.append(f"Полных обучений: {len(full)}. Для вывода о тренде нужно хотя бы 6.")
    # чего не хватает и что делать
    if manual_likes < 300:
        advice.append(f"Мало ваших лайков вручную ({manual_likes}): цель ≥300. Ищите и лайкайте хорошее.")
    if len(rows) < 2 * window:
        advice.append(f"Рано судить: честных оценок с прогнозом {len(rows)}, для сравнения нужно {2 * window}.")
    metrics = (store.get("model") or {}).get("metrics") or {}
    guess = (metrics.get("check") or {}).get("strict") or metrics.get("pairs")
    liked = sum(r[0] for r in recent) / len(recent) if recent else 0.0
    picky = bool(guess and guess >= 0.7 and not 0.25 <= liked <= 0.75)      # оценивали почти одно хорошее: порядок внутри него угадать труднее
    if picky and now is not None:
        lines.insert(1, f"Последние оценки почти все из верхушки (понравилось {liked:.0%}), а выбирать между хорошим и хорошим труднее, "
                        f"поэтому само по себе это число не значит, что модель поглупела. На незнакомых фото вперемешку модель угадывает {guess:.0%}.")
    elif guess and now is not None and guess - now >= 0.08:
        lines.insert(1, f"На незнакомых фото вперемешку модель угадывает {guess:.0%}. Здесь меньше, потому что на оценку идут лучшие и спорные фото, "
                        "а различать их между собой труднее.")
    if now is not None and now < 0.6 and not picky:
        advice.append("Модель отличает ваши лайки от дизлайков слабо: оценивайте больше разнообразных фото, "
                      "ставьте крайние оценки (0–3 и 8–10).")
    if trend == "flat" and len(rows) >= 2 * window:
        advice.append("Рост замедлился: те же фото уже мало чему учат. Помогут новые сайты и фото, где модель ошибается.")
    if trend == "down" and not picky:
        advice.append("Точность упала: возможно, в оценки попали противоречия. Запустите «Проверить данные».")
    ranker = store.get("vision_ranker")
    if ranker and not ranker.get("enabled"):
        advice.append("Визуальная модель выключена (не лучше случайного): ею заниматься не нужно.")
    out = "\n".join(line for line in lines if line)
    if advice:
        out += "\nЧто делать: " + " ".join(f"({i}) {a}" for i, a in enumerate(advice[:3], 1))
    if now is not None:
        out += "\nСледующий шаг всегда показан в разделе «Обучение»."
    return {"text": out, "auc": now, "prev": prev, "trend": trend, "n": len(rows)}


def get_vision(app):
    if app.vision is not None:
        return app.vision
    app.vision = VisionEngine(app.vision_model)
    return app.vision


def judge_model(data, net):
    """Модель для сбора. Быстрая нейросеть судит и тогда, когда в самой модели она рядом с сильной не понадобилась."""
    if net == "emb2" and not (data.get("emb2") or {}).get("share") and data.get("scout"):
        return {**data, "emb2": data["scout"]}
    return data


class Judge:
    """Модель вкуса для сборщика: балл фото прямо из памяти, до сохранения. Базу только читает.

    Векторы сохранённых фото складывает в файл: панель заберёт их, и второй раз нейросеть эти фото не смотрит."""

    def __init__(self, conf):
        store = Store(Path(conf["db"]))
        try:
            data = store.get("model")
            if not data or data.get("ver") != FEATURE_VERSION:
                raise RuntimeError("модель ещё не обучена")
            self.net, self.db = conf.get("net") or "", Path(conf["db"])
            data = judge_model(data, self.net)
            self.view = view = data.get("view") or "center"
            self._vectors(store)
        finally:
            store.db.close()
        self.model, self.stamp, self.tried = Model(data), data.get("stamp") or 0, None
        self.fresh, self.taught = None, taught(self.model)
        self.look, self.renewing = time.monotonic() + JUDGE_LOOK, threading.Lock()
        self.engine = (eye(VisionEngine(Path(conf["vision"])), view) if self.net == "emb2" else
                       _big_module().BigVision() if self.net == "emb" else None)
        self.vectors, self.last = Path(conf["vectors"]), None
        self.crowd = getattr(self.engine, "crowd", 1) if self.engine else 1   # сколько фото смотреть одновременно
        self.guard = threading.Lock()

    def _vectors(self, store):
        if self.net == "emb2":
            phone_vectors(store, self.view)
        elif self.net == "emb":
            emb_vectors(store)

    def renew(self):
        """Панель переучилась на ваших новых оценках: взять новую модель на ходу, не прерывая сбор."""
        store = Store(self.db)
        try:
            stamp = store.get("model_stamp")
            if not stamp or stamp in (self.stamp, self.tried):
                return False
            self.tried, data = stamp, judge_model(store.get("model") or {}, self.net)
            if (data.get("ver") != FEATURE_VERSION or (data.get("view") or "center") != self.view
                    or self.net and not (data.get(self.net) or {}).get("share")):
                return False                      # судить теперь должна другая нейросеть: сбор перезапустит панель
            with self.guard:                      # таблица векторов меняется целиком: в это время не судим
                self._vectors(store)
                self.model, self.stamp = Model(data), data.get("stamp") or stamp
            return True
        finally:
            store.db.close()

    def learn(self):
        """Ваши оценки после обучения: поправка к баллам похожих фото. Сколько их учтено."""
        if not self.net:
            return 0
        store = Store(self.db)
        try:
            last = store.db.execute("SELECT MAX(ts) FROM ratings WHERE origin!='import'").fetchone()[0] or 0
            if last <= self.taught and not (self.fresh and taught(self.model) >= self.taught):
                return 0
            with self.guard:
                self.fresh = Fresh(self.model, store, (self.net,))
                self.taught = max(taught(self.model), self.fresh.last)
            return self.fresh.count
        finally:
            store.db.close()

    def check(self):
        """Раз в минуту, в стороне от просмотра фото: нет ли модели новее и новых оценок."""
        if time.monotonic() < self.look or not self.renewing.acquire(blocking=False):
            return

        def job():
            try:
                if self.renew():
                    print("Модель обновилась: дальше выбираю с учётом ваших новых оценок.", flush=True)
                self.learn()
            except Exception as exc:
                print(f"Новую модель взять не вышло, сужу прежней: {exc}", flush=True)
            finally:
                self.look = time.monotonic() + JUDGE_LOOK
                self.renewing.release()
        threading.Thread(target=job, daemon=True).start()

    def score(self, data, keep=True):
        score, found = self.measure(data)
        if keep and found:
            self.last = found
        return score

    def measure(self, data):
        """(балл, вектор для панели). Можно звать из нескольких потоков сразу."""
        self.check()
        feats, code, _w, _h = extract(io.BytesIO(data))
        dhash = int(code, 16)
        if self.engine is None:
            return self.model.predict(feats, dhash)[0], None
        import numpy as np
        raw = self.engine.encode(io.BytesIO(data))
        return self.weigh(feats, code, np.frombuffer(raw, dtype=np.float32 if self.net == "emb2" else np.float16).astype(np.float16))

    def again(self, data, found):
        """Балл полного фото, если нейросеть уже видела этот кадр на превью: свет и резкость новые, взгляд прежний."""
        feats, code, _w, _h = extract(io.BytesIO(data))
        if self.engine is None:
            return self.model.predict(feats, int(code, 16))[0], None
        import numpy as np
        return self.weigh(feats, code, np.frombuffer(base64.b64decode(found[1]["v"]), dtype=np.float16))

    def weigh(self, feats, code, vec):
        dhash, mine = int(code, 16), [(PHONE_VECS if self.net == "emb2" else EMB_VECS, vec)]
        if self.net == "emb" and vec.nbytes == DEEP_BYTES:
            mine = [(EMB_VECS, vec[:768]), (DEEP_VECS, vec[768:])]
        with self.guard:                          # вектор подставляем в общую таблицу: по очереди
            before = [known.get(dhash) for known, _vec in mine]
            for known, part in mine:
                known[dhash] = part
            try:
                score = self.model.predict(feats, dhash)[0]
                if self.fresh and self.net in self.fresh.sides:
                    score = clamp(score + float(self.fresh.shift(self.net, mine[0][1][None, :])[0]))
            finally:
                for (known, _vec), old in zip(mine, before):
                    if old is None:
                        del known[dhash]
                    else:
                        known[dhash] = old
        return score, {"h": code, "net": self.net, "model": self.engine.MODEL_ID,
                       "v": base64.b64encode(vec.tobytes()).decode()}

    def keep(self):
        if self.last:
            with self.vectors.open("a", encoding="utf-8") as handle:
                handle.write(json.dumps(self.last) + "\n")
            self.last = None


def take_judged(store, folder):
    """Забрать векторы, которые сборщик посчитал при отборе."""
    source, taken = Path(folder) / JUDGED_FILE, Path(folder) / (JUDGED_FILE + ".take")
    if source.is_file() and not taken.is_file():
        os.replace(source, taken)                 # сборщик, если ещё работает, начнёт новый файл
    if not taken.is_file():
        return 0
    rows = {"emb": [], "emb2": []}
    for line in taken.read_text(encoding="utf-8", errors="replace").splitlines():
        try:
            row = json.loads(line)
            rows[row["net"]].append((row["h"], base64.b64decode(row["v"]), row["model"]))
        except (ValueError, KeyError, TypeError):
            continue
    with store.db:
        for table, whole in (("phone_vectors", False), ("whole_vectors", True)):
            store.db.executemany(f"INSERT OR IGNORE INTO {table} VALUES(?,?,?)",
                                 [r for r in rows["emb2"] if r[2].endswith("/whole") == whole])
        for hsh, vec, name in rows["emb"]:
            vec, deep = split_strong(vec)
            store.db.execute("INSERT OR IGNORE INTO photo_vectors VALUES(?,?,?)", (hsh, vec, name))
            if deep:
                store.db.execute("INSERT OR IGNORE INTO deep_vectors VALUES(?,?,0)", (hsh, deep))
    taken.unlink()
    return len(rows["emb"]) + len(rows["emb2"])


def vision_index(app, folder=None):
    """Index rated photos, optionally restricted to one selected folder."""
    engine = get_vision(app)
    db = app.store.db
    rows = []
    seen = set()
    # A folder-scoped run encodes only files inside that selected folder.
    folder_root = Path(folder).resolve() if folder else None
    for (path,) in db.execute(
            "SELECT DISTINCT path FROM ratings WHERE path IS NOT NULL "
            "AND origin IN ('import','manual') ORDER BY path"):
        candidate = Path(path)
        if folder_root:
            try:
                candidate.resolve().relative_to(folder_root)
            except (OSError, ValueError):
                continue
        if path in seen or not candidate.is_file():
            continue
        seen.add(path)
        try:
            st = Path(path).stat()
            rows.append((path, st.st_size, int(st.st_mtime)))
        except OSError:
            continue
    todo = []
    for path, size, mtime in rows:
        cached = db.execute(
            "SELECT size,mtime,model_id FROM vision_embeddings WHERE path=?",
            (path,)).fetchone()
        if not cached or cached != (size, mtime, engine.MODEL_ID):
            todo.append((path, size, mtime))
    scope = f' в папке {folder_root.name}' if folder_root else ''
    print(f"Vision Engine{scope}: {len(todo)} фото требуют анализа; "
          f"в выборке {len(rows)}. Галерея целиком не сканируется.")
    started = time.time()
    for n, (path, size, mtime) in enumerate(todo, 1):
        try:
            emb = engine.encode(path)
            with db:
                db.execute("INSERT OR REPLACE INTO vision_embeddings VALUES(?,?,?,?,?,?)",
                           (path, size, mtime, emb, engine.MODEL_ID, time.time()))
        except Exception as exc:
            print(yellow(f"Пропуск {Path(path).name}: {str(exc)[:120]}"))
        if n % 20 == 0 or n == len(todo):
            progress(n, len(todo), started, "Vision")
    print(green("Индекс оценённых фото сохранён. Можно продолжить позже."))


def _fit_vision_linear(rows, epochs=140, seed=17):
    """Небольшой L2-регуляризованный logistic ranker для нормированных 512D-векторов."""
    import numpy as np
    x = np.asarray([row[0] for row in rows], dtype=np.float32)
    y = np.asarray([row[1] for row in rows], dtype=np.float32)
    positives = max(1, int(y.sum()))
    negatives = max(1, len(y) - positives)
    class_weights = np.where(y > 0.5, len(y) / (2.0 * positives),
                             len(y) / (2.0 * negatives)).astype(np.float32)
    source_weights = np.asarray([row[2] for row in rows], dtype=np.float32)
    weights = class_weights * source_weights
    w = np.zeros(x.shape[1], dtype=np.float32)
    bias = 0.0
    rng = random.Random(seed)
    order = list(range(len(y)))
    # SGD visits every sample per epoch, so scale L2 by N to keep its
    # effective strength stable as the rating set grows.
    l2 = 0.025 / max(1, len(y))
    for epoch in range(epochs):
        rng.shuffle(order)
        rate = 0.045 / (1.0 + epoch / 90.0)
        for i in order:
            z = float(np.dot(w, x[i]) + bias)
            p = 1.0 / (1.0 + math.exp(-max(-30.0, min(30.0, z))))
            grad = (p - float(y[i])) * float(weights[i])
            w -= rate * (grad * x[i] + l2 * w)
            bias -= rate * grad
    return w, float(bias)


def _vision_metrics(rows, weights, bias):
    """Метрики считаются только на строках, не участвовавших в обучении."""
    import numpy as np
    labels, probs = [], []
    for vec, label, _weight, _hsh in rows:
        z = float(np.dot(weights, vec) + bias)
        probs.append(1.0 / (1.0 + math.exp(-max(-30.0, min(30.0, z)))))
        labels.append(int(label))
    pos = [p for p, y in zip(probs, labels) if y == 1]
    neg = [p for p, y in zip(probs, labels) if y == 0]
    if not pos or not neg:
        return None
    pred = [p >= 0.5 for p in probs]
    tpr = sum(pred[i] for i, y in enumerate(labels) if y == 1) / len(pos)
    tnr = sum(not pred[i] for i, y in enumerate(labels) if y == 0) / len(neg)
    pairwise = sum((p > n) + 0.5 * (p == n) for p in pos for n in neg) / (len(pos) * len(neg))
    return {"accuracy": sum(p == bool(y) for p, y in zip(pred, labels)) / len(labels),
            "balanced_accuracy": (tpr + tnr) / 2.0,
            "pairwise": pairwise, "n_test": len(labels),
            "positive_test": len(pos), "negative_test": len(neg)}


def _vision_groups(vectors, seed=5):
    """Серии похожих кадров (одна съёмка, одна модель/сцена) по близости эмбеддингов.

    Дубли по dHash ловят только почти одинаковые файлы, а кадры одной серии отличаются.
    Если часть серии попала в обучение, а часть в проверку, модель «помнит» серию и
    ошибается в сторону, противоположную вашему выбору внутри серии: проверка даёт
    меньше 50%. Группируем сферическим k-means, проверка идёт по целым сериям.
    """
    import numpy as np
    x = np.asarray(vectors, dtype=np.float32)
    n = len(x)
    k = max(2, min(n, max(6, n // 50)))
    rng = np.random.default_rng(seed)
    centers = x[rng.choice(n, k, replace=False)].copy()
    for _ in range(8):
        assign = np.argmax(x @ centers.T, axis=1)
        for j in range(k):
            members = assign == j
            if members.any():
                center = x[members].mean(axis=0)
                norm = float(np.linalg.norm(center))
                if norm > 1e-9:
                    centers[j] = center / norm
    return np.argmax(x @ centers.T, axis=1)


def _vision_cv(samples):
    """Проверка визуальной модели по целым сериям: честная оценка для НОВЫХ фото."""
    import numpy as np
    groups = _vision_groups([row[0] for row in samples])
    folds = [zlib.crc32(str(int(g)).encode()) % 5 for g in groups]
    parts = []
    for fold in sorted(set(folds)):
        test = [row for row, f in zip(samples, folds) if f == fold]
        train = [row for row, f in zip(samples, folds) if f != fold]
        if (sum(r[1] == 1 for r in test) >= 2 and sum(r[1] == 0 for r in test) >= 2
                and sum(r[1] == 1 for r in train) >= 10 and sum(r[1] == 0 for r in train) >= 10):
            w, b = _fit_vision_linear(train, seed=23 + fold)
            metrics = _vision_metrics(test, w, b)
            if metrics:
                parts.append(metrics)
    if not parts:
        return None
    total = sum(m["n_test"] for m in parts)
    out = {key: sum(m[key] * m["n_test"] for m in parts) / total
           for key in ("accuracy", "balanced_accuracy", "pairwise")}
    out.update(n_test=total, folds=len(parts), grouped=True,
               positive_test=sum(m["positive_test"] for m in parts),
               negative_test=sum(m["negative_test"] for m in parts))
    return out


def vision_profile(store, model_id):
    """Train/cache a personal visual classifier from manual and folder labels."""
    try:
        import numpy as np
    except ImportError:
        return None
    rows = store.db.execute(
        "SELECT v.embedding,r.score,r.dhash,r.ts,v.ts,r.origin FROM vision_embeddings v "
        "JOIN ratings r ON r.path=v.path "
        "WHERE v.model_id=? AND r.origin IN ('manual','import') "
        "ORDER BY r.ts DESC LIMIT 2500", (model_id,)).fetchall()
    stamp = max((max(float(row[3] or 0), float(row[4] or 0))
                 for row in rows), default=0.0)
    cached = store.get("vision_ranker")
    if (cached and cached.get("profile_version") == 3
            and cached.get("model_id") == model_id
            and cached.get("stamp") == stamp and cached.get("n") == len(rows)):
        return cached
    samples = []
    for blob, score, hsh, _rating_ts, _embedding_ts, origin in rows:
        if score >= LIKE_LINE:
            label = 1
        elif score <= STRONG_MINUS:
            label = 0
        else:
            continue
        vec = np.frombuffer(blob, dtype=np.float32)
        if vec.size != 512 or not np.isfinite(vec).all():
            continue
        norm = float(np.linalg.norm(vec))
        if not math.isfinite(norm) or norm <= 1e-12:
            continue
        source_weight = 0.65 if origin == "import" else 1.0
        samples.append((vec / norm, label, source_weight, int(hsh, 16)))
    positives = sum(row[1] == 1 for row in samples)
    negatives = len(samples) - positives
    # A dedicated Liked folder is a valid positive-only taste reference.
    # It cannot learn rejection boundaries, so use a normalized prototype
    # and label its output as similarity, not calibrated quality.
    if positives >= 12 and negatives < 12:
        positive_vectors = [row[0] for row in samples if row[1] == 1]
        prototype = np.mean(np.asarray(positive_vectors, dtype=np.float32), axis=0)
        norm = float(np.linalg.norm(prototype))
        if not math.isfinite(norm) or norm <= 1e-12:
            store.put("vision_ranker", None)
            return None
        prototype /= norm
        result = {"profile_version": 3, "enabled": True,
                  "model_id": model_id, "stamp": stamp, "n": len(rows),
                  "positive": positives, "negative": negatives,
                  "mode": "positive_prototype",
                  "prototype": prototype.astype(float).tolist(),
                  "weights": [], "bias": 0.0, "metrics": None,
                  "trained_at": time.time()}
        store.put("vision_ranker", result)
        return result
    # A discriminative ranker requires both classes and grouped holdout.
    if positives < 12 or negatives < 12:
        store.put("vision_ranker", None)
        return None
    # Честная проверка: целые серии похожих кадров уходят в проверку вместе.
    metrics = _vision_cv(samples)
    # Обычная проверка по дублям (серии делятся между обучением и проверкой): для сравнения
    # и как запасной вариант, когда оценок слишком мало для проверки по сериям.
    plain_folds = make_folds(samples, 5)
    plain = None
    for fold in sorted(set(plain_folds)):
        test = [row for row, f in zip(samples, plain_folds) if f == fold]
        train = [row for row, f in zip(samples, plain_folds) if f != fold]
        if (sum(r[1] == 1 for r in test) >= 2 and sum(r[1] == 0 for r in test) >= 2
                and sum(r[1] == 1 for r in train) >= 10 and sum(r[1] == 0 for r in train) >= 10):
            pw, pb = _fit_vision_linear(train, seed=23)
            plain = _vision_metrics(test, pw, pb)
            break
    if metrics is None:
        metrics = plain
        if metrics is not None:
            metrics = dict(metrics, grouped=False)       # мало данных: проверка по сериям невозможна
    elif plain is not None:
        metrics["pairwise_plain"] = plain["pairwise"]
    if metrics is None:
        store.put("vision_ranker", None)
        return None
    weights, bias = _fit_vision_linear(samples, seed=29)
    # Do not let a near-random visual ranker damage the trusted classic ranker.
    # Enable only after grouped holdout beats a conservative minimum.
    enabled = (metrics["balanced_accuracy"] >= 0.54
               and metrics["pairwise"] >= 0.56)
    result = {"profile_version": 3, "enabled": enabled,
              "model_id": model_id, "stamp": stamp, "n": len(rows),
              "positive": positives, "negative": negatives,
              "weights": weights.astype(float).tolist(), "bias": bias,
              "metrics": metrics, "trained_at": time.time()}
    store.put("vision_ranker", result)
    return result


def vision_affinity(blob, profile):
    if not blob or not profile:
        return None
    import numpy as np
    vec = np.frombuffer(blob, dtype=np.float32)
    if vec.size != 512 or not np.isfinite(vec).all():
        return None
    norm = float(np.linalg.norm(vec))
    if not math.isfinite(norm) or norm <= 1e-12:
        return None
    vec = vec / norm
    if profile.get("mode") == "positive_prototype":
        prototype = np.asarray(profile.get("prototype", []), dtype=np.float32)
        if prototype.size != 512 or not np.isfinite(prototype).all():
            return None
        similarity = float(np.dot(vec, prototype))
        # Map cosine similarity to a convenient 0..10 retrieval scale.
        # This is not a probability or a photo-quality score.
        return clamp((similarity + 1.0) * 5.0)
    weights = np.asarray(profile["weights"], dtype=np.float32)
    if weights.size != 512:
        return None
    z = float(np.dot(vec, weights) + profile["bias"])
    probability = 1.0 / (1.0 + math.exp(-max(-30.0, min(30.0, z))))
    return clamp(probability * 10.0)

def liked_only_search(app, folder, batch_size=300):
    """Ищет похожие фото по положительному профилю; старые оценки не читаются."""
    root = Path(folder).expanduser().resolve()
    try:
        root.relative_to(app.source.resolve())
    except ValueError:
        raise ValueError("Папка лайков должна находиться внутри исходной галереи.")
    if not root.is_dir():
        raise ValueError(f"Папка лайков не найдена: {root}")
    store, db = app.store, app.store.db
    store.put("liked_only_folder", str(root))
    engine = get_vision(app)

    extra_likes = set(store.get("liked_only_extra_likes", []))
    liked_paths = {str(Path(p).resolve()) for p, _size, _mtime in walk(str(root), set())}
    liked_paths.update(str(Path(p).resolve()) for p in extra_likes if Path(p).is_file())
    if len(liked_paths) < 12:
        raise ValueError("В папке лайков должно быть хотя бы 12 доступных фотографий.")

    # Encode only positive examples. No ratings table or negative labels are consulted.
    for n, path in enumerate(sorted(liked_paths), 1):
        p = Path(path)
        if not p.is_file():
            continue
        try:
            st = p.stat()
        except OSError:
            continue
        cached = db.execute(
            "SELECT size,mtime,model_id FROM vision_embeddings WHERE path=?",
            (path,)).fetchone()
        if cached != (st.st_size, int(st.st_mtime), engine.MODEL_ID):
            try:
                emb = engine.encode(path)
                with db:
                    db.execute("INSERT OR REPLACE INTO vision_embeddings VALUES(?,?,?,?,?,?)",
                               (path, st.st_size, int(st.st_mtime), emb,
                                engine.MODEL_ID, time.time()))
            except Exception as exc:
                print(yellow(f"Пропуск лайка {p.name}: {str(exc)[:100]}"))
        if n % 20 == 0 or n == len(liked_paths):
            set_status(f"Профиль лайков: {n}/{len(liked_paths)}")

    import numpy as np
    positive_rows = db.execute(
        "SELECT path,size,mtime,embedding FROM vision_embeddings "
        "WHERE model_id=? AND path IN (" +
        ",".join("?" for _ in liked_paths) + ")",
        (engine.MODEL_ID, *sorted(liked_paths))).fetchall()
    vectors = []
    for path, size, mtime, blob in positive_rows:
        try:
            current = Path(path).stat()
        except OSError:
            continue
        if current.st_size != size or int(current.st_mtime) != mtime:
            continue
        vec = np.frombuffer(blob, dtype=np.float32)
        if vec.size == 512 and np.isfinite(vec).all():
            norm = float(np.linalg.norm(vec))
            if math.isfinite(norm) and norm > 1e-12:
                vectors.append(vec / norm)
    if len(vectors) < 12:
        raise ValueError(f"Получено только {len(vectors)} пригодных лайков; нужно минимум 12.")
    prototype = np.mean(np.asarray(vectors, dtype=np.float32), axis=0)
    norm = float(np.linalg.norm(prototype))
    if not math.isfinite(norm) or norm <= 1e-12:
        raise ValueError("Не удалось построить устойчивый профиль лайков.")
    prototype /= norm
    profile = {"mode": "positive_prototype", "prototype": prototype.tolist()}

    # Candidate pool comes from the existing photo index. Old dislikes are not
    # consulted, used as negatives, or used to suppress candidate images.
    rows = db.execute(
        "SELECT path,size,mtime FROM photos WHERE feats IS NOT NULL AND ver=?",
        (FEATURE_VERSION,)).fetchall()
    candidates_rows = []
    for path, size, mtime in rows:
        p = Path(path)
        try:
            resolved = p.resolve()
            resolved.relative_to(root)
            continue
        except ValueError:
            pass
        except OSError:
            continue
        if resolved in liked_paths or not p.is_file():
            continue
        try:
            st = p.stat()
        except OSError:
            continue
        if st.st_size != size or int(st.st_mtime) != mtime:
            continue
        candidates_rows.append((path, size, mtime))

    embeddings = {r[0]: (r[1], r[2], r[3]) for r in db.execute(
        "SELECT path,size,mtime,embedding FROM vision_embeddings WHERE model_id=?",
        (engine.MODEL_ID,))}
    pending = [(p, size, mtime) for p, size, mtime in candidates_rows
               if p not in embeddings or embeddings[p][:2] != (size, mtime)]
    random.shuffle(pending)
    batch = pending[:max(1, min(int(batch_size), 500))]
    for n, (path, size, mtime) in enumerate(batch, 1):
        try:
            emb = engine.encode(path)
            with db:
                db.execute("INSERT OR REPLACE INTO vision_embeddings VALUES(?,?,?,?,?,?)",
                           (path, size, mtime, emb, engine.MODEL_ID, time.time()))
            embeddings[path] = (size, mtime, emb)
        except Exception as exc:
            print(yellow(f"Пропуск кандидата {Path(path).name}: {str(exc)[:100]}"))
        if n % 20 == 0 or n == len(batch):
            set_status(f"Поиск по лайкам: {n}/{len(batch)} новых кандидатов")

    scores = {}
    for path, size, mtime in candidates_rows:
        entry = embeddings.get(path)
        if not entry or entry[:2] != (size, mtime):
            continue
        affinity = vision_affinity(entry[2], profile)
        if affinity is not None:
            scores[path] = [round(float(affinity), 4), size, mtime]
    store.put("liked_search_scores", scores)
    store.put("liked_search_total", len(candidates_rows))
    return (f"Профиль построен только по {len(vectors)} лайкам. "
            f"Добавлено в индекс кандидатов: {len(batch)}; "
            f"оценено визуально: {len(scores)}/{len(candidates_rows)}. "
            "Старые дизлайки и оценки не использовались.")


def candidates(app):
    """Ещё не оценённые и не пропущенные фото из источника."""
    db = app.store.db
    rated, rated_by_path, rated_codes = set(), {}, set()
    for fkey, path, hsh in db.execute("SELECT fkey,path,dhash FROM ratings"):
        rated.add(fkey)
        rated_codes.add(hsh)
        if path is not None:
            rated_by_path[path] = fkey
    skipped = {r[0] for r in
               db.execute("SELECT fkey FROM offered WHERE kind='skip'")}
    prefix = str(app.source / app.focus).rstrip("/") + "/"
    best_prefix = (str(app.best_dir).rstrip("/") + "/"
                   if getattr(app, "best_dir", None) else None)
    service = tuple(excluded_prefixes(app))        # NEIRO_Best, review, Liked/Disliked: копии
    for path, size, mtime, blob, hsh, w, h in db.execute(
            "SELECT path,size,mtime,feats,dhash,w,h FROM photos "
            "WHERE feats IS NOT NULL AND ver=?", (FEATURE_VERSION,)):
        if best_prefix and path.startswith(best_prefix):
            continue
        if service and path.startswith(service):
            continue
        if not path.startswith(prefix):
            continue
        key = file_key(size, mtime, path)
        # Existing legacy ratings are matched by exact path, not by a
        # potentially-colliding size/mtime pair from another photograph.
        if key in rated or key in skipped or path in rated_by_path and rated_by_path[path] == legacy_file_key(size, mtime):
            continue
        # Ratings often point to a copy inside Liked/Disliked, not the original
        # gallery path. Exact dHash is a safe bridge for these legacy records.
        if hsh in rated_codes and db.execute("SELECT 1 FROM ratings WHERE dhash=? AND feats=? LIMIT 1", (hsh, blob)).fetchone():
            continue
        yield {"path": path, "key": key, "blob": blob,
               "dhash": int(hsh, 16), "w": w, "h": h}


def rated_hashes(store):
    return [int(r[0], 16) for r in store.db.execute("SELECT dhash FROM ratings")]


def is_dup(hsh, others):
    return any(hamming(hsh, o) <= DUP_DISTANCE for o in others)


def quality_penalty(feats, item, trained_on):
    """Штраф за явный брак. Чем больше оценок, тем больше доверяем вкусу."""
    penalty = 0.0
    if feats[IDX_SHARP] < 0.25:
        penalty += 0.6                      # сильный смаз
    if feats[IDX_BRIGHT] < 0.08 or feats[IDX_BRIGHT] > 0.94:
        penalty += 0.8                      # чёрный или выбитый кадр
    if item["w"] * item["h"] < 400_000:
        penalty += 0.5                      # крошечная картинка
    return penalty * max(0.3, 1 - trained_on / 600)


def technical_quality(feats, w=0, h=0):
    """Объективное качество кадра 0..10: резкость, экспозиция, размер.

    НЕ зависит от личного вкуса. Кадр может быть техничным, но не нравиться
    вам, и наоборот. В «Лучшие» используется только как фильтр брака.
    """
    sharp, bright = feats[IDX_SHARP], feats[IDX_BRIGHT]
    score, flags = 10.0, []
    if sharp < 0.25:
        score -= 4.0
        flags.append("смаз")
    elif sharp < 0.40:
        score -= 1.5
        flags.append("мягкая резкость")
    if bright < 0.08:
        score -= 3.5
        flags.append("слишком тёмный")
    elif bright > 0.94:
        score -= 3.5
        flags.append("пересвет")
    if w and h and w * h < 400_000:
        score -= 2.0
        flags.append("малое разрешение")
    return clamp(score), flags


def apply_model(model, item):
    """Прогноз ЛИЧНОГО вкуса. Техническое качество считается отдельно."""
    score, item["doubt"] = item.pop("_guess", None) or model.predict(unpack(item["blob"]), item.get("dhash"))
    if TAG_ADJUST and item.get("dhash") is not None:
        # подсказка от тегов (если они прошли проверку); главное — что нейросеть видит на самом фото
        score += TAG_ADJUST.get(item["dhash"], 0.0) * (TAG_HELP if model.sees(item["dhash"]) else 1.0)
    item["score"] = clamp(score)
    item["_scored"] = True


def guess_ahead(model, items, size=1024):
    """Прогнозы пачками; без numpy (или если что-то не сошлось) каждое фото посчитается по одному, как раньше."""
    for at in range(0, len(items), size):
        group = items[at:at + size]
        try:
            got = model.predict_many([unpack(i["blob"]) for i in group], [i.get("dhash") for i in group])
        except Exception:
            got = []
        for item, guess in zip(group, got):
            item["_guess"] = guess
        yield from group


def disliked_hashes(store):
    """Отпечатки всех дизлайкнутых фото — исключаем и визуальные копии."""
    return [int(row[0], 16) for row in store.db.execute(
        "SELECT dhash FROM ratings WHERE score<=? AND dhash IS NOT NULL",
        (STRONG_MINUS,)) if row[0]]


class HashIndex:
    """Быстрый поиск почти-дублей по dHash без перебора всех пар.

    64 бита режем на DUP_DISTANCE+1 частей. Если хэши отличаются не больше чем
    на DUP_DISTANCE бит, хотя бы одна часть совпадает (принцип Дирихле), поэтому
    сравниваем только с хэшами из тех же «корзин». Результат такой же, как у
    полного перебора is_dup(), но без 17 млн сравнений на 22 000 фото.
    """

    def __init__(self, hashes=(), base=None):
        self.base = base                          # готовый поиск, который только читаем: своё добавляем сверху
        self.parts = DUP_DISTANCE + 1
        self.size = 64 // self.parts
        self.buckets = [{} for _ in range(self.parts)]
        self.exact = set()
        for value in hashes:
            self.add(value)

    def _chunks(self, value):
        mask = (1 << self.size) - 1
        for index in range(self.parts):
            shifted = value >> (index * self.size)
            yield index, (shifted if index == self.parts - 1 else shifted & mask)

    def add(self, value):
        if value in self.exact:
            return
        self.exact.add(value)
        for index, chunk in self._chunks(value):
            self.buckets[index].setdefault(chunk, []).append(value)

    def near(self, value):
        if value in self.exact or self.base is not None and self.base.near(value):
            return True
        for index, chunk in self._chunks(value):
            for other in self.buckets[index].get(chunk, ()):
                if hamming(value, other) <= DUP_DISTANCE:
                    return True
        return False

    def near_many(self, values):
        """То же, что near() для каждого значения, но пачкой: на всей галерее в десятки раз быстрее."""
        values = list(values)
        try:
            import numpy as np
        except ImportError:
            return [self.near(v) for v in values]
        if not values or not self.exact:
            return [False] * len(values)
        known = np.fromiter(self.exact, np.uint64, len(self.exact))
        asked, back = np.unique(np.fromiter(values, np.uint64, len(values)), return_inverse=True)
        found = np.isin(asked, known)
        for index in range(self.parts):
            shift, wide = np.uint64(index * self.size), index == self.parts - 1
            cut = lambda v: v >> shift if wide else (v >> shift) & np.uint64((1 << self.size) - 1)
            order = np.argsort(cut(known), kind="stable")
            chunks, rest = cut(known)[order], np.flatnonzero(~found)
            left = np.searchsorted(chunks, cut(asked[rest]), "left")
            count = np.searchsorted(chunks, cut(asked[rest]), "right") - left
            total = np.cumsum(count)
            at = 0
            while at < len(rest):                 # порциями: пар бывает много, а память телефона не резиновая
                end = max(at + 1, int(np.searchsorted(total, (total[at - 1] if at else 0) + 2_000_000, "right")))
                number = count[at:end]
                first = np.repeat(left[at:end] - (np.cumsum(number) - number), number) + np.arange(int(number.sum()))
                who = np.repeat(rest[at:end], number)
                close = bit_count(asked[who] ^ known[order[first]]) <= DUP_DISTANCE
                found[who[close]] = True
                at = end
        return found[back].tolist()


def all_photo_items(app):
    """Все проиндексированные фото для глобального топа, кроме дизлайков."""
    prefix = str(app.source / app.focus).rstrip("/") + "/"
    best_prefix = (str(app.best_dir).rstrip("/") + "/"
                   if getattr(app, "best_dir", None) else None)
    disliked_paths = {r[0] for r in app.store.db.execute(
        "SELECT path FROM ratings WHERE score<=?", (STRONG_MINUS,))}
    blocked_hashes = HashIndex(disliked_hashes(app.store))
    service = tuple(excluded_prefixes(app))
    rows = app.store.db.execute(
        "SELECT path,size,mtime,feats,dhash,w,h FROM photos "
        "WHERE feats IS NOT NULL AND ver=?", (FEATURE_VERSION,)).fetchall()
    # Не показываем повторно даже слегка изменённые копии дизлайкнутого фото.
    copies = blocked_hashes.near_many(int(row[4], 16) for row in rows)
    for (path, size, mtime, blob, hsh, w, h), copy in zip(rows, copies):
        # Существование файла НЕ проверяем для каждой строки: на Android 20 000 вызовов
        # is_file() занимают десятки секунд. Пропавший файл отсеивается при показе.
        if not path.startswith(prefix) or path in disliked_paths:
            continue
        if best_prefix and path.startswith(best_prefix):
            continue
        if service and path.startswith(service):
            continue
        if copy:
            continue
        yield {"path": path, "key": file_key(size, mtime, path), "blob": blob,
               "dhash": int(hsh, 16), "w": w, "h": h}


def load_scores(store):
    data = store.get("scores") or {}
    if data.get("sv") != SCORE_VERSION:      # кэш старой версии не смешиваем
        return {}
    return data.get("s", {})


def eyes_state(store, model):
    """Сколько векторов у каждой нейросети модели: {участник: [таблица, число, последняя строка]}."""
    tables = {"emb": "photo_vectors", "emb2": PHONE_TABLES[phone_view(store)], "deep": "deep_vectors", "third": "third_vectors"}
    used = [key for key in ("emb", "emb2", "third") if model and model.d.get(key)]
    used += ["deep"] if "emb" in used and model.d["emb"].get("deep") else []
    return {key: [tables[key], *store.db.execute(f"SELECT COUNT(*),COALESCE(MAX(rowid),0) FROM {tables[key]}").fetchone()]
            for key in used}


def looked_since(store, before, now):
    """Отпечатки фото, которые нейросети посмотрели с прошлого подсчёта. None: сравнить нельзя, считать всё."""
    out = set()
    if set(before) != set(now):
        return None
    for key, (table, count, last) in now.items():
        old_table, old_count, old_last = before[key]
        fresh = [int(r[0], 16) for r in store.db.execute(f"SELECT dhash FROM {table} WHERE rowid>?", (old_last,))]
        if old_table != table or count - len(fresh) > old_count or last < old_last:
            return None
        out.update(fresh)
    return out


def score_all(app, model, label="Оценка", cached_only=False, include_rated=False):
    """Прогнозы кэшируются: пока модель та же, повторно ничего не считается."""
    items = list(all_photo_items(app) if include_rated else candidates(app))
    cache = app.store.get("scores") or {}
    # Старый визуальный ранжировщик нужен, пока нейросети в самой модели нет: она учится на тех же векторах, но
    # на всех оценках. Вместе они считали одно и то же дважды, а любая новая оценка обнуляла готовые прогнозы.
    old_eye = not (model and (model.d.get("emb") or model.d.get("emb2")))
    # Его профиль меняется после каждой оценки даже без переобучения модели: метка не даёт смешать прогноз дважды.
    vision_stamp = app.store.db.execute(
        "SELECT COALESCE(MAX(ts),0) FROM ("
        "SELECT MAX(ts) AS ts FROM ratings UNION ALL "
        "SELECT MAX(ts) AS ts FROM vision_embeddings WHERE model_id=?)",
        (VisionEngine.MODEL_ID,)).fetchone()[0] if old_eye else 0
    # новые векторы меняют прогноз даже при той же модели, но только у тех фото, которые нейросеть досмотрела
    eyes = eyes_state(app.store, model)
    if "emb2" in eyes:
        phone_vectors(app.store)
    if "emb" in eyes:
        emb_vectors(app.store)
    if "third" in eyes:
        third_vectors(app.store)
    looked = looked_since(app.store, cache.get("eyes") or {}, eyes)
    same = (bool(model) and cache.get("stamp") == model.d.get("stamp")
            and looked is not None
            and cache.get("sv") == SCORE_VERSION
            and cache.get("vision_stamp", 0) == vision_stamp)
    known = cache.get("s", {}) if same or cached_only else {}
    if same and looked and not cached_only:
        # по всей таблице фото: сейчас может быть выбрана одна папка, а посмотрены и другие
        changed = {path for path, code in app.store.db.execute("SELECT path,dhash FROM photos WHERE dhash IS NOT NULL")
                   if int(code, 16) in looked}
        known = {path: score for path, score in known.items() if path not in changed}
    started, fresh = time.time(), 0
    # Vision ranker включается только после достаточного числа ручных лайков
    # и дизлайков, привязанных к реально закэшированным эмбеддингам.
    profile = vision_profile(app.store, VisionEngine.MODEL_ID) if old_eye else None
    if profile and not profile.get("enabled", True):
        profile = None
    vision_rows = {r[0]: r[1] for r in app.store.db.execute(
        "SELECT path,embedding FROM vision_embeddings WHERE model_id=?", (VisionEngine.MODEL_ID,))} if profile else {}
    # Fast two-stage retrieval: rank with the cached lightweight model first,
    # then MobileCLIP-encode only the top 300 unembedded candidates. Never
    # launch a full-gallery ONNX pass from opening the panel.
    if profile and not cached_only and model:
        for candidate in guess_ahead(model, items):
            apply_model(model, candidate)
        shortlist = sorted(
            (i for i in items if i["path"] not in vision_rows
             and Path(i["path"]).is_file()),
            key=lambda i: -i["score"])[:300]
        if shortlist:
            try:
                engine = get_vision(app)
                for n, candidate in enumerate(shortlist, 1):
                    try:
                        st = Path(candidate["path"]).stat()
                        emb = engine.encode(candidate["path"])
                        with app.store.db:
                            app.store.db.execute(
                                "INSERT OR REPLACE INTO vision_embeddings VALUES(?,?,?,?,?,?)",
                                (candidate["path"], st.st_size, int(st.st_mtime),
                                 emb, engine.MODEL_ID, time.time()))
                        vision_rows[candidate["path"]] = emb
                    except (OSError, ValueError, RuntimeError) as exc:
                        if n == 1:
                            print(yellow(f"MobileCLIP: {str(exc)[:100]}"))
            except (ImportError, RuntimeError) as exc:
                print(yellow(f"Визуальный поиск недоступен: {str(exc)[:120]}"))
    if model and not cached_only:                 # новые фото считаем пачками по ходу цикла
        rest = guess_ahead(model, [i for i in items if i["path"] not in known and not i.get("_scored")])
    else:
        rest = iter(())
    for n, item in enumerate(items, 1):
        from_cache = item["path"] in known
        if from_cache:
            # В кэше уже лежит итоговый score (включая visual ranker):
            # повторное смешивание на каждом открытии панели искажало рейтинг.
            item["score"], item["doubt"] = known[item["path"]]
        elif model and not cached_only:
            # Раньше здесь перед проверкой всем ставилось 5.0, из-за чего модель
            # не применялась вообще и в кэш попадали одни «5.0».
            if not item.get("_scored"):
                next(rest, None)
                apply_model(model, item)
            fresh += 1
        else:
            item["score"], item["doubt"] = 5.0, random.random()
        if not from_cache:
            affinity = vision_affinity(vision_rows.get(item["path"]), profile) if profile else None
            if affinity is not None:
                item["score"] = clamp(item["score"] * 0.55 + affinity * 0.45)
                item["vision_score"] = round(affinity, 2)
        if len(items) > 1500 and (n % 250 == 0 or n == len(items)):
            progress(n, len(items), started, label)
    if fresh:
        merged = dict(known)
        merged.update({i["path"]: (round(i["score"], 3), round(i["doubt"], 3))
                       for i in items})
        app.store.put("scores", {"stamp": model.d.get("stamp"), "sv": SCORE_VERSION,
                                 "vision_stamp": vision_stamp, "eyes": eyes, "s": merged})
    if model and eyes:                            # в кэше баллы без поправки: она своя после каждой оценки
        for item, moved in zip(items, fresh_moves(model, app.store, [i.get("dhash") for i in items])):
            item["score"] = clamp(item["score"] + moved)
    return items


def fresh_moves(model, store, hashes):
    """Мгновенные поправки для фото по порядку. Нет новых оценок или numpy: нули."""
    try:
        found = Fresh(model, store)
        moves = found.shifts(dict.fromkeys(hashes)) if found.sides else {}
    except Exception as exc:                      # без поправки баллы остаются прежними
        print(yellow(f"Поправка по новым оценкам пропущена: {str(exc)[:100]}"))
        moves = {}
    return [moves.get(h, 0.0) for h in hashes]


def build_queue(app, model, limit=60, items=None):
    """Активное обучение: спорные + лучшие + случайные, без дублей."""
    if items is None:
        items = score_all(app, model)
    if not items:
        return []
    random.shuffle(items)
    if model:
        pools = [sorted(items, key=lambda i: -i["doubt"]),
                 sorted(items, key=lambda i: -i["score"]), items]
        plan = [0, 1, 0, 1, 0, 2]           # 50% / 33% / 17%
    else:
        pools, plan = [items], [0]
    taken = HashIndex(rated_hashes(app.store))
    blocked = blocked_keys(app.store)
    queue, chosen, pos = [], set(), [0] * len(pools)
    step = 0
    while len(queue) < limit and any(pos[i] < len(pools[i])
                                     for i in range(len(pools))):
        which = plan[step % len(plan)]
        step += 1
        while pos[which] < len(pools[which]):
            item = pools[which][pos[which]]
            pos[which] += 1
            if (item["path"] not in chosen and item["key"] not in blocked
                    and not taken.near(item["dhash"])
                    and Path(item["path"]).is_file()):
                chosen.add(item["path"])
                taken.add(item["dhash"])
                queue.append(item)
                break
    return queue


def series_last(items, seen, step=64):
    """Лучшие первыми, но кадры тех же съёмок, что вы уже видели или оценили, в конце: (фото, повтор ли это).

    Точные копии здесь не отсеиваются: этим занимается сравнение отпечатков."""
    try:
        import numpy as np
    except ImportError:
        yield from ((item, False) for item in items)
        return
    known = {}
    for name, vectors in (("emb", EMB_VECS), ("emb2", PHONE_VECS)):
        rows = [vectors[h] for h in seen if h in vectors]
        rows = [r for r in rows if r.shape == rows[0].shape]
        known[name] = np.stack(rows).astype(np.float32) if rows else None
    late = []
    for at in range(0, len(items), step):         # порциями: обычно хватает первых
        group = items[at:at + step]
        again = [False] * len(group)
        for name, vectors in (("emb2", PHONE_VECS), ("emb", EMB_VECS)):      # сильная нейросеть решает последней
            base = known[name]
            have = [i for i, item in enumerate(group) if base is not None and item["dhash"] in vectors
                    and vectors[item["dhash"]].shape == base[0].shape]
            if have:
                close = (np.stack([vectors[group[i]["dhash"]] for i in have]).astype(np.float32) @ base.T).max(1)
                for i, value in zip(have, close):
                    again[i] = bool(value > SERIES_SIMILAR)
        for item, repeat in zip(group, again):
            if repeat:
                late.append(item)
            else:
                yield item, False
    yield from ((item, True) for item in late)


def remember_shown(store, item):
    """Показанное фото запоминаем в SQLite: оно не вернётся ни в этой сессии, ни после
    перезапуска. OR IGNORE: не затираем более важные метки (skip, pick)."""
    try:
        with store.db:
            store.db.execute("INSERT OR IGNORE INTO offered VALUES(?,?,?)",
                             (item["key"], "seen", time.time()))
    except sqlite3.Error:
        pass


def blocked_keys(store):
    """Ключи фото, которые уже показывали или пропускали."""
    return {r[0] for r in store.db.execute(
        "SELECT fkey FROM offered WHERE kind IN ('skip','seen')")}


def forget_shown(store):
    """Новый круг (когда показать больше нечего): забываем «показано» и пропуски.
    Оценки не трогаем — оценённые фото в очередь не возвращаются."""
    with store.db:
        return store.db.execute(
            "DELETE FROM offered WHERE kind IN ('seen','skip')").rowcount


def transfer(source, folder):
    """Безопасная копия; исходный файл никогда не удаляется и не перемещается."""
    target = folder / source.name
    number = 1
    while target.exists():
        target = folder / f"{source.stem}_{number}{source.suffix}"
        number += 1
    stat = source.stat()
    part = target.with_name(target.name + ".part")
    try:
        shutil.copyfile(source, part)
        os.replace(part, target)            # файл появляется только целиком
    finally:
        part.unlink(missing_ok=True)
    try:
        os.utime(target, (stat.st_atime, stat.st_mtime))
    except OSError:
        pass                                # некоторые карты это запрещают
    return target


def transfer_once(source, folder):
    """Копия без дублей: если такой же файл (имя и размер) уже есть — берём его.

    Возвращает (путь, создан_ли_сейчас). Отмена удаляет только то, что создали.
    """
    existing = folder / source.name
    try:
        if existing.is_file() and existing.stat().st_size == source.stat().st_size:
            return existing, False
    except OSError:
        pass
    return transfer(source, folder), True


def prior_ratings(db, item):
    """Прежние оценки этого же кадра (тот же ключ или тот же отпечаток)."""
    return [tuple(r) for r in db.execute(
        "SELECT * FROM ratings WHERE fkey=? OR (dhash=? AND feats=?)",
        (item["key"], f"{item['dhash']:016x}", item["blob"]))]


def add_rating(store, item, path, score, session, pred, origin):
    prior = item.get("_prior") or ()
    if prior:                                     # модель это фото уже знает: честный прогноз только тот, что был до первой оценки
        pred = next((old[7] for old in prior if old[7] is not None), None)
    with store.db:
        # Повторная оценка заменяет прежнюю, а не добавляет конфликтующую вторую.
        for old in prior:
            store.db.execute("DELETE FROM ratings WHERE fkey=?", (old[0],))
        store.db.execute(
            "INSERT OR REPLACE INTO ratings VALUES(?,?,?,?,?,?,?,?,?,?)",
            (item["key"], f"{item['dhash']:016x}", path, score, item["blob"],
             session, time.time(), pred, origin, FEATURE_VERSION))


def apply_rating(app, item, score, session, model):
    """Сначала файл, потом база. Возвращает данные для отмены."""
    path = Path(item["path"])
    folder = (getattr(app, "public_liked", app.liked)
              if score >= STRONG_PLUS else
              getattr(app, "public_disliked", app.disliked)
              if score <= STRONG_MINUS else None)
    target, created = None, False
    if folder and path.parent != folder:
        # Always create a copy. Original gallery files are never moved or deleted.
        try:
            target, created = transfer_once(path, folder)
        except OSError as exc:
            print(red(f"Не удалось скопировать файл: {exc}"))
    item["_prior"] = prior_ratings(app.store.db, item)
    add_rating(app.store, item, str(target if target else path),
               score, session, item["score"] if model else None, "manual")
    # Keep a cached visual vector linked to the new label-folder copy.
    if target:
        row = app.store.db.execute(
            "SELECT size,mtime,embedding,model_id FROM vision_embeddings WHERE path=?",
            (str(path),)).fetchone()
        if row:
            try:
                st = target.stat()
                with app.store.db:
                    app.store.db.execute(
                        "INSERT OR REPLACE INTO vision_embeddings VALUES(?,?,?,?,?,?)",
                        (str(target), st.st_size, int(st.st_mtime), row[2], row[3], time.time()))
            except OSError:
                pass
    # В записи отмены только созданная сейчас копия: уже существовавший файл
    # в Liked/Disliked отмена не удаляет.
    return item, (target if created else None), False


def undo(app, record):
    item, target, _moved = record
    if target and target.exists():
        target.unlink()
    with app.store.db:
        app.store.db.execute("DELETE FROM ratings WHERE fkey=?", (item["key"],))
        app.store.db.execute("DELETE FROM offered WHERE fkey=?", (item["key"],))
        for old in item.get("_prior", ()):        # вернуть прежнюю оценку
            app.store.db.execute(
                "INSERT OR REPLACE INTO ratings VALUES(?,?,?,?,?,?,?,?,?,?)", old)


def parse_score(text):
    try:
        value = float(text.replace(",", "."))
    except ValueError:
        return None
    return value if 0 <= value <= 10 else None


def latest_review_items(app):
    """Только последняя папка отбора: старые файлы сюда не попадают."""
    folder = Path(app.store.get("last_pick", "") or "/nonexistent")
    if not folder.is_dir():
        return []
    done = {r[0] for r in app.store.db.execute("SELECT fkey FROM ratings")}
    items = []
    for entry in app.store.get("last_pick_items", []):
        path = folder / entry["name"]
        if path.is_file() and entry["key"] not in done:
            row = app.store.db.execute(
                "SELECT feats,dhash,w,h FROM photos WHERE path=?",
                (entry["source"],)).fetchone()
            if row:
                items.append({"path": str(path), "key": entry["key"],
                              "blob": row[0], "dhash": int(row[1], 16),
                              "w": row[2], "h": row[3],
                              "score": entry["score"], "doubt": 0.0})
    return items


def rate(app, from_review=False):
    model = load_model(app.store)
    queue = latest_review_items(app) if from_review else build_queue(app, model)
    if not queue:
        print(yellow("Нечего оценивать. Сделайте scan"
                     + (" и pick." if from_review else ".")))
        return
    session = app.store.next_session()
    history, rated, index = [], 0, 0
    print(dim("0..10 оценка · d не нравится · s пропуск · o открыть · "
              "u отмена · q выход"))
    try:
        while index < len(queue):
            item = queue[index]
            path = Path(item["path"])
            if not path.is_file():
                index += 1
                continue
            print()
            preview(path)
            info = [f"{path.name}", f"{item['w']}×{item['h']}  "
                    f"{path.stat().st_size / 1e6:.1f} МБ"]
            if model:
                feats = unpack(item["blob"])
                up, down = model.explain(feats)
                sure = ("уверена" if item["doubt"] < 0.6 else
                        "сомневается" if item["doubt"] < 1.3 else "не знает")
                info.append(f"Прогноз: {bar(item['score'], 10, 10)} "
                            f"{item['score']:.1f} ({sure})")
                if up:
                    info.append(green("+ " + ", ".join(up)))
                if down:
                    info.append(red("− " + ", ".join(down)))
            box(f"Кадр {index + 1}/{len(queue)} · оценено {rated}", info)
            answer = ask("оценка> ")
            if answer in ("q", "й"):
                break
            if answer in ("o", "щ"):
                opener = shutil.which("termux-open")
                if opener:
                    subprocess.run([opener, str(path)], check=False)
                else:
                    print(yellow("Нет termux-open: pkg install termux-tools"))
                continue
            if answer in ("u", "г"):
                if not history:
                    print(yellow("Отменять нечего."))
                    continue
                record, was_rating = history.pop()
                undo(app, record)
                rated -= was_rating
                index -= 1
                queue[index] = record[0]
                print(green("Отменено."))
                continue
            if answer in ("s", "ы"):
                with app.store.db:
                    app.store.db.execute(
                        "INSERT OR REPLACE INTO offered VALUES(?,?,?)",
                        (item["key"], "skip", time.time()))
                history.append(((item, None, False), 0))
                index += 1
                continue
            score = 1.0 if answer in ("d", "в") else parse_score(answer)
            if score is None:
                print(yellow("Введите число 0..10, d, s, o, u или q."))
                continue
            history.append((apply_rating(app, item, score, session, model), 1))
            rated += 1
            index += 1
            if rated % RETRAIN_EVERY == 0:
                print(cyan("Быстро дообучаюсь…"))
                fresh = train(app.store, quick=True, verbose=False)
                if fresh:
                    model = fresh
                    for other in queue[index:]:
                        apply_model(model, other)
    finally:
        # срабатывает и при q, и при Ctrl+C; оценки уже в базе
        if rated:
            print(cyan(f"\nСохранено оценок: {rated}. Полное обучение…"))
            train(app.store)
            dashboard(app)


def histogram_lines(values, buckets, label):
    peak = max(values, default=0) or 1
    return [f"{label(i):>4} {bar(v, peak, 18)} {v}"
            for i, v in zip(buckets, values)]


def pick(app, threshold, minimum, maximum, auto):
    model = load_model(app.store)
    if not model:
        print(yellow("Модели ещё нет: сначала оцените фото (rate) или import."))
        return
    items = score_all(app, model, "Отбор")
    seen = {r[0] for r in app.store.db.execute(
        "SELECT fkey FROM offered WHERE kind='pick'")}
    fresh = sorted((i for i in items if i["key"] not in seen),
                   key=lambda i: -i["score"])
    if not fresh:
        print(yellow("Свежих фото не осталось: всё оценено или уже предлагалось."))
        print("Добавьте фото и сделайте scan, или выполните: reset-offered")
        return

    rated = rated_hashes(app.store)

    def select(limit_score):
        chosen, hashes = [], HashIndex(rated)
        for item in fresh:
            if item["score"] < limit_score or len(chosen) >= maximum:
                break
            if not hashes.near(item["dhash"]):
                chosen.append(item)
                hashes.add(item["dhash"])
        return chosen

    counts = [0] * 10
    for item in fresh:
        counts[min(9, int(item["score"]))] += 1
    box("Прогнозы по свежим фото",
        histogram_lines(counts, range(10), lambda i: f"{i}–{i + 1}"))

    chosen = select(threshold)
    if len(chosen) < minimum:
        print(yellow(f"На пороге {threshold:.2f} найдено {len(chosen)} свежих "
                     f"фото, нужно минимум {minimum}."))
        lower, relaxed = threshold, chosen
        while len(relaxed) < minimum and lower > RELAX_FLOOR:
            lower = max(RELAX_FLOOR, lower - RELAX_STEP)
            relaxed = select(lower)
        if len(relaxed) > len(chosen) and (
                auto or ask(f"Смягчить до {lower:.2f} ({len(relaxed)} фото)? "
                            "[y/N] ") in ("y", "д")):
            threshold, chosen = lower, relaxed
            print(cyan(f"Порог смягчён до {threshold:.2f}."))
    if not chosen:
        print(red("Подходящих новых фото нет. Ничего не скопировано."))
        return

    # у каждого отбора своя папка, поэтому старое с новым не смешивается
    stamp = time.strftime("%Y-%m-%d_%H-%M-%S")
    folder, number = app.review / stamp, 1
    while folder.exists():                    # два отбора за одну секунду
        number += 1
        folder = app.review / f"{stamp}_{number}"
    folder.mkdir(parents=True)
    manifest = []
    try:
        for n, item in enumerate(chosen, 1):
            source = Path(item["path"])
            name = f"{n:03d}_{item['score']:.1f}_{source.name}"
            try:
                copy = transfer(source, folder).rename(folder / name)
            except OSError as exc:
                print(red(f"Пропущен {source.name}: {exc}"))
                continue
            manifest.append({"name": copy.name, "source": str(source),
                             "key": item["key"], "score": item["score"]})
            with app.store.db:
                app.store.db.execute(
                    "INSERT OR REPLACE INTO offered VALUES(?,?,?)",
                    (item["key"], "pick", time.time()))
    finally:
        app.store.put("last_pick", str(folder))
        app.store.put("last_pick_items", manifest)
    box("Отбор готов", [
        f"Скопировано: {green(len(manifest))}  порог: {threshold:.2f}",
        f"Папка: review/{folder.name}",
        "Дальше: rate --review",
    ])


def import_folders(app, plan=None, limit=None):
    """Старые папки liked/ и disliked/ становятся обучающими примерами.

    limit — не больше стольких новых фото из каждой папки за раз (случайных): большая
    папка «топ-фото» не должна заглушить остальные оценки. Повторный запуск берёт
    следующую порцию (уже учтённые файлы пропускаются). Возвращает {"added", "left"}.
    """
    db = app.store.db
    known_by_path = {r[0]: r[1] for r in
                     db.execute("SELECT path,fkey FROM ratings WHERE path IS NOT NULL")}
    hashes = rated_hashes(app.store)
    session = app.store.next_session()
    added, left = 0, 0
    liked = app.liked_from or getattr(app, "public_liked", app.liked)
    disliked = getattr(app, "public_disliked", app.disliked)
    # Preserve compatibility with older private folders when public label
    # folders exist but are still empty.
    if app.liked_from is None and liked.is_dir():
        if next(walk(str(liked), set()), None) is None and app.liked.is_dir():
            liked = app.liked
    if disliked.is_dir():
        if next(walk(str(disliked), set()), None) is None and app.disliked.is_dir():
            disliked = app.disliked
    if plan is None and not liked.is_dir():
        print(red(f"Папка не найдена: {liked}"))
        return
    cache = {r[0]: r[1:] for r in db.execute(
        "SELECT path,feats,dhash FROM photos WHERE feats IS NOT NULL AND ver=?",
        (FEATURE_VERSION,))}
    for folder, score in plan or ((liked, 9.0), (disliked, 1.0)):
        if not folder.is_dir():
            print(yellow(f"Папка пропущена, не найдена: {folder}"))
            continue
        files = [f for f in walk(str(folder), set())
                 if known_by_path.get(f[0]) not in (
                     legacy_file_key(f[1], f[2]), file_key(f[1], f[2], f[0]))]
        if limit and len(files) > limit:
            left += len(files) - limit
            files = random.Random(session).sample(files, limit)
        started = time.time()
        def quick_extract(item):          # уже сканированное не читаем снова
            if item[0] in cache:
                blob, hsh = cache[item[0]]
                return item, (unpack(blob), hsh, 0, 0), None
            return safe_extract(item)

        with ThreadPoolExecutor(app.workers) as pool:
            for n, (item, result, error) in enumerate(
                    pool.map(quick_extract, files), 1):
                if result:
                    feats, hsh, _, _ = result
                    number = int(hsh, 16)
                    if number not in hashes:       # только точные копии мимо
                        add_rating(app.store, {
                            "key": file_key(item[1], item[2], item[0]),
                            "dhash": number, "blob": pack(feats)},
                            item[0], score, session, None, "import")
                        hashes.append(number)
                        added += 1
                progress(n, len(files), started, folder.name)
    print(green(f"Импортировано оценок: {added}"))
    if added:
        train(app.store)
    return {"added": added, "left": left}


def dashboard(app):
    db = app.store.db
    one = lambda sql: db.execute(sql).fetchone()[0]
    photos = one("SELECT COUNT(*) FROM photos WHERE feats IS NOT NULL")
    broken = one("SELECT COUNT(*) FROM photos WHERE err IS NOT NULL")
    total = one("SELECT COUNT(*) FROM ratings")
    liked = one(f"SELECT COUNT(*) FROM ratings WHERE score>={LIKE_LINE}")
    box("CURATOR · память", [
        f"Фото в кэше: {photos}   битых: {broken}",
        f"Оценок:      {total}",
        f"Нравится:    {bar(liked, total, 16)} {liked}",
        f"Не нравится: {bar(total - liked, total, 16, red)} {total - liked}",
        dim(f"Источник: {app.source}"),
    ])
    counts = [0] * 11
    for (score,) in db.execute("SELECT score FROM ratings"):
        counts[int(score + 0.5)] += 1
    box("Ваши оценки", histogram_lines(counts, range(11), str))

    model = app.store.get("model")
    if not model:
        box("Ум", [f"Ещё не обучена: {total}/{MIN_RATINGS}",
                   bar(total, MIN_RATINGS, 24, yellow)])
        return
    m = model["metrics"]
    skill = max(0.0, 1 - m["mae"] / m["base"])
    r, n, k, *extra = (round(x * 100) for x in model["blend"])
    lines = [
        f"Угадывает класс:    {m['acc']:.0%}",
        f"Ранжирование:       {m['pairs']:.0%}  (50% = случайный порядок)",
        f"Ошибка оценки:      ±{m['mae']:.2f} балла (база ±{m['base']:.2f})",
        f"Польза над базой:   {bar(skill, 1, 12)} {skill:.0%}",
        f"Ансамбль: ridge {r}% · сеть {n}% · соседи {k}%" + (f" · деревья {extra[0]}%" if extra else ""),
        f"История ранжирования: {spark(app.store.get('pairwise_history', []))}",
        f"Обучено на {m['n']} оценках за {m['seconds']:.1f} с",
    ]
    # самая честная метрика: прогноз сделан ДО того, как вы поставили оценку
    live = db.execute("SELECT score,pred FROM ratings WHERE pred IS NOT NULL "
                      "ORDER BY ts DESC LIMIT 50").fetchall()
    if len(live) >= 10:
        hit = sum((s >= LIKE_LINE) == (p >= LIKE_LINE) for s, p in live)
        lines.insert(2, f"Вживую (посл. {len(live)}):  {hit / len(live):.0%}")
    box("Ум", lines)


# ───────────────────────── Графический отчёт (HTML) ─────────────────────
CSS = """
*{box-sizing:border-box}body{margin:0;padding:16px;background:#1a1917;color:#f4efe6;
font:15px/1.45 system-ui,sans-serif}main{max-width:760px;margin:auto}
h1{font-size:22px;margin:4px 0}h2{font-size:14px;margin:0 0 12px;color:#b3aa9c}
section{background:#24221f;border:1px solid #3f3b35;border-radius:14px;padding:16px;margin:12px 0}
.kpi{display:grid;grid-template-columns:1fr 1fr;gap:10px}.kpi div{background:#24221f;
border:1px solid #3f3b35;border-radius:14px;padding:12px}.kpi b{display:block;font-size:28px}
small,.kpi span{color:#b3aa9c}svg{width:100%;height:auto;display:block}
text{fill:#b3aa9c;font:11px system-ui,sans-serif}
.grid{display:grid;grid-template-columns:repeat(3,1fr);gap:8px}
figure{margin:0}img{width:100%;aspect-ratio:1;object-fit:cover;border-radius:10px}
figcaption{text-align:center;font-size:13px}figcaption small{font-size:10px;word-break:break-all}
"""


def svg_bars(values, labels, colors):
    peak = max(values, default=0) or 1
    step = 340 / len(values)
    out = []
    for i, (v, label, color) in enumerate(zip(values, labels, colors)):
        h = 110 * v / peak
        x = i * step + 3
        mid = x + (step - 6) / 2
        out.append(f'<rect x="{x:.1f}" y="{130 - h:.1f}" width="{step - 6:.1f}" '
                   f'height="{h:.1f}" rx="3" fill="{color}"/>'
                   f'<text x="{mid:.1f}" y="146" text-anchor="middle">{label}</text>'
                   f'<text x="{mid:.1f}" y="{124 - h:.1f}" text-anchor="middle">{v}</text>')
    return f'<svg viewBox="0 0 340 152">{"".join(out)}</svg>'


def svg_line(values):
    if len(values) < 2:
        return "<small>График появится после двух полных обучений.</small>"
    low, high = min(values) - 5, max(values) + 5
    pts = [(20 + 300 * i / (len(values) - 1),
            110 - 90 * (v - low) / (high - low)) for i, v in enumerate(values)]
    path = " ".join(f"{x:.1f},{y:.1f}" for x, y in pts)
    x, y = pts[-1]
    return (f'<svg viewBox="0 0 340 125"><polyline points="{path}" fill="none" '
            f'stroke="#f0a63a" stroke-width="3"/><circle cx="{x}" cy="{y}" r="5" '
            f'fill="#f0a63a"/><text x="{x}" y="{y - 10}" text-anchor="end">'
            f'Ранжирование {values[-1]}%</text></svg>')


def short_name(index):
    """Одинаковые названия (зоны, столбики гистограмм) различаем номером."""
    name = NAMES[index]
    if NAMES.count(name) == 1:
        return name
    return f"{name} {NAMES[:index].count(name) + 1}"


def deciders(data):
    """Кто сколько решает в итоговом балле: [(имя, процент, цвет)]. Сначала сети, которые видят само содержимое фото."""
    share = lambda key: (data.get(key) or {}).get("share") or 0.0
    both = (data.get("emb") or {}).get("both") if share("emb") and share("emb2") else None
    if both:
        big, phone = both["share"] * both["w"], both["share"] * (1 - both["w"])
    else:                                         # фото судит одна из них: главная, если она его видела
        big, phone = (share("emb"), 0.0) if share("emb") else (0.0, share("emb2"))
    third = share("third")                        # она поправляет готовый балл, остальным остаётся прочее
    big, phone = big * (1 - third), phone * (1 - third)
    rest = 1 - big - phone - third
    out = [("сильная", big, "#e9a79b"), ("на телефоне", phone, "#d9776a"), ("третья", third, "#b98ad0")]
    out += [(name, rest * part, color) for name, part, color in
            zip(("цвет", "малая сеть", "соседи", "деревья"), data["blend"], ("#f0a63a", "#cdbfa6", "#8fbf7f", "#f0a63a"))]
    return [(name, round(100 * part), color) for name, part, color in out if part >= 0.005]


def svg_network(data):
    """Схема первой нейросети: толщина линии = сила связи, цвет = знак."""
    if not data["nets"]:
        return "<small>Схема появится после полного обучения.</small>"
    w, v = data["nets"][0][0], data["nets"][0][1]
    # показываем 10 самых влиятельных входов из 32
    power = [sum(abs(row[i]) for row in w) for i in range(len(w[0]))]
    show = heapq.nlargest(10, range(len(power)), key=power.__getitem__)
    top_w = max(abs(row[i]) for row in w for i in show) or 1
    top_v = max(map(abs, v)) or 1
    iy = [20 + 28 * n for n in range(len(show))]
    hy = [34 + 32 * n for n in range(len(w))]

    def line(x1, y1, x2, y2, value, scale):
        k = abs(value) / scale
        color = "#8fbf7f" if value > 0 else "#d9776a"
        return (f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="{color}" '
                f'stroke-width="{0.3 + 2.2 * k:.2f}" opacity="{0.15 + 0.75 * k:.2f}"/>')

    out = [line(130, iy[a], 225, hy[h], w[h][i], top_w)
           for h in range(len(w)) for a, i in enumerate(show)]
    out += [line(225, hy[h], 305, 146, v[h], top_v) for h in range(len(w))]
    for a, i in enumerate(show):
        out.append(f'<circle cx="130" cy="{iy[a]}" r="6" fill="#f0a63a"/>'
                   f'<text x="118" y="{iy[a] + 4}" text-anchor="end">'
                   f'{short_name(data["top"][i])}</text>')
    out += [f'<circle cx="225" cy="{y}" r="7" fill="#cdbfa6"/>' for y in hy]
    out.append('<circle cx="305" cy="146" r="13" fill="#f0a63a"/>'
               '<text x="305" y="176" text-anchor="middle">вкус</text>')
    return f'<svg viewBox="0 0 340 292">{"".join(out)}</svg>'


def jpeg(path, size):
    """Уменьшенная копия фото в памяти."""
    # Показ не должен падать на недокачанных файлах (после парсера/копирования).
    truncated_before = ImageFile.LOAD_TRUNCATED_IMAGES
    ImageFile.LOAD_TRUNCATED_IMAGES = True
    try:
        with Image.open(path) as img:
            img.draft("RGB", (size, size))
            img = ImageOps.exif_transpose(img)
            if img.mode in ("RGBA", "LA", "P"):
                img = img.convert("RGBA")
                flat = Image.new("RGB", img.size, (255, 255, 255))
                flat.paste(img, mask=img.getchannel("A"))
                img = flat
            else:
                img = img.convert("RGB")
            img.thumbnail((size, size))
            buffer = io.BytesIO()
            img.save(buffer, "JPEG", quality=80)
        return buffer.getvalue()
    finally:
        ImageFile.LOAD_TRUNCATED_IMAGES = truncated_before


_THUMB_WRITES = [0]


def thumb_file(cache_dir, path, size):
    """Где лежит (или будет лежать) миниатюра этого фото."""
    st = os.stat(path)
    key = hashlib.blake2b(
        f"{Path(path)}\0{st.st_size}\0{int(st.st_mtime)}\0{size}".encode("utf-8", "surrogatepass"),
        digest_size=16).hexdigest()
    return Path(cache_dir) / key[:2] / f"{key}.jpg"


def trim_thumbs(cache_dir, keep=THUMBS_KEEP):
    """Кэш миниатюр ограничен: самые старые убираем."""
    files = []
    for file in Path(cache_dir).glob("*/*.jpg"):
        with contextlib.suppress(OSError):
            files.append((file.stat().st_mtime, file))
    for _ts, old in sorted(files)[:-keep]:
        with contextlib.suppress(OSError):
            old.unlink()


def cached_jpeg(cache_dir, path, size=1000):
    """Миниатюра с дисковым кэшем: повторный показ не перекодирует оригинал."""
    target = thumb_file(cache_dir, path, size)
    try:
        return target.read_bytes()
    except OSError:
        pass
    data = jpeg(path, size)
    try:
        target.parent.mkdir(parents=True, exist_ok=True)
        part = target.with_suffix(f".{threading.get_ident()}.part")      # одно фото могут готовить сразу двое
        part.write_bytes(data)
        os.replace(part, target)
        _THUMB_WRITES[0] += 1
        if _THUMB_WRITES[0] % 200 == 0:          # в стороне: показ фото обхода папки не ждёт
            threading.Thread(target=trim_thumbs, args=(cache_dir,), daemon=True).start()
    except OSError:
        pass                                     # кэш необязателен
    return data


def thumb(path):
    return "data:image/jpeg;base64," + base64.b64encode(jpeg(path, 320)).decode()


def best_cards(app, items, limit=24, token=None):
    """Плитки лучших находок: по рейтингу, без брака, без дублей и уже оценённых.

    token: если отчёт открыт из панели, фото кликабельно (открывается крупно).
    Подпись «лучше, чем N% фото» надёжнее самого балла: прогнозы сжаты к середине шкалы.
    """
    taken = HashIndex(rated_hashes(app.store))
    everything = sorted(i["score"] for i in items)
    cards = []
    for item in sorted(items, key=lambda i: -i["score"]):
        if len(cards) >= limit:
            break
        if taken.near(item["dhash"]) or not Path(item["path"]).is_file():
            continue
        try:
            quality, _flags = technical_quality(unpack(item["blob"]), item["w"], item["h"])
            if quality < MIN_BEST_QUALITY:
                continue
            where = Path(item["path"])
            try:
                where = where.relative_to(app.source)
            except ValueError:
                pass
            share = 100.0 * bisect.bisect_left(everything, item["score"]) / max(1, len(everything))
            image = f'<img src="{thumb(item["path"])}" loading="lazy">'
            if token:
                link = f'/pic?t={token}&p={quote(item["path"], safe="")}'
                image = f'<a href="{link}" target="_blank" rel="noopener">{image}</a>'
            cards.append(f'<figure>{image}'
                         f'<figcaption><b>№{len(cards) + 1}</b> · лучше, чем {share:.0f}% фото<br>'
                         f'прогноз {item["score"]:.1f} · кач. {quality:.0f}<br>'
                         f'<small>{html.escape(str(where.parent))}</small></figcaption></figure>')
            taken.add(item["dhash"])
        except (OSError, ValueError, SyntaxError):
            continue
    return cards


def report(app, open_it=True, web=False):
    model = load_model(app.store)
    if not model:
        print(yellow("Отчёт появится после первого обучения (import и rate)."))
        return
    db = app.store.db
    data, m = model.d, model.d["metrics"]
    counts = [0] * 11
    for (score,) in db.execute("SELECT score FROM ratings"):
        counts[int(score + 0.5)] += 1
    items = score_all(app, model, "Отчёт", cached_only=web)
    forecast = [0] * 10
    for item in items:
        forecast[min(9, int(item["score"]))] += 1

    known = load_scores(app.store) if web else None
    pool = [i for i in items if known is None or i["path"] in known]   # без прогноза — не берём
    cards = best_cards(app, pool, 48, token="__TOKEN__" if web else None)
    total = db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
    plus = db.execute("SELECT COUNT(*) FROM ratings WHERE score>=?", (STRONG_PLUS,)).fetchone()[0]
    minus = db.execute("SELECT COUNT(*) FROM ratings WHERE score<=?", (STRONG_MINUS,)).fetchone()[0]
    history = [p for p in (app.store.get("train_history", []) or []) if not p.get("quick")]
    days = db.execute(
        "SELECT strftime('%d.%m', ts, 'unixepoch', 'localtime') d, COUNT(*) FROM ratings "
        "WHERE ts>? GROUP BY d ORDER BY MIN(ts)", (time.time() - 14 * 86400,)).fetchall()

    kpis = [(f'{m["pairs"]:.0%}', "ранжирование (последнее обучение)"),
            (f'{m["acc"]:.0%}', "угадывает «понравится или нет»"),
            (total, f"оценок всего · 👍 {plus} · 👎 {minus}"),
            (len(items), "ещё не оценено")]
    who = deciders(data)
    seeing = sum(part for name, part, _c in who if name in ("сильная", "на телефоне"))
    small = next((part for name, part, _c in who if name == "малая сеть"), 0)
    sections = [
        ("Кто принимает решение, %",
         svg_bars([part for _n, part, _c in who], [name for name, _p, _c in who], [color for _n, _p, color in who]) +
         (f"<small>{seeing}% решают большие нейросети («сильная» и «на телефоне»). Они смотрят на само фото: позу, ракурс, "
          "фигуру, внешность, одежду, обстановку. Остальные учитывают цвет, свет и композицию.</small>" if seeing else
          "<small>⚠ Большая нейросеть пока не участвует: модель видит только цвет, свет и композицию, а позу и ракурс нет. "
          "Включите «Ночную учёбу»: она посмотрит ваши оценённые фото.</small>")),
        ("Малая сеть: цвет и свет", svg_network(data) +
         f"<small>Это помощник, не главная нейросеть: его доля в решении {small}%. Больших нейросетей здесь не видно, "
         "у них сотни признаков без названий. Зелёная связь повышает сигнал, красная понижает.</small>"),
        ("История качества ранжирования (только полные обучения)",
         svg_line([round(p["pairs"] * 100) for p in history])),
        ("Оценок по дням", svg_bars([n for _d, n in days], [d for d, _n in days],
                                    ["#f0a63a"] * max(1, len(days)))
         if days else "<small>Пока нет оценок за последние 14 дней.</small>"),
        ("Ваши оценки", svg_bars(counts, range(11), ["#d9776a"] * 4 +
                                 ["#f0a63a"] * 4 + ["#8fbf7f"] * 3)),
        ("Прогноз по неоценённым фото",
         svg_bars(forecast, range(10), ["#f0a63a"] * 10)),
        ("Лучшие находки: топ-48 по рейтингу модели (без уже оценённых)",
         (f'<div class="grid">{"".join(cards)}</div>'
          "<small>Порядок — это рейтинг модели: №1 самое вероятное попадание в ваш вкус. Прогноз сжат к середине "
          "шкалы (10/10 модель почти не ставит), поэтому смотрите на «лучше, чем N% фото». "
          "Нажмите на фото, чтобы открыть крупно. Оценить и сохранить эти фото: в панели «Топ-48».</small>")
         if cards else "<small>Пока нечего показать: дождитесь прогнозов "
                       "(«Автопилот») или оцените больше фото.</small>"),
    ]
    page = ('<!doctype html><html lang="ru"><meta charset="utf-8">'
            '<meta name="viewport" content="width=device-width,initial-scale=1">'
            f'<title>NEIRO: графики</title><style>{CSS}</style><main><h1>NEIRO</h1>'
            f'<small>обновлено {time.strftime("%d.%m.%Y %H:%M:%S")} · '
            f'папка: {html.escape(app.focus) or "все"}</small>'
            '<section class="kpi" style="background:none;border:0;padding:0">'
            + "".join(f"<div><b>{a}</b><span>{b}</span></div>" for a, b in kpis)
            + "</section>"
            + "".join(f"<section><h2>{t}</h2>{body}</section>"
                      for t, body in sections) + "</main></html>")
    target = app.home / "report.html"
    target.write_text(page, encoding="utf-8")
    print(green(f"Отчёт сохранён: {target}"))
    opener = shutil.which("termux-open")
    if open_it and opener:
        subprocess.run([opener, str(target)], check=False)


# ─────────────── Резервные копии, блокировки, NEIRO_Best ───────────────
class JobBusy(RuntimeError):
    """Другой процесс уже выполняет тяжёлую задачу."""


@contextlib.contextmanager
def job_lock(db_path, name):
    """Одна тяжёлая задача за раз (обучение, импорт, скан...), даже из двух окон Termux."""
    if fcntl is None:
        yield
        return
    path = Path(db_path).expanduser().with_suffix(".job.lock")
    handle = open(path, "a+")
    try:
        try:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError:
            handle.seek(0)
            who = handle.read().strip() or "другая задача"
            raise JobBusy(f"Уже выполняется: {who}. Дождитесь её окончания.")
        handle.seek(0)
        handle.truncate()
        handle.write(f"{name} (pid {os.getpid()})")
        handle.flush()
        yield
    finally:
        handle.close()                 # закрытие снимает блокировку


def single_instance(db_path, name="panel"):
    """Блокировка «панель одна». None, если уже запущена другая."""
    if fcntl is None:
        return object()
    handle = open(Path(db_path).expanduser().with_suffix(f".{name}.lock"), "a+")
    try:
        fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        handle.close()
        return None
    handle.seek(0)
    handle.truncate()
    handle.write(str(os.getpid()))
    handle.flush()
    return handle                       # держим открытым всё время работы


def backup_db(db_path, keep=BACKUP_KEEP, min_age=600):
    """Проверенная копия базы (SQLite backup API) перед рискованными изменениями."""
    db_path = Path(db_path).expanduser()
    folder = db_path.parent / "backups"
    folder.mkdir(parents=True, exist_ok=True)
    existing = sorted(folder.glob("curator-*.db"))
    if existing and time.time() - existing[-1].stat().st_mtime < min_age:
        return existing[-1]            # свежая копия уже есть
    target = folder / time.strftime("curator-%Y%m%d-%H%M%S.db")
    source = sqlite3.connect(db_path)
    copy = sqlite3.connect(target)
    try:
        source.backup(copy)
        if copy.execute("PRAGMA integrity_check").fetchone()[0] != "ok":
            raise sqlite3.DatabaseError("резервная копия не прошла проверку")
    except Exception:
        copy.close()
        target.unlink(missing_ok=True)
        raise
    finally:
        source.close()
        try:
            copy.close()
        except sqlite3.Error:
            pass
    for old in sorted(folder.glob("curator-*.db"))[:-keep]:
        old.unlink(missing_ok=True)
    return target


def distinct(items, taken, variety=True, series=None):
    """Из отсортированных фото: без брака, без копий уже взятых и по одному кадру из серии."""
    series = [] if series is None else series
    for item in items:
        if (taken.near(item["dhash"]) or not Path(item["path"]).is_file()
                or technical_quality(unpack(item["blob"]), item["w"], item["h"])[0] < MIN_BEST_QUALITY):
            continue
        vec = EMB_VECS.get(item["dhash"])
        vec = PHONE_VECS.get(item["dhash"]) if vec is None else vec
        if vec is not None and variety:
            vec = vec.astype("float32")
            if any(v.shape == vec.shape and float(v @ vec) > SERIES_SIMILAR for v in series):
                continue
            series.append(vec)
        taken.add(item["dhash"])
        yield item


def copy_aside(item, folder, prefix):
    """Копия фото в папку: файл появляется там только целым."""
    source = Path(item["path"])
    folder.mkdir(parents=True, exist_ok=True)
    target = folder / f"{prefix}_{source.name[-80:]}"
    part = target.with_name(target.name + ".part")
    shutil.copyfile(source, part)
    part.replace(target)
    return target


def take_look(app, model, pool, count, choose):
    """Рассмотреть нейросетью тех, кто претендует на отбор: фото, о котором известны только цвет и свет, в лучшие не берём
    на слово. После просмотра баллы меняются, на место выбывших приходят другие, поэтому повторяем, пока нейросеть не видела
    каждого, кого выбирает choose(). Возвращает, сколько рассмотрено."""
    store, until, tried, made, engine, extra = app.store, time.time() + TAKE_SECONDS, set(), 0, None, None
    strong = bool(model.d.get("emb")) and _big_module().model_path().is_file()
    phone = bool(model.d.get("emb2")) and (not strong or bool(model.d["emb"].get("both")))
    third = bool(model.d.get("third")) and _big_module().third_path().is_file()
    for step in range(TAKE_ROUNDS):
        first, fresh = choose() if step else top_order(model, pool, max(400, 4 * count))[:TAKE_WIDE * count], []
        for wanted, vectors, look in ((strong, strong_eyes(model.d.get("emb")), "strong"), (phone, PHONE_VECS, "phone"),
                                     (third, THIRD_VECS, "third")):
            todo = [i for i in first if i["dhash"] not in vectors and (look, i["dhash"]) not in tried] if wanted else []
            left = until - time.time()
            if not todo or left <= 0:
                continue
            tried |= {(look, i["dhash"]) for i in todo}      # не читается: второй раз не пробуем
            only = {f"{i['dhash']:016x}": [i["path"]] for i in todo}
            try:
                if look == "strong":
                    engine = engine or _big_module().BigVision()
                    made += big_vector_index(app, engine, left, only)[0]
                elif look == "third":
                    extra = extra or _big_module().ThirdVision()
                    made += third_vector_index(app, extra, left, only)[0]
                else:
                    made += phone_vector_index(app, left, only)[0]
            except (ImportError, RuntimeError, OSError, ValueError) as exc:
                print(yellow(f"Отбор без просмотра: {str(exc)[:120]}"))     # отберём по тому, что уже известно
                continue
            fresh += todo
        if not fresh:
            break
        emb_vectors(store)
        phone_vectors(store)
        third_vectors(store)
        for item in guess_ahead(model, fresh):
            apply_model(model, item)
        cache = store.get("scores") or {}
        if cache.get("s"):                        # панель сразу покажет те же баллы, по которым шёл отбор
            cache["s"].update({i["path"]: (round(i["score"], 3), round(i["doubt"], 3)) for i in fresh})
            store.put("scores", cache)
    return made


def take_order(model, pool, taken, rated, strict, variety, rule=None):
    """Очередь на отбор: сначала разные достойные фото, потом похожие на них кадры, и только затем те, что чуть слабее.

    rule: черта «режима 95%», слабее неё не берём совсем."""
    chance = {id(i): odds(model, i["score"]) for i in pool}
    good = [i for i in pool if i["score"] >= rule["score"]] if rule else [
        i for i in pool if chance[id(i)] is None or chance[id(i)] * 100 >= strict]
    first, series = {id(i) for i in good}, []
    for part in (good, [] if rule else [i for i in pool if id(i) not in first]):
        if variety:
            yield from distinct((i for i, again in series_last(part, rated) if not again), taken, True, series)
        yield from distinct(part, taken, False)


def take_best(app, model, count, scores=None):
    """«Отобрать лучшие»: ровно count новых фото из всех папок в NEIRO_Best/Авто. Сначала 10/10, потом 9/10, 8/10 и ниже,
    пока не наберётся. Ниже порога мусора не берём. Это не лайки: оценку по-прежнему ставите вы.

    scores: баллы, которые панель уже знает. С ними отбор мгновенный: только из фото, которые нейросеть уже посмотрела."""
    store = app.store
    settings = {**SMART_DEFAULTS, **((store.get("smart") or {}).get("settings") or {})}
    set_status("Сравниваю фото всех папок с вашими лайками и дизлайками…")
    blind = not (model.d.get("emb") or model.d.get("emb2"))
    with focus_scope(app, ""):
        if scores is not None:
            items = [{**i, "score": scores[i["path"]][0], "doubt": scores[i["path"]][1]} for i in candidates(app)
                     if i["path"] in scores and (blind or model.sees(i["dhash"]))]
        else:
            new = {i["path"] for i in candidates(app)}
            items = [i for i in score_all(app, model, "Прогнозы", include_rated=True) if i["path"] in new]
    before, rated = store.get("auto_picked") or [], rated_hashes(store)
    copied = {r[0] for r in store.db.execute("SELECT src_path FROM best_copies")}
    met = [int(h, 16) for h in before + (store.get("top_saved") or [])] + ignored_photos(store)
    met += rated + [i["dhash"] for i in items if i["path"] in copied]
    pool = [i for i in items if i["path"] not in copied]
    rule = sure_rule(store, model) if settings["sure"] else None

    def choose():
        order = top_order(model, [i for i in pool if i["score"] >= settings["floor"]], max(400, 4 * count))
        place = {id(i): n for n, i in enumerate(order)}
        queue = take_order(model, order, HashIndex(met), rated, settings["strict"], settings["variety"], rule)
        return sorted(itertools.islice(queue, count), key=lambda i: place[id(i)])
    looked = take_look(app, model, pool, count, choose) if scores is None else 0
    set_status("Отбираю лучшие…")
    chosen = sure_keep(model, choose(), rule) if rule else choose()
    folder, day, done, levels, problem, started = app.best_dir / AUTO_DIR, time.strftime("%Y-%m-%d"), [], {}, "", time.time()
    for item in chosen:
        code = f"{item['dhash']:016x}"
        try:
            copy_aside(item, folder, f"{day}_{len(done) + 1:03d}_{code}")
        except OSError as exc:
            problem = f" ⚠ Не всё скопировал, проверьте свободное место: {str(exc)[:100]}"
            break
        done.append(code)
        level = int(item["score"] + 0.5)
        levels[level] = levels.get(level, 0) + 1
        progress(len(done), len(chosen), started, "Откладываю лучшие фото")
    store.put("auto_picked", (before + done)[-20000:])
    store.put("take_done", {"n": len(done), "ts": time.time()})
    if rule:
        sure_note(store, done)
    if not done and rule and not problem:
        return (f"🎯 Режим 95%: среди {len(items)} новых фото почти верных сейчас нет (проходят верхние {rule['share']:.1%}). "
                "Нажмите «Качать отмеченные» или выключите режим в «Топ-48».")
    if not done:
        return problem.strip() or "Новых достойных фото нет: всё лучшее вы уже оценили или отобрали. Нажмите «Качать отмеченные»."
    text = (f"🏆 Отобрал {len(done)} лучших из {len(items)} новых фото всех папок. "
            + ", ".join(f"{level}/10: {n}" for level, n in sorted(levels.items(), reverse=True))
            + f". Папка {BEST_DIR_NAME}/{AUTO_DIR}.")
    if looked:
        text += f" Перед отбором нейросеть рассмотрела ещё {looked}."
    if rule:
        text += f" 🎯 Режим 95%: слабее не брал, из таких вам нравились {rule['good']:.0%}."
    elif len(chosen) < count:
        text += f" Просили {count}, но остальные ниже {settings['floor']} баллов или повторяют прежние."
    return text + problem


@contextlib.contextmanager
def focus_scope(app, focus):
    """Временно сменить папку поиска (None — не менять)."""
    old = app.focus
    if focus is not None:
        app.focus = focus
    try:
        yield
    finally:
        app.focus = old


def best_subdir(app, path, scope):
    """Подпапка в NEIRO_Best: выбранная папка либо верхняя папка источника."""
    if scope == "folder" and app.focus:
        return app.focus
    try:
        parts = Path(path).relative_to(app.source).parts
    except ValueError:
        return "_other"
    return parts[0] if len(parts) > 1 else "_root"


def copy_to_best(app, item, st, scope):
    """Проверенная копия одного фото в NEIRO_Best с записью в журнал. True: создана новая копия."""
    source = Path(item["path"])
    dest_dir = app.best_dir / best_subdir(app, item["path"], scope)
    dest, created = None, False
    try:
        dest_dir.mkdir(parents=True, exist_ok=True)
        dest, created = transfer_once(source, dest_dir)
        if dest.stat().st_size != st.st_size:
            raise OSError("размер копии не совпал с оригиналом")
        with open(app.best_dir / "manifest.jsonl", "a", encoding="utf-8") as listing:
            listing.write(json.dumps({
                "ts": time.strftime("%Y-%m-%d %H:%M:%S"), "source": str(source),
                "dest": str(dest), "score": round(item["score"], 2),
                "scope": scope}, ensure_ascii=False) + "\n")
        with app.store.db:
            app.store.db.execute("INSERT OR REPLACE INTO best_copies VALUES(?,?,?,?,?,?)",
                                 (item["path"], st.st_size, int(st.st_mtime), str(dest),
                                  item["score"], time.time()))
    except OSError:
        if created and dest is not None:
            dest.unlink(missing_ok=True)       # неудачную копию не оставляем
        raise
    return created


def save_best(app, scope="folder", count=50, threshold=7.0):
    """Копирует лучшие фото в NEIRO_Best. Оригиналы не меняются. Возвращает отчёт."""
    report_data = {"copied": 0, "existing": 0, "failed": [], "low_quality": 0,
                   "folder": str(app.best_dir), "ok": False}
    model = load_model(app.store)
    if not model:
        report_data["msg"] = "Модели ещё нет: сначала оцените фото и обучите её."
        return report_data
    with focus_scope(app, "" if scope == "gallery" else None):
        items = score_all(app, model, "Лучшие", include_rated=True)
    db = app.store.db
    saved = {(r[0], r[1], r[2]) for r in db.execute(
        "SELECT src_path,size,mtime FROM best_copies")}
    chosen, hashes = [], HashIndex()
    for item in top_order(model, [i for i in items if i["score"] >= threshold]):
        if len(chosen) >= count:
            break
        try:
            st = Path(item["path"]).stat()
        except OSError:
            continue                       # файл временно недоступен — пропуск, не ошибка
        if (item["path"], st.st_size, int(st.st_mtime)) in saved:
            hashes.add(item["dhash"])
            report_data["existing"] += 1
            continue
        quality, _flags = technical_quality(unpack(item["blob"]), item["w"], item["h"])
        if quality < MIN_BEST_QUALITY:
            report_data["low_quality"] += 1
            continue
        if hashes.near(item["dhash"]):
            continue
        hashes.add(item["dhash"])
        chosen.append((item, st))
    for item, st in chosen:
        try:
            created = copy_to_best(app, item, st, scope)
            report_data["copied" if created else "existing"] += 1
        except OSError as exc:
            report_data["failed"].append(f"{Path(item['path']).name}: {exc}")
    report_data["ok"] = True
    msg = (f"В {BEST_DIR_NAME} скопировано: {report_data['copied']}; "
           f"уже было: {report_data['existing']}; ошибок: {len(report_data['failed'])}")
    if report_data["low_quality"]:
        msg += f"; отброшено как брак: {report_data['low_quality']}"
    report_data["msg"] = msg + ". Оригиналы не тронуты."
    app.store.put("last_best_save", {k: report_data[k] for k in
                                     ("copied", "existing", "msg")} | {"ts": time.time()})
    return report_data


# ───────────────────────────── Самообучение ─────────────────────────────
def pseudo_samples(app, teacher, pool, limit):
    """Фото, в которых «учитель» уверен, становятся слабыми примерами."""
    good, bad = [], []
    for item in pool:
        feats = unpack(item["blob"])
        score, doubt = teacher.predict(feats, item["dhash"])
        if doubt < 0.6 and (score >= 8 or score <= 2):
            (good if score >= 8 else bad).append(
                (feats, score, 0.25, item["dhash"]))
    half = min(limit // 2, len(good), len(bad))     # поровну плюсов и минусов
    return good[:half] + bad[:half]


def mean_error(model, samples):
    return sum(abs(model.predict(s[0], s[3])[0] - s[1]) for s in samples) / len(samples)


def self_train(app):
    """Дообучение на уверенных прогнозах, только если проверка это одобрила."""
    samples = load_samples(app.store)
    if len(samples) < 60:
        return f"Нужно хотя бы 60 ваших оценок, сейчас {len(samples)}."
    folds = make_folds(samples, 5)
    check = [s for s, f in zip(samples, folds) if f == 0]   # «экзамен»
    learn = [s for s, f in zip(samples, folds) if f != 0]
    teacher = train(app.store, verbose=False, samples=learn, save=False)
    if not teacher or not check:
        return "Оценки слишком однообразны для самообучения."
    pool = list(candidates(app))
    copies = HashIndex(rated_hashes(app.store)).near_many(i["dhash"] for i in pool)
    pool = [i for i, copy in zip(pool, copies) if not copy]
    random.shuffle(pool)
    pool = pool[:3000]
    extra = pseudo_samples(app, teacher, pool, len(learn) // 2)
    full = train(app.store, verbose=False)        # честная модель и метрики
    if len(extra) < 20:
        return "Пока мало уверенных примеров. Модель обучена на ваших оценках."
    student = train(app.store, verbose=False, samples=learn + extra, save=False)
    before, after = mean_error(teacher, check), mean_error(student, check)
    if after > before * 0.99:
        return (f"Самообучение не помогло (ошибка {before:.2f} → {after:.2f}), "
                "оставлена модель только на ваших оценках.")
    extra = pseudo_samples(app, full, pool, len(samples) // 2)
    final = train(app.store, verbose=False, samples=samples + extra, save=False)
    final.d["metrics"] = full.d["metrics"]      # метрики только по вашим оценкам
    final.d["count"] = len(samples)
    if full.d.get("emb2old"):                   # прежний взгляд на фото, которые целиком ещё не посмотрены
        final.d["emb2old"] = full.d["emb2old"]
    save_model(app.store, final.d)
    return (f"Самообучение помогло: ошибка {before:.2f} → {after:.2f}, "
            f"добавлено {len(extra)} примеров.")


def run_job(app, args):
    """Одна долгая задача панели. Запускается отдельным процессом."""
    JOB["file"] = app.status_file
    store, act = app.store, args.act
    count = "SELECT COUNT(*) FROM ratings"
    before = store.db.execute(count).fetchone()[0]
    message = "Модель обучена."
    try:
        with job_lock(app.db_path, act):
            if act in ("train", "train-quick", "self", "scores", "take"):
                tune_threads(store)
            message = _run_job_locked(app, args, act, store, count, before, message)
    except JobBusy as exc:
        message = f"Ошибка: {exc}"
    except Exception as exc:              # причина будет видна в панели
        print(red(f"Фоновая задача: {type(exc).__name__}: {exc}"))
        message = f"Ошибка: {exc}"
    store.put("job_done", message)


def _run_job_locked(app, args, act, store, count, before, message):
    """Тело задачи под блокировкой. Рискованные задачи сначала делают backup."""
    if act in ("train", "self", "import"):
        set_status("Резервная копия базы…")
        backup_db(app.db_path)          # при сбое копии задача не запускается
    if act == "scan":
        set_status("Сканирую новые фото во всех вложенных папках…")
        ok = scan(app)
        take_judged(store, Path(app.db_path).parent)      # что сборщик уже рассмотрел, второй раз смотреть не надо
        message = ("Сканирование завершено; новые фото добавлены в индекс."
                   if ok else "Сканирование не выполнено; проверьте путь и доступ.")
    elif act == "liked-search":
        selected = Path(args.folder).expanduser() if args.folder else None
        if selected is None:
            raise ValueError("Не выбрана папка с лайками.")
        if not selected.is_absolute():
            selected = app.source / selected
        message = liked_only_search(app, selected)
    elif act == "train":
        if not train(store, verbose=False):
            message = "Нужно ≥12 разных оценок, включая плохие."
    elif act == "train-quick":
        # Автодообучение каждые N оценок: быстрое и НЕ считается «полным» обучением
        # (иначе оно сбрасывало шаги «Тренера» и давало несравнимые цифры).
        if refresh_heads(store):
            message = "Модель дообучена на всех оценках."
        elif not train(store, quick=True, verbose=False):
            message = "Нужно ≥12 разных оценок, включая плохие."
    elif act == "self":
        message = self_train(app)
    elif act == "import":
        plan = None
        selected = None
        if args.folder:               # выбранная в панели папка
            selected = (app.source / args.folder).resolve()
            try:
                selected.relative_to(app.source.resolve())
            except ValueError:
                raise ValueError("Выбранная папка находится вне источника фото.")
            plan = ((selected, 1.0 if args.label == "dislike" else 9.0),)
        result = import_folders(app, plan, IMPORT_BATCH if selected else None)
        added = store.db.execute(count).fetchone()[0] - before
        if selected and args.label != "dislike":
            vision_index(app, folder=selected)
        message = f"Из выбранной папки добавлено оценок: {added}."
        if result and result["left"]:
            message += (f" В папке ещё {result['left']} не учтённых фото: нажмите ту же кнопку "
                        "ещё раз, чтобы добавить следующую порцию (по {} штук).".format(IMPORT_BATCH))
    elif act == "emb-import":
        found = Path(args.folder) if args.folder and Path(args.folder).is_file() else None
        if found is None:             # самый свежий neiro_embeddings*.npz в домашней папке или рядом с фото
            shared = Path("/storage/emulated/0")     # файл из Диска или браузера обычно попадает в Download
            pool = [f for place in (Path.home(), app.source, app.source.parent, shared, shared / "Download")
                    for f in place.glob("neiro_embeddings*.npz") if f.is_file()]
            found = max(pool, key=lambda f: f.stat().st_mtime) if pool else None
        if not found:
            message = ("Файл neiro_embeddings.npz не найден. Скачайте его в папку Download "
                       "и нажмите кнопку снова.")
        else:
            set_status("Читаю векторы фото…")
            added = import_embeddings(store, found)
            message = (f"Векторы фото загружены из {found.name}: {added}. Теперь нажмите «Обучить» — "
                       "модель начнёт использовать их.")
    elif act == "big-install":
        module = _big_module()
        if shutil.disk_usage(Path.home()).free < 1e9:
            raise OSError("Нужен 1 ГБ свободного места.")
        set_status("Скачиваю сильную нейросеть…")
        module.install(say=set_status)
        set_status("Измеряю скорость на этом телефоне…")
        speed = module.measure(module.BigVision())
        store.put("big_speed", round(speed, 2))
        message = f"Сильная нейросеть установлена: {speed:.1f} с на фото. В «Умном режиме» работает сама."
    elif act == "third-install":
        module = _big_module()
        if shutil.disk_usage(Path.home()).free < 4e8:
            raise OSError("Нужно 400 МБ свободного места.")
        set_status("Скачиваю третью нейросеть…")
        module.install_third(say=set_status)
        set_status("Измеряю скорость на этом телефоне…")
        speed = module.measure(module.ThirdVision())
        store.put("third_speed", round(speed, 3))
        store.put("big_vec", None)                # пересчитать, сколько осталось посмотреть
        message = f"Третья нейросеть установлена: {speed:.2f} с на фото. Дальше сама посмотрит ваши оценки, и модель переучится."
    elif act == "big-vec":
        module, last, third = _big_module(), store.get("big_vec") or {}, None
        made = left_rated = left_top = 0
        if module.third_path().is_file():
            set_status("Третья нейросеть смотрит фото…")
            began = time.time()
            seen, rated, top = third_vector_index(app)
            if seen >= 20:
                store.put("third_speed", round((time.time() - began) / seen, 3))
            third, made = {"rated": rated, "top": top}, seen
            if not rated and not store.get("third_tried") and (store.get("model") or {}).get("full"):
                store.put("third_tried", True)    # один раз: дальше хватит обычных обучений
                store.put("view_ready", True)     # оценённое просмотрено: панель запустит полное обучение
        if module.model_path().is_file():
            if third and third["rated"]:          # быстрая порция не закончена: сильная подождёт следующей
                old = last.get("strong") or {"rated": 0, "top": 1}
                left_rated, left_top = old["rated"], old["top"]
            else:
                set_status("Сильная нейросеть смотрит лучшие фото…")
                seen, left_rated, left_top = big_vector_index(app)
                made += seen
        strong = {"rated": left_rated, "top": left_top}
        if third:
            left_rated, left_top = left_rated + third["rated"], left_top + third["top"]
        store.put("big_vec", {"rated": left_rated, "top": left_top, "made": made, "strong": strong, "third": third, "ts": time.time()})
        message = f"Сильная и третья нейросети посмотрели фото: {made}. Осталось: {left_rated + left_top}." if third else \
            f"Сильная нейросеть посмотрела фото: {made}. Осталось: {left_rated + left_top}."
    elif act == "phone-vec":
        set_status("Нейросеть смотрит новые фото…")
        began = time.time()
        made, left_rated, left_rest = phone_vector_index(app)
        store.put("phone_vec", {"rated": left_rated, "rest": left_rest, "ts": time.time(),
                                "speed": round((time.time() - began) / made, 2) if made >= 20 else 0})
        message = f"Нейросеть посмотрела фото: {made}. Осталось: {left_rated + left_rest}."
    elif act == "diag":
        set_status("Проверяю данные и визуальные признаки…")
        message = "Проверка данных готова: отчёт под строкой «👁».\n" + data_diagnosis(app)
    elif act == "vision":
        vision_index(app)
        message = "Визуальный индекс MobileCLIP-S2 готов."
    elif act == "save-best":
        set_status("Выбираю и копирую лучшие фото…")
        result = save_best(app, args.scope or "folder",
                           max(1, min(int(args.count or 50), 500)), args.threshold)
        message = result["msg"]
        if result["failed"]:
            message += " Не скопировано: " + "; ".join(result["failed"][:3])
    elif act == "take":
        model = load_model(store)
        message = (take_best(app, model, max(1, min(int(args.count or 100), 500))) if model else
                   "Модели ещё нет: сначала оцените фото и обучите её.")
    elif act == "pick":
        old = store.get("last_pick")
        pick(app, args.threshold, 20, 100, True)
        new = store.get("last_pick")
        number = len(store.get("last_pick_items", []))
        message = (f"Отобрано {number} фото в review/{Path(new).name}"
                   if new != old else "Новых подходящих фото нет.")
    elif act == "report":
        report(app, open_it=False)
        message = "Графики обновлены: нажмите «Открыть графики»."
    model = load_model(store)
    if model and act in ("train", "train-quick", "self", "scores"):
        app.focus = ""                # прогнозы нужны для всей базы
        refresh_tag_adjust(store, app=app)     # теги в прогнозе — только если они прошли проверку
        # Быстрое дообучение считает только неоценённые кадры (из них строится очередь):
        # ваши оценённые фото модель при показе всё равно считает сама.
        score_all(app, model, "Прогнозы", include_rated=(act != "train-quick"))
        if act == "scores":
            message = "Прогнозы готовы."
    return message


# ───────────────────────────── Просмотр по режимам ──────────────────────
def path_bounds(prefix):
    """Диапазон строк пути внутри папки; '0' идёт в ASCII сразу после '/'.

    Диапазон вместо LIKE: символы % и _ в именах папок не ломают поиск.
    """
    return prefix, prefix[:-1] + "0"


SPECIAL_FOLDER_NAMES = {"liked", "disliked", "unpleasure", "review", BEST_DIR_NAME.casefold()}


def is_special_folder(relative):
    """Папка меток/результатов или служебная «_…» (в любой точке пути)."""
    return any(part.casefold() in SPECIAL_FOLDER_NAMES or part.startswith("_")
               for part in Path(relative).parts)


def excluded_prefixes(app):
    """Папки, которые не являются «галереей»: результаты, отборы, метки."""
    out = []
    for name in ("best_dir", "review", "public_liked", "public_disliked", "liked", "disliked"):
        folder = getattr(app, name, None)
        if folder:
            out.append(str(folder).rstrip("/") + "/")
    out.append(str(app.source / SWEEP_DIR) + "/")
    return out


def _photos_where(app):
    lo, hi = path_bounds(str(app.source / app.focus).rstrip("/") + "/")
    # «ver>0» включает индекс photos_ready: счётчик галереи стоит на каждой странице, а полный проход ей не нужен
    sql = "FROM photos WHERE feats IS NOT NULL AND ver>0 AND ver=? AND path>=? AND path<?"
    params = [FEATURE_VERSION, lo, hi]
    for prefix in excluded_prefixes(app):
        elo, ehi = path_bounds(prefix)
        sql += " AND NOT (path>=? AND path<?)"
        params += [elo, ehi]
    return sql, params


def _ratings_where(app, mode):
    liked = mode == "v_liked"
    sql = "FROM ratings WHERE score>=?" if liked else "FROM ratings WHERE score<=?"
    params = [STRONG_PLUS if liked else STRONG_MINUS]
    if app.focus:                          # оригиналы выбранной папки ↔ оценки по отпечатку
        lo, hi = path_bounds(str(app.source / app.focus).rstrip("/") + "/")
        sql += " AND dhash IN (SELECT dhash FROM photos WHERE path>=? AND path<?)"
        params += [lo, hi]
    return sql, params


def focus_is_special(app):
    """Выбрана папка меток/служебная («Liked», «_CURATED_BEST»…): её фото не в индексе галереи."""
    return bool(app.focus) and is_special_folder(app.focus)


def fs_listing(app, folder, ttl=30.0):
    """Файлы папки прямо с диска (для папок, которые намеренно не индексируются)."""
    cache = app.__dict__.setdefault("_fs_cache", {})
    hit = cache.get(folder)
    if hit and time.time() - hit[0] < ttl:
        return hit[1]
    rows, stack = [], [app.source / folder]
    while stack and len(rows) < 100_000:
        current = stack.pop()
        try:
            with os.scandir(current) as entries:
                for entry in entries:
                    if entry.name.startswith("."):
                        continue
                    if entry.is_dir(follow_symlinks=False):
                        stack.append(entry.path)
                    elif os.path.splitext(entry.name)[1].lower() in EXTENSIONS:
                        st = entry.stat()
                        rows.append((entry.path, st.st_size, int(st.st_mtime)))
        except OSError:
            continue
    rows.sort()
    cache[folder] = (time.time(), rows)
    return rows


def fs_rows(app, folder, pos, limit=12):
    """Страница фото служебной папки: признаки считаются на лету (по 12 штук)."""
    db, items = app.store.db, []
    for path, size, mtime in fs_listing(app, folder)[pos:pos + limit]:
        _item, result, error = safe_extract((path, size, mtime))
        if not result:
            continue                       # не открылось: пропускаем, показ не встаёт
        feats, hsh, w, h = result
        blob = pack(feats)
        row = db.execute("SELECT score FROM ratings WHERE dhash=? AND feats=? "
                         "ORDER BY ts DESC LIMIT 1", (hsh, blob)).fetchone()
        items.append({"path": path, "key": file_key(size, mtime, path), "blob": blob,
                      "dhash": int(hsh, 16) if hsh else 0, "w": w, "h": h,
                      "score": 5.0, "doubt": 0.0, "rated": row[0] if row else None})
    return items


def browse_total(app, mode):
    if mode == "v_all" and focus_is_special(app):
        return len(fs_listing(app, app.focus))
    db = app.store.db
    sql, params = (_photos_where(app) if mode == "v_all" else _ratings_where(app, mode))
    return db.execute("SELECT COUNT(*) " + sql, params).fetchone()[0]


def browse_rows(app, mode, pos, limit=60):
    """Страница фото для режимов «Все», «Понравившиеся», «Отклонённые»."""
    db = app.store.db
    items = []
    if mode == "v_all" and focus_is_special(app):
        return fs_rows(app, app.focus, pos, min(limit, 12))
    if mode == "v_all":
        sql, params = _photos_where(app)
        for path, size, mtime, blob, hsh, w, h in db.execute(
                "SELECT path,size,mtime,feats,dhash,w,h " + sql +
                " ORDER BY path LIMIT ? OFFSET ?", params + [limit, pos]).fetchall():
            row = db.execute(
                "SELECT score FROM ratings WHERE dhash=? AND feats=? ORDER BY ts DESC LIMIT 1",
                (hsh, blob)).fetchone()
            items.append({"path": path, "key": file_key(size, mtime, path), "blob": blob,
                          "dhash": int(hsh, 16) if hsh else 0, "w": w, "h": h,
                          "score": 5.0, "doubt": 0.0, "rated": row[0] if row else None})
        return items
    sql, params = _ratings_where(app, mode)
    for fkey, hsh, path, score, blob in db.execute(
            "SELECT fkey,dhash,path,score,feats " + sql +
            " ORDER BY ts DESC, fkey LIMIT ? OFFSET ?", params + [limit, pos]).fetchall():
        items.append({"path": path or "", "key": fkey, "blob": blob,
                      "dhash": int(hsh, 16) if hsh else 0, "w": 0, "h": 0,
                      "score": 5.0, "doubt": 0.0, "rated": score})
    return items


# ───────────────────────────── Веб-панель ───────────────────────────────
PANEL = """<!doctype html><html lang="ru"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<meta name="theme-color" content="#1a1917"><title>NEIRO: отбор фото по вкусу</title><style>
:root{color-scheme:dark;--bg:#1a1917;--card:#24221f;--up:#312e2a;--line:#3f3b35;--ink:#f4efe6;--mute:#b3aa9c;--lamp:#f0a63a;--dark:#231a0c;--leaf:#8fbf7f;--moss:#2f4a35;--rose:#5a2a26}
*{box-sizing:border-box}html{-webkit-text-size-adjust:100%}
body{margin:0;background:var(--bg);color:var(--ink);font:16px/1.45 system-ui,sans-serif;-webkit-tap-highlight-color:transparent}
main{max-width:600px;margin:auto;padding:14px 14px calc(96px + env(safe-area-inset-bottom))}
h1{font-size:15px;letter-spacing:.14em;margin:0;font-weight:700}h2{font-size:17px;line-height:1.3;margin:0 0 4px;font-weight:650}
p{margin:0 0 10px;color:var(--mute);font-size:14px}small{color:var(--mute);font-size:13px}
#top{display:flex;align-items:baseline;gap:10px;margin:2px 2px 14px}#top_state{color:var(--mute);font-size:13px;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
button{min-height:46px;background:var(--up);color:var(--ink);border:1px solid var(--line);border-radius:12px;padding:10px 12px;font:600 15px/1.25 system-ui,sans-serif}
button:active{filter:brightness(1.18)}button:disabled{opacity:.45}
:focus-visible{outline:2px solid var(--lamp);outline-offset:2px}
button.on{background:var(--lamp);border-color:var(--lamp);color:var(--dark)}
button.main{width:100%;background:var(--lamp);border-color:var(--lamp);color:var(--dark);min-height:50px;font-size:16px}
.yes{background:var(--moss);border-color:#46684c}.no{background:var(--rose);border-color:#7d3d37}
.help{display:inline-block;margin-left:5px;color:var(--mute);font-size:13px;font-weight:400}
.row{display:grid;gap:8px;margin:8px 0;grid-template-columns:repeat(2,minmax(0,1fr))}.num{grid-template-columns:repeat(6,1fr)}.one{grid-template-columns:1fr}
.row label{font-size:14px;line-height:1.3;color:var(--mute);display:flex;flex-direction:column;justify-content:flex-end}
select,input[type=number],textarea,.sin{width:100%;min-height:46px;margin-top:3px;background:var(--up);color:var(--ink);border:1px solid var(--line);border-radius:12px;padding:10px 12px;font:16px/1.35 system-ui,sans-serif}
textarea{display:block;margin:0 0 8px;resize:vertical}input[type=checkbox]{width:20px;height:20px;min-height:0;margin:0;accent-color:var(--lamp);flex:none}input[type=range]{width:100%;accent-color:var(--lamp)}
.tick{display:flex;gap:10px;align-items:center;min-height:44px;font-size:15px}
.card{background:var(--card);border-radius:16px;padding:14px;margin:0 0 12px}.card>:last-child{margin-bottom:0}.card:has(>details:last-child){padding-bottom:4px}.card:has(>details:only-child){padding-top:4px}.pre:empty{display:none}
section[hidden]{display:none}
details>summary{display:flex;align-items:center;min-height:44px;color:var(--mute);font-size:14px;cursor:pointer;list-style:none}details>summary::-webkit-details-marker{display:none}
details>summary::after{content:"";margin-left:auto;width:8px;height:8px;border:solid var(--mute);border-width:0 2px 2px 0;transform:rotate(45deg) translate(-2px,-2px)}details[open]>summary::after{transform:rotate(-135deg) translate(-2px,-2px)}
.pre{white-space:pre-line;font-size:14px;color:#ded6c9;overflow-wrap:anywhere}
.lamp{width:100%;display:flex;align-items:center;gap:14px;text-align:left;padding:16px;border-radius:18px;margin:0 0 12px;background:var(--card);border-color:var(--card)}
.lamp span{flex:1;min-width:0}.lamp b{display:block;font-size:21px}.lamp small{display:block;font-weight:400;font-size:14px;line-height:1.35;margin-top:2px}
.lamp i{flex:none;width:58px;height:34px;border-radius:17px;background:var(--up);border:1px solid var(--line);position:relative}.lamp i::after{content:"";position:absolute;left:3px;top:3px;width:26px;height:26px;border-radius:50%;background:var(--mute);transition:transform .18s}
.lamp[aria-checked=true]{background:#3a2c14;border-color:#6b4d1b}.lamp[aria-checked=true] i{background:var(--lamp);border-color:var(--lamp)}.lamp[aria-checked=true] i::after{transform:translateX(24px);background:var(--dark)}.lamp[aria-checked=true] small{color:#e5d3b3}
.nums{display:flex;gap:10px;margin:0 0 8px}.nums div{flex:1;min-width:0}.nums dd{margin:0;font-size:27px;line-height:1.15;font-weight:650;font-variant-numeric:tabular-nums}.nums dt{color:var(--mute);font-size:13px;line-height:1.25}.nums div{display:flex;flex-direction:column-reverse;justify-content:flex-end}
#h_bar{background:var(--up);border-radius:4px;height:6px;margin:0 0 10px;overflow:hidden}#h_bar div{width:0;height:6px;background:var(--lamp)}
h3{font-size:14px;font-weight:600;color:var(--mute);margin:18px 2px 8px}.meter{background:var(--up);border-radius:4px;height:6px;margin:0 0 12px;overflow:hidden}.meter div{width:0;height:6px;background:var(--lamp)}
.fact{display:grid;grid-template-columns:20px 1fr;gap:10px;font-size:14px;line-height:1.4;margin:0 0 12px}.fact i{font-style:normal;color:var(--leaf);font-weight:700}.fact.warn i{color:var(--lamp)}.fact b{display:block;font-size:15px;font-weight:600}.fact span{color:#ded6c9}
.item.did{opacity:.6}.item.did::after{content:"✓";border:0;transform:translateY(-50%);width:auto;height:auto;right:14px;color:var(--leaf)}
.list{background:var(--card);border-radius:16px;overflow:hidden;margin:0 0 12px}
.item{display:block;width:100%;text-align:left;background:none;border:0;border-radius:0;padding:12px 38px 12px 14px;position:relative;min-height:60px}.item+.item{border-top:1px solid var(--line)}
.item b{display:block;font-size:16px;font-weight:600}.item small{display:block;font-weight:400;line-height:1.35}
.item::after{content:"";position:absolute;right:17px;top:50%;width:8px;height:8px;border:solid var(--mute);border-width:2px 2px 0 0;transform:translateY(-50%) rotate(45deg)}
#nav{position:fixed;left:0;right:0;bottom:0;z-index:20;background:var(--card);border-top:1px solid var(--line);padding:4px 4px calc(4px + env(safe-area-inset-bottom))}
#nav div{display:grid;grid-template-columns:repeat(6,1fr);max-width:600px;margin:auto}
#nav button{background:none;border:0;padding:6px 0 4px;min-height:52px;color:var(--mute);font-size:12px;font-weight:600;display:flex;flex-direction:column;align-items:center;gap:3px}
#nav svg{width:24px;height:24px;fill:none;stroke:currentColor;stroke-width:1.8;stroke-linecap:round;stroke-linejoin:round}#nav button[aria-current]{color:var(--lamp)}
#toast{position:fixed;left:12px;right:12px;bottom:calc(74px + env(safe-area-inset-bottom));z-index:80;max-width:576px;margin:auto;background:#f4efe6;color:#231f19;border-radius:12px;padding:12px 14px;font-size:15px;max-height:40vh;overflow:auto;box-shadow:0 6px 24px #0008}
#toast[hidden]{display:none}
#pic{width:100%;height:52vh;object-fit:contain;background:var(--card);border-radius:14px}#info{font-size:14px;margin:6px 2px}#nums button{padding:6px 0}
.threshold label{display:block;font-size:14px}.kpi{background:var(--up);border-radius:8px;padding:4px 8px;font-size:13px}
@media (prefers-reduced-motion:reduce){*{transition:none!important}}
.gridbox{display:none;position:fixed;inset:0;background:#1a1917;z-index:50;overflow:auto;padding:10px}
.gridbox .g{display:grid;grid-template-columns:repeat(3,1fr);gap:6px}
.gridbox .g div{position:relative;border:3px solid transparent;border-radius:10px;overflow:hidden;background:#24221f}
.gridbox .g div.on{border-color:#8fbf7f}.gridbox .g img{width:100%;height:30vh;object-fit:cover;border-radius:0;display:block}
#bgrid .g div.on::after{content:"✅"!important}#cgrid .g div.on::after{content:"✏️"!important}.gridbox .g div.on::after{content:"❤";position:absolute;right:6px;top:4px;font-size:22px}
.gridbox .bar{position:sticky;bottom:0;background:#1a1917;padding:8px 0;display:grid;grid-template-columns:1fr 1fr;gap:8px}
.tabs{display:flex;gap:6px;overflow:auto;padding:2px 0}.tabs button{padding:8px 12px;white-space:nowrap;font-size:13px}
#sgrid .g b{position:absolute;right:0;bottom:0;padding:8px 12px;font-size:24px;line-height:1;background:#1a1917aa;border-radius:12px 0 0 0;cursor:pointer}
#sgrid .g u{position:absolute;left:4px;top:4px;text-decoration:none;font-size:16px;background:#1a1917aa;border-radius:8px;padding:2px 5px}
.find{border-top:1px solid var(--line);padding:12px 0;overflow-wrap:anywhere}.shots{display:grid;grid-template-columns:repeat(3,1fr);gap:4px;margin:8px 0}.shots:empty{display:none}.shots img{width:100%;aspect-ratio:3/4;object-fit:cover;border-radius:8px}
.st{display:grid;grid-template-columns:44px minmax(0,1fr);border-top:1px solid var(--line)}.st:first-child{border-top:0}.st>label{display:flex;justify-content:center;padding-top:14px}.st>label input{width:24px;height:24px}
.st summary{display:block;position:relative;padding:12px 24px 12px 0;color:var(--ink)}.st summary::after{position:absolute;right:6px;top:20px}.st summary b{font-size:16px;overflow-wrap:anywhere}.st.off summary b{color:var(--mute)}
.st dl{display:grid;grid-template-columns:repeat(4,1fr);gap:4px;margin:6px 0}.st dl div{display:flex;flex-direction:column-reverse;justify-content:flex-end}.st dd{margin:0;font-size:18px;line-height:1.2;font-weight:650;font-variant-numeric:tabular-nums}.st dd.now{color:var(--lamp)}.st dt{color:var(--mute);font-size:12px}
.say{margin:0;color:#ded6c9;font-size:14px;line-height:1.35}.say[data-mark=good]{color:var(--leaf)}.say[data-mark=weak],.say[data-mark=dry],.say[data-mark=new]{color:var(--lamp)}.say[data-mark=bad]{color:#e59a8f}
.lnk{display:grid;grid-template-columns:20px minmax(0,1fr) 44px;gap:10px;align-items:center;padding:4px 0}.lnk span{overflow-wrap:anywhere;font-size:14px}.lnk small{display:block}.lnk button{min-height:44px;padding:0;background:none;border:0;color:var(--mute)}.st .tabs{flex-wrap:wrap;overflow:visible;margin:4px 0 10px}#st_tips p{color:#ded6c9}
.tabs:empty{display:none}.tabs button.sel{background:#2f4a35}
#wgrid.alone #w_refs{display:none}#wgrid.alone #w_now{height:60vh;height:max(38vh,calc(100dvh - 322px))}#wgrid.alone #w_info{min-height:4.5em;line-height:1.5}#grid .g div.mid{border-color:#f0a63a}#grid .g div.mid::after{content:"👌";position:absolute;right:6px;top:4px;font-size:22px}
#wgrid.over img,#wgrid.over #w_refs,#wgrid.over [data-w]{display:none}#wgrid.over #w_info{font-size:18px;line-height:1.5;color:#f4efe6!important;margin:24px 8px!important}#w_now{width:100%;height:42vh;object-fit:contain}#w_refs{display:grid;grid-template-columns:1fr 1fr;gap:6px;margin:6px 0}
#w_refs div{position:relative}#w_refs img{width:100%;height:22vh;object-fit:contain}#w_refs i{position:absolute;left:4px;top:4px;background:#1a1917cc;border-radius:8px;padding:2px 6px;font-style:normal;font-size:13px}
#k_cells div:not(.on){opacity:.45}#kgrid .g div.on::after{content:"🗑"!important}
#f_cells{grid-template-columns:1fr 1fr}#f_cells p{display:grid;grid-auto-flow:column;grid-auto-columns:1fr;margin:0}#f_cells p b{text-align:center;padding:9px 0;font-size:20px;opacity:.4;cursor:pointer}
#f_cells>div.gone{opacity:.35;transition:opacity .4s}
#f_sieve label,#b_sieve label{display:inline-block;font-size:14px;margin:6px 14px 4px 2px}#f_sieve .love,#b_sieve .love{padding:6px 10px;font-size:13px;margin:4px 6px 4px 0}
.gridbox .g small{display:flex;flex-wrap:wrap;gap:4px;padding:4px 3px;font-size:12px;color:#b3aa9c;white-space:nowrap}.gridbox .g small u{text-decoration:none;background:#312e2a;border-radius:7px;padding:4px 7px;overflow:hidden;text-overflow:ellipsis;max-width:100%;box-sizing:border-box}.gridbox .g small u.from{flex:0 0 100%;background:none;padding:2px 4px}#b_cells small u:nth-child(n+3){display:none}#b_cells div i{top:5px;bottom:auto}.gridbox .g small u.love{color:#e9a79b}
#f_cells p b.me{opacity:1;background:#2f4a35;border-radius:8px}#f_cells div i{top:5px;bottom:auto}
#zoom{display:none;position:fixed;inset:0;background:#000e;z-index:60}#zoom img{width:100%;height:100%;object-fit:contain}
#sgrid .g u.got{top:36px;font-size:13px;background:#2f4a35;color:#fff}#sgrid .g div[data-state=have]{opacity:.65}#sgrid .g div.on::after{content:none!important}
.sin{width:100%;background:#312e2a;color:#f4efe6;border:1px solid #3f3b35;border-radius:12px;padding:12px;font-size:15px}
.gridbox .g div i{position:absolute;left:5px;bottom:5px;font:600 12px system-ui;background:#1a1917cc;padding:2px 6px;border-radius:8px}
</style><main>
<header id="top"><h1>NEIRO</h1><div id="top_state">загрузка…</div></header>
<section id="tab_home">
<button id="p_btn" class="lamp" role="switch" aria-checked="false"><span><b>Автопилот</b><small id="p_sub">загрузка…</small></span><i></i></button>
<div class="card" id="h_now" style="display:none">
<dl class="nums"><div><dt>фото в минуту</dt><dd id="h_rate">0</dd></div><div><dt>за сегодня</dt><dd id="h_day">0</dd></div><div><dt>из них 8–10</dt><dd id="h_good">0</dd></div></dl>
<div id="h_bar"><div></div></div><div id="h_line" class="pre"></div>
<details id="h_why"><summary>Подробности и что мешает скорости</summary><div id="h_now_t" class="pre"></div></details>
<details id="h_past"><summary>Прошлые сборы</summary><div class="pre"></div></details></div>
<div class="card" id="x_card" style="display:none"><h2 id="x_title"></h2><p id="x_text"></p><button id="x_go" class="main"></button></div>
<div class="card"><dl class="nums" style="margin:0"><div><dt>угадывает ваш вкус</dt><dd id="x_guess">—</dd></div><div><dt>ваших оценок сегодня</dt><dd id="x_today">0</dd></div></dl>
<div id="x_learned" class="pre" style="margin-top:8px"></div></div>
<div class="card"><h2>Ночная учёба</h2>
<label class="tick"><input type="checkbox" id="s_night"> Каждую ночь сама, пока телефон свободен</label>
<div id="n_text" class="pre"></div>
<details><summary>Запустить сейчас</summary><div class="row"><button id="n_btn">Начать учёбу</button>
<select id="n_hour" aria-label="До какого часа"><option value="0">проверка, 20 минут</option><option value="5">до 5:00</option><option value="6">до 6:00</option><option value="7" selected>до 7:00</option><option value="8">до 8:00</option><option value="9">до 9:00</option><option value="10">до 10:00</option></select></div></details></div>
<div id="procs" class="pre" style="margin:0 2px 4px"></div><div id="job" class="pre" style="margin:0 2px"></div>
</section>
<section id="tab_train" hidden>
<div class="card" id="g_first"><h2 id="g_title">Смотрю, что уже есть…</h2><p id="g_text"></p><button id="g_go" class="main" hidden></button>
<small id="g_mark" style="display:block;margin-top:10px"></small></div>
<div class="card" id="g_goal" hidden><h2>До 95%</h2><div id="g_meters"></div><div id="g_days" hidden><small>Прибавка по дням, «Все фото подряд»</small><div style="margin:4px 0 12px"></div></div><p id="g_about" style="margin:0"></p></div>
<div id="g_need" hidden><h3>Нужно от вас</h3><div class="list" id="g_must"></div></div>
<div id="g_self" hidden><h3>Делает сама</h3><div class="card" id="g_auto"></div></div>
<div id="g_know" hidden><h3>Что уже есть</h3><div class="card"><dl class="nums"><div><dd id="g_guess">—</dd><dt>угадывает из двух</dt></div><div><dd id="g_ten">—</dd><dt>верных в топ-10</dt></div><div><dd id="g_today">—</dd><dt>оценок сегодня</dt></div></dl><p id="g_level"></p><div id="g_have"></div></div></div>
<details id="g_plan" hidden><summary>Отдельные упражнения</summary><p>Всё это уже есть в подходах. Здесь то же самое по частям.</p><div class="list" id="g_steps"></div></details>
</section>
<section id="tab_rate" hidden>
<div class="card"><h2>Супер-обучение</h2><p>40 фото, которые сейчас учат модель сильнее всего. Потом она учится сама.</p><button id="g_super" class="main">Начать подход</button></div>
<div class="list">
<button id="l_open" class="item"><b>Урок</b><small>30 лучших по мнению модели и 10 незнакомых: сколько она угадает</small></button>
<button id="live_open" class="item"><b>Качается сейчас</b><small>Самые свежие сверху, можно сразу исправлять</small></button>
<button id="t_open" class="item"><b>Топ-48</b><small>Лучшее из неоценённого: оценить и сохранить</small></button>
<button id="f_open" class="item"><b>Новые фото</b><small>Всё скачанное, с отбором по баллам и тегам</small></button>
<button id="u_open" class="item"><b>Спорные</b><small>Где модель сомневается: такие ответы учат больше всего</small></button>
<button id="low_open" class="item"><b>Пропущенный топ</b><small>Поискать хорошее среди 1–5 баллов</small></button>
<button id="w_open" class="item"><b>Сравнение</b><small>Новое фото рядом с вашим лайком и дизлайком</small></button>
</div><div class="list">
<button id="c_open" class="item"><b>Перепроверить мои оценки</b><small>Случайные нажатия сбивают модель сильнее всего</small></button>
<button id="y_open" class="item"><b>Проверить себя</b><small>40 ваших фото ещё раз: выше этого числа модель не поднимется</small></button>
</div></section>
<section id="tab_photos" hidden>
<div class="card"><h2>Лучшие фото</h2><p>Нажали на фото, и оно сохранилось.</p><button id="best_pick" class="main">Выбрать и скачать</button></div>
<div class="card"><h2>Отобрать в папку</h2><p>Модель сама возьмёт лучшие новые. Автопилот делает это раз в день.</p>
<div class="row"><label>Сколько штук<input id="s_take" type="number" min="1" max="500"></label><button id="take_go" style="align-self:end">Отобрать</button></div>
<label class="tick"><input type="checkbox" id="s_sure"> Только самые верные, пусть и меньше</label></div>
<div class="list">
<button id="auto_open" class="item"><b>Папка автопилота</b><small>Посмотреть отобранное и поправить</small></button>
<button id="d_open" class="item"><b>Скачанные</b><small>То, что вы сохранили сами</small></button>
<button id="m_open" class="item"><b>Мои оценки</b><small>Найти и изменить любую</small></button>
<button id="k_open" class="item"><b>Уборка папки</b><small>Папка автопилота, NEIRO_Best и любая другая</small></button>
</div></section>
<section id="tab_sites" hidden>
<div class="card"><h2>Мои сайты</h2><p id="st_head"></p>
<textarea class="sin" id="st_new" rows="2" placeholder="https://сайт/ или https://сайт/tag/название, можно несколько"></textarea>
<button id="st_add" style="width:100%">Добавить</button>
<div class="row"><button id="s_go" class="on">Качать отмеченные</button><button id="s_stop">Остановить</button></div>
<div id="st_msg" class="pre" role="status"></div><button id="st_undo" style="width:100%;margin-top:8px" hidden>Вернуть как было</button></div>
<div id="st_tip" class="card" hidden><h2>Советую</h2><div id="st_tips"></div><button id="st_plan" style="width:100%">Сделать как советую</button></div>
<div id="st_card" class="card" hidden><div id="st_rows"></div>
<small>Топ: ваши 🔥 и 👍 и неоценённые, которым модель даёт 8/10 и выше. Удачных: сколько из 100 понравилось вам, а неоценённые модель ставит в лучшие 10%. В минуту: сколько новых фото даёт сайт, когда с него качаю.</small></div>
<div class="card"><h2>Как идёт сбор</h2><div id="smart_text" class="pre"></div><div id="h_state" class="pre"></div></div>
<div class="list"><button id="v_open" class="item"><b>Смотреть сайты и лайкать</b><small>Понравилось: фото сразу скачается</small></button>
<button id="st_check" class="item"><b>Проверить и посчитать все сайты</b><small>Можно ли с них качать и сколько там ещё нового</small></button>
<button id="find_open" class="item"><b>Найти новые сайты</b><small>Ищет только по этой кнопке</small></button></div>
<div id="find_box" class="card" style="display:none"><h2>Новые сайты</h2><p id="find_head"></p>
<label>Любые теги через запятую. Пусто: ищу сама по вашему вкусу<input class="sin" id="find_q" type="search" enterkeyhint="search" maxlength="400" placeholder="red dress, чулки, latex…"></label>
<div id="find_tags" class="tabs"></div>
<div class="row"><button id="find_go" class="on">Искать</button><button id="find_stop">Остановить</button></div>
<div id="find_msg" class="pre"></div>
<div id="find_web" hidden><div class="row"><button id="find_weba">Найти ещё в браузере</button><button id="find_paste">Вставить и проверить</button></div>
<small>Ещё больше сайтов: первая кнопка откроет поисковик с этим запросом. Выделите там всё, скопируйте, вернитесь и нажмите вторую: зайду на каждый сайт подряд и поищу там то же самое.</small></div>
<div id="find_rows"></div>
<div id="find_given"></div>
<details id="find_why" hidden><summary></summary><div></div></details>
<div id="find_dead" hidden><button id="find_again" style="width:100%">Проверить неоткрывшиеся ещё раз</button>
<small>Сайт открывается только через VPN? Включите VPN на телефоне и нажмите эту кнопку: программа пойдёт через него сама. Чтобы качать с такого сайта, VPN тоже должен быть включён.</small></div>
<details id="find_opts"><summary>Сколько искать</summary>
<div class="row"><label>Искать, пока не найду хороших сайтов<input class="sin" id="find_goal" type="number" min="1" max="50"></label></div></details>
<details id="find_more"><summary>Вставить свои сайты или список</summary>
<p>Каталог, «топ сайтов» или просто понравившийся сайт: проверю его и всё, на что он ссылается.</p>
<textarea class="sin" id="find_from" rows="2" placeholder="https://…"></textarea>
<small>Можно сразу несколько, по одному в строке.</small></details>
<details id="find_keybox"><summary>Поисковик без копирования</summary>
<p>Google и другие не пускают программы на страницу поиска, но у поисковика Brave есть официальный доступ по ключу. С ключом сайты по запросу находятся сами, до 60 за раз.</p>
<small>Ключ берут на api-dashboard.search.brave.com. Там просят карту, условия и бесплатный объём смотрите на их странице. Ключ хранится только на телефоне.</small>
<input class="sin" id="find_key" type="password" autocomplete="off" placeholder="Ключ"><button id="find_keyok">Сохранить ключ</button></details></div>
<div class="card"><details><summary>Настройки поиска</summary>
<div class="row"><label>Скорость<select id="s_speed"><option value="polite">🐢 Вежливо</option><option value="fast">🚀 Быстро</option><option value="max">⚡ Максимум</option></select></label>
<label>Фото с каждой ссылки<input class="sin" id="s_count" type="number" min="1" max="50000"></label>
<label>Тегов за поиск<input class="sin" id="s_tags" type="number" min="1" max="60"></label>
<label>Пауза, когда новое кончилось, часов<input class="sin" id="s_hours" type="number" min="1" max="168"></label>
<label>Всего за поиск (0: без предела)<input class="sin" id="s_total" type="number" min="0" max="50000"></label>
<label>Скачивать с баллом от (0: всё)<input class="sin" id="s_gate" type="number" min="0" max="9"></label>
<label>Убирать с баллом ниже (0: ничего)<input class="sin" id="s_floor" type="number" min="0" max="7"></label></div>
<label class="tick"><input type="checkbox" id="s_bulk"> Брать понравившиеся съёмки целиком: быстрее. Если кадры в них часто слабые, сама начнёт смотреть каждый</label>
<button id="big_btn" data-act="big-install" style="width:100%;margin:6px 0">Установить сильную нейросеть (1,2 ГБ, займёт 0,3 ГБ)</button>
<button id="third_btn" data-act="third-install" style="width:100%;margin:6px 0">Установить третью нейросеть (0,37 ГБ, займёт 0,12 ГБ)</button>
<small>«Максимум» качает быстрее, но сайт может временно заблокировать ваш IP. Настройки сохраняются сами.</small></details></div>
<div class="card"><details><summary>Выбрать теги списком</summary>
<button id="h_find" style="width:100%">Найти теги по ссылкам</button>
<div id="h_tagbox" style="display:none;margin:6px 0">
<div class="row"><button id="h_tag_all">Все</button><button id="h_tag_none">Снять</button><button id="h_tag_top">Топ-20</button><button id="h_tag_taste">❤ По вкусу</button><button id="h_tag_mine">💖 Мои</button></div>
<small>Нажмите 🤍 рядом с тегом, чтобы добавить его в любимые: они запоминаются и в следующий раз выбираются кнопкой «💖 Мои».</small>
<div id="h_taglist" style="max-height:240px;overflow:auto;border:1px solid #3f3b35;border-radius:10px;padding:6px;font-size:14px"></div>
<div class="row"><button id="h_go_tags" class="yes">🌐 Собрать выбранные</button></div>
<small id="h_tag_n"></small></div></details></div>
<div id="tags_box" class="pre card"></div>
</section>
<section id="tab_more" hidden>
<div class="list"><button id="r_open" class="item"><b>Проверка</b><small>Всё ли готово и работает</small></button>
<button id="report" class="item"><b>Графики и лучшие находки</b><small>Отдельная страница, строится несколько секунд</small></button></div>
<div id="r_box" class="card" style="display:none"></div>
<div class="card" id="progress"><h2>Как растёт модель</h2><div id="kpi" style="display:flex;gap:6px;flex-wrap:wrap;margin:6px 0"></div>
<svg id="ch_acc" viewBox="0 0 300 90" width="100%" role="img" aria-label="Точность по обучениям"></svg><svg id="ch_day" viewBox="0 0 300 70" width="100%" role="img" aria-label="Оценок по дням"></svg>
<div id="train_box" class="pre"></div><div id="warn" class="pre"></div></div>
<div id="health_box" class="pre card"></div>
<div class="card"><button id="autotrain_btn" style="width:100%">Автообучение…</button>
<details><summary>Векторы из Colab</summary><div class="row one"><button data-act="colab-pack">Собрать архив для Colab</button><button data-act="emb-import">Подключить файл из Colab</button></div></details></div>
<div class="card"><details id="old"><summary>Ручные инструменты</summary>
<select id="focus" aria-label="Папка"></select><div id="source_label" class="pre" style="margin:6px 2px"></div>
<div class="row one"><button id="grid_btn">Быстрая сетка: тап по тем, что нравятся</button></div>
<div class="row"><button id="teach">Оценивать по одному</button><button id="best_mode">Лучшие по одному</button>
<button id="v_all">Все фото</button><button id="v_liked">Понравившиеся</button><button id="v_disliked">Отклонённые</button><button id="fix">Проверить спорные</button></div>
<img id="pic" alt="Фото для оценки" style="display:none"><div id="info"></div>
<div class="row"><button id="dislike_btn" class="no" data-s="1">👎 Дизлайк (1)</button><button id="like_btn" class="yes" data-s="9">❤️ Лайк (9)</button></div>
<div class="row num" id="nums"></div>
<div class="row"><button id="prev_btn">Назад</button><button id="next_btn">Дальше</button><button data-s="skip">Пропустить</button><button id="undo">Отменить</button></div>
<div class="row one"><button id="grab_btn" class="yes">Скачать это фото</button></div>
<div class="threshold"><label for="min_score">Порог для «Лучших по одному» и поиска по лайкам: <output id="min_score_value">8.0</output></label>
<input id="min_score" type="range" min="0" max="10" step="0.5" value="8">
<label class="tick"><input type="checkbox" id="best_auto" checked> Без порога: просто лучшие из оставшихся</label>
<label>Жёсткий отбор<select id="best_top"><option value="0">весь рейтинг</option><option value="1">топ 1%</option><option value="2">топ 2%</option><option value="5">топ 5%</option><option value="10">топ 10%</option></select></label>
<select id="best_scope" aria-label="Откуда лучшие"><option value="folder">Лучшие: из выбранной папки</option><option value="gallery">Лучшие: из всей галереи</option></select></div>
<h2 style="margin-top:16px">Учить на папках</h2>
<select id="train_from" aria-label="Папка для обучения"></select>
<div class="row"><input id="train_number" type="number" min="1" step="1" placeholder="Номер папки"><button id="select_number">Выбрать номер</button>
<button id="as_like">Эта папка: лайки</button><button id="as_dislike">Эта папка: дизлайки</button><button id="liked_search">Искать по моим лайкам</button><button data-act="import">Учить на Liked и Disliked</button></div>
<h2 style="margin-top:16px">Запустить вручную</h2><p>Всё это автопилот делает сам.</p>
<div class="row"><button data-act="scan">Найти новые фото</button><button data-act="train">Обучить</button><button data-act="self">Самообучение</button><button data-act="diag">Проверить данные</button>
<button data-act="vision">Визуальный индекс</button><button data-act="new-round">Новый круг</button></div>
<div id="stats" class="pre"></div><div id="vision_box" class="pre"></div></details></div>
</section>
<div id="grid" class="gridbox"><div id="grid_info" style="color:#b3aa9c;margin:4px 2px"></div><div class="g" id="grid_cells"></div>
<div class="bar"><button id="grid_undo">↩ Отменить пачку</button><button id="grid_close">✖ Закрыть</button>
<button id="grid_ok" class="yes" style="grid-column:1/3">✔ Готово: не отмеченные = 👎 · следующая пачка</button></div></div>
<div id="bgrid" class="gridbox"><div id="b_sieve"></div><div id="b_info" style="color:#b3aa9c;margin:4px 2px"></div><div class="g" id="b_cells"></div>
<div class="bar"><label style="grid-column:1/3;font-size:13px"><input type="checkbox" id="b_bad"> Нескачанные = 👎 (вкус учится быстрее)</label>
<button id="b_all">⬇ Скачать все</button><button id="b_close">✖ Закрыть</button>
<button id="b_ok" class="yes" style="grid-column:1/3">Дальше</button></div></div>
<div id="kgrid" class="gridbox"><div class="row" style="grid-template-columns:6fr 5fr"><select id="k_folder" class="sin"></select>
<select id="k_kind" class="sin"><option value="junk">Мусор</option><option value="weak">Всё ниже порога</option><option value="top">Всё, что не топ</option></select></div>
<div id="k_info" style="color:#b3aa9c;margin:4px 2px"></div><div class="g" id="k_cells"></div>
<div class="bar"><button id="k_go" class="yes" style="grid-column:1/3">🧹 Убрать отмеченные</button><button id="k_all" style="grid-column:1/3" hidden></button><button id="k_undo">↩ Вернуть последнее</button><button id="k_close">✖ Закрыть</button></div></div>
<div id="fgrid" class="gridbox"><div id="f_bands" style="display:none;gap:6px;overflow:auto;margin:2px 0 6px;font-size:14px"></div><div id="f_sieve"></div><div id="f_tune" class="row" style="display:none;align-items:center;gap:8px;color:#b3aa9c;margin:6px 2px"><span id="f_strict_t"></span><input id="f_strict" type="range" min="0" max="95" step="5" style="flex:1"><label><input id="f_variety" type="checkbox"> без похожих</label></div><button id="f_sure" style="display:none;width:100%"></button><div id="f_info" style="color:#b3aa9c;margin:4px 2px"></div><div class="g" id="f_cells"></div>
<div class="bar"><button id="f_more" class="yes" style="grid-column:1/3;display:none"></button><button id="f_save" class="yes" style="grid-column:1/3;display:none">💾 Сохранить топ в папку (кроме 👎)</button><button id="f_rest" class="yes" style="grid-column:1/3;display:none">👍 Остальные на экране хорошие</button><select id="f_kind" class="sin"><option value="top">🏆 Топ-48</option><option value="doubt">🎯 Спорные: учат сильнее всего</option><option value="live">📥 Качается сейчас</option><option value="">🆕 Новые удачные</option><option value="low">🔍 Пропущенный топ: 1–5 баллов</option><option value="picked">🏆 Последний отбор</option><option value="auto">📁 Папка автопилота</option><option value="topdir">📁 Папка «Топ»</option><option value="swept">🗑 Отсев: что убрал сам</option><option value="mine">✏️ Мои оценки: исправить</option></select><button id="f_close">✖ Закрыть</button></div></div>
<div id="dgrid" class="gridbox"><div id="d_info" style="color:#b3aa9c;margin:4px 2px"></div><div class="g" id="d_cells"></div>
<div class="bar"><button id="d_close" style="grid-column:1/3">✖ Закрыть</button></div></div>
<div id="wgrid" class="gridbox"><div class="meter" id="w_bar" style="margin:2px 2px 8px" hidden><div></div></div><div id="w_info" style="color:#b3aa9c;margin:4px 2px"></div>
<img id="w_now" alt="Новое фото"><div id="w_refs"><div><img id="w_like" alt="Ваш лайк"><i id="w_likes"></i></div><div><img id="w_bad" alt="Ваш дизлайк"><i id="w_bads"></i></div></div>
<div class="bar"><button data-w="wow" class="yes">🔥 Лучше лайка</button><button data-w="like" class="yes">👍 Как лайк</button>
<button data-w="mid">👌 Между ними</button><button data-w="bad">👎 Как дизлайк</button>
<button data-w="skip">⏭ Пропустить</button><button data-w="undo" id="w_undo">↩ Отменить</button>
<button id="w_more" class="yes" style="grid-column:1/3" hidden>Ещё подход</button><button id="w_close" style="grid-column:1/3">✖ Закрыть</button></div></div>
<div id="zoom"><img alt=""></div>
<div id="cgrid" class="gridbox"><div id="c_info" style="color:#b3aa9c;margin:4px 2px"></div><div class="g" id="c_cells"></div>
<div class="bar"><button id="c_close">✖ Закрыть</button><button id="c_next" class="yes">Остальное верно ➡</button></div></div>
<div id="sgrid" class="gridbox"><div id="v_find" class="tabs" style="display:none"><button id="v_fadd" class="yes">Добавить сайт</button><button id="v_fno">Не надо</button><button id="v_fnext">Следующий</button></div><div id="v_fav" class="tabs"></div><div id="v_tabs" class="tabs"></div><div id="v_info" style="color:#b3aa9c;margin:4px 2px"></div>
<div id="v_tags" class="tabs"></div><div class="g" id="v_cells"></div>
<div class="bar"><button id="v_back">⬅ Назад</button><button id="v_close">✖ Закрыть</button>
<button id="v_next" class="yes" style="grid-column:1/3">Следующая страница ➡</button></div></div>
<nav id="nav" aria-label="Разделы"><div>
<button id="nav_home" aria-current="page"><svg viewBox="0 0 24 24"><path d="M4 11l8-7 8 7v8a1 1 0 0 1-1 1h-4v-6H9v6H5a1 1 0 0 1-1-1z"/></svg>Главная</button>
<button id="nav_train"><svg viewBox="0 0 24 24"><path d="M4 18l5-6 4 3 7-9M15 6h5v5"/></svg>Обучение</button>
<button id="nav_rate"><svg viewBox="0 0 24 24"><path d="M12 20s-7.5-4.6-7.5-10A4.3 4.3 0 0 1 12 7.200a4.300 4.300 0 0 1 7.500 2.800c0 5.400-7.500 10-7.500 10z"/></svg>Оценки</button>
<button id="nav_photos"><svg viewBox="0 0 24 24"><rect x="4" y="5" width="16" height="14" rx="2"/><path d="M4 16l4.500-4.500 4 4 2.500-2.500 5 4.500M15 9.500h.01"/></svg>Фото</button>
<button id="nav_sites"><svg viewBox="0 0 24 24"><circle cx="12" cy="12" r="8"/><path d="M4 12h16M12 4c2.500 2.300 3.500 5 3.500 8s-1 5.700-3.500 8c-2.500-2.300-3.500-5-3.500-8s1-5.700 3.500-8z"/></svg>Сайты</button>
<button id="nav_more"><svg viewBox="0 0 24 24"><path d="M5 7h14M5 12h14M5 17h14"/></svg>Ещё</button></div></nav>
<div id="toast" role="status" hidden><div id="msg"></div></div>
</main><script>
const T=new URLSearchParams(location.search).get('t');
const $=id=>document.getElementById(id);
let mode='teach',cur=null,working=false,minScore=8,lastState='';
let requestQueue=Promise.resolve(),pendingRequests=0,statusBusy=false;
for(let i=0;i<=10;i++){const b=document.createElement('button');
b.textContent=i;b.dataset.s=i;$('nums').appendChild(b)}
// Plain-language help icons on every action button.
const helpText=b=>{
 if(b.id==='teach')return 'Обучать: показывает фото для твоих оценок. Используй регулярно — личные оценки улучшают модель.';
 if(b.id==='best_mode')return 'Лучшие фото: показывает кадры с самым высоким прогнозом обычной модели.';
 if(b.id==='liked_search')return 'Отдельный поиск: использует только выбранную папку лайков и твои дополнительные лайки. Старые дизлайки и оценки не участвуют. Обрабатывает галерею партиями до 300 новых фото за запуск.';
 if(mode==='liked'&&b.dataset.s!==undefined)return 'В режиме поиска по лайкам: оценка 6–10 добавит фото в положительный профиль. Оценка 0–5 лишь скроет фото из этой очереди и НЕ станет дизлайком для обучения.';
 if(b.id==='fix')return 'Проверить спорные: показывает кадры, в которых модель менее уверена. Твои оценки особенно полезны здесь.';
 if(b.id==='f_sure')return 'Показывает и откладывает только самую верхушку, где вам нравились 95% фото (или сколько получается у вас). Фото станет меньше, зато почти без промахов. Действует на топ, «Лучшие фото», «Отобрать лучшие» и автопилот. Режим проверяет себя по вашим оценкам: при промахах сужает отбор сам.';
 if(b.id==='v_all')return 'Все фото: просмотр всех фото выбранного источника с кнопками «Назад» и «Дальше». Можно ставить и менять оценки.';
 if(b.id==='v_liked')return 'Понравившиеся: фото с вашей оценкой 7.5 и выше.';
 if(b.id==='v_disliked')return 'Отклонённые: фото с вашей оценкой 3.5 и ниже.';
 if(b.id==='prev_btn')return 'Назад: предыдущее фото (в режимах просмотра).';
 if(b.id==='next_btn')return 'Дальше: следующее фото без оценки.';
 if(b.id==='undo')return 'Отменить: возвращает последнее действие в текущей сессии.';
 if(b.id==='select_number')return 'Выбрать номер: выбирает папку из списка по её номеру.';
 if(b.id==='as_like')return 'Эталон лайков: импортирует выбранную папку как понравившиеся фото и строит по ней визуальный профиль вкуса.';
 if(b.id==='as_dislike')return 'Дизлайки: импортирует выбранную папку как нежелательные примеры. Они помогают отличать подходящие фото от неподходящих.';
 if(b.dataset.act==='scan')return 'Найти новые фото и папки: быстро досканирует галерею (например, после парсера) и обновит список папок.';
 if(b.dataset.act==='import')return 'Учить на папках: импортирует настроенные папки лайков и дизлайков. Для старта используй выбранную папку Liked.';
 if(b.dataset.act==='diag')return 'Проверка данных: ищет противоречия в оценках и проверяет, здоровы ли визуальные признаки. Ничего не меняет, около минуты.';
 if(b.dataset.act==='vision')return 'Визуальный индекс: строит MobileCLIP-признаки для оценённых фото. Уже готовые векторы берутся из кэша.';
 if(b.dataset.act==='self')return 'Самообучение: осторожно улучшает модель по её уверенным прогнозам. Не заменяет твои оценки.';
 if(b.dataset.act==='train')return 'Обучить: переобучает персональную модель на сохранённых оценках. Для разделения классов нужны и лайки, и дизлайки.';
 if(b.dataset.s==='skip')return 'Пропустить: не ставит оценку и убирает фото из текущей очереди.';
 if(b.dataset.s!==undefined)return 'Оценка '+b.dataset.s+'/10: сообщает модели, насколько тебе нравится этот кадр. Крайние оценки сильнее влияют на обучение.';
 return 'Нажми, чтобы выполнить действие.';
};
document.querySelectorAll('#old button').forEach(b=>{   // остальные кнопки подписаны прямо на экране
 // У узких кнопок оценок 0–10 нет значка: касание по центру попадало в «ⓘ»
 // и вместо оценки открывало подсказку.
 if(b.closest('#nums'))return;
 const h=document.createElement('span');h.className='help';h.textContent='ⓘ';
 h.setAttribute('role','button');h.setAttribute('aria-label','Подсказка');
 h.addEventListener('click',e=>{e.stopPropagation();alert(helpText(b))});
 b.appendChild(h);
});
$('report').onclick=()=>{$('msg').textContent='Строю графики…';
 location.href='/report?t='+T+'&x='+Date.now()};
function fill(el,first,list,value,counts,preferred){const keep=value||el.value||preferred||'';el.textContent='';
 el.add(new Option(first,''));list.forEach((n,i)=>{
  const suffix=counts?' — '+(counts[n]??0)+' фото':'';
  const label=counts?(i+1)+'. '+n+suffix:'📁 '+n;
  el.add(new Option(label,n))});el.value=keep}
async function api(path,body){
 const c=new AbortController(),timer=setTimeout(()=>c.abort(),40000);
 try{const r=await fetch(path+'?t='+T,{method:'POST',body:JSON.stringify(body),signal:c.signal});
  if(!r.ok)throw 0;return await r.json()}
 finally{clearTimeout(timer)}}
function call(path,body){
 // Never discard a user's click just because another request is in flight.
 // Serialize state-changing requests to prevent rating/queue races.
 pendingRequests++;
 if(pendingRequests>1)$('msg').textContent='⌛ Запрос принят. В очереди: '+pendingRequests;
 const run=async()=>{
  $('msg').textContent=pendingRequests>1?'Выполняю следующий запрос…':'Секунду…';
  if(body&&body.mode)mode=body.mode;
  if(path==='/act'&&!detailsSeen()){body={...body,light:1};detailsOld=true}
  try{show(await api(path,body))}
  catch(e){$('msg').textContent='Ошибка связи/запроса. Повтори действие; подробности смотри в Termux.'}
 };
 const task=requestQueue.then(run,run);
 requestQueue=task.catch(()=>{});
 return task.finally(()=>{pendingRequests=Math.max(0,pendingRequests-1)});
}
// Подробности и фото для ручных инструментов видны на двух вкладках: остальным экранам их не ждать.
let detailsOld=true,detailsReady=false;
const detailsSeen=()=>!$('tab_more').hidden||!$('tab_sites').hidden;
function details(){if(!$('tab_train').hidden)trainerGo();if(!$('tab_sites').hidden)sitesGo();if(!detailsSeen()){detailsOld=true;return}detailsOld=false;call('/next',{mode,min_score:minScore})}
const put=(id,text)=>{const e=$(id);if(e.textContent!==text)e.textContent=text};
const TABS=['home','train','rate','photos','sites','more'];
function openTab(name){for(const t of TABS){$('tab_'+t).hidden=t!==name;t===name?$('nav_'+t).setAttribute('aria-current','page'):$('nav_'+t).removeAttribute('aria-current')}
 scrollTo(0,0);try{sessionStorage.setItem('neiro_tab',name)}catch(e){}
 if(detailsOld&&detailsReady)details();if(detailsReady&&name==='train')trainerGo();if(detailsReady&&name==='sites'){stOrder=[];sitesGo()}}
for(const t of TABS)$('nav_'+t).onclick=()=>openTab(t);
try{const t=sessionStorage.getItem('neiro_tab');if(TABS.includes(t))openTab(t)}catch(e){}
// Ответ на нажатие всплывает над меню на любом экране и уходит сам; касание убирает его сразу.
let toastTimer=0;
new MutationObserver(()=>{clearTimeout(toastTimer);const text=$('msg').textContent;$('toast').hidden=!text;
 if(text)toastTimer=setTimeout(()=>{$('toast').hidden=true},3000+text.length*60)}).observe($('msg'),{childList:true,characterData:true,subtree:true});
$('toast').onclick=()=>{$('toast').hidden=true};
function homeShow(d){
 if(d.smart){const on=d.smart.pilot;$('p_btn').setAttribute('aria-checked',on?'true':'false');
  put('p_sub',on?'Включён: ищет, качает, отбирает и учится':d.smart.on?'Ищет и учится, но не отбирает. Нажмите, чтобы включить целиком':'Выключен. Нажмите, и всё пойдёт само');
  if(!$('s_night').dataset.busy)$('s_night').checked=!!d.smart.settings.night;smartShow(d.smart)}
 const c=d.harvest&&d.harvest.card;
 if(c){$('h_now').style.display=c.text?'':'none';const [line,...rest]=c.text.split('\\n');put('h_line',line.replace(/ · \\d+ фото в минуту/,''));put('h_now_t',rest.join('\\n').trim());
  put('h_rate',c.nums.rate===null?'—':String(c.nums.rate));put('h_day',String(c.nums.day));put('h_good',c.nums.seen?String(c.nums.good):'—');
  $('h_bar').style.display=c.share===null?'none':'';$('h_bar').firstChild.style.width=Math.round(100*(c.share||0))+'%';
  $('h_why').style.display=rest.length?'':'none';$('h_past').style.display=c.past.length?'':'none';$('h_past').lastChild.textContent=c.past.join('\\n')}
 const h=d.home;
 if(h){$('x_card').style.display='';put('x_title',h.next.title);put('x_text',h.next.text);put('x_go',h.next.button);$('x_go').dataset.open=h.next.open;
  put('x_guess',h.guess?Math.round(h.guess*100)+'%':'—');put('x_today',String(h.today));put('x_learned',h.learned||'')}
 const rate=c&&c.nums.rate;
 put('top_state',d.night&&d.night.on?'идёт ночная учёба':d.harvest&&d.harvest.running?'качаю'+(rate?', '+rate+' в минуту':''):d.running?d.running:d.smart&&d.smart.on?'жду новых фото':'автопилот выключен')}
$('x_go').onclick=()=>$($('x_go').dataset.open).click();
$('s_night').onchange=async()=>{const box=$('s_night'),on=box.checked;box.dataset.busy=1;try{await api('/smart',{night:on?1:0})}catch(e){box.checked=!on;$('msg').textContent='Ошибка связи. Повторите.'}finally{delete box.dataset.busy}};
// «Тренер»: один главный шаг, за ним остальной план, потом что программа делает сама и что уже есть.
let trainerBusy=false;
function factRow(x){const d=document.createElement('div'),i=document.createElement('i'),t=document.createElement('span');d.className='fact'+(x.ok?'':' warn');i.textContent=x.ok?'✓':'!';
 if(x.title){const b=document.createElement('b');b.textContent=x.title;t.appendChild(b)}t.append(x.text);d.append(i,t);return d}
const pct=v=>(v*100).toFixed(1).replace('.',',');
function meterRow(m){const d=document.createElement('div'),p=document.createElement('p'),b=document.createElement('b'),i=document.createElement('small'),bar=document.createElement('div'),fill=document.createElement('div');
 const more=m.was===null?0:Math.round((m.value-m.was)*1000)/10;p.style.cssText='display:flex;gap:8px;align-items:baseline;margin:0 0 6px';
 p.append(m.name);b.textContent=pct(m.value)+'%';b.style.marginLeft='auto';i.textContent=m.was===null?'':'сегодня '+(more?(more>0?'+':'−')+String(Math.abs(more)).replace('.',','):'0');
 i.style.whiteSpace='nowrap';if(more>0)i.style.color='#7cc48d';p.append(i,b);bar.className='meter';fill.style.width=Math.max(4,Math.min(100,100*(m.value-.5)/.45))+'%';bar.append(fill);d.append(p,bar);return d}
function dayRow(x){const d=document.createElement('div'),cell=(t,w)=>{const c=document.createElement('span');c.textContent=t;c.style.cssText=w;d.append(c);return c};
 d.style.cssText='display:flex;gap:10px;padding:5px 0;border-top:1px solid var(--up)';cell(x.day,'width:70px');const m=cell(x.more,'width:52px;font-weight:600');if(x.more[0]==='+')m.style.color='#7cc48d';
 cell(x.rounds?'подходов '+x.rounds:'','flex:1;color:var(--mute)');cell(x.value?pct(x.value)+'%':'','');return d}
async function trainerGo(){if(trainerBusy||$('tab_train').hidden||document.hidden)return;trainerBusy=true;
 try{const r=await api('/trainer',{}),all=r.steps||[],u=r.super,first=u?null:all.find(x=>!x.done),must=all.filter(x=>x.must&&!x.done&&x!==first),rest=all.filter(x=>x!==first&&!must.includes(x));
  put('g_title',u?'Супер-обучение':first?first.title:'На сегодня план выполнен');put('g_text',u?u.text:first?first.text:'Дальше модель справится сама.');put('g_mark',u?u.mark:'');
  const go=$('g_go');go.hidden=!u&&!first;if(u||first)put('g_go',u?u.button:first.button);go.dataset.open=u?'g_super':first?first.open:'';
  $('g_goal').hidden=!u;if(u){put('g_about',u.about);$('g_meters').replaceChildren(...(u.meters||[]).map(meterRow));$('g_days').hidden=!(u.days||[]).length;$('g_days').lastChild.replaceChildren(...(u.days||[]).map(dayRow),...(u.whole?[dayRow({day:'всего',more:u.whole})]:[]));if(!superWarm){superWarm=superAsk=true;superSend()}}      // первые фото грузятся ещё до нажатия
  const item=x=>{const b=document.createElement('button'),t=document.createElement('b'),n=document.createElement('small');b.className='item'+(x.done?' did':'');t.textContent=x.title;
   n.textContent=(x.goal?'Сегодня '+x.did+' из '+x.goal+'. ':'')+x.text;b.append(t,n);b.onclick=()=>$(x.open).click();return b};
  $('g_must').replaceChildren(...must.map(item));$('g_need').hidden=!must.length;$('g_steps').replaceChildren(...rest.map(item));$('g_plan').hidden=!rest.length;
  $('g_auto').replaceChildren(...(r.auto||[]).map(factRow));$('g_self').hidden=!(r.auto||[]).length;$('g_have').replaceChildren(...(r.have||[]).map(factRow));$('g_know').hidden=false;
  put('g_guess',r.guess?Math.round(r.guess*100)+'%':'—');put('g_ten',r.top10?(r.top10*10).toFixed(1):'—');put('g_today',String(r.today));put('g_level',r.level||'')}
 catch(e){put('g_title','Нет связи с Termux');put('g_text','Пробую снова сама.')}finally{trainerBusy=false}}
$('g_go').onclick=()=>$($('g_go').dataset.open).click();
setInterval(()=>{if(![...document.querySelectorAll('.gridbox')].some(g=>g.style.display==='block'))trainerGo()},6000);
async function poll(){
 if(document.hidden||superOn){setTimeout(poll,4000);return}        // экран не смотрят или отвечают подряд: телефон не дёргаем
 if(!statusBusy){statusBusy=true;
  try{const d=await api('/status',{tags_rev:tagsRev});if(d.tags){renderTags(d.tags)}if(typeof d.tags_rev==='number')tagsRev=d.tags_rev;
   put('h_state',d.harvest&&d.harvest.text||'');homeShow(d);
   if(d.night){put('n_btn',d.night.on?'Остановить':'Начать учёбу');$('n_btn').className=d.night.on?'on':'';$('n_hour').disabled=d.night.on;put('n_text',d.night.text)}
   $('big_btn').style.display=d.big?'none':'';$('third_btn').style.display=d.third?'none':'';
   takeShow(d);
   put('procs',d.running?'Сейчас: '+d.running+(d.waiting&&d.waiting.length?'. Дальше: '+d.waiting.join(', '):''):'');
   if(d.job)put('job',(d.state||'Работаю')+': '+d.job);
   else if(working){put('job',(d.state=='Ошибка'?'⚠️ ':'')+d.done);if(!cur)details()}
   working=!!d.job
  }catch(e){put('top_state','нет связи с Termux, пробую снова…')}
  finally{statusBusy=false}
 }
 setTimeout(poll,1500)
}
let badInRow=0,d_focus_last;
function drawProgress(t){
 const ns='http://www.w3.org/2000/svg';
 const mk=(tag,at)=>{const e=document.createElementNS(ns,tag);for(const k in at)e.setAttribute(k,at[k]);return e};
 const full=(t.history||[]).filter(p=>!p.quick);
 const last=full.length?full[full.length-1]:(t.history&&t.history.length?t.history[t.history.length-1]:null);
 $('kpi').innerHTML='';
 for(const [k,v] of [['Оценок',t.total],['👍',t.pos],['👎',t.neg],['Точность',last?Math.round(last.pairs*100)+'%':'—']]){
  const e=document.createElement('span');e.className='kpi';e.innerHTML=k+': <b>'+v+'</b>';$('kpi').appendChild(e)}
 const a=$('ch_acc');a.textContent='';
 a.appendChild(mk('text',{x:2,y:11,fill:'#b3aa9c','font-size':10})).textContent='Точность после полных обучений, %';
 const h=full,all=t.history||[];
 const y=v=>80-(Math.min(Math.max(v,40),100)-40)/60*62;
 if(h.length>=2)for(const v of [50,70,90]){a.appendChild(mk('line',{x1:0,x2:282,y1:y(v),y2:y(v),stroke:'#3f3b35','stroke-width':1}));a.appendChild(mk('text',{x:285,y:y(v)+3,fill:'#b3aa9c','font-size':8})).textContent=v}
 if(h.length>=2){const step=270/(h.length-1);
  a.appendChild(mk('polyline',{fill:'none',stroke:'#8fbf7f','stroke-width':2,
   points:h.map((p,i)=>(5+i*step)+','+y(p.pairs*100)).join(' ')}));
  h.forEach((p,i)=>a.appendChild(mk('circle',{cx:5+i*step,cy:y(p.pairs*100),r:2.5,fill:'#8fbf7f'})))}
 else a.appendChild(mk('text',{x:60,y:50,fill:'#b3aa9c','font-size':11})).textContent='Появится после двух полных обучений';
 const dd=$('ch_day');dd.textContent='';
 dd.appendChild(mk('text',{x:2,y:10,fill:'#b3aa9c','font-size':10})).textContent='Оценок по дням';
 const days=t.daily||[],mx=Math.max(1,...days.map(x=>x[1])),w=290/Math.max(days.length,1);
 days.forEach((x,i)=>{const hh=x[1]/mx*40;
  dd.appendChild(mk('rect',{x:5+i*w+1,y:60-hh,width:Math.min(Math.max(w-3,2),22),height:hh,fill:'#f0a63a'}));
  if(days.length<9||i%2===days.length%2)dd.appendChild(mk('text',{x:5+i*w+1,y:69,fill:'#b3aa9c','font-size':8})).textContent=x[0]})}

function show(d){
 if(d.light){$('msg').textContent=d.msg||'';return}
 if(d.source){let x='📍 '+d.source.label+' — найдено фото: '+d.source.count+(d.reviewed?' · просмотрено: '+d.reviewed:'');
  if(d.source.broken)x+='\\n⚠ не открылось (битые/слишком большие): '+d.source.broken+' — список в ~/.curator/broken_files.txt';
  const sv=Object.entries(d.source.service||{});
  if(sv.length&&!d.source.special)x+='\\nℹ служебные папки не показываются: '+sv.map(([k,v])=>k+' ('+v+')').join(', ');
  $('source_label').textContent=x;$('source_label').style.whiteSpace='pre-line'}
 if(d.mode)mode=d.mode;
 if(d.best_scope)$('best_scope').value=d.best_scope;
 if(typeof d.best_auto==='boolean'){$('best_auto').checked=d.best_auto}
 if(Number.isFinite(Number(d.best_top)))$('best_top').value=String(d.best_top)
 if(d.focus!==undefined)d_focus_last=d.focus;
 if(d.train){const t=d.train;let x='Оценок: '+t.total+' (👍 '+t.pos+' · 👎 '+t.neg+')';
  if(t.ts)x+='\\nПоследнее обучение: '+t.ts+(t.quick?' (быстрое)':'')+' · на '+t.n+' оценках · угадывает да/нет '+Math.round(t.acc*100)+'% · ранжирование '+Math.round(t.pairs*100)+'%';
  else x+='\\nМодель ещё не обучена';
  if(t.new_since>0)x+='\\nНовых оценок после обучения: '+t.new_since;
  $('train_box').textContent=x;drawProgress(t)}
 $('warn').textContent=d.warn||'';
 if(d.autotrain){const ab=$('autotrain_btn');ab.textContent=d.autotrain.text;ab.className=d.autotrain.on?'yes':''}
 if(d.health&&d.health.text){$('health_box').textContent='Что с моделью\\n'+d.health.text}
 $('tags_box').textContent=(d.tagstats&&d.tagstats.text)?'Теги, которые вам нравятся\\n'+d.tagstats.text:'';$('tags_box').style.display=$('tags_box').textContent?'':'none';
 if(d.vision){const v=d.vision;$('vision_box').textContent='👁 '+v.verdict+(v.next?'\\n→ '+v.next:'')+(v.diag?'\\n\\n🩺 '+v.diag:'')}
 for(const id of ['v_all','v_liked','v_disliked'])$(id).className=mode==id?'on':'';
 if(d.folders){fill($('focus'),'🔎 Искать во всех папках',d.focus_folders||d.folders,
   pendingRequests>1?$('focus').value:d.focus);
  // Служебные папки (Liked, Disliked, «_…», NEIRO_Best) видны, но не выбираются: их фото
  // не оцениваются как галерея. Раньше они просто пропадали из списка.
  if((d.special_folders||[]).length){const g=document.createElement('optgroup');
   g.label='Служебные — не оцениваются (для обучения)';
   d.special_folders.forEach(([n,c])=>{const o=new Option(n+' — '+c+' фото',n);g.appendChild(o)});
   $('focus').appendChild(g)}
  fill($('train_from'),'Выберите папку для обучения',d.folders,$('train_from').value,d.folder_counts,d.liked_folder_name)}
 if(Number.isFinite(Number(d.min_score))){minScore=Number(d.min_score);$('min_score').value=String(minScore);$('min_score_value').textContent=minScore.toFixed(1)}
 $('msg').textContent=d.msg||'';$('stats').textContent=d.stats;cur=d.item;
 $('teach').className=mode=='teach'?'on':'';$('fix').className=mode=='fix'?'on':'';
 $('best_mode').className=mode=='best'?'on':'';
 $('liked_search').className=mode=='liked'?'on':'';
 $('dislike_btn').childNodes[0].nodeValue=mode=='liked'?'👎 Дизлайк (учить)':'👎 Дизлайк (1)';
 $('like_btn').childNodes[0].nodeValue=mode=='liked'?'❤️ Добавить в лайки':'❤️ Лайк (9)';
 $('grab_btn').style.display=cur?'':'none';$('grab_btn').textContent='⬇ Скачать это фото';
 if(cur&&$('old').open){
  $('pic').style.display='block';$('info').textContent=cur.text;
  $('pic').onload=()=>{$('pic').style.display='block';badInRow=0};
  $('pic').onerror=()=>{$('pic').style.display='none';badInRow++;
   // Нечитаемое фото пропускаем само (не больше 5 подряд), чтобы показ не вставал.
   if(badInRow<=5){$('info').textContent='Не удалось показать фото ('+(cur?cur.text:'')+') — показываю следующее…';const gone=cur;setTimeout(()=>{if(cur===gone)call('/nav',{mode,dir:1})},500)}
   else $('info').textContent='Несколько фото подряд не открылись. Проверьте доступ Termux к хранилищу (termux-setup-storage) и нажмите «Дальше».'};
  $('pic').src='/img?t='+T+'&id='+cur.id+'&v='+Date.now();
 } else{$('pic').removeAttribute('src');$('pic').style.display='none';$('info').textContent=cur?'':'Фото для оценки нет.'}}
$('old').ontoggle=()=>{if($('old').open)call('/next',{mode})};   // крупное фото грузим, только когда на него смотрят
$('focus').onchange=()=>{if(mode==='liked')mode='teach';
 // Список перерисовывается ответами сервера; без этого поздний ответ мог вернуть старую папку.
 call('/folder',{mode,name:$('focus').value}).then(()=>{if(d_focus_last!==undefined)$('focus').value=d_focus_last})};
let tagsRev=0,tagsData=[];
function tagChecks(){return Array.from(document.querySelectorAll('#h_taglist input[type=checkbox]'))}
function tagSave(){   // отметки живут в браузере: переживают перезагрузку страницы и перерисовку списка
 try{localStorage.setItem('neiro_tag_ticks',JSON.stringify(tagChecks().filter(c=>c.checked).map(c=>c.dataset.url)))}catch(e){}}
function tagCount(){tagSave();const n=tagChecks().filter(c=>c.checked).length;$('h_tag_n').textContent='Выбрано тегов: '+n+' из '+tagsData.length}
function renderTags(list){
 const box=$('h_taglist');let keep=new Set(tagChecks().filter(c=>c.checked).map(c=>c.dataset.url));
 if(!keep.size){try{keep=new Set(JSON.parse(localStorage.getItem('neiro_tag_ticks')||'[]'))}catch(e){}}
 const scroll=box.scrollTop;   // перерисовка (например, после 🤍) не должна сбрасывать отметки и прокрутку
 tagsData=list;box.textContent='';
 list.forEach((t,i)=>{const row=document.createElement('label');row.style.display='block';row.style.padding='3px 0';
  const cb=document.createElement('input');cb.type='checkbox';cb.dataset.url=t[1];cb.dataset.i=i;cb.onchange=tagCount;
  cb.dataset.liked=t[5]?'1':'';
  const taste=(t[3]!==null&&t[3]!==undefined)?'  '+(t[5]?'❤':'')+t[3]+'% ('+t[4]+' оц.)':'';
  cb.dataset.mine=t[6]?'1':'';cb.checked=keep.has(t[1]);
  const heart=document.createElement('span');heart.textContent=t[6]?' 💖':' 🤍';heart.style.cursor='pointer';heart.style.padding='0 6px';
  heart.onclick=e=>{e.preventDefault();e.stopPropagation();const on=!heart.textContent.includes('💖');heart.textContent=on?' 💖':' 🤍';cb.dataset.mine=on?'1':'';call('/act',{mode,act:'tag-like',i})};
  row.appendChild(cb);row.appendChild(heart);row.appendChild(document.createTextNode(' '+(i+1)+'. '+t[0]+(t[2]?' ('+t[2]+')':'')+taste));box.appendChild(row)});
 $('h_tagbox').style.display=list.length?'block':'none';box.scrollTop=scroll;tagCount()}
let gridShown=[];
function gridDraw(r){gridShown=r.items.map(x=>x.id);const box=$('grid_cells');box.textContent='';
 r.items.forEach(x=>{const d=document.createElement('div');d.dataset.id=x.id;
  const im=document.createElement('img');im.src='/img?t='+T+'&id='+x.id+'&s=360';im.loading='lazy';d.appendChild(im);
  d.onclick=()=>{const on=d.classList.contains('on'),mid=d.classList.contains('mid');d.classList.toggle('on',!on&&!mid);d.classList.toggle('mid',on);gridCount()};box.appendChild(d)});
 $('grid_info').textContent=(r.msg||'Тап: ❤ нравится. Ещё тап: 👌 нормально, но не то (с ней модель заметно точнее). Остальные считаются «не нравится» (вес ниже обычного).')+' Оценок за сессию: '+r.rated;
 gridCount()}
const gridIds=mark=>[...document.querySelectorAll('#grid .g div.'+mark)].map(d=>+d.dataset.id);
function gridCount(){const n=gridIds('on').length,m=gridIds('mid').length;
 $('grid_ok').textContent='✔ Готово (❤ '+n+(m?', 👌 '+m:'')+') · следующая пачка'}
async function gridGo(path,body){$('grid_info').textContent='Секунду…';
 try{gridDraw(await api(path,body))}catch(e){$('grid_info').textContent='Ошибка связи. Повторите.'}}
$('grid_btn').onclick=()=>{$('grid').style.display='block';gridGo('/grid',{n:12})};
$('grid_close').onclick=()=>{$('grid').style.display='none';call('/next',{mode:'teach'})};
$('grid_ok').onclick=()=>gridGo('/gridsave',{shown:gridShown,liked:gridIds('on'),middle:gridIds('mid'),n:12});
$('grid_undo').onclick=()=>gridGo('/gridundo',{n:12});
async function checkGo(done){$('c_info').textContent='Секунду…';try{const r=await api('/recheck',{done}),box=$('c_cells');box.textContent='';
  r.items.forEach(x=>{const d=document.createElement('div'),im=document.createElement('img'),i=document.createElement('i');
   im.src='/img?t='+T+'&id='+x.id+'&s=360';d.appendChild(im);i.textContent=x.like?'👍':'👎';i.style.fontSize='22px';d.appendChild(i);
   d.onclick=async()=>{try{const a=await api('/flip',{id:x.id});$('c_info').textContent=a.msg;if('like' in a){i.textContent=a.like?'👍':'👎';d.classList.toggle('on',a.changed)}}catch(e){$('c_info').textContent='Ошибка связи. Нажмите ещё раз.'}};box.appendChild(d)});
  $('c_info').textContent=r.msg||'Эти ваши оценки удивили модель. Значок показывает, что вы поставили. Ошиблись? Нажмите на фото, оценка сменится. Верно? Не трогайте.';
  $('c_next').disabled=!r.items.length;$('cgrid').scrollTop=0}catch(e){$('c_info').textContent='Ошибка связи. Повторите.'}}
$('c_open').onclick=()=>{$('cgrid').style.display='block';checkGo(false)};$('c_next').onclick=()=>checkGo(true);
$('c_close').onclick=()=>{$('cgrid').style.display='none';details()};
let siteStack=[],siteCur=null,siteBusy=false,siteRun=0,siteSaid='';
const siteAhead=new Set(),imgFine=new Set(),imgBad={};let siteTabs=[];
const HEART={'':'🤍',wait:'⏳',ok:'❤️',have:'☑️',bad:'⚠️'};
function siteSet(d,state,note){d.dataset.state=state;d.querySelector('b').textContent=HEART[state]||'🤍';d.classList.toggle('on',state==='ok');if(note)$('v_info').textContent=note}
let favs=[];
function favDraw(){const box=$('v_fav'),x=box.scrollLeft,here=siteCur&&siteCur.here;box.textContent='';
 if(here){const on=favs.some(t=>t.mine&&t.name===here),b=document.createElement('button');b.textContent=on?'💖 Убрать из любимых':'🤍 В любимые: '+here;
  b.onclick=async()=>{try{const r=await api('/tagfav',{name:here,url:siteCur.url});favs=r.tags;favDraw();$('v_info').textContent=r.msg}catch(e){$('v_info').textContent='Ошибка связи. Нажмите ещё раз.'}};box.appendChild(b)}
 favs.filter(t=>t.url).forEach(t=>{const b=document.createElement('button');b.textContent=(t.mine?'💖 ':'❤ ')+t.name+(t.rate===null?'':' '+t.rate+'%');
  b.classList.toggle('sel',t.name===here);b.onclick=()=>siteGo({url:t.url});box.appendChild(b)});box.scrollLeft=x}
async function favLoad(){try{favs=(await api('/favtags',{})).tags;favDraw()}catch(e){}}
let siteSrc=new Set(),siteMoreBusy=false,siteEnd=false;
function siteGot(d,x){if(!x.got||d.querySelector('.got'))return;const g=document.createElement('u');g.className='got';g.textContent=(x.state==='ok'?'✅ скачано':'☑ есть')+(x.kind==='page'?' '+x.got:'');d.appendChild(g)}
// отметки «уже есть», если страница открылась раньше, чем телефон дочитал журналы
async function siteLate(page){if(siteCur!==page)return;const cells=[...document.querySelectorAll('#v_cells div')];
 try{const r=await api('/sitestate',{ids:cells.map(d=>+d.dataset.id),marks:1});if(r.late){setTimeout(()=>siteLate(page),4000);return}
  const by=Object.fromEntries(r.marks.map(x=>[x.id,x]));cells.forEach(d=>{const x=by[d.dataset.id];if(x&&x.got&&!d.dataset.state){siteSet(d,x.state);siteGot(d,x)}})}catch(e){}}
function siteCell(x){const d=document.createElement('div');d.dataset.id=x.id;
  const im=document.createElement('img'),host=x.src.split('/')[2]||'',closed=()=>imgBad[host]>1&&!imgFine.has(host);
  im.loading='lazy';im.referrerPolicy='no-referrer';im.decoding='async';im.title=x.text;im.dataset.host=host;
  im.via=()=>{if(!im.dataset.via){im.dataset.via=1;im.src='/simg?t='+T+'&id='+x.id}};
  im.onload=()=>{if(!im.dataset.via)imgFine.add(host)};
  // сайт не отдаёт превью чужой странице: берём их через панель, а если и так не вышло, пустую клетку убираем
  im.onerror=()=>{
   if(im.dataset.via){if(!d.dataset.state)d.remove();if(!document.querySelector('#v_cells div'))$('v_info').textContent='Сайт не отдаёт фото с этой страницы. Откройте другой тег или следующий сайт.';return}
   imgBad[host]=(imgBad[host]||0)+1;im.via();
   if(closed())document.querySelectorAll('#v_cells img').forEach(o=>{if(o.dataset.host===host&&!(o.complete&&o.naturalWidth))o.via()})};
  if(closed())im.via();else im.src=x.src;d.appendChild(im);
  const heart=document.createElement('b');d.appendChild(heart);siteSet(d,x.state);
  siteGot(d,x);
  const like=async e=>{e.stopPropagation();if(d.dataset.state==='wait')return;siteSet(d,'wait','Качаю в полном размере…');
   try{const a=await api('/sitelike',{id:x.id});siteSet(d,a.state,a.msg);if(a.state===''){const g=d.querySelector('.got');if(g)g.remove()}}catch(err){siteSet(d,'','Ошибка связи. Нажмите ещё раз.')}};
  heart.onclick=like;
  if(x.kind==='page'){const u=document.createElement('u');u.textContent='📂';d.appendChild(u);d.onclick=()=>siteGo({id:x.id})}else d.onclick=like;
  return d}
function siteAdd(r){let n=0;(r.items||[]).forEach(x=>{if(siteSrc.has(x.src))return;siteSrc.add(x.src);$('v_cells').appendChild(siteCell(x));n++});return n}
function siteFoot(){$('v_next').disabled=siteEnd||!siteCur||!siteCur.url;$('v_next').textContent=siteMoreBusy?'Загружаю ещё…':siteEnd?(siteCur&&siteCur.why||'Это всё'):'Показать ещё ⬇';$('v_back').disabled=!siteStack.length}
function siteDraw(r){siteCur=r;siteEnd=!(r.items||[]).length;siteSrc=new Set();favDraw();$('v_cells').textContent='';$('v_tags').textContent='';
 (r.tags||[]).forEach(t=>{const b=document.createElement('button');b.textContent=t.name;b.onclick=()=>siteGo({url:t.url});$('v_tags').appendChild(b)});
 siteAdd(r);$('v_info').textContent=r.msg||'Листайте вниз, фото подгружаются сами. ❤ скачать. 📂 открыть галерею (❤ на 📂 скачает всю, до 40 фото). ✅ вы уже скачали, ☑ уже есть на телефоне.';
 $('sgrid').scrollTop=0;siteFoot()}
async function siteGo(body){const run=++siteRun,top=$('sgrid').scrollTop,began=Date.now();if(!siteBusy)siteSaid=$('v_info').textContent;siteBusy=true;
 const old=siteCur&&siteCur.url?{cur:siteCur,cells:[...$('v_cells').childNodes],tags:[...$('v_tags').childNodes],src:siteSrc,end:siteEnd,top,info:siteSaid}:null;
 const tell=()=>{if(run!==siteRun||!siteBusy){clearInterval(timer);return}const n=Math.round((Date.now()-began)/1000);
  $('v_info').textContent='Открываю страницу… '+(n?n+' с. ':'')+(n>5?'Сайт отвечает медленно. Можно не ждать: '+(findCur?'«Следующий» или другой сайт.':'откройте другой сайт или тег.'):'')},timer=setInterval(tell,1000);tell();
 let r;try{r=await api('/site',body)}catch(e){r=null}
 clearInterval(timer);if(run!==siteRun)return;siteBusy=false;
 if(!r){$('v_info').textContent='Панель не ответила. Нажмите ещё раз.';return}
 if(old)siteStack.push(old);siteDraw(r);if(r.late)setTimeout(()=>siteLate(r),3000);if(r.stale)siteFresh(r);
 const rows=findCur?findRows.map(x=>x.url):siteTabs,at=findCur?findRows.findIndex(x=>x.site===findCur):rows.indexOf(body.url);
 for(const url of at<0?[]:rows.slice(at+1,at+4)){if(run!==siteRun)return;if(siteAhead.has(url))continue;siteAhead.add(url);try{await api('/site',{url})}catch(e){}}}
// страница показана из сохранённой копии: новая придёт следом и заменит её, если вы ещё не листали
async function siteFresh(page){let r;try{r=await api('/site',{url:page.url,fresh:1})}catch(e){return}
 const key=x=>x.items.map(i=>i.src).join();if(siteCur!==page||!r.items.length||key(r)===key(page))return;
 if($('sgrid').scrollTop<200&&!document.querySelector('#v_cells [data-state=wait]')){siteDraw(r);if(r.late)setTimeout(()=>siteLate(r),3000)}}
async function siteMore(){if(siteMoreBusy||siteBusy||siteEnd||!siteCur||!siteCur.url)return;siteMoreBusy=true;siteFoot();const page=siteCur;
 try{const r=await api('/sitemore',{url:page.last||page.url});if(siteCur!==page)return;
  if(r.url)page.last=r.url;const n=siteAdd(r);page.empty=n?0:(page.empty||0)+1;if(!r.url||page.empty>1){siteEnd=true;page.why=r.msg}}
 catch(e){$('v_info').textContent='Не загрузилось. Нажмите «Показать ещё».'}finally{siteMoreBusy=false;siteFoot()}}
$('sgrid').addEventListener('scroll',()=>{const g=$('sgrid');if(g.scrollTop+g.clientHeight>g.scrollHeight-900)siteMore()});
$('v_open').onclick=()=>siteLook(stLinks());
function siteLook(links){findCur='';$('v_find').style.display='none';
 $('sgrid').style.display='block';$('v_tabs').textContent='';favLoad();
 siteTabs=links;siteCur=null;if(!links.length){siteStack=[];siteDraw({items:[],msg:'Выберите любимый тег сверху или впишите сайт в «Мои сайты». Тегов нет? Откройте любой тег на сайте и нажмите «🤍 В любимые».'});return}
 links.forEach(l=>{const b=document.createElement('button');b.textContent=l.replace(/^https?:\\/\\//,'').slice(0,40);b.onclick=()=>{siteStack=[];siteCur=null;siteGo({url:l})};$('v_tabs').appendChild(b)});
 siteStack=[];siteGo({url:links[0]})}
$('v_next').onclick=siteMore;
$('v_back').onclick=()=>{if(siteBusy&&siteCur){siteRun++;siteBusy=false;$('v_info').textContent=siteSaid;return}if(!siteStack.length)return;siteRun++;siteBusy=false;const o=siteStack.pop();siteCur=o.cur;siteSrc=o.src;siteEnd=o.end;
 $('v_cells').replaceChildren(...o.cells);$('v_tags').replaceChildren(...o.tags);$('v_info').textContent=o.info;favDraw();siteFoot();$('sgrid').scrollTop=o.top};
let versusId=0,versusBusy=false,lessonOn=false,mirrorOn=false,superOn=false;
const wNames=[{wow:'🔥 Лучше лайка',like:'👍 Как лайк',mid:'👌 Между ними',bad:'👎 Как дизлайк'},{wow:'🔥 Супер',like:'👍 Нравится',mid:'👌 Средне',bad:'👎 Не нравится'}];
async function versusGo(answer){if(versusBusy)return;versusBusy=true;const url=id=>'/img?t='+T+'&id='+id;
 try{const r=await api(mirrorOn?'/mirror':'/versus',{answer,id:versusId,lesson:lessonOn});versusId=r.now?r.now.id:0;$('w_more').hidden=!r.more;
  for(const n of ['now','like','bad']){const im=$('w_'+n),to=r[n]&&url(r[n].id)+(n==='now'?'':'&s=360');if(!to)im.removeAttribute('src');else if(im.getAttribute('src')!==to)im.src=to}
  const pc=x=>x&&x.same!==null?' · похоже на '+x.same+'%':'';$('w_likes').textContent=r.now?'👍 ваш лайк'+pc(r.like):'';$('w_bads').textContent=r.now?'👎 ваш дизлайк'+pc(r.bad):'';
  $('wgrid').classList.toggle('over',!r.now);document.querySelectorAll('[data-w]').forEach(b=>{b.disabled=!r.now});$('w_info').textContent=r.msg||('На что больше похоже по вкусу фото сверху?'+(r.score===null?'':' Модель даёт ему '+r.score+' из 10.'));$('w_undo').disabled=!r.undo;$('wgrid').scrollTop=0}
 catch(e){$('w_info').textContent='Ошибка связи. Нажмите ещё раз.'}finally{versusBusy=false}}
// «Супер-обучение»: следующие фото уже загружены, ответ показывает новое сразу, а в панель уходит вдогонку
let superLine=[],superOut=[],superPast=[],superCur=null,superAt={done:0,total:0},superNote='',superWhy='',superSending=false,superAsk=false,superWarm=false,superLoads=0,superShown=0,superLeft=0,superLost='',superN=0;
const superGone=new Set(),superPics=new Map(),superTag=Date.now().toString(36)+Math.random().toString(36).slice(2,8),superWait=ms=>new Promise(z=>setTimeout(z,ms));
function superLoad(){while(superLoads<3){const x=superLine.find(x=>!superPics.has(x.id));if(!x)return;superPics.set(x.id,{});superLoads++;superFetch(x).finally(()=>{superLoads--;superLoad();superShow()})}}
async function superFetch(x){let r;try{r=await fetch('/img?t='+T+'&id='+x.id)}catch(e){r=null}
 if(!r||!r.ok&&r.status!==404&&r.status!==415){await superWait(1200);superPics.delete(x.id);return}
 if(r.ok){const im=new Image(),url=URL.createObjectURL(await r.blob());if(await new Promise(z=>{im.onload=()=>z(true);im.onerror=()=>z(false);im.src=url})){superPics.set(x.id,{url,im});return}URL.revokeObjectURL(url)}
 superLine=superLine.filter(y=>y.id!==x.id);superGone.add(x.id);superPut(x.id,'skip')}      // файл не открывается: дальше без него
function superPut(id,answer){superOut.push({key:superTag+(++superN),id,answer});superSend()}
function superShow(){if(!superOn)return;
 if(!superCur){const x=superLine.find(x=>(superPics.get(x.id)||{}).url);
  if(x){superCur=x;superLine=superLine.filter(y=>y.id!==x.id);superShown=Date.now();$('wgrid').scrollTop=0}}
 const url=superCur&&superPics.get(superCur.id).url,im=$('w_now');if(!url)im.removeAttribute('src');else if(im.getAttribute('src')!==url)im.src=url;
 const total=superAt.total||1,n=Math.max(0,superOut.reduce((n,a)=>n+(a.answer==='undo'?-1:a.answer==='skip'?0:1),superAt.done))%total,none=!superCur&&!superLine.length&&!!superWhy;
 $('w_bar').firstChild.style.width=100*n/total+'%';$('wgrid').classList.toggle('over',none);$('w_more').hidden=!none;$('w_undo').disabled=!superPast.length;
 $('w_info').textContent=superLost?superLost+' Ответов ждёт записи: '+superOut.length+', отправлю сама.':none?(superNote.startsWith('🏁')?superNote+' ':'')+superWhy:!superCur?'Загружаю фото…':(n+1)+' из '+total+'. '+(superCur.old?'Ваша старая оценка, модель с ней спорит. Как вам сейчас? ':'')+superNote}
function superTake(r){superWhy=r.msg||'';superAt={done:r.done,total:r.total};if(r.over){superNote=r.over;superLeft=3}else if(r.note&&!superLeft)superNote=r.note;      // итог подхода виден ещё три фото
 const ids=new Set(r.line.map(x=>x.id));if(superCur&&!ids.has(superCur.id)&&!superOut.length)superCur=null;      // панель перезапускали
 superLine=r.line.filter(x=>!superGone.has(x.id)&&!(superCur&&x.id===superCur.id));
 const keep=new Set([...superLine,...superPast,...(superCur?[superCur]:[])].map(x=>x.id));
 for(const [id,pic] of superPics)if(pic.url&&!keep.has(id)){URL.revokeObjectURL(pic.url);superPics.delete(id)}
 superLoad();superShow()}
async function superSend(){if(superSending)return;superSending=true;
 try{while(superOut.length||superAsk){superAsk=false;const part=superOut.slice(0,20);part.forEach(a=>{a.sent=true});
  try{const r=await api('/super',{answers:part.map(a=>({key:a.key,id:a.id,answer:a.answer}))});if(!r.line)throw Error(r.msg);superLost='';superOut.splice(0,part.length);superTake(r)}
  catch(e){superLost=String(e.message||'').startsWith('Ошибка')?e.message+'.':'Нет связи с Termux.';superShow();await superWait(1500);superAsk=superOn}}}finally{superSending=false}}
function superAnswer(answer){
 if(answer==='undo'){const last=superPast.pop();if(!last)return;if(superCur)superLine.unshift(superCur);superCur=last;superGone.delete(last.id);superShown=Date.now();superNote='Отменено, ответьте ещё раз.';
  const end=superOut[superOut.length-1];if(end&&!end.sent&&end.id===last.id)superOut.pop();else superPut(0,'undo');superShow();return}
 if(!superCur||Date.now()-superShown<300)return;      // второе нажатие подряд не должно оценить фото, которого вы ещё не видели
 const x=superCur;superCur=null;superGone.add(x.id);if(answer!=='skip'){superPast=[...superPast,x].slice(-10);if(superLeft)superLeft--}
 superPut(x.id,answer);superShow()}
// ответы, которые не успели уйти до закрытия страницы
addEventListener('pagehide',()=>{if(superOut.length&&navigator.sendBeacon)navigator.sendBeacon('/super?t='+T,JSON.stringify({answers:superOut.map(a=>({key:a.key,id:a.id,answer:a.answer}))}))});
for(const [n,on,self,most] of [['w_open',false,false],['l_open',true,false],['y_open',false,true],['g_super',false,true,true]])$(n).onclick=()=>{lessonOn=on;mirrorOn=self&&!most;superOn=!!most;versusId=0;$('wgrid').classList.toggle('alone',self);
 for(const k in wNames[0])document.querySelector('[data-w='+k+']').textContent=wNames[+self][k];$('w_now').removeAttribute('src');$('w_info').textContent='Готовлю фото…';$('w_bar').hidden=!most;superLeft=0;$('wgrid').style.display='block';
 if(!most){versusGo('');return}
 document.querySelectorAll('[data-w]').forEach(b=>{b.disabled=false});superNote='🔥 сохранил бы точно, 👍 нравится, 👌 можно и без него, 👎 удалить. Не уверены: «Пропустить».';superShown=Date.now();superAsk=true;if(superAt.total)superShow();superSend()};
$('w_more').onclick=()=>{if(superOn){superWhy='';superAsk=true;superShow();superSend()}else versusGo('')};$('w_close').onclick=()=>{superOn=false;$('wgrid').style.display='none';details()};
document.querySelectorAll('[data-w]').forEach(b=>{b.onclick=()=>superOn?superAnswer(b.dataset.w):versusGo(b.dataset.w)});
let sweepBusy=false;
function sweepLabel(){const n=document.querySelectorAll('#k_cells div.on').length;$('k_go').textContent=n?'🧹 Убрать отмеченные: '+n:document.querySelector('#k_cells div')?'➡ Оставить эти, дальше':'🔄 Проверить ещё раз'}
let sweepNext=false;
async function sweepShow(fresh,note){if(sweepBusy){sweepNext=sweepNext||fresh;return}sweepBusy=true;$('k_info').textContent='Смотрю папку…';if(fresh)$('k_cells').textContent='';
 try{const r=await api('/sweep',{folder:$('k_folder').value,kind:$('k_kind').value,fresh});
  if($('k_folder').options.length!==r.folders.length+1){const v=$('k_folder').value;$('k_folder').textContent='';['',...r.folders].forEach(f=>{const o=document.createElement('option');o.value=f;o.textContent=(r.names||{})[f]||f||'Выберите папку…';$('k_folder').appendChild(o)});$('k_folder').value=v}
  $('k_cells').textContent='';r.items.forEach(x=>{const d=document.createElement('div'),im=document.createElement('img'),i=document.createElement('i');im.loading='lazy';im.src='/img?t='+T+'&id='+x.id+'&s=360';i.textContent=x.why;d.dataset.id=x.id;d.className='on';d.append(im,i);d.onclick=()=>{d.classList.toggle('on');sweepLabel()};$('k_cells').appendChild(d)});
  const all=r.items.length+r.left,every=$('k_all');every.hidden=!r.left;every.textContent='🧹 Убрать сразу все: '+all;$('k_info').textContent=(note?note+' ':'')+(r.rest?'Ещё не разобрал фото: '+r.rest+', откройте папку снова чуть позже. ':'')+(r.msg||'Нажмите на фото, которые надо оставить. Осталось проверить: '+(r.items.length+r.left)+'. Ничего не удаляется, только переносится.');$('kgrid').scrollTop=0;sweepLabel()}
 catch(e){$('k_info').textContent='Ошибка связи. Повторите.'}finally{sweepBusy=false;if(sweepNext){sweepNext=false;sweepShow(true)}}}
$('k_open').onclick=()=>{$('kgrid').style.display='block';sweepShow(true)};$('k_folder').onchange=$('k_kind').onchange=()=>sweepShow(true);
$('k_go').onclick=async()=>{if(sweepBusy)return;const ids=[...document.querySelectorAll('#k_cells div.on')].map(d=>+d.dataset.id),any=!!document.querySelector('#k_cells div');let m='';
 if(ids.length){try{m=(await api('/sweepgo',{ids})).msg}catch(e){$('k_info').textContent='Ошибка связи. Повторите.';return}}sweepShow(!any,m)};
// Всё сразу: сначала отмеченные на экране, потом остальное частями, чтобы панель успевала отвечать.
async function sweepParts(body,text){let total=0;for(;;){const r=await api('/sweepgo',body(total));total+=r.n;$('k_info').textContent=text+total;if(!r.left||!r.n)return total}}
async function sweepLong(job){if(sweepBusy)return;sweepBusy=true;$('k_all').hidden=true;let m='Ошибка связи. Повторите.';try{m=await job()}catch(e){}finally{sweepBusy=false}sweepShow(true,m)}
$('k_all').onclick=()=>{if(sweepBusy||!confirm($('k_all').textContent.slice(3)+'? Файлы не удаляются: они перейдут в «_Отсев NEIRO», и «Вернуть последнее» вернёт их все.'))return;
 const ids=[...document.querySelectorAll('#k_cells div.on')].map(d=>+d.dataset.id);
 sweepLong(async()=>{let n=(await api('/sweepgo',{ids})).n;n+=await sweepParts(t=>({rest:true,more:n+t>0}),'Убираю… ');return 'Убрал фото: '+n+'.'})};
$('k_undo').onclick=()=>sweepLong(async()=>{const r=await api('/sweepgo',{undo:true});return r.left?'Вернул на место фото: '+(r.n+await sweepParts(()=>({undo:true}),'Возвращаю… '))+'.':r.msg});
$('k_close').onclick=()=>{$('kgrid').style.display='none';details()};
const sieveNew=()=>({site:'',tag:'',mine:false,all:false});
function sieveDraw(box,r,f,go,info){const old=[...box.querySelectorAll('.tabs')].map(t=>t.scrollLeft);box.textContent='';if(!r||!r.sites.length&&!r.tags.length&&!f.site&&!f.tag&&!f.mine)return;
 [['site','🌐 Все сайты',r.sites],['tag','🏷 Все теги',r.tags]].forEach(([k,all,rows],n)=>{if(!rows.length)return;const t=document.createElement('div');t.className='tabs';
  [{name:''},...rows].forEach(x=>{const b=document.createElement('button');b.textContent=x.name?(x.mine?'💖 ':x.like?'❤ ':'')+x.name+(x.rate!==null?' '+x.rate+'%':'')+' · '+x.n:all;
   b.classList.toggle('sel',f[k]===x.name);b.onclick=()=>{f[k]=x.name;f.all=false;go()};t.appendChild(b)});box.appendChild(t);t.scrollLeft=old[n]||0});
 [['mine','💖 Только любимые'],['all','Показать все']].forEach(([k,text])=>{const l=document.createElement('label'),c=document.createElement('input');c.type='checkbox';c.checked=f[k];c.onchange=()=>{f[k]=c.checked;go()};l.append(c,' '+text);box.appendChild(l)});
 [['site',r.sites,'/sitefav',v=>({site:v})],['tag',r.tags,'/tagfav',v=>({name:v})]].forEach(([k,rows,path,body])=>{if(!f[k])return;const x=rows.find(y=>y.name===f[k]),b=document.createElement('button');b.className='love';
  b.textContent=(x&&x.mine?'💔 Убрать из любимых: ':'💖 В любимые: ')+f[k];b.onclick=async()=>{b.disabled=true;try{const a=await api(path,body(f[k]));await go();info(a.msg)}catch(e){info('Ошибка связи. Повторите.');b.disabled=false}};box.appendChild(b)})}
function originDraw(x,tap){const s=document.createElement('small'),o=x.from||{site:'',tags:[]};
 const add=(text,love,k,v)=>{const u=document.createElement('u');u.textContent=text;u.className=k==='site'?'from':love?'love':'';if(tap)u.onclick=e=>{e.stopPropagation();tap(k,v)};s.appendChild(u)};
 if(o.site)add('🌐 '+o.site,false,'site',o.site);o.tags.forEach(t=>add((t.like?'❤ ':'')+t.name,t.like,'tag',t.name));return s}
let freshF=sieveNew();const freshSieve=()=>['','top','doubt'].includes(freshKind);
let freshNext=0,freshBusy=false,freshKind='',freshWeak=0;const freshMarks={wow:'🔥',like:'👍',mid:'👌',bad:'👎'};
let freshIds=[],freshBand='';
const freshStays=()=>freshKind==='mine';
const orderNames={new:'🕘 Сначала свежие',best:'⬇ Сначала лучшие',low:'⬆ Сначала слабые'};let orderOf={};try{orderOf=JSON.parse(localStorage.getItem('neiro_order')||'{}')||{}}catch(e){}
function freshBands(r){const box=$('f_bands'),x=box.scrollLeft;box.style.display=r.bands&&r.bands.length?'flex':'none';if(!r.bands)return;box.textContent='';const kind=freshKind;
 $('f_strict').style.display=$('f_strict_t').style.display=freshBand?'none':'';
 if(r.orders){const e=document.createElement('select');e.style.cssText='width:auto;flex:0 0 auto;padding:8px;font-size:14px';r.orders.forEach(k=>e.add(new Option(orderNames[k],k)));e.value=orderOf[kind]||r.orders[0];
  e.onchange=()=>{orderOf[kind]=e.value;try{localStorage.setItem('neiro_order',JSON.stringify(orderOf))}catch(x){}freshOpen(kind,true)};box.appendChild(e)}
 [{key:'',text:r.first||'Все · '+r.bands.reduce((a,b)=>a+b.n,0)},...r.bands.filter(b=>b.n||b.key===freshBand)].forEach(b=>{const e=document.createElement('button');e.textContent=b.text||b.name+(b.rate!=null?' ❤'+b.rate+'%':'')+' · '+b.n;e.style.cssText='flex:0 0 auto;width:auto;padding:8px 12px;font-size:14px;white-space:nowrap';
  e.className=b.key===freshBand?'yes':'';e.onclick=()=>{freshBand=b.key;freshOpen(kind,true)};box.appendChild(e)});box.scrollLeft=x}
async function lowGrab(x,k,d,mark){const info=t=>{$('f_info').textContent=t};
 const r=await api('/lowgrab',{id:x.id,answer:k});info(r.msg);if(r.state==='wait')mark(k);else{mark('');return}
 for(let n=0;n<90;n++){await new Promise(z=>setTimeout(z,1500));const s=(await api('/sitestate',{ids:[r.tile]})).states[r.tile];if(!s)return;
  if(s[0]!=='wait'){info(s[1]||'Готово.');if(s[0]==='bad'){mark('')}else freshLeave(d,k);return}if(s[1])info(s[1])}}
function freshLeave(d,mine){clearTimeout(d.leave);d.classList.toggle('gone',!!mine&&!freshStays()||mine==='bad'&&freshKind!=='mine');if(!mine||freshStays())return;
 d.leave=setTimeout(()=>{const kind=freshKind;d.remove();if($('fgrid').style.display==='none'||document.querySelector('#f_cells>div'))return;
  if(kind==='top'||kind==='doubt'){freshNext=0;freshGo(false,true)}else if(freshNext!==null)freshGo(false);else $('f_info').textContent='Здесь всё оценено. Изменить оценку можно в «Мои оценки».'},2500)}
async function freshGo(first,keep){if(freshBusy||freshNext===null)return;freshBusy=true;try{const r=await api('/recent',{from:freshNext,kind:freshKind,band:freshBand,order:orderOf[freshKind]||'',keep:!!keep,...(freshSieve()?freshF:{})});freshNext=r.next;if(first){$('f_cells').textContent='';freshWeak=0;freshIds=[]}freshIds.push(...r.items.map(x=>x.id));if(keep)$('f_info').textContent=r.items.length?(freshKind==='doubt'?'Следующие спорные.':'Следующие лучшие.'):freshKind==='doubt'?'Спорные закончились.':'Топ весь оценён. Нажмите «Сохранить», а новые появятся после поиска.';freshWeak=r.weak;if(first||keep)freshBands(r);if(first){sieveDraw($('f_sieve'),freshSieve()?r.sieve:null,freshF,()=>freshOpen(freshKind,true),t=>{$('f_info').textContent=t});if(freshF.all)$('f_save').style.display='none'}
  r.items.forEach(x=>{const d=document.createElement('div'),im=document.createElement('img'),i=document.createElement('i'),p=document.createElement('p');im.loading='lazy';im.src='/img?t='+T+'&id='+x.id+'&s=360';
   im.onclick=()=>{$('zoom').firstChild.src='/img?t='+T+'&id='+x.id;$('zoom').style.display='block'};if(x.saved)d.dataset.saved=1;d.dataset.id=x.id;i.textContent=(x.saved?'💾 ':'')+(x.kind==='refused'?(x.whole?'📂 галерея, не скачана · ':'не скачано · '):x.kind==='swept'?'🗑 отсев · ':'')+(x.score!==null?'модель: '+x.score:x.mine?'оценено вами':freshKind==='live'?'взято съёмкой':'ещё без балла')+(x.ago===undefined?'':' · '+(x.ago<1?'только что':x.ago<60?x.ago+' мин назад':Math.round(x.ago/60)+' ч назад'));
   const mark=m=>[...p.children].forEach(b=>b.classList.toggle('me',b.dataset.f===m));
   if(freshKind==='auto'||freshKind==='topdir'){const b=document.createElement('b'),word=()=>{b.textContent=d.classList.contains('gone')?'вернуть':'убрать'};b.style.cssText='font-size:12px;opacity:.85;padding:13px 0';b.title='Убрать из папки без дизлайка';word();b.onclick=async()=>{try{const a=await api('/kept',{id:x.id});d.classList.toggle('gone',a.gone);word();$('f_info').textContent=a.msg}catch(e){$('f_info').textContent='Ошибка связи. Нажмите ещё раз.'}};p.appendChild(b)}
   for(const k in freshMarks){if(x.kind==='refused'&&k==='mid')continue;const b=document.createElement('b');b.dataset.f=k;b.textContent=freshMarks[k];b.onclick=async()=>{try{if(x.kind==='refused'&&k!=='bad'){await lowGrab(x,k,d,mark);return}const a=await api('/recentrate',{id:x.id,answer:k});mark(a.mine);freshLeave(d,a.mine);if(a.msg)$('f_info').textContent=a.msg}catch(e){$('f_info').textContent='Ошибка связи. Нажмите ещё раз.'}};p.appendChild(b)}
   mark(x.mine);d.append(im,i,originDraw(x,(k,v)=>{const kind=freshSieve()?freshKind:'top';freshF={...sieveNew(),[k]:v};freshOpen(kind)}),p);$('f_cells').appendChild(d)});
  if(first)$('f_info').textContent=r.items.length?'Свежие сверху. 🔥 лучше лайка, 👍 нравится, 👌 нормально, 👎 нет. Оценённое исчезает через 2 секунды; ещё раз по той же кнопке: отменить.':r.note||(freshKind?'Отсев пуст.':'Новых фото пока нет.');
  if(first&&freshKind==='mine')$('f_info').textContent=r.items.length?'Ваши оценки, последние сверху. Нажмите другую, чтобы исправить; ещё раз по ней: вернуть как было. 👎 убирает копию из папок отобранного.':r.note;
  if(first&&freshKind==='low'&&r.items.length)$('f_info').textContent='Модель дала им мало, но ошибается и она. Лучшие сверху. 🔥 или 👍: «не скачано» скачается само, модель запомнит ошибку. 👎: согласны с ней.';
  if(first&&(freshKind==='auto'||freshKind==='topdir')){$('f_rest').style.display=r.items.length?'block':'none';if(r.items.length)$('f_info').textContent='На телефоне в папке '+r.folder+' фото: '+r.total+'. Здесь показаны те, что без вашей оценки: '+(r.total-r.rated)+(r.rated?'. Уже оценены '+r.rated+': они остаются в папке, а в панели лежат в «Мои оценки»':'')+(r.gone?'. Убраны из папки '+r.gone+' (👎 и «убрать»): эти файлы в «_Отсев NEIRO/'+r.folder+'»':'')+'. «Убрать»: только из папки, на вкус не влияет. 👎: убрать и запомнить, что не нравится. 🔥 👍: оставить и научить модель.'}
  if(first&&freshKind==='top')$('f_info').textContent=r.items.length?(r.note||(freshBand?'Все неоценённые фото с такими баллами, строгость здесь не действует. ❤ на кнопке: сколько таких вам понравилось на деле. Нажмите «Топ-48», чтобы вернуться.':'Лучшее из всей галереи, что вы ещё не оценили. Оценённые уходят в «Мои оценки», за ними придут следующие.')):r.note||'Топа пока нет: нужен рейтинг. Нажмите «Обучить» или дождитесь умного режима.';
  if(first&&freshKind==='picked')$('f_info').textContent=r.items.length?'Последний отбор, лучшие сверху. Файлы лежат в папке NEIRO_Best/Авто. Ваши 🔥 👍 👎 учат модель, 👎 уберёт фото из папки.':'Здесь пусто: нажмите «🏆 Отобрать лучшие фото».';
  if(first&&freshKind==='doubt')$('f_info').textContent=r.items.length?'Модель сомневается: шанс около 50%. Одна оценка здесь учит больше, чем в топе.':r.note||'Нужен рейтинг: сначала обучите модель.';
  if(r.strict!==undefined){$('f_strict').value=r.strict;$('f_variety').checked=!!r.variety;strictText();
   const u=$('f_sure'),g=r.sure;u.style.display=g&&freshKind==='top'?'block':'none';$('f_strict').disabled=!!(g&&g.on);if(g){$('s_sure').checked=g.on;if(g.on)$('f_strict_t').textContent='Строгость: режим 95%';u.textContent=(g.on?'🎯 Режим 95% включён: прошло '+g.now+' фото, нажмите, чтобы выключить':'🎯 Включить режим 95%: только самые верные')+'. Сейчас жду, что понравится '+Math.round(g.good*100)+'%'+(g.seen?'. На деле понравилось '+g.liked+' из '+g.seen+' последних':'')+'.';u.onclick=async()=>{u.disabled=true;try{await api('/smart',{sure:g.on?0:1});freshOpen('top')}catch(e){$('f_info').textContent='Ошибка связи. Повторите.'}finally{u.disabled=false}}}}
  if(first&&freshKind==='swept'&&r.items.length)$('f_info').textContent='Это я убрал сам. Если фото хорошее, поставьте оценку: оно вернётся на место, а я запомню.';
  if(first&&freshKind==='live'){freshLive=r.live||0;if(r.items.length)$('f_info').textContent='Последние скачанные сверху, новые появляются сами. «Взято съёмкой»: нейросеть этот кадр ещё не смотрела. Ваши оценки сразу идут в учёбу, а сборщик начнёт выбирать по ним сам, без перезапуска.'}
  if(first&&!freshKind&&r.waiting)$('f_info').textContent+=' Ещё проверяю новых: '+r.waiting+'.';
  if(!freshKind&&freshWeak){let w=$('f_weak');if(!w){w=document.createElement('div');w.id='f_weak';$('f_info').after(w)}w.style.cssText='color:#f0a63a;margin:6px 2px;text-decoration:underline';w.textContent='Ещё '+freshWeak+' с баллом ниже '+r.floor+' ➜ искать среди них топ';w.onclick=()=>freshOpen('low')}else if($('f_weak'))$('f_weak').textContent='';
  if(!r.items.length&&freshNext!==null)setTimeout(()=>freshGo(false),50)}catch(e){$('f_info').textContent='Ошибка связи. Повторите.'}finally{freshBusy=false}}
let freshLive=0;
setInterval(async()=>{if(freshKind!=='live'||$('fgrid').style.display!=='block'||freshBusy||!freshLive||document.hidden)return;
 try{const at=freshLive,r=await api('/recent',{kind:'live',since:at});if(freshKind!=='live'||at!==freshLive||!r.n)return;
  if(!document.querySelector('#f_cells>div')){freshOpen('live',true);return}
  const b=$('f_more');b.textContent='⬆ Скачано ещё: '+r.n+'. Показать';b.style.display='block'}catch(e){}},8000);
$('f_more').onclick=()=>freshOpen('live',true);
function strictText(){$('f_strict_t').textContent='Строгость '+$('f_strict').value+'%'}
$('f_strict').oninput=strictText;$('f_strict').onchange=$('f_variety').onchange=async()=>{try{await api('/smart',{strict:$('f_strict').value,variety:$('f_variety').checked?1:0});freshOpen('top',true)}catch(e){$('f_info').textContent='Ошибка связи. Повторите.'}};
function freshOpen(kind,band){if(!band)freshBand='';freshLive=0;$('f_more').style.display='none';$('f_rest').style.display='none';$('f_bands').style.display='none';$('f_tune').style.display=kind==='top'?'flex':'none';$('f_sure').style.display='none';freshKind=kind;$('f_kind').value=kind;$('f_save').style.display=kind==='top'?'block':'none';$('fgrid').style.display='block';$('fgrid').scrollTop=0;$('f_cells').textContent='';$('f_info').textContent='Секунду…';freshNext=0;freshBusy=false;return freshGo(true)}
let takeSeen=null,takeLast=0;
function takeGo(n){takeSeen=takeLast;call('/act',{mode,act:'take',count:Number(n)})}
function takeShow(d){takeLast=d.taken||0;if(takeSeen===null)return;
 if(takeLast!==takeSeen){takeSeen=null;if(![...document.querySelectorAll('.gridbox')].some(g=>g.style.display==='block'))freshOpen('picked')}
 else if(!d.running&&d.state==='Ошибка')takeSeen=null}
$('take_go').onclick=()=>takeGo($('s_take').value);
for(const [n,kind] of [['t_open','top'],['f_open',''],['live_open','live'],['low_open','low'],['u_open','doubt'],['auto_open','auto'],['m_open','mine']])$(n).onclick=()=>{freshF=sieveNew();freshOpen(kind)};
$('f_rest').onclick=async()=>{const b=$('f_rest');b.disabled=true;try{const r=await api('/kept',{ids:freshIds});if(r.done)freshOpen(freshKind);$('f_info').textContent=r.msg;setTimeout(()=>{$('f_info').textContent=r.msg},900)}catch(e){$('f_info').textContent='Ошибка связи. Повторите.'}finally{b.disabled=false}};
$('f_kind').onchange=()=>freshOpen($('f_kind').value);
$('f_save').onclick=async()=>{const b=$('f_save');b.disabled=true;try{const r=await api('/topsave',{ids:freshIds});$('f_info').textContent=r.msg;$('fgrid').scrollTop=0}catch(e){$('f_info').textContent='Ошибка связи. Повторите.'}finally{b.disabled=false}};
$('f_close').onclick=()=>{$('fgrid').style.display='none';details()};
$('fgrid').addEventListener('scroll',()=>{const g=$('fgrid');if(g.scrollTop+g.clientHeight>g.scrollHeight-900)freshGo(false)});
const readyMarks={ok:'✅',warn:'⚠️',bad:'❌',wait:'⏳'};let readyRun=0;
async function readyGo(start){const run=start?++readyRun:readyRun,box=$('r_box');try{const r=await api('/ready',{start});if(run!==readyRun)return;box.textContent='';
  const h=document.createElement('b');h.textContent=r.title||r.msg||'';box.appendChild(h);
  for(const x of r.rows||[]){const d=document.createElement('div');d.style.margin='6px 0';d.textContent=readyMarks[x.mark]+' '+x.name+': '+x.text;
   if(x.todo){const t=document.createElement('div');t.style.color='#b3aa9c';t.textContent='→ '+x.todo;d.appendChild(t)}box.appendChild(d)}
  if(r.wait)setTimeout(()=>{if(run===readyRun&&box.style.display!=='none')readyGo(false)},2000)}catch(e){box.textContent='Ошибка связи. Повторите.'}}
$('r_open').onclick=()=>{const b=$('r_box');if(b.style.display!=='none'){b.style.display='none';return}b.style.display='block';b.textContent='Проверяю…';readyGo(true)};
let stRun=0,stTimer=0,stWait=false,stRows=[],stOrder=[],stEls={};const stOpen=new Set();
const stLinks=on=>stRows.filter(x=>!x.old).flatMap(x=>x.links).filter(l=>!on||l.on).map(l=>l.url);
const mk=(tag,cls,text)=>{const e=document.createElement(tag);if(cls)e.className=cls;if(text!==undefined)e.textContent=text;return e};
async function sitesGo(body){const run=++stRun;clearTimeout(stTimer);let r;
 try{r=await api('/sites',body||{})}catch(e){r={msg:'Ошибка связи. Повторите.'}}
 if(body||r.msg)$('st_msg').textContent=r.msg||'';if(r.rows&&!r.refused&&body&&body.text&&$('st_new').value===body.text)$('st_new').value='';if(run!==stRun)return;
 stTimer=setTimeout(()=>{if(!$('tab_sites').hidden&&!document.hidden)sitesGo()},r.wait?1500:5000);if(!r.rows)return;
 if(stWait&&!r.wait&&!r.msg){const all=r.rows.flatMap(x=>x.links).map(l=>l.check).filter(Boolean);$('st_msg').textContent='Проверила ссылок: '+all.length+', можно качать: '+all.filter(x=>x.mark!=='bad').length+'.'}stWait=r.wait;
 put('st_head',r.head);$('st_undo').hidden=!r.undo;$('st_tip').hidden=!r.advice.length;$('st_plan').hidden=!r.plan;$('st_card').hidden=!r.rows.length;
 $('st_tips').replaceChildren(...r.advice.map(t=>mk('p','',t)));
 if(body&&(body.text||['plan','undo'].includes(body.do)))stOrder=[];   // иначе строки стоят на месте: под пальцем ничего не прыгает
 const at=x=>{const i=stOrder.indexOf(x.site);return i<0?1e6:i};stRows=r.rows.slice().sort((a,b)=>at(a)-at(b));stOrder=stRows.map(x=>x.site);
 const old=stEls;stEls={};const list=stRows.map(x=>{const now=JSON.stringify(x),e=old[x.site];return stEls[x.site]=e&&e.now===now?e:{now,el:siteRow(x)}}).map(e=>e.el),box=$('st_rows');
 if(list.length!==box.children.length||list.some((e,i)=>e!==box.children[i]))box.replaceChildren(...list)}
function siteTick(on,change){const i=mk('input');i.type='checkbox';i.checked=on;i.onchange=()=>change(i.checked);return i}
function siteRow(x){const d=mk('div','st'+(x.on?'':' off')),box=mk('label'),more=mk('details'),head=mk('summary'),cells=mk('dl'),all=x.links.map(l=>l.url);
 const tick=siteTick(x.on,on=>sitesGo({do:'tick',urls:all,on}));tick.setAttribute('aria-label','Качать с '+x.site);tick.indeterminate=x.on&&x.links.some(l=>!l.on);box.appendChild(tick);
 for(const [value,name] of [[x.n,'скачано'],[x.top,'топ'],[x.good,'удачных'],[x.pace,'в минуту']]){const c=mk('div');c.append(mk('dt','',name),mk('dd',name==='в минуту'&&x.live?'now':'',value===null?'–':value.toLocaleString('ru')));cells.appendChild(c)}
 const say=mk('p','say',x.say);say.dataset.mark=x.mark;head.append(mk('b','',(x.loved?'💖 ':'')+x.site),cells,say);if(x.map)head.append(mk('p','say',x.map));more.append(head);if(x.size)more.append(mk('p','',x.size));if(x.more)more.append(mk('p','',x.more));
 x.links.forEach(l=>{const row=mk('div','lnk'),name=mk('span'),c=l.check,rest=[l.size,l.n?'фото: '+l.n:'',l.good===null?'':'удачных '+l.good+' из 100',c===null?'⏳ проверяю…':c?readyMarks[c.mark]+' '+c.text:''].filter(Boolean).join(' · ');
  name.append(l.url.endsWith('/#map')?'🗺 Новое по карте сайта':l.url.replace(/^https?:\\/\\/(www\\.)?/,''));if(rest)name.append(mk('small','',rest));const t=siteTick(l.on,on=>sitesGo({do:'tick',urls:[l.url],on}));t.setAttribute('aria-label','Качать: '+l.url);
  const b=mk('button','','✕');b.hidden=l.url.endsWith('/#map');b.setAttribute('aria-label','Убрать ссылку '+l.url);b.onclick=()=>sitesGo({do:'drop',urls:[l.url]});row.append(t,name,b);more.appendChild(row)});
 if(x.tags.length){const tags=mk('div','tabs');x.tags.forEach(t=>{const b=mk('button','','+ '+(t.mine?'💖 ':'')+t.name+(t.rate===null?'':' · '+t.rate+'%'));b.onclick=()=>sitesGo({do:'tick',urls:[t.url],on:true});tags.appendChild(b)});more.append(mk('p','','Здесь есть теги по вашему вкусу. Нажмите, чтобы качать и их:'),tags)}
 const acts=mk('div','row'),act=(name,go)=>{const b=mk('button','',name);b.onclick=go;acts.appendChild(b)};
 act('Смотреть и лайкать',()=>siteLook(x.links.map(l=>l.url)));act('Топ отсюда',()=>{freshF={...sieveNew(),site:x.site};freshOpen('top')});
 act(x.loved?'Убрать из любимых':'💖 Любимый сайт',async()=>{let m;try{m=(await api('/sitefav',{site:x.site})).msg}catch(e){m='Ошибка связи. Повторите.'}await sitesGo();$('st_msg').textContent=m});
 act('Проверить',()=>sitesGo({do:'check',urls:all}));act('Убрать сайт',()=>sitesGo({do:'drop',urls:all}));more.append(acts);
 more.open=stOpen.has(x.site);more.ontoggle=()=>{more.open?stOpen.add(x.site):stOpen.delete(x.site)};d.append(box,more);return d}
$('st_add').onclick=()=>{const t=$('st_new').value;if(!t.trim()){$('st_new').focus();return}$('st_msg').textContent='Добавляю…';sitesGo({text:t})};
$('s_go').onclick=()=>{const t=$('st_new').value;$('st_msg').textContent='Запускаю…';sitesGo({do:'go',text:t})};
$('st_plan').onclick=()=>sitesGo({do:'plan'});$('st_undo').onclick=()=>sitesGo({do:'undo'});$('st_check').onclick=()=>{sitesGo({do:'check'});$('st_card').scrollIntoView({block:'start'})};
document.addEventListener('visibilitychange',()=>{if(!document.hidden&&!$('tab_sites').hidden)sitesGo()});
const findTags=()=>$('find_q').value.split(',').map(x=>x.trim()).filter(Boolean);
function findMark(){const has=findTags().map(x=>x.toLowerCase());document.querySelectorAll('#find_tags [data-tag]').forEach(b=>{b.className=has.includes(b.dataset.tag.toLowerCase())?'sel':''})}
$('find_q').oninput=findMark;
let findRun=0,findLost=false,findSeen='',findRows=[],findCur='';
function findTabs(){if(!findCur)return;$('v_tabs').replaceChildren(...findRows.map(x=>{const b=document.createElement('button');b.textContent=x.site;b.className=x.site===findCur?'sel':'';b.onclick=()=>findView(x);return b}))}
function findView(x){if(!x){$('v_info').textContent='Это последний из найденных. Новые появятся вверху, пока идёт поиск.';return}
 findCur=x.site;$('v_cells').textContent='';$('v_tags').textContent='';$('sgrid').style.display='block';$('v_find').style.display='';$('v_fno').hidden=!!x.own;findTabs();favLoad();siteStack=[];siteCur=null;siteGo({url:x.url});
 const on=$('v_tabs').querySelector('.sel');if(on)on.scrollIntoView({block:'nearest',inline:'center'})}
function findNext(act){const i=findRows.findIndex(x=>x.site===findCur),site=findCur;findView(findRows[i+1]);if(act)findGo({do:act,site})}
$('v_fnext').onclick=()=>findNext();$('v_fadd').onclick=()=>findNext('add');$('v_fno').onclick=()=>findNext('no');
async function findGo(body){const run=++findRun;$('find_go').disabled=true;let r;
 try{r=await api('/finds',body)}catch(e){if(run===findRun){findLost=true;$('find_msg').textContent='Панель занята и не ответила. Спрошу ещё раз сама, поиск при этом не прерывается.';setTimeout(()=>{if(run===findRun&&$('find_box').style.display!=='none')findGo({})},4000)}return}
 if(r.added.length)sitesGo();if(run!==findRun)return;$('find_head').textContent=r.head;$('find_go').disabled=r.running;$('find_stop').hidden=!r.running;
 if(r.msg||body.do||!r.running||findLost)$('find_msg').textContent=r.msg;findLost=false;if(!r.running&&!r.rows.length)$('find_more').open=true;
 if(r.tags)$('find_tags').replaceChildren(...r.tags.map(t=>{const b=document.createElement('button');b.textContent=t;b.dataset.tag=t;b.onclick=()=>{const has=findTags(),n=has.findIndex(x=>x.toLowerCase()===t.toLowerCase());if(n<0)has.push(t);else has.splice(n,1);$('find_q').value=has.join(', ');findMark()};return b}));
 if(r.tags&&r.tags.length>1){const b=document.createElement('button');b.textContent='Все мои теги';b.onclick=()=>{$('find_q').value=r.tags.join(', ');findMark();if(!$('find_go').disabled)$('find_go').onclick()};$('find_tags').prepend(b)}
 if(body.do==='open'&&!$('find_q').value)$('find_q').value=r.ask;if(r.tags)findMark();$('find_web').hidden=!r.web||r.running;$('find_weba').onclick=()=>window.open(r.web,'_blank','noopener,noreferrer');
 $('find_key').placeholder=r.key?'Ключ сохранён':'Ключ';findRows=r.rows;findTabs();
 if(body.do==='open'&&!$('find_from').value)$('find_from').value=r.given.map(x=>x.url).join('\\n');
 $('find_given').replaceChildren(...(r.given.length?[Object.assign(document.createElement('b'),{textContent:'Сайты, которые вы вставили'})]:[]),...r.given.map(x=>{const d=document.createElement('div');d.style.cssText='margin:6px 0;overflow-wrap:anywhere';d.textContent=readyMarks[x.mark]+' '+x.url.split('://')[1].replace(/\\/$/,'')+': '+x.text;return d}));
 if(document.activeElement!==$('find_goal'))$('find_goal').value=r.goal;$('find_dead').hidden=r.running||!r.dead;
 $('find_go').textContent=r.left&&!r.running?'Искать дальше':'Искать';const w=$('find_why');w.hidden=!r.why.length;w.firstChild.textContent='Почему не подошли: '+r.why.reduce((a,x)=>a+x[1],0);
 w.lastChild.replaceChildren(...r.why.map(x=>{const d=document.createElement('p'),b=document.createElement('b'),s=document.createElement('small');b.textContent=x[1]+' · '+x[0];s.textContent=x[2];s.style.display='block';s.style.overflowWrap='anywhere';d.append(b,s);return d}));
 const now=JSON.stringify(r.rows);if(now!==findSeen){findSeen=now;$('find_rows').replaceChildren(...r.rows.map(findRow))}
 if(r.running)setTimeout(()=>{if(run===findRun&&$('find_box').style.display!=='none')findGo({})},2500)}
function findRow(x){const d=document.createElement('div'),h=document.createElement('b'),t=document.createElement('div'),s=document.createElement('small'),p=document.createElement('div'),row=document.createElement('div');
 d.className='find';h.textContent=x.site;t.textContent=x.text;s.textContent=x.from?'Ссылка нашлась на: '+x.from:'';p.className='shots';
 x.shots.forEach(f=>{const im=document.createElement('img');im.loading='lazy';im.alt='';im.src='/fimg?t='+T+'&f='+encodeURIComponent(f);p.appendChild(im)});
 row.className='row';const btn=(name,cls,go)=>{const b=document.createElement('button');b.textContent=name;b.className=cls;b.onclick=()=>go(b);row.appendChild(b)};
 btn(x.own?'Качать отсюда':'Добавить','yes',b=>{b.disabled=true;findGo({do:'add',site:x.site})});
 btn('Посмотреть','',()=>findView(x));
 if(!x.own)btn('Не надо','',b=>{b.disabled=true;findGo({do:'no',site:x.site})});
 d.append(h,p,t,s,row);return d}
$('find_open').onclick=()=>{const b=$('find_box'),hid=$('tab_sites').hidden;if(hid)$('nav_sites').click();if(!hid&&b.style.display!=='none'){b.style.display='none';return}
 b.style.display='block';findSeen='';$('find_head').textContent='Секунду…';findGo({do:'open'});b.scrollIntoView({block:'start'})};
$('find_go').onclick=()=>{findGo({do:'go',from:$('find_from').value,goal:$('find_goal').value,q:$('find_q').value})};
$('find_q').onkeydown=e=>{if(e.key==='Enter'&&!$('find_go').disabled){e.target.blur();$('find_go').onclick()}};
$('find_paste').onclick=async()=>{let t='';try{t=await navigator.clipboard.readText()}catch(e){}
 if(!t.trim()){$('find_more').open=true;$('find_from').value='';$('find_from').focus();$('find_msg').textContent='Браузер не дал прочитать скопированное. Вставьте его в поле ниже и нажмите «Искать».';return}
 findGo({do:'go',paste:t,q:$('find_q').value,goal:$('find_goal').value})};
$('find_keyok').onclick=()=>{findGo({do:'key',key:$('find_key').value});$('find_key').value=''};
$('find_again').onclick=()=>findGo({do:'again'});$('find_goal').onchange=()=>findGo({goal:$('find_goal').value});
$('find_stop').onclick=()=>findGo({do:'stop'});
let savedNext=0,savedBusy=false;
async function savedGo(first){if(savedBusy||savedNext===null)return;savedBusy=true;try{const r=await api('/saved',{from:savedNext});savedNext=r.next;
  if(first)$('d_cells').textContent='';r.items.forEach(id=>{const d=document.createElement('div'),im=document.createElement('img');im.loading='lazy';im.src='/img?t='+T+'&id='+id+'&s=360';d.appendChild(im);
   d.onclick=()=>{$('zoom').firstChild.src='/img?t='+T+'&id='+id;$('zoom').style.display='block'};$('d_cells').appendChild(d)});
  $('d_info').textContent=r.total?'Скачано фото: '+r.total+'. Новые сверху, нажмите, чтобы увеличить.':'Пока ничего не скачано.'}catch(e){$('d_info').textContent='Ошибка связи. Повторите.'}finally{savedBusy=false}}
$('d_open').onclick=()=>{savedNext=0;$('dgrid').style.display='block';savedGo(true)};$('d_close').onclick=()=>{$('dgrid').style.display='none';details()};
$('dgrid').addEventListener('scroll',()=>{const g=$('dgrid');if(g.scrollTop+g.clientHeight>g.scrollHeight-900)savedGo()});
$('zoom').onclick=()=>{$('zoom').style.display='none'};
$('v_close').onclick=()=>{siteRun++;siteBusy=false;findCur='';$('v_find').style.display='none';$('sgrid').style.display='none';details()};
setInterval(async()=>{const w=[...document.querySelectorAll('#v_cells div')].filter(d=>d.dataset.state==='wait');
 if(!w.length||siteBusy)return;try{const r=await api('/sitestate',{ids:w.map(d=>+d.dataset.id)});
  w.forEach(d=>{const s=r.states[d.dataset.id];if(s&&s[0]!=='wait')siteSet(d,s[0],s[1])})}catch(e){}},1500);
let smartLoaded=false;
function smartShow(m){$('smart_text').textContent=m.text;if(smartLoaded)return;smartLoaded=true;
 for(const k of ['speed','count','tags','hours','total','take','floor','gate'])$('s_'+k).value=m.settings[k];$('s_sure').checked=!!m.settings.sure;$('s_bulk').checked=!!m.settings.bulk}
function smartRead(){return {speed:$('s_speed').value,count:$('s_count').value,tags:$('s_tags').value,hours:$('s_hours').value,total:$('s_total').value,take:$('s_take').value,floor:$('s_floor').value,gate:$('s_gate').value,bulk:$('s_bulk').checked?1:0}}
async function smartSend(){if(!smartLoaded)return;try{await api('/smart',smartRead())}catch(e){$('smart_text').textContent='Ошибка связи. Повторите.'}}
for(const k of ['speed','count','tags','hours','total','take','floor','gate','bulk'])$('s_'+k).onchange=smartSend;
$('s_sure').onchange=async()=>{const on=$('s_sure').checked;try{await api('/smart',{sure:on?1:0})}catch(e){$('s_sure').checked=!on;$('smart_text').textContent='Ошибка связи. Повторите.'}};
$('s_stop').onclick=()=>call('/act',{mode,act:'harvest-stop'});
try{$('b_bad').checked=localStorage.getItem('neiro_rest_bad')==='1'}catch(e){}
$('b_bad').onchange=()=>{try{localStorage.setItem('neiro_rest_bad',$('b_bad').checked?'1':'0')}catch(e){}bestLabel()};
let bestShown=[];
let bestF=sieveNew();
function bestLabel(){const bad=$('b_bad').checked;$('b_ok').disabled=!bestShown.length&&!bestMore;
 $('b_ok').textContent=bestMore?'Показать остальные фото':bad?'Дальше ➡ (нескачанные = 👎)':'Дальше ➡'}
let bestMore=false;
async function grabIt(id,done){try{const r=await api('/grab',{id});done(r)}catch(e){done({on:null,msg:'Ошибка связи. Нажмите ещё раз.'})}}
function bestDraw(r){bestShown=r.items.map(x=>x.id);bestMore=!!r.more;sieveDraw($('b_sieve'),r.sieve,bestF,()=>bestGo('/best',{}),t=>{$('b_info').textContent=t});const box=$('b_cells');box.textContent='';
 r.items.forEach(x=>{const d=document.createElement('div');d.dataset.id=x.id;let wait=false;
  const im=document.createElement('img');im.src='/img?t='+T+'&id='+x.id+'&s=360';im.loading='lazy';d.appendChild(im);
  if(x.chance!==null&&x.chance!==undefined){const i=document.createElement('i');i.textContent='≈'+x.chance+'%';d.appendChild(i)}
  d.appendChild(originDraw(x));
  d.onclick=()=>{if(wait)return;wait=true;d.style.opacity=.5;
   grabIt(x.id,r=>{wait=false;d.style.opacity=1;if(r.on!==null)d.classList.toggle('on',r.on);$('b_info').textContent=r.msg})};box.appendChild(d)});
 $('b_info').textContent=r.msg||'Нажмите на фото: оно сразу скачается в NEIRO_Best и засчитается как лайк. Нажмите ещё раз, чтобы отменить. % = шанс, что понравится.';
 bestLabel();$('bgrid').scrollTop=0}
async function bestGo(path,body){$('b_info').textContent='Секунду…';$('b_ok').disabled=true;
 try{bestDraw(await api(path,{...body,...bestF}))}catch(e){$('b_info').textContent='Ошибка связи. Повторите.';$('b_ok').disabled=false}}
$('best_pick').onclick=()=>{bestF=sieveNew();$('bgrid').style.display='block';bestGo('/best',{})};
$('b_close').onclick=()=>{$('bgrid').style.display='none';details()};
$('b_all').onclick=()=>bestGo('/bestsave',{chosen:bestShown,shown:bestShown});
$('b_ok').onclick=()=>{if(bestMore)bestF.all=true;const bad=$('b_bad').checked;bestGo(bad?'/bestsave':'/best',{shown:bestShown,rest_bad:bad})};
$('grab_btn').onclick=()=>{if(!cur)return;const c=cur;grabIt(c.id,r=>{$('msg').textContent=r.msg;
 if(cur===c&&r.on!==null)$('grab_btn').textContent=r.on?'✅ Скачано (нажмите, чтобы отменить)':'⬇ Скачать это фото'})};
$('p_btn').onclick=async()=>{await smartSend();call('/act',{mode,act:'pilot-toggle'})};
$('n_btn').onclick=()=>call('/act',{mode,act:'night-toggle',hour:$('n_hour').value});
$('autotrain_btn').onclick=()=>call('/act',{mode,act:'autotrain-toggle'});
$('h_find').onclick=()=>call('/act',{mode,act:'tags-find',links:stLinks(true).join(' ')});
$('h_tag_all').onclick=()=>{tagChecks().forEach(c=>c.checked=true);tagCount()};
$('h_tag_none').onclick=()=>{tagChecks().forEach(c=>c.checked=false);tagCount()};
$('h_tag_top').onclick=()=>{tagChecks().forEach((c,i)=>c.checked=i<20);tagCount()};
$('h_tag_taste').onclick=()=>{const boxes=tagChecks();boxes.forEach(c=>c.checked=c.dataset.liked==='1');
 if(!boxes.some(c=>c.checked))$('h_tag_n').textContent='Пока нет тегов, которые вам нравятся: оцените фото из парсера (теги сохраняются сами).';
 else tagCount()};
$('h_tag_mine').onclick=()=>{const boxes=tagChecks();boxes.forEach(c=>c.checked=c.dataset.mine==='1');
 if(!boxes.some(c=>c.checked))$('h_tag_n').textContent='Любимых тегов пока нет: нажмите 🤍 рядом с тегами, которые вам нравятся.';
 else tagCount()};
$('h_go_tags').onclick=()=>{const idx=tagChecks().filter(c=>c.checked).map(c=>Number(c.dataset.i));
 if(!idx.length){$('h_tag_n').textContent='Отметьте хотя бы один тег.';return}
 call('/act',{mode,act:'harvest',tag_idx:idx,exact:true,count:Number($('s_count').value),per_tag:0,speed:$('s_speed').value,after:true})};
$('best_top').onchange=()=>call('/next',{mode:'best',best_top:Number($('best_top').value)});
$('best_auto').onchange=()=>call('/next',{mode:'best',best_auto:$('best_auto').checked});
$('best_scope').onchange=()=>call('/next',{mode:'best',best_scope:$('best_scope').value});
$('liked_search').onclick=()=>{
 const name=$('train_from').value||'Liked';
 if(!name){$('msg').textContent='Сначала выбери папку с лайками.';return}
 if(!confirm('Использовать только папку '+name+' как эталон твоих лайков? Старые оценки и дизлайки будут проигнорированы.'))return;
 mode='liked';$('job').textContent='⏳ Запускаю отдельный поиск по лайкам…';
 call('/act',{mode,act:'liked-search',name}).then(()=>working=true);
};
$('select_number').onclick=()=>{
 const n=Number($('train_number').value), folders=[...$('train_from').options].slice(1);
 if(!Number.isInteger(n)||n<1||n>folders.length){$('msg').textContent='Нет папки с таким номером.';return}
 $('train_from').value=folders[n-1].value;
 $('msg').textContent='Выбрана папка №'+n+': '+folders[n-1].text;
};
for(const [id,label,word] of [['as_like','like','лайки'],['as_dislike','dislike','дизлайки']])
 $(id).onclick=()=>{const name=$('train_from').value;
  if(!name){$('msg').textContent='Сначала выберите папку.';return}
  if(confirm('Добавить до 300 случайных фото из '+name+' как '+word+'? Кнопку можно нажимать снова: каждый раз добавится следующая порция.'))
   call('/act',{mode,act:'folder',name,label}).then(()=>working=true)};
document.addEventListener('click',e=>{const b=e.target.closest('button');if(!b)return;
 if(b.id.startsWith('as_')||b.id.startsWith('nav_'))return;
 if(b.id=='teach'||b.id=='fix'||b.id=='best_mode'||['v_all','v_liked','v_disliked'].includes(b.id)){
  mode=b.id=='best_mode'?'best':b.id;call('/next',{mode})}
 else if(b.id=='prev_btn')call('/nav',{mode,dir:-1});
 else if(b.id=='next_btn')call('/nav',{mode,dir:1});
 else if(b.id=='undo')call('/undo',{mode});
 else if(b.dataset.act==='new-round')call('/act',{mode,act:'new-round'});
 else if(b.dataset.act){$('job').textContent='⏳ Запускаю…';
  call('/act',{mode,act:b.dataset.act,scope:$('best_scope').value}).then(()=>working=true)}
 else if(b.dataset.s!==undefined&&cur)call('/rate',{mode,id:cur.id,score:b.dataset.s})});
$('min_score').value=String(minScore);
$('min_score_value').textContent=minScore.toFixed(1);
$('min_score').oninput=()=>{$('min_score_value').textContent=Number($('min_score').value).toFixed(1)};
$('min_score').onchange=()=>{minScore=Number($('min_score').value);call('/next',{mode,min_score:minScore})};
detailsReady=true;details();poll();
</script></html>"""


def auto_aware(method):
    """Запрос с mode="auto": внутри работает обычный режим очереди (teach/best), а ответ
    выбирает этап авто-цикла заново."""
    def wrapper(self, data):
        if data.get("mode") != "auto":
            return method(self, data)
        inner = self.mode if self.mode in ("teach", "best", "fix") else "teach"
        self._auto_req = True
        try:
            return method(self, dict(data, mode=inner))
        finally:
            self._auto_req = False
    wrapper.__name__ = method.__name__
    return wrapper


class Panel:
    """Состояние панели. Всё долгое выполняется в отдельном потоке."""

    def __init__(self, app, args, lazy=False):
        self.app, self.args = app, args
        self.session = app.store.next_session()
        self.model = load_model(app.store)
        self.queue, self.mode, self.history = [], None, []
        self.items, self.counter, self.rated, self.dirty = {}, 0, 0, False
        self.seen_best = set()
        self.min_score = max(0.0, min(10.0, float(app.store.get("panel_min_score", 8.0))))
        self.top_total, self.top_flow = 0, iter(())        # сколько фото прошло в «Топ» при последнем показе и ещё не показанные
        self._twins = (set(), set(), set())       # (учтённые оценки, копии оценённых, проверенные отпечатки)
        self._site_cache, self._sieve_cache, self._counts = (0.0, {}, None), (None, 0.0, None), {}
        self._home_cache, self._trainer = (0.0, {}), (0.0, {})
        score_data = app.store.get("scores") or {}
        self.scores = (score_data.get("s", {}) if self.model and
                       score_data.get("stamp") == self.model.d.get("stamp")
                       and score_data.get("sv") == SCORE_VERSION else {})
        self.harvest = None
        self.best_scope = app.store.get("best_scope", "folder")
        self.best_top = int(app.store.get("best_top", 0) or 0)
        self.best_auto = bool(app.store.get("best_auto", True))   # топ без жёсткого порога
        self.browse_pos, self.browse_total, self.reviewed = 0, 0, 0
        self.job_act, self.scores_attempt, self.scores_incomplete = "", None, False
        self.worker, self.pending, self.waiting = None, False, []
        self.autotrain_on = bool(app.store.get("autotrain_on", True))   # кнопка «Автообучение» в панели
        self.plain, self.learned, self.learn_timer = (None, None), {}, None      # мгновенная поправка баллов
        self.tag_list, self.tags_rev = [], 0
        self.after_harvest = False
        self.thumbs_proc, self.thumbs_out = None, None
        self.harvest_last, self.judge_test, self.probes = "", None, {}
        self.finder, self._finds = None, (0, {})
        self._site_table, self._sites_before = (0.0, 0.0, None, None), None      # страница «Сайты»
        self.fast_left, self.fast_asked, self.fast_tried, self.fast_seen = None, False, False, 0.0
        self._tag_cache = None
        # номера фото на экранах не повторяются и после перезапуска: ответ со старой страницы не попадёт на чужое фото
        self.grid_items, self.grid_serial, self.grid_done = {}, int(time.time() * 1000), []
        self.smart_on, self.smart_note = bool(app.store.get("smart_on", False)), ""
        self.harvest_missed()
        state = self.smart_get()
        if self.smart_on and state.get("pilot") and state.get("dry", 0) < NIGHT_DRY:      # новое ещё есть: после перезапуска не ждём часами
            self.smart_set(harvest_next=min(state.get("harvest_next", 0), time.time() + NIGHT_REST))
        self.last_user, self.best_items = 0.0, {}
        self.saved_items = {}                 # сетка «Скачанные»
        self.recent_items = {}                # сетка «Новые фото»
        self.live_queue, self.live_bands, self.live_files, self._usual_ts = [], [], (0.0, []), 0.0
        self.gallery_todo = []                    # что переехало: об этом скажем галерее телефона
        self.fresh_queue, self.low_queue, self.kept_queue, self.mine_queue, self.low_bands = [], [], [], [], []
        self.fresh_weak = self.fresh_waiting = 0
        self._tag_files = (0.0, {}, {})
        self._maps, self.map_proc, self.count_wait = {}, None, []      # карты сайтов; кто сейчас считает, сколько там съёмок, и кто ждёт
        self.sweep_items, self.sweep_queue = {}, []      # сетка «Уборка папки»
        self.lesson_on, self.best_opened = False, time.time()
        self.versus, self.versus_queue, self.versus_refs, self.versus_rows = {}, [], None, {}      # режим «Сравнение»
        self.sweep_moves = []                     # что автоуборка нашла, но ещё не перенесла
        self._swept, self.sweep_rest = {}, 0      # что уборка прочитала из самих файлов и сколько ещё не успела
        self.lock, self.born = threading.Lock(), time.time()      # замок держит сервер, пока отвечает на кнопку
        self.later = False                        # сервер: итог задачи готовится в стороне, кнопки его не ждут
        self.loading, self.loaded = False, None
        self.front = 0                            # сколько первых в очереди поставили вы сами
        self.taking, self.took = "", None         # «Отобрать» прямо сейчас, без очереди
        self.ready, self.pool_kept, self.settings_rev = None, None, 0      # «готовые экраны»
        self._rated_index, self._journals, self._thumbs = None, (0.0, {}), set()
        self.light = False                        # ответ кнопке без тяжёлых подробностей
        self.check_items = {}                 # сетка «Перепроверить мои оценки»
        self.mirror, self.mirror_queue = {}, []     # «Проверить себя»
        # «Супер-обучение»: лента фото, те из них, что уже на странице, последние ответы для «Отменить», записанные ответы
        self.super_line, self.super, self.super_past, self.super_keys = [], {}, [], collections.deque(maxlen=400)
        self.super_model, self.super_skip, self.super_dry, self.super_eyes, self.super_scale = None, set(), None, None, None
        try:
            self.tag_info()                          # поправки за теги (если они проверены) — до первых прогнозов
        except Exception:
            pass
        try:
            saved = json.loads((Path(app.db_path).parent / "tags.json").read_text(encoding="utf-8"))
            self.tag_list, self.tags_rev = list(saved.get("tags", []))[:5000], 1
        except (OSError, ValueError, AttributeError):
            pass
        self.done, self.fresh = "", False
        # Cache folder counts once; /next is called after every photo.
        # В реальном сервере (lazy) обход диска идёт в фоне: панель открывается сразу.
        self._folders_new = None
        if lazy:
            cached = app.store.get("folder_rows") or []
            self.folder_rows = [tuple(row) for row in cached]
            threading.Thread(target=self._refresh_folders, daemon=True).start()
        else:
            self.folder_rows = self.scan_folders()

    def _refresh_folders(self):
        try:
            self._folders_new = self.scan_folders()
        except Exception as exc:                   # инвентаризация не критична
            print(yellow(f"Список папок: {exc}"))

    def adopt_folders(self):
        """Забрать результат фонового обхода диска (из потока HTTP, под lock)."""
        if self._folders_new is not None:
            self.folder_rows, self._folders_new = self._folders_new, None
            self.app.store.put("folder_rows", [list(row) for row in self.folder_rows])

    # ── фоновые задачи (отдельный процесс: панель не тормозит) ──
    def busy(self):
        return self.worker is not None and self.worker.poll() is None

    def start(self, act, extra=(), hand=False):
        """hand: кнопку нажали вы. Такая задача встаёт впереди того, что автопилот затеял сам."""
        if self.busy() or self.pending:
            if hand and (act, extra) in self.waiting[self.front:]:
                self.waiting.remove((act, extra))
            if (act, extra) not in self.waiting:
                self.waiting.insert(self.front if hand else len(self.waiting), (act, extra))
                self.front += hand
                if self.job_act in VEC_JOBS or hand and self.job_act == "scan" and act != "scan":
                    self.app.store.put("hurry", True)     # порция закончится на ближайшем фото, а не через 10 минут
            return f"Сейчас идёт {JOB_NAMES.get(self.job_act, 'другая задача')}. Ваша задача следующая."
        a = self.args
        command = [sys.executable, str(Path(__file__).resolve()), "job",
                   "--act", act, "--db", a.db, "--home", str(self.app.home),
                   "--source", str(self.app.source),
                   "--threshold", str(self.min_score), "--workers", str(a.workers)]
        if a.liked_from:
            command += ["--liked", a.liked_from]
        if self.app.vision_model.is_file():       # та же модель, что выбрала панель
            command += ["--vision-model", str(self.app.vision_model)]
        command += list(extra)
        self.app.status_file.write_text("Начинаю", encoding="utf-8")
        self.app.store.put("job_done", "Задача прервана, нажмите ещё раз.")
        self.app.store.put("hurry", None)
        self.worker = subprocess.Popen(command, stdin=subprocess.DEVNULL)
        if act in ("train", "train-quick", "self"):
            self.app.store.put("autotrain_n", self.app.store.db.execute(
                "SELECT COUNT(*) FROM ratings").fetchone()[0])
        self.pending, self.job_act = True, act
        return ""

    def load_aside(self):
        """Прочитать новую модель и баллы в своём потоке: на телефоне это секунды, и кнопки раньше их ждали."""
        try:
            store = Store(self.app.db_path)
            try:
                self.loaded = (load_model(store), load_scores(store))
            finally:
                store.db.close()
        except Exception as exc:
            print(yellow(f"Итог задачи прочитаю ещё раз: {str(exc)[:120]}"))
            self.loaded = ()

    def collect(self):
        """Фоновый процесс закончил: забираем новую модель и прогнозы."""
        if self.took is not None:                 # «Отобрать» закончился
            self.done, self.took = self.took, None
            self.take_note()
        if self.pending and not self.busy():
            if self.later and self.loaded is None:
                if not self.loading:
                    self.loading = True
                    threading.Thread(target=self.load_aside, daemon=True).start()
                return
            found, self.loaded, self.loading = self.loaded or (), None, False
            self.pending = False
            if self.job_act in ("scan", "import", "folder"):
                threading.Thread(target=self._refresh_folders, daemon=True).start()
            self.done = self.app.store.get("job_done", "")
            self._tag_cache = None            # скан мог принести новые теги
            self.model, self.scores = found or (load_model(self.app.store), load_scores(self.app.store))
            self.fresh = True
            if self.after_harvest and self.job_act == "scores":
                self.after_harvest = False
                self.make_thumbs()
            self.smart_collect()
            follow = self.circle_advance()
            if follow:
                self.waiting.insert(0, follow)
            if self.waiting:
                cut, self.front = self.job_act, max(0, self.front - 1)
                hurried = bool(self.app.store.get("hurry"))
                self.start(*self.waiting.pop(0))
                if cut == "scan" and hurried:     # скан уступил вашей кнопке: досмотрит после неё
                    self.start("scan")
            else:
                self.autotrain()              # пока шло обучение, накопились новые оценки

    # ── «Готовые экраны»: тяжёлые списки считаются заранее и в стороне, кнопка только показывает ──
    @contextlib.contextmanager
    def aside(self):
        """Двойник панели со своим соединением с базой: считает долгое, пока настоящая отвечает на кнопки."""
        twin = copy.copy(self)
        twin.app = copy.copy(self.app)
        twin.app.store = Store(self.app.db_path)
        try:
            yield twin
        finally:
            twin.app.store.db.close()

    def ready_make(self):
        """Посчитать всё, что открывается дольше мгновения: топ, спорные, новые фото, урок."""
        began = time.time()
        with self.aside() as twin:
            made = {"rev": twin.settings_rev, "model": twin.model, "scores": twin.scores}
            twin.ready, twin.versus_refs, twin.pool_kept = None, None, twin.taste_pool()
            top = twin.top_items()
            made["top"] = top + list(itertools.islice(twin.top_flow, 2 * TOP_SHOW))
            made["top_about"] = (twin.top_sieve, twin.top_bands, twin.top_total)
            made["doubt"] = twin.top_items(True)
            made["low"] = twin.missed_pool(30)
            checks = twin.super_checks(SUPER["check"])
            made["versus"] = twin.versus_pools(LESSON_NEW, LESSON_TOP + LESSON_NEW + 20, True)
            for item in itertools.chain(made["versus"][0], made["versus"][1][:LESSON_TOP + LESSON_NEW]):
                item["near"] = twin.versus_near(item)
            twin.pool_kept = None
            twin.fresh_fill({})
            made["fresh"] = {name: getattr(twin, name) for name in self.FRESH}
            kept = twin.kept_rows("auto")[0]
            twin.journal_rows(fresh=True)
            self._journals, self._twins = twin._journals, twin._twins
        fresh, best = made["versus"]
        lesson = [x for n in range(4) for x in best[3 * n:3 * n + 3] + fresh[n:n + 1]][:12]
        made["thumbs"] = ([(i["path"], 1000) for i in lesson[:4]] + [(i["path"], 360) for i in made["top"][:TOP_SHOW]]
                          + [(n["path"], 360) for i in lesson for n in i.get("near") or ()] + [(i["path"], 1000) for i in lesson[4:]]
                          + [(i["path"], 1000) for i in checks + made["low"][:SUPER["low"]] + made["doubt"][:SUPER["doubt"]]]
                          + [(path, 360) for path in made["fresh"]["fresh_queue"][:30]] + [(row[2] or row[1], 360) for row in kept[:30]]
                          + [(i["path"], 360) for i in made["doubt"] + made["top"][TOP_SHOW:2 * TOP_SHOW]])
        made["ts"] = time.time()
        made["took"] = made["ts"] - began
        self.ready = made
        return made

    def ready_round(self, stop=lambda: False):
        """Один заход фонового потока: что-то изменилось, пересчитать списки; потом заготовить миниатюры первых экранов."""
        made, now = self.ready, time.time()
        if not self.model or not self.scores:
            return
        active = now - self.last_user < 600
        fine = made and made["scores"] is self.scores and made["rev"] == self.settings_rev and not made.get("used")
        if not fine and (not made or now - made["ts"] >= (max(READY_REST, 4 * made["took"]) if active else READY_IDLE)):
            made = self.ready_make()
        cache = self.app.db_path.parent / "thumbs"
        for path, side in made["thumbs"] if made else ():
            if stop() or self.scores is not made["scores"] and time.time() - made["ts"] > max(READY_REST, 4 * made["took"]):
                return
            if (path, side) in self._thumbs:
                continue
            with contextlib.suppress(Exception):      # не открылось: скажет сам показ
                if not thumb_file(cache, path, side).exists():
                    cached_jpeg(cache, path, side)
            if len(self._thumbs) > 20000:
                self._thumbs.clear()
            self._thumbs.add((path, side))

    def ready_for(self, data):
        """Готовый расчёт, если он подходит к запросу: без фильтров, с теми же настройками, не слишком старый."""
        made = self.ready
        if (not made or not self.model or not self.scores or made["rev"] != self.settings_rev
                or any(data.get(key) for key in ("site", "tag", "mine", "band", "all")) or data.get("order") not in (None, "", "new", "best")
                or made["scores"] is not self.scores and time.time() - made["ts"] > READY_OLD):
            return None
        return made

    def ready_items(self, rows):
        """Без фото, оценённых после подсчёта, с нынешними баллами."""
        rated, out = self.rated_index(), []
        for item in rows:
            guess = self.scores.get(item["path"])
            if guess and not rated.near(item["dhash"]):
                out.append({**item, "score": guess[0]})
        return out

    def rated_index(self):
        """Поиск копий среди оценённых фото. Пересчитывается, только когда оценки изменились; менять его нельзя."""
        codes, found = set(rated_hashes(self.app.store)), self._rated_index
        if found is None or not found.exact <= codes:      # оценку отменили
            found = HashIndex(codes)
        else:
            for code in codes - found.exact:
                found.add(code)
        self._rated_index = found
        return found

    def learn_soon(self):
        """Поставлена оценка: через две секунды похожие фото получат поправку. Серия оценок считается один раз."""
        if self.model and self.scores and not self.learn_timer:
            self.learn_timer = threading.Timer(2.0, self.learn_now)
            self.learn_timer.daemon = True
            self.learn_timer.start()

    def learn_quiet(self):
        """То же в «Супер-обучении», где ответы идут подряд: поправка подождёт паузы."""
        if self.model and self.scores:
            if self.learn_timer:
                self.learn_timer.cancel()
            self.learn_timer = threading.Timer(SUPER_QUIET, self.learn_now)
            self.learn_timer.daemon = True
            self.learn_timer.start()

    def learn_now(self):
        """Пересчитать баллы похожих фото по оценкам, которых в обучении ещё не было."""
        self.learn_timer = None
        model, began = self.model, time.time()
        if not model or not self.app.db_path.is_file():
            return 0
        try:
            store = Store(self.app.db_path)       # своё соединение: панель в это время отвечает дальше
            try:
                fresh = Fresh(model, store)
                codes = {path: int(code, 16) for path, code in store.db.execute("SELECT path,dhash FROM photos WHERE dhash!=''")} if fresh.sides else {}
            finally:
                store.db.close()
            shown = self.scores
            plain = self.plain[1] if self.plain[0] is shown else shown       # поправка считается от балла модели, а не от прошлой поправки
            moves = fresh.shifts(dict.fromkeys(codes[path] for path in plain if path in codes)) if fresh.sides else {}
            moved = {path: (clamp(row[0] + moves[codes[path]]), row[1]) for path, row in plain.items()
                     if abs(moves.get(codes.get(path), 0.0)) >= 0.05}
            if self.scores is not shown or self.model is not model:
                return 0                          # пока считали, закончилось обучение: в нём оценки уже есть
            if moved or plain is not shown:
                self.scores = {**plain, **moved}
                self.plain = (self.scores, plain)
            self.learned = {"n": fresh.count, "moved": len(moved), "ts": time.time(), "took": round(time.time() - began, 1)} if fresh.count else {}
            return len(moved)
        except Exception as exc:
            print(yellow(f"Мгновенная поправка не вышла: {str(exc)[:120]}"))
            return 0

    def learned_line(self):
        """Что модель уже поняла из последних оценок, не дожидаясь обучения."""
        if not self.learned.get("moved") or self.plain[0] is not self.scores:
            return ""
        return f"⚡ Ваши новые оценки ({self.learned['n']}) уже учтены: поправила балл у {self.learned['moved']} похожих фото."

    def autotrain_info(self):
        """Состояние кнопки «Автообучение»: включено ли и когда следующее дообучение."""
        if not self.autotrain_on:
            return {"on": False, "text": "🤖 Автообучение: ВЫКЛ · нажмите, чтобы включить"}
        if not self.model:
            return {"on": True, "text": "🤖 Автообучение: ВКЛ · первая модель создаётся после 30 оценок"}
        if self.busy() and self.job_act in ("train", "train-quick", "self"):
            return {"on": True, "text": "🤖 Автообучение: ВКЛ · сейчас идёт обучение"}
        if self.mode in ("best", "fix"):
            return {"on": True, "text": "🤖 Автообучение: ВКЛ · на паузе в «Лучших», продолжится в «Оценивать»"}
        store = self.app.store
        total = store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        since_stamp = store.db.execute("SELECT COUNT(*) FROM ratings WHERE ts>?",
                                       (taught(self.model),)).fetchone()[0]
        gap = retrain_gap(total)
        left = max(gap - since_stamp, gap - (total - int(store.get("autotrain_n", 0) or 0)), 0)
        return {"on": True, "text": f"🤖 Автообучение: ВКЛ · следующее через {left} оценок" if left else
                "🤖 Автообучение: ВКЛ · запускается"}

    def autotrain(self):
        """Сама запускает быстрое дообучение, когда набралось достаточно новых оценок.

        Раньше обучение шло только при «оценок кратно 40» и пропадало, если в этот момент
        что-то работало. Теперь считаем новые оценки с прошлого обучения, а после каждого
        задания проверяем накопленное. Задания идут строго по одному."""
        self.learn_soon()
        if not self.autotrain_on:
            return False                      # выключено кнопкой «Автообучение»
        busy = self.busy() or self.pending
        if self.waiting or not self.model or busy and self.job_act not in VEC_JOBS:
            return False                      # первую модель создаёт auto_stage/«Обучить»
        if self.rush(time.time()):
            return False                      # быстрая нейросеть вот-вот будет готова: её обучение учтёт и эти оценки
        if self.mode in ("best", "fix"):
            return False                      # в «Лучших» обучение стоит; продолжится в режиме «Оценивать»
        store = self.app.store
        total = store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        since_stamp = store.db.execute("SELECT COUNT(*) FROM ratings WHERE ts>?",
                                       (taught(self.model),)).fetchone()[0]
        gap = retrain_gap(total)
        # второе условие защищает от бесконечных перезапусков, если обучение не удалось
        if since_stamp < gap or total - int(store.get("autotrain_n", 0) or 0) < gap:
            return False
        self.start("train-quick")
        return True

    # ── сбор фото с сайтов (отдельный процесс, базу не трогает: можно параллельно с обучением) ──
    HARVEST_LINKS = 5000

    def judge_conf(self, folder):
        """Настройки отбора до скачивания или None: выключен, модель слабая или её нейросеть здесь не работает."""
        settings = self.smart_settings()
        data = self.model.d if self.model else {}
        if not settings["gate"] or (data.get("metrics") or {}).get("pairs", 0) < FLOOR_PAIRS:
            return None
        has = lambda key: bool((judge_model(data, key).get(key) or {}).get("share"))
        net = ("emb2" if has("emb2") and Path(self.app.vision_model).is_file() else
               "emb" if has("emb") and self.big_installed() else "")
        if not net and (has("emb") or has("emb2")):
            return None                                   # без нейросети эта модель судила бы вслепую
        return {"panel": str(Path(__file__).resolve()), "db": str(self.app.db_path), "net": net,
                "vision": str(self.app.vision_model), "gate": settings["gate"], "floor": settings["floor"],
                "bulk": bool(settings["bulk"]),
                "vectors": str(Path(folder) / JUDGED_FILE)}

    def fast_missing(self):
        """Быстрая нейросеть могла бы судить при сборе, но в модель ещё не вошла: (посмотрено оценённых, сколько нужно) или None."""
        data, store = self.model.d if self.model else {}, self.app.store
        if (not (data.get("emb") or {}).get("share") or (judge_model(data, "emb2").get("emb2") or {}).get("share")
                or not Path(self.app.vision_model).is_file()):
            return None
        seen, total = store.db.execute(
            "SELECT COUNT(CASE WHEN dhash IN (SELECT dhash FROM %s WHERE length(vec)>0) THEN 1 END), COUNT(*) FROM ratings"
            % PHONE_TABLES[phone_view(store)]).fetchone()
        return seen, vectors_needed(total)

    def rush(self, now, fresh=False):
        """Судит сильная нейросеть, а быстрая ещё не насмотрелась: её просмотр важнее скана и дообучения.

        Иначе человек ставит оценки, каждые 40 запускают обучение, и просмотр не кончается часами."""
        if fresh:
            self.fast_left = self.fast_missing()
        state = self.smart_get()
        if (not self.smart_on or not self.fast_left or self.fast_left[0] >= self.fast_left[1]
                or self.night().get("stage") or now < state.get("vision_next", 0)
                or (self.app.store.get("phone_vec") or {}).get("rated") == 0):      # оценённые на телефоне кончились: смотреть нечего
            return False
        if now - state.get("rush_ts", 0) >= RUSH_AGAIN:
            self.smart_set(rush_ts=now)
            return True
        return now - state["rush_ts"] < RUSH_MAX

    def fast_line(self):
        """Как идёт подготовка быстрой нейросети, если при сборе судит сильная."""
        now, state = time.time(), self.smart_get()
        if now - self.fast_seen > 15:
            self.fast_seen, self.fast_left = now, self.fast_missing()
        if not self.fast_left:
            return ""
        have, need = self.fast_left
        trouble = (self.app.store.get("vectors_trouble") or {}).get("emb2")
        if have >= need and trouble:
            return f"⚠ Быстрая посмотрела {have} оценённых фото, но обучить её не вышло: {trouble}"
        if have >= need:
            return f"Быстрая уже посмотрела {have} оценённых фото, осталось обучение: потом начнёт судить она."
        if now < state.get("vision_next", 0) and state.get("vision_error"):
            cut = state["vision_error"].startswith("Задача прервана")
            return (f"Быстрая посмотрела {have} из {need} нужных фото. " + (
                "Android закрыл подготовку, закройте лишние приложения. " if cut else f"Подготовка не вышла: {state['vision_error'][:80]} ")
                + f"Продолжу {day_time(state['vision_next'])}.")
        vectors = self.app.store.get("phone_vec") or {}
        if vectors.get("rated") == 0:
            return f"Быстрая посмотрела все {have} оценённых фото, что есть на телефоне, а нужно {need}: оценивайте дальше."
        speed = vectors.get("speed") or 0
        return (f"Готовлю быструю: посмотрела {have} из {need} нужных фото"
                + (f", осталось {how_long((need - have) * speed)}" if speed else "") + "." + ("" if self.smart_on else " Включите автопилот."))

    def judge_net(self):
        """Какая нейросеть судит в идущем сборе: emb сильная, emb2 быстрая."""
        if "net" not in (self.harvest or {}):         # сбор пережил перезапуск панели
            try:
                conf = json.loads((Path(self.app.db_path).parent / "harvest_judge.json").read_text(encoding="utf-8"))
            except (OSError, ValueError):
                conf = {}
            return conf.get("net", "")
        return self.harvest["net"]

    def judge_stale(self, now):
        """Почему идущий сбор пора перезапустить: обновилась программа, готова быстрая нейросеть, модель давно переучилась. Пусто: не пора."""
        if not self.harvest_running() or self.harvest.get("kind") == "tags":
            return ""
        live, conf = self.harvest_read(), self.judge_conf(Path(self.app.db_path).parent)
        if live.get("started") and live.get("code") != _harvest_module().CODE_MARK:
            return "перезапущен: программа обновилась"      # сборщик переживает перезапуск панели и качал бы по-старому
        if not conf or not live.get("taste"):
            return ""
        if conf["net"] == "emb2" and self.judge_net() == "emb":
            return "перезапущен: теперь судит быстрая нейросеть"
        began = max(live.get("started") or now, live.get("model") or 0)      # обычно сборщик берёт новую модель сам
        return ("перезапущен с новой моделью" if now - began >= JUDGE_HOURS * 3600
                and (self.model.d.get("stamp") or 0) > began else "")

    def harvest_running(self):
        proc = (self.harvest or {}).get("proc")
        if proc is not None and proc.poll() is None:
            return True
        if self.harvest is None:
            return self._adopt_harvest()
        return False

    def _adopt_harvest(self):
        """Парсер переживает перезапуск панели (pkill панели его не трогает). Находим его по harvest.pid,
        показываем его табло и даём остановить — вместо того чтобы запустить второй сбор рядом."""
        folder = Path(self.app.db_path).parent
        try:
            pid = int((folder / "harvest.pid").read_text(encoding="utf-8").split()[0])
        except (OSError, ValueError, IndexError):
            return False
        if not _harvest_module().pid_alive(pid):
            return False
        self.harvest = {"proc": _PidProc(pid), "log": folder / "logs" / "harvest.log", "count": 0,
                        "links": 0, "live": folder / "harvest_live.json", "samples": [], "after": False}
        return True

    def known_file(self, name):
        """Отпечатки всех фото галереи в файл: сборщик и искатель сайтов узнают по ним то, что у вас уже есть."""
        db = self.app.store.db
        known = {r[0] for r in db.execute("SELECT dhash FROM photos WHERE dhash IS NOT NULL")}
        known |= {r[0] for r in db.execute("SELECT dhash FROM ratings WHERE dhash IS NOT NULL")}
        path = Path(self.app.db_path).parent / name
        path.write_text("\n".join(sorted(h for h in known if h)) + "\n", encoding="utf-8")
        return path

    def harvest_start(self, data):
        if self.harvest_running():
            return "Сбор фото уже идёт. Дождитесь окончания или нажмите «Остановить»."
        links = []
        raw_links = re.split(r"[\s,;]+", str(data.get("links", "")))
        if isinstance(data.get("tag_idx"), list):        # выбранные теги: номера в найденном списке
            for i in data["tag_idx"]:
                if isinstance(i, int) and 0 <= i < len(self.tag_list):
                    raw_links.append(str(self.tag_list[i].get("url", "")))
        for raw in raw_links:
            if raw.startswith(("http://", "https://")) and raw not in links:
                links.append(raw)
        if not links:
            return "Вставьте хотя бы одну ссылку, начинающуюся с http:// или https://."
        links = links[:self.HARVEST_LINKS]
        try:
            number = max(1, min(int(data.get("count", 100)), 50000))
        except (TypeError, ValueError):
            number = 100
        speed = data.get("speed") if data.get("speed") in ("polite", "fast", "max") else "polite"
        script = Path(__file__).resolve().parent / "neiro_harvest.py"
        if not script.is_file():
            return "Не найден neiro_harvest.py рядом с панелью. Выполните git pull."
        folder = Path(self.app.db_path).parent
        known_file = self.known_file("known_hashes.txt")
        (folder / "logs").mkdir(parents=True, exist_ok=True)
        log_path = folder / "logs" / "harvest.log"
        live_path = folder / "harvest_live.json"
        self.harvest_last, self.thumbs_proc = "", None      # новый сбор: старые итоги не показываем
        self.harvest_missed()
        try:
            live_path.unlink()
        except OSError:
            pass
        links_file = folder / "harvest_links.txt"         # тысячи ссылок: через файл, не через командную строку
        links_file.write_text("\n".join(links) + "\n", encoding="utf-8")
        # Ровно столько НОВЫХ фото с каждой ссылки (без «скачать втрое и спрятать худшие»: отбирает ваша модель)
        command = [sys.executable, "-u", str(script), "--list", str(links_file), "--max", str(number),
                   "--root", str(self.app.source), "--known", str(known_file),
                   "--speed", speed, "--stats", str(live_path)]
        judge = self.judge_conf(folder)
        if judge:                                         # модель смотрит фото до скачивания
            judge_file = folder / "harvest_judge.json"
            judge_file.write_text(json.dumps(judge, ensure_ascii=False), encoding="utf-8")
            command += ["--judge", str(judge_file)]
        if any(link.endswith("/#map") for link in links):
            with contextlib.suppress(OSError):
                (folder / "harvest_likes.json").write_text(json.dumps(self.map_likes(), ensure_ascii=False), encoding="utf-8")
                command += ["--likes", str(folder / "harvest_likes.json")]
        if "share_total" in data:                         # автопилот: больше фото с удачных ссылок
            shares, value = self.source_shares(links, data["share_total"] or number * len(links))
            share_file = folder / "harvest_shares.json"
            share_file.write_text(json.dumps(shares, ensure_ascii=False), encoding="utf-8")
            command += ["--shares", str(share_file)]
            best = sorted(links, key=lambda u: -value[u])[:3]
            self.smart_set(sources=[[u, shares[u], round(value[u] * 100)] for u in best] if len(links) > 1 else [])
        for key, flag in (("tags", "--max-tags"), ("per_tag", "--per-tag")):
            try:
                value = max(0, min(int(data.get(key, 0)), 5000))
            except (TypeError, ValueError):
                value = 0
            command += [flag, str(value)]           # 0 = без ограничения
        if data.get("spread"):
            command.append("--spread")
        if data.get("exact"):
            command += ["--exact-tags", "--tags"]   # выбранные теги: открывать галерею по превью, чужие теги не обходить
        if data.get("deep", True) and not data.get("exact"):
            command.append("--deep")
        log = open(log_path, "w", encoding="utf-8")
        try:
            proc = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=log,
                                    stderr=subprocess.STDOUT)
        finally:
            log.close()
        self.harvest = {"proc": proc, "log": log_path, "count": number, "links": len(links),
                        "judge_until": time.time() + JUDGE_FIRST if judge else 0, "net": judge["net"] if judge else "",
                        "marked": data.get("marked", 0),        # сбор по отмеченным сайтам: галочки на эту минуту
                        "live": live_path, "samples": [], "after": bool(data.get("after", True))}
        names = {"polite": "вежливо", "fast": "быстро", "max": "максимум"}
        return (f"Сбор запущен ({names[speed]}): {len(links)} ссыл., до {number} фото с каждой, без дублей "
                "(в том числе уже имеющихся у вас). Идёт в фоне, можно продолжать оценивать.")

    def make_thumbs(self):
        """Архив миниатюр новых фото для Colab (векторы нейросети). Оригиналы только читаются."""
        script = Path(__file__).resolve().parent / "tools" / "make_thumbs.py"
        if not script.is_file():
            return
        phone = Path("/storage/emulated/0")
        out = (phone if phone.is_dir() else Path(self.app.db_path).parent) / "neiro_thumbs.zip"
        log_path = Path(self.app.db_path).parent / "logs" / "thumbs.log"
        log_path.parent.mkdir(parents=True, exist_ok=True)
        log = open(log_path, "w", encoding="utf-8")
        try:
            self.thumbs_proc = subprocess.Popen(
                [sys.executable, "-u", str(script), "--db", str(self.app.db_path), "--out", str(out)],
                stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT)
        finally:
            log.close()
        self.thumbs_out = out
        self.done += (f" Готовлю архив для Colab: {out}. Когда будет готов, загрузите его в Google Диск "
                      "и запустите блокнот (векторы нужны новым фото).")

    # ── «круг»: сбор по любимым тегам → скан → прогнозы → архив → (вы: Colab) → обучение → копия лучшего ──
    def circle_get(self):
        try:
            data = self.app.store.get("circle")
        except Exception:
            data = None
        return data if isinstance(data, dict) else {}

    def circle_set(self, **kw):
        data = self.circle_get()
        data.update(kw)
        self.app.store.put("circle", data)
        return data

    def circle_start(self, data):
        """Один круг: берёт следующие N любимых тегов (💖; если их нет — теги «по вкусу») и качает с них."""
        if self.harvest_running():
            return "Сбор уже идёт. Дождитесь окончания или нажмите «Остановить»."
        if not self.tag_list:
            return "Сначала нажмите «Найти теги по ссылкам» (список тегов сайта), потом отметьте любимые 🤍 и запустите круг."
        try:
            norm = _harvest_module().clean_tag
        except Exception:
            norm = lambda text: str(text).casefold().strip()
        mine = self.liked_tags()
        picks = [i for i, t in enumerate(self.tag_list) if norm(t.get("name", "")) in mine]
        source = "любимые 💖"
        if not picks:
            picks = [i for i, row in enumerate(self.tag_rows()) if row[5]]
            source = "теги по вашему вкусу"
        if not picks:
            return ("Нет любимых тегов (🤍) и нет тегов, где вы часто ставили лайки. Отметьте несколько "
                    "тегов сердечком или поставьте больше оценок, потом запустите круг.")

        def number(key, default, low, high):
            try:
                return max(low, min(int(data.get(key, default)), high))
            except (TypeError, ValueError):
                return default
        per_round = number("tags", 10, 1, 60)
        count = number("count", 300, 1, 5000)
        copy = number("copy", 100, 1, 500)
        cursor = int(self.app.store.get("circle_cursor", 0) or 0) % len(picks)
        chosen = (picks[cursor:] + picks[:cursor])[:per_round]       # по кругу: каждый круг — следующие теги
        started = self.harvest_start({"tag_idx": chosen, "count": count, "exact": True, "after": True,
                                      "speed": data.get("speed") if data.get("speed") in ("polite", "fast", "max") else "fast"})
        if not started.startswith("Сбор запущен"):
            return started
        self.app.store.put("circle_cursor", (cursor + len(chosen)) % len(picks))
        self.circle_set(state="harvest", ts=time.time(), copy=copy, tags=len(chosen), vectors=False)
        return (f"🔁 Круг начался: {len(chosen)} ссылок из {len(picks)} ({source}), до {count} новых фото с каждой. "
                f"После сбора сам посчитаю рейтинг и соберу архив для Colab. Дальше вы: Colab → векторы → «Обучить». "
                f"Потом лучшие {copy} новых фото скопируются в {BEST_DIR_NAME}.")

    def circle_text(self):
        data = self.circle_get()
        state = data.get("state")
        if state in ("colab", "done") and time.time() - data.get("ts", time.time()) > 2 * 86400:
            return ""                             # давний круг: не путаем его с тем, что идёт сейчас
        if state == "harvest":
            return "🔁 Круг: идёт сбор и подготовка (скан, рейтинг, архив для Colab)…"
        if state == "colab":
            step = ("векторы подключены, нажмите «Обучить»: после него лучшее скопируется само"
                    if data.get("vectors") else
                    "загрузите архив в Google Диск → Colab → скачайте npz → «Подключить файл из Colab» → «Обучить»")
            return "🔁 Круг: сбор готов. Дальше: " + step + "."
        if state == "copying":
            return f"🔁 Круг: копирую лучшие новые фото в {BEST_DIR_NAME}…"
        if state == "done" and data.get("result"):
            return "🔁 Последний круг: " + str(data["result"])
        return ""

    def circle_advance(self):
        """Вызывается после каждой завершённой задачи: двигает круг дальше. Возвращает задачу для очереди или None."""
        data = self.circle_get()
        state = data.get("state")
        if state == "colab" and self.job_act == "emb-import":
            self.circle_set(vectors=True)
        elif state == "colab" and data.get("vectors") and self.job_act == "train":
            self.circle_set(state="copying")
            return ("take", ("--count", str(int(data.get("copy", 100)))))
        elif state == "copying" and self.job_act == "take":
            self.circle_set(state="done", result=(self.done or "")[:200], vectors=False)
        return None

    # ── «Умный режим»: сбор → скан → векторы на телефоне → обучение → рейтинг, без участия человека ──
    def smart_get(self):
        data = self.app.store.get("smart")
        return data if isinstance(data, dict) else {}

    def smart_set(self, **kw):
        data = self.smart_get()
        data.update(kw)
        self.app.store.put("smart", data)

    def smart_toggle(self, data):
        self.smart_on = not self.smart_on
        self.app.store.put("smart_on", self.smart_on)
        if not self.smart_on:
            return "Умный режим выключен. Текущая задача спокойно закончится, новые сами не начнутся."
        self.autotrain_on = True
        self.app.store.put("autotrain_on", True)
        self.smart_set(harvest_next=0, vision_next=0)
        self.smart_tick()
        return ("Умный режим включён. Ставьте лайки; когда захотите, нажмите «Лучшие фото». "
                "Держите телефон на зарядке и Wi-Fi, Termux не закрывайте.")

    # ── «Автопилот»: умный режим + раз в день лучшие новые фото сами ложатся в отдельную папку ──
    def pilot_toggle(self, data):
        on = not (self.smart_on and self.smart_get().get("pilot"))
        self.smart_set(pilot=on, dry=0)
        if on != self.smart_on:
            self.smart_toggle(data)
        if not on:
            return "Автопилот выключен. Отобранные фото остались в папке."
        ready = "http" in self.smart_settings()["links"] or self.tag_list or self.favourite_links()
        return ("🤖 Автопилот включён: ищу, качаю подряд, пока есть новое, оцениваю, учусь и раз в день отбираю лучшие новые фото. "
                + ("Держите телефон на зарядке и Wi-Fi, Termux не закрывайте." if ready else
                   "⚠ Впишите сайты в разделе «Сайты»: без них мне негде искать."))

    def sure_mode(self):
        """Черта «режима 95%», если он включён и модель её знает."""
        return sure_rule(self.app.store, self.model) if self.smart_settings()["sure"] else None

    def worthy(self, items):
        """Фото, которые проходят порог строгости из настроек или черту «режима 95%»."""
        strict, rule = self.smart_settings()["strict"], self.sure_mode()
        if rule:
            return sure_keep(self.model, items, rule)
        chances = ((item, odds(self.model, item["score"])) for item in items)
        return [item for item, chance in chances if chance is None or chance * 100 >= strict]

    def unseen(self, rows, code):
        """Без копий уже оценённых фото: списки их не показывают, значит, и в числах на кнопках их быть не должно."""
        rated = set(rated_hashes(self.app.store))
        known, twins, checked = self._twins
        if not known <= rated:                    # оценку отменили: считаем заново
            known, twins, checked = set(), set(), set()
        asked = {code(row) for row in rows}
        for group, base in ((asked - checked, rated), ((asked & checked) - twins, rated - known)):
            if group and base:
                group = list(group)
                twins = twins | {h for h, near in zip(group, HashIndex(base).near_many(group)) if near}
        self._twins = (rated, twins, asked)
        return [row for row in rows if code(row) not in twins]

    def band_cut(self, rows, band, score, code=None, ok=None):
        """Кнопки «9–10», «8–9»… с числом фото и сами фото выбранной кнопки (не выбрана: None).

        code: отпечаток строки, ok: годится ли фото (файл на месте, не брак). Ими чистятся кнопки, где фото немного."""
        value = lambda row: round(score(row) or 0.0, 1)       # как написано на фото
        edges = {key: [float(x) for x in key.split("-")] for key, _name in SCORE_BANDS}
        found, rates = {key: [] for key in edges}, live_rates(self.app.store)
        for row in rows:
            found[next(key for key, (low, _high) in edges.items() if value(row) >= low)].append(row)
        for key, group in found.items():
            if code and len(group) <= 2000:
                near, found[key] = HashIndex(), []
                for row in sorted(group, key=lambda r: -(score(r) or 0.0)):
                    if not near.near(code(row)) and (len(group) > 300 or ok(row)):
                        near.add(code(row))
                        found[key].append(row)
        return [{"key": key, "name": name, "n": len(found[key]), "rate": round(rates[key][0] * 100) if key in rates else None}
                for key, name in SCORE_BANDS], found.get(band)

    def taste_pool(self):
        """Все неоценённые фото галереи с баллами модели, без копий оценённых."""
        if self.pool_kept is not None:
            return list(self.pool_kept)
        with focus_scope(self.app, ""):
            pool = [{**i, "score": self.scores[i["path"]][0]} for i in candidates(self.app) if i["path"] in self.scores]
        return self.unseen(pool, lambda i: i["dhash"])

    def top_items(self, doubt=False, data=None):
        """Лучшие неоценённые фото всей галереи, прошедшие порог строгости. doubt: наоборот, самые спорные.

        data: фильтр с экрана (site, tag, mine, band: баллы), order: low (сначала слабые) и all: без порога.
        Остальные фото ждут в self.top_flow."""
        self.top_flow, self.top_sieve, self.top_bands, data = iter(()), None, [], data or {}
        if not self.model or not self.scores:
            return []
        made = self.ready_for(data)
        if made:
            rows, had = self.ready_items(made["doubt" if doubt else "top"]), len(made["doubt" if doubt else "top"])
            if not doubt and made["scores"] is not self.scores:      # поправка по вашим оценкам уже сдвинула баллы
                rows = top_order(self.model, self.worthy(rows))
            made["used"] = made.get("used") or len(rows) < 0.8 * had      # многое уже оценено: пора подсчитать заново
            if len(rows) >= min(TOP_SHOW, had) * (0.5 if doubt else 1):
                (self.top_sieve, self.top_bands, self.top_total) = made["top_about"]
                self.top_flow = (i for i in rows if Path(i["path"]).is_file())
                return list(itertools.islice(self.top_flow, 30 if doubt else TOP_SHOW))
        pool = self.taste_pool()
        keep, self.top_sieve = self.sieve(data, {f"{i['dhash']:016x}" for i in pool})
        if keep is not None:
            pool = [i for i in pool if f"{i['dhash']:016x}" in keep]
        rated, variety = rated_hashes(self.app.store), bool(self.smart_settings()["variety"])
        if doubt:                                 # шанс около половины: здесь одна ваша оценка учит больше всего
            pool = [(abs((odds(self.model, i["score"]) or 0) - 0.5), i) for i in pool if self.model.sees(i["dhash"]) or self.blind()]
            ranked = (i for _gap, i in sorted(pool, key=lambda row: (row[0], row[1]["path"])))
            return list(itertools.islice(distinct(ranked, HashIndex(base=self.rated_index())), 30))
        every, best = bool(data.get("all")), self.worthy(pool)
        self.top_total = len(best)
        fine = lambda i: technical_quality(unpack(i["blob"]), i["w"], i["h"])[0] >= MIN_BEST_QUALITY and Path(i["path"]).is_file()
        self.top_bands, chosen = self.band_cut(pool, data.get("band"), lambda i: i["score"], lambda i: i["dhash"], fine)
        pool = chosen if chosen is not None else pool if every else best        # баллы выбраны вами: строгость не мешает
        pool = sorted(pool, key=lambda i: i["score"]) if data.get("order") == "low" else top_order(self.model, pool)
        ranked = (item for item, _repeat in series_last(pool, rated)) if variety and not every else pool
        self.top_flow = distinct(ranked, HashIndex(base=self.rated_index()), variety and not every)
        return list(itertools.islice(self.top_flow, TOP_SHOW))

    def blind(self):
        """Модель обучена без нейросети: её мнения о фото не будет, сколько ни жди."""
        return not (self.model.d.get("emb") or self.model.d.get("emb2"))

    def top_save(self, data):
        """Сохранить показанный топ в NEIRO_Best/Топ. Фото с 👎 не сохраняются, сохранённые раньше не повторяются."""
        store, folder = self.app.store, self.app.best_dir / "Топ"
        saved, done, failed = store.get("top_saved") or [], 0, 0
        known = set(saved)
        for wanted in data.get("ids") or []:
            item = self.recent_items.get(wanted) if isinstance(wanted, int) else None
            code = f"{item['dhash']:016x}" if item else ""
            if not item or code in known:
                continue
            mine = store.db.execute("SELECT score FROM ratings WHERE dhash=? ORDER BY ts DESC", (code,)).fetchone()
            if mine and mine[0] <= STRONG_MINUS:
                continue
            try:
                copy_aside(item, folder, code[:8])
            except OSError:
                failed += 1
                continue
            known.add(code)
            saved.append(code)
            done += 1
        store.put("top_saved", saved[-20000:])
        if done and shutil.which("termux-media-scan"):     # чтобы фото сразу появились в галерее телефона
            subprocess.Popen(["termux-media-scan", "-r", str(folder)], stdin=subprocess.DEVNULL,
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        return {"msg": (f"💾 Сохранил новых фото: {done}. " if done else "Новых для сохранения нет. ")
                       + f"Папка {BEST_DIR_NAME}/{folder.name}, всего там собрано: {len(saved)}."
                       + (f" ⚠ Не удалось: {failed}, проверьте свободное место." if failed else "")}

    def media_scan(self, folder=None):
        """Чтобы галерея телефона увидела перемены: новые файлы папки и то, что переехало (прежнее место тоже, иначе фото там «останется»)."""
        moved, self.gallery_todo = self.gallery_todo, []
        if shutil.which("termux-media-scan"):
            for args in ([["-r", str(folder)]] if folder else []) + [moved[i:i + 200] for i in range(0, len(moved), 200)]:
                subprocess.Popen(["termux-media-scan", *args], stdin=subprocess.DEVNULL,
                                 stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    def auto_gather(self):
        """Собрать старые папки «Авто <дата>» в одну и убрать из «Авто» и «Топ» копии фото, которым вы где угодно поставили 👎."""
        base = self.app.best_dir / AUTO_DIR
        moved = 0
        for old in sorted(self.app.best_dir.glob(AUTO_DIR + " ????-??-??")):
            for file in sorted(old.iterdir()) if old.is_dir() else []:
                target = base / f"{old.name[len(AUTO_DIR) + 1:]}_{file.name}"
                try:
                    base.mkdir(parents=True, exist_ok=True)
                    if file.is_file() and not target.exists():
                        os.rename(file, target)
                        moved += 1
                except OSError:
                    continue
            try:
                old.rmdir()                       # только пустую: чужие файлы остаются на месте
            except OSError:
                pass
        bad, gone = {r[0] for r in self.app.store.db.execute(
            "SELECT dhash FROM ratings GROUP BY dhash HAVING MAX(score)<=?", (STRONG_MINUS,))}, 0
        for file, code in self.kept_files("auto") + self.kept_files("topdir"):
            if code in bad:
                gone += self.put_aside({"copy": str(file)})
        if moved or gone:
            self.media_scan(self.app.best_dir if moved else None)
        return moved + gone

    def kept_files(self, kind, aside=False):
        """Копии в папке: [(файл, отпечаток фото или пусто)]. kind: auto — папка автопилота, topdir — «Топ»; aside: убранные из неё."""
        name = AUTO_DIR if kind == "auto" else "Топ"
        folder = self.app.source / SWEEP_DIR / BEST_DIR_NAME / name if aside else self.app.best_dir / name
        codes = {}
        for code in self.app.store.get("auto_picked" if kind == "auto" else "top_saved") or []:
            codes[code[:6]] = codes[code[:8]] = codes[code] = code
        out = []
        try:
            with os.scandir(folder) as entries:      # вид файла уже в ответе папки: на телефоне спрашивать о каждом долго
                names = sorted(entry.name for entry in entries if entry.is_file())
        except OSError:
            return out
        for name in names:
            if os.path.splitext(name)[1].lower() in (".part", ""):
                continue
            found = AUTO_NAME.search(name) if kind == "auto" else re.match(r"([0-9a-f]{8})_", name)
            out.append((folder / name, codes.get(found.group(1), "") if found else ""))
        return out

    def kept_copies(self):
        """{отпечаток: {copy, aside}}: копии в папках отобранного и убранные оттуда, чтобы «Мои оценки» правили и папку."""
        out = {}
        for kind in ("topdir", "auto"):
            out.update((code, {"copy": str(self.app.best_dir / file.parent.name / file.name), "aside": str(file)})
                       for file, code in self.kept_files(kind, aside=True) if code)
        for kind in ("topdir", "auto"):
            out.update((code, {"copy": str(file)}) for file, code in self.kept_files(kind) if code)
        return out

    def kept_rows(self, kind):
        """([(балл, файл копии, само фото, балл или None)] неоценённых, слабые сверху, сколько всего файлов в папке)."""
        db, rows, files = self.app.store.db, [], self.kept_files(kind)
        marks = {r[0] for r in db.execute("SELECT dhash FROM ratings")}
        for file, code in files:
            if code not in marks:
                paths = [r[0] for r in db.execute("SELECT path FROM photos WHERE dhash=? AND feats IS NOT NULL AND ver=?",
                                                  (code, FEATURE_VERSION))] if code else []
                path = next((p for p in paths if p in self.scores), paths[0] if paths else None)
                guess = self.scores.get(path)
                rows.append((guess[0] if guess else 0.0, str(file), path, guess and guess[0]))
        return sorted(rows, key=lambda row: (row[0], row[1])), len(files)

    def kept_list(self, kind, at, data=None):
        """Папка автопилота или «Топ» глазами панели: только неоценённые, слабые сверху, чтобы лишнее было легко убрать.

        data: band (баллы) и order: best (сначала лучшие). Оценённые остаются в папке, а показываются в «Моих оценках»."""
        db, data = self.app.store.db, data or {}
        if not at:
            self.auto_gather()
            rows, self.kept_total = self.kept_rows(kind)
            self.kept_rated, self.kept_gone = self.kept_total - len(rows), len(self.kept_files(kind, aside=True))
            self.kept_bands, chosen = self.band_cut(rows, data.get("band"), lambda row: row[0])
            self.kept_queue = sorted(rows if chosen is None else chosen,
                                     key=lambda r: (-r[0] if data.get("order") == "best" else r[0], r[1]))
        out = []
        for _order, file, path, score in self.kept_queue[at:at + 30]:
            row = path and db.execute("SELECT size,mtime,feats,dhash,w,h FROM photos WHERE path=?", (path,)).fetchone()
            if row:
                size, mtime, blob, hsh, w, h = row
            else:                                 # оригинала в базе уже нет: признаки посчитаем, когда вы поставите оценку
                found = AUTO_NAME.search(os.path.basename(file)) if kind == "auto" else None
                out.append(self.recent_add({"path": file, "key": None, "blob": None, "w": 0, "h": 0, "score": score, "copy": file,
                                            "dhash": int(found.group(1), 16) if found and len(found.group(1)) == 16 else None}))
                continue
            if not Path(path).is_file():
                path = file
            out.append(self.recent_add({"path": path, "key": file_key(size, mtime, path), "blob": blob, "dhash": int(hsh, 16),
                                        "w": w, "h": h, "score": score, "copy": file}))
        total = len(self.kept_queue)
        return {"items": out, "next": at + 30 if at + 30 < total else None, "weak": 0, "waiting": 0, "floor": 0, "total": self.kept_total,
                "rated": self.kept_rated, "gone": self.kept_gone, "bands": self.kept_bands,
                "first": f"Без оценки · {self.kept_total - self.kept_rated}", "orders": ["low", "best"],
                "note": "" if total else "С такими баллами здесь ничего нет." if self.kept_total > self.kept_rated else
                f"Здесь всё оценено: {self.kept_rated} фото. Изменить оценку можно в «Мои оценки»." if self.kept_total else
                "Папка пока пустая. " + (
                    "Автопилот раз в день откладывает сюда лучшие новые фото." if kind == "auto" else
                    "Нажмите «Топ-48» → «💾 Сохранить топ»."), "folder": f"{BEST_DIR_NAME}/{AUTO_DIR if kind == 'auto' else 'Топ'}"}

    def put_aside(self, item):
        """Убрать копию из папки отобранного (файл переезжает в «_Отсев NEIRO») или вернуть её обратно."""
        copy, aside = Path(item["copy"]), item.get("aside")
        source, target = (Path(aside), copy) if aside else (
            copy, self.app.source / SWEEP_DIR / BEST_DIR_NAME / copy.parent.name / copy.name)
        try:
            target.parent.mkdir(parents=True, exist_ok=True)
            if target.exists():
                target = target.with_name(f"{target.stem}_{time.time_ns()}{target.suffix}")
            shutil.move(str(source), str(target))
        except OSError:
            return 0
        self.gallery_todo += [str(source), str(target)]
        item["aside"] = None if aside else str(target)
        if aside:
            item["copy"] = str(target)
        return 1

    def kept_edit(self, data):
        """Правка папки: убрать фото без дизлайка (ещё раз — вернуть) или отметить все показанные остальные как 👍."""
        if data.get("id") is not None:
            item = self.recent_items.get(data["id"]) if isinstance(data["id"], int) else None
            if not item or not item.get("copy"):
                return {"gone": False, "msg": "Список устарел, откройте его заново."}
            if not self.put_aside(item):
                return {"gone": bool(item.get("aside")), "msg": "⚠ Не получилось перенести файл."}
            self.media_scan()
            return {"gone": bool(item["aside"]), "msg": "Убрал из папки. Нажмите ещё раз, чтобы вернуть." if item["aside"] else "Вернул в папку."}
        done = 0
        rated = {r[0] for r in self.app.store.db.execute("SELECT dhash FROM ratings")}
        for wanted in data.get("ids") or []:
            item = self.recent_items.get(wanted) if isinstance(wanted, int) else None
            if (item and item.get("copy") and not item.get("aside") and (item["blob"] is not None or self.live_index(item))
                    and f"{item['dhash']:016x}" not in rated):
                self.recent_rate({"id": wanted, "answer": "like"})
                rated.add(f"{item['dhash']:016x}")
                done += 1
        return {"done": done, "msg": f"Поставил 👍: {done}. Модель на них научится." if done else "Здесь всё уже оценено."}

    def take_now(self, count):
        """Отбор по вашей кнопке: в своём потоке, очереди и обучения не ждёт, берёт из фото с готовыми баллами."""
        try:
            with self.aside() as twin:
                said = take_best(twin.app, twin.model, count, twin.scores)
        except Exception as exc:
            said = f"Ошибка: {exc}"
        self.taking, self.took = "", said

    def take_note(self):
        """Отбор закончен: записать итог, показать папку галерее телефона."""
        found = not self.done.startswith(("Ошибка", "Задача прервана")) and (self.app.store.get("take_done") or {}).get("n")
        # не вышло или нечего взять: повторим через час, а не каждые 15 секунд
        self.smart_set(pick_ts=time.time() - (0 if found else (AUTO_PICK_HOURS - 1) * 3600), pick_note=self.done)
        if found:
            self.media_scan(self.app.best_dir)

    def take(self, data=None, hand=False):
        """«Отобрать лучшие». По вашей кнопке сразу; автопилот раз в день сначала досматривает кандидатов нейросетью."""
        if not self.model:
            return "Сначала оцените фото и обучите модель."
        count = self.smart_settings({"take": data["count"]} if data and "count" in data else None)["take"]
        if hand and self.scores:
            if self.taking:
                return "Уже отбираю, результат откроется сам."
            self.taking = f"Отбираю {count} лучших фото"
            worker = threading.Thread(target=self.take_now, args=(count,), daemon=True)
            worker.start()
            if not self.later:
                worker.join()
            return f"🏆 Отбираю {count} лучших из всех папок. Результат откроется сам."
        self.auto_gather()
        return self.start("take", ("--count", str(count))) or (
            f"🏆 Отбираю {count} лучших фото из всех папок. Если нейросеть кого-то из кандидатов ещё не видела, сначала посмотрит их, "
            "это до 10 минут. Потом покажу результат.")

    def take_due(self, now):
        state = self.smart_get()
        return (self.smart_on and state.get("pilot") and self.model and len(self.scores) >= AUTO_PICK_FROM
                and not self.night().get("stage") and now - state.get("pick_ts", 0) >= AUTO_PICK_HOURS * 3600)

    def smart_settings(self, data=None):
        """Настройки поиска: общие для кнопки «Качать отмеченные» и для автоматического сбора."""
        saved = {**SMART_DEFAULTS, **(self.smart_get().get("settings") or {})}
        if data:
            before = {**saved, "links": ""}
            for key, low, high in (("count", 1, 50000), ("tags", 1, 60), ("hours", 1, 168),
                                   ("total", 0, 50000), ("take", 1, 500), ("floor", 0, 7), ("gate", 0, 9),
                                   ("strict", 0, 95), ("variety", 0, 1), ("sure", 0, 1), ("bulk", 0, 1), ("night", 0, 1), ("findgoal", 1, 50)):
                try:
                    saved[key] = max(low, min(int(data[key]), high))
                except (KeyError, TypeError, ValueError):
                    pass
            if data.get("speed") in ("polite", "fast", "max"):
                saved["speed"] = data["speed"]
            if isinstance(data.get("links"), str):
                if data["links"].strip()[:SITES_WHOLE] != saved["links"]:
                    self.smart_set(links_ts=time.time())
                saved["links"] = data["links"].strip()[:SITES_WHOLE]
            self.smart_set(settings=saved)
            self.settings_rev += before != {**saved, "links": ""}      # готовые экраны от списка сайтов не зависят
        return saved

    def home_info(self):
        """Главный экран: насколько угадывает, сколько вы оценили сегодня и какой один шаг сейчас полезнее всего."""
        if time.time() - self._home_cache[0] > 5:
            now = time.time()
            metrics = (self.model.d.get("metrics") or {}) if self.model else {}
            guess = (metrics.get("check") or {}).get("strict") or metrics.get("pairs")
            midnight = time.mktime((*time.localtime(now)[:3], 0, 0, 0, 0, 0, -1))
            today = self.app.store.db.execute("SELECT COUNT(*) FROM ratings WHERE ts>=? AND origin!='import'", (midnight,)).fetchone()[0]
            self._home_cache = (now, {"guess": guess, "today": today, "next": self.next_step(now)})
        return {**self._home_cache[1], "learned": self.learned_line()}

    def next_step(self, now):
        """Один следующий шаг для человека: заголовок, пояснение, надпись и какую кнопку нажать."""
        step = lambda title, text, button, opens: {"title": title, "text": text, "button": button, "open": opens}
        db, state = self.app.store.db, self.smart_get()
        total, likes, bad = db.execute("SELECT COUNT(*),COALESCE(SUM(score>=?),0),COALESCE(SUM(score<=?),0) FROM ratings",
                                       (STRONG_PLUS, STRONG_MINUS)).fetchone()
        if total < 30 or likes < 5 or bad < 5:
            return step("Поставьте первые оценки", f"Нужно хотя бы 30, и лайки, и дизлайки. Сейчас {total}.", "Оценить фото", "grid_btn")
        if not (self.smart_on and state.get("pilot")):
            return step("Включите автопилот", "Дальше модель сама ищет, качает, отбирает и учится. Вам остаётся ставить оценки.", "Включить", "p_btn")
        if "http" not in self.smart_settings()["links"] and self.links_off():
            return step("Отметьте сайты", "Ни один сайт не отмечен галочкой, поэтому качать мне неоткуда.", "Открыть «Сайты»", "nav_sites")
        if "http" not in self.smart_settings()["links"] and not self.tag_list and not self.favourite_links():
            return step("Добавьте сайты", "Вставьте ссылки на сайты или теги: без них искать негде.", "Открыть «Сайты»", "nav_sites")
        must = next((row for row in self.trainer_steps(now) if row["open"] in TRAIN_MUST and row["need"] >= 60), None) if self.model else None
        if must:
            return {key: must[key] for key in ("title", "text", "button", "open")}
        if self.model:
            more = bool((self.app.store.get("super") or {}).get("rows"))
            return step("Супер-обучение", "40 фото на одном экране: самое полезное для модели выбираю я, потом она сама учится.",
                        "Продолжить подход" if more else "Начать подход", "g_super")
        return next(({key: row[key] for key in ("title", "text", "button", "open")} for row in self.trainer_steps(now) if not row["done"]),
                    step("На сегодня всё полезное сделано", "Дальше модель справится сама. Хотите ещё: новый урок всегда полезен.", "Ещё урок", "l_open"))

    # ── «Тренер»: что модель уже умеет, что делает сама и какой ваш шаг сейчас даст больше всего ──
    def trainer_facts(self, now):
        """Числа, по которым выбирается следующий шаг. Всё из ваших оценок и журналов, ничего на глаз."""
        store, db, settings = self.app.store, self.app.store.db, self.smart_settings()
        midnight = time.mktime((*time.localtime(now)[:3], 0, 0, 0, 0, 0, -1))
        line, rows = self.fresh_line(), live_rows(store)
        again = asked_again(store)
        today = [p for p, code in db.execute("SELECT pred,dhash FROM ratings WHERE ts>=? AND origin='manual' AND pred IS NOT NULL", (midnight,))
                 if code not in again]
        low = [good for pred, good in rows if pred < line]
        runs = [r for r in self.harvest_runs() if now - r["end"] < 2 * 86400]
        met = [(r.get("known", 0), max(r.get("looked", 0), r["saved"] + r.get("refused", 0))) for r in runs]
        if self.harvest_running():
            live = list(self.harvest_read().get("sites", {}).values())
            total = lambda *keys: sum(row.get(key, 0) for row in live for key in keys)
            met.append((total("skipped", "duplicates"), max(total("looked", "trusted"), total("saved", "refused"))))
        known, new = (sum(m[k] for m in met) for k in (0, 1))
        metrics = (self.model.d.get("metrics") or {}) if self.model else {}
        chance = lambda score: odds(self.model, score)
        sure = set(store.get("confirmed") or [])
        suspects = [h for h in store.get("suspects") or [] if h not in sure]
        growth = metrics.get("growth")
        return {"line": line, "today": db.execute("SELECT COUNT(*) FROM ratings WHERE ts>=? AND origin!='import'", (midnight,)).fetchone()[0],
                "low": (sum(low) / len(low), len(low)) if len(low) >= LIVE_MIN else None, "low_today": sum(p < line for p in today),
                "top_today": sum(p >= 7.5 for p in today),
                "doubt_today": sum(0.35 <= (chance(p) or 0) <= 0.65 for p in today) if self.model else 0,
                "lessons_today": sum(row.get("ts", 0) >= midnight for row in store.get("lessons") or []),
                "met": known + new, "repeats": known / (known + new) if known + new else 0.0,
                "hosts": len({site_host(u) for u in re.split(r"[\s,;]+", settings["links"]) if u.startswith("http")}),
                "links_new": self.smart_get().get("links_ts", 0) > max([r["start"] for r in runs], default=0) > 0,
                "suspects": len(suspects), "own": mirror_rate(store.get("mirror") or []),
                "guess": (metrics.get("check") or {}).get("strict") or metrics.get("pairs"), "top10": (metrics.get("top") or {}).get("p10"),
                "growth": growth[1] - growth[0] if growth and growth[1] > growth[0] else None}

    def trainer_steps(self, now, facts=None):
        """Шаги от самого полезного: {title, text, button, open, did, goal, done}. Сделанные сегодня уходят в конец."""
        f, out = facts or self.trainer_facts(now), []

        def add(need, title, text, button, opens, did=None, goal=None):
            out.append({"need": need, "title": title, "text": text, "button": button, "open": opens,
                        "did": did, "goal": goal, "done": goal is not None and did >= goal})
        rate, seen = f["low"] or (None, 0)
        if f["met"] >= 200 and f["repeats"] >= 0.3 and not f["links_new"]:
            add(50 + 60 * f["repeats"], "Впишите новые сайты или теги",
                f"Из 100 встреченных фото {f['repeats'] * 100:.0f} у вас уже есть. На странице «Сайты» видно, какой сайт уже исчерпан, "
                "какой стоит качать и какие теги взять.", "Открыть «Сайты»", "nav_sites")
        elif f["hosts"] == 1:
            add(42, "Добавьте ещё сайты", "Сейчас качаю с одного сайта. Чем разнообразнее источники, тем лучше модель понимает ваш вкус, "
                "и тем быстрее сбор: сайты качаются одновременно.", "Открыть «Сайты»", "nav_sites")
        if rate is not None:
            add(45 + 90 * rate, "Найдите пропущенный топ",
                f"Фото, которым модель дала меньше {f['line']}, понравились вам в {rate:.0%} случаев (из {seen}). "
                + ("Здесь она ошибается чаще всего: каждое 🔥 или 👍 возвращает ей такие фото." if rate >= 0.25 else
                   "Значит, хорошее она почти не теряет. Проверяйте иногда."), "Искать", "low_open", f["low_today"], TRAIN_LOW)
        else:
            add(40, "Проверьте, не теряет ли модель хорошее", f"Посмотрите фото, которым она дала меньше {f['line']}. "
                "Хорошее отметьте 🔥 или 👍.", "Искать", "low_open", f["low_today"], TRAIN_LOW)
        add(75, "Пройдите урок", "40 фото: 30 лучших по мнению модели и 10 непохожих на всё, что вы оценивали. В конце видно, сколько она угадала.",
            "Начать урок", "l_open", f["lessons_today"], TRAIN_LESSONS)
        _seen, good = self.fresh_good((now - 2 * 86400) // 3600 * 3600)
        if good >= 12:
            add(55, "Проверьте новый топ", f"За два дня нашлось фото с баллом 8 и выше: {good}. Уберите промахи, и похожие сразу потеряют балл.",
                "Открыть топ", "t_open", f["top_today"], TRAIN_TOP)
        if self.model:
            add(48, "Ответьте на спорные", "Здесь модель сомневается: шанс около половины. Такой ответ учит больше, чем ещё одно очевидное фото.",
                "Показать спорные", "u_open", f["doubt_today"], TRAIN_DOUBT)
        if f["suspects"] >= 5:
            own = f["own"] and f["own"][0]
            add(66 if own and own < 0.8 else 46, "Перепроверьте старые оценки",
                f"Оценок, которые спорят с остальными: {f['suspects']}. Случайные нажатия сбивают модель сильнее всего."
                + (f" Сейчас вы повторяете свои прошлые оценки в {own:.0%} пар, это и держит потолок." if own and own < 0.8 else ""),
                "Перепроверить", "c_open")
        if f["own"] is None and self.ratings_count() >= 500:
            add(30, "Проверьте себя", "40 ваших фото ещё раз. Станет видно, до какого числа модель вообще может дорасти.", "Начать", "y_open")
        if not self.third_installed() and self.ratings_count() >= 1000:
            add(58, "Поставьте третью нейросеть", "Она видит фото иначе, чем первые две, и поправляет их ошибки среди лучших. Скачает 0,37 ГБ, лучше по Wi-Fi. "
                "Потом сама посмотрит ваши оценки и модель переучится.", "Установить", "third_btn")
        if not self.smart_settings()["night"]:
            add(65, "Включите ночную учёбу", "Ночью нейросети пересматривают фото, а модель переучивается целиком. Нужна только зарядка.",
                "Включить", "s_night")
        add(10, "Поправьте свежие фото", "То, что качается прямо сейчас. Каждая правка тут же меняет баллы похожих фото.", "Смотреть", "live_open")
        return sorted(out, key=lambda row: (row["done"], -row["need"]))

    def trainer_auto(self, now):
        """Что программа делает без вас: [{title, text, ok}]."""
        store, state = self.app.store, self.smart_get()
        on, pilot = self.smart_on, bool(self.smart_on and state.get("pilot"))
        out = []
        add = lambda title, text, ok=True: out.append({"title": title, "text": text, "ok": ok})
        numbers = (self.harvest or {}).get("numbers") or {}
        if self.harvest_running():
            add("Качает", (f"{numbers['rate']:.0f} фото в минуту, скачано {numbers['saved']}." if numbers else "Сбор запускается.")
                + (" Отбирает при скачивании " + ("быстрая" if self.judge_net() == "emb2" else "сильная, медленная") + " нейросеть." if self.judge_net() else ""))
        elif now - state.get("fast_pause", 0) < FAST_PAUSE:
            add("Качает", "Пауза: обучаю быструю нейросеть, потом сбор пойдёт в разы быстрее.")
        else:
            wait = state.get("harvest_next", 0) - now
            add("Качает", "Выключено. Включите автопилот на главной." if not on else
                f"Отдыхаю, следующий сбор {day_time(now + wait)}." if wait > 60 else "Начинаю следующий сбор.", on)
        phone, big = store.get("phone_vec") or {}, store.get("big_vec") or {}
        strong, third = big.get("strong") or big, big.get("third") or {}
        left = [(phone.get("rated", 0) + phone.get("rest", 0), phone.get("speed") or 0),
                (strong.get("rated", 0) + strong.get("top", 0) if self.big_installed() else 0, store.get("big_speed") or 0),
                (third.get("rated", 0) + third.get("top", 0), store.get("third_speed") or 0)]
        todo, seconds = sum(n for n, _s in left), sum(n * s for n, s in left)
        add("Смотрит", (f"Осталось посмотреть фото: {todo}" + (f", это {how_long(seconds)} работы" if seconds else "") + ". Остальное в перерывах и ночью.")
            if todo else "Все нужные фото просмотрены.", on or not todo)
        trouble = self.done if self.job_act in ("train", "train-quick") and self.done.startswith(("Ошибка", "Задача прервана")) else ""
        last, since = self._last_full_ts(), 0
        if self.model:
            since = store.db.execute("SELECT COUNT(*) FROM ratings WHERE ts>?", (taught(self.model),)).fetchone()[0]
        add("Учится", f"⚠ Последнее обучение не закончилось: {trouble[:90]}. Повторю сама." if trouble else
            (f"Полное обучение: {day_time(last)}. " if last else "") + (f"Новых оценок после обучения: {since}, похожие фото уже пересчитаны." if since else
                                                                       "Все ваши оценки учтены."), not trouble)
        picked = state.get("pick_ts", 0)
        kept = (store.get("take_done") or {}).get("n")
        add("Отбирает", (f"Последний отбор: {day_time(picked)}" + (f", {kept} фото" if kept else "") + ". " if picked else "")
            + ("Раз в день кладёт лучшие новые в папку автопилота." if pilot else "Сама не отбирает: автопилот выключен."), pilot)
        night = self.night()
        add("Ночная учёба", "Идёт сейчас." if night.get("stage") else
            "Начнётся сама ночью, когда телефоном час не пользуются. Поставьте на зарядку, Termux не закрывайте." if self.smart_settings()["night"] and pilot else
            "Выключена.", bool(night.get("stage") or self.smart_settings()["night"] and pilot))
        return out

    def trainer(self, _data=None):
        """Весь раздел «Тренер»."""
        now = time.time()
        if now - self._trainer[0] < 4:
            return self._trainer[1]
        gate = self.next_step(now)
        facts = self.trainer_facts(now)
        steps = self.trainer_steps(now, facts) if self.model else []
        if gate["open"] in ("grid_btn", "p_btn") or not self.model:      # пока не сделано это, остальное рано
            steps = [{**gate, "done": False, "did": None, "goal": None}] + steps
        have, guess, own = [], facts["guess"], facts["own"]
        add = lambda ok, text: have.append({"ok": bool(ok), "text": text})
        db = self.app.store.db
        total, likes, bad, gold = db.execute("SELECT COUNT(*),COALESCE(SUM(score>=?),0),COALESCE(SUM(score<=?),0),COALESCE(SUM(score>=?),0) FROM ratings",
                                             (STRONG_PLUS, STRONG_MINUS, GOLD_LINE)).fetchone()
        add(total >= 1000 and min(likes, bad) >= 200, f"Оценок {total}: нравится {likes}, не нравится {bad}."
            + ("" if min(likes, bad) >= 200 or total < 30 else " Одной стороны мало: ставьте и 👍, и 👎."))
        add(gold >= GOLD_MIN, f"Эталонов 🔥: {gold}." + (" По ним отдельный судья ищет именно «10 из 10»." if gold >= GOLD_MIN else f" С {GOLD_MIN} включится судья, который ищет «10 из 10»."))
        if facts["low"]:
            add(facts["low"][0] < 0.25, f"Среди фото с баллом ниже {facts['line']} вам нравится {facts['low'][0]:.0%}."
                + (" Модель слишком строга к части хороших." if facts["low"][0] >= 0.25 else " Хорошее не теряется."))
        if facts["met"] >= 200:
            add(facts["repeats"] < 0.3, f"Новых фото на ваших ссылках: {1 - facts['repeats']:.0%} из встреченных.")
        if own:
            add(own[0] >= 0.8, f"Свои прошлые оценки вы повторяете в {own[0]:.0%} пар (±{own[1]:.0%}), значит потолок модели на них около {mirror_top(own[0]):.0%}.")
        if facts["growth"]:
            add(True, f"Последнее удвоение числа оценок дало +{facts['growth']:.1%}. Поэтому важнее не сколько, а какие фото оценивать: план выше это учитывает.")
        level = ""
        if guess:
            level = f"Из двух незнакомых фото, хорошего и плохого, модель выбирает хорошее в {guess:.0%} случаев."
            if own and guess >= own[0] - own[1]:
                level += " Это уже не хуже, чем вы сами повторяете свои оценки. Дальше её растят новые сайты и исправление ошибок, а не количество."
            elif own:
                level += f" До вашего собственного повторения запас около {own[0] - guess:.0%}."
        out = {"super": self.super_info(now, facts["suspects"]) if self.model else None, "level": level, "guess": guess, "top10": facts["top10"], "today": facts["today"], "have": have, "auto": self.trainer_auto(now),
               "steps": [{**{key: row[key] for key in ("title", "text", "button", "open", "did", "goal", "done")},
                          "must": row["open"] in TRAIN_MUST} for row in steps]}
        self._trainer = (now, out)
        return out

    def smart_config(self, data):
        """Сохранить настройки; с go=true ещё и начать поиск прямо сейчас (умный режим включать не нужно)."""
        self.smart_settings(data)
        msg = "Настройки сохранены."
        if data.get("go"):
            if self.harvest_running():
                msg = "Поиск уже идёт. Дождитесь окончания или нажмите «Остановить»."
            else:
                self.smart_harvest(time.time())
                msg = self.smart_note
                if msg.startswith("Собираю"):
                    self.smart_set(once=True, vision_next=0, once_ts=time.time())
        return {"msg": msg, "smart": self.smart_info()}

    def smart_tags(self, count):
        """Какие теги качать: (номера, пояснение). 80% там, где вам нравится, 20% новых на пробу.

        Ценность тега = доля ваших лайков на нём + добавка, если модель часто ставит его фото в верхние 10%,
        + добавка за 💖. Недавно собранные теги отдыхают."""
        rows, db = self.tag_rows(), self.app.store.db
        base = (self.tag_info() or {}).get("base") or 0.25
        try:
            norm = _harvest_module().clean_tag
        except Exception:
            norm = lambda text: str(text).casefold().strip()
        found = {}                                # тег → [фото с прогнозом, из них в верхних 10%]
        if self.scores:
            order = sorted((v[0] for v in self.scores.values()), reverse=True)
            line = order[len(order) // 10]
            for tag, path in db.execute("SELECT t.tag,p.path FROM photo_tags t JOIN photos p ON p.dhash=t.dhash"):
                if path in self.scores:
                    cell = found.setdefault(tag, [0, 0])
                    cell[0] += 1
                    cell[1] += self.scores[path][0] > line
        used, now = self.app.store.get("smart_tag_used") or {}, time.time()
        good, fresh = [], []
        for i, (name, url, _n, rate, _rated, _likes, mine) in enumerate(rows):
            seen, top = found.get(norm(name), (0, 0))
            known = rate is not None or seen >= 10
            value = (rate / 100 if rate is not None else base) + (0.1 if mine else 0)
            if seen >= 10:
                value += max(-0.1, min(0.2, top / seen - 0.1))
            resting = now - used.get(url, 0) < SMART_TAG_REST
            if known and value > base or mine:
                good.append((resting, -value, i))
            elif not known:
                fresh.append((resting, i))        # список уже по популярности
        good.sort()
        fresh.sort()
        probe = min(len(fresh), max(1, round(count * 0.2)) if count >= 5 else 0)
        chosen = [i for *_x, i in good[:count - probe]]
        proven = len(chosen)
        chosen += [i for _r, i in fresh[:count - len(chosen)]]
        if not chosen:                            # всё известно и ничего не выделяется: самые популярные
            chosen = list(range(min(count, len(rows))))
        return chosen, f"{proven} по вашему вкусу, {len(chosen) - proven} новых на пробу"

    def smart_collect(self):
        """Задача закончилась: запомнить, что изменилось."""
        failed = self.done.startswith(("Ошибка", "Задача прервана"))
        if self.job_act == "third-install" and not failed:
            self.smart_set(big_next=0)
        elif self.job_act in ("big-vec", "big-install"):
            if failed:
                pause = 3600 if self.done.startswith("Задача прервана") else 86400
                self.smart_set(big_next=time.time() + pause, big_error=self.done[:200])
            else:
                made = (self.app.store.get("big_vec") or {}).get("made", 0) if self.job_act == "big-vec" else 0
                self.smart_set(big_error="", big_next=0, **({"need_scores": True} if made else {}))
        elif self.job_act == "phone-vec":
            if failed:                            # нет onnxruntime/модели или задачу убил Android
                cut = self.done.startswith("Задача прервана")
                pause = 600 if cut and self.fast_left else 3600 if cut else 86400      # ради быстрой нейросети пробуем чаще
                self.smart_set(vision_next=time.time() + pause, vision_error=self.done[:200])
            else:
                self.smart_set(vision_error="", need_scores=True)
        elif self.job_act in ("scan", "import", "folder") and not failed:
            self.smart_set(need_scores=True)
            self.app.store.put("phone_vec", None)
        if self.job_act == "train" and self.smart_get().get("fast_pause"):
            self.smart_set(fast_pause=0)
        if self.job_act in ("train", "train-quick", "self", "scores") and not failed:
            self.smart_set(need_scores=False, scores_ts=time.time())
            moved = self.app.store.get("view_new")
            if moved:                             # новый взгляд победил или уже включён: досмотреть целиком остальные
                self.app.store.put("view_new", None)
                self.app.store.put("phone_vec", None)
                self.smart_set(vision_next=0, **({} if moved == "look" else {"sighted": False}))
            self.auto_sweep()
            self.auto_gather()                    # 👎 из уроков и других разделов убирают и копию в «Авто» и «Топ»
        elif self.job_act == "take":
            self.take_note()

    def smart_free_gb(self):
        try:
            return shutil.disk_usage(self.app.source).free / 1e9
        except OSError:
            return 0.0

    def smart_tick(self):
        """Выбрать следующий шаг. Тяжёлые задачи строго по одной; сбор идёт рядом, базу он не трогает."""
        now, state, store = time.time(), self.smart_get(), self.app.store
        if self.sweep_moves:
            self.sweep_some(SWEEP_PART)
        if state.get("sites_go") and not self.harvest_running():      # «Качать отмеченные» посреди сбора: прежний остановился
            self.smart_set(sites_go=False)
            self.smart_harvest(now)
        if self.night_due(now):
            self.night_toggle({"hour": 7})
        if self.night_tick(now):
            return
        if not self.smart_on and not state.get("once"):
            return
        warm = not self.later or not (self.model and self.scores) or self._journals[0] or now - self.born > 90      # журналы читает фоновый поток
        if (self.smart_on and warm and not self.harvest_running() and not self.finder_running() and now >= state.get("harvest_next", 0)
                and now - state.get("fast_pause", 0) >= FAST_PAUSE):
            self.smart_harvest(now)
        stale = self.smart_on and self.judge_stale(now)
        if stale:
            self.harvest_stop(stale)
            self.smart_set(harvest_next=now)
        if self.busy() or self.pending or self.waiting:
            return
        if self.rush(now, fresh=True):
            self.start("phone-vec")
            return
        if self.harvest_waiting(now):
            self.start("scan")
            return
        if not self.model:                        # первую модель обучаем сами, как в авто-цикле
            info = self.train_info()
            if (info["total"] >= 30 and info["pos"] >= 5 and info["neg"] >= 5
                    and getattr(self, "_auto_try", None) != info["total"]):
                self._auto_try = info["total"]
                self.start_full()
                return
        fast = self.fast_left = self.fast_missing()
        if fast and not self.fast_asked:          # очередь считали по старым правилам: пересчитать
            self.fast_asked = True
            store.put("phone_vec", None)
        vectors = store.get("phone_vec") or {}
        seeing = now >= state.get("vision_next", 0)
        # Пока человек листает «Лучшие», рейтинг под ним не меняем.
        calm = self.mode not in ("best", "fix") or now - self.last_user > SMART_QUIET
        if self.model and calm:
            since = store.db.execute("SELECT COUNT(*) FROM ratings WHERE ts>?",
                                     (self._last_full_ts(),)).fetchone()[0]
            rested = now - state.get("full_ts", 0) >= SMART_FULL_HOURS * 3600
            sighted = vectors.get("rated") == 0 and not state.get("sighted")   # векторы оценённых впервые готовы
            big_ready = (store.get("big_vec") or {}).get("rated") == 0 and not state.get("sighted_big")
            tried = state.get("fast_ts", 0)       # обучение могли оборвать (перезапуск панели, Android): тогда 6 часов не ждём
            ready = fast and fast[0] >= fast[1] and (
                now - tried >= 6 * 3600 or self._last_full_ts() < tried and (not self.fast_tried or now - tried >= 1800))
            if ready:                             # быстрая нейросеть посмотрела достаточно: пора ей судить при сборе
                self.fast_tried = True
                self.smart_set(fast_ts=now, fast_pause=now)
                if self.harvest_running():        # вместе им тесно и по памяти, и по процессору; зато потом сбор пойдёт в разы быстрее
                    self.harvest_stop("на паузе: обучаю быструю нейросеть, потом продолжу в разы быстрее")
            outdated = self.model.d.get("rev", 0) < MODEL_REV and now - state.get("rev_ts", 0) >= 6 * 3600
            if outdated:
                self.smart_set(rev_ts=now)
            compare = bool(store.get("view_ready"))       # посмотрел выборку целиком: пора сравнить на ваших оценках
            if compare:
                store.put("view_ready", None)
            if sighted or ready or big_ready or outdated or compare or (
                    rested and since >= (SMART_FULL_NEW if now - self._last_full_ts() >= 20 * 3600 else full_gap(self.ratings_count()))):
                self.smart_set(full_ts=now, sighted=state.get("sighted") or sighted,
                               sighted_big=state.get("sighted_big") or big_ready)
                self.start_full()
                return
            stale = now - state.get("scores_ts", 0) >= SMART_FULL_HOURS * 3600
            if state.get("need_scores") and (stale or not seeing or (vectors and not self.smart_on) or
                                             vectors.get("rated", 1) + vectors.get("rest", 1) == 0):
                self.start("scores")
                return
        if calm and self.take_due(now):
            self.take()
            return
        # сбор с сильной нейросетью в разы медленнее: ради быстрой один раз потеснимся
        hurry = bool(fast) and (vectors["rated"] > 0 if "rated" in vectors else fast[0] < fast[1])
        if self.judge_busy(now) and not self.night().get("stage") and not hurry:
            return                                # две нейросети сразу мешают друг другу: сначала отбор при скачивании
        left = vectors.get("rated", 1) + vectors.get("rest", 1)
        if self.night().get("stage") and self.job_act == "phone-vec" and self.big_wanted(state, now):
            self.start("big-vec")                 # ночью нейросети работают по очереди: обе важны
        elif seeing and left > 0 and (self.smart_on or not vectors):    # разовому поиску хватает одной порции
            self.start("phone-vec")
        elif self.big_wanted(state, now):
            self.start("big-vec")
        elif not self.smart_on and self.harvest is None and not state.get("need_scores"):
            self.smart_set(once=False)            # разовый поиск закончен
            self.smart_note = " ".join(x for x in ("Поиск закончен.", self.harvest_last,
                                                   "Рейтинг готов: нажмите «Лучшие фото».") if x)

    # ── «Ночная учёба»: обе нейросети смотрят всё, что успеют, под утро полное обучение и отчёт ──
    def night(self):
        return self.app.store.get("night") or {}

    def ratings_count(self):
        return self.app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]

    def night_counts(self):
        one = lambda sql: self.app.store.db.execute(sql).fetchone()[0]
        return {"seen": one("SELECT COUNT(*) FROM phone_vectors WHERE length(vec)>0")
                + one("SELECT COUNT(*) FROM whole_vectors WHERE length(vec)>0")
                + one("SELECT COUNT(*) FROM photo_vectors WHERE length(vec)>0")
                + one("SELECT COUNT(*) FROM third_vectors WHERE length(vec)>0")
                + one("SELECT COUNT(*) FROM deep_vectors WHERE again AND length(vec)>0"),      # пересмотренные ради подробностей
                "photos": one("SELECT COUNT(*) FROM photos"), "last": one("SELECT COALESCE(MAX(rowid),0) FROM photos")}

    def night_quality(self):
        """Точность вслепую: на незнакомых сериях, если она посчитана, иначе обычная."""
        metrics = (self.app.store.get("model") or {}).get("metrics") or {}
        return (metrics.get("check") or {}).get("strict"), metrics.get("pairs")

    def night_toggle(self, data):
        store, night = self.app.store, self.night()
        if night.get("stage"):
            self.night_end(night)
            return "Ночная учёба остановлена. Всё посчитанное сохранено, текущая порция закончится сама."
        if not self.model:
            return "Сначала обучите модель на своих оценках («Ещё» → «Ручные инструменты» → «Обучить»)."
        trial = str(data.get("hour")) == "0"       # проверка: 10 минут просмотра и сразу обучение
        try:
            hour = max(0, min(int(data.get("hour", 7)), 23))
        except (TypeError, ValueError):
            hour = 7
        now = time.time()
        morning = list(time.localtime(now))
        morning[3:6], morning[8] = [hour, 0, 0], -1
        until = time.mktime(time.struct_time(morning))
        if until <= now + NIGHT_FINISH:
            morning[2] += 1
            until = time.mktime(time.struct_time(morning))
        if trial:
            until = now + 1200
        store.put("night", {"stage": "look", "began": now, "until": until, "finish": 600 if trial else self.night_finish(),
                            "smart": self.smart_on, "auto": self.autotrain_on,
                            "quality": self.night_quality(), "ratings": self.ratings_count(), **self.night_counts()})
        if not trial:
            store.put("night_last", now)
        store.put("night_model", store.get("model"))    # сравнивать будем с тем, что было вечером
        store.put("phone_vec", None)              # пересчитать, сколько осталось, уже по ночным правилам
        store.put("big_vec", None)
        store.put("night_report", "")
        self.smart_set(sighted=False)
        if not self.smart_on:
            self.smart_toggle(data)
        else:
            self.smart_set(harvest_next=0, vision_next=0, big_next=0)
        if trial:
            return ("🌙 Проверка ночи: около 10 минут просмотра, потом обучение и отчёт здесь же. "
                    "Обычная ночь делает то же самое, только дольше.")
        return (f"🌙 Учусь до {hour}:00. Поставьте телефон на зарядку, включите Wi-Fi, Termux не закрывайте. "
                "Утром здесь будет отчёт.")

    def night_finish(self):
        """За сколько секунд до утра начать обучение: прошлое полное обучение с тройным запасом, остальное время нейросети смотрят фото."""
        seconds = (self.model.d.get("metrics") or {}).get("seconds") if self.model.d.get("full") else None
        return max(1200, min(900 + 3 * int(seconds), NIGHT_FINISH)) if seconds else NIGHT_FINISH

    def night_end(self, night, report=""):
        self.app.store.put("night", {})
        self.app.store.put("night_report", report and f"({day_time(time.time())}) {report}")
        self.app.store.put("night_model", None)
        self.smart_on, self.autotrain_on = bool(night.get("smart")), bool(night.get("auto", True))
        self.app.store.put("smart_on", self.smart_on)
        self.app.store.put("autotrain_on", self.autotrain_on)

    def night_due(self, now):
        """Пора ли автопилоту самому начать ночную учёбу: ночь, телефоном час не пользовались, этой ночью ещё не учились."""
        return (self.smart_on and bool(self.smart_get().get("pilot")) and bool(self.smart_settings()["night"]) and self.model is not None
                and not self.night().get("stage") and time.localtime(now).tm_hour in NIGHT_HOURS
                and now - self.last_user >= 3600 and now - (self.app.store.get("night_last") or 0) >= 12 * 3600)

    def night_tick(self, now):
        """True: ночь сама решила, что делать, обычному умному режиму пока ждать."""
        night, store = self.night(), self.app.store
        stage = night.get("stage")
        if not stage:
            return False
        idle = not (self.busy() or self.pending or self.waiting)
        if stage == "look":
            phone, big = store.get("phone_vec") or {}, store.get("big_vec") or {}
            state = self.smart_get()
            looked = (idle and phone and phone.get("rated", 0) + phone.get("rest", 0) == 0 and state.get("sighted")
                      and not self.harvest_running() and now < state.get("harvest_next", 0)
                      and not state.get("need_scores") and not self.big_wanted(state, now)
                      and night.get("dry", NIGHT_DRY) >= NIGHT_DRY)       # иначе скоро начнётся следующий сбор
            if now < night["until"] - night.get("finish", NIGHT_FINISH) and not looked:
                return False
            if self.harvest_running():
                self.harvest_stop("остановлен перед утренним обучением")      # скачанное сохраняется
                return True                       # и до обучения попадёт в панель: сначала сканирование
            if not idle:
                return True                       # порция закончится, и начнём обучение
            base = {}
            if self.ratings_count() - night.get("ratings", 0) >= 10 and "ratings" in night:
                # вы оценивали во время ночи: вечерняя модель этих оценок не знает, сравниваем с последней
                store.put("night_model", store.get("model"))
                base = {"base": self.night_quality()}
            store.put("night", {**night, "stage": "train", **base})
            self.start_full()
            return True
        if not idle:
            return True
        old, new = night.get("quality") or [None, None], self.night_quality()
        stricter = bool(store.get("night_model")) and store.get("night_model").get("rev", 0) != self.model.d.get("rev", 0)
        if stricter:                              # вечером модель проверяли иначе: её число с новым не сравнить
            old, night = [None, None], {k: v for k, v in night.items() if k != "base"}
        kind = 0 if old[0] is not None and new[0] is not None else 1
        old, new = old[kind], new[kind]
        line = night["base"][kind] if night.get("base") else old
        failed = self.done.startswith(("Ошибка", "Задача прервана"))
        if stage == "train" and store.get("night_model") and (
                failed or line is not None and new is not None and new < line - 0.01):
            check = store.get("view_check")
            if check and check["win"] and (store.get("night_model").get("view") or "center") == "center":
                store.put("view_check", {**check, "win": False})      # новый взгляд ночью не помог: завтра не повторять
            check = store.get("deep_check")
            if check and check["win"] and not (store.get("night_model").get("emb") or {}).get("deep"):
                store.put("deep_check", {**check, "win": False})
            save_model(store, store.get("night_model"))       # утром модель не должна быть хуже, чем вечером
            self.model = load_model(store)
            store.put("night", {**night, "stage": "back", "why": self.done[:150] if failed else ""})
            self.start("scores")
            return True
        now_counts = self.night_counts()
        lines = [f"🌅 Ночь закончена. Нейросети посмотрели фото: {max(0, now_counts['seen'] - night['seen'])}, "
                 f"новых найдено: {max(0, now_counts['photos'] - night['photos'])}."]
        lines += self.night_harvest(night)
        if now_counts["photos"] <= night["photos"]:
            lines.append("Почему нет новых: " + (self.harvest_last or self.smart_note or "сбор не запускался."))
        if stage == "back":
            lines.append("Новое обучение не получилось лучше, оставил " + (
                "модель, которая уже знает ваши последние оценки. " if night.get("base") else "вечернюю модель. ") + night.get("why", ""))
        elif old is not None and new is not None:
            lines.append(f"Угадывает ваш вкус вслепую: {old:.1%} → {new:.1%}."
                         + (" Это одно и то же: разница до 1% случайна, растёт число от ваших новых оценок."
                            if abs(new - old) < 0.01 else ""))
        elif stricter and new is not None:
            lines.append(f"Угадывает ваш вкус вслепую: {new:.1%}. С вечерним числом не сравниваю: проверка стала строже.")
        lines.append("Теперь откройте «Оценки»: урок и лучшие новые фото уже готовы.")
        self.night_end(night, "\n".join(x.strip() for x in lines))
        return False

    def night_harvest(self, night):
        """Строки утреннего отчёта о сборе: сколько скачано, что тормозило, сколько среди нового хороших."""
        runs = [r for r in self.app.store.get("harvest_log") or [] if r["end"] > night.get("began", time.time())]
        lines, total = [], lambda key: sum(r[key] for r in runs)
        if runs:
            hours = sum(r["end"] - max(r["start"], night["began"]) for r in runs) / 3600
            saved, looked, known, blind = total("saved"), total("looked"), total("known"), sum(r.get("blind", 0) for r in runs)
            lines.append(f"Сбор: скачано {saved} за {how_long(hours * 3600)}, в среднем {saved / max(hours, 1 / 60) / 60:.0f} фото в минуту"
                         + (f"; модель посмотрела {looked} и отсеяла {total('refused')}" if looked else "")
                         + (f"; съёмками, без просмотра, взято {blind}" if blind else "") + ".")
            busy = total("busy") / max(1.0, sum(r["end"] - r["start"] for r in runs))
            why = [text for true, text in (
                (total("asked") >= 3, f"сайты {total('asked')} раз просили помедленнее"),
                (known > 3 * max(looked, saved), "на ваших ссылках почти всё уже знакомо, добавьте новые ссылки или теги"),
                (busy > 0.8, "телефон: нейросеть сборщика была занята почти всё время"),
                (looked > 200 and saved < 0.15 * looked, "вкус: подходит меньше одного фото из семи")) if true]
            if why:
                lines.append("Что сдерживало: " + "; ".join(why) + ".")
        found = {r[0]: self.scores[r[0]][0] for r in self.app.store.db.execute(
            "SELECT path FROM photos WHERE rowid>?", (night["last"],)) if r[0] in self.scores} if "last" in night else {}
        fresh = list(found.values())
        if fresh:
            high, good = sum(v >= 7.5 for v in fresh), sum(5.5 <= v < 7.5 for v in fresh)
            lines.append(f"Среди новых по мнению модели 8/10 и выше: {high}, 6–7/10: {good}.")
            line, kinds = self.fresh_line(), {True: [], False: []}
            for rows in self.journal_rows().values():
                for path, _start, _site, judged in rows:
                    if path in found:
                        kinds[judged].append(found[path] >= line)
            if min(map(len, kinds.values())) >= 20:       # что из этого пропустила модель, а что пришло заодно
                share = {judged: sum(row) / len(row) for judged, row in kinds.items()}
                lines.append(f"Балл {line} и выше у {share[True]:.0%} фото, которые модель выбрала сама, и у {share[False]:.0%} взятых без просмотра.")
        return lines

    def night_info(self):
        night = self.night()
        if not night.get("stage"):
            return {"on": False, "text": self.app.store.get("night_report") or ""}
        until = time.strftime("%H:%M", time.localtime(night["until"]))
        seen = max(0, self.night_counts()["seen"] - night["seen"])
        step = {"look": f"уже посмотрено за ночь: {seen}", "train": "полное обучение",
                "back": "возвращаю вечернюю модель"}[night["stage"]]
        return {"on": True, "text": f"🌙 Ночная учёба до {until}: {step}."}

    def big_installed(self):
        try:
            return _big_module().model_path().is_file()
        except Exception:
            return False

    def third_installed(self):
        try:
            return _big_module().third_path().is_file()
        except Exception:
            return False

    def big_wanted(self, state, now):
        """Сильная и третья нейросети работают последними: перепроверяют то, что быстрые модели посчитали лучшим."""
        if not self.scores or now < state.get("big_next", 0) or not (self.big_installed() or self.third_installed()):
            return False
        big = self.app.store.get("big_vec") or {}
        if not self.smart_on:                     # разовому поиску одна порция
            return big.get("ts", 0) < state.get("once_ts", 0)
        # всё просмотрено: снова только после нового рейтинга, если прошлый заход что-то дал
        return (not big or big.get("rated", 0) + big.get("top", 0) > 0
                or state.get("scores_ts", 0) > big.get("ts", 0) and big.get("ts", 0) < now - 60)

    def journal_rows(self, fresh=False):
        """Журналы сборщика: {журнал: [(фото, ссылка, сайт, смотрела ли модель до скачивания)]}. Перечитываются только изменившиеся.

        В работающей панели папку обходит фоновый поток (fresh), кнопкам хватает того, что он нашёл."""
        if self.later and not fresh and self._journals[1]:
            return {name: rows for name, (_mark, rows) in self._journals[1].items()}
        old, now, name = self._journals[1], {}, _harvest_module().MANIFEST
        for root, _dirs, files in os.walk(str(Path(self.app.source) / "Harvest")):
            if name not in files:
                continue
            journal = os.path.join(root, name)
            try:
                info = os.stat(journal)
                mark = (info.st_size, info.st_mtime_ns)
                if journal in old and old[journal][0] == mark:
                    now[journal] = old[journal]
                    continue
                rows = []
                with open(journal, encoding="utf-8", errors="replace") as handle:
                    for text in handle:
                        try:
                            row = json.loads(text)
                            start = sys.intern(str(row.get("start") or ""))
                            site = sys.intern(urlparse(start or str(row.get("page") or "")).netloc)
                            rows.append((os.path.join(root, str(row["file"])), start, site, row.get("score") is not None))
                        except (ValueError, KeyError, TypeError, AttributeError):
                            continue
            except OSError:
                continue
            now[journal] = (mark, rows)
        self._journals = (time.time(), now)
        return {journal: rows for journal, (_mark, rows) in now.items()}

    def source_stats(self):
        """Что дала каждая ссылка и каждый сайт: ({ссылка: [фото, удачных]}, {сайт: [фото, удачных]}, обычная доля).

        Удачное = вам понравилось, а если вы его ещё не оценили, то модель ставит его в верхние 10%."""
        db = self.app.store.db
        order = sorted((v[0] for v in self.scores.values()), reverse=True)
        line = order[len(order) // 10] if order else 99.0
        verdict = {}
        for path, score in db.execute("SELECT p.path,r.score FROM photos p JOIN ratings r ON r.dhash=p.dhash"):
            verdict[path] = score >= STRONG_PLUS
        links, sites, total = {}, {}, [0, 0]
        for rows in self.journal_rows().values():
            for path, start, site, _judged in rows:
                if path in verdict:
                    good = verdict[path]
                elif path in self.scores:
                    good = self.scores[path][0] >= line
                else:
                    continue
                for cell in (total, sites.setdefault(site, [0, 0]), links.setdefault(start, [0, 0])):
                    cell[0] += 1
                    cell[1] += good
        links.pop("", None)
        return links, sites, (total[1] + 1) / (total[0] + 10)

    def site_maps(self):
        """Сколько всего на сайтах: ({сайт: итог карты}, {ссылка: размер списка}). Файлы пишет сборщик, читаем изменившиеся."""
        module, maps, lists, now = _harvest_module(), {}, {}, {}
        for name in (module.MAP_INFO, module.Marks.NAME):
            for path in Path(self.app.source).glob("Harvest/*/" + name):
                try:
                    mark = path.stat().st_mtime_ns
                    old = self._maps.get(path)
                    now[path] = old if old and old[0] == mark else (mark, json.loads(path.read_text(encoding="utf-8")))
                    data = now[path][1]
                    if name == module.MAP_INFO:
                        maps[data["site"]] = data
                    else:
                        lists.update({url: row for url, row in data.items() if row.get("per")})
                except (OSError, ValueError, KeyError, AttributeError, TypeError):
                    continue
        self._maps = now
        return maps, lists

    @staticmethod
    def map_say(info):
        """Размер сайта: (коротко, подробно)."""
        show = lambda n: f"{n:,}".replace(",", " ")
        if not info:
            return "", ""
        if info.get("way") == "fail":
            return "🗺 Не смогла посчитать съёмки: сайт не открылся.", ""
        if info.get("way") != "map":
            return "", "🗺 Сайт не публикует список своих съёмок, поэтому общее число неизвестно. Размер отмеченных ссылок показан ниже."
        total, (shots, seen) = info.get("total", 0), info.get("frames") or (0, 0)
        about = "не меньше " if info.get("more") else "примерно "
        photos = round(total * shots / seen, -2 if total * shots / seen >= 1000 else -1) if seen >= 5 else 0
        return (f"🗺 Съёмок на сайте {about}{show(total)}, новых осталось {show(info.get('left', 0))}.",
                "🗺 " + (f"Это около {show(int(photos))} фото. " if photos else "") + f"Вы уже брали фото из {show(info.get('have', 0))} съёмок, "
                f"не в вашем вкусе {show(info.get('passed', 0))}. Посчитано {day_time(info.get('at') or info.get('ts', 0))}.")

    @staticmethod
    def list_say(row):
        """Размер одного тега или раздела."""
        if not row or not row.get("last") or row["last"] * row["per"] < row["per"] + 1:
            return ""
        total, seen = row["last"] * row["per"], row.get("page", 0) - len(row.get("back") or [])
        left = (row["last"] - seen) * row["per"] if row.get("sure") and 1 < seen <= row["last"] else None
        show = lambda n: f"{n:,}".replace(",", " ")
        return (f"{'≈' if row.get('sure') else 'не меньше '}{show(total)} съёмок" + (f", ещё не смотрела ≈{show(left)}" if left else ""))

    def map_links(self, links, pilot):
        """«https://сайт/#map» для отмеченных сайтов: сборщик берёт новые съёмки по карте сайта, не листая списки.

        У автопилота для всех отмеченных сайтов, по кнопке только там, где отмечен сайт целиком."""
        maps, out, off, now = self.site_maps()[0], {}, set(self.links_off()), time.time()
        for url in links:
            parts, site = urlparse(url), site_host(url)
            info, link = maps.get(site) or {}, f"{parts.scheme}://{parts.netloc}/#map"
            whole = parts.path in ("", "/") and not parts.query and not parts.fragment
            rest = {"none": 7, "fail": 1 / 24}.get(info.get("way"), 0 if info.get("left") else 1)      # нечего брать: когда заглянуть снова
            if (pilot or whole) and link not in links and link not in off and now - info.get("ts", 0) >= rest * 86400:
                out.setdefault(site, link)
        return list(out.values())[:20]

    def map_likes(self):
        """Чем помочь сборщику выбирать съёмки по карте: ваши оценки скачанных фото и теги по вашему вкусу."""
        name, marks = re.compile(r"_\d{5,}_[0-9a-f]{8}\.\w+$"), {}
        for path, score in self.app.store.db.execute("SELECT path,score FROM ratings WHERE path!=''"):
            if name.search(path or ""):
                marks[os.path.basename(path)] = 1.0 if score >= STRONG_PLUS else 0.4 if score >= LIKE_LINE else 0.0
        base = (self.tag_info() or {}).get("base") or 0.25
        tags = {tag["name"]: tag["rate"] / 100 if tag["rate"] is not None else base + 0.15 for tag in self.fav_tags()["tags"]}
        return {"marks": marks, "tags": tags, "base": base}

    def map_count(self, links=()):
        """Посчитать, сколько на сайтах съёмок: отдельный процесс, фото не качает. Если уже считает, ссылки подождут."""
        self.count_wait = list(dict.fromkeys([*self.count_wait, *links]))[:500]
        if not self.count_wait or self.map_proc and self.map_proc["proc"].poll() is None:
            return
        script, folder = Path(__file__).resolve().parent / "neiro_harvest.py", Path(self.app.db_path).parent
        (folder / "logs").mkdir(parents=True, exist_ok=True)
        todo, self.count_wait = self.count_wait, []
        listed = folder / "count_links.txt"
        listed.write_text("\n".join(todo) + "\n", encoding="utf-8")
        command = [sys.executable, "-u", str(script), "--count", "--list", str(listed), "--root", str(self.app.source)]
        if os.environ.get("NEIRO_TEST_LOCAL"):
            command.append("--allow-local")
        with contextlib.suppress(OSError), open(folder / "logs" / "count.log", "w", encoding="utf-8") as log:
            self.map_proc = {"proc": subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT),
                            "ts": time.time(), "sites": {site_host(url) for url in todo}}

    def counting(self, site, info):
        """Считает ли программа этот сайт прямо сейчас."""
        busy = self.map_proc and self.map_proc["proc"].poll() is None and site in self.map_proc["sites"]
        return bool(busy and (info or {}).get("ts", 0) < self.map_proc["ts"] - 1 or any(site_host(url) == site for url in self.count_wait))

    def source_shares(self, urls, total):
        """Сколько фото взять с каждой ссылки: удачным больше, но пятая часть делится поровну, чтобы не застрять."""
        links, sites, base = self.source_stats()
        value, loved = {}, set(self.app.store.get("liked_sites") or [])
        for url in urls:
            n, good = sites.get(urlparse(url).netloc, (0, 0))
            site = (good + 20 * base) / (n + 20)
            n, good = links.get(url, (0, 0))
            value[url] = (good + 20 * site) / (n + 20) + (0.1 if site_host(url) in loved else 0)
        counts, pull = self.site_counts(), {}
        for url, v in value.items():              # где почти всё уже есть у вас, нового столько не набрать; карта, наоборот, там и нужна
            known = self.site_repeats(counts.get(site_host(url))) or 0
            pull[url] = (v * (0.4 + 0.6 * known if url.endswith("/#map") else 1 - 0.7 * known)) ** 2
        weight = sum(pull.values()) or 1.0
        return {url: max(1, round(total * (0.2 / len(urls) + 0.8 * v / weight))) for url, v in pull.items()}, value

    def favourite_links(self):
        """Поле ссылок пустое: любимые теги, а без них ссылки, которые уже давали удачные фото."""
        mine = [t["url"] for t in self.fav_tags()["tags"] if str(t["url"]).startswith("http")]
        if mine:
            return mine
        links, _sites, base = self.source_stats()
        good = [(-(k + 5 * base) / (n + 5), url) for url, (n, k) in links.items() if k]
        return [url for _v, url in sorted(good)]

    def fresh_places(self, links, pilot=False):
        """К вашим ссылкам: места по вашему вкусу на отмеченных сайтах. Автопилоту несколько всегда, а когда новое кончается, больше.

        Это любимые теги и теги удачных фото (их адреса сборщик запоминает на тех же сайтах), удачные ссылки и найденные теги."""
        try:
            live = json.loads((Path(self.app.db_path).parent / "harvest_live.json").read_text(encoding="utf-8"))
            saved = sum(row.get("saved", 0) for row in live["sites"].values())
            dry = live["done"] and (not saved or saved < (live.get("target") or 0) / 4)
            total = lambda *keys: sum(row.get(key, 0) for row in live["sites"].values() for key in keys)
            stuck = pilot and total("skipped", "duplicates") > 2 * max(50, total("looked", "trusted"))
        except (OSError, ValueError, KeyError, TypeError, AttributeError):
            dry = stuck = False
        count = PLACES_STUCK if stuck else PLACES_DRY if dry else PLACES_MORE if pilot else 0
        if not count:
            return []
        known, now, key = set(re.split(r"[\s,;]+", links)), time.time(), _harvest_module().site_key
        mine, off = {key(url) for url in known}, set(self.links_off())
        found = self.favourite_links()[:60]
        if self.tag_list:
            found += [self.tag_list[i].get("url", "") for i in self.smart_tags(max(5, count))[0]]
        used = self.app.store.get("place_used") or {}     # недавние отдыхают: каждый раз другие места
        found = [url for url in dict.fromkeys(found) if url.startswith("http") and url not in known | off and key(url) in mine]
        return sorted(found, key=lambda url: now - used.get(url, 0) < SMART_TAG_REST)[:count]

    def smart_harvest(self, now):
        chosen, settings, state = [], self.smart_settings(), self.smart_get()
        free = self.smart_free_gb()
        if free < SMART_FREE_GB:
            self.smart_note = f"Сбор на паузе: свободно {free:.1f} ГБ, нужно хотя бы {SMART_FREE_GB}."
            return
        request = {"count": settings["count"], "speed": settings["speed"], "after": False, "marked": now}
        if "http" in settings["links"]:
            more = self.fresh_places(settings["links"], bool(state.get("pilot")))
            maps = self.map_links(self.my_links(), bool(state.get("pilot")))
            request.update(links="\n".join([settings["links"], *maps, *more]), tags=settings["tags"], spread=True)
            where = ("по вашим ссылкам" + (f" и ещё {len(more)} местам по вашему вкусу" if more else "")
                     + (", новое беру по картам сайтов" if maps else ""))
            if more:
                used = {**(self.app.store.get("place_used") or {}), **dict.fromkeys(more, now)}
                self.app.store.put("place_used", dict(sorted(used.items(), key=lambda kv: -kv[1])[:2000]))
        elif self.links_off():
            self.smart_note = "Ни один сайт не отмечен. Поставьте галочки на странице «Сайты»."
            return
        elif self.tag_list:
            chosen, why = self.smart_tags(settings["tags"])
            request.update(tag_idx=chosen, exact=True)
            where = f"теги: {why}"
        elif self.favourite_links():
            request.update(links="\n".join(self.favourite_links()[:settings["tags"]]), tags=settings["tags"], spread=True)
            where = "по вашим любимым местам"
        else:
            self.smart_note = ("Чтобы я сам искал новые фото, вставьте ссылки в разделе «Сайты» или один раз найдите "
                               "теги: «Сайты» → «Выбрать теги списком».")
            return
        if state.get("pilot") or settings["total"]:
            request["share_total"] = settings["total"] or None
        reply = self.harvest_start(request)
        started = reply.startswith("Сбор запущен")
        self.smart_note = (f"Собираю фото ({where}), {'всего до %d новых, больше оттуда, где вам чаще нравится' % (settings['total'] or settings['count'] * (self.harvest or {}).get('links', 1)) if 'share_total' in request else 'до %d новых с каждой ссылки' % settings['count']}." if started else reply)
        self.smart_set(harvest_next=now + (settings["hours"] * 3600 if started else 3600))
        if started and chosen:
            used = self.app.store.get("smart_tag_used") or {}
            used.update({self.tag_list[i].get("url", ""): now for i in chosen})
            self.app.store.put("smart_tag_used", dict(sorted(used.items(), key=lambda kv: -kv[1])[:5000]))

    # ── Страница «Сайты»: сколько дал каждый, с каких качать (галочки) и что советую ──
    def links_off(self):
        """Ссылки без галочки: остаются в списке, но сбор их не берёт."""
        on = set(self.my_links())
        return [url for url in self.app.store.get("links_off") or [] if url not in on]

    def links_put(self, on, off):
        self.smart_settings({"links": "\n".join(on)})
        self.app.store.put("links_off", [url for url in off if url not in on][-2000:])

    def site_counts(self, ended=None, end=0.0):
        """Чем кончались встречи с фото на каждом сайте: {сайт: {ts, last: последний сбор, run: этот сбор, mix: недавние сборы}}.

        ended: закончившийся сбор, запомнить его (в mix прошлые сборы весят вдвое меньше). Без него: вместе с идущим сейчас."""
        kept, live = self.app.store.get("site_counts") or {}, ended
        if live is None:
            try:
                live = json.loads((Path(self.app.db_path).parent / "harvest_live.json").read_text(encoding="utf-8"))
            except (OSError, ValueError):
                live = {}
        sites = dict(kept.get("sites") or {})
        if not isinstance(live, dict) or not live.get("started") or live["started"] == kept.get("start"):
            return sites
        now = ended is None and self.harvest_running()
        for name, row in (live.get("sites") or {}).items():
            site, row = name.lower().removeprefix("www."), {k: v for k, v in row.items() if v}
            old = sites.get(site) or {}
            if row:
                mix = old.get("mix") or {}
                sites[site] = {**old, "mix": {k: round(mix.get(k, 0) / 2 + row.get(k, 0), 1) for k in mix.keys() | row.keys()},
                               **({"run": row} if now else {"last": row, "ts": end or live["started"]})}
        if ended is not None:
            self.app.store.put("site_counts", {"start": live["started"], "sites": sites})
        return sites

    @staticmethod
    def site_repeats(count):
        """Какая доля встреченных на сайте фото у вас уже есть. None: встретилось меньше 50."""
        mix = (count or {}).get("mix") or {}
        total = lambda *keys: sum(mix.get(key, 0) for key in keys)
        known, new = total("skipped", "duplicates"), max(total("looked", "trusted"), total("saved", "refused"))
        return known / (known + new) if known + new >= 50 else None

    def site_table(self):
        """Счёт по всем фото: ({сайт: {n, day, top, pace, seen, good}}, обычная доля удачных, {ссылка: [фото, удачных]})."""
        db, began, (made, took, had, ready) = self.app.store.db, time.time(), self._site_table
        mark = (db.execute("SELECT COUNT(*) FROM photo_from").fetchone()[0], self.scores_mark())
        if began - made < (SITES_FRESH if had == mark else 3 + 20 * took):      # пришли новые фото: чуть раньше
            return ready
        midnight = time.mktime((*time.localtime()[:3], 0, 0, 0, 0, 0, -1))
        links, hosts, base = self.source_stats()
        rates, rated = self.site_rates()[0], {h for h, in db.execute("SELECT dhash FROM ratings WHERE dhash IS NOT NULL")}
        table = {site: {"n": n, "day": 0, "top": rates.get(site, (0, 0, 0))[2], "pace": None, "seen": 0, "good": 0}
                 for site, n in db.execute("SELECT site,COUNT(*) FROM photo_from GROUP BY site")}
        times, bounds = {}, path_bounds(str(Path(self.app.source) / "Harvest") + "/")
        for site, hsh, path, when in db.execute("SELECT f.site,f.dhash,p.path,p.mtime FROM photos p JOIN photo_from f ON f.dhash=p.dhash "
                                                "WHERE p.path>=? AND p.path<?", bounds):
            table[site]["day"] += when >= midnight
            table[site]["top"] += path in self.scores and self.scores[path][0] >= 7.5 and hsh not in rated
            times.setdefault(site, []).append(when)
        for site, moments in times.items():       # скорость по времени файлов: перерывы между сборами не в счёт
            moments = sorted(moments)[-500:]
            spent = sum(gap if gap <= 600 else 60 for gap in (b - a for a, b in zip(moments, moments[1:])))
            table[site]["pace"] = min(999.0, len(moments) / max(1, spent) * 60) if len(moments) >= 20 else None
        for host, (seen, good) in hosts.items():
            cell = table.get(host.lower().removeprefix("www."))
            if cell:
                cell["seen"] += seen
                cell["good"] += good
        self._site_table = (time.time(), time.time() - began, mark, (table, base, links))
        return self._site_table[3]

    def site_rows(self):
        """Строки страницы: по каждому сайту ссылки с галочками, счёт, теги по вкусу и совет."""
        (table, base, starts), counts, flow = self.site_table(), self.site_counts(), {}
        if self.harvest_running() and self.harvest.get("kind") != "tags":
            live = self.harvest_read()            # первую минуту: средняя с начала сбора
            recent = self.harvest_recent(live) or {"sites": live.get("sites") or {}, "minutes": max(0.2, (time.time() - live.get("started", time.time())) / 60)}
            flow = {name.removeprefix("www."): row.get("saved", 0) / recent["minutes"] for name, row in recent["sites"].items()}
        groups, store = {}, self.app.store
        for on, urls in ((True, self.my_links()), (False, self.links_off())):
            for url in urls:
                groups.setdefault(site_host(url), []).append((url, on))
        mine, gone, loved = set(groups), set(store.get("sites_gone") or []), set(store.get("liked_sites") or [])
        for url in sorted(starts, key=lambda u: -(starts[u][1] + 5 * base) / (starts[u][0] + 5)):      # откуда качала раньше: лучшие ссылки
            site = site_host(url)
            if site and site not in mine and site not in gone and len(groups.get(site, ())) < 3:
                groups.setdefault(site, []).append((url, False))
        likes, unsafe, (maps, lists) = self.fav_tags()["tags"], _harvest_module().UNSAFE, self.site_maps()
        auto = set(self.map_links(self.my_links(), bool(self.smart_get().get("pilot"))))
        self.site_tags()
        rows = []
        for site, links in groups.items():
            cell = table.get(site) or {"n": 0, "day": 0, "top": 0, "pace": None, "seen": 0, "good": 0}
            count, here, listed = counts.get(site) or {}, self._tag_files[2].get(site, {}), {url for url, _on in links}
            repeats, last, run = self.site_repeats(count), count.get("last") or {}, count.get("run") or {}
            tags = [{"name": t["name"], "url": here[t["name"]], "rate": t["rate"], "mine": t["mine"]} for t in likes
                    if here.get(t["name"]) and here[t["name"]] not in listed and not unsafe.search(t["name"])][:6]
            more = [f"Сегодня скачано {cell['day']}." if cell["day"] else "", f"В этом сборе уже {run['saved']}." if run.get("saved") else "",
                    f"Прошлый сбор, {day_time(count['ts'])}: {last.get('saved', 0)} фото." if count.get("ts") else "",
                    f"Из 100 встреченных {repeats * 100:.0f} уже есть у вас." if repeats is not None else ""]
            info = maps.get(site)
            if site in mine and (info or {}).get("way") == "map" and not any(url.endswith("/#map") for url, _on in links):
                parts = urlparse(links[0][0])
                url = f"{parts.scheme}://{parts.netloc}/#map"
                links.append((url, url in auto))
            short, long = ("⏳ Считаю, сколько там фото…", "") if self.counting(site, info) else self.map_say(info)
            row = {"site": site, "map": short, "size": long, "on": any(on for _url, on in links), "old": site not in mine, "loved": site in loved, "n": max(cell["n"], run.get("saved", 0)), "top": cell["top"],
                   "good": round(100 * cell["good"] / cell["seen"]) if cell["seen"] >= 20 else None,
                   "pace": round(flow[site]) if flow.get(site) else round(cell["pace"]) if cell["pace"] else None, "live": bool(flow.get(site)),
                   "more": " ".join(filter(None, more)), "tags": tags,
                   "links": [{"url": url, "on": on, "n": starts.get(url, (0, 0))[0], "check": self.probes.get(url, False), "size": self.list_say(lists.get(url)),
                              "good": round(100 * starts[url][1] / starts[url][0]) if starts.get(url, (0, 0))[0] >= 20 else None} for url, on in links]}
            row["mark"], row["say"], row["want"] = self.site_say(row, cell, base, repeats, last, (info or {}).get("left", 0))
            row["value"] = (cell["good"] + 20 * base) / (cell["seen"] + 20) * (1 - 0.7 * (repeats or 0))
            rows.append(row)
        return sorted(rows, key=lambda row: (not row["on"], row["mark"] == "bad", -row["value"])), base

    @staticmethod
    def site_say(row, cell, base, repeats, last, left=0):
        """Совет по одному сайту: (метка, слова, ставить ли галочку; None: решайте сами)."""
        own = [link for link in row["links"] if not link["url"].endswith("/#map")] or row["links"]
        checks = [link["check"] for link in own if link["check"]]
        rate, usual = (cell["good"] + 20 * base) / (cell["seen"] + 20), f"обычно {base * 100:.0f}"
        if checks and len(checks) == len(own) and all(x["mark"] == "bad" for x in checks) and not row["live"]:
            return "bad", f"Не получится: {checks[0]['text']}", False
        if last and not last.get("saved") and not last.get("pages") and not row["live"] and not any(x["mark"] == "ok" for x in checks):
            if last.get("robots"):
                return "bad", "Сайт запрещает программам ходить по нему. Снимите галочку.", False
            if last.get("errors"):
                return "bad", "В прошлый раз не открылся. Нужен VPN? Включите его и нажмите «Проверить». Иначе снимите галочку.", None
        if not last and cell["seen"] < 30 and row["n"] > cell["n"]:
            return "ok", "Качаю отсюда впервые. Совет будет, когда наберутся фото.", None
        if not cell["n"] and not last:
            return "new", "Ещё не качала. Один сбор, и станет видно, стоит ли.", True
        if cell["seen"] >= 60 and rate < 0.5 * base and not row["loved"]:
            return "weak", f"Удачных мало: {row['good']} из 100, {usual}. Снимите галочку, время уйдёт на сайты получше.", False
        if repeats is not None and repeats >= 0.8 and left >= 50:
            return "ok", (f"Что на ваших ссылках, почти всё скачано, но на самом сайте новых съёмок ещё {left}. "
                          "Их качает строка «Новое по карте сайта» внутри, проверьте её галочку."), None
        if repeats is not None and repeats >= 0.8:
            return "dry", f"Почти всё уже скачано: из 100 встреченных {repeats * 100:.0f} есть у вас. " + (
                "Возьмите другие теги, они внутри." if row["tags"] else "Впишите другой раздел или тег этого сайта."), None
        if cell["seen"] >= 30 and rate >= 1.25 * base:
            return "good", f"Один из лучших: удачных {row['good']} из 100, {usual}. Качайте отсюда.", True
        if cell["seen"] < 30:
            return "ok", "Пока мало фото, чтобы судить.", None
        return "ok", f"Обычный сайт: удачных {row['good']} из 100, {usual}.", None

    @staticmethod
    def site_plan(rows):
        """Общий совет: (строки для человека, что поменять: {on, off, tags})."""
        names = lambda found: ", ".join(row["site"] for row in found[:5]) + (f" и ещё {len(found) - 5}" if len(found) > 5 else "")
        pick = lambda on, *marks: [row for row in rows if row["on"] == on and row["mark"] in marks]
        best, back, fresh = pick(True, "good"), pick(False, "good"), pick(False, "new")
        weak, dead, dry = pick(True, "weak"), [r for r in pick(True, "bad") if r["want"] is False], pick(True, "dry")
        if len(weak) + len(dead) == sum(row["on"] for row in rows) and not back + fresh:
            weak, dead = [], []                   # совсем без сайтов не оставляем
        lines, tags = [], []
        for found, text in ((back, "Поставьте галочку: {}. Там вам нравится чаще обычного."), (fresh, "Попробуйте: {}. Ещё ни разу не качала."),
                            (weak, "Снимите галочку: {}. Удачных фото там мало."), (dead, "Снимите галочку: {}. Качать оттуда не получится.")):
            if found:
                lines.append(text.format(names(found)))
        for row in dry + [row for row in best if sum(link["on"] for link in row["links"]) < 6]:
            chosen = [tag for tag in row["tags"] if tag["url"] not in tags][:3]
            if chosen and len(tags) < 12:
                tags += [tag["url"] for tag in chosen]
                lines.append((f"{row['site']} почти исчерпан, возьмите там другие теги: " if row["mark"] == "dry" else f"На {row['site']} есть теги по вашему вкусу: ")
                             + ", ".join(tag["name"] for tag in chosen) + ".")
        stuck = [row for row in dry if not row["tags"]]
        if stuck:
            lines.append(f"Почти всё скачано: {names(stuck)}. Впишите другой раздел или другой сайт.")
        if best:
            lines.append(f"Лучше всего сейчас: {names(best)}.")
        if sum(row["on"] for row in rows) == 1:
            lines.append("Впишите ещё сайт или два: разные сайты качаются одновременно, и сбор идёт быстрее.")
        return lines, {"on": [r["site"] for r in back + fresh], "off": [r["site"] for r in weak + dead], "tags": tags}

    def sites_add(self, text):
        """Вписанные вами адреса: сразу с галочкой и сразу на проверку."""
        found = [url if urlparse(url).path or "?" in url else url + "/" for url in web_addresses(str(text)[:200000])]
        safe = [url for url in found if not _harvest_module().UNSAFE.search(url)]
        on, off = self.my_links(), self.links_off()
        fresh = [url for url in safe if url not in on]
        if not found:
            return "Не вижу здесь адреса. Пример: https://сайт/tag/название"
        if not safe:
            return "Такое не качаю: это запрещают правила безопасности программы."
        closed = [url for url in safe if re.search(r"(?:^|\.)(?:reddit\.com|redd\.it)$", site_host(url))]
        fresh = [url for url in fresh if url not in closed]
        if closed and not fresh:
            return ("Reddit не пускает программы: ни ходить по нему, ни качать. Фото оттуда можно взять самим: сохраните его в приложении Reddit на телефон "
                    f"и перенесите в папку {self.app.source}. Программа найдёт его, когда будет искать новые фото, и спросит оценку. "
                    "Если автор указал свой сайт, впишите сюда этот сайт.")
        if not fresh:
            return "Это уже есть в списке и отмечено."
        if len("\n".join(on + fresh)) > SITES_WHOLE:
            return "Список слишком длинный. Уберите лишние сайты или снимите с них галочки."
        gone = set(self.app.store.get("sites_gone") or []) - {site_host(url) for url in fresh}
        self.app.store.put("sites_gone", sorted(gone))
        self.links_put(on + fresh, off)
        self.probe(fresh)
        self.map_count(fresh)
        return f"Добавлено ссылок: {len(fresh)}. Проверяю, можно ли с них качать, и считаю, сколько там фото." + (
            " Reddit не добавила: он не пускает программы." if closed else "")

    def sites(self, data):
        """Страница «Сайты»: галочки, добавить, убрать, проверить, качать отмеченные. В ответ строки со счётом и советы."""
        do, msg, store = str(data.get("do") or ""), "", self.app.store
        urls = [url for url in data.get("urls") or [] if isinstance(url, str) and url.startswith(("http://", "https://"))]
        refused = False
        if str(data.get("text") or "").strip():
            msg = self.sites_add(data["text"])
            refused = msg.startswith(("Не вижу", "Такое", "Список", "Reddit"))
        on, off, gone = self.my_links(), self.links_off(), store.get("sites_gone") or []
        keep = lambda: setattr(self, "_sites_before", (on, off, gone))
        if do == "tick" and urls:
            asked = {site_host(url) for url in urls}
            off += [link["url"] for row in self.site_rows()[0] if row["old"] and row["site"] in asked for link in row["links"]]
            on, off = (on + [u for u in urls if u not in on], off) if data.get("on") else ([u for u in on if u not in urls], off + urls)
            if len("\n".join(on)) > SITES_WHOLE:
                msg = "Отмечено слишком много ссылок. Снимите галочки с лишних."
            else:
                self.links_put(on, list(dict.fromkeys(off)))
                if self.harvest_running():
                    msg = "Запомнила, учту в следующем сборе. Нужно сразу: «Качать отмеченные»."
        elif do == "drop" and urls:
            keep()
            self.links_put([u for u in on if u not in urls], [u for u in off if u not in urls])
            left = {site_host(u) for u in self.my_links() + self.links_off()}
            store.put("sites_gone", sorted({*gone, *(site_host(u) for u in urls)} - left))
            msg = "Убрала из списка. Скачанные фото остались."
        elif do == "plan":
            keep()
            rows = self.site_rows()[0]
            plan, links = self.site_plan(rows)[1], {row["site"]: [link["url"] for link in row["links"]] for row in rows}
            more = [u for site in plan["on"] for u in links[site]] + plan["tags"]
            less = {u for site in plan["off"] for u in links[site]}
            on = list(dict.fromkeys([u for u in on if u not in less] + more))
            if len("\n".join(on)) <= SITES_WHOLE:
                self.links_put(on, list(dict.fromkeys([*off, *less])))
                msg = "Готово, сделала по совету. Чтобы качать сразу, нажмите «Качать отмеченные»."
            else:
                msg = "Список слишком длинный. Уберите лишние сайты."
        elif do == "undo" and self._sites_before:
            on, off, gone = self._sites_before
            self._sites_before = None
            self.links_put(on, off)
            store.put("sites_gone", gone)
            msg = "Вернула как было."
        elif do == "check":
            self.probe(urls or on + off)
            self.map_count(urls or on)
            msg = "Проверяю, можно ли качать, и считаю, сколько там фото. Большой сайт это минута-две."
        elif do == "go" and not refused:
            self._sites_before = None
            if not self.harvest_running():
                msg = self.smart_config({"go": True})["msg"]
            elif self.harvest.get("marked", 0) >= self.smart_get().get("links_ts", 0) and self.harvest.get("marked"):
                msg = "Уже качаю с отмеченных сайтов."
            else:
                self.harvest_stop("перезапущен с новыми галочками")
                self.smart_set(sites_go=True, once=True, once_ts=time.time())
                msg = "Останавливаю прежний сбор и сразу начинаю с отмеченных сайтов."
        self.map_count()                          # ждали своей очереди, пока считались другие
        rows, base = self.site_rows()
        lines, plan = self.site_plan(rows)
        marked = sum(row["on"] for row in rows)
        head = (f"Отмечено сайтов: {marked} из {len(rows)}. Скачано с них всего {sum(row['n'] for row in rows)}, из них топ: {sum(row['top'] for row in rows)}."
                if rows else "Впишите сайт, раздел или тег. Проверю, можно ли с него качать, и буду показывать, что он даёт.")
        return {"msg": msg, "head": head, "rows": [{k: v for k, v in row.items() if k not in ("want", "value")} for row in rows], "advice": lines,
                "plan": any(plan.values()), "undo": bool(self._sites_before), "refused": refused,
                "wait": any(link["check"] is None for row in rows for link in row["links"]) or any(row["map"].startswith("⏳") for row in rows)}

    # ── Искатель новых сайтов: отдельный процесс neiro_finder.py, сюда приходят его находки ──
    def finder_state(self):
        """Файл находок пишет искатель, панель его только читает (заново, когда он изменился)."""
        try:
            path = Path(self.app.db_path).parent / "sites_found.json"
            mark = path.stat().st_mtime_ns
            if self._finds[0] != mark:
                self._finds = (mark, json.loads(path.read_text(encoding="utf-8")))
        except (OSError, ValueError):
            pass
        return self._finds[1]

    def finder_running(self):
        if self.finder is not None and self.finder.poll() is None:
            return True
        live = self.finder_state().get("live") or {}         # панель могли перезапустить посреди поиска
        return bool(live.get("pid") and not live.get("ended") and _harvest_module().pid_alive(live["pid"], "neiro_finder"))

    def my_sites(self):
        """Имена сайтов, которые у вас уже подключены или с которых уже качали."""
        key = _harvest_module().site_key
        folders = [f"http://{path.name}/" for path in Path(self.app.source).glob("Harvest/*") if path.is_dir()]
        return {key(url) for url in [*self.my_links(), *self.links_off(), *folders]} - {""}

    def my_links(self):
        return [url for url in re.split(r"[\s,;]+", self.smart_settings()["links"]) if url.startswith(("http://", "https://"))]

    @staticmethod
    def ask_name(phrase):
        """Запрос для показа: длинный список тегов коротко."""
        tags = phrase.split(", ")
        return phrase if len(tags) < 4 else f"{tags[0]}, {tags[1]} и ещё {len(tags) - 2}"

    def search_key(self, value=None):
        """Ключ официального поиска (Brave): лежит отдельным файлом рядом с базой, наружу и в отчёты не попадает."""
        path = Path(self.app.db_path).parent / "search.key"
        if value is not None:
            value = str(value).strip()
            if re.fullmatch(r"[\w-]{16,200}", value):
                path.touch(mode=0o600)
                path.write_text(value, encoding="utf-8")
            elif not value:
                path.unlink(missing_ok=True)
        try:
            return path.read_text(encoding="utf-8").strip()
        except OSError:
            return ""

    def finder_start(self, given="", again=False, query="", paste=""):
        if self.finder_running():
            return "Уже ищу новые сайты."
        script = Path(__file__).resolve().parent / "neiro_finder.py"
        if not script.is_file():
            return "Не найден neiro_finder.py рядом с панелью. Выполните git pull."
        harvest, folder = _harvest_module(), Path(self.app.db_path).parent
        query = " ".join(str(query).split())[:400]
        phrase, ask = harvest.ask_words(query, [t["name"] for t in self.fav_tags()["tags"]])
        if harvest.UNSAFE.search(f"{query} {phrase}"):
            return "Такое не ищу: это запрещают правила безопасности программы."

        given, found = web_addresses(given)[:FINDER_GIVEN], web_addresses(str(paste)[:200000])[:FINDER_LIMIT]
        if paste and not found:
            return "В скопированном нет адресов сайтов. Выделите на странице поиска всё и скопируйте ещё раз."
        seeds = []
        for url in self.my_links() + self.favourite_links()[:30]:
            parts = urlparse(url)
            seeds += [f"{parts.scheme}://{parts.netloc}/", url] if sum(urlparse(s).netloc == parts.netloc for s in seeds) < 3 else []
        seeds = list(dict.fromkeys(seeds))[:60]
        if not (seeds or given or found or again or phrase and self.search_key() or self.finder_state().get("queue")):
            return "Мне нужно от чего-то оттолкнуться: впишите в «Мои сайты» хотя бы один сайт или дайте страницу со списком сайтов."
        try:
            near = json.loads((folder / harvest.NEAR_SITES).read_text(encoding="utf-8"))
        except (OSError, ValueError):
            near = {}
        judge = self.judge_conf(folder)
        if judge and judge["net"] == "emb" and self.harvest_running():
            judge = None                          # две сильные нейросети сразу телефон не потянет
        if judge:
            (folder / "finder_judge.json").write_text(json.dumps(judge, ensure_ascii=False), encoding="utf-8")
        rates = {}
        for site, (rate, _n, _good) in self.site_rates()[0].items():
            rates[harvest.site_key(f"http://{site}/")] = rate
        asked = {harvest.site_key(url) for url in given}
        conf = {"out": str(folder / "sites_found.json"), "shots": str(folder / "sites_shots"), "known": str(self.known_file("known_sites.txt")),
                "pages": str(folder / harvest.PAGES_KEPT), "viewing": str(folder / "viewing"),
                "judge": str(folder / "finder_judge.json") if judge else "", "gate": self.smart_settings()["gate"] or 6,
                "look": 8 if judge and judge["net"] == "emb" else 16, "limit": FINDER_LIMIT, "goal": self.smart_settings()["findgoal"],
                "phrase": phrase, "ask": ask, "found": found,
                "own": list(dict.fromkeys(f"{p.scheme}://{p.netloc}/" for p in map(urlparse, self.my_links()))),
                "budget": FINDER_TIME, "again": again, "given": given, "seeds": seeds, "near": near,
                "tags": {t["name"]: 1.0 if t["mine"] else (t["rate"] or 0) / 100 for t in self.fav_tags()["tags"]}, "rates": rates,
                "skip": sorted(self.my_sites() | (set(self.app.store.get("site_finds") or {}) - asked))}
        conf_path, log_path = folder / "finder.json", folder / "logs" / "finder.log"
        conf_path.write_text(json.dumps(conf, ensure_ascii=False), encoding="utf-8")
        log_path.parent.mkdir(parents=True, exist_ok=True)
        with open(log_path, "w", encoding="utf-8") as log:
            self.finder = subprocess.Popen([sys.executable, "-u", str(script), str(conf_path)], stdin=subprocess.DEVNULL,
                                           stdout=log, stderr=subprocess.STDOUT,
                                           env={**os.environ, "NEIRO_SEARCH_KEY": self.search_key()})
        self.smart_set(finder_ts=time.time(), finder_off=False, finder_tries=0, **({"finder_given": given} if given else {}))
        return (f"Скопировано сайтов: {len(found)}. Захожу на каждый подряд." if found
                else f"Ищу «{self.ask_name(phrase)}»: сначала на ваших сайтах, потом на новых. Найденное можно смотреть сразу." if phrase and not given
                else f"Ваши сайты ({len(given)}) проверю первыми, ответ будет ниже." if given
                else "Захожу ещё раз на сайты, которые не открылись." if again else "Ищу новые сайты.") + " Страницу можно закрыть, Termux нет."

    def finder_cut(self):
        """Поиск оборвался не сам и не вами (телефону не хватило памяти): продолжить. True: снова ищу."""
        state, live = self.smart_get(), self.finder_state().get("live") or {}
        if (not live or live.get("ended") or state.get("finder_off", True) or state.get("finder_tries", 0) >= FINDER_TRIES
                or time.time() - live.get("started", 0) > FINDER_TIME):
            return False
        tries = state.get("finder_tries", 0) + 1
        self.finder_start(query=live.get("ask") or "")
        self.smart_set(finder_tries=tries)
        return self.finder_running()

    def finder_stop(self):
        self.smart_set(finder_off=True)
        if self.finder is not None and self.finder.poll() is None:
            self.finder.terminate()
            self.finder.wait(timeout=10)
        elif self.finder_running():
            os.kill(int(self.finder_state()["live"]["pid"]), signal.SIGTERM)
        else:
            return "Поиск сайтов сейчас не идёт."
        return "Поиск сайтов остановлен, найденное сохранено."

    def find_rows(self):
        """Подходящие сайты, о которых вы ещё не решили: сначала с ответом на запрос, дальше лучшие первыми."""
        decided, rows = self.app.store.get("site_finds") or {}, []
        live, links = self.finder_state().get("live") or {}, set(self.my_links())
        found = [(site, row) for site, row in (self.finder_state().get("checked") or {}).items() if row.get("mark") in ("ok", "warn")]
        mine = self.my_sites() if found else set()
        for site, row in found:
            hit = bool(live.get("ask") and row.get("query") == live["ask"])
            own = site in mine or decided.get(site) == "yes"
            if decided.get(site) != "no" and (not own or hit and any(p.get("ask") and p["url"] not in links for p in row["places"])):
                row = {"seen": 0, "good": 0, "known": 0, **row, "site": site, "hit": hit, "own": own}
                row["value"] = (row["good"] + 1) / (row["seen"] + 4) * (1 - 0.8 * row["known"] / max(1, row["seen"])) * (1 if row["mark"] == "ok" else 0.6)
                rows.append(row)
        late = not live.get("ended")                 # пока идёт поиск, новое встаёт в конец: список не прыгает под пальцем
        return sorted(rows, key=lambda row: (not row["hit"], row.get("ts", 0) if row["hit"] and late else -row["value"]))

    def find_add(self, site):
        """Подключить найденный сайт: страницы тегов по вашему вкусу, а без них весь сайт. Какие ссылки добавлены."""
        row = (self.finder_state().get("checked") or {}).get(site) or {}
        asked = (self.finder_state().get("live") or {}).get("ask")
        places = ([p for p in row.get("places") or [] if p.get("ask") and asked == row.get("query")]
                  or [p for p in row.get("places") or [] if p.get("good")] or (row.get("places") or [])[:1])
        known = self.my_links()
        fresh = [p["url"] for p in places[:12 if places and places[0].get("ask") else 3] if p["url"] not in known]
        text = "\n".join([self.smart_settings()["links"].strip(), *fresh]).strip()
        if not places or len(text) > 20000:
            return []
        self.smart_settings({"links": text})
        self.find_decide(site, "yes")
        if self.smart_on and not self.harvest_running():
            self.smart_set(harvest_next=0)
        return fresh or [places[0]["url"]]

    def find_decide(self, site, verdict):
        known = self.app.store.get("site_finds") or {}
        self.app.store.put("site_finds", dict(list({**known, site: verdict}.items())[-5000:]))

    def finds(self, data):
        """Экран «Найти новые сайты»."""
        msg, added, site = "", [], str(data.get("site") or "")
        if data.get("goal"):
            self.smart_settings({"findgoal": data["goal"]})
        if data.get("do") == "key":
            msg = ("Ключ сохранён: теперь по запросу сайты найдутся сами." if self.search_key(data.get("key") or "") else
                   "Это не похоже на ключ." if data.get("key") else "Ключ удалён.")
        elif data.get("do") == "add":
            added = self.find_add(site)
            msg = (f"{site} подключён. " + ("Возьму его в следующий сбор." if self.smart_on else "Нажмите «Качать отмеченные», чтобы качать с него.")
                   if added else "Не получилось добавить: список ссылок переполнен, уберите лишние.")
        elif data.get("do") == "no":
            self.find_decide(site, "no")
            for name in ((self.finder_state().get("checked") or {}).get(site) or {}).get("shots") or []:
                with contextlib.suppress(OSError):
                    (Path(self.app.db_path).parent / "sites_shots" / Path(name).name).unlink()
            msg = f"{site} больше не предложу."
        elif data.get("do") == "stop":
            msg = self.finder_stop()
        rows, running = self.find_rows(), self.finder_running()
        if not running and data.get("do") in (None, "open") and self.finder_cut():
            msg, running = "Телефон прервал поиск, продолжаю с того же места.", True
        idle = time.time() - self.smart_get().get("finder_ts", 0) > 3600
        if data.get("do") in ("go", "again") or data.get("do") == "open" and not rows and not running and idle:
            msg = self.finder_start(data.get("from") or "", data.get("do") == "again", query=data.get("q") or "", paste=data.get("paste") or "")
            running = self.finder_running()
        state = self.finder_state()
        live, out = state.get("live") or {}, []
        phrase = live.get("ask") or ""
        ask = self.ask_name(phrase)
        for row in rows[:60]:
            tags = [p["name"] for p in row["places"] if p.get("name")]
            text = f"«{ask}»: есть. " if row["hit"] else f"«{ask}»: не нашла, но сайт похож на ваши. " if ask and row.get("ts", 0) >= live.get("started", 0) else ""
            text += (f"Модели нравится {row['good']} из {row['seen']} превью. " if row.get("judged") and row["seen"] else
                    "Вкус не проверен, посмотрите сами. ")
            text += (("Теги: " if row["hit"] else "Теги по вашему вкусу: ") + ", ".join(tags) + ". " if tags else "")
            text += f"У вас уже есть {row['known']}. " if row["known"] else ""
            out.append({"site": row["site"], "text": text + row["text"][:1].upper() + row["text"][1:] + ".", "url": row["places"][0]["url"], "own": row["own"],
                        "shots": row.get("shots") or [], "from": ", ".join(row.get("from") or [])[:90]})
        if running:
            stage = live if live and not live.get("ended") else {}
            head = ("Запускаюсь…" if not stage else "Читаю страницы ваших сайтов…" if not stage["total"] else
                    (f"«{ask}»: нашла на {stage['good']} сайтах. " if ask else f"Хороших сайтов: {stage['good']} из {stage.get('goal', 5)}. ") + f"Проверено {stage['done']}, в очереди {stage.get('left', 0)}.")
        elif live:
            over = live.get("ended")
            head = (f"Поиск {day_time(over)}: проверено сайтов {live['done']}, " + (f"«{ask}» нашла на {live['good']}. " if ask else f"хороших найдено {live['good']}. ") if over else "Прошлый поиск прервался. ") + live.get("note", "")
            head += " Время вышло." if live.get("late") else ""
            head += f" {live['web']}" if live.get("web") else ""
            head += f" Ещё ждут проверки: {len(state['queue'])}, нажмите «Искать дальше»." if state.get("queue") else (
                (" Ссылок на новые сайты больше нет" if live["done"] else " На страницах ваших сайтов не нашлось ссылок на другие сайты")
                + (": найдите ещё в браузере, кнопка ниже." if ask else ": вставьте ниже свои сайты или страницу со списком, или напишите, что искать.") if over and not live.get("note") else "")
        else:
            head = "Посмотрю, на кого ссылаются ваши сайты, зайду на каждый новый и покажу, что там нравится модели."
        unsafe = _harvest_module().UNSAFE
        tags = [t["name"] for t in self.fav_tags()["tags"] if not unsafe.search(t["name"])][:12] if data.get("do") == "open" else None
        web = f"https://duckduckgo.com/?kp=-2&q={quote(' OR '.join(phrase.split(', ')[:5]) + ' photo gallery')}" if ask else ""      # откроет ваш браузер
        return {"ask": phrase, "web": web, "key": bool(self.search_key()), "running": running, "msg": msg, "head": head.strip(), "rows": out, "added": added, "tags": tags,
                "goal": self.smart_settings()["findgoal"], "dead": sum(bool(r.get("net")) for r in (state.get("checked") or {}).values()),
                "given": self.find_given(state, running), "left": len(state.get("queue") or {}), "why": self.find_why(live.get("started", 0), state)}

    def find_given(self, state, running):
        """Ответ по каждому сайту, который вы вставили сами: [{url, mark, text}]."""
        out, mine, key = [], self.my_sites(), _harvest_module().site_key
        for url in self.smart_get().get("finder_given") or []:
            site = key(url)
            row = (state.get("checked") or {}).get(site)
            if site in mine:
                mark, text = "ok", "уже подключён"
            elif row and row["mark"] in ("ok", "warn"):
                mark, text = row["mark"], "подходит, он в списке выше" if site not in (self.app.store.get("site_finds") or {}) else "вы нажали «Не надо»"
            elif row:
                fresh = ((state.get("live") or {}).get("given") or {}).get(site)
                mark, text = "bad", row["text"] + (f". Взяла с него ссылок на другие сайты: {fresh}" if fresh else "")
            elif _harvest_module().UNSAFE.search(url):
                mark, text = "bad", "не подходит по правилам безопасности"
            elif running or site in (state.get("queue") or {}):
                mark, text = "wait", "проверяю…" if running else "ещё не проверен, нажмите «Искать»"
            else:
                mark, text = "bad", "такие не проверяю: соцсеть, поисковик, магазин или реклама"
            out.append({"url": url, "mark": mark, "text": text})
        return out

    def find_why(self, since, state):
        """Почему не подошли сайты последнего поиска: [[причина, сколько, имена]]."""
        groups = {title: [] for _words, title in FIND_WHY}
        for site, row in (state.get("checked") or {}).items():
            if row.get("ts", 0) >= since and row.get("mark") in ("bad", "weak"):
                size = re.search(r"самое большое (\d+×\d+)", row.get("text", ""))
                groups[next(title for words, title in FIND_WHY if re.search(words, row.get("text", "")))].append(site + (f" ({size[1]})" if size else ""))
        hidden = next(title for words, title in FIND_WHY if words == "безопасности")
        return [[title, len(names), "" if title == hidden else ", ".join(sorted(names)[:15])]
                for title, names in sorted(groups.items(), key=lambda kv: -len(kv[1])) if names]

    def smart_info(self):
        state, lines, settings = self.smart_get(), [], self.smart_settings()
        if not self.smart_on and not state.get("once"):
            return {"on": False, "settings": settings, "text": self.smart_note or
                    "Включите автопилот на главной или нажмите «Качать отмеченные», чтобы поискать один раз."}
        vectors = self.app.store.get("phone_vec") or {}
        if vectors.get("rated", 0) + vectors.get("rest", 0):
            left, speed = vectors["rated"] + vectors["rest"], vectors.get("speed") or 0
            lines.append(f"Нейросети осталось посмотреть фото: {left}"
                         + (f" ({how_long(left * speed)})." if speed else "."))
        if self.fast_left:
            have, need = self.fast_left
            lines.append("⚡ Сейчас при сборе судит сильная нейросеть, она медленная. Готовлю быструю: " + (
                f"посмотрела {have} оценённых фото из {need} нужных." if have < need else "фото посмотрела, осталось обучение."))
        if state.get("vision_error"):
            lines.append("⚠ Нейросеть на телефоне не работает, учусь без неё. " + state["vision_error"])
        big = self.app.store.get("big_vec") or {}
        if state.get("big_error"):
            lines.append("⚠ Сильная нейросеть: " + state["big_error"])
        elif big.get("rated", 0) + big.get("top", 0):
            for who, part, key in (("Третьей", big.get("third"), "third_speed"), ("Сильной", big.get("strong") or big, "big_speed")):
                left, speed = sum((part or {}).get(side, 0) for side in ("rated", "top")), self.app.store.get(key) or 0
                if left:
                    lines.append(f"{who} нейросети осталось фото: {left}" + (f" ({how_long(left * speed)})." if speed else "."))
        strong = ((self.model.d.get("emb") or {}).get("share", 0) if self.model else 0)
        if strong:
            lines.append(f"Сильная нейросеть участвует в прогнозе: доля {strong:.0%}.")
        share = ((self.model.d.get("emb2") or {}).get("share", 0) if self.model else 0)
        if share:
            lines.append(f"Нейросеть телефона участвует в прогнозе: доля {share:.0%}.")
        if self.smart_note and not self.harvest_running():
            if self.smart_note.startswith("Собираю") and not self.smart_on:
                lines.append("Готовлю найденные фото: скан, нейросеть, рейтинг…")
            elif self.smart_note.startswith("Собираю"):
                wait = state.get("harvest_next", 0) - time.time()
                lines.append("Следующий сбор фото начнётся " + (f"примерно через {how_long(wait)[1:]}." if wait >= 60 else "сейчас."))
            else:
                lines.append(self.smart_note)
        if self.harvest_running():
            lines.append(self.smart_note or "Идёт сбор фото.")
        if state.get("sources"):
            lines.append("Больше всего беру отсюда: " + "; ".join(
                f"{urlparse(u).netloc}{urlparse(u).path[:30]} ({n} фото, удачных {good}%)"
                for u, n, good in state["sources"]) + ".")
        if state.get("floor_note"):
            lines.append(state["floor_note"])
        if state.get("pilot") and state.get("pick_note"):
            lines.append(state["pick_note"])
        return {"on": self.smart_on, "pilot": bool(self.smart_on and state.get("pilot")), "settings": settings,
                "text": "\n".join(lines) or "Работаю. От вас нужны только лайки."}

    # ── «Выбрать и скачать лучшие» ──
    def best_grid(self, data):
        """Следующая страница лучших новых фото. Показанное на прошлой странице больше не повторяется."""
        looked = time.time() - self.best_opened >= 4      # промелькнувшая страница ни о чём не говорит
        if looked and not data.get("shown"):       # закрыли крестиком и открыли снова: ту страницу вы уже видели
            for item in self.best_items.values():
                remember_shown(self.app.store, item)
        for shown in data.get("shown") or []:
            item = self.best_items.get(shown) if isinstance(shown, int) else None
            if item is not None:
                remember_shown(self.app.store, item)
                if looked and self.scores and not item.get("_grabbed"):
                    with self.app.store.db as db:
                        db.execute("INSERT OR REPLACE INTO ignored VALUES(?,?)", (f"{item['dhash']:016x}", time.time()))
        self.best_opened = time.time()
        self.best_items = {}
        learned = bool(self.model and self.scores)
        copied = {r[0] for r in self.app.store.db.execute("SELECT src_path FROM best_copies")}
        blocked = blocked_keys(self.app.store)
        with focus_scope(self.app, ""):
            fresh_all = list(candidates(self.app))
        met = rated_hashes(self.app.store) + [i["dhash"] for i in fresh_all if i["key"] in blocked or i["path"] in copied]
        pool = [i for i in fresh_all if (not learned or i["path"] in self.scores)
                and i["path"] not in copied and i["key"] not in blocked]
        for item in pool:                         # модели ещё нет: фото показываем всё равно, просто без рейтинга
            item["score"], item["doubt"] = self.scores[item["path"]] if learned else (random.random(), 0.0)
        keep, buttons = self.sieve(data, {f"{i['dhash']:016x}" for i in pool})
        want = " и ".join(str(data[key]) for key in ("site", "tag") if data.get(key)) or ("любимые" if data.get("mine") else "")
        if keep is not None:
            pool = [i for i in pool if f"{i['dhash']:016x}" in keep]
        order = sorted((v[0] for v in self.scores.values()), reverse=True)
        # сайт или тег выбран человеком: показываем все его новые фото, лучшие первыми
        line = (order[len(order) * BEST_GRID_TOP // 100]
                if learned and len(order) >= 200 and not data.get("all") and not want else 0.0)
        more = bool(pool)
        pool = top_order(self.model if learned else None, (i for i in pool if i["score"] >= line))
        if learned and not data.get("all") and not want:      # середнячками не добиваем: они по кнопке «остальные»
            pool = self.worthy(pool)
        series, variety = [], bool(self.smart_settings()["variety"])
        # оценённое, скачанное, показанное раньше и все их копии больше не предлагаем
        taken, out, repeats = HashIndex(met), [], False
        for item, repeat in ((i, False) for i in pool) if data.get("all") else series_last(pool, met):
            if len(out) >= 12:
                break
            if repeat:                            # остались только кадры знакомых съёмок: по кнопке
                repeats = not out
                break
            if (taken.near(item["dhash"]) or not Path(item["path"]).is_file()
                    or technical_quality(unpack(item["blob"]), item["w"], item["h"])[0] < MIN_BEST_QUALITY):
                continue
            vec = EMB_VECS.get(item["dhash"])
            vec = PHONE_VECS.get(item["dhash"]) if vec is None else vec
            if vec is not None and variety:       # кадр той же серии: останется для следующей страницы
                vec = vec.astype("float32")
                if any(v.shape == vec.shape and float(v @ vec) > SERIES_SIMILAR for v in series):
                    continue
                series.append(vec)
            taken.add(item["dhash"])
            self.grid_serial += 1
            self.best_items[self.grid_serial] = item
            chance = odds(self.model, item["score"]) if learned else None
            out.append({"id": self.grid_serial, "score": round(float(item["score"]), 1),
                        "chance": round(chance * 100) if chance is not None else None})
        origin = self.origins(f"{self.best_items[x['id']]['dhash']:016x}" for x in out)
        for row in out:
            row["from"] = origin[f"{self.best_items[row['id']]['dhash']:016x}"]
        note = ("" if learned else "Рейтинг ещё не посчитан, поэтому фото пока идут вперемешку." if self.model else
                "Модель ещё не обучена, поэтому фото идут вперемешку. Скачанные станут первыми лайками.")
        if repeats:
            return {"items": [], "more": True, "sieve": buttons,
                    "msg": "Новое закончилось. Остались кадры из тех же съёмок, что вы уже видели, и фото послабее. "
                           "Нажмите «Качать отмеченные», чтобы найти свежие."}
        if want and not out:
            return {"items": [], "more": False, "sieve": buttons,
                    "msg": f"Новые фото закончились: {want}. Выберите другое или «Все»."}
        return {"items": out, "more": more and not out and not data.get("all"), "sieve": buttons, "msg": note if out else
                f"Достойных 9–10 больше нет: лучшие {BEST_GRID_TOP}% просмотрены. Найдите новые («Качать отмеченные») или посмотрите остальные." if more else
                "Новых лучших фото пока нет: дождитесь подсчёта рейтинга или следующего сбора."}

    def grab_item(self, item, score=9.0, origin="manual"):
        """Скачать одно фото: копия в NEIRO_Best и лайк. Уже поставленная вами оценка не меняется."""
        db = self.app.store.db
        before = db.execute("SELECT * FROM best_copies WHERE src_path=?", (item["path"],)).fetchall()
        created = copy_to_best(self.app, item, Path(item["path"]).stat(), "gallery")
        dest = db.execute("SELECT dest FROM best_copies WHERE src_path=? ORDER BY ts DESC",
                          (item["path"],)).fetchone()[0]
        prior = prior_ratings(db, item)
        if not prior:
            item["_prior"] = []
            add_rating(self.app.store, item, item["path"], score, self.session,
                       item["score"] if self.model else None, origin)
            self.rated += 1
            self.dirty = True
        item["_grabbed"] = {"score": score, "origin": origin, "dest": dest if created else None, "before": before, "rated": not prior}
        if shutil.which("termux-media-scan"):     # чтобы фото сразу появилось в галерее телефона
            subprocess.Popen(["termux-media-scan", dest], stdin=subprocess.DEVNULL,
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    def ungrab_item(self, item):
        """Нажали второй раз: убрать только что сделанную копию и лайк. Оригинал не трогается."""
        done, db = item.pop("_grabbed"), self.app.store.db
        if done["dest"]:
            Path(done["dest"]).unlink(missing_ok=True)
        with db:
            db.execute("DELETE FROM best_copies WHERE src_path=?", (item["path"],))
            db.executemany("INSERT OR REPLACE INTO best_copies VALUES(?,?,?,?,?,?)", done["before"])
            if done["rated"]:
                db.execute("DELETE FROM ratings WHERE fkey=? AND score=? AND origin=?",
                           (item["key"], done["score"], done["origin"]))
                self.rated -= 1

    def grab(self, data):
        """Нажали на фото: скачать сразу; нажали ещё раз: отменить. Работает в сетке и под большим фото."""
        number = data.get("id")
        item = (self.best_items.get(number) or self.items.get(number)) if isinstance(number, int) else None
        if item is None:
            return {"on": False, "msg": "Это фото уже ушло с экрана. Откройте его заново."}
        name = Path(item["path"]).name
        try:
            if item.get("_grabbed"):
                self.ungrab_item(item)
                return {"on": False, "msg": f"Отменено: {name}"}
            self.grab_item(item)
        except OSError as exc:
            return {"on": bool(item.get("_grabbed")), "msg": f"⚠ Не получилось, {name}: {exc}"}
        self.autotrain()
        return {"on": True, "msg": f"✅ Скачано: {item['_grabbed']['dest'] or self.app.best_dir}"}

    VERSUS = {"wow": 10.0, "like": 8.5, "mid": 6.0, "bad": 1.0}

    def versus_step(self, data):
        """«Сравнение»: новое фото рядом с самым похожим вашим лайком и дизлайком. Ответ даёт ему точный балл."""
        lesson = bool(data.get("lesson"))
        if lesson != self.lesson_on:              # урок и свободное сравнение не смешиваются
            self.lesson_on, self.versus, self.versus_queue = lesson, {}, []
        if lesson:
            stop = self.lesson_wait()
            if stop:
                return {"msg": stop}
        db, item, msg = self.app.store.db, self.versus.get("now"), ""
        answer = data.get("answer")
        if item and data.get("id") == item["id"] and answer in self.VERSUS:
            item["_prior"] = prior_ratings(db, item)
            add_rating(self.app.store, item, item["path"], self.VERSUS[answer], self.session,
                       item["score"] if self.scores else None, "manual")
            self.versus = {"last": item}
            self.rated += 1
            self.dirty = True
            if lesson:
                msg = self.lesson_note(item, self.VERSUS[answer])
            else:
                self.autotrain()
        elif item and data.get("id") == item["id"] and answer == "skip":
            remember_shown(self.app.store, item)
            self.versus = {}
        elif answer == "undo" and self.versus.get("last"):
            last = self.versus["last"]
            with db:
                db.execute("DELETE FROM ratings WHERE fkey=?", (last["key"],))
            self.rated -= 1
            if lesson:
                self.app.store.put("lesson", self.lesson_rows()[:-1])
            if item:
                self.versus_queue.insert(0, item)
            self.versus_queue.insert(0, last)
            self.versus, msg = {}, "Отменено, оцените ещё раз."
        elif item:                                # открыли заново: то же фото
            self.versus_queue.insert(0, item)
            self.versus = {k: v for k, v in self.versus.items() if k == "last"}
        rows = self.lesson_rows() if lesson else []
        if not self.versus_queue and not (rows and answer):
            self.versus_fill(rows if lesson else None)
        while self.versus_queue and not Path(self.versus_queue[0]["path"]).is_file():
            self.versus_queue.pop(0)
        if not self.versus_queue and rows:
            return {"msg": self.lesson_finish(rows)}
        if not self.versus_queue:
            return {"msg": "Новых фото нет: найдите их («Качать отмеченные») или дождитесь рейтинга."}
        item = self.versus_queue.pop(0)
        near = [dict(n) for n in item.pop("near", None) or () if Path(n["path"]).is_file()]      # посчитано заранее
        if len(near) < 2:
            near = self.versus_near(item)
        if not near:
            self.versus_queue.insert(0, item)
            return {"msg": "Сначала поставьте хотя бы один лайк и один дизлайк."}
        if lesson:                                # балл модели до ответа не показываем, чтобы не подсказывать
            msg = f"Фото {len(rows) + 1} из {len(rows) + 1 + len(self.versus_queue)}. " + msg
        out = {"score": round(float(item["score"]), 1) if self.scores and not lesson else None, "msg": msg,
               "undo": "last" in self.versus}
        for name, photo in (("now", item), ("like", near[0]), ("bad", near[1])):
            self.grid_serial += 1
            photo["id"] = self.grid_serial
            self.versus[name] = self.versus[photo["id"]] = photo
            out[name] = {"id": photo["id"], "same": photo.get("same")}
        return out

    def versus_fill(self, rows=None):
        """40 лучших неоценённых фото без почти одинаковых кадров; для урока ещё и незнакомые модели."""
        self.versus_queue, self.versus_refs, self.versus_rows = [], None, {}
        new = 0 if rows is None else max(0, self.lesson_new() - sum(r[2] == "new" for r in rows))
        total = LESSON_TOP + LESSON_NEW - len(rows or ())
        made, found = self.ready_for({}), None
        if made:
            blocked = blocked_keys(self.app.store)
            found = [[i for i in self.ready_items(part) if i["key"] not in blocked] for part in made["versus"]]
            made["used"] = made.get("used") or len(found[1]) < 0.8 * len(made["versus"][1])
        if not found or len(found[1]) < min(total, len(made["versus"][1])):
            found = self.versus_pools(new, total, rows is not None)
        fresh = found[0][:new]
        best = found[1][:max(0, total - len(fresh))]
        while best or fresh:                      # незнакомые идут вперемешку, примерно каждое четвёртое
            self.versus_queue += best[:3] + fresh[:1]
            best, fresh = best[3:], fresh[1:]

    def versus_pools(self, new, total, scored):
        """(непохожие на всё оценённое, лучшие по мнению модели) без почти одинаковых кадров. scored: лучшие только с баллом."""
        blocked, taken = blocked_keys(self.app.store), HashIndex(base=self.rated_index())
        if self.pool_kept is not None:
            pool = [dict(i) for i in self.pool_kept if i["key"] not in blocked]
        else:
            with focus_scope(self.app, ""):
                pool = [i for i in candidates(self.app) if i["key"] not in blocked]
        for item in pool:
            item["score"], item["doubt"] = (self.scores.get(item["path"]) or [0.0, 0.0])[:2]

        def take(items, count, kind):
            out = []
            for item in items:
                if len(out) >= count:
                    break
                if not taken.near(item["dhash"]):
                    taken.add(item["dhash"])
                    item["kind"] = kind
                    out.append(item)
            return out
        fresh = take(self.unfamiliar(pool), new, "new") if new else []
        if scored:
            pool = [i for i in pool if i["path"] in self.scores]
        return fresh, take(top_order(self.model if self.scores else None, pool), total, "top")

    def unfamiliar(self, pool, count=LESSON_NEW * 3):
        """Фото, меньше всего похожие на всё оценённое и друг на друга: так находятся вкусы, о которых модель не знает."""
        import numpy as np
        vectors = max((EMB_VECS, PHONE_VECS), key=lambda known: sum(i["dhash"] in known for i in pool))
        pool = [i for i in pool if i["dhash"] in vectors]
        pool = random.sample(pool, min(len(pool), 3000))
        rated = [int(r[0], 16) for r in self.app.store.db.execute(
            "SELECT dhash FROM ratings WHERE dhash!='' ORDER BY ts DESC LIMIT 6000")]
        rated = [h for h in rated if h in vectors]
        if not pool or not rated:
            return []

        def unit(hashes):
            rows = np.stack([vectors[h] for h in hashes]).astype(np.float32)
            return rows / np.maximum(np.linalg.norm(rows, axis=1, keepdims=True), 1e-6)
        mine, seen = unit([i["dhash"] for i in pool]), unit(rated)
        near = np.concatenate([(mine[at:at + 500] @ seen.T).max(axis=1) for at in range(0, len(mine), 500)])
        out = []
        for _ in range(min(count, len(pool))):
            k = int(near.argmin())
            out.append(pool[k])
            near = np.maximum(near, mine @ mine[k])
            near[k] = 9.0
        return out

    # ── «Урок»: модель сама выбирает фото, до ответа записывает догадку, в конце учится и показывает, сколько угадала ──
    def lesson_rows(self):
        return self.app.store.get("lesson") or []

    def lesson_new(self):
        """Сколько незнакомых фото дать: если они раз за разом не нравятся, почти все места отдаём лучшим."""
        good = total = 0
        for lesson in (self.app.store.get("lessons") or [])[-4:]:
            good, total = good + lesson["new"][0], total + lesson["new"][1]
        return min(3, LESSON_NEW) if total >= 20 and good <= total * 0.1 else LESSON_NEW

    def lesson_wait(self):
        """Почему урок сейчас нельзя вести (или пусто)."""
        self.collect()
        if not self.model or not self.scores:
            return "Сначала обучите модель («Ещё» → «Ручные инструменты» → «Обучить»), потом начнутся уроки."
        return ""

    def lesson_note(self, item, score):
        """Записать догадку модели (она сделана до ответа) и сказать, что модель думала."""
        kind = item.get("kind", "top")
        self.app.store.put("lesson", self.lesson_rows() + [[round(float(item["score"]), 2), score, kind]])
        if kind == "new":
            return "Прошлое фото было из незнакомых: модель узнала о вас новое."
        return (f"Прошлое: модель дала {item['score']:.1f}, " + ("угадала ✅" if score >= STRONG_PLUS else "ошиблась ❌, запомнит."))

    def lesson_finish(self, rows):
        store, self.versus = self.app.store, {}
        count = lambda kind: [sum(r[2] == kind and r[1] >= STRONG_PLUS for r in rows), sum(r[2] == kind for r in rows)]
        past, now = store.get("lessons") or [], {"ts": time.time(), "top": count("top"), "new": count("new")}
        store.put("lessons", (past + [now])[-200:])
        store.put("lesson", [])
        text = f"🎓 Урок {len(past) + 1} окончен. " + lesson_line(past + [now])
        waits = self.start("train-quick")
        return text + (" Обучение начнётся после текущей задачи." if waits else " Модель уже учится на ваших ответах.")

    # ── «Проверить себя»: ваши же фото ещё раз, без прошлой оценки и без подсказок
    def mirror_step(self, data):
        """Показать оценённое фото снова. Если ответ другой, оценкой становится середина: правда где-то между."""
        store, db, msg = self.app.store, self.app.store.db, ""
        now, answer = self.mirror.get("now"), data.get("answer")
        current = now is not None and data.get("id") == now["id"]
        if current and answer in self.VERSUS:
            new = self.VERSUS[answer]
            now["before"] = db.execute("SELECT score,session,ts,origin,fkey FROM ratings WHERE dhash=?", (now["hash"],)).fetchall()
            if self.recent_mark(now["score"]) != answer:
                with db:
                    db.execute("UPDATE ratings SET score=?,session=?,ts=?,origin='manual' WHERE dhash=?",
                               ((now["score"] + new) / 2, self.session, time.time(), now["hash"]))
                self.dirty = True
            store.put("mirror", (store.get("mirror") or [])[-1999:] + [[now["hash"], now["score"], new]])
            self.mirror = {"last": now}
        elif current and answer == "skip":
            self.mirror.pop("now")
        elif answer == "undo" and self.mirror.get("last"):
            last = self.mirror["last"]
            with db:
                db.executemany("UPDATE ratings SET score=?,session=?,ts=?,origin=? WHERE fkey=?", last["before"])
            store.put("mirror", (store.get("mirror") or [])[:-1])
            self.mirror_queue[:0] = [last] + ([now] if now else [])
            self.mirror, msg = {}, "Отменено, оцените ещё раз. "
        elif now:                                 # открыли заново: то же фото
            self.mirror_queue.insert(0, now)
            self.mirror.pop("now")
        if not self.mirror_queue and not answer:
            self.mirror_queue = self.mirror_fill()
            if not self.mirror_queue:
                return {"msg": "Пока нечего переспросить: нужны оценки старше 12 часов, и лайки, и дизлайки."}
        if not self.mirror_queue:
            self.autotrain()
            return {"msg": mirror_line(store) or f"Повторных оценок пока мало, для вывода нужно {MIRROR_FROM}. Откройте ещё раз."}
        now = self.mirror["now"] = self.mirror_queue.pop(0)
        self.grid_serial += 1
        now["id"] = self.grid_serial
        self.mirror[now["id"]] = now
        return {"score": None, "now": {"id": now["id"]}, "undo": "last" in self.mirror,
                "msg": msg + f"Осталось {len(self.mirror_queue) + 1}. Вы это фото уже оценивали. Как оно вам сегодня?"}

    # ── «Супер-обучение»: один экран вместо пяти. Подход: спорные старые оценки вслепую, лучшие, пропущенный топ, сомнения ──
    def missed_pool(self, count):
        """Фото, которым модель дала мало, чаще те, что чуть не дотянули: среди них прячется пропущенный топ."""
        line = self.fresh_line()
        pool = sorted((i for i in self.taste_pool() if i["score"] < line), key=lambda i: -random.random() ** (1 / max(0.1, i["score"])))
        return list(itertools.islice(distinct(pool, HashIndex(base=self.rated_index())), count))

    def super_checks(self, count):
        """Ваши старые оценки, с которыми модель спорит сильнее всего."""
        store, out = self.app.store, []
        sure = set(store.get("confirmed") or []) | self.super_skip | {item.get("hash") for item in self.super_line}
        for hsh in store.get("suspects") or []:
            if len(out) >= count:
                break
            row = None if hsh in sure else store.db.execute("SELECT score FROM ratings WHERE dhash=? ORDER BY ts DESC", (hsh,)).fetchone()
            path = row and self.photo_file(hsh)
            if path:
                out.append({"kind": "check", "hash": hsh, "score": row[0], "path": path})
        return out

    def super_plan(self, past):
        """Чего сколько в подходе. Меняется по вашим же ответам: чего мало находится, того меньше и спрашиваю."""
        plan, last = dict(SUPER), past[-3:]
        total = lambda kind: [sum((p.get(kind) or [0, 0])[n] for p in last) for n in (0, 1)]
        (fixed, asked), (liked, seen) = total("check"), total("low")
        if asked >= 30 and fixed < 0.1 * asked:   # старые оценки уже чистые
            plan.update(check=6, top=plan["top"] + 8, doubt=plan["doubt"] + 6)
        elif asked >= 30 and fixed >= 0.25 * asked:      # случайных нажатий много: ничто другое сейчас столько не даст
            plan.update(check=28, top=6, low=3, doubt=2, new=1)
        if seen >= 10 and liked >= 0.25 * seen:   # модель теряет хорошее: ищем его там же
            plan.update(low=plan["low"] + 5, top=plan["top"] - 5)
        elif seen >= 10 and not liked:
            plan.update(low=1, doubt=plan["doubt"] + plan["low"] - 1)
        return plan

    def super_fill(self, plan, rows):
        """Дополнить ленту: остаток подхода или, если он уже в ней, следующий, вперемешку. Чего не хватило, добираю лучшими, потом спорными."""
        have, total = [r[0] for r in rows] + [item["kind"] for item in self.super_line], sum(plan.values())
        rounds = len(have) // total + 1
        left = {kind: max(0, rounds * count - have.count(kind)) for kind, count in plan.items()}
        made = self.ready_for({})
        if made:
            made["used"] = True
            pools = {"new": made["versus"][0], "top": made["versus"][1], "doubt": made["doubt"], "low": made["low"]}
            pools = {kind: self.ready_items(pool) for kind, pool in pools.items()}
        elif self.later and self.super_line:      # готовые списки сейчас досчитает фоновый поток, а показать пока есть что
            return
        else:
            fresh, best = self.versus_pools(left["new"], total, True)
            pools = {"new": fresh, "top": best, "doubt": self.top_items(True), "low": self.missed_pool(left["low"])}
        blocked, taken = blocked_keys(self.app.store), HashIndex(base=self.rated_index())
        for item in self.super_line:
            if item["kind"] != "check":
                taken.add(item["dhash"])

        def take(kind, count):
            out = []
            while pools[kind] and len(out) < count:
                item = pools[kind].pop(0)
                if item["key"] not in blocked and not taken.near(item["dhash"]) and Path(item["path"]).is_file():
                    taken.add(item["dhash"])
                    out.append({**{name: value for name, value in item.items() if name != "id"}, "kind": kind})
            return out
        parts = [self.super_checks(left["check"])] + [take(kind, left[kind]) for kind in ("new", "low", "doubt", "top")]
        short = rounds * total - len(have) - sum(map(len, parts))
        for kind in ("top", "doubt"):
            more = take(kind, short)
            parts.append(more)
            short -= len(more)
        mixed = [((n + 0.5) / len(part), at, item) for at, part in enumerate(parts) for n, item in enumerate(part)]
        self.super_line += [item for _place, _at, item in sorted(mixed, key=lambda row: row[:2])]
        self.super_dry = None if mixed else made

    def super_show(self, state):
        """Следующие фото для страницы: [{id, old}]. То, что уже у неё, не меняется, даже если модель за это время переучилась."""
        if self.super_model is not self.model:    # остаток ленты выбирает новая модель
            self.super_line, self.super_model = [item for item in self.super_line if "id" in item], self.model
        size = -1
        while True:
            line = []
            for item in self.super_line[:3 * SUPER_AHEAD]:
                if len(line) < SUPER_AHEAD and Path(item["path"]).is_file():
                    line.append(item)
                elif len(line) < SUPER_AHEAD:
                    self.super_line = [other for other in self.super_line if other is not item]
            if len(self.super_line) >= 2 * SUPER_AHEAD or len(self.super_line) == size or line and self.super_dry and self.super_dry is self.ready:
                break                             # хватает или больше взять неоткуда
            size = len(self.super_line)
            self.super_fill(state["plan"], state.get("rows") or [])
        for item in line:
            if "id" not in item:
                self.grid_serial += 1
                item["id"] = self.grid_serial
        self.super = {item["id"]: item for item in self.super_past + line}
        if self.later and not (self.super_eyes and self.super_eyes.is_alive()):
            self.super_eyes = threading.Thread(target=self.super_thumbs, daemon=True)
            self.super_eyes.start()
        return [{"id": item["id"], "old": item["kind"] == "check"} for item in line]

    def super_thumbs(self):
        """Заготовить показ фото ленты заранее: старые снимки большие, на телефоне открыть такой это до секунды."""
        cache = self.app.db_path.parent / "thumbs"
        for item in list(self.super_line):
            with contextlib.suppress(Exception):      # не открылось: страница сама перейдёт к следующему
                if not thumb_file(cache, item["path"], 1000).exists():
                    cached_jpeg(cache, item["path"], 1000)

    def super_take(self, now, answer, state):
        """Записать ответ. Возвращает, что сказать о прошлом фото."""
        store, db, score = self.app.store, self.app.store.db, self.VERSUS[answer]
        names = {"wow": "🔥", "like": "👍", "mid": "👌", "bad": "👎"}
        if now["kind"] == "check":
            was, now["before"] = self.recent_mark(now["score"]), db.execute(
                "SELECT score,session,ts,origin,fkey FROM ratings WHERE dhash=?", (now["hash"],)).fetchall()
            hit, guess = was != answer, None
            if hit:
                with db:
                    db.execute("UPDATE ratings SET score=?,session=?,ts=?,origin='manual' WHERE dhash=?",
                               (score, self.session, time.time(), now["hash"]))
            store.put("confirmed", ((store.get("confirmed") or []) + [now["hash"]])[-5000:])
            note = f"Прошлое исправлено: было {names[was]}, стало {names[answer]}." if hit else "Прошлое: ответ тот же, больше не спрошу."
        else:
            hit, guess = score >= STRONG_PLUS, round(float(now["score"]), 2)
            now["_prior"] = prior_ratings(db, now)
            add_rating(store, now, now["path"], score, self.session, now["score"], "manual")
            self.rated += 1
            rule = sure_rule(store, self.model) if now["kind"] == "top" else None
            if rule and now["score"] >= rule["score"]:
                sure_note(store, [f"{now['dhash']:016x}"])
            right = hit == (now["score"] >= self.fresh_line())
            note = (f"Прошлое: модель дала {guess:.1f}, " + ("угадала ✅" if right else "ошиблась ❌, запомнит.") if now["kind"] in ("top", "low") else
                    "Прошлое модель не понимала, теперь знает.")
        state["rows"] = (state.get("rows") or []) + [[now["kind"], guess, score, bool(hit)]]
        store.put("super", state)
        self.dirty = True
        self.learn_quiet()
        return note

    def super_undo(self, last, state):
        store, db = self.app.store, self.app.store.db
        with db:
            if last["kind"] == "check":
                db.executemany("UPDATE ratings SET score=?,session=?,ts=?,origin=? WHERE fkey=?", last["before"])
            else:
                db.execute("DELETE FROM ratings WHERE fkey=?", (last["key"],))
                db.executemany("INSERT OR REPLACE INTO ratings VALUES(?,?,?,?,?,?,?,?,?,?)", last["_prior"])
                self.rated -= 1
        if last["kind"] == "check":
            store.put("confirmed", [h for h in store.get("confirmed") or [] if h != last["hash"]])
        state["rows"] = (state.get("rows") or [])[:-1]
        store.put("super", state)

    def super_step(self, data):
        """Лента «Супер-обучения»: записать присланные ответы и отдать следующие фото.

        Страница показывает заранее загруженное, а ответы шлёт вдогонку, поэтому вы панель не ждёте. key: номер ответа,
        по нему повтор после обрыва связи не запишется дважды. Закрыли на середине, продолжите с того же места."""
        stop = self.lesson_wait()
        if stop:
            return {"msg": stop, "line": [], "done": 0, "total": 0}
        store, note, over, lost = self.app.store, "", "", 0

        def read():
            state = store.get("super") or {}
            if not state.get("rows") or not state.get("plan"):
                state["plan"] = self.super_plan(state.get("past") or [])
            return state
        state = read()
        for act in data.get("answers") or []:
            answer, item = act.get("answer"), self.super.get(act.get("id"))
            if act.get("key") in self.super_keys:
                continue
            if answer == "undo":
                if self.super_past:
                    last = self.super_past[-1]
                    self.super_undo(last, state)
                    self.super_line, self.super_past = [last] + self.super_line, self.super_past[:-1]
                    note = "Отменено, ответьте ещё раз."
            elif item is None or not any(item is other for other in self.super_line):
                lost += 1                         # панель перезапустили: этого фото у неё на экране нет
            else:
                if answer in self.VERSUS:
                    note = self.super_take(item, answer, state)
                    self.super_past = (self.super_past + [item])[-10:]
                elif item["kind"] == "check":
                    self.super_skip.add(item["hash"])
                else:
                    remember_shown(store, item)
                self.super_line = [other for other in self.super_line if other is not item]
            self.super_keys.append(act.get("key"))      # только теперь: после сбоя страница пришлёт этот ответ снова
            if len(state.get("rows") or []) >= sum(state["plan"].values()):
                over, state = self.super_finish(state), read()
        line, rows, msg = self.super_show(state), state.get("rows") or [], ""
        if not line:
            if rows:
                over, state, rows = self.super_finish(state), read(), []
            msg = ("Новых фото пока нет, а спорные старые оценки кончились. Отметьте сайты и нажмите «Качать отмеченные» "
                   "или «Включить» на главной.")
        if lost:
            note = f"Панель перезапускалась, ответов не записано: {lost}. Эти фото ещё вернутся."
        over = " ".join(filter(None, [over, self.progress_news(time.mktime((*time.localtime()[:3], 0, 0, 0, 0, 0, -1)))]))
        return {"line": line, "done": len(rows), "total": sum(state["plan"].values()), "note": note, "over": over, "msg": msg}

    def super_finish(self, state):
        """Подход окончен: записать итог и сразу учиться."""
        store, now, rows = self.app.store, time.time(), state["rows"]
        past = state.get("past") or []
        done = {"ts": now, "n": len(rows), **{kind: [sum(r[3] for r in rows if r[0] == kind), sum(r[0] == kind for r in rows)]
                                                 for kind in SUPER if any(r[0] == kind for r in rows)}}
        store.put("super", {"past": (past + [done])[-300:]})
        full = self._last_full_ts()
        fresh = store.db.execute("SELECT COUNT(*) FROM ratings WHERE ts>?", (full,)).fetchone()[0]
        deep = (fresh >= SUPER_DEEP and now - full >= SUPER_REST or not self.super_checks(1) and now - full >= 3600
                or not store.get("progress") and now - full >= 1800)      # шкале нужна основа из полного обучения
        waits = self.start("train" if deep else "train-quick", hand=True)
        midnight = time.mktime((*time.localtime(now)[:3], 0, 0, 0, 0, 0, -1))
        text, (fixed, asked) = [], done.get("check", [0, 0])
        if asked:
            text.append(f"старых оценок исправлено {fixed} из {asked}")
        if "top" in done:
            text.append(f"из лучших понравились {done['top'][0]} из {done['top'][1]}")
        text = [f"🏁 Подход {sum(p['ts'] >= midnight for p in past) + 1}: {', '.join(text) or f'ответов {len(rows)}'}.",
                "Учёба начнётся после текущей задачи." if waits else "Учусь на ответах" + (", на этот раз целиком." if deep else ".")]
        return " ".join(text)

    def super_info(self, now, suspects):
        """Карточка «Супер-обучения»: что внутри, сколько сделано сегодня и сколько осталось до 95%."""
        state = self.app.store.get("super") or {}
        rows, past = state.get("rows") or [], state.get("past") or []
        plan = state.get("plan") if rows else self.super_plan(past)
        midnight = time.mktime((*time.localtime(now)[:3], 0, 0, 0, 0, 0, -1))
        today = [p for p in past if p["ts"] >= midnight]
        total, checks = sum(plan.values()), min(plan["check"], suspects + sum(r[0] == "check" for r in rows))
        answers = sum(p["n"] for p in today) + len(rows)
        fixed = sum((p.get("check") or [0])[0] for p in today) + sum(r[3] for r in rows if r[0] == "check")
        text = (f"Фото идут без остановки и без ожидания, модель учится после каждых {total} ответов. " + (
            f"Старых ваших оценок, с которыми модель спорит, среди них {checks}: исправить их полезнее, чем оценить столько же новых. Ещё " if checks else "Внутри ")
            + "лучшие находки, пропущенный топ и сомнения.")
        meters, about = self.progress_info(midnight)
        seen, old = ([sum((p.get(kind) or [0, 0])[n] for p in past[-5:]) for n in (0, 1)] for kind in ("top", "check"))
        if seen[1] >= 20:
            about += f" Лучшие из ещё не оценённых: в последних подходах понравились {seen[0]} из {seen[1]}."
        about += self.sure_life()
        about += (" Старые оценки уже почти чистые: дальше прибавка будет маленькой." if old[1] >= 30 and old[0] < 0.1 * old[1] else
                  f" Спорных старых оценок осталось {suspects}, это подходов: {-(-suspects // max(1, plan['check']))}." if suspects else "")
        own = mirror_rate(self.app.store.get("mirror") or [])
        if own and meters:
            top = mirror_top(own[0])
            about += f" Ваш потолок для «Все фото подряд» около {top:.0%}: вы сами повторяете свои оценки в {own[0]:.0%} пар." + (
                " Вы уже у него: исправленные оценки стали ровнее, дальше растут только «Лучшие»." if meters[-1]["value"] >= top - 0.01 else "")
        days, whole = self.progress_days(midnight)
        return {"text": text, "about": about, "meters": meters, "days": days, "whole": whole,
                "button": f"Продолжить: {len(rows)} из {total}" if rows else "Ещё подход" if today else "Начать подход",
                "mark": f"Сегодня подходов: {len(today)}, ответов: {answers}, исправлено старых оценок: {fixed}." if answers else ""}

    def sure_life(self):
        """Держится ли обещание «самых верных» на новых фото и сколько таких ещё не оценено."""
        found = (((self.model.d.get("metrics") if self.model else None) or {}).get("top") or {}).get("sure")
        if not found:
            return ""
        line, own = found["score"], [good for pred, good in live_rows(self.app.store) if pred >= found["score"]][:SURE_LAST * 2]
        text = f"с баллом от {line:.1f}".replace(".", ",")
        out = f" Проверка жизнью: из новых фото {text} вам понравились {sum(own)} из {len(own)}." if len(own) >= 10 else ""
        high = [path for path, row in (self.scores or {}).items() if row[0] >= line]
        if self.scores:
            rated = {path for path, in self.app.store.db.execute("SELECT path FROM ratings")} if high else ()
            left = sum(path not in rated for path in high)
            out += f" Неоценённых фото {text} сейчас {left}" + (
                ": самое вкусное из скачанного вы уже оценили, нужны новые фото." if left < SURE_FROM else ".")
        return out

    def progress_info(self, midnight):
        """Шкала «До 95%»: [{name, value, was}] и пояснение. was: сколько было до сегодняшних ответов."""
        rows = self.app.store.get("progress") or []
        if not rows:
            rows = [{**row, "ts": 0} for row in scale_of((self.model.d.get("metrics") or {}) if self.model else {})]
            if not rows:
                return [], "Шкала появится после полного обучения. Оно пройдёт само, дальше она обновляется после каждого подхода."
        now, was = rows[-1], next((row for row in reversed(rows) if row["ts"] < midnight), rows[0])
        out = [{"name": name, "value": now[key], "was": was[key] if was is not now else None}
               for key, name in (("one", "Самые верные, 1 из 100"), ("five", "Лучшие, 5 из 100"), ("pairs", "Все фото подряд"))]
        when = (f"Последний пересчёт: {day_time(now['ts'])}." if now["ts"] >= midnight else
                "Сегодня ещё не пересчитывала: это будет после 40 ответов." if now["ts"] else
                "Это числа последнего обучения. Сравнивать начну после следующего полного, оно запустится само.")
        return out, ("Цель 95% для самых верных взята, теперь подходы расширяют этот круг. " if now["one"] >= SURE - 0.005 else
                     "Цель 95% для самых верных. ") + "Считаю вслепую после каждого подхода. " + (
                         "Большую часть прибавки дали исправленные старые оценки: проверка стала чище, сама модель растёт медленнее. "
                         if now["pairs"] - rows[0]["pairs"] >= 0.01 else "") + when

    def progress_days(self, midnight):
        """Прибавка по дням, свежие сверху: [{day, more, value, rounds}] и сколько всего с первого замера."""
        store = self.app.store
        rows, past = store.get("progress") or [], (store.get("super") or {}).get("past") or []
        date, last = lambda ts: time.localtime(ts)[:3], {}
        for row in rows:
            last[date(row["ts"])] = row
        rounds, before, out = collections.Counter(date(p["ts"]) for p in past), rows[0] if rows else None, []
        for day, row in last.items():
            if row is not rows[0]:
                out.append({"day": {date(midnight): "сегодня", date(midnight - 43200): "вчера"}.get(day, f"{day[2]:02}.{day[1]:02}"),
                            "more": signed(row["pairs"] - before["pairs"]), "value": row["pairs"], "rounds": rounds[day]})
            before = row
        return out[::-1][:7], signed(rows[-1]["pairs"] - rows[0]["pairs"]) if out else ""

    def progress_news(self, midnight):
        """Одна строка после пересчёта шкалы, прямо в подходе: сколько прибавил круг и сколько весь день."""
        rows = self.app.store.get("progress") or []
        seen, self.super_scale = self.super_scale, rows[-1]["ts"] if rows else 0
        if len(rows) < 2 or seen is None or rows[-1]["ts"] <= seen:
            return ""
        start = next((row for row in reversed(rows) if row["ts"] < midnight), rows[0])
        return (f"📈 Шкала {rows[-1]['pairs']:.1%}: ".replace(".", ",") + f"{signed(rows[-1]['pairs'] - rows[-2]['pairs'])} за круг, "
                f"{signed(rows[-1]['pairs'] - start['pairs'])} за сегодня.")

    def mirror_fill(self):
        """Поровну случайных лайков и дизлайков, которые ещё не переспрашивали."""
        done, sides = {row[0] for row in self.app.store.get("mirror") or []}, ([], [])
        for hsh, score, _last in self.app.store.db.execute(
                "SELECT dhash,score,MAX(ts) AS last FROM ratings WHERE dhash!='' GROUP BY dhash HAVING last<?",
                (time.time() - MIRROR_REST,)):
            if hsh not in done:
                sides[score >= LIKE_LINE].append((hsh, score))
        out = []
        for side in sides:
            random.shuffle(side)
            found = ({"hash": hsh, "score": score, "path": self.photo_file(hsh)} for hsh, score in side)
            out.append(list(itertools.islice((item for item in found if item["path"]), MIRROR_SIDE)))
        if not all(out):
            return []
        queue = out[0] + out[1]
        random.shuffle(queue)
        return queue

    def photo_file(self, hsh):
        """Где сейчас лежит фото с таким отпечатком (или None)."""
        rows = self.app.store.db.execute("SELECT path FROM ratings WHERE dhash=? UNION ALL SELECT path FROM photos WHERE dhash=?",
                                         (hsh, hsh)).fetchall()
        return next((path for path, in rows if path and Path(path).is_file()), None)

    def versus_near(self, item):
        """(похожий лайк, похожий дизлайк) по тому, что видит нейросеть; без векторов — просто ваши последние."""
        if self.versus_refs is None:
            self.versus_refs, self.versus_rows = ([], []), {}
            for hsh, path, score in self.app.store.db.execute(
                    "SELECT dhash,path,score FROM ratings WHERE path!='' AND dhash!='' ORDER BY ts DESC LIMIT 6000"):
                if score >= STRONG_PLUS or score <= STRONG_MINUS:
                    self.versus_refs[score <= STRONG_MINUS].append((int(hsh, 16), path))
        out = []
        for side, refs in enumerate(self.versus_refs):
            ranked = [(None, path) for _h, path in refs]
            for net, vectors in enumerate((EMB_VECS, PHONE_VECS)):
                mine = vectors.get(item["dhash"])
                if mine is None:
                    continue
                import numpy as np
                key = (side, net, mine.shape)
                if key not in self.versus_rows:   # одни и те же строки нужны каждому фото урока
                    known = [(vectors[h], p) for h, p in refs if h in vectors]
                    known = [(v, p) for v, p in known if v.shape == mine.shape]
                    rows = np.stack([v for v, _p in known]).astype(np.float32) if known else None
                    self.versus_rows[key] = (rows if rows is None else rows / np.maximum(np.linalg.norm(rows, axis=1, keepdims=True), 1e-6),
                                             [p for _v, p in known])
                rows, paths = self.versus_rows[key]
                if rows is not None:
                    one = mine.astype(np.float32)
                    sims = rows @ (one / max(float(np.linalg.norm(one)), 1e-6))
                    ranked = [(float(sims[i]), paths[i]) for i in np.argsort(-sims)[:20]]
                    break
            found = next(((sim, p) for sim, p in ranked if p != item["path"] and Path(p).is_file()), None)
            if found is None:
                return None
            out.append({"path": found[1], "same": round(max(0.0, found[0]) * 100) if found[0] is not None else None})
        return out

    def saved_photos(self, data):
        """Скачанные фото, новые первыми, порциями по 30."""
        at = data.get("from") if isinstance(data.get("from"), int) and data["from"] > 0 else 0
        if not at:
            self.saved_items = {}
        db = self.app.store.db
        rows = db.execute("SELECT dest FROM best_copies ORDER BY ts DESC,dest LIMIT 30 OFFSET ?", (at,)).fetchall()
        out = []
        for (dest,) in rows:
            if dest and Path(dest).is_file():
                self.grid_serial += 1
                self.saved_items[self.grid_serial] = {"path": dest}
                out.append(self.grid_serial)
        return {"items": out, "next": at + 30 if len(rows) == 30 else None,
                "total": db.execute("SELECT COUNT(*) FROM best_copies").fetchone()[0]}

    def sweep_folders(self):
        """{папка: подпись}: что можно почистить. Сначала папки отобранного, они лежат отдельно от галереи."""
        out, best = {}, Path(self.app.best_dir)
        if not self.folder_rows:                  # панель только запустилась, список ещё собирается в фоне
            self.folder_rows = self.scan_folders()
        try:
            with os.scandir(best) as entries:
                inside = sorted(e.name for e in entries if e.is_dir() and not e.name.startswith((".", "_")))
        except OSError:
            inside = []
        if inside:
            out[BEST_DIR_NAME] = f"{BEST_DIR_NAME} (всё)"
        for name in sorted(inside, key=lambda n: (n != AUTO_DIR, n != "Топ", n)):
            out[f"{BEST_DIR_NAME}/{name}"] = {AUTO_DIR: "Папка автопилота", "Топ": "Сохранённый топ"}.get(name, f"{BEST_DIR_NAME}/{name}")
        out.update((name, name) for name in self.focus_folders() if name not in out)
        return out

    def sweep_list(self, data):
        """Уборка папки: что в ней лишнее. Ваши лайки и 🔥 сюда не попадают. Папку обходит без общего замка: кнопки в это время работают."""
        names, name = self.sweep_folders(), str(data.get("folder") or "")
        about = {"folders": list(names), "names": names}
        if name not in names:
            return {**about, "items": [], "left": 0, "msg": "Выберите папку, которую надо почистить."}
        if data.get("fresh"):
            with self.aside() as twin:
                find = twin.sweep_best if name.split("/")[0] == BEST_DIR_NAME else twin.sweep_find
                queue = find(name, data.get("kind"))
            with self.lock:
                self.sweep_items, self.sweep_queue, self.sweep_rest = {}, queue, twin.sweep_rest
        with self.lock:
            out, page = [], self.sweep_queue[:30]
            self.sweep_queue = self.sweep_queue[30:]
            for item in page:
                self.grid_serial += 1
                self.sweep_items[self.grid_serial] = item
                out.append({"id": self.grid_serial, "why": item["why"]})
        return {**about, "items": out, "left": len(self.sweep_queue), "rest": self.sweep_rest, "msg":
                "" if out else "Лишнего больше нет." if self.sweep_items else
                "Лишнего не нашлось." if self.scores else "Рейтинг ещё не посчитан: пока вижу только брак, копии и ваши дизлайки. Их здесь нет."}

    def sweep_find(self, name, kind):
        db, folder = self.app.store.db, str(self.app.source / name).rstrip("/")
        service, prefix = tuple(excluded_prefixes(self.app)), folder + "/"
        here = {os.path.join(root, file) for root, _dirs, files in os.walk(folder) for file in files}      # быстрее, чем спрашивать о каждом
        mine = dict(db.execute("SELECT dhash,score FROM ratings ORDER BY ts"))        # последняя оценка главнее
        saved = {r[0] for r in db.execute("SELECT src_path FROM best_copies")}
        picked = set(self.app.store.get("auto_picked") or [])
        rows = []
        for path, blob, hsh, w, h in db.execute(
                "SELECT path,feats,dhash,w,h FROM photos WHERE feats IS NOT NULL AND ver=?", (FEATURE_VERSION,)):
            if path.startswith(prefix) and not path.startswith(service) and path in here:
                keep = mine.get(hsh, 0) >= LIKE_LINE or path in saved or hsh in picked
                rows.append((keep, (self.scores.get(path) or [None])[0], w * h, path, blob, hsh, w, h))
        order = sorted(v[0] for v in self.scores.values())
        weak, top = (order[len(order) * 3 // 10], order[len(order) * 9 // 10]) if len(order) >= 200 else (-1.0, 99.0)
        if kind == "weak" and order:
            weak = max(weak, self.fresh_line() - 0.05)
        return self.sweep_judge(rows, mine, weak, top if kind == "top" else None)

    def sweep_judge(self, rows, mine, weak, top, low="не ваш вкус"):
        """Что из rows лишнее и почему. rows: (оставить, балл, пикселей, файл, признаки, отпечаток, ширина, высота)."""
        rows.sort(key=lambda r: (not r[0], -(r[1] or 0), -r[2], r[3]))        # из копий остаётся лучшая
        known, out = HashIndex(), []
        for keep, score, _size, path, blob, hsh, w, h in rows:
            copy = known.near(int(hsh, 16))
            known.add(int(hsh, 16))
            if keep:
                continue
            quality, flags = technical_quality(unpack(blob), w, h)
            why = ("ваш 👎" if mine.get(hsh, 5) <= STRONG_MINUS else "копия" if copy else
                   ", ".join(flags) or "брак" if quality < MIN_BEST_QUALITY else
                   low if score is not None and score <= weak else
                   "не топ" if top is not None and score is not None and score < top else "")
            if why:
                out.append({"path": path, "why": why + (f" · {score:.1f}" if score is not None else ""), "score": score})
        return sorted(out, key=lambda i: i["score"] if i["score"] is not None else -1.0)

    def sweep_best(self, name, kind):
        """То же для NEIRO_Best: там копии, сканер их не видит, поэтому балл и признаки берём у самих фото.

        Лишнее здесь то, что вы отклонили, повторы, брак и фото, которым нынешняя модель уже не дала бы прохода."""
        db, folder, scores = self.app.store.db, Path(self.app.best_dir) / name[len(BEST_DIR_NAME) + 1:], self.scores
        codes = {str(file): code for kind in ("auto", "topdir") for file, code in self.kept_files(kind) if code}
        source = dict(db.execute("SELECT dest,src_path FROM best_copies"))
        mine, fields = dict(db.execute("SELECT dhash,score FROM ratings ORDER BY ts")), "SELECT path,feats,dhash,w,h FROM photos WHERE "
        rows, until, self.sweep_rest = [], time.time() + 20, 0
        for root, dirs, files in os.walk(folder):
            dirs[:] = [d for d in dirs if not d.startswith((".", "_"))]
            for file in files:
                path = os.path.join(root, file)
                if os.path.splitext(file)[1].lower() not in EXTENSIONS:
                    continue
                found = (db.execute(fields + "dhash=? AND feats IS NOT NULL AND ver=?", (codes[path], FEATURE_VERSION)).fetchall() if path in codes else
                         db.execute(fields + "path=? AND feats IS NOT NULL AND ver=?", (source[path], FEATURE_VERSION)).fetchall() if path in source else [])
                found = next((r for r in found if r[0] in scores), found[0] if found else None)
                found = found or self._swept.get(path)
                if not found:                     # о фото ничего не записано: посмотреть сам файл, один раз
                    if time.time() > until:
                        self.sweep_rest += 1
                        continue
                    try:
                        info = os.stat(path)
                    except OSError:
                        continue
                    _row, seen, _error = safe_extract((path, info.st_size, int(info.st_mtime)))
                    found = self._swept[path] = (path, pack(seen[0]), seen[1], seen[2], seen[3]) if seen else None
                if found:
                    where, blob, hsh, w, h = found
                    score = scores[where][0] if where in scores else None
                    rows.append((mine.get(hsh, 0) >= LIKE_LINE, score, w * h, path, blob, hsh, w, h))
        order = sorted(v[0] for v in scores.values())
        top = order[len(order) * 9 // 10] if len(order) >= 200 else 99.0
        return self.sweep_judge(rows, mine, self.fresh_line() - 0.05 if order else -1.0, top if kind == "top" else None, "модель передумала")

    def move_photos(self, moves):
        """Перенести файлы вместе с записями о них: ([(откуда, куда)], байт). Чего нет на месте, пропускаем."""
        store = self.app.store
        done, size = [], 0
        for old, new in moves:
            source, target = Path(old), Path(new)
            try:
                size += source.stat().st_size
                target.parent.mkdir(parents=True, exist_ok=True)
                if target.exists():               # чужой файл с тем же именем не затираем
                    target = target.with_name(f"{target.stem}_{time.time_ns()}{target.suffix}")
                os.rename(source, target)
            except OSError:
                continue
            done.append((old, str(target)))
            with store.db as db:
                db.execute("DELETE FROM photos WHERE path=?", (str(target),))
                db.execute("UPDATE photos SET path=? WHERE path=?", (str(target), old))
                db.execute("UPDATE ratings SET path=? WHERE path=?", (str(target), old))
            for known in (self.scores, self.plain[1] or {}):
                if old in known:
                    known[str(target)] = known.pop(old)
        return done, size

    def auto_sweep(self):
        """Умный режим сам убирает из галереи только что скачанный мусор: неоценённые фото с баллом ниже порога.

        Файлы не удаляются. Фото, скачанные до появления этой функции, не трогаем: для них есть «Уборка папки».
        Взятое съёмками без просмотра проходит здесь тот же порог, по которому сборщик отказывает остальным."""
        settings, state, store = self.smart_settings(), self.smart_get(), self.app.store
        floor, strict = settings["floor"], max(settings["floor"], settings["gate"] - 1)
        if not state.get("floor_ts"):
            state["floor_ts"] = time.time()
            self.smart_set(floor_ts=state["floor_ts"])
        if not state.get("blind_ts"):
            state["blind_ts"] = time.time()
            self.smart_set(blind_ts=state["blind_ts"])
        if not (self.smart_on and floor and self.model
                and (self.model.d.get("metrics") or {}).get("pairs", 0) >= FLOOR_PAIRS):
            return 0
        base, home = self.app.source, str(self.app.source / "Harvest") + "/"
        rated = {r[0] for r in store.db.execute("SELECT dhash FROM ratings")}
        saved = {r[0] for r in store.db.execute("SELECT src_path FROM best_copies")}
        blind = bool(state.get("vision_error"))          # нейросети на телефоне нет: судим по тому, что есть
        unseen = {path for rows in self.journal_rows().values() for path, _start, _site, judged in rows if not judged} if strict > floor else set()
        moves = []
        for path, hsh, mtime in store.db.execute("SELECT path,dhash,mtime FROM photos WHERE feats IS NOT NULL AND mtime>=?",
                                                 (int(state["floor_ts"]),)).fetchall():
            score = self.scores.get(path)
            if (path.startswith(home) and score and score[0] < (strict if path in unseen and mtime >= int(state["blind_ts"]) else floor)
                    and hsh not in rated and path not in saved and (blind or self.model.sees(int(hsh, 16)))):
                moves.append((path, str(base / SWEEP_DIR / Path(path).relative_to(base)), hsh))
        self.sweep_moves = moves
        return self.sweep_some(SWEEP_PART if self.later else None)

    def sweep_some(self, part=None):
        """Перенести очередную часть того, что нашла auto_sweep."""
        store, now, self.sweep_moves = self.app.store, self.sweep_moves[:part], self.sweep_moves[part:] if part else []
        now = [(old, new) for old, new, hsh in now if old in self.scores       # пока ждало очереди, вы могли его оценить
               and not store.db.execute("SELECT 1 FROM ratings WHERE dhash=?", (hsh,)).fetchone()]
        scores = {old: self.scores[old][0] for old, _new in now}
        done, _size = self.move_photos(now)
        if done:
            swept = store.get("auto_swept") or []
            store.put("auto_swept", (swept + [[new, old, round(scores[old], 1)] for old, new in done])[-20000:])
            self.smart_set(floor_note=f"Отсеял слабых фото: {len(swept) + len(done)}. Проверить: «Новые фото», внизу «🗑 Отсев».")
        return len(done)

    def sweep_go(self, data):
        """Перенести отмеченное в «_Отсев NEIRO» (или вернуть последнюю уборку). Файлы не удаляются."""
        store = self.app.store
        batches = store.get("sweeps") or []
        if data.get("undo"):
            if not batches:
                return {"msg": "Возвращать нечего."}
            whole = batches.pop()                 # большая уборка возвращается частями, страница просит следующую сама
            moves, rest = [(new, old) for old, new in whole[-SWEEP_PART:]], whole[:-SWEEP_PART]
        else:
            base, best, moves = self.app.source, Path(self.app.best_dir), []
            chosen = [self.sweep_items.pop(wanted, None) if isinstance(wanted, int) else None for wanted in data.get("ids") or []]
            if data.get("rest"):                  # «Убрать всё»: очередная часть того, что ещё не показано
                chosen, self.sweep_queue = self.sweep_queue[:SWEEP_PART], self.sweep_queue[SWEEP_PART:]
            for item in filter(None, chosen):
                path = Path(item["path"])
                inside = Path(BEST_DIR_NAME) / path.relative_to(best) if path.is_relative_to(best) else path.relative_to(base)
                moves.append((item["path"], str(base / SWEEP_DIR / inside)))
        done, size = self.move_photos(moves)
        if any(str(self.app.best_dir) in path for pair in done for path in pair):      # галерея телефона помнит прежнее место
            self.gallery_todo += [path for pair in done for path in pair]
            self.media_scan()
        if data.get("undo"):
            failed = [(new, old) for old, new in moves if old not in {o for o, _n in done}]
            store.put("sweeps", batches + ([failed + rest] if failed or rest else []))
            return {"n": len(done), "left": len(rest), "msg": f"Вернул на место фото: {len(done)}." + (f" Не нашёл: {len(failed)}." if failed else "")}
        if done:                                  # одна уборка, хоть и по частям: вернуть её можно целиком
            store.put("sweeps", batches[:-1] + [batches[-1] + done] if data.get("more") and batches else (batches + [done])[-20:])
        lost = len(moves) - len(done)
        return {"n": len(done), "left": len(self.sweep_queue), "msg": f"Убрал фото: {len(done)} ({size / 1e6:.0f} МБ), они в папке «{SWEEP_DIR}»."
                       + (f" Не удалось перенести: {lost}." if lost else "")}

    def recent_add(self, item, mine="", **extra):
        self.grid_serial += 1
        self.recent_items[self.grid_serial] = item
        return {"id": self.grid_serial, "score": round(item["score"], 1) if item.get("score") is not None else None,
                "mine": mine, **extra}

    def fresh_line(self):
        """С какого балла фото считается удачной находкой: тот же порог, что у отбора до скачивания."""
        return self.smart_settings()["gate"] or 6

    FRESH = ("fresh_weak", "fresh_waiting", "fresh_bands", "fresh_sieve", "fresh_first", "fresh_queue")

    def fresh_fill(self, data):
        """Найти и упорядочить все новые фото для fresh_list; итог в полях FRESH."""
        store, line = self.app.store, self.fresh_line()
        known, service = {r[0] for r in store.db.execute("SELECT dhash FROM ratings")}, tuple(excluded_prefixes(self.app))
        self.fresh_waiting, scored = 0, []
        rows = [row for row in store.db.execute(
            "SELECT path,dhash,mtime FROM photos WHERE feats IS NOT NULL AND ver=?", (FEATURE_VERSION,))
            if row[1] not in known and not row[0].startswith(service)]
        rows = self.unseen(rows, lambda row: int(row[1], 16))
        keep, self.fresh_sieve = self.sieve(data, {row[1] for row in rows})
        for path, hsh, mtime in rows:
            if keep is not None and hsh not in keep:
                continue
            guess = self.scores.get(path)
            if guess is None:                     # только что скачано: сначала пусть посмотрит нейросеть
                self.fresh_waiting += 1
            else:
                scored.append((-int(mtime // 86400), -guess[0], path, int(hsh, 16)))
        self.fresh_bands, chosen = self.band_cut(scored, data.get("band"), lambda row: -row[1], lambda row: row[3],
                                                 lambda row: Path(row[2]).is_file())
        good = [row for row in scored if -row[1] >= line or data.get("all")]
        self.fresh_weak, self.fresh_first = len(scored) - len(good), f"Удачные · {len(good)}"
        order = {"best": lambda row: row[1:], "low": lambda row: (-row[1], row[2])}.get(data.get("order"))      # иначе свежие сверху
        self.fresh_queue = [row[2] for row in sorted(good if chosen is None else chosen, key=order)]

    def fresh_list(self, at, data=None):
        """Новые фото, которые модель считает удачными: свежие дни сверху, внутри дня лучшие первыми.

        data: фильтр с экрана (site, tag, mine, band: баллы), order: best или low и all: показывать и слабые."""
        data = data or {}
        line, settings = self.fresh_line(), self.smart_settings()
        if not at:
            made = self.ready_for(data) if data.get("order") != "best" else None
            if made:
                vars(self).update(made["fresh"])
            else:
                self.fresh_fill(data)
        out, near = [], HashIndex([i["dhash"] for i in self.recent_items.values()], self.rated_index())
        while at < len(self.fresh_queue) and len(out) < 30:
            item = self.photo_item(self.fresh_queue[at], near)
            at += 1
            if item:
                out.append(self.recent_add(item))
        note = ""
        if not out and any(data.get(key) for key in ("site", "tag", "mine", "band")):
            note = "С этим фильтром ничего не осталось." + ("" if data.get("all") else " Поставьте «Показать все» или выберите другое.")
        elif not out:
            note = f"Новых фото с баллом от {line} сейчас нет. " + (
                "Сбор идёт, загляните сюда чуть позже." if self.harvest_running() else
                "Новых ещё проверяет нейросеть, подождите немного." if self.fresh_waiting else
                "Нажмите «Качать отмеченные»." if settings["links"] or self.tag_list else
                "Вставьте ссылки в разделе «Сайты» и нажмите «Качать отмеченные».")
        return {"items": out, "next": at if at < len(self.fresh_queue) else None, "weak": self.fresh_weak,
                "waiting": self.fresh_waiting, "floor": line, "note": note, "sieve": self.fresh_sieve,
                "bands": self.fresh_bands, "first": self.fresh_first, "orders": ["new", "best", "low"]}

    def photo_item(self, path, near=None):
        """Фото из базы для сетки или None: файла нет, либо это копия уже оценённого или показанного."""
        row = self.app.store.db.execute("SELECT size,mtime,feats,dhash,w,h FROM photos WHERE path=? AND feats IS NOT NULL",
                                        (path,)).fetchone()
        if not row or not Path(path).is_file():
            return None
        size, mtime, blob, hsh, w, h = row
        if near is not None:
            if near.near(int(hsh, 16)):
                return None
            near.add(int(hsh, 16))
        guess = self.scores.get(path)
        return {"path": path, "key": file_key(size, mtime, path), "blob": blob, "dhash": int(hsh, 16), "w": w, "h": h,
                "score": guess and guess[0]}

    def live_rows(self, since):
        """Что сборщик скачал после since, последнее первым. Прямо из его журналов: сканирования и нейросети не ждёт."""
        now, home, name = time.time(), Path(self.app.source) / "Harvest", _harvest_module().MANIFEST
        if now - self.live_files[0] > 20 or not self.live_files[1]:      # сбор мог только что начаться с нового сайта
            self.live_files = (now, [*home.glob("*/" + name), *home.glob("*/part*/" + name)])
        rows = {}
        for journal in self.live_files[1]:
            try:
                info = journal.stat()
                if info.st_mtime < since:
                    continue
                with journal.open("rb") as handle:      # экран открыт и ждёт новых: хватит самого конца
                    handle.seek(max(0, info.st_size - (LIVE_TAIL if now - since > 1800 else LIVE_TAIL // 5)))
                    lines = handle.read().splitlines()
            except OSError:
                continue
            for line in lines:
                try:
                    row = json.loads(line)
                    if row["ts"] > since:
                        rows[str(journal.parent / Path(row["file"]).name)] = row
                except (ValueError, KeyError, TypeError):
                    continue                      # начало обрезанной строки
        return sorted(rows.items(), key=lambda kv: -kv[1]["ts"])

    def live_list(self, at, data):
        """«Качается сейчас»: скачанное за последние сутки, ещё не оценённое."""
        now, db = time.time(), self.app.store.db
        if not at:
            rated, done = self.rated_index(), {row[0] for row in db.execute("SELECT path FROM ratings")}
            rows = [(path, row) for path, row in self.live_rows(now - LIVE_HOURS * 3600) if path not in done
                    and not (isinstance(row.get("dhash"), int) and rated.near(row["dhash"]))]
            steps = {"15m": (900, "за 15 минут"), "1h": (3600, "за час"), "6h": (6 * 3600, "за 6 часов")}
            self.live_bands = [{"key": key, "name": name, "n": sum(now - row["ts"] <= age for _path, row in rows)}
                               for key, (age, name) in steps.items()]
            self.live_total = len(rows)
            if data.get("band") in steps:
                rows = [r for r in rows if now - r[1]["ts"] <= steps[data["band"]][0]]
            points = lambda r: r[1]["score"] if isinstance(r[1].get("score"), (int, float)) else None
            if data.get("order") in ("best", "low"):      # взятые без просмотра, без балла: в конце
                sign = -1 if data["order"] == "best" else 1
                rows.sort(key=lambda r: (points(r) is None, sign * (points(r) or 0)))
            self.live_queue = rows
        likes = {t["name"]: t["mine"] for t in self.fav_tags()["tags"]}
        out, near = [], HashIndex([i["dhash"] for i in self.recent_items.values() if i.get("dhash") is not None])
        while at < len(self.live_queue) and len(out) < 30:
            path, row = self.live_queue[at]
            at += 1
            code = row["dhash"] if isinstance(row.get("dhash"), int) else None
            if not Path(path).is_file() or code is not None and near.near(code):
                continue
            item = self.photo_item(path) or {"path": path, "key": None, "blob": None, "dhash": code, "w": row.get("w"), "h": row.get("h"), "score": None}
            if item["score"] is None and isinstance(row.get("score"), (int, float)):
                item["score"] = float(row["score"])
            if code is not None:
                near.add(code)
            tags = dict.fromkeys(filter(None, (self.norm_tag(t) for key in ("source_tags", "tags") if isinstance(row.get(key), list) for t in row[key])))
            item["from"] = {"site": site_host(row.get("start") or row.get("page")),
                            "tags": [{"name": t, "like": t in likes} for t in sorted(tags, key=lambda t: (t not in likes, not likes.get(t)))[:3]]}
            out.append(self.recent_add(item, ago=int((now - row["ts"]) // 60)))
        return {"items": out, "next": at if at < len(self.live_queue) else None, "weak": 0, "waiting": 0, "floor": 0,
                "bands": self.live_bands, "first": f"За сутки · {self.live_total}", "orders": ["new", "best", "low"], "live": now,
                "note": "" if out else "За это время новых фото нет. " + (
                    "Сбор идёт, появятся сами." if self.harvest_running() else "Сбор сейчас стоит: включите автопилот или нажмите «Качать отмеченные».")}

    def live_index(self, item):
        """Фото ещё не просканировано: посчитать признаки сейчас, чтобы оценка сразу пошла в учёбу."""
        try:
            info = os.stat(item["path"])
        except OSError:
            return False
        row, found, _error = safe_extract((item["path"], info.st_size, int(info.st_mtime)))
        if found is None:
            return False
        feats, hsh, w, h = found
        blob, db = pack(feats), self.app.store.db
        if not item.get("copy"):                  # копии из папки отобранного в галерею не записываем
            with db:
                db.execute("INSERT OR REPLACE INTO photos VALUES(?,?,?,?,?,?,?,?,?)", (*row, FEATURE_VERSION, blob, hsh, w, h, None))
        item.update(key=file_key(row[1], row[2], row[0]), blob=blob, dhash=int(hsh, 16), w=w, h=h)
        return True

    def refused_rows(self):
        """Что сборщик не стал скачивать: превью лежат рядом с базой. Уже разобранное вами не показываем."""
        folder = Path(self.app.db_path).parent / "refused"
        done, rows = set(self.app.store.get("refused_done") or []), {}
        try:
            lines = (folder / "list.jsonl").read_text(encoding="utf-8", errors="replace").splitlines()
        except OSError:
            return []
        for line in lines:
            try:
                row = json.loads(line)
                name, score = Path(str(row["f"])).name, float(row["score"])
                if name not in done and str(row["url"]).startswith(("http://", "https://")):
                    rows[name] = {**row, "f": name, "score": score, "path": str(folder / name)}
            except (ValueError, KeyError, TypeError):
                continue
        return list(rows.values())

    def low_list(self, at, band):
        """«Пропущенный топ»: всё, чему модель дала мало. Свои, отсеянные и даже не скачанные фото, лучшие сверху."""
        store, line = self.app.store, self.fresh_line()
        if not at:
            known, service = {r[0] for r in store.db.execute("SELECT dhash FROM ratings")}, tuple(excluded_prefixes(self.app))
            swept = {row[0]: row[2] for row in store.get("auto_swept") or []}
            rows = []
            for path, hsh in store.db.execute("SELECT path,dhash FROM photos WHERE feats IS NOT NULL AND ver=?", (FEATURE_VERSION,)):
                if hsh in known:
                    continue
                if path in swept:
                    rows.append((swept[path], "swept", path))
                elif not path.startswith(service) and path in self.scores:
                    rows.append((self.scores[path][0], "", path))
            rows += [(row["score"], "refused", row) for row in self.refused_rows()]
            rows = [r for r in rows if r[0] < line]
            steps = [line] + [x for x in (5, 4, 3) if x < line] + [0]
            self.low_bands = [{"key": f"{low}-{high}", "name": f"{low}–{high}" if low else f"ниже {high}",
                               "n": sum(low <= r[0] < high for r in rows)} for high, low in zip(steps, steps[1:])]
            low, high = next(([float(x) for x in b["key"].split("-")] for b in self.low_bands if b["key"] == band), (0.0, 99.0))
            self.low_queue = sorted((r for r in rows if low <= r[0] < high), key=lambda r: (-r[0], str(r[2])))
        out, near = [], HashIndex([i["dhash"] for i in self.recent_items.values() if i.get("dhash") is not None], self.rated_index())
        while at < len(self.low_queue) and len(out) < 30:
            score, kind, what = self.low_queue[at]
            at += 1
            if kind == "refused":
                item = {"path": what["path"], "score": score, "refused": what, "dhash": None} if Path(what["path"]).is_file() else None
            else:
                item = self.photo_item(what, near)
                if item:
                    item["score"] = score
            if item:
                out.append(self.recent_add(item, kind=kind, whole=kind == "refused" and what.get("kind") == "gallery"))
        return {"items": out, "next": at if at < len(self.low_queue) else None, "weak": 0, "waiting": 0, "floor": line,
                "bands": self.low_bands, "note": "" if out else "Здесь пусто: ничего с такими баллами нет."}

    def refused_done(self, item):
        done = self.app.store.get("refused_done") or []
        if item["refused"]["f"] not in done:
            self.app.store.put("refused_done", (done + [item["refused"]["f"]])[-20000:])

    def recent_photos(self, data):
        """Список фото для экрана и под каждым: сайт и теги."""
        page = self.recent_page(data)
        codes = {row["id"]: f"{item['dhash']:016x}" for row in page["items"]
                 if (item := self.recent_items.get(row["id"])) and item.get("dhash") is not None}
        origin = self.origins(codes.values())
        for row in page["items"]:
            if (self.recent_items.get(row["id"]) or {}).get("from"):
                row["from"] = self.recent_items[row["id"]]["from"]
            elif row["id"] in codes:
                row["from"] = origin[codes[row["id"]]]
            elif (self.recent_items.get(row["id"]) or {}).get("refused"):
                row["from"] = {"site": site_host(self.recent_items[row["id"]]["refused"].get("page")), "tags": []}
        return page

    def recent_page(self, data):
        """Недавно появившиеся фото, новые первыми: балл модели и ваша оценка, которую можно поставить или исправить."""
        at = data.get("from") if isinstance(data.get("from"), int) and data["from"] > 0 else 0
        db, service = self.app.store.db, tuple(excluded_prefixes(self.app))
        if isinstance(data.get("since"), (int, float)):      # «Качается сейчас» открыто: сколько прибавилось
            return {"items": [], "next": None, "n": len(self.live_rows(data["since"]))}
        if not at and not data.get("keep"):
            self.recent_items = {}
        fields = "SELECT path,size,mtime,feats,dhash,w,h FROM photos WHERE feats IS NOT NULL AND ver=? "
        kind, floor = data.get("kind"), self.smart_settings()["floor"]
        if kind in ("auto", "topdir"):
            return self.kept_list(kind, at, data)
        if kind == "live":
            return self.live_list(at, data)
        if self.model and self.scores and kind in ("low", "", None):
            return self.low_list(at, str(data.get("band") or "")) if kind == "low" else self.fresh_list(at, data)
        if kind == "low":
            return {"items": [], "next": None, "weak": 0, "waiting": 0, "floor": floor, "bands": [],
                    "note": "Нужен рейтинг: сначала обучите модель."}
        if kind in ("top", "doubt"):
            note, settings = "", self.smart_settings()
            saved, out = set(self.app.store.get("top_saved") or []), []
            mode, every = self.sure_mode() if kind == "top" else None, bool(data.get("all"))
            picked = [data.get(key) for key in ("site", "tag", "mine", "band") if data.get(key)]
            for item in itertools.islice(self.top_flow, TOP_SHOW) if at else self.top_items(kind == "doubt", data):
                item["sure"] = bool(mode) and not every and not data.get("band")      # «показать все» к проверке режима не относится
                self.grid_serial += 1
                self.recent_items[self.grid_serial] = item
                out.append({"id": self.grid_serial, "score": round(item["score"], 1), "mine": "",
                            "saved": f"{item['dhash']:016x}" in saved})
            hidden = next((b["n"] for b in self.top_bands if b["key"] == data.get("band")), 0) - len(out)
            if settings["variety"] and not at and hidden > 0 and 0 < len(out) < TOP_SHOW:
                note = f"Показано {len(out)}, скрыто похожих кадров тех же съёмок: {hidden}. Чтобы увидеть и их, снимите «без похожих»."
            elif not out and data.get("band") and self.scores:
                note = "Неоценённых фото с такими баллами здесь нет. Выберите другие баллы или «Топ-48»."
            elif not out and picked and self.scores:
                note = "С этим фильтром ничего не осталось." + (
                    " Поставьте «Показать все» или выберите другое." if kind == "top" and not every else "")
            elif not out and mode and self.scores:
                note = (f"🎯 Режим 95%: почти верных фото сейчас нет, проходят только верхние {mode['share']:.1%}. Найдите новые "
                        "(«Качать отмеченные») или выключите режим кнопкой выше.")
            elif not out and self.model and self.scores:
                note = ("Спорных фото сейчас нет." if kind == "doubt" else
                        f"В этой пачке 9–10 не найдено: ни у одного фото шанс понравиться не дотягивает до {settings['strict']}%. "
                        "Найдите новые («Качать отмеченные») или сдвиньте строгость влево.")
            return {"items": out, "next": at + TOP_SHOW if (picked or every) and len(out) == TOP_SHOW and kind == "top" else None,
                    "weak": 0, "waiting": 0, "floor": floor, "note": note, "sieve": self.top_sieve, "strict": settings["strict"], "variety": settings["variety"],
                    **({"bands": self.top_bands, "first": "🏆 Топ-48", "orders": ["best", "low"]}
                       if kind == "top" and self.top_bands else {}),
                    "sure": {**rule, "on": bool(mode), "now": self.top_total} if kind == "top" and (
                        rule := mode or sure_rule(self.app.store, self.model)) else None}
        if kind == "mine" and not at:             # ваши оценки, последние первыми; кнопки сверху: 🔥 👍 👌 👎
            last = dict(sorted(((h, (ts, score)) for h, score, ts in db.execute(
                "SELECT dhash,score,ts FROM ratings WHERE origin!='import' AND dhash IS NOT NULL ORDER BY ts")), key=lambda r: (-r[1][0], r[0])))
            marks = {h: self.recent_mark(score) for h, (_ts, score) in last.items()}
            band = data.get("band") if data.get("band") in dict(MARK_BANDS) else ""
            self.mine_queue = [h for h in last if not band or marks[h] == band]
            self.mine_bands = [{"key": key, "name": name, "n": sum(m == key for m in marks.values())} for key, name in MARK_BANDS]
            self.mine_copies = self.kept_copies()
        shown, out, weak, waiting, more = {i["dhash"] for i in self.recent_items.values()}, [], 0, 0, True
        # оценённое (и его копии) больше не показываем; исправить оценку можно в списке «Мои оценки»
        rated = self.rated_index() if kind != "mine" else None
        swept = (self.app.store.get("auto_swept") or [])[::-1] if kind == "swept" else []
        while more and len(out) < 30:
            if kind == "swept":                   # что умный режим отсеял сам
                wanted = swept[at:at + 30]
                rows = [(*r, row[2]) for row in wanted for r in db.execute(fields + "AND path=?", (FEATURE_VERSION, row[0]))]
            elif kind == "mine":
                wanted = self.mine_queue[at:at + 30]
                rows = [(*r, None) for h in wanted for r in db.execute(fields + "AND dhash=?", (FEATURE_VERSION, h))]
            elif kind == "picked":                # последний отбор, лучшие первыми, за ним прежние
                codes, last = self.app.store.get("auto_picked") or [], (self.app.store.get("take_done") or {}).get("n", 0)
                wanted = (codes[len(codes) - last:] + codes[:len(codes) - last][::-1])[at:at + 30]
                rows = [(*r, None) for h in wanted for r in db.execute(fields + "AND dhash=? LIMIT 1", (FEATURE_VERSION, h))]
            else:
                wanted = db.execute(fields + "ORDER BY mtime DESC,path LIMIT 30 OFFSET ?", (FEATURE_VERSION, at)).fetchall()
                rows = [(*r, None) for r in wanted]
            at, more = at + 30, len(wanted) == 30
            for path, size, mtime, blob, hsh, w, h, old_score in rows:
                if kind not in ("swept", "mine") and path.startswith(service) or int(hsh, 16) in shown:
                    continue
                if rated is not None and rated.near(int(hsh, 16)):
                    continue
                mine = db.execute("SELECT score FROM ratings WHERE dhash=? ORDER BY ts DESC", (hsh,)).fetchone()
                guess = [old_score] if old_score is not None else self.scores.get(path)
                if not Path(path).is_file():
                    continue
                shown.add(int(hsh, 16))
                self.grid_serial += 1
                self.recent_items[self.grid_serial] = {"path": path, "key": file_key(size, mtime, path), "blob": blob,
                                                       "dhash": int(hsh, 16), "w": w, "h": h, "score": guess and guess[0]}
                copy = self.mine_copies.get(hsh) if kind == "mine" else None
                if copy and (mine[0] <= STRONG_MINUS or not copy.get("aside")):      # убранное без 👎 обратно не возвращаем
                    self.recent_items[self.grid_serial].update(copy)
                out.append({"id": self.grid_serial, "score": round(guess[0], 1) if guess else None,
                            "mine": self.recent_mark(mine[0]) if mine else ""})
        return {"items": out, "next": at if more else None, "weak": weak, "waiting": waiting, "floor": floor,
                **({"bands": self.mine_bands, "note": "Таких оценок нет."} if kind == "mine" else {})}

    def recent_mark(self, score):
        return "wow" if score >= 9.5 else "like" if score >= STRONG_PLUS else "bad" if score <= STRONG_MINUS else "mid"

    def recent_rate(self, data):
        """Поставить или исправить оценку. Та же кнопка ещё раз возвращает то, что было до правки."""
        item, answer = self.recent_items.get(data.get("id")), data.get("answer")
        if item is None or answer not in self.VERSUS:
            return {"mine": "", "msg": "Список устарел, откройте его заново."}
        if item.get("refused"):                   # не скачано: 👎 и 👌 просто убирают из списка (🔥 и 👍 качает SiteBrowser.low)
            self.refused_done(item)
            return {"mine": answer, "msg": ""}
        if item.get("blob") is None and not self.live_index(item):
            return {"mine": "", "msg": "Этого файла уже нет или он не читается."}
        db = self.app.store.db
        if item.get("_mine") == answer:
            with db:
                db.execute("DELETE FROM ratings WHERE fkey=?", (item["key"],))
                db.executemany("INSERT OR REPLACE INTO ratings VALUES(?,?,?,?,?,?,?,?,?,?)", item["_was"])
            item["_mine"] = ""
            self.dirty = True
            if item.get("aside"):
                self.put_aside(item)
                self.media_scan()
            was = item["_was"][0][3] if item["_was"] else None
            return {"mine": self.recent_mark(was) if was is not None else "", "msg": "Отменено."}
        item["_prior"] = prior_ratings(db, item)
        item.setdefault("_was", item["_prior"])
        add_rating(self.app.store, item, item["path"], self.VERSUS[answer], self.session, item["score"], "manual")
        item["_mine"] = answer
        self.dirty = True
        note = ""
        if item.get("sure"):
            sure_note(self.app.store, [f"{item['dhash']:016x}"])
        if answer != "bad":                       # отсеяли зря: фото возвращается на своё место
            swept = self.app.store.get("auto_swept") or []
            back = next((row for row in swept if row[0] == item["path"]), None)
            done = self.move_photos([(back[0], back[1])])[0] if back else []
            if done:
                item["path"] = done[0][1]
                self.app.store.put("auto_swept", [row for row in swept if row is not back])
                note = "Вернул фото на место."
        if item.get("copy") and (answer == "bad") != bool(item.get("aside")):
            if self.put_aside(item):              # 👎 в папке отобранного убирает копию, другая оценка возвращает
                note = "Убрал из папки." if item.get("aside") else "Вернул в папку."
                self.media_scan()
        self.autotrain()
        return {"mine": answer, "msg": note}

    def recheck(self, data):
        """Сетка сомнительных оценок. Показанные и не изменённые считаются подтверждёнными и не возвращаются."""
        db, store = self.app.store.db, self.app.store
        if data.get("done"):                      # «Остальное верно»; просто закрыть сетку — не подтверждение
            sure = store.get("confirmed") or []
            store.put("confirmed", (sure + [i["hash"] for i in self.check_items.values()])[-5000:])
        self.check_items, out = {}, []
        sure = set(store.get("confirmed") or [])
        todo = [h for h in store.get("suspects") or [] if h not in sure][:SUSPECTS * 3]
        for hsh in todo:
            rows = db.execute("SELECT score FROM ratings WHERE dhash=? ORDER BY ts DESC", (hsh,)).fetchall()
            path = self.photo_file(hsh)
            if not rows or path is None:
                continue
            self.grid_serial += 1
            self.check_items[self.grid_serial] = {"path": path, "hash": hsh}
            out.append({"id": self.grid_serial, "like": rows[0][0] >= LIKE_LINE})
            if len(out) >= 12:
                break
        return {"items": out, "msg": "" if out else
                "Сомнительных оценок нет. Новые появятся после полного обучения («Обучить»)."}

    def flip(self, data):
        """Исправить свою оценку на противоположную; второе нажатие возвращает прежнюю."""
        item = self.check_items.get(data.get("id")) if isinstance(data.get("id"), int) else None
        if item is None:
            return {"msg": "Это фото уже ушло с экрана."}
        db = self.app.store.db
        with db:
            if item.get("old"):
                db.executemany("UPDATE ratings SET score=?,session=?,ts=?,origin=? WHERE fkey=?", item.pop("old"))
            else:
                item["old"] = db.execute("SELECT score,session,ts,origin,fkey FROM ratings WHERE dhash=? ORDER BY ts DESC",
                                         (item["hash"],)).fetchall()
                score = self.GRID_DISLIKE if item["old"][0][0] >= LIKE_LINE else self.GRID_LIKE
                db.execute("UPDATE ratings SET score=?,session=?,ts=?,origin='manual' WHERE dhash=?",
                           (score, self.session, time.time(), item["hash"]))
        like = db.execute("SELECT score FROM ratings WHERE dhash=? ORDER BY ts DESC",
                          (item["hash"],)).fetchone()[0] >= LIKE_LINE
        return {"like": like, "changed": "old" in item,
                "msg": "Исправлено на " + ("👍" if like else "👎") if "old" in item else "Вернул прежнюю оценку."}

    def best_download(self, data):
        """Выбранные фото: копия в NEIRO_Best и лайк (9). Невыбранные становятся дизлайком, только если
        человек сам включил rest_bad (вес ниже обычного, как в быстрой сетке)."""
        saved, failed = 0, []
        for number in data.get("chosen") or []:
            item = self.best_items.get(number) if isinstance(number, int) else None
            if item is None or item.get("_grabbed"):
                continue
            try:
                self.grab_item(item)
                saved += 1
            except OSError as exc:
                failed.append(f"{Path(item['path']).name}: {exc}")
        disliked = 0
        if data.get("rest_bad") and not failed:
            for number in data.get("shown") or []:
                item = self.best_items.get(number) if isinstance(number, int) else None
                if item is None or item.get("_grabbed"):
                    continue
                item["_prior"] = prior_ratings(self.app.store.db, item)
                add_rating(self.app.store, item, item["path"], self.GRID_DISLIKE, self.session, item["score"], "grid")
                disliked += 1
                self.rated += 1
                self.dirty = True
        if saved or disliked:
            self.autotrain()
        if failed:                                # страницу не листаем: можно повторить
            for number in [n for n, i in self.best_items.items() if i.get("_grabbed")]:
                self.best_items.pop(number)
            page = {"items": [{"id": n, "score": round(float(i["score"]), 1)} for n, i in self.best_items.items()]}
        else:
            page = self.best_grid(data)
        page["msg"] = " ".join(x for x in (
            f"Скачано {saved} фото в {self.app.best_dir}." if saved else "",
            f"Не понравилось: {disliked}." if disliked else "",
            "Не скопировано: " + "; ".join(failed[:3]) if failed else "", page.get("msg", "")) if x)
        return page

    def harvest_stop(self, who="остановлен вами"):
        if self.harvest_running():
            self.harvest["stopped"] = who         # ночью сам заново не начнётся
            self.harvest["proc"].terminate()
            self._kill_stray_harvesters()
            return "Сбор остановлен. Уже скачанное сохранено." + (
                f" Сам начну снова через {self.smart_settings()['hours']} ч; чтобы не качал совсем, выключите автопилот."
                if self.smart_on and self.smart_get().get("pilot") else "")
        if self._kill_stray_harvesters():
            return "Остановил сбор, оставшийся от прошлого запуска панели. Уже скачанное сохранено."
        return "Сбор сейчас не идёт."

    def _kill_stray_harvesters(self):
        """Остановить парсеры, запущенные этой же папкой данных, но потерянные панелью (только Linux /proc)."""
        mine = str(Path(self.app.db_path).parent / "harvest_live.json")
        killed = 0
        try:
            entries = os.listdir("/proc")
        except OSError:
            return 0
        for entry in entries:
            if not entry.isdigit() or int(entry) == os.getpid():
                continue
            try:
                cmd = Path(f"/proc/{entry}/cmdline").read_bytes().split(b"\0")
            except OSError:
                continue
            args = [c.decode("utf-8", "replace") for c in cmd]
            if any(a.endswith("neiro_harvest.py") for a in args) and mine in args:
                try:
                    os.kill(int(entry), signal.SIGTERM)
                    killed += 1
                except OSError:
                    pass
        return killed

    def harvest_tail(self):
        try:
            text = Path(self.harvest["log"]).read_text(encoding="utf-8", errors="replace")
        except (OSError, TypeError, KeyError):
            return ""
        lines = [x.strip() for x in text.splitlines() if x.strip()]
        return lines[-1][:160] if lines else ""

    def tags_find(self, data):
        """Найти теги раздела (без скачивания фото): список появится с галочками в карточке."""
        if self.harvest_running():
            return "Сейчас идёт другой сбор. Дождитесь окончания или нажмите «Остановить»."
        link = str(data.get("links", "")).split()[:1]
        if not link or not link[0].startswith(("http://", "https://")):
            return "Вставьте ссылку на раздел с тегами, например https://сайт/tag/ (в поле выше)."
        script = Path(__file__).resolve().parent / "neiro_harvest.py"
        if not script.is_file():
            return "Не найден neiro_harvest.py рядом с панелью. Выполните git pull."
        folder = Path(self.app.db_path).parent
        (folder / "logs").mkdir(parents=True, exist_ok=True)
        log_path, target = folder / "logs" / "harvest.log", folder / "tags.json"
        command = [sys.executable, "-u", str(script), link[0], "--list-tags", "--out-json", str(target)]
        log = open(log_path, "w", encoding="utf-8")
        try:
            proc = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT)
        finally:
            log.close()
        self.harvest = {"proc": proc, "log": log_path, "count": 0, "links": 1,
                        "kind": "tags", "tags_file": target}
        return "Ищу теги в этом разделе… это быстро, фото не скачиваются."

    def harvest_state(self):
        """Статус сбора; по окончании сам запускает скан, чтобы новая папка появилась в списке."""
        if not self.harvest and not self.harvest_running():   # подхватить сбор прошлой панели
            text = " ".join(x for x in (self.harvest_last, self.thumbs_state()) if x)
            return {"running": False, "text": text, "card": self.harvest_card({}, False)}
        if self.harvest_running():
            live, tags = self.harvest_live(), self.harvest.get("kind") == "tags"
            return {"running": True, "text": live or self.harvest_tail() or "запускаю…",
                    "card": self.harvest_card(self.harvest.get("numbers") or {} if live else {}, not tags)}
        code = self.harvest["proc"].returncode
        summary = self.harvest_live()
        tail = self.harvest_tail()
        if self.harvest.get("kind") == "tags":
            target = self.harvest.get("tags_file")
            self.harvest = None
            try:
                saved = json.loads(Path(target).read_text(encoding="utf-8"))
                self.tag_list, self.tags_rev = list(saved.get("tags", []))[:5000], self.tags_rev + 1
            except (OSError, ValueError, TypeError):
                self.tag_list = []
            text = (f"Найдено тегов: {len(self.tag_list)}. Отметьте нужные и нажмите «Собрать выбранные»."
                    if self.tag_list else "Теги не найдены: " + (tail or "страница не отдала ссылки на теги."))
            return {"running": False, "text": text, "card": self.harvest_card({}, False)}
        after = self.harvest.get("after", False)
        self.harvest_note(self.harvest_read(), time.time())
        self.harvest = None
        self.done = ("✅ Сбор фото завершён. " if code == 0 else "⚠ Сбор фото завершился с ошибкой. ") + \
                    (summary or tail) + " Ищу новые фото в галерее…"
        self.harvest_last = (f"Последний сбор, закончился {day_time(time.time())}: " + (summary or tail)) if (summary or tail) else ""
        if self.circle_get().get("state") == "harvest":
            self.circle_set(state="colab")
        self.start("scan")
        if after:
            self.after_harvest = True             # после скана: рейтинг + архив миниатюр для Colab
            self.start("scores")
        return {"running": False, "text": self.done, "card": self.harvest_card({}, False)}

    def thumbs_state(self):
        proc = self.thumbs_proc
        if proc is None:
            return ""
        try:
            lines = [x for x in (Path(self.app.db_path).parent / "logs" / "thumbs.log").read_text(
                encoding="utf-8", errors="replace").splitlines() if x.strip()]
        except OSError:
            lines = []
        last = lines[-1].strip()[:140] if lines else ""
        if proc.poll() is None:
            return "🗜 Готовлю архив для Colab… " + last
        if proc.returncode == 0:
            return ("✅ Архив для Colab готов: " + str(self.thumbs_out) +
                    ". Загрузите его в Google Диск (с заменой) и запустите блокнот NEIRO_vectors.")
        return "⚠ Архив для Colab не собран: " + last

    def harvest_read(self):
        try:
            return json.loads(Path(self.harvest["live"]).read_text(encoding="utf-8"))
        except (OSError, ValueError, TypeError, KeyError):
            return {}

    def harvest_waiting(self, now):
        """Сбор ещё идёт, а скачанного уже набралось: пора показать его панели и нейросети, не дожидаясь конца."""
        if not self.harvest or self.harvest.get("kind") == "tags" or not self.harvest_running():
            return False
        then, had = self.harvest.setdefault("scanned", (now, 0))
        if now - then < SCAN_EVERY:
            return False
        saved = sum(row.get("saved", 0) for row in self.harvest_read().get("sites", {}).values())
        if saved - had < (SCAN_FROM if now - then < 2 * SCAN_EVERY else 1):
            return False
        self.harvest["scanned"] = (now, saved)
        return True

    def harvest_note(self, live, now):
        """Сбор закончился: записать итог; ночью и у автопилота сразу назначить следующий, пока есть что собирать."""
        rows = list(live.get("sites", {}).values())
        total = lambda *keys: sum(row.get(key, 0) for row in rows for key in keys)
        stopped = self.harvest.get("stopped")
        self.harvest_log_add(live, now, stopped)
        night, state = self.night(), self.smart_get()
        at_night = night.get("stage") == "look"
        if not self.smart_on or not (at_night or state.get("pilot")):
            return
        if stopped:                               # вы остановили: следующий через паузу из настроек; ночь: сразу после неё
            if stopped == "остановлен вами":
                self.smart_set(dry=NIGHT_DRY)
            elif state.get("pilot"):
                self.smart_set(harvest_next=now)
            return
        enough = total("saved") >= max(20, 0.1 * (live.get("target") or 0))
        # сайт просил подождать или пропала связь: это не «новое кончилось», попробуем позже
        trouble = not enough and (live.get("asked", 0) >= 5 or total("errors") > max(10, total("saved")))
        dry = 0 if enough else (night if at_night else state).get("dry", 0) + (not trouble)
        if at_night:
            self.app.store.put("night", {**night, "dry": dry})
        else:
            self.smart_set(dry=dry)
        if dry < NIGHT_DRY:
            self.smart_set(harvest_next=min(state.get("harvest_next", 0), now + (6 if trouble else 1) * NIGHT_REST))

    def judge_load(self, live=None):
        """Нейросеть сборщика: (секунд на фото, доля времени в работе, фото сразу) или None, если данных мало."""
        try:
            live = live or self.harvest_read()
            spent, count, wall, crowd = (list(live.get("judge") or (0, 0, 0)) + [1])[:4]
        except (OSError, ValueError, TypeError, KeyError, AttributeError):
            return None
        return (spent / count / crowd, min(1.0, spent / wall / crowd), crowd) if count >= 10 and wall > 0 else None

    def judge_busy(self, now):
        """Сборщик загрузил нейросеть отбором: остальной просмотр ждёт. Если он сам ждёт сайт, телефон не простаивает."""
        if not self.harvest_running() or now >= (self.harvest or {}).get("judge_until", 0):
            return False
        load = self.judge_load()
        return load is None or load[1] >= 0.5

    def harvest_numbers(self):
        """Живые числа сбора: скачано, цель, фото в минуту, сколько минут осталось."""
        live = self.harvest_read()
        if not live:
            return {}
        rows, now = live.get("sites", {}).values(), time.time()
        saved, looked, refused = (sum(row.get(key, 0) for row in rows) for key in ("saved", "looked", "refused"))
        samples = self.harvest.setdefault("samples", [])
        if self.harvest.get("run") != live.get("started") or (samples and saved < samples[-1][1]):
            samples.clear()                      # другой запуск / сброс счётчика: старые точки не смешиваем
            self.harvest["run"] = live.get("started")
        samples.append((now, saved))
        while len(samples) > 2 and now - samples[0][0] > 120:
            samples.pop(0)
        rate, spent = 0.0, now - live.get("started", now)
        over = self.harvest["proc"].poll() is not None
        if len(samples) >= 2 and samples[-1][0] - samples[0][0] >= 5 and not over:
            rate = (samples[-1][1] - samples[0][1]) / (samples[-1][0] - samples[0][0]) * 60
        elif spent > 5:
            rate = saved / spent * 60            # в начале и в итоге: средняя за весь сбор
        target, rate = int(live.get("target") or 0), max(0.0, rate)
        return {"live": live, "saved": saved, "target": target, "rate": rate, "looked": looked, "refused": refused,
                "minutes": (target - saved) / rate if rate > 0 and target > saved and not over else None}

    def harvest_runs(self):
        return [r for r in self.app.store.get("harvest_log") or [] if isinstance(r, dict) and r.get("start")]

    def harvest_log_add(self, live, end, stopped=""):
        """Записать сбор в журнал (один раз): из него утренний отчёт, счётчик за день и «Прошлые сборы»."""
        runs = self.harvest_runs()
        self.site_counts(live, end)
        if not live.get("started") or any(r["start"] == live["started"] for r in runs):
            return
        rows = list(live.get("sites", {}).values())
        total = lambda *keys: sum(row.get(key, 0) for row in rows for key in keys)
        judge = (list(live.get("judge") or [0, 0, 0]) + [1])[:4]
        runs.append({"start": live["started"], "end": end, "saved": total("saved"), "looked": total("looked"),
                     "refused": total("refused"), "blind": total("trusted"), "known": total("skipped", "duplicates"), "asked": live.get("asked", 0),
                     "busy": judge[0] / (judge[3] or 1), **({} if live.get("done") or stopped else {"cut": True}),
                     **({"stopped": stopped} if stopped else {})})
        self.app.store.put("harvest_log", runs[-100:])

    def harvest_missed(self):
        """Телефон выключился посреди сбора или тот закончился без панели: записать его, чтобы счёт за день сошёлся."""
        try:
            path = Path(self.app.db_path).parent / "harvest_live.json"
            live = json.loads(path.read_text(encoding="utf-8"))
            if isinstance(live, dict) and not _harvest_module().pid_alive(live.get("pid") or 0):
                self.harvest_log_add(live, path.stat().st_mtime)
        except (OSError, ValueError, TypeError, AttributeError, KeyError):
            pass

    def harvest_card(self, numbers, running):
        """Строки под кнопкой автопилота: что качается сейчас и сколько скачано сегодня. И прошлые сборы с датами."""
        runs, now = self.harvest_runs(), time.time()
        midnight = time.mktime((*time.localtime(now)[:3], 0, 0, 0, 0, 0, -1))
        today = [r for r in runs if r["end"] >= midnight]
        # сбор, который оборвал Android, в журнал попадает не всегда, а скачанные им файлы на месте
        done = max(sum(r["saved"] for r in today) + (numbers.get("saved", 0) if running else 0), self.fresh_files(midnight))
        seen, good = self.fresh_good(midnight) if done else (0, 0)
        day = f"Сегодня скачано: {done}." + (f" Ещё не оценённых вами проверено моделью: {seen}, из них 8/10 и выше: {good}." if seen else "")
        if running and numbers:
            last = self.harvest_recent(numbers["live"])
            if last:                              # то же число, что в разборе ниже, а не за другие две минуты
                rate = sum(row.get("saved", 0) for row in last["sites"].values()) / last["minutes"]
                numbers = {**numbers, "rate": rate, "minutes": (numbers["target"] - numbers["saved"]) / rate
                           if rate > 0 and numbers["target"] > numbers["saved"] else None}
            left, trusted = numbers["minutes"], sum(row.get("trusted", 0) for row in numbers["live"].get("sites", {}).values())
            text = (f"⬇ Качаю: {numbers['saved']}" + (f" из {numbers['target']}" if numbers["target"] else "")
                    + (f" · {numbers['rate']:.0f} фото в минуту" if numbers["rate"] >= 0.5 else "") + (f" · осталось {how_long(left * 60)}" if left is not None and left < 48 * 60 else "")
                    + (f"\nМодель посмотрела {numbers['looked']}, не понравилось {numbers['refused']}." if numbers["looked"] else "")
                    + (f" Без просмотра, съёмками целиком, взято {trusted}." if trusted else "")
                    + (f"\nВаши оценки сборщик учёл до: {day_time(numbers['live'].get('taught') or numbers['live']['model'])}." if numbers["live"].get("model") else "")
                    + f"\nНачал {day_time(numbers['live'].get('started', now))}. {day}" + self.harvest_brake(numbers))
        elif running:
            text = "⏳ Сбор запускается: готовлю модель и открываю сайты…" + (f"\n{day}" if done else "")
        elif runs:
            last = runs[-1]
            text = (f"Сейчас не качаю. Последний сбор: {day_time(last['end'])}, скачано {last['saved']}."
                    + (f"\n{day}" if today else "\nСегодня ещё не качал."))
        else:
            text = ""
        return {"text": text, "nums": {"rate": round(numbers["rate"]) if running and numbers else None, "day": done, "good": good, "seen": seen},
                "share": min(1.0, numbers["saved"] / numbers["target"]) if running and numbers.get("target") else None,
                "past": [f"{day_time(r['start'])}, {how_long(r['end'] - r['start'])}: скачано {r['saved']}"
                         + (f", отсеяно {r['refused']}" if r.get("refused") else "")
                         + (", оборвался" if r.get("cut") else f", {r['stopped']}" if r.get("stopped") else "")
                         for r in reversed(runs[-10:])]}

    WHY_LAST, GOAL_RATE = 300, 150       # по скольким последним секундам судим о скорости; быстрее этого объяснять нечего

    def harvest_recent(self, live):
        """Что изменилось за последние минуты сбора: {время, встречено, по сайтам}. None: сбор только начался."""
        now, points = time.time(), self.harvest.setdefault("points", [])
        if points and points[0][1].get("started") != live.get("started"):
            points.clear()
        if not points:                            # панель открыли посреди сбора: считаем с его начала
            points.append((live.get("started", now), {"started": live.get("started")}))
        if now - points[-1][0] >= 20:
            points.append((now, live))
        while len(points) > 2 and now - points[1][0] >= self.WHY_LAST:
            points.pop(0)
        then, old = points[0]
        if now - then < 60 or not live.get("time"):
            return None
        less = lambda new, was: {k: max(0, v - (was or {}).get(k, 0)) for k, v in new.items() if isinstance(v, (int, float))}
        return {"minutes": (now - then) / 60, "time": less(live["time"], old.get("time")),
                "sites": {name: less(row, (old.get("sites") or {}).get(name)) for name, row in live.get("sites", {}).items()},
                "net": {host: [max(0, a - b) for a, b in zip(row, (old.get("net") or {}).get(host) or [0] * len(row))]
                        for host, row in (live.get("net") or {}).items()}}

    def harvest_brake(self, numbers):
        """Почему сбор не быстрее: на что уходит время, что встречается, какие сайты тормозят и что с этим делать."""
        live = numbers["live"]
        if live.get("full"):
            return "\n\n⛔ В телефоне меньше 2 ГБ свободно: сбор остановлен. Освободите место: «Уборка папки» или удалите лишнее."
        last = self.harvest_recent(live)
        if last is None:
            return ""
        total = lambda key: sum(row.get(key, 0) for row in last["sites"].values())
        rate = total("saved") / last["minutes"]
        if rate >= self.GOAL_RATE:
            return ""
        wall = max(1.0, last["time"].get("wall", 0))
        judge, site = (min(1.0, last["time"].get(key, 0) / wall) for key in ("judge", "site"))
        pause, answer = (sum(row[i] for row in last["net"].values()) for i in (1, 2))
        asks, size, body = (sum(row[i] for row in last["net"].values() if len(row) > i) for i in (0, 3, 4))
        pause_share = site * pause / max(0.1, pause + answer)
        known, looked, refused, saved = total("skipped") + total("duplicates"), total("looked"), total("refused"), total("saved")
        met = known + refused + saved + total("small") + total("errors")
        load = self.judge_load(live)
        parts = [(judge, "🧠 нейросеть смотрит фото"), (site - pause_share, "🌐 сайты отвечают"),
                 (pause_share, "⏸ паузы между запросами"), (1 - judge - site, "⚙ телефон разбирает файлы")]
        lines = [f"🐢 Почему {rate:.0f} в минуту, а не {self.GOAL_RATE}. Последние {last['minutes']:.0f} мин:",
                 "Время: " + ", ".join(f"{name} {part:.0%}" for part, name in sorted(parts, reverse=True) if part >= 0.03) + "."]
        if met >= 20:
            bits = ((known, "уже есть у вас"), (refused, "не в вашем вкусе"), (total("small"), "мелкие"), (total("errors"), "ошибки"), (saved, "скачано"))
            lines.append("Из 100 встреченных: " + ", ".join(f"{name} {100 * n / met:.0f}" for n, name in bits if n) + ".")
        if asks >= 10:
            lines.append(f"Интернет: {size / 1e6 / last['minutes'] / 60:.2f} МБ/с, запросов в минуту {asks / last['minutes']:.0f}, на один {answer / asks:.1f} с, "
                         + ("из них почти всё качается сам файл." if body > 0.7 * answer else "почти всё это время сайт молчит." if body < 0.3 * answer else
                            f"из них файл качается {body / asks:.1f} с."))
        rows = sorted(last["sites"].items(), key=lambda kv: -kv[1].get("saved", 0))[:5]
        if rows:
            told = []
            for name, row in rows:
                net, seen = last["net"].get(name) or [0] * 4, row.get("skipped", 0) + row.get("duplicates", 0)
                extra = [f"повторов {seen / (seen + row.get('looked', 0) + row.get('trusted', 0)):.0%}"] if seen >= 10 else []
                extra += [f"отвечает {net[2] / net[0]:.1f} с"] if net[0] >= 3 else []
                extra += ["просит делать паузы"] if name in (live.get("slow") or {}) else []
                if row.get("saved", 0) < last["minutes"] / 2:
                    extra += self.why_nothing((live.get("sites") or {}).get(name) or {})
                told.append(f"{name} {row.get('saved', 0) / last['minutes']:.0f}/мин" + (f" ({', '.join(extra)})" if extra else ""))
            lines.append("Сайты: " + "; ".join(told) + ".")
        lanes = live["time"].get("lanes")
        strong = self.judge_net() == "emb"
        if load or lanes:
            lines.append((f"Потоков: {lanes}. " if lanes else "") + (f"Судит {'сильная' if strong else 'быстрая'} нейросеть: "
                         f"{load[0]:.1f} с на фото, занята {load[1]:.0%}." if load else ""))
        lines += [line for line in [strong and self.fast_line()] if line]
        late = self.late_site(last["net"]) if site - pause_share >= 0.25 else ""
        advice = [late] if late else []
        if known > 3 * max(looked, 20):
            advice.append("почти всё на этих ссылках у вас уже есть. Ищу новое глубже и в тегах по вашему вкусу, но новые сайты помогут больше всего")
        if judge >= 0.4:
            each = f" ({load[0]:.1f} с на фото)" if load else ""
            if self.judge_net() == "emb" and Path(self.app.vision_model).is_file():
                advice.append(f"судит сильная, медленная нейросеть{each}. Не выключайте умный режим: он сам готовит быструю и перезапустит сбор")
            else:
                advice.append(f"нейросеть не успевает{each}. Зарядка, прохладный телефон, закрытые приложения")
            if not self.smart_settings()["bulk"]:
                advice.append("включите в настройках поиска «Брать понравившиеся съёмки целиком»")
        if live.get("slow"):
            advice.append("сайт просит делать паузы (" + ", ".join(list(live["slow"])[:3]) + "). Быстрее с него нельзя, добавьте другие")
        elif pause_share >= 0.3 and live.get("speed") != "max":
            advice.append("поставьте скорость «🚀 Быстро»" if live.get("speed") == "polite" else
                          "добавьте ещё сайты: они качаются одновременно, а паузы у каждого свои")
        if site - pause_share >= 0.3 and asks and not late:
            advice.append(f"сайты отвечают за {answer / asks:.1f} с. Проверьте интернет и VPN, добавьте ещё сайты")
        if 1 - judge - site >= 0.5:
            advice.append("процессор занят файлами. Закройте другие приложения, обучение и ночной режим лучше не запускать вместе со сбором")
        if looked >= 40 and refused > 0.7 * looked:
            advice.append("на этих ссылках мало вашего: модель отсеивает больше двух третей. Возьмите теги, которые вы чаще лайкаете")
        lines += [f"➡ {n}) {text[0].upper()}{text[1:]}." for n, text in enumerate(advice[:3], 1)]
        return "\n\n" + "\n".join(lines)

    @staticmethod
    def why_nothing(row):
        """Почему с сайта почти ничего нет, по счётчикам всего сбора: одна причина или пусто."""
        get = lambda key: row.get(key, 0)
        known = get("skipped") + get("duplicates")
        if get("robots") and get("robots") >= get("pages"):
            return ["запрещает программам сюда заходить"]
        if get("errors") >= 3 and get("errors") >= get("saved"):
            return [f"ошибок {get('errors')}: не отвечает или не пускает"]
        if known >= 10:
            return []                             # доля повторов уже показана
        if get("small") >= 5 and get("small") > get("saved"):
            return [f"фото мелкие: {get('small')}"]
        if get("refused") >= 5 and get("refused") > get("saved"):
            return [f"не в вашем вкусе: {get('refused')}"]
        rest = [(get("errors"), "ошибок"), (get("refused"), "не в вашем вкусе"), (get("small"), "мелких"), (known, "уже есть")]
        if not get("saved") and get("pages") >= 3 and any(n for n, _name in rest):
            return [f"открыл страниц {get('pages')}: " + ", ".join(f"{name} {n}" for n, name in rest if n)]
        return [] if get("saved") else [f"открыл страниц {get('pages')}, фото не нашёл"] if get("pages") >= 3 else ["ещё не дошла очередь"]

    def late_site(self, net):
        """Сайт вдруг отвечает в разы дольше обычного или дольше соседей: сам сайт или связь с ним (VPN)."""
        store, now = self.app.store, time.time()
        pace = {host: row[2] / row[0] for host, row in net.items() if row[0] >= 8}
        usual = store.get("site_usual") or {}
        slow = max(pace, key=pace.get, default=None)
        text = ""
        if slow and pace[slow] >= 3:
            near = min(pace, key=pace.get)
            if pace[slow] >= 3 * usual.get(slow, 1e9):
                text = f"{slow} отвечает за {pace[slow]:.1f} с, а обычно за {usual[slow]:.1f} с"
            elif pace[slow] >= 3 * pace[near]:
                text = f"{slow} отвечает за {pace[slow]:.1f} с, а {near} за {pace[near]:.1f} с"
        if pace and now - self._usual_ts >= 300:
            self._usual_ts = now                  # обычным считаем лучшее, что видели; со временем понемногу забываем
            usual.update({host: round(min(v, usual.get(host, v) * 1.02), 2) for host, v in pace.items()})
            store.put("site_usual", dict(list(usual.items())[-300:]))
        return text and text + ". Похоже, плохая связь именно с ним: включите или смените VPN и сравните"

    def probe(self, links):
        """Годятся ли ссылки: сеть в своём потоке, ответы ложатся в self.probes, страница «Сайты» их подхватывает."""
        links = list(dict.fromkeys(links))[:60]
        self.probes.update(dict.fromkeys(links))
        threading.Thread(target=self.run_probe, args=(self.probes, links), daemon=True).start()

    @staticmethod
    def run_probe(found, links):
        """Разные сайты проверяются одновременно, ссылки одного сайта по очереди, с паузой."""
        harvest, sites = _harvest_module(), {}
        for link in links:
            sites.setdefault(urlparse(link).netloc.lower(), []).append(link)

        def check(links):
            fetcher = harvest.Fetcher(0.5, bool(os.environ.get("NEIRO_TEST_LOCAL")), timeout=15.0)
            for link in links:
                try:
                    found[link] = harvest.probe(fetcher, link)
                except Exception as exc:
                    found[link] = {"mark": "bad", "text": f"не получилось проверить: {type(exc).__name__}"}
            fetcher.close()
        for links in sites.values():
            threading.Thread(target=check, args=(links,), daemon=True).start()

    def counted(self, name, since, count):
        """Счётчик для экрана: пересчитывается раз в минуту, а после новых баллов чуть раньше. Обход всей базы на каждый опрос не нужен."""
        mark, now, old = self.scores_mark(), time.time(), self._counts.get(name)
        if not old or old[0] != since or now - old[2] > 60 or old[1] != mark and now - old[2] > (15 if self.later else 0):
            low, high = path_bounds(str(Path(self.app.source) / "Harvest") + "/")
            rows = self.app.store.db.execute("SELECT path FROM photos WHERE mtime>=? AND +path>=? AND +path<?", (since, low, high))
            self._counts[name] = old = (since, mark, now, count(rows))
        return old[3]

    def fresh_good(self, since):
        """Скачанные с этого времени: (сколько модель уже проверила, сколько из них 8/10 и выше)."""
        def count(rows):
            points = [self.scores[r[0]][0] for r in rows if r[0] in self.scores]
            return len(points), sum(p >= 7.5 for p in points)
        return self.counted(f"good{round((time.time() - since) / 86400)}", since, count)

    def fresh_files(self, since):
        """Сколько фото из папки сбора появилось с этого времени, считая и оценённые."""
        return self.counted("files", since, lambda rows: sum(1 for _ in rows))

    def scores_mark(self):
        return id(self.scores), len(self.scores)

    def harvest_live(self):
        """Подробности сбора одной строкой: всего, скорость, сколько осталось, по сайтам."""
        numbers = self.harvest_numbers()
        if not numbers:
            return ""
        live, saved, target, rate = (numbers[key] for key in ("live", "saved", "target", "rate"))
        self.harvest["numbers"] = numbers
        sites = live.get("sites", {})
        errors = sum(v.get("errors", 0) for v in sites.values())
        dups = sum(v.get("duplicates", 0) for v in sites.values())
        text = f"Скачано {saved}"
        if target:
            text += f" из {target}"
        text += f" · {rate:.0f} фото/мин"
        minutes = numbers["minutes"]
        if minutes is not None:
            text += f" · до цели ≈{minutes:.0f} мин" if minutes < 120 else f" · до цели ≈{minutes / 60:.1f} ч"
        text += f" · дублей {dups} · ошибок {errors}"
        if live.get("slow"):
            text += " · сайт просит помедленнее: " + ", ".join(
                f"{name.split(':')[0]} пауза {delay:g} с" for name, delay in list(live["slow"].items())[:3])
        if live.get("taste_error"):
            text += f" · ⚠ отбор по вкусу не запустился: {live['taste_error'][:120]}"
        skipped = sum(v.get("skipped", 0) for v in sites.values())
        if skipped:
            text += f" · знакомых пропущено сразу {skipped}"
        if live.get("taste"):
            looked, refused = (sum(v.get(k, 0) for v in sites.values()) for k in ("looked", "refused"))
            text += f" · модель посмотрела {looked}, не понравилось и не скачано {refused}"
            load = self.judge_load(live)
            if load:
                each, busy, crowd = load
                text += (f" · {each:.1f} с на фото" + (f" (сразу по {crowd})" if crowd > 1 else "")
                         + f", нейросеть занята {busy:.0%} времени: " + (
                             "предел в телефоне" if busy > 0.8 else "предел в сайте" if busy < 0.5 else "всё загружено ровно"))
        if len(sites) > 1:
            top = sorted(sites.items(), key=lambda kv: -kv[1].get("saved", 0))[:6]
            text += " | " + ", ".join(f"{name.split(':')[0]}: {v.get('saved', 0)}" for name, v in top)
        return text

    def state_label(self):
        if self.taking:
            return "Отбор лучших"
        if self.busy():
            return {"scan": "Сканирование", "vision": "Индексация", "vision-index": "Индексация",
                    "liked-search": "Индексация", "scores": "Подготовка рейтинга",
                    "pick": "Подготовка рейтинга", "take": "Отбор лучших", "save-best": "Подготовка рейтинга",
                    "train": "Обучение", "train-quick": "Быстрое обучение",
                    "self": "Обучение", "import": "Обучение"
                    }.get(self.job_act, "Работаю")
        return "Ошибка" if self.done.startswith("Ошибка") else "Готово"

    def status(self, data=None):
        self.collect()
        text, running = "", self.busy() or self.pending
        if self.busy():
            try:
                text = self.app.status_file.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError):
                pass
            text = text or "Работаю"
        elif running:
            text = "Обновляю баллы фото"
        text = self.taking or text
        waiting = [JOB_NAMES.get(a, a) for a, _extra in self.waiting]
        return {"job": text, "done": self.done, "state": self.state_label(),
                "running": "отбор лучших" if self.taking else JOB_NAMES.get(self.job_act, self.job_act) if running else "",
                "big": self.big_installed(), "third": self.third_installed(), "waiting": waiting, "harvest": self.harvest_state(), "circle": self.circle_text(),
                "smart": self.smart_info(), "night": self.night_info(), "taken": (self.app.store.get("take_done") or {}).get("ts", 0),
                "tags_rev": self.tags_rev, "home": self.home_info(),
                "tags": (self.tag_rows() if (data or {}).get("tags_rev") != self.tags_rev else None)}

    # ── очередь фото ──
    def refill(self):
        if self.mode in BROWSE_MODES:
            rows = browse_rows(self.app, self.mode, self.browse_pos, 60)
            if self.model:
                for row in rows:
                    apply_model(self.model, row)
            self.queue = rows
            return
        if self.mode == "liked":
            score_map = self.app.store.get("liked_search_scores", {}) or {}
            seen = set(self.app.store.get("liked_search_seen", []))
            rows = self.app.store.db.execute(
                "SELECT path,size,mtime,feats,dhash,w,h FROM photos WHERE feats IS NOT NULL AND ver=?",
                (FEATURE_VERSION,)).fetchall()
            items = []
            for path, size, mtime, blob, hsh, w, h in rows:
                entry = score_map.get(path)
                if not entry or path in seen or not Path(path).is_file():
                    continue
                if entry[1:] != [size, mtime]:
                    continue
                if entry[0] < self.min_score:
                    continue
                items.append({"path": path, "key": file_key(size, mtime, path),
                              "blob": blob, "dhash": int(hsh, 16),
                              "w": w, "h": h, "score": float(entry[0]),
                              "doubt": 0.0, "vision_score": float(entry[0])})
            items.sort(key=lambda item: -item["score"])
            self.queue = items[:60]
            if not self.queue:
                root = self.app.store.get("liked_only_folder")
                total = int(self.app.store.get("liked_search_total", 0) or 0)
                scored = len(score_map)
                eligible = [path for path, entry in score_map.items()
                            if entry and float(entry[0]) >= self.min_score]
                eligible_unseen = any(path not in seen for path in eligible)
                # Continue automatically only after the user has reviewed the
                # current batch's eligible results. If a batch has no matches,
                # pause instead of silently processing the entire gallery.
                if (root and scored < total and not self.done.startswith("Ошибка:")
                        and (scored == 0 or (eligible and not eligible_unseen))
                        and not self.busy()):
                    self.start("liked-search", ("--folder", root))
            return
        scope_focus = "" if (self.mode == "best" and self.best_scope == "gallery") else None
        with focus_scope(self.app, scope_focus):
            items = (list(all_photo_items(self.app)) if self.mode == "best"
                     else list(candidates(self.app)))
        self.scores_incomplete = False
        self.best_stats = None
        if self.mode == "best" and self.model:
            # Для глобального топа нельзя ранжировать случайные 500 кадров:
            # сначала считаем прогнозы для всего кэша в отдельном процессе.
            # Прогноз нужен только тем фото, которые можно показать: не оценённым, не пропущенным
            # и не копиям уже оценённого. Быстрое дообучение считает ровно их, поэтому «Лучшие»
            # больше не пустеют и не запускают лишний пересчёт после каждого дообучения.
            db0 = self.app.store.db
            rated_now = {r[0] for r in db0.execute("SELECT path FROM ratings WHERE path IS NOT NULL")}
            skipped_now = blocked_keys(self.app.store)
            near_rated = HashIndex(rated_hashes(self.app.store))
            items = [i for i in items if i["path"] not in rated_now and i["key"] not in skipped_now]
            items = [i for i, copy in zip(items, near_rated.near_many(i["dhash"] for i in items)) if not copy]
            missing = [i for i in items if i["path"] not in self.scores]
            if missing and len(missing) <= BEST_ONTHEFLY:
                for item in missing:                 # немного без прогноза: считаем сразу
                    apply_model(self.model, item)
                    self.scores[item["path"]] = (item["score"], item["doubt"])
                missing = []
            if missing:
                attempt = (self.model.d.get("stamp"), len(items))
                # Одна попытка на состояние: сбой не должен запускать задачи по кругу.
                if (not self.busy() and attempt != self.scores_attempt
                        and not self.done.startswith("Ошибка")):
                    self.scores_attempt = attempt
                    self.start("scores")
                self.scores_incomplete = True
                self.queue = []
                return
            for item in items:
                item["score"], item["doubt"] = self.scores[item["path"]]
        elif self.model:
            known = [i for i in items if i["path"] in self.scores]
            for item in known:
                item["score"], item["doubt"] = self.scores[item["path"]]
            if len(known) < 60:       # прогнозов по всей базе ещё нет:
                known = random.sample(items, min(500, len(items)))  # быстро
                for item in known:
                    apply_model(self.model, item)
            items = known
        else:
            for item in items:
                item["score"], item["doubt"] = 5.0, random.random()
        if self.mode in ("fix", "best") and self.model:
            db = self.app.store.db
            # Оценённые и пропущенные фото не возвращаются ни в этой сессии,
            # ни после перезапуска: память лежит в SQLite, а не в оперативной памяти.
            taken, self.queue = HashIndex(rated_hashes(self.app.store)), []
            rated_paths = {r[0] for r in db.execute(
                "SELECT path FROM ratings WHERE path IS NOT NULL")}
            skipped_keys = blocked_keys(self.app.store)
            ranked = sorted(items, key=lambda i: i["score"], reverse=True)
            # Режим «Лучшие» показывает только верх рейтинга; «спорные»
            # оставляет прежний порядок уверенных/неуверенных прогнозов.
            if self.mode == "best":
                # Техническое качество — только фильтр брака.
                ranked = [i for i in ranked
                          if technical_quality(unpack(i["blob"]), i["w"], i["h"])[0]
                          >= MIN_BEST_QUALITY]
                # Прогнозы модели сжаты к середине шкалы: «8/10» она почти не ставит,
                # а лучшие из уже показанных расходуются. Значимо ПОРЯДОК, не число.
                # Авто-режим показывает лучшие из оставшихся; порог — только если он выключен.
                if self.best_top:       # жёсткий отбор: только верх рейтинга, по всему списку (до исключения показанных)
                    ranked = ranked[:max(60, len(ranked) * self.best_top // 100)]
                fresh = [i for i in ranked if i["path"] not in self.seen_best
                         and i["path"] not in rated_paths and i["key"] not in skipped_keys]
                self.best_stats = {
                    "left": len(fresh),
                    "max": max((i["score"] for i in fresh), default=None),
                    "above": len([i for i in fresh if i["score"] >= self.min_score])}
                # В авто-цикле порог не нужен: этап «лучшие» всегда берёт топ по рейтингу
                if not self.best_auto and not getattr(self, "_auto_req", False):
                    ranked = [i for i in ranked if i["score"] >= self.min_score]
            deferred, picked = [], []
            for item in ranked:
                if item["key"] in skipped_keys:
                    continue
                if self.mode == "best" and (item["path"] in self.seen_best
                                            or item["path"] in rated_paths):
                    continue
                if not taken.near(item["dhash"]) and Path(item["path"]).is_file():
                    vec = EMB_VECS.get(item.get("dhash")) if self.mode == "best" else None
                    if vec is not None and any(float(vec.astype("float32") @ other) > SERIES_SIMILAR for other in picked):
                        deferred.append(item)     # почти тот же кадр из той же серии: позже, не подряд
                        continue
                    self.queue.append(item)
                    taken.add(item["dhash"])
                    if vec is not None:
                        picked.append(vec.astype("float32"))
                    if len(self.queue) == 60:
                        break
            for item in deferred:                 # если разнообразных не хватило, серия всё же показывается
                if len(self.queue) >= 60:
                    break
                self.queue.append(item)
        elif self.mode == "best":
            self.queue = []
        else:
            self.queue = build_queue(self.app, self.model, items=items)

    def reply(self, mode, msg="", min_score=None):
        self.collect()
        if self.light:                            # ручные инструменты закрыты: очередь фото и подробности сейчас никто не видит
            return {"light": True, "msg": msg}
        self.adopt_folders()
        auto = mode == "auto" or bool(getattr(self, "_auto_req", False))
        if auto:
            mode = self.auto_stage()
            if getattr(self, "_auto_last", None) != mode:
                self._auto_last = mode
                msg = msg or self.AUTO_TEXT[mode]
        if min_score is not None:
            try:
                next_min = max(0.0, min(10.0, float(min_score)))
                if next_min != self.min_score:
                    self.min_score = next_min
                    self.app.store.put("panel_min_score", next_min)
                    # Never reuse a queue built for the previous threshold.
                    self.queue = []
            except (TypeError, ValueError):
                pass
        if focus_is_special(self.app) and mode in ("teach", "fix", "best", "liked"):
            # Фото служебных папок не входят в индекс галереи: для них есть просмотр с оценкой.
            mode = "v_all"
            msg = msg or ("Это папка меток/служебная: показываю просмотр. Оценки сохраняются, "
                          "поиск «Оценивать/Лучшие» работает по основной галерее.")
        # новая модель готова: следующая очередь уже по её прогнозам
        if mode != self.mode:
            self.mode, self.queue, self.fresh = mode, [], False
            self.browse_pos = 0
            if mode == "teach":
                self.autotrain()              # накопленные в «Лучших» оценки учтутся сейчас
        elif self.fresh:
            self.fresh = False
            if mode not in BROWSE_MODES:      # позиция в просмотре не сбрасывается
                self.queue = []
        if not self.queue:
            self.refill()
            if (not self.queue and mode in ("teach", "fix") and self.model
                    and self.app.store.db.execute(
                        "SELECT 1 FROM offered WHERE kind IN ('seen','skip') LIMIT 1").fetchone()):
                # Раньше здесь молча начинался «новый круг», и уже показанные фото
                # возвращались. Теперь фото не повторяются, пока вы сами не попросите.
                msg = msg or ("Все подходящие фото уже показаны, повторов не будет. "
                              "Нажмите «Новый круг», чтобы вернуть пропущенные, "
                              "или смените папку/порог.")
        while self.queue and not Path(self.queue[0]["path"]).is_file():
            self.queue.pop(0)                 # файл пропал: показываем следующий
            if mode in BROWSE_MODES:
                self.browse_pos += 1
        if mode in BROWSE_MODES:
            self.browse_total = browse_total(self.app, mode)
        total = self.app.store.db.execute(
            "SELECT COUNT(*) FROM ratings").fetchone()[0]
        folder_counts = {name.casefold(): count for name, count in self.folder_rows}
        liked_count = folder_counts.get(self.app.public_liked.name.casefold(), 0)
        disliked_count = folder_counts.get(self.app.public_disliked.name.casefold(), 0)
        stats = (f"Оценок в базе: {total} · сегодня: {self.rated} · "
                 f"Liked: {liked_count} · Disliked: {disliked_count}")
        if mode == "liked":
            stats += " · отдельный профиль: только лайки"
        elif self.model:
            m = self.model.d["metrics"]
            full = [p for p in (self.app.store.get("train_history", []) or []) if not p.get("quick")]
            if full:                      # число из полного обучения: оно сопоставимо между собой
                stats += f" · класс {full[-1]['acc']:.0%} · ранжирование {full[-1]['pairs']:.0%} (полное обучение)"
            else:
                stats += f" · класс {m['acc']:.0%} · ранжирование {m['pairs']:.0%}"
        visual = self.app.store.get("vision_ranker")
        if visual and visual.get("model_id") == VisionEngine.MODEL_ID:
            vm = visual.get("metrics", {})
            if vm:
                stats += f" · визуальное ранжирование {vm.get('pairwise', 0):.0%}"
        item = None
        if self.queue:
            top = self.queue[0]
            self.counter += 1
            # Несколько последних id: запоздавший запрос картинки не получит 404.
            self.items[self.counter] = top
            for stale in [k for k in self.items if k <= self.counter - 16]:
                del self.items[stale]
            if mode not in BROWSE_MODES and mode != "liked":
                remember_shown(self.app.store, top)
            item = {"id": self.counter, "text": self.describe(top, mode)}
        if mode == "liked" and not item:
            total = int(self.app.store.get("liked_search_total", 0) or 0)
            scored = len(self.app.store.get("liked_search_scores", {}) or {})
            msg = msg or (f"Пока нет новых фото выше {self.min_score:.0f}/10. "
                          f"Визуально проверено {scored}/{total}. "
                          "Нажми «Искать по моим лайкам», чтобы проверить следующую партию.")
        elif mode == "best" and not self.model:
            msg = msg or "Сначала поставьте несколько своих оценок и обучите модель — тогда появится рейтинг лучших фото."
        elif mode == "best" and not item:
            where = "во всей галерее" if self.best_scope == "gallery" else (
                f"в папке «{self.app.focus}»" if self.app.focus else "во всей галерее")
            if self.busy():
                msg = msg or "Готовлю рейтинг фотографий в фоне (статус выше). Экран обновится сам."
            elif self.scores_incomplete:
                msg = msg or ("Рейтинг подготовлен не для всех фото. Дождитесь сканирования "
                              "или нажмите «Обучить».")
            else:
                st = getattr(self, "best_stats", None) or {}
                if st.get("left") == 0:
                    msg = msg or (f"Все подходящие фото {where} уже показаны или оценены. "
                                  "Оцените неоценённые (🎓) — модель станет точнее — или нажмите "
                                  "«Новый круг».")
                elif st.get("max") is not None and not self.best_auto:
                    msg = msg or (f"Нет фото {where} с прогнозом от {self.min_score:.1f}/10. "
                                  f"У оставшихся максимум {st['max']:.1f}/10 "
                                  f"({st['left']} фото). Снизьте порог или включите «Авто».")
                else:
                    msg = msg or (f"Нет фото {where} с прогнозом вкуса от {self.min_score:.1f}/10. "
                                  "Уменьшите порог или оцените ещё фотографии.")
        elif mode in BROWSE_MODES and not item:
            what = {"v_all": "фотографий", "v_liked": "понравившихся фото",
                    "v_disliked": "отклонённых фото"}[mode]
            where = f"в папке «{self.app.focus}»" if self.app.focus else "в галерее"
            msg = msg or (f"Нет {what} {where}." + (" Сканирование ещё идёт." if self.busy() else ""))
        info = self.train_info()
        warn = ""
        full_runs = [p for p in (self.app.store.get("train_history", []) or []) if not p.get("quick")]
        if full_runs:                      # сравниваем только полные обучения
            info["pairs"] = full_runs[-1]["pairs"]
        if self.model and info.get("pairs") is not None and info["pairs"] < 0.70:
            warn = (f"Модель пока слабая (ранжирование {info['pairs']:.0%}, 50% = случайно): "
                    "прогнозы ориентировочные, это не «объективная красота».")
        return {"mode": mode, "stats": stats, "msg": msg, "item": item, "train": info, "warn": warn,
                "vision": self.vision_info(), "health": self.health_info(),
                "tagstats": ({"text": "\n".join(x for x in (tag_text(self.tag_info()), self.site_text()) if x)}
                             if (self.tag_info() or {}).get("tagged_photos") else None),
                "autotrain": self.autotrain_info(),
                "coach": self.coach(info),
                "auto": self.auto_info(mode) if auto else None,
                "state": self.state_label(), "best_scope": self.best_scope,
                "best_auto": self.best_auto, "best_top": self.best_top,
                "source": {"label": self.app.focus or "Вся галерея",
                           "count": browse_total(self.app, "v_all"),
                           "broken": self.broken_count(),
                           "service": dict(getattr(self, "service_files", {}) or {}),
                           "special": focus_is_special(self.app)},
                "reviewed": self.reviewed,
                "folders": self.folders(), "focus_folders": self.focus_folders(),
                "special_folders": [(n, c) for n, c in self.folder_rows if is_special_folder(n)],
                "folder_counts": {name: count for name, count in self.folder_rows},
                "liked_folder_name": self.app.public_liked.name,
                "liked_folder_path": str(self.app.public_liked),
                "focus": self.app.focus, "min_score": self.min_score}

    def broken_count(self):
        """Файлы выбранной папки, которые Pillow не смог открыть (в списки не попадают)."""
        lo, hi = path_bounds(str(self.app.source / self.app.focus).rstrip("/") + "/")
        return self.app.store.db.execute(
            "SELECT COUNT(*) FROM photos WHERE feats IS NULL AND path>=? AND path<?",
            (lo, hi)).fetchone()[0]

    def tag_info(self):
        """Статистика тегов для панели (кэш 30 с). Заодно обновляет поправки за теги в прогнозе."""
        cache = self._tag_cache
        if cache is None or time.time() - cache[0] > 30:
            try:
                stats = tag_stats(self.app)
                refresh_tag_adjust(self.app.store, stats)
                cache = (time.time(), stats)
            except Exception:                      # теги не должны ломать показ фото
                cache = (time.time(), None)
            self._tag_cache = cache
        return cache[1]

    def tag_rows(self):
        """Список найденных тегов для галочек. Если вы уже оценивали фото с таким тегом — рядом ваша доля лайков."""
        try:
            norm = _harvest_module().clean_tag
        except Exception:
            norm = lambda text: str(text).casefold().strip()
        stats = self.tag_info() or {}
        rates, base = stats.get("rates", {}), stats.get("base")
        mine = self.liked_tags()
        rows = []
        for t in self.tag_list:
            name = t.get("name", "")
            taste = rates.get(norm(name))
            rows.append([name, t.get("url", ""), t.get("count"),
                         round(taste[0] * 100) if taste else None, taste[1] if taste else 0,
                         1 if taste and base is not None and taste[0] > base + 0.03 else 0,
                         1 if norm(name) in mine else 0])
        return rows

    def liked_tags(self):
        """Теги, которые вы сами отметили 💖 (по названию: работает и после нового «Найти теги», и на других сайтах)."""
        try:
            return set(self.app.store.get("liked_tags", []) or [])
        except Exception:
            return set()

    @staticmethod
    def norm_tag(name):
        try:
            return _harvest_module().clean_tag(name)
        except Exception:
            return str(name).casefold().strip()

    def tag_like(self, data):
        try:
            tag = self.tag_list[int(data.get("i"))]
        except (TypeError, ValueError, IndexError):
            return "Тег не найден. Нажмите «Найти теги» ещё раз."
        return self.toggle_tag(str(tag.get("name", "")))   # список не перерисовываем: сердечко меняется на месте

    def toggle_tag(self, name, url=""):
        key = self.norm_tag(name)
        if not key:
            return "У тега нет названия."
        mine = self.liked_tags()
        if key in mine:
            mine.discard(key)
            text = f"Тег «{name}» убран из любимых."
        else:
            mine.add(key)
            self.remember_tag_link(key, url)
            text = f"💖 Тег «{name}» в любимых (всего {len(mine)}). Кнопка «💖 Мои» выберет их для сбора."
        self.app.store.put("liked_tags", sorted(mine))
        return text

    def remember_tag_link(self, name, url):
        """Где этот тег открывается: чтобы любимый тег можно было посмотреть одним нажатием."""
        links = self.app.store.get("tag_links") or {}
        if name and url and links.get(name) != url:
            links.pop(name, None)
            links[name] = url
            self.app.store.put("tag_links", dict(list(links.items())[-500:]))

    def site_tags(self):
        """Адреса тегов, которые сборщик видел на ваших сайтах: {тег: адрес}; в _tag_files ещё и по сайтам."""
        if time.time() - self._tag_files[0] > 300:
            found, sites = {}, {}
            for path in sorted(Path(self.app.source).glob("Harvest/*/" + _harvest_module().TAG_LINKS)):
                try:
                    for name, url in json.loads(path.read_text(encoding="utf-8")).items():
                        if isinstance(url, str):
                            found[self.norm_tag(name)] = sites.setdefault(site_host(url), {})[self.norm_tag(name)] = url
                except (OSError, ValueError, AttributeError):
                    continue
            self._tag_files = (time.time(), found, sites)
        return self._tag_files[1]

    def fav_tags(self, _data=None):
        """Любимые 💖, затем теги, которые вы лайкаете чаще обычного: [{name, mine, rate, url}]."""
        stats, mine = self.tag_info() or {}, self.liked_tags()
        rates, base = stats.get("rates", {}), stats.get("base")
        links = dict(self.site_tags())
        links.update({self.norm_tag(t.get("name", "")): t.get("url", "") for t in reversed(self.tag_list)})
        links.update(self.app.store.get("tag_links") or {})
        taste = {t for t, r in rates.items() if base is not None and r[0] > base + 0.03 and r[2] > 0}
        order = sorted(mine | taste, key=lambda t: (t not in mine, -(rates[t][0] if t in rates else 0), t))
        return {"tags": [{"name": t, "mine": t in mine, "url": links.get(t, ""),
                          "rate": round(rates[t][0] * 100) if t in rates else None} for t in order[:60]]}

    def tag_fav(self, data):
        """💖 на странице тега в просмотре сайта."""
        return {"msg": self.toggle_tag(str(data.get("name", ""))[:60], str(data.get("url", ""))[:500]), **self.fav_tags()}

    def site_rates(self):
        """Вкус к сайтам: ({сайт: (доля 🔥 и 👍 со сглаживанием, оценено, понравилось)}, обычная доля или None)."""
        if time.time() - self._site_cache[0] > 30:
            db, cells = self.app.store.db, {}
            mine = dict(db.execute("SELECT dhash,score FROM ratings WHERE dhash IS NOT NULL ORDER BY ts"))
            for hsh, site in db.execute("SELECT dhash,site FROM photo_from"):
                if hsh in mine:
                    cell = cells.setdefault(site, [0, 0])
                    cell[0] += 1
                    cell[1] += mine[hsh] >= STRONG_PLUS
            total = sum(n for n, _good in cells.values())
            base = sum(good for _n, good in cells.values()) / total if total else None
            self._site_cache = (time.time(), {site: ((good + 10 * base) / (n + 10), n, good)
                                              for site, (n, good) in cells.items()}, base)
        return self._site_cache[1:]

    def site_text(self):
        """Строка «где вам нравится чаще» для блока тегов."""
        rates, base = self.site_rates()
        known = sorted(((rate, n, good, site) for site, (rate, n, good) in rates.items() if n >= SITE_MIN), reverse=True)
        return ("🌐 Сайты, сколько понравилось: " + ", ".join(
            f"{site} {good / n:.0%} ({good}/{n})" for _rate, n, good, site in known[:10]) + ".") if known else ""

    def fav_sites(self):
        """{сайт: отмечен ли вами 💖}: отмеченные и те, где вам нравится заметно чаще обычного."""
        rates, base = self.site_rates()
        taste = {site for site, (rate, n, _good) in rates.items() if n >= SITE_MIN and rate > base + 0.03}
        mine = set(self.app.store.get("liked_sites") or [])
        return {site: site in mine for site in mine | taste}

    def site_fav(self, data):
        """💖 сайту: его фото попадают в «Любимые», сбор берёт с него больше."""
        site, mine = str(data.get("site") or "")[:100], set(self.app.store.get("liked_sites") or [])
        if not site:
            return {"msg": "Сначала выберите сайт."}
        mine ^= {site}
        self.app.store.put("liked_sites", sorted(mine))
        return {"msg": f"💖 Сайт {site} в любимых: сбор будет брать с него больше." if site in mine else f"Сайт {site} убран из любимых."}

    def sieve(self, data, pool):
        """Фильтр «сайт + тег + любимые»: (отпечатки, которые оставить, или None, кнопки для экрана).

        pool: отпечатки всех фото, из которых выбираем. Числа на кнопках сайтов учитывают выбранный тег и наоборот."""
        site, tag, mine = str(data.get("site") or "")[:100], str(data.get("tag") or "")[:100], bool(data.get("mine"))
        key = (site, tag, mine, len(pool), tuple(self.app.store.get("liked_sites") or ()), tuple(sorted(self.liked_tags())))
        if self._sieve_cache[0] == key and time.time() - self._sieve_cache[1] < 60:
            return self._sieve_cache[2]
        db, sites, tags = self.app.store.db, {}, {}
        for table, found in (("SELECT site,dhash FROM photo_from", sites), ("SELECT tag,dhash FROM photo_tags", tags)):
            for name, hsh in db.execute(table):
                if hsh in pool:
                    found.setdefault(name, set()).add(hsh)
        loved_sites, loved_tags = self.fav_sites(), {t["name"]: t["mine"] for t in self.fav_tags()["tags"]}
        loved = set().union(*(sites.get(name, ()) for name in loved_sites), *(tags.get(name, ()) for name in loved_tags))
        by_site, by_tag = sites.get(site, set()) if site else None, tags.get(tag, set()) if tag else None
        keep = None
        for part in (by_site, by_tag, loved if mine else None):
            if part is not None:
                keep = part if keep is None else keep & part

        def rows(found, likes, rates, chosen, other, most):
            out = []
            for name in found.keys() | ({chosen} - {""}):
                photos = found.get(name, set())
                for part in (other, loved if mine else None):
                    photos = photos if part is None else photos & part
                if photos or name == chosen:
                    out.append({"name": name, "n": len(photos), "mine": bool(likes.get(name)), "like": name in likes,
                                "rate": round(rates[name][0] * 100) if name in rates else None})
            out.sort(key=lambda r: (r["name"] != chosen, not r["mine"], not r["like"], -r["n"], r["name"]))
            return out[:most]
        known = {name: cell for name, cell in self.site_rates()[0].items() if cell[1] >= SITE_MIN}
        buttons = {"sites": rows(sites, loved_sites, known, site, by_tag, 30),
                   "tags": rows(tags, loved_tags, (self.tag_info() or {}).get("rates", {}), tag, by_site, 40),
                   "site": site, "tag": tag, "mine": mine}
        self._sieve_cache = (key, time.time(), (keep, buttons))
        return keep, buttons

    def origins(self, codes):
        """Откуда фото: {отпечаток: {site, tags: до трёх, любимые первыми}}."""
        codes, db = list(dict.fromkeys(codes)), self.app.store.db
        marks, out = ",".join("?" * len(codes)), {code: {"site": "", "tags": []} for code in codes}
        for hsh, site in db.execute(f"SELECT dhash,site FROM photo_from WHERE dhash IN ({marks})", codes):
            out[hsh]["site"] = site
        likes, found = {t["name"]: t["mine"] for t in self.fav_tags()["tags"]}, {}
        for hsh, tag in db.execute(f"SELECT dhash,tag FROM photo_tags WHERE dhash IN ({marks})", codes):
            found.setdefault(hsh, []).append(tag)
        for hsh, tags in found.items():
            tags.sort(key=lambda t: (t not in likes, not likes.get(t), t))
            out[hsh]["tags"] = [{"name": t, "like": t in likes} for t in tags[:3]]
        return out

    def photo_tag_line(self, dhash):
        """Теги текущего фото; рядом — ваша доля лайков на этом теге, если она уже известна."""
        try:
            tags = [r[0] for r in self.app.store.db.execute(
                "SELECT tag FROM photo_tags WHERE dhash=?", (f"{dhash:016x}",))]
            site = self.app.store.db.execute("SELECT site FROM photo_from WHERE dhash=?", (f"{dhash:016x}",)).fetchone()
        except (sqlite3.Error, TypeError, ValueError):
            return ""
        site = f"🌐 {site[0]}" if site else ""
        if not tags:
            return site
        stats = self.tag_info() or {}
        rates = stats.get("rates", {})
        base = stats.get("base")
        shown = []
        for tag in sorted(tags, key=lambda t: -abs((rates.get(t, (base or 0,))[0]) - (base or 0)))[:6]:
            if tag in rates and base is not None:
                mark = "❤" if rates[tag][0] > base + 0.03 else "👎" if rates[tag][0] < base - 0.03 else ""
                shown.append(f"{mark}{tag} {rates[tag][0]:.0%}")
            else:
                shown.append(tag)
        return (site + " · " if site else "") + "теги: " + ", ".join(shown)

    def ready_check(self, data):
        """«Проверка готовности»: всё ли работает на этом телефоне и что сделать, если нет. Отбор проверяется по-настоящему,
        отдельным процессом, как при сборе; пока он идёт, страница спрашивает ещё раз (wait)."""
        store, state, settings = self.app.store, self.smart_get(), self.smart_settings()
        folder = Path(self.app.db_path).parent
        rows, one = [], lambda sql, *a: store.db.execute(sql, a).fetchone()[0]

        def add(mark, name, text, todo=""):
            rows.append({"mark": mark, "name": name, "text": text, "todo": todo})
        model = self.model.d if self.model else {}
        metrics = model.get("metrics") or {}
        total = one("SELECT COUNT(DISTINCT dhash) FROM ratings")
        bad = one("SELECT COUNT(DISTINCT dhash) FROM ratings WHERE score<=?", STRONG_MINUS)
        gold = one("SELECT COUNT(DISTINCT dhash) FROM ratings WHERE score>=?", GOLD_LINE)
        if not model:
            add("bad", "Модель", "ещё не обучена", "Оцените хотя бы 30 фото (и 👍, и 👎): первую модель панель обучит сама.")
        elif model.get("rev", 0) < MODEL_REV:
            add("warn", "Модель", "обучена прошлой версией программы", "Нажмите «Обучить» или включите автопилот: он переучит сам.")
        else:
            pairs = metrics.get("pairs", 0)
            add("ok" if pairs >= FLOOR_PAIRS else "warn", "Модель", f"угадывает {pairs:.0%} пар, оценок {total}",
                "" if pairs >= FLOOR_PAIRS else f"Для отбора нужно {FLOOR_PAIRS:.0%}: сделайте несколько уроков.")
        add("ok" if gold >= GOLD_MIN else "warn", "Эталоны 🔥", f"{gold} из {GOLD_MIN}",
            "" if gold >= GOLD_MIN else "Самым сочным ставьте 🔥 вместо 👍: включится судья, который ищет «10 из 10».")
        if total >= 100:
            share = bad / total
            add("ok" if share >= 0.15 else "warn", "Дизлайки", f"{share:.0%} оценок",
                "" if share >= 0.15 else "Мало 👎: модель плохо знает, что вам не нравится. Делайте «Урок» и «🎯 Спорные».")
        seen = one("SELECT COUNT(DISTINCT r.dhash) FROM ratings r WHERE r.dhash IN (SELECT dhash FROM phone_vectors WHERE length(vec)>0 "
                   "UNION SELECT dhash FROM whole_vectors WHERE length(vec)>0) "
                   "OR r.dhash IN (SELECT dhash FROM photo_vectors WHERE length(vec)>0)")
        need = min(total, max(VEC_RATED, total * 2 // 5))
        if state.get("vision_error"):
            add("bad", "Нейросеть", "не работает: " + state["vision_error"][:160], "Пришлите мне этот текст.")
        else:
            add("ok" if model.get("emb") or model.get("emb2") else "warn", "Нейросеть",
                f"посмотрела {seen} из {total} оценённых" + ("" if model.get("emb") or model.get("emb2") else ", в прогнозе пока не участвует"),
                "" if model.get("emb") or model.get("emb2") else
                ("Включите автопилот или «Ночная учёба»: досмотрит и переобучится." if seen < need else "Нажмите «Обучить»."))
        conf, wait = self.judge_conf(folder), False
        if not settings["gate"]:
            add("warn", "Отбор до скачивания", "выключен", "В «Настройки поиска» поставьте «Скачивать с баллом от»: 6.")
        elif conf is None:
            add("warn", "Отбор до скачивания", "пока не включится: модель слабая или нейросеть недоступна", "Сначала исправьте строки выше.")
        else:
            if data.get("start"):
                self.judge_test = None
            if self.judge_test is None:
                self.judge_test = {}
                path = next((p for (p,) in store.db.execute("SELECT path FROM photos WHERE feats IS NOT NULL ORDER BY mtime DESC LIMIT 50")
                             if Path(p).is_file()), None)
                threading.Thread(target=self.run_judge_test, args=(conf, folder, path, self.judge_test), daemon=True).start()
            test = self.judge_test
            if not test:
                wait = True
                add("wait", "Отбор до скачивания", "проверяю, это до минуты…")
            elif "score" in test:
                add("ok", "Отбор до скачивания", f"работает: {test['seconds']:.1f} с на фото, качает от {settings['gate']} баллов")
            else:
                add("bad", "Отбор до скачивания", test["error"], "Пришлите мне этот текст. Без отбора сборщик качает всё подряд.")
        links = settings["links"].count("http") or len(self.tag_list) or len(self.favourite_links())
        add("ok" if links else "bad", "Где искать", f"ссылок и тегов: {links}" if links else "ссылок нет",
            "" if links else "Вставьте ссылки в разделе «Сайты».")
        try:
            live = json.loads((folder / "harvest_live.json").read_text(encoding="utf-8"))
            sites = live.get("sites") or {}
        except (OSError, ValueError, AttributeError):
            live, sites = {}, {}
        empty = [name.split(":")[0] for name, v in sites.items() if not v.get("saved")]
        if sites:
            saved = sum(v.get("saved", 0) for v in sites.values())
            add("ok" if saved else "warn", "Последний сбор", f"новых фото: {saved}" + (f"; ничего не дали: {', '.join(empty[:5])}" if empty else ""),
                "Замените эти ссылки другими тегами или сайтами." if empty and live.get("done") else "")
        on = self.smart_on and state.get("pilot")
        add("ok" if on else "warn", "Автопилот", "включён" if on else "выключен", "" if on else "Нажмите «Автопилот».")
        free = self.smart_free_gb()
        add("ok" if free >= SMART_FREE_GB else "bad", "Место", f"свободно {free:.0f} ГБ",
            "" if free >= SMART_FREE_GB else f"Нужно хотя бы {SMART_FREE_GB} ГБ: проверьте «🗑 Отсев» и удалите папку «{SWEEP_DIR}».")
        whole = store.db.execute("PRAGMA quick_check(1)").fetchone()[0] == "ok"
        add("ok" if whole else "bad", "База оценок", "цела" if whole else "повреждена", "" if whole else "Не удаляйте её и напишите мне.")
        good = sum(r["mark"] == "ok" for r in rows)
        return {"rows": rows, "wait": wait, "title": "Проверяю…" if wait else
                "✅ Всё готово на 100%" if good == len(rows) else f"Готово {good} из {len(rows)}. Остальное ниже:"}

    @staticmethod
    def run_judge_test(conf, folder, path, result):
        try:
            if path is None:
                raise RuntimeError("в галерее нет ни одного фото для проверки")
            file = Path(folder) / "harvest_judge_test.json"
            file.write_text(json.dumps({**conf, "vectors": str(file) + ".vec"}, ensure_ascii=False), encoding="utf-8")
            done = subprocess.run([sys.executable, str(Path(__file__).resolve().parent / "neiro_harvest.py"), "--judge", str(file),
                                   "--judge-test", path], capture_output=True, text=True, timeout=180, stdin=subprocess.DEVNULL)
            if done.returncode:
                raise RuntimeError((done.stderr.strip().splitlines() or [f"код {done.returncode}"])[-1][:200])
            result.update(json.loads(done.stdout.strip().splitlines()[-1]))
        except subprocess.TimeoutExpired:
            result["error"] = "не ответил за 3 минуты"
        except (OSError, ValueError, IndexError, RuntimeError) as exc:
            result["error"] = f"не запустился: {exc}"

    def health_info(self):
        cache = getattr(self, "_health_cache", None)
        if cache is None or time.time() - cache[0] > 30:
            try:
                cache = (time.time(), model_health(self.app))
            except Exception:                      # статистика не должна ломать показ фото
                cache = (time.time(), None)
            self._health_cache = cache
        return cache[1]

    def vision_info(self):
        cache = getattr(self, "_vision_cache", None)
        if cache is None or time.time() - cache[0] > 30:
            try:
                cache = (time.time(), vision_status(self.app))
            except Exception:                      # диагностика не должна ломать показ фото
                cache = (time.time(), None)
            self._vision_cache = cache
        return cache[1]

    def percentile(self, score):
        """Какую долю фото галереи эта оценка обгоняет. Прогнозы модели сжаты к середине шкалы,
        поэтому «лучше, чем 97% фото» читается надёжнее, чем «6.3/10»."""
        values = self.scores
        if len(values) < 100:
            return None
        cache = getattr(self, "_pct_cache", None)
        if cache is None or cache[0] is not values or cache[1] != len(values):
            cache = (values, len(values), sorted(v[0] for v in values.values()))
            self._pct_cache = cache
        return 100.0 * bisect.bisect_left(cache[2], score) / len(cache[2])

    def describe(self, top, mode):
        """Подпись под фото: вкус и техническое качество показываются раздельно."""
        path = Path(top["path"])
        try:
            shown = str(path.relative_to(self.app.source))
        except ValueError:
            shown = path.name
        if mode == "liked":
            text = f"Сходство с лайками {top['score']:.1f}/10"
        elif self.model:
            text = f"Вкус (прогноз) {top['score']:.1f}/10"
            share = self.percentile(top["score"])
            if share is not None:
                text += f" · лучше, чем {share:.0f}% фото"
            chance = calib_rate(self.model.d.get("calib"), top["score"])
            if chance is not None:
                text += f" · среди таких фото нравилось ≈{chance:.0%}"
            if "vision_score" in top:
                text += f" · визуальный сигнал {top['vision_score']:.1f}/10"
        else:
            text = "Модель ещё не обучена"
        try:
            quality, flags = technical_quality(unpack(top["blob"]), top.get("w", 0), top.get("h", 0))
            text += f" · качество кадра {quality:.0f}/10" + (f" ({', '.join(flags)})" if flags else "")
        except (ValueError, IndexError, TypeError):
            pass
        if top.get("rated") is not None:
            text += f" · ваша оценка {top['rated']:g}"
        tag_line = self.photo_tag_line(top["dhash"]) if top.get("dhash") is not None else ""
        if tag_line:
            text += " · " + tag_line
        if mode in BROWSE_MODES:
            text = f"{self.browse_pos + 1}/{self.browse_total} · " + text
        return f"{text} · {shown}"

    def _last_full_ts(self):
        full = [p for p in (self.app.store.get("train_history", []) or []) if not p.get("quick")]
        return full[-1]["ts"] if full else 0

    # ── Авто-цикл: оценивайте, остальное панель делает сама ──
    AUTO_TEXT = {"teach": "Этап 1: оценивайте фото (спорные для модели — самые полезные).",
                 "best": "Этап 2: проверьте лучшие. Ошибки модели — 0–3, удачные — 8–10."}

    def start_full(self):
        """Полное обучение (в отличие от автодообучения train-quick): конец цикла."""
        return self.start("train", ())

    def auto_stage(self):
        c = self.coach_counts()
        store = self.app.store
        info = self.train_info()
        if not self.model:
            ready = info["total"] >= 30 and info["pos"] >= 5 and info["neg"] >= 5
            if ready and not self.busy() and getattr(self, "_auto_try", None) != info["total"]:
                self._auto_try = info["total"]
                self.start_full()             # первая модель: обучаем сами
            return "teach"
        if c["teach"] < COACH_TEACH:
            return "teach"
        if c["best"] < COACH_BEST:
            return "best"
        if store.get("auto_trigger_ts") != c["ts"] and not self.busy():
            store.put("auto_trigger_ts", c["ts"])
            store.put("auto_cycles", int(store.get("auto_cycles", 0) or 0) + 1)
            self.start_full()                 # полное обучение в конце цикла
            self.waiting.append(("self", ()))  # затем самообучение (принимается только если помогло)
        return "teach"

    def record_hit(self, mode, score):
        """В режиме «Лучшие»: понравилась ли находка (≥ STRONG_PLUS). Это и есть точность топа."""
        if mode not in ("best", "fix"):
            return
        hits = list(self.app.store.get("best_hits", []) or [])
        hits.append(1 if score >= STRONG_PLUS else 0)
        self.app.store.put("best_hits", hits[-300:])

    def auto_info(self, stage):
        store = self.app.store
        hits = (store.get("best_hits", []) or [])[-30:]
        full = full_runs(store)
        smart = (sum(p["pairs"] for p in full[-3:]) / len(full[-3:])) if full else None
        level = ("ещё не обучена" if smart is None else "новичок" if smart < 0.65 else
                 "учится" if smart < 0.70 else "хорошо" if smart < 0.75 else "сильная")
        c = self.coach_counts()
        training = self.busy() and self.job_act in ("train", "self")
        return {"cycle": int(store.get("auto_cycles", 0) or 0) + 1, "stage": stage,
                "training": training, "text": self.AUTO_TEXT.get(stage, ""),
                "done": c["teach"] if stage == "teach" else c["best"],
                "of": COACH_TEACH if stage == "teach" else COACH_BEST,
                "hit": round(100 * sum(hits) / len(hits)) if hits else None, "hit_n": len(hits),
                "smart": round(smart * 100) if smart is not None else None, "level": level}

    def coach_bump(self, mode):
        """Считаем оценки текущего цикла (сбрасываются полным обучением)."""
        key = {"teach": "teach", "fix": "best", "best": "best"}.get(mode)
        if not key:
            return
        data = self.coach_counts()
        data[key] += 1
        self.app.store.put("coach", data)

    def coach_counts(self):
        data = self.app.store.get("coach") or {}
        ts = self._last_full_ts()
        if data.get("ts") != ts:
            data = {"ts": ts, "teach": 0, "best": 0}
        return {"ts": data["ts"], "teach": int(data.get("teach", 0)), "best": int(data.get("best", 0))}

    def coach(self, info):
        """Пошаговый план: что делать дальше. Правила простые и проверяемые."""
        total, pos, neg = info.get("total", 0), info.get("pos", 0), info.get("neg", 0)
        counts = self.coach_counts()
        full = full_runs(self.app.store)
        if total < 30 or pos < 5 or neg < 5:
            return {"step": 1, "title": "Шаг 1 · Первые оценки",
                    "text": f"Оцените ещё фото в «Оценивать по одному» (сейчас {total}, нужно хотя бы 30, "
                            "и лайки, и дизлайки).", "done": min(total, 30), "of": 30}
        if not self.model:
            return {"step": 2, "title": "Шаг 2 · Первое обучение",
                    "text": "Нажмите «Автопилот»: модель обучится на ваших оценках.", "done": 0, "of": 1}
        if counts["teach"] < COACH_TEACH:
            return {"step": 3, "title": "Шаг 3 · Оценивайте (🎓)",
                    "text": "Оценивайте неоценённые фото: спорные для модели — самые полезные. "
                            "Лайк/дизлайк и числа ближе к краям.",
                    "done": counts["teach"], "of": COACH_TEACH}
        if counts["best"] < COACH_BEST:
            return {"step": 4, "title": "Шаг 4 · Проверьте лучшие (⭐)",
                    "text": "Откройте «Лучшие фото» и поправьте модель: ошибки ставьте 0–3, "
                            "удачные 8–10.", "done": counts["best"], "of": COACH_BEST}
        text = ("Цикл готов (оценки не сбрасываются, пока вы сами не нажмёте «Обучить»). Откройте «Ещё» → «Ручные инструменты» → «Обучить» (полное, лучше на зарядке), "
                "затем «Самообучение» (оно оставит изменения, только если улучшат проверку).")
        if len(full) >= 2:
            delta = round((full[-1]["pairs"] - full[-2]["pairs"]) * 100)
            text += (f" Последнее полное обучение: {delta:+d} п.п." if delta
                     else " Последнее полное обучение: без изменений.")
            if full[-1]["pairs"] >= 0.75:
                text += (" Модель достаточно хороша, чтобы подбирать фото с парсера "
                         "(python neiro_harvest.py … --best).")
        return {"step": 5, "title": "Шаг 5 · Обучить и сравнить", "text": text, "done": 1, "of": 1}

    def train_info(self):
        """Состояние обучения: оценки, последнее обучение, нужно ли переобучить."""
        db = self.app.store.db
        one = lambda sql, *a: db.execute(sql, a).fetchone()[0]
        info = {"total": one("SELECT COUNT(*) FROM ratings"),
                "pos": one("SELECT COUNT(*) FROM ratings WHERE score>=?", STRONG_PLUS),
                "neg": one("SELECT COUNT(*) FROM ratings WHERE score<=?", STRONG_MINUS)}
        last = self.app.store.get("last_train")
        if last:
            info.update(ts=time.strftime("%d.%m %H:%M", time.localtime(last["ts"])),
                        acc=last["acc"], pairs=last["pairs"], mae=last["mae"], n=last["n"],
                        quick=last.get("quick", False))
        info["history"] = (self.app.store.get("train_history", []) or [])[-30:]
        daily = db.execute(
            "SELECT strftime('%d.%m', ts, 'unixepoch', 'localtime') d, COUNT(*) FROM ratings "
            "WHERE ts>? GROUP BY d ORDER BY MIN(ts)", (time.time() - 14 * 86400,)).fetchall()
        info["daily"] = [[d, n] for d, n in daily]
        if self.model:
            info["new_since"] = one("SELECT COUNT(*) FROM ratings WHERE ts>?",
                                    self.model.d.get("stamp", 0))
        return info

    def valid_folder(self, name):
        """Папка существует внутри источника; выход наружу («..») запрещён."""
        if not name:
            return True
        if name.startswith("/") or ".." in Path(name).parts:
            return False
        target = self.app.source / name
        try:
            target.resolve().relative_to(self.app.source.resolve())
        except ValueError:
            return False
        return target.is_dir()

    def reset_browse(self):
        self.browse_pos, self.queue = 0, []

    def set_best_auto(self, data):
        if isinstance(data.get("best_auto"), bool) and data["best_auto"] != self.best_auto:
            self.best_auto = data["best_auto"]
            self.app.store.put("best_auto", self.best_auto)
            self.queue = []

    BEST_TOP_CHOICES = (0, 1, 2, 5, 10)

    def set_best_top(self, data):
        """«Жёсткий отбор»: показывать только верхние N% рейтинга (0 = выключено)."""
        if "best_top" not in data:
            return
        try:
            value = int(data["best_top"])
        except (TypeError, ValueError):
            return
        if value in self.BEST_TOP_CHOICES and value != self.best_top:
            self.best_top = value
            self.app.store.put("best_top", value)
            self.queue = []

    def set_best_scope(self, data):
        scope = data.get("best_scope")
        if scope in ("folder", "gallery") and scope != self.best_scope:
            self.best_scope = scope
            self.app.store.put("best_scope", scope)
            self.queue = []

    @auto_aware
    def nav(self, data):
        """Кнопки «Назад»/«Дальше». Назад работает в режимах просмотра."""
        mode, step = data["mode"], int(data.get("dir", 1))
        if mode in BROWSE_MODES:
            self.mode = mode
            if step < 0:
                if self.browse_pos == 0:
                    return self.reply(mode, "Это первое фото.")
                self.browse_pos -= 1
                self.queue = []
            elif self.queue:
                self.queue.pop(0)
                self.browse_pos += 1
                self.reviewed += 1
            return self.reply(mode)
        if step < 0:
            return self.reply(mode, "В этом режиме для возврата есть «Отменить»; "
                                    "«Назад» работает в режимах просмотра (Все, Понравившиеся, Отклонённые).")
        if self.queue and self.items:
            return self.rate({"mode": mode, "id": max(self.items), "score": "skip"})
        return self.reply(mode)

    def scan_folders(self):
        """Single-pass recursive folder inventory; counts include descendants."""
        root = self.app.source
        excluded = {"review", BEST_DIR_NAME.casefold()}
        label_folders = {"liked", "disliked", "unpleasure"}
        counts = {}
        service = {}                      # служебные «_…» папки: фото в них не показываются
        stack = [(root, "")]
        while stack:
            parent, relative_parent = stack.pop()
            try:
                with os.scandir(parent) as entries:
                    for entry in entries:
                        if entry.name.startswith("."):
                            continue
                        if entry.is_dir(follow_symlinks=False):
                            if entry.name.casefold() in excluded:
                                continue
                            relative = (relative_parent + "/" + entry.name).strip("/")
                            counts.setdefault(relative, 0)
                            if entry.name.casefold() in label_folders or entry.name.startswith("_"):
                                # Папки меток и служебные «_…» видны в списке обучения
                                # (их можно назначить как лайки/дизлайки), но не становятся
                                # кандидатами для оценки и не входят в счётчики родителей.
                                pending = [(Path(entry.path), relative)]
                                base_depth = len(relative.split("/"))
                                while pending:
                                    current, current_rel = pending.pop()
                                    try:
                                        with os.scandir(current) as children:
                                            for child in children:
                                                if child.name.startswith(".") or child.name.startswith("_"):
                                                    continue
                                                if child.is_dir(follow_symlinks=False):
                                                    child_rel = current_rel + "/" + child.name
                                                    counts.setdefault(child_rel, 0)
                                                    pending.append((Path(child.path), child_rel))
                                                elif os.path.splitext(child.name)[1].lower() in EXTENSIONS:
                                                    if entry.name.startswith("_"):
                                                        service[entry.name] = service.get(entry.name, 0) + 1
                                                    parts = current_rel.split("/")
                                                    for depth in range(base_depth, len(parts) + 1):
                                                        key = "/".join(parts[:depth])
                                                        counts[key] = counts.get(key, 0) + 1
                                    except OSError:
                                        continue
                            else:
                                stack.append((Path(entry.path), relative))
                        elif os.path.splitext(entry.name)[1].lower() in EXTENSIONS:
                            if relative_parent:
                                parts = relative_parent.split("/")
                                for index in range(1, len(parts) + 1):
                                    ancestor = "/".join(parts[:index])
                                    counts[ancestor] = counts.get(ancestor, 0) + 1
            except OSError:
                continue
        self.service_files = service
        return sorted(counts.items(),
                       key=lambda row: (row[0].casefold(),
                                        row[0] != row[0].lower(), row[0]))

    def folders(self):
        """Все папки: для обучения (включая Liked/Disliked и служебные «_…»)."""
        return [name for name, _count in self.folder_rows]

    def focus_folders(self):
        """Папки галереи, где можно искать и оценивать фото."""
        return [name for name, _count in self.folder_rows if not is_special_folder(name)]

    @auto_aware
    def folder(self, data):
        name = data.get("name", "")
        # «Поиск по лайкам» работает по своему профилю и игнорирует папку:
        # выбор папки возвращает в обычный режим, а не оставляет «Liked».
        if data["mode"] == "liked":
            data = dict(data, mode="teach")
        if name and not self.valid_folder(name):
            return self.reply(data["mode"], "Такой папки нет.")
        if name and is_special_folder(name):
            data = dict(data, mode="v_all")       # у таких папок доступен просмотр и оценка
        self.app.focus = name
        self.app.store.put("focus", name)
        self.reset_browse()
        msg = f"Ищу только в папке {name}." if name else "Ищу во всех папках."
        return self.reply(data["mode"], msg, data.get("min_score"))

    @auto_aware
    def rate(self, data):
        item = self.items.get(int(data["id"]))
        if not item or not self.queue or item is not self.queue[0]:
            return self.reply(data["mode"], "Фото уже обработано.")
        if data["mode"] == "liked":
            path = item["path"]
            if data["score"] == "skip":
                seen = set(self.app.store.get("liked_search_seen", []))
                seen.add(path)
                self.app.store.put("liked_search_seen", sorted(seen))
                self.history.append((("liked_only", item, False), 0))
                self.queue.pop(0)
                return self.reply(data["mode"])
            score = parse_score(str(data["score"]))
            if score is None:
                return self.reply(data["mode"], "Неверная оценка.")
            # In liked-search mode, Like and Dislike are real supervised labels.
            # Both labels are copied to the public folders and saved to SQLite.
            record = apply_rating(self.app, item, score, self.session, self.model)
            seen = set(self.app.store.get("liked_search_seen", []))
            seen.add(path)
            self.app.store.put("liked_search_seen", sorted(seen))
            self.history.append((("liked_labeled", record, path), 1))
            self.queue.pop(0)
            self.rated += 1
            self.dirty = True
            target = record[1]
            if target:
                label_name = Path(target).parent.name.casefold()
                self.folder_rows = [
                    (name, count + (1 if name.casefold() == label_name else 0))
                    for name, count in self.folder_rows]
            self.app.store.put("liked_search_scores", {})
            self.autotrain()
            return self.reply(data["mode"])
        if data["score"] == "skip" and data["mode"] in BROWSE_MODES:
            return self.nav({"mode": data["mode"], "dir": 1})   # в просмотре пропуск = «Дальше»
        if data["score"] == "skip":
            with self.app.store.db:
                self.app.store.db.execute(
                    "INSERT OR REPLACE INTO offered VALUES(?,?,?)",
                    (item["key"], "skip", time.time()))
            self.history.append(((item, None, False), 0))
            self.queue.pop(0)
            self.reviewed += 1
            return self.reply(data["mode"])
        score = parse_score(str(data["score"]))
        if score is None:
            return self.reply(data["mode"], "Неверная оценка.")
        record = apply_rating(self.app, item, score, self.session, self.model)
        self.history.append((record, 1))
        if record[1]:
            label_name = Path(record[1]).parent.name.casefold()
            self.folder_rows = [
                (name, count + (1 if name.casefold() == label_name else 0))
                for name, count in self.folder_rows]
        self.queue.pop(0)
        if data["mode"] == "best":
            self.seen_best.add(item["path"])
        item["_advanced"] = False
        if data["mode"] in BROWSE_MODES:
            stays = {"v_all": True, "v_liked": score >= STRONG_PLUS,
                     "v_disliked": score <= STRONG_MINUS}[data["mode"]]
            if stays:                       # кадр остался в списке — идём дальше
                self.browse_pos += 1
                item["_advanced"] = True
        elif score <= STRONG_MINUS:
            # Удаляем из уже подготовленной очереди визуальные дубли дизлайка.
            self.queue = [queued for queued in self.queue
                          if hamming(queued["dhash"], item["dhash"]) > DUP_DISTANCE]
        self.rated += 1
        self.reviewed += 1
        self.dirty = True
        self.coach_bump(data["mode"])
        self.record_hit(data["mode"], score)
        self.autotrain()                      # быстрое дообучение в фоне, когда накопилось достаточно
        return self.reply(data["mode"])

    GRID_LIKE, GRID_DISLIKE = 9.0, 1.0

    def grid(self, data):
        """Пачка фото для быстрой разметки. Берётся из той же очереди, что и «Оценивать» (спорные первыми)."""
        try:
            count = max(6, min(int(data.get("n", 12)), 24))
        except (TypeError, ValueError):
            count = 12
        if self.mode != "teach":
            self.mode, self.queue, self.browse_pos = "teach", [], 0
        self.collect()
        if len(self.queue) < count:
            self.refill()
        batch = self.queue[:count]
        self.grid_items = {}
        out = []
        for item in batch:
            self.grid_serial += 1
            self.grid_items[self.grid_serial] = item
            out.append({"id": self.grid_serial, "score": round(float(item.get("score", 0.0)), 1)})
        msg = "" if out else "Нет новых фото для разметки: просканируйте папку или соберите фото парсером."
        return {"items": out, "msg": msg, "rated": self.rated, "undo": len(self.grid_done)}

    def grid_save(self, data):
        """Тап = нравится (9), второй тап = 👌 (6). Остальные фото пачки = не нравится (1) с пониженным весом, без копирования файлов."""
        shown, liked, middle = ({int(i) for i in data.get(key, []) if str(i).lstrip("-").isdigit()}
                                for key in ("shown", "liked", "middle"))
        done = []
        for gid in sorted(shown):
            item = self.grid_items.get(gid)
            if item is None or item not in self.queue:
                continue
            if gid in liked:
                record = apply_rating(self.app, item, self.GRID_LIKE, self.session, self.model)
            else:
                item["_prior"] = prior_ratings(self.app.store.db, item)
                score, origin = (self.VERSUS["mid"], "manual") if gid in middle else (self.GRID_DISLIKE, "grid")
                add_rating(self.app.store, item, item["path"], score, self.session,
                           item["score"] if self.model else None, origin)
                record = (item, None, False)
            done.append(record)
            self.queue.remove(item)
        self.grid_items = {}
        if done:
            self.grid_done = done
            self.rated += len(done)
            self.dirty = True
            self.autotrain()
        return self.grid({"n": data.get("n", 12)})

    def grid_undo(self, data):
        """Отменить последнюю пачку целиком."""
        records, self.grid_done = self.grid_done, []
        for record in reversed(records):
            undo(self.app, record)
            self.queue.insert(0, record[0])
            self.rated -= 1
        self.grid_items = {}
        return self.grid({"n": data.get("n", 12)})

    @auto_aware
    def undo(self, data):
        if not self.history:
            return self.reply(data["mode"], "Отменять нечего.")
        record, was_rating = self.history.pop()
        if isinstance(record, tuple) and record and record[0] == "liked_only":
            _kind, item, was_like = record
            seen = set(self.app.store.get("liked_search_seen", []))
            seen.discard(item["path"])
            self.app.store.put("liked_search_seen", sorted(seen))
            if was_like:
                extra = set(self.app.store.get("liked_only_extra_likes", []))
                extra.discard(item["path"])
                self.app.store.put("liked_only_extra_likes", sorted(extra))
                self.app.store.put("liked_search_scores", {})
            self.rated -= was_rating
            self.queue.insert(0, item)
        elif isinstance(record, tuple) and record and record[0] == "liked_labeled":
            _kind, applied_record, path = record
            undo(self.app, applied_record)
            seen = set(self.app.store.get("liked_search_seen", []))
            seen.discard(path)
            self.app.store.put("liked_search_seen", sorted(seen))
            self.app.store.put("liked_search_scores", {})
            self.rated -= was_rating
            self.queue.insert(0, applied_record[0])
        else:
            target = record[1] if isinstance(record, tuple) and len(record) > 1 else None
            if target:
                label_name = Path(target).parent.name.casefold()
                self.folder_rows = [
                    (name, max(0, count - (1 if name.casefold() == label_name else 0)))
                    for name, count in self.folder_rows]
            undo(self.app, record)
            self.rated -= was_rating
            self.queue.insert(0, record[0])
            self.seen_best.discard(record[0]["path"])
            if record[0].get("_advanced"):
                self.browse_pos = max(0, self.browse_pos - 1)
                record[0]["_advanced"] = False
        return self.reply(data["mode"], "Отменено.")

    @auto_aware
    def act(self, data):
        self.light = bool(data.get("light"))
        try:
            return self.act_now(data)
        finally:
            self.light = False

    def act_now(self, data):
        extra = ()
        if data["act"] == "liked-search":
            name = data.get("name", "")
            if name not in self.folders():
                return self.reply("liked", "Сначала выберите папку с лайками.")
            extra = ("--folder", name)
        if data["act"] == "save-best":
            scope = data.get("scope") if data.get("scope") in ("folder", "gallery") else self.best_scope
            try:
                number = max(1, min(int(data.get("count", 50)), 500))
            except (TypeError, ValueError):
                number = 50
            extra = ("--scope", scope, "--count", str(number))
            if self.best_auto:                # топ по рейтингу, а не по сжатой шкале баллов
                extra += ("--threshold", "0")
        if data["act"] == "harvest":
            return self.reply(data["mode"], self.harvest_start(data))
        if data["act"] == "autotrain-toggle":
            self.autotrain_on = not self.autotrain_on
            self.app.store.put("autotrain_on", self.autotrain_on)
            if self.autotrain_on:
                self.autotrain()
            return self.reply(data["mode"], "Автообучение включено: модель дообучается сама по мере ваших оценок."
                              if self.autotrain_on else
                              "Автообучение выключено: модель обучается только по кнопке «Обучить» "
                              "и в конце авто-цикла.")
        if data["act"] == "pilot-toggle":
            return self.reply(data["mode"], self.pilot_toggle(data))
        if data["act"] == "night-toggle":
            return self.reply(data["mode"], self.night_toggle(data))
        if data["act"] == "smart-toggle":
            return self.reply(data["mode"], self.smart_toggle(data))
        if data["act"] == "tags-find":
            return self.reply(data["mode"], self.tags_find(data))
        if data["act"] == "harvest-stop":
            return self.reply(data["mode"], self.harvest_stop())
        if data["act"] == "colab-pack":
            if self.thumbs_proc is not None and self.thumbs_proc.poll() is None:
                return self.reply(data["mode"], "Архив уже готовится.")
            self.done = ""
            self.make_thumbs()
            return self.reply(data["mode"], self.done.strip() or "Не найден tools/make_thumbs.py.")
        if data["act"] == "circle":
            return self.reply(data["mode"], self.circle_start(data))
        if data["act"] == "take":
            return self.reply(data["mode"], self.take(data, hand=True))
        if data["act"] == "tag-like":
            return self.reply(data["mode"], self.tag_like(data))
        if data["act"] == "new-round":
            n = forget_shown(self.app.store)
            self.queue = []
            return self.reply(data["mode"], f"Новый круг: вернул {n} показанных/пропущенных фото. "
                                            "Оценённые остаются оценёнными.")
        if data["act"] == "autopilot":
            # Один клик: новые фото → учёба на лайках/дизлайках → обучение и прогнозы.
            first = self.start("scan", hand=True)
            self.waiting.extend([("import", ()), ("train", ())])
            return self.reply(data["mode"], first or
                              "Автопилот запущен: скан → учёба на папках → обучение → прогнозы.")
        if data["act"] == "folder":       # учиться на выбранной папке
            if data.get("name") not in self.folders():
                return self.reply(data["mode"], "Сначала выберите папку.")
            extra = ("--folder", data["name"], "--label", data.get("label", ""))
            data["act"] = "import"
        msg = self.start(data["act"], extra, hand=True)
        if not msg and data["act"] in ("train", "self"):
            self.dirty = False
        return self.reply(data["mode"], msg)


class SiteBrowser:
    """Сайт внутри панели: те же превью в том же порядке. ❤ — скачать в полном размере и засчитать лайк.

    Сеть работает без общего замка панели (медленный сайт не подвешивает кнопки), база — под ним.
    robots.txt и паузы между запросами соблюдаются так же, как в парсере."""

    def __init__(self, panel, lock):
        self.panel, self.lock, self.guard = panel, lock, threading.RLock()
        self.h = _harvest_module()
        local = bool(os.environ.get("NEIRO_TEST_LOCAL"))
        self.fetcher = self.h.Fetcher(0.5, local)
        self.look = self.h.Fetcher(0.2, local, timeout=SITE_WAIT, tries=1)    # страницы на экран: один заход, ждём недолго
        self.look.whole = SITE_WAIT
        self.kept = Path(panel.app.db_path).parent / self.h.PAGES_KEPT
        threading.Thread(target=self.h.prune_pages, args=(self.kept,), daemon=True).start()
        self.thumbs = self.h.Fetcher(0.1, local, timeout=10.0, tries=1)    # мелкие превью: своя очередь, страницы их не ждут
        self.views, self.tiles, self.serial = {}, {}, 0
        self.queue, self.worker, self.habits = [], None, {}
        self.saved, self.pages, self.read = {}, {}, 0.0    # что уже скачано: адрес фото → файл, страница → файлы
        self.reader = None

    def remember(self, url, page, path, saved=None, pages=None):
        saved, pages = self.saved if saved is None else saved, self.pages if pages is None else pages
        saved[url] = path
        parts = urlparse(page)
        steps = [x for x in parts.path.split("/") if x]
        for size in range(len(steps), 0, -1):      # фото внутри галереи отмечает и саму галерею
            if size < len(steps) and size < 2:
                break
            pages.setdefault((parts.netloc, "/".join(steps[:size]), parts.query if size == len(steps) else ""),
                             set()).add(path)

    def history(self, wait=0.0):
        """Всё, что уже скачано (вами и парсером), из журналов рядом с фото. Перечитывается раз в 10 минут в фоне:
        на телефоне это долго, и страница сайта журналов не ждёт."""
        with self.guard:
            if time.time() - self.read >= 600 and not (self.reader and self.reader.is_alive()):
                self.reader = threading.Thread(target=self.read_history, daemon=True)
                self.reader.start()
        if self.reader:
            self.reader.join(wait)

    def read_history(self):
        saved, pages, source = {}, {}, str(self.panel.app.source)
        for root, dirs, files in os.walk(source):
            if root[len(source):].count(os.sep) >= 4:
                dirs[:] = []
            if self.h.MANIFEST not in files:
                continue
            try:
                with open(os.path.join(root, self.h.MANIFEST), encoding="utf-8", errors="replace") as handle:
                    for line in handle:
                        try:
                            row = json.loads(line)
                            self.remember(row["url"], row.get("page") or "", os.path.join(root, row["file"]), saved, pages)
                        except (ValueError, KeyError, TypeError):
                            pass
            except OSError:
                continue
        with self.guard:                          # лайки, скачанные, пока читали, не теряем
            for key, paths in self.pages.items():
                pages[key] = pages.get(key, set()) | paths
            self.saved, self.pages, self.read = {**saved, **self.saved}, pages, time.time()

    def marks(self, tiles):
        """Отметки для показа: ❤ скачано вами, ☑ уже есть на телефоне (принёс парсер)."""
        self.history(0 if self.read else 1.5)
        with self.lock:
            best = {r[0] for r in self.panel.app.store.db.execute("SELECT src_path FROM best_copies")}
        out = []
        for t in tiles:
            row = {k: t[k] for k in ("id", "kind", "src", "text", "state")}
            if t["kind"] == "photo":
                paths = {self.saved[u] for u in (t["url"], t["src"]) if u in self.saved}
            else:
                parts = urlparse(t["url"])
                paths = self.pages.get((parts.netloc, parts.path.strip("/"), parts.query), set())
            mine = sum(p in best for p in paths)
            if not t["state"] and paths:
                row["state"] = "ok" if mine else "have"
            row["got"] = mine or len(paths)
            out.append(row)
        return out

    def more(self, data):
        """Продолжение страницы при прокрутке: по ссылке «дальше», а если её нет — по обычным адресам."""
        view = self.views.get(str(data.get("url", "")))
        if view is None:
            return {"items": [], "tags": [], "next": None, "msg": "Страница устарела, откройте её заново."}
        blank = lambda msg: {"items": [], "tags": [], "next": None, "msg": msg}
        if view.get("ended") or len(view["tiles"]) < 6 and not view["next"]:
            return blank(view.get("ended") or "Больше фото на этой странице сайта нет.")
        chain = view.setdefault("chain", [view["url"]])       # страницы одной ленты: сравниваем только с ними
        seen = {t["url"] for u in chain for t in (self.views.get(u) or {"tiles": []})["tiles"]}
        guesses = self.h.next_guesses(view["url"], len(view["tiles"]))
        site = urlparse(view["url"]).netloc
        habit = self.habits.get(site)                         # какой адрес подошёл этому сайту в прошлый раз
        if habit is not None and len(guesses) > habit:
            guesses.insert(0, guesses.pop(habit))
        closed = tried = 0
        for url in dict.fromkeys(x for x in ([view["next"]] + view.get("hints", []) + guesses) if x):
            if url in chain:
                continue
            tried += 1
            if not self.look.allowed(url):
                closed += 1
                continue
            found = self.show({"url": url, "tag": view.get("tag", "")})
            new = self.views.get(url) or {"tiles": []}
            fresh = {t["id"] for t in new["tiles"] if t["url"] not in seen}
            # сайт без такой страницы часто отдаёт первую ещё раз; своей ссылке «дальше» верим и при 1 новом фото
            if len(fresh) >= (1 if url == view["next"] else 3):
                usual = self.h.next_guesses(view["url"], len(view["tiles"]))
                if len(usual) > 1 and url in usual:
                    self.habits[site] = usual.index(url)
                view["next"], new["chain"] = url, chain + [url]
                found["items"] = [t for t in found["items"] if t["id"] in fresh]
                return found
        view["ended"] = ("Сайт запрещает роботам открывать следующие страницы (robots.txt)." if closed and closed == tried else
                         "Дальше фото не нашлось: либо это конец, либо сайт догружает их скриптом. "
                         "Откройте другой тег или пришлите мне эту ссылку.")
        return blank(view["ended"])

    def show(self, data):
        """Открыть страницу по ссылке или по превью."""
        tile = parent = self.tiles.get(data.get("id")) if isinstance(data.get("id"), int) else None
        url = tile["url"] if tile else str(data.get("url", "")).strip()
        if url and not url.startswith(("http://", "https://")):
            url = "https://" + url
        url = self.h.clean_url(url, url) if url else None
        if not url:
            return {"items": [], "tags": [], "msg": "Вставьте ссылку на сайт или тег."}
        view = None if data.get("fresh") else self.views.get(url)
        if view is None:
            html, age = self.h.kept_page(self.kept, url)
            if html is None or data.get("fresh") or age > PAGE_KEEP:
                try:
                    html, age = self.load(url), 0.0
                except (OSError, ValueError) as exc:
                    if html is None or data.get("fresh"):
                        slow = isinstance(getattr(exc, "reason", exc), TimeoutError) or "timed out" in str(exc)
                        return {"url": url, "items": [], "tags": [], "msg": (
                            f"⚠ {urlparse(url).netloc} не ответил за {SITE_WAIT:.0f} секунд. Откройте другой сайт, попробуйте позже или включите VPN."
                            if slow else f"⚠ Страница не открылась: {str(exc)[:200]}")}
            view = self.h.page_view(html, url)
            view["ts"] = time.time() - age
            tag = str(data.get("tag") or "")      # галерея, открытая со страницы тега, помнит этот тег
            if parent:
                tag = (self.h.clean_tag(self.h.slug_tag(parent["page"])) if self.h.is_single_tag(parent["page"])
                       else parent.get("tag", ""))
            view["tag"] = tag
            with self.guard:
                for tile in view["tiles"]:
                    self.serial += 1
                    tile.update(id=self.serial, page=url, state="", items=[], tag=tag)
                    self.tiles[self.serial] = tile
                self.views[url] = view
                while len(self.views) > 150:      # память телефона: старые страницы забываем
                    for tile in self.views.pop(next(iter(self.views)))["tiles"]:
                        if tile["state"] != "wait":
                            self.tiles.pop(tile["id"], None)
        msg = "" if view["tiles"] or view["tags"] and not view["videos"] else "На этой странице только видео, фото нет. Откройте другой тег или другой сайт." if view["videos"] else (
            "На странице не нашлось превью. Так бывает, если сайт рисует фото скриптом или просит войти.")
        here = self.h.clean_tag(self.h.slug_tag(url)) if self.h.is_single_tag(url) else ""
        return {"url": url, "next": view["next"], "tags": view["tags"], "msg": msg, "here": here,
                "items": self.marks(view["tiles"]), "late": not self.read, "stale": time.time() - view["ts"] > PAGE_OLD}

    def load(self, url):
        """Страница из сети. Поиску сайтов на это время говорим уступить интернет."""
        with contextlib.suppress(OSError):
            (self.kept.parent / "viewing").touch()
        if not self.look.allowed(url):
            raise ValueError("robots.txt сайта запрещает открывать эту страницу")
        silent = self.look.silent.pop(urlparse(url).netloc.lower(), None)
        if silent:                                # не ответил даже на первый вопрос: второй раз столько же не ждём
            raise silent
        html = self.look.page(url) or ""
        if html:
            self.h.keep_page(self.kept, url, html)
        return html

    def preview(self, number):
        """Превью через панель: для сайтов, которые не отдают картинки без своей страницы."""
        tile = self.tiles.get(number)
        if not tile or not self.thumbs.allowed(tile["src"]):
            return None
        data, kind = self.thumbs.image(tile["src"], tile["page"], light=True)
        return (data, kind.split(";")[0]) if kind.lower().startswith("image/") and "svg" not in kind else None

    def like(self, data):
        """❤: поставить в очередь на скачивание; ❤ на скачанном — отменить."""
        tile = self.tiles.get(data.get("id")) if isinstance(data.get("id"), int) else None
        if tile is None:
            return {"state": "", "msg": "Страница устарела, откройте её заново."}
        with self.guard:
            if tile["state"] == "ok" and tile["items"]:
                with self.lock:
                    for item in tile["items"]:
                        self.panel.ungrab_item(item)
                tile.update(state="", items=[])
                return {"state": "", "msg": "Отменено: убрал из NEIRO_Best и из лайков."}
            if tile["state"] != "wait":
                tile["state"] = "wait"
                self.queue.append(tile)
                if self.worker is None or not self.worker.is_alive():
                    self.worker = threading.Thread(target=self.work, daemon=True)
                    self.worker.start()
        return {"state": "wait", "msg": "Качаю…"}

    def low(self, data):
        """«Пропущенный топ»: 🔥 или 👍 на фото, которое сборщик не взял. Качаем его в полном размере и учимся."""
        with self.lock:
            item = self.panel.recent_items.get(data.get("id")) if isinstance(data.get("id"), int) else None
            if not item or not item.get("refused"):
                return {"state": "", "msg": "Список устарел, откройте его заново."}
            row = item["refused"]
            self.panel.refused_done(item)
        tile = item.get("tile")
        if tile is None:
            with self.guard:
                self.serial += 1
                photo = self.h.is_image_link(row["url"]) or row.get("kind") == "photo"
                tile = item["tile"] = self.tiles[self.serial] = {
                    "id": self.serial, "kind": "photo" if photo else "page", "url": row["url"], "src": row["url"],
                    "page": row.get("page") or row["url"], "text": "", "state": "", "items": [], "tag": "",
                    "limit": 1 if row.get("kind") == "frame" else SITE_GALLERY, "score": 10.0 if data.get("answer") == "wow" else 9.0}
        return {**self.like({"id": tile["id"]}), "tile": tile["id"]}

    def states(self, data):
        ids = [i for i in data.get("ids") or [] if isinstance(i, int)][:500]
        if data.get("marks"):                     # страницу показали раньше, чем дочитали журналы
            return {"marks": self.marks([self.tiles[i] for i in ids if i in self.tiles]), "late": not self.read}
        return {"states": {i: [self.tiles[i]["state"], self.tiles[i].get("note", "")] for i in ids if i in self.tiles}}

    def work(self):
        while True:
            with self.guard:
                if not self.queue:
                    self.worker = None
                    return
                tile = self.queue.pop(0)
            try:
                self.download(tile)
            except Exception as exc:              # один сбой не останавливает очередь
                tile.update(state="bad", note=f"⚠ Не скачалось: {str(exc)[:160]}")

    def download(self, tile):
        h, app = self.h, self.panel.app
        shots = ([([tile["url"], tile["src"]], tile["page"], [])] if tile["kind"] == "photo"
                 else h.full_photos(self.fetcher, tile["url"], tile.get("limit", SITE_GALLERY)))
        site = h.safe_name(urlparse(tile["page"]).netloc)
        folder = Path(app.source) / "Harvest" / site / "liked"
        folder.mkdir(parents=True, exist_ok=True)
        self.history(60)
        with self.lock:
            best = {r[0] for r in app.store.db.execute("SELECT src_path FROM best_copies")}
        already = 0
        manifest, stats = h.Manifest(folder), dict.fromkeys(
            ("saved", "small", "duplicates", "broken", "errors", "junk"), 0)
        source = [h.slug_tag(tile["page"])] if h.is_single_tag(tile["page"]) else []
        group = len(shots) > 1
        for urls, page, tags in shots:
            ready = next((self.saved[u] for u in urls if u in self.saved and Path(self.saved[u]).is_file()), None)
            if ready in best:
                already += 1
                continue
            if ready:                             # файл уже принёс парсер: второй раз не качаем
                self.adopt(Path(ready), tile, group)
                continue
            for url in dict.fromkeys(urls):
                if not self.fetcher.allowed(url):
                    continue
                name = h.save_image(self.fetcher, url, page, folder, manifest, site, 400, 8000, stats,
                                    tags=tags, source_tags=source)
                if name:
                    self.remember(url, page, str(folder / name.split(" (")[0]))
                    self.adopt(folder / name.split(" (")[0], tile, group)
                    break
            if tile["items"]:
                tile["note"] = f"Скачано {len(tile['items'])} из {len(shots)}…"
        if tile["items"]:
            tile.update(state="ok", note=f"✅ Скачано: {len(tile['items'])} в NEIRO_Best")
        elif already:
            tile.update(state="ok", note="❤ Уже скачано раньше, лежит в NEIRO_Best.")
        elif stats["duplicates"]:
            tile.update(state="have", note="Это фото уже скачано раньше.")
        else:
            why = ("сайт отдал только маленькую картинку" if stats["small"] else
                   "сайт не отдал файл" if stats["errors"] else "крупное фото на странице не найдено")
            tile.update(state="bad", note=f"⚠ Не скачалось: {why}.")

    def adopt(self, path, tile, group):
        """Новый файл сразу попадает в базу, в NEIRO_Best и в лайки (без общего сканирования)."""
        st = path.stat()
        key = (str(path), st.st_size, int(st.st_mtime))
        _item, found, error = safe_extract(key)
        if not found:
            raise OSError(error or "файл не читается")
        feats, hsh, w, height = found
        app, panel = self.panel.app, self.panel
        with self.lock:
            with app.store.db:
                app.store.db.execute("INSERT OR REPLACE INTO photos VALUES(?,?,?,?,?,?,?,?,?)",
                                     (*key, FEATURE_VERSION, pack(feats), hsh, w, height, None))
            item = {"path": key[0], "key": file_key(key[1], key[2], key[0]), "blob": pack(feats),
                    "dhash": int(hsh, 16), "w": w, "h": height, "score": 5.0, "doubt": 0.0}
            tag = self.h.clean_tag(self.h.slug_tag(tile["page"])) if self.h.is_single_tag(tile["page"]) else tile.get("tag", "")
            site = site_host(tile["page"])
            if site:
                with app.store.db:
                    app.store.db.execute("INSERT OR IGNORE INTO photo_from VALUES(?,?)", (hsh, site))
            if tag:                               # лайк сразу учитывается во вкусе к тегу
                with app.store.db:
                    app.store.db.execute("INSERT OR IGNORE INTO photo_tags VALUES(?,?)", (hsh, tag))
                if self.h.is_single_tag(tile["page"]):
                    panel.remember_tag_link(tag, tile["page"])
            if panel.model:
                apply_model(panel.model, item)
            # лайк обложки относится ко всей галерее, поэтому каждому её кадру он весит меньше
            panel.grab_item(item, *((8.0, "import") if group else (tile.get("score", 9.0),)))
            tile["items"].append(item)
            panel.autotrain()


@contextlib.contextmanager
def slow_note(what):
    """Что держало панель дольше SLOW_NOTE секунд: строка в Termux, чтобы по ней найти причину."""
    began = time.time()
    try:
        yield
    finally:
        if time.time() - began >= SLOW_NOTE:
            print(yellow(f"⏱ Панель была занята {time.time() - began:.1f} с: {what}"), flush=True)


def serve(app, args):
    """Панель доступна только с этого телефона и только по секретной ссылке."""
    instance = single_instance(app.db_path, "panel")
    if instance is None:
        sys.exit("Панель NEIRO уже запущена в другом окне Termux. Закройте её (Ctrl+C) "
                 "и запустите снова: две панели портят очередь и оценки.")
    panel = Panel(app, args, lazy=True)
    panel.later = True
    # Start one incremental recursive scan in the background. Cached photos
    # Cached photos are skipped; only new or changed files are decoded and indexed.
    panel.start("scan")
    token = app.store.get("token") or secrets.token_urlsafe(12)
    app.store.put("token", token)        # ссылка не меняется после перезапуска
    if shutil.which("termux-wake-lock"):
        subprocess.run(["termux-wake-lock"], check=False)
    lock = panel.lock
    site = SiteBrowser(panel, lock)

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *_):
            pass

        def send(self, body, kind):
            self.send_response(200)
            self.send_header("Content-Type", kind)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)

        def query(self):
            url = urlparse(self.path)
            q = {k: v[0] for k, v in parse_qs(url.query).items()}
            host = self.headers.get("Host", "").split(":")[0]
            ok = (host in ("127.0.0.1", "localhost") and
                  secrets.compare_digest(q.get("t", ""), token))
            return url.path, q, ok

        def do_GET(self):
            route, q, ok = self.query()
            if not ok:
                return self.send_error(403)
            html_type = "text/html; charset=utf-8"
            try:
                if route == "/":
                    self.send(PANEL.encode(), html_type)
                elif route == "/img":
                    # Без общего замка: фото не ждут, пока панель занята другим.
                    wanted = int(q.get("id", 0))
                    item = (panel.items.get(wanted) or panel.grid_items.get(wanted)
                            or panel.best_items.get(wanted) or panel.check_items.get(wanted) or panel.mirror.get(wanted) or panel.super.get(wanted) or panel.saved_items.get(wanted)
                            or panel.versus.get(wanted) or panel.recent_items.get(wanted) or panel.sweep_items.get(wanted))
                    path = item["path"] if item else None
                    side = 360 if q.get("s") == "360" else 1000          # миниатюры сетки меньше
                    if not path:
                        return self.send_error(404)
                    try:
                        if not Path(path).is_file():
                            return self.send_error(404, "Photo file not found")   # ASCII: заголовок HTTP не принимает кириллицу
                        payload = cached_jpeg(app.db_path.parent / "thumbs", path, side)
                        self.send(payload, "image/jpeg")
                    except Exception as exc:
                        print(yellow(f"Превью не удалось: {type(exc).__name__}: {exc}"))
                        return self.send_error(415, "Cannot decode image")
                elif route == "/simg":
                    found = site.preview(int(q.get("id", 0)))
                    if not found:
                        return self.send_error(404)
                    self.send(*found)
                elif route == "/fimg":                  # превью с найденного сайта
                    shot = app.db_path.parent / "sites_shots" / Path(q.get("f", "")).name
                    if shot.suffix != ".jpg" or not shot.is_file():
                        return self.send_error(404)
                    self.send(shot.read_bytes(), "image/jpeg")
                elif route == "/pic":
                    # Крупное фото из отчёта. Только файлы, известные индексу: произвольные пути не отдаём.
                    requested = q.get("p", "")
                    with lock:
                        known = app.store.db.execute("SELECT 1 FROM photos WHERE path=?", (requested,)).fetchone()
                    if not requested or not known or not Path(requested).is_file():
                        return self.send_error(404)
                    try:
                        self.send(cached_jpeg(app.db_path.parent / "thumbs", requested, 1600), "image/jpeg")
                    except Exception as exc:
                        print(yellow(f"Фото не удалось: {type(exc).__name__}: {exc}"))
                        return self.send_error(415, "Cannot decode image")
                elif route == "/report":
                    # Отчёт тяжёлый: формируем его отдельно, не блокируя кнопки.
                    target = app.home / "report.html"
                    try:
                        with lock:                 # свежий отчёт при каждом открытии, а не старый файл
                            report(app, open_it=False, web=True)
                    except Exception as exc:
                        print(yellow(f"Отчёт: {type(exc).__name__}: {exc}"))
                    if not target.is_file():
                        return self.send(
                            "<meta charset=utf-8><h2>Сначала обучите "
                            "модель.</h2>".encode(), html_type)
                    # секрет в файл на диске не пишем: там метка, ссылка получает токен только при показе
                    self.send(target.read_bytes().replace(b"__TOKEN__", token.encode()), html_type)
                else:
                    self.send_error(404)
            except ConnectionError:
                pass                      # браузер закрыл вкладку: не страшно
            except (OSError, ValueError, SyntaxError) as exc:
                print(yellow(f"Панель: {exc}"))

        def do_POST(self):
            route, _, ok = self.query()
            def next_photo(d):
                panel.set_best_scope(d)
                panel.set_best_auto(d)
                panel.set_best_top(d)
                return panel.reply(d["mode"], min_score=d.get("min_score"))
            actions = {"/next": next_photo, "/nav": panel.nav,
                       "/rate": panel.rate, "/undo": panel.undo,
                       "/act": panel.act, "/status": panel.status,
                       "/folder": panel.folder,
                       "/grid": panel.grid, "/gridsave": panel.grid_save, "/gridundo": panel.grid_undo,
                       "/best": panel.best_grid, "/bestsave": panel.best_download, "/grab": panel.grab,
                       "/trainer": panel.trainer, "/smart": panel.smart_config, "/ready": panel.ready_check, "/sites": panel.sites, "/finds": panel.finds, "/versus": panel.versus_step, "/mirror": panel.mirror_step, "/super": panel.super_step, "/sitefav": panel.site_fav, "/recent": panel.recent_photos, "/sweepgo": panel.sweep_go, "/recentrate": panel.recent_rate, "/topsave": panel.top_save, "/kept": panel.kept_edit, "/saved": panel.saved_photos, "/recheck": panel.recheck, "/flip": panel.flip,
                       "/favtags": panel.fav_tags, "/tagfav": panel.tag_fav}
            outside = {"/site": site.show, "/sitemore": site.more, "/sitelike": site.like, "/sitestate": site.states, "/lowgrab": site.low, "/sweep": panel.sweep_list}   # сеть и обход папок: без общего замка
            actions.update(outside)
            if not ok or route not in actions:
                return self.send_error(403)
            try:
                size = int(self.headers.get("Content-Length", 0))
                if size > 4_000_000:
                    return self.send_error(413)
                body = b""
                while len(body) < size:              # тело может прийти частями
                    piece = self.rfile.read(size - len(body))
                    if not piece:
                        break
                    body += piece
                if len(body) < size:                  # браузер оборвал запрос: тихо, без ошибки в консоли
                    return
                data = json.loads(body)
                if route in outside:
                    panel.last_user = time.time()
                    try:
                        result = outside[route](data)
                    except Exception as exc:
                        print(red(f"Просмотр сайта: {type(exc).__name__}: {exc}"))
                        result = {"items": [], "tags": [], "msg": f"Ошибка: {exc}"}
                    return self.send(json.dumps(result).encode(), "application/json")
                with lock, slow_note(route):
                    if route != "/status":
                        panel.last_user = time.time()
                    try:
                        result = actions[route](data)
                    except Exception as exc:    # ошибка видна в панели
                        print(red(f"Ошибка: {type(exc).__name__}: {exc}"))
                        result = {"stats": "", "item": None,
                                  "msg": f"Ошибка: {exc}"}
                self.send(json.dumps(result).encode(), "application/json")
            except ConnectionError:
                pass
            except (OSError, ValueError) as exc:
                print(yellow(f"Панель: {exc}"))

    stopping = threading.Event()

    def heartbeat():
        """«Умный режим» живёт в панели, а не в странице: браузер можно закрыть."""
        while not stopping.wait(1 if panel.loading else SMART_TICK):
            with lock:
                if stopping.is_set() or not (panel.smart_on or panel.smart_get().get("once") or panel.night().get("stage")):
                    continue
                try:
                    with slow_note("состояние"):
                        panel.status({"tags_rev": panel.tags_rev})
                    with slow_note("автопилот"):
                        panel.smart_tick()
                except Exception as exc:
                    print(yellow(f"Умный режим: {type(exc).__name__}: {exc}"))

    def preparer():
        """Тяжёлые списки и миниатюры первых экранов готовятся заранее, поэтому кнопки открывают их сразу."""
        while not stopping.wait(2):
            try:
                panel.ready_round(stopping.is_set)
            except Exception as exc:
                print(yellow(f"Готовлю экраны: {type(exc).__name__}: {exc}"))
                stopping.wait(30)

    threading.Thread(target=heartbeat, daemon=True).start()
    threading.Thread(target=preparer, daemon=True).start()
    try:
        server = ThreadingHTTPServer(("127.0.0.1", args.port), Handler)
    except OSError:
        server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    server.daemon_threads = True
    server.block_on_close = False
    url = f"http://127.0.0.1:{server.server_address[1]}/?t={token}"
    box("Панель запущена", ["Открываю в браузере.",
                            "Termux не закрывайте. Стоп: CTRL + C"])
    print(url, flush=True)
    opener = shutil.which("termux-open-url")
    if opener:
        subprocess.run([opener, url], check=False)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print(yellow("\nОстанавливаю панель…"))
    finally:
        stopping.set()
        server.server_close()
        if panel.busy():
            print(yellow("Жду конца фоновой задачи (CTRL+C ещё раз: не ждать)"))
            panel.worker.wait()
        elif panel.dirty:
            try:                                  # итоговое обучение: тоже под блокировкой и с backup
                with job_lock(app.db_path, "train"):
                    backup_db(app.db_path)
                    train(app.store)
            except (JobBusy, sqlite3.Error, OSError) as exc:
                print(yellow(f"Итоговое обучение пропущено: {exc}"))


# ───────────────────────────── 8. CLI и меню ────────────────────────────
def build_parser():
    p = argparse.ArgumentParser(description="Отбор фото по вашему вкусу")
    p.add_argument("command", nargs="?", default="menu", choices=[
        "menu", "scan", "rate", "pick", "train", "stats", "import",
        "reset-offered", "report", "panel", "self", "job", "vision-index"])
    p.add_argument("--act", help=argparse.SUPPRESS)
    p.add_argument("--folder", help=argparse.SUPPRESS)
    p.add_argument("--label", help=argparse.SUPPRESS)
    p.add_argument("--scope", help=argparse.SUPPRESS)
    p.add_argument("--count", type=int, help=argparse.SUPPRESS)
    p.add_argument("--port", type=int, default=8765)
    p.add_argument("--liked", dest="liked_from",
                   help="папка с вашими лайкнутыми (для import)")
    p.add_argument("--source", help="папка с фото (запоминается)")
    p.add_argument("--home", help="где лежат review/liked/disliked")
    p.add_argument("--db", default="~/.curator/curator.db")
    p.add_argument("--vision-model", help="путь к ONNX image encoder MobileCLIP")
    p.add_argument("--threshold", type=float, default=7.0)
    p.add_argument("--min", type=int, default=10, dest="minimum")
    p.add_argument("--max", type=int, default=40, dest="maximum")
    p.add_argument("--auto-relax", action="store_true")
    p.add_argument("--review", action="store_true",
                   help="оценивать последний отбор")
    p.add_argument("--move", action="store_true",
                   help="устаревший флаг; оригиналы всегда только копируются")
    p.add_argument("--workers", type=int, default=2,
                   help="число параллельных обработчиков (для Android обычно 2)")
    return p


HEAVY_COMMANDS = {"scan", "train", "self", "import", "pick", "vision-index"}


def run(app, command, args):
    if command in HEAVY_COMMANDS:
        try:
            with job_lock(app.db_path, command):
                if command in ("train", "self", "import"):
                    backup_db(app.db_path)
                return run_unlocked(app, command, args)
        except JobBusy as exc:
            sys.exit(str(exc))
    return run_unlocked(app, command, args)


def run_unlocked(app, command, args):
    if command == "job":
        if hasattr(os, "nice"):
            # фоновая задача берёт только то, что не нужно сборщику и панели: рядом с ним отбор
            # при скачивании шёл вчетверо медленнее, а теперь почти с полной скоростью
            with contextlib.suppress(OSError):
                os.nice(19 if args.act in VEC_JOBS else 10)
        run_job(app, args)
    elif command == "vision-index":
        vision_index(app)
    elif command == "scan":
        scan(app)
    elif command == "rate":
        rate(app, args.review)
    elif command == "pick":
        maximum = max(1, args.maximum)
        pick(app, args.threshold, max(0, min(args.minimum, maximum)),
             maximum, args.auto_relax)
    elif command == "train":
        if train(app.store):
            dashboard(app)
    elif command == "panel":
        serve(app, args)
    elif command == "self":
        print(self_train(app))
    elif command == "report":
        report(app)
    elif command == "stats":
        dashboard(app)
    elif command == "import":
        import_folders(app)
    elif command == "reset-offered":
        with app.store.db:
            app.store.db.execute("DELETE FROM offered")
        print(green("Список предложенных и пропущенных очищен."))


def menu(app, args):
    actions = {"1": "scan", "2": "rate", "3": "pick", "4": "review",
               "5": "stats", "6": "import", "7": "train", "8": "report", "9": "panel"}
    while True:
        box("CURATOR AI PRO v4 VISION", ["1 сканировать    2 оценивать",
                        "3 отобрать       4 оценить отбор",
                        "5 панель         6 импорт папок",
                        "7 обучить        8 графики",
                        "9 ПАНЕЛЬ в браузере      q выход"])
        choice = ask("> ")
        if choice in ("q", "й"):
            return
        command = actions.get(choice)
        if not command:
            continue
        args.review = command == "review"
        if command == "pick":
            text = ask(f"Порог [{args.threshold}]: ")
            value = parse_score(text) if text else None
            if value is not None:
                args.threshold = value
        try:
            run(app, "rate" if command == "review" else command, args)
        except KeyboardInterrupt:
            print(yellow("\nПрервано, прогресс сохранён."))


class SafeStream:
    """Вывод в терминал не должен убивать панель: если трубка к журналу оборвалась (tee закрыл Android),
    запись молча пропускается вместо BrokenPipeError и тихого завершения с кодом 1."""

    def __init__(self, stream):
        self._stream = stream

    def write(self, text):
        try:
            return self._stream.write(text)
        except (OSError, ValueError):
            return len(text)

    def flush(self):
        try:
            self._stream.flush()
        except (OSError, ValueError):
            pass

    def __getattr__(self, name):
        return getattr(self._stream, name)


def main():
    sys.stdout, sys.stderr = SafeStream(sys.stdout), SafeStream(sys.stderr)
    args = build_parser().parse_args()

    def stop(*_):
        raise KeyboardInterrupt

    signal.signal(signal.SIGTERM, stop)
    try:
        app = App(args)
        if args.command == "menu":
            menu(app, args)
        else:
            run(app, args.command, args)
    except KeyboardInterrupt:
        print(yellow("\nПрервано. Сохранённое не потеряно."))
        sys.exit(130)
    except sqlite3.Error as exc:
        sys.exit(f"Ошибка базы: {exc}")
    except OSError as exc:
        sys.exit(f"Ошибка файлов: {exc}")


if __name__ == "__main__":
    main()