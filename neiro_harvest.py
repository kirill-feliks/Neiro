#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""NEIRO Harvest — сборщик фотографий с сайта в отдельную папку.

Как пользоваться (Termux):
    python neiro_harvest.py                 # меню с вопросами
    python neiro_harvest.py URL --max 200   # сразу, без вопросов

Что делает:
  • обходит страницу по ссылке и страницы категорий/пагинации в пределах сайта;
  • собирает самые крупные версии картинок (srcset, ссылки на полный размер);
  • отбрасывает мелочь, битые файлы и точные/почти-точные дубликаты;
  • кладёт результат в <фото>/Harvest/<сайт>/ и ведёт harvest_manifest.jsonl;
  • потом в панели NEIRO: «🔄 Найти новые фото и папки», выберите эту папку
    и нажмите «⭐ Лучшие фото» — модель отсортирует по вашему вкусу.

Правила, которые нельзя отключить:
  • соблюдается robots.txt сайта и пауза между запросами;
  • нет входа в аккаунты, куки и обхода платного доступа;
  • существующие файлы не перезаписываются и не удаляются;
  • локальные и частные адреса запрещены (кроме --allow-local для тестов).
Скачивайте только то, что вам разрешено использовать: ответственность за
соблюдение правил сайта и авторских прав лежит на вас.

Только стандартная библиотека; Pillow (уже нужен NEIRO) — для проверки картинок.
"""
from __future__ import annotations

import argparse
import threading
import concurrent.futures
import contextlib
import errno
import functools
import hashlib
import math
import shutil
import io
import ssl
import itertools
import http.client
import ipaddress
import json
import os
import random
import re
import selectors
import socket
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import urllib.robotparser
import zlib
from collections import Counter, deque
from html import escape, unescape
from html.parser import HTMLParser
from pathlib import Path

try:
    from PIL import Image, ImageFile, ImageFilter, ImageStat
except ImportError:                       # без Pillow работаем по размеру в байтах
    Image = None

USER_AGENT = "NEIRO-Harvest/1.0 (personal photo curator; respects robots.txt)"
DEFAULT_ROOT = "/storage/emulated/0/JuicyVault"
IMAGE_EXT = {".jpg", ".jpeg", ".png", ".webp"}
MAX_PAGE_BYTES = 3_000_000
MAX_IMAGE_BYTES = 25_000_000
IDLE_MAX = 20.0                   # дольше простоявшее соединение не используем
HEAD_BYTES = 120_000              # начала файла хватает, чтобы узнать размер фото
MANIFEST = "harvest_manifest.jsonl"
# Служебные картинки сайта: логотипы, иконки, аватары, реклама и т.п.
JUNK_RE = re.compile(r"(logo|icon|favicon|avatar|sprite|banner|advert|(?<![a-z])ads?(?![a-z])|"
                     r"emoji|badge|button|placeholder|spinner|loader|captcha|watermark|"
                     r"pixel|tracking|social|flag-|gravatar)", re.I)
SRC_ATTRS = ("src", "data-src", "data-original", "data-lazy-src", "data-full",
             "data-large", "data-zoom-src")


# ───────────────────────────── разбор HTML ─────────────────────────────
class PageParser(HTMLParser):
    """Достаёт ссылки на страницы и кандидаты-картинки (с приоритетом размера)."""

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.links: list[str] = []
        self.images: list[tuple[int, str]] = []     # (приоритет, url)
        self._anchor: str | None = None
        self._anchor_has_img = False
        self._base: str | None = None
        self.junk: set[str] = set()                  # url, помеченные как логотип/иконка/реклама
        self.thumb_links: list[str] = []             # ссылки, внутри которых картинка: «клик по фото → страница галереи»
        self.preview_imgs: set[str] = set()          # картинки-превью внутри таких ссылок (сами по себе не нужны)
        self._anchor_imgs: list[str] = []
        self.link_items: list[tuple[str, str]] = []  # (href, текст ссылки): названия тегов
        self.keywords: list[str] = []                # <meta name="keywords"> страницы
        self._anchor_text: list[str] = []

    @staticmethod
    def _best_from_srcset(value: str) -> str | None:
        best, best_weight = None, -1.0
        for part in value.split(","):
            pieces = part.strip().split()
            if not pieces:
                continue
            weight = 1.0
            if len(pieces) > 1:
                match = re.fullmatch(r"([\d.]+)[wx]", pieces[1])
                if match:
                    weight = float(match.group(1))
            if weight > best_weight:
                best, best_weight = pieces[0], weight
        return best

    def handle_starttag(self, tag, attrs):
        a = {k: (v or "") for k, v in attrs}
        if tag == "base" and a.get("href"):
            self._base = a["href"]
        elif tag == "a" and a.get("href"):
            self._anchor, self._anchor_has_img = a["href"], False
            self._anchor_imgs = []
            self._anchor_text = []
            self.links.append(a["href"])
        elif tag in ("img", "source"):
            self._anchor_has_img = True
            hint = " ".join(a.get(k, "") for k in ("class", "id", "alt", "title", "name"))
            if tag == "img" and a.get("width", "").isdigit() and int(a["width"]) < 120:
                hint += " icon"
            for name in SRC_ATTRS:
                if a.get(name) and (JUNK_RE.search(hint) or JUNK_RE.search(
                        urllib.parse.urlsplit(a[name]).path.rsplit("/", 1)[-1])):
                    self.junk.add(a[name])
            srcset = a.get("srcset") or a.get("data-srcset") or ""
            best = self._best_from_srcset(srcset) if srcset else None
            if self._anchor is not None:
                self._anchor_imgs += [a[name] for name in SRC_ATTRS if a.get(name)] + ([best] if best else [])
            if best:
                self.images.append((3, best))
            for name in SRC_ATTRS:
                if a.get(name):
                    self.images.append((2 if name != "src" else 1, a[name]))
        elif tag == "meta" and a.get("property") in ("og:image", "twitter:image"):
            if a.get("content"):
                self.images.append((2, a["content"]))
        elif tag == "meta" and a.get("name") == "twitter:image" and a.get("content"):
            self.images.append((2, a["content"]))
        elif tag == "meta" and (a.get("name") or "").lower() == "keywords" and a.get("content"):
            self.keywords = [x for x in a["content"].split(",") if x.strip()][:40]

    def handle_data(self, data):
        if self._anchor is not None:
            self._anchor_text.append(data)

    def handle_endtag(self, tag):
        if tag == "a":
            if self._anchor:
                self.link_items.append((self._anchor, " ".join("".join(self._anchor_text).split())))
            if self._anchor and self._anchor_has_img and \
                    os.path.splitext(urllib.parse.urlsplit(self._anchor).path)[1].lower() in IMAGE_EXT:
                self.images.append((4, self._anchor))      # ссылка на полный размер
            elif self._anchor and self._anchor_has_img:
                self.thumb_links.append(self._anchor)
                self.preview_imgs.update(self._anchor_imgs)
            self._anchor = None

    @property
    def base(self):
        return self._base


# Видео: длительность на превью, ролик при наведении, адрес «/videos/…». Нам нужны только фото
DURATION = re.compile(r"(?<![\d:.])(?:\d{1,2}:)?\d{1,2}:[0-5]\d(?![\d:])")
NOT_LENGTH = re.compile(r"\d{1,4}[./-]\d{1,2}[./-]\d{2,4}|photo|\bpics?\b|pictures|images|\bago\b|today|posted|фото|назад|сегодня|вчера", re.I)
LENGTH_CLASS = re.compile(r"dur|length|runtime", re.I)
FILM_PATH = re.compile(r"(?:^|/)(?:videos?|vids?|watch|movies?|films?|clips?|embed|xvideos?)(?:[/.?&=_-]|\d|$)", re.I)


def film_attrs(attrs: dict) -> bool:
    return any(re.search(r"\.(?:mp4|webm|m3u8|gifv)(?:$|[?#])", value, re.I) for value in attrs.values() if value)


def film_link(url: str | None) -> bool:
    """Ссылка на ролик, а не на съёмку. Тег «video games» роликом не считается."""
    return bool(url and FILM_PATH.search(urllib.parse.urlsplit(url).path)) and not is_image_link(url) and not is_single_tag(url)


def film_page(html: str) -> bool:
    """Страница одного ролика: так она сама называет себя для поисковиков и соцсетей."""
    return bool(re.search(r"""property=["']og:video|content=["']video\.|["']@type["']\s*:\s*["']VideoObject|itemtype=["'][^"']*VideoObject|kt_player\(""",
                          html[:400_000], re.I))


class TileParser(HTMLParser):
    """Страница так, как её видит человек: превью по порядку, куда они ведут, и ссылка «дальше»."""
    NEXT_RE = re.compile(r"^(next|следующ\S*|вперед|вперёд|дальше|older|more)\b|^[»›>→]+$", re.I)

    def __init__(self, page_url: str):
        super().__init__(convert_charrefs=True)
        self._class = ""
        self.page = self.base = page_url
        self.tiles: list[dict] = []               # {"href": страница|None, "src": превью, "text": подпись}
        self.next: str | None = None
        self.links: list[tuple[str, str]] = []
        self._a: dict | None = None

    @staticmethod
    def _source(a: dict) -> str | None:
        for name in ("data-src", "data-original", "data-lazy-src", "data-lazy", "data-thumb", "src"):
            value = a.get(name, "").strip()
            if value and not value.startswith("data:"):
                if name == "src" and re.search(r"blank|spacer|placeholder|loading|/1x1", value, re.I):
                    continue                      # заглушка: настоящий адрес лежит в другом атрибуте
                return value
        for name, value in a.items():             # у каждого сайта своё имя: data-img, data-preview, data-webp…
            if name.startswith("data-") and is_image_link(value.strip()) and " " not in value.strip():
                return value.strip()
        srcset = a.get("srcset") or a.get("data-srcset") or ""
        return srcset.split(",")[0].split()[0] if srcset.strip() else None

    def handle_starttag(self, tag, attrs):
        a = {k: (v or "") for k, v in attrs}
        self._class = a.get("class", "")
        if tag == "base" and a.get("href"):
            self.base = urllib.parse.urljoin(self.page, a["href"])
        elif tag == "link" and a.get("rel", "").lower() == "next":
            self.next = self.next or clean_url(self.base, a.get("href", ""))
        elif tag == "a":
            self._a = {"href": unwrap(clean_url(self.base, a.get("href", "")), self.page), "text": [], "tile": None,
                       "next": "next" in f"{a.get('rel', '')} {a.get('class', '')}".lower().replace("-", " ").split(),
                       "video": film_attrs(a)}
        style = re.search(r"background(?:-image)?\s*:[^;]*url\(['\"]?([^'\")]+)", a.get("style", ""))
        raw = self._source(a) if tag == "img" or tag == "source" and self._a else style.group(1) if style and self._a else None
        src = clean_url(self.base, raw) if raw else None
        if not src:
            return
        hint = " ".join(a.get(k, "") for k in ("class", "id", "alt", "title")) + " " + src.rsplit("/", 1)[-1]
        if JUNK_RE.search(hint) or (a.get("width", "").isdigit() and int(a["width"]) < 60):
            return
        if self._a and self._a["tile"]:
            return                                # вторая картинка той же ссылки (кадр при наведении)
        tile = {"href": self._a["href"] if self._a else None, "src": src, "text": a.get("alt") or a.get("title") or "",
                "video": film_attrs(a) or bool(self._a and self._a["video"])}
        if self._a:
            if not tile["href"]:
                return
            self._a["tile"] = tile
        self.tiles.append(tile)

    def handle_data(self, data):
        if self._a is not None:
            self._a["text"].append(data)
        elif self.tiles and LENGTH_CLASS.search(self._class) and DURATION.search(data):
            self.tiles[-1]["video"] = True        # «12:34» рядом с превью

    def handle_endtag(self, tag):
        if tag != "a" or self._a is None:
            return
        a, self._a = self._a, None
        text = " ".join("".join(a["text"]).split())
        if a["tile"] and DURATION.search(text) and not NOT_LENGTH.search(text):      # «12:34» на самом превью, а не время публикации
            a["tile"]["video"] = True
        if a["href"] and text:
            self.links.append((a["href"], text[:80]))
        if a["href"] and not a["tile"] and not self.next and (a["next"] or self.NEXT_RE.search(text)):
            self.next = a["href"]


def is_image_link(url: str | None) -> bool:
    return os.path.splitext(urllib.parse.urlsplit(url or "").path)[1].lower() in IMAGE_EXT


def _site_of(url: str) -> str:
    return ".".join(urllib.parse.urlsplit(url).netloc.lower().split(":")[0].split(".")[-2:])


# Такие сайты и теги не предлагаем никогда: намёк на несовершеннолетних, съёмка без согласия, насилие
UNSAFE = re.compile(r"teen|young|under-?\s?age|jail-?\s?bait|loli|shota|child|kids?(?![a-z])|preteen|school|girl-?scout|"
                    r"дет(?:и|ск|ям)|малолет|подрост|школьн|\bюн(?:ая|ые|ых|ой)|несовершеннолет|"
                    r"leak|hidden-?\s?cam|spy-?\s?cam|voyeur|candid|upskirt|downblouse|creepshot|revenge|stolen|hacked|deepfake|nudif|"
                    r"undress-?\s?ai|слив|скрыт\w* камер|подгляд|\brape|\bforced|изнасил|насил|incest|инцест|bestial|zoophil|зоофил", re.I)
# На этих именах у каждого свой сайт: name.blogspot.com, site.co.uk
MANY_SITES = {"co", "com", "org", "net", "blogspot", "tumblr", "wordpress", "livejournal", "ucoz", "narod"}


def site_host(url: str) -> str:
    return urllib.parse.urlsplit(url).netloc.lower().removeprefix("www.")


def site_key(url: str) -> str:
    """Имя сайта без www и поддоменов: «https://www.pics.site.com/x» → «site.com»."""
    try:
        host = urllib.parse.urlsplit(url).netloc.lower().rpartition("@")[2]
    except ValueError:
        return ""
    parts = host.partition(":")[0].split(".")
    if len(parts) < 2 or all(part.isdigit() for part in parts):
        return host
    return ".".join(parts[-3 if len(parts) > 2 and parts[-2] in MANY_SITES else -2:])


# Запрос по-русски → как это называют теги на сайтах: начало слова → тег
ASK_WORDS = {
    "чулк": "stockings", "чулок": "stockings", "колгот": "pantyhose", "бель": "lingerie", "купальник": "bikini", "бикини": "bikini", "плать": "dress",
    "юбк": "skirt", "каблук": "heels", "туфл": "heels", "сапог": "boots", "сапож": "boots", "джинс": "jeans", "шорт": "shorts", "трус": "panties",
    "лифчик": "bra", "корсет": "corset", "сетк": "fishnet", "латекс": "latex", "кож": "leather", "прозрачн": "sheer", "очк": "glasses", "тату": "tattoo",
    "блондин": "blonde", "брюнет": "brunette", "рыж": "redhead", "азиат": "asian", "латин": "latina", "мулат": "ebony", "пышн": "curvy", "стройн": "slim",
    "зрел": "mature", "милф": "milf", "модел": "model", "девуш": "babes", "женщин": "women", "волос": "hair", "ног": "legs", "ножк": "legs",
    "груд": "boobs", "сись": "boobs", "попк": "ass", "попа": "ass", "попу": "ass", "поп": "ass", "жоп": "ass", "голы": "nude", "голая": "nude", "обнаж": "nude", "ню": "nude",
    "эрот": "erotic", "секс": "sexy", "порн": "porn", "косплей": "cosplay", "пляж": "beach", "мор": "beach", "бассейн": "pool", "душ": "shower", "ванн": "bath",
    "спорт": "fitness", "фитнес": "fitness", "йог": "yoga", "зеркал": "mirror", "селфи": "selfie", "природ": "outdoor", "улиц": "outdoor", "спальн": "bedroom",
    "черн": "black", "красн": "red", "бел": "white", "син": "blue", "розов": "pink", "больш": "big", "длинн": "long", "коротк": "short"}
ASK_SKIP = {"фото", "фотки", "фотографии", "картинки", "сайт", "сайты", "с", "со", "в", "во", "на", "и", "the", "a", "with", "in", "and", "photo", "photos", "pics", "pictures"}
ASK_PLAIN = {"black", "red", "white", "blue", "pink", "big", "long", "short", "sexy", "hair", "babes", "women", "model", "nude"}      # отдельно от остальных слов ничего не уточняют


ASK_MAX = 12                     # столько тегов можно искать сразу


def ask_words(text: str, known=()) -> tuple[str, dict[str, float]]:
    """Запрос человека, можно несколько тегов через запятую → («тег, тег», {тег: вес}). Русское переводит, опечатки правит."""
    parts = [ask_one(part, known) for part in re.split(r"[,;\n]+", str(text))]
    parts = list({phrase: (phrase, weights) for phrase, weights in parts if phrase}.values())[:ASK_MAX]
    return ", ".join(phrase for phrase, _w in parts), {**{w: v for _p, weights in parts for w, v in weights.items()}, **{p: 1.0 for p, _w in parts}}


def ask_one(text, known):
    import difflib
    words, tags = [], {w for name in known for w in re.findall(r"\w+", name.casefold())} | {w for v in ASK_WORDS.values() for w in v.split()}
    for word in re.findall(r"\w+", str(text).casefold().replace("ё", "е"))[:6]:
        if word in ASK_SKIP:
            continue
        if re.search("[а-я]", word):
            alike = {s: difflib.SequenceMatcher(None, word[:len(s)], s).ratio() for s in ASK_WORDS if len(s) > 3}
            near = max(alike, key=alike.get)
            stem = max((s for s in ASK_WORDS if word.startswith(s)), key=len, default=near if alike[near] > 0.74 else None)
            words.append(ASK_WORDS.get(stem, word))
        else:
            near = [] if word in tags or word.rstrip("s") in tags else difflib.get_close_matches(word, tags, 1, 0.85)
            words.append(near[0] if near else word)
    words = list(dict.fromkeys(words))
    phrase = " ".join(words)
    return phrase, {**({w: 0.4 for w in words if w not in ASK_PLAIN} if len(words) > 1 else {}), **({phrase: 1.0} if phrase else {})}


def search_words(url: str) -> str:
    """Что искали на странице поиска сайта: «/?s=red+dress», «/search?q=red+dress» → «red dress». Иначе пусто."""
    found = re.search(r"[?&](?:q|query|search|search_query|keywords?|s)=([^&#]{2,80})", url, re.I)
    words = urllib.parse.unquote_plus(found[1]).casefold().strip() if found else ""
    return "" if re.fullmatch(r"[\W\d_]*|[0-9a-f]{8,}", words) else words


def leads_away(link: str) -> bool:
    """«/out/15», «/go.php?id=3»: счётчик переходов на чужой сайт. Чужие сайты проверяет искатель, сбор туда не ходит."""
    return bool(re.search(r"(?:^|/)(?:out|go|goto|visit|away|exit|jump|redirect|trade|link)(?:\.\w+)?(?:/|$)", urllib.parse.urlsplit(link).path, re.I))


def unwrap(link: str | None, page_url: str) -> str | None:
    """«/out.php?url=https://…» своего сайта → сам адрес: так сборники ссылаются на галереи и на соседей."""
    inner = link and site_key(link) == site_key(page_url) and re.search(r"[?&][\w-]+=(https?(?::|%3A)(?:/|%2F){2}[^&#]+)", link, re.I)
    return clean_url(page_url, urllib.parse.unquote(inner[1])) if inner else link


def outside_links(parser, page_url: str) -> dict[str, tuple[str, str]]:
    """Ссылки страницы на чужие сайты: {сайт: (адрес, подпись)}. Видит и адрес внутри «/out.php?url=…»."""
    here, found = site_key(page_url), {}
    for raw, text in parser.link_items:
        named = re.fullmatch(r"(?:https?://)?((?:[a-z0-9-]+\.)+[a-z]{2,8})/?", text.strip(), re.I)      # «/out/15», а подпись «site.com»
        if "http" not in raw and not raw.startswith("//"):
            if not named or named[1].lower().endswith((".jpg", ".jpeg", ".png", ".webp", ".gif", ".html", ".htm", ".php", ".mp4", ".zip")):
                continue
            raw = f"https://{named[1].lower()}/"
        link = unwrap(clean_url(page_url, raw), page_url)
        site = site_key(link) if link else ""
        if "." in site and site != here:
            found.setdefault(site, (link[:300], text[:80]))
    return found


def page_view(html: str, page_url: str, tiles_only: bool = False) -> dict:
    """Превью страницы в порядке сайта. kind: photo — сам кадр, page — ссылка на галерею или страницу фото."""
    parser = TileParser(page_url)
    try:
        parser.feed(html)
    except Exception:
        pass
    here, seen, tiles, films = urllib.parse.urlsplit(page_url), set(), [], 0
    # Сайт-сборник: почти все превью ведут на другие сайты. Тогда это содержимое, а не реклама.
    away = sum(bool(t["href"]) and _site_of(t["href"]) != _site_of(page_url) for t in parser.tiles)
    collector = away >= 8 and away > 0.6 * len(parser.tiles)
    for tile in parser.tiles:
        href = tile["href"]
        photo = href is None or is_image_link(href)
        key = href or tile["src"]
        if key in seen:
            continue
        if not photo:
            to = urllib.parse.urlsplit(href)
            if _site_of(href) != _site_of(page_url) and not collector or not to.path.strip("/") \
                    or (to.path.rstrip("/"), to.query) == (here.path.rstrip("/"), here.query):
                continue                          # реклама, логотип, ссылка на саму себя
        seen.add(key)
        if tile["video"] or not photo and film_link(href):
            films += 1
            continue
        tiles.append({"kind": "photo" if photo else "page", "url": key, "src": tile["src"], "text": tile["text"][:80]})
    if any(t["kind"] == "page" or is_image_link(t["url"]) and t["url"] != t["src"] for t in tiles):
        tiles = [t for t in tiles if t["url"] != t["src"]]      # одиночные картинки оформления рядом с настоящими превью
    if tiles_only:
        return {"url": page_url, "tiles": tiles, "videos": films}
    if not parser.next:                           # «дальше» не подписано: ищем номер следующей страницы
        numbers = re.search(r"(?:[?&](?:page|p|paged)=|/page/)(\d+)", page_url)
        want = int(numbers.group(1)) + 1 if numbers else 2
        for href, text in parser.links:
            if text == str(want) and _site_of(href) == _site_of(page_url):
                parser.next = href
                break
    tags = []
    for href, text in parser.links:
        if (looks_like_tag_index(href) and is_single_tag(href) and href not in seen and href != parser.next
                and not text.isdigit() and not TileParser.NEXT_RE.search(text)):
            seen.add(href)
            tags.append({"url": href, "name": text})
    follow = parser.next if parser.next and _site_of(parser.next) == _site_of(page_url) and parser.next != page_url else None
    return {"url": page_url, "tiles": tiles, "videos": films, "next": follow, "tags": tags[:500], "hints": next_hints(html, page_url)}


PORTION_RE = re.compile(r"[?&](?:start|offset|from)=(\d+)", re.I)      # в адресе не номер страницы, а «начиная с какого фото»


def json_page(text: str, page_url: str) -> str | None:
    """Сайт догружает список не страницей, а данными (JSON): собрать из них обычную страницу с превью."""
    def rows(node):
        if isinstance(node, list):
            return [row for item in node for row in rows(item)]
        if not isinstance(node, dict):
            return []
        inner = [row for value in node.values() for row in rows(value)]
        if any(link for link, _image, _name in inner):
            return inner                          # это обёртка вокруг списка, а не сама съёмка
        words = [value.strip() for value in node.values() if isinstance(value, str)]
        urls = [clean_url(page_url, word) for word in words if re.match(r"(?:https?://|/)\S+$", word)]
        link = next((u for u in urls if u and not is_image_link(u) and _site_of(u) == _site_of(page_url)
                     and urllib.parse.urlsplit(u).path.strip("/")), None)
        image = next((u for u in [*urls, *(row[1] for row in inner)] if u and is_image_link(u)), None)
        name = next((node[k] for k in ("title", "desc", "alt", "name") if isinstance(node.get(k), str)), "")
        markup = [(None, None, word) for word in words if "<a " in word.lower()]      # готовый кусок страницы внутри данных
        return markup or ([(link, image, escape(name))] if image else [])

    try:
        found = rows(json.loads(text))[:600]
    except (ValueError, RecursionError):
        return None
    tiles = [name if not image else f'<li><a href="{escape(link)}"><img src="{escape(image)}" alt="{name}"></a></li>' if link
             else f'<li><img src="{escape(image)}" alt="{name}"></li>' for link, image, name in found]
    return "<html><body><ul>" + "".join(tiles) + "</ul></body></html>" if tiles else None


PAGE_KEYS = "page|p|paged|pg|pageno|page_num|pagenum|currentpage"


def page_spot(url: str):
    """Где в адресе номер страницы списка: совпадение, group(1) это номер. None: его не видно."""
    return (re.search(rf"(?<=[?&])(?:{PAGE_KEYS})=(\d+)", url, re.I)
            or re.search(r"(?:/|page[-_/]?|-)(\d{1,3})(?:\.html?|\.php)?/?(?=$|\?)", url, re.I))


def page_number(url: str) -> int:
    """Какая это по счёту страница списка (1, если в адресе не видно)."""
    found = page_spot(url)
    return int(found.group(1)) if found else 1


def next_hints(html: str, url: str) -> list[str]:
    """Адреса следующей страницы, спрятанные в коде: кнопка «ещё» часто хранит их в data-атрибуте или скрипте."""
    want, parts, out = page_number(url) + 1, urllib.parse.urlsplit(url), []
    base = re.sub(r"(?:page[-_/]?)?\d{1,3}/?$", "", parts.path).rstrip("/")
    mark = re.compile(rf"(?:[?&](?:{PAGE_KEYS})=|/page[-_/]?|/){want}(?=$|[/&?#.])", re.I)
    for raw in re.findall(r"""["']([^"'<>\s]{2,300})["']""", html.replace("\\/", "/").replace("&amp;", "&")):
        if not mark.search(raw) or re.search(r"\.(?:js|css|json|svg|woff2?)(?:$|\?)", raw, re.I):
            continue
        link = clean_url(url, raw)
        if (link and link != url and link not in out and not is_image_link(link) and _site_of(link) == _site_of(url)
                and urllib.parse.urlsplit(link).path.startswith(base or "/")):
            out.append(link)
    return out[:4]


def next_guesses(url: str, count: int = 0) -> list[str]:
    """Кнопки «дальше» на странице нет (сайт догружает скриптом): где обычно лежит следующая страница.

    count — сколько превью на странице: нужно сайтам, где в адресе не номер, а «начиная с»."""
    parts = urllib.parse.urlsplit(url)
    build = lambda path, query: urllib.parse.urlunsplit((parts.scheme, parts.netloc, path, query, ""))
    found = re.search(rf"(^|&)(?:{PAGE_KEYS})=(\d+)", parts.query, re.I)
    step = 1
    if not found and count:
        found, step = re.search(r"(^|&)(?:start|offset|from)=(\d+)", parts.query, re.I), count
    if found:
        return [build(parts.path, parts.query[:found.start(2)] + str(int(found.group(2)) + step) + parts.query[found.end(2):])]
    found = re.search(r"(?:/|page[-_]?|-)(\d{1,3})((?:\.html?|\.php)?/?)$", parts.path, re.I)
    if found:
        return [build(parts.path[:found.start(1)] + str(int(found.group(1)) + 1) + found.group(2), parts.query)]
    base = parts.path.rstrip("/")
    query = parts.query + "&" if parts.query else ""
    out = [build(parts.path or "/", query + "page=2"), build(base + "/page/2/", parts.query), build(base + "/2/", parts.query),
           build(parts.path or "/", query + "p=2"), build(base + "/page2/", parts.query), build(base + "/page-2/", parts.query)]
    page = re.search(r"^(.*?)(\.html?|\.php)$", base, re.I)
    if page:
        out[1:] = [build(page.group(1) + "-2" + page.group(2), parts.query), build(page.group(1) + "/2" + page.group(2), parts.query),
                   build(parts.path, query + "p=2")]
    if count:
        out += [build(parts.path or "/", query + f"start={count}"), build(parts.path or "/", query + f"limit={count}&offset={count}")]
    return out

def full_photos(fetcher, url: str, limit: int = 40, max_pages: int = 5):
    """Настоящие крупные кадры за превью: [(варианты адреса, страница, теги)].

    Галерея (несколько кадров внутри её пути) отдаёт свои кадры, страница одного фото — один кадр.
    «Похожие» галереи не открываются."""
    path = urllib.parse.urlsplit(url).path.rstrip("/")
    out, queue, opened, taken = [], [url], set(), set()
    while queue and len(opened) < max_pages and len(out) < limit:
        page = queue.pop(0)
        opened.add(page)
        if not fetcher.allowed(page):
            raise ValueError("robots.txt сайта запрещает открывать эту страницу")
        html = fetcher.page(page)
        if not html:
            continue
        parser = PageParser()
        try:
            parser.feed(html)
        except Exception:
            pass
        tags, view = extract_page_tags(parser, page), page_view(html, page)
        shots = [t["url"] for t in view["tiles"] if t["kind"] == "photo"]
        inner = [t["url"] for t in view["tiles"] if t["kind"] == "page"
                 and urllib.parse.urlsplit(t["url"]).path.startswith(path + "/")]
        if not out and len(shots) < 4 and len(inner) < 4 and film_page(html):
            return []                             # ролик с одной картинкой-заставкой
        if len(shots) < 2 and len(inner) < 2 and not out:
            return [(viewer_images(page)(html), page, tags)]
        for shot in shots:
            if shot not in taken:
                taken.add(shot)
                out.append(([shot], page, tags))
        for viewer in inner:
            if viewer not in taken and len(out) < limit and fetcher.allowed(viewer):
                taken.add(viewer)
                out.append((viewer_images(viewer)(fetcher.page(viewer) or ""), viewer, tags))
        follow = view["next"]
        if follow and follow not in opened and urllib.parse.urlsplit(follow).path.startswith(path):
            queue.append(follow)
    return out[:limit]


VIDEO = re.compile(r"video|movie|\bclips?\b|\bwatch|\btube|\bcams?\b|\blive\b|/embed|sign-?up|/join\b|\bgames?\b", re.I)


ONLY_FILMS = "там видео, а не фото"


def sample_tiles(tiles, count=3):
    """Какие превью открыть для проверки: сначала не видео, по одному из каждого раздела сайта."""
    seen, out = set(), ([], [], [], [])
    for tile in tiles:
        video = bool(VIDEO.search(tile["url"] + " " + tile["text"]))
        part = video, _site_of(tile["url"]), urllib.parse.urlsplit(tile["url"]).path.strip("/").partition("/")[0]
        out[video * 2 + (part in seen)].append(tile)
        seen.add(part)
    return [tile for group in out for tile in group][:count]


def probe(fetcher, url: str, hops: int = 1) -> dict:
    """Годится ли ссылка для сбора: {mark: ok|warn|bad, text}. Открывает страницу, до трёх галерей, по фото из каждой и одно превью."""
    try:
        if not fetcher.allowed(url):
            return {"mark": "bad", "text": "сайт запрещает программам сюда заходить (robots.txt)"}
        began = time.monotonic()
        html = fetcher.page(url)
        spent = time.monotonic() - began
        view = page_view(html or "", url)
        tiles = [t for t in view["tiles"] if fetcher.allowed(t["url"])]
        if len(tiles) < 4:
            first = next((t["url"] for t in view["tags"] if fetcher.allowed(t["url"])), None)
            if first and hops:                    # это список тегов: судим по первому
                return probe(fetcher, first, hops - 1)
            if view["videos"] >= 4:
                return {"mark": "bad", "text": ONLY_FILMS}
            return {"mark": "bad", "text": "не вижу превью: сайт рисует их скриптом, требует вход или это не страница с фото"}
        size, picks = (0, 0), sample_tiles(tiles)
        for tile in picks:
            shots = [([tile["url"]], url)] if tile["kind"] == "photo" else [
                row[:2] for row in full_photos(fetcher, tile["url"], limit=1, max_pages=1)]
            for address, page in [(a, page) for addresses, page in shots for a in addresses[:2]]:
                if fetcher.allowed(address):
                    size = max(size, image_size(fetcher, address, page), key=min)
            if min(size) >= 800:
                break
        if min(size) < 500 and hops:              # превью ведут не на съёмки, а на рубрики: смотрим внутри
            for tile in picks[:2]:
                if tile["kind"] == "page" and len(page_view(fetcher.page(tile["url"]) or "", tile["url"], True)["tiles"]) >= 4:
                    found = probe(fetcher, tile["url"], hops - 1)
                    if found["mark"] != "bad":
                        return found
        if min(size) < 500 and any(t["kind"] == "page" and film_page(fetcher.page(t["url"]) or "") for t in picks[:1]):
            return {"mark": "bad", "text": ONLY_FILMS}
        thumb = tiles[0]["src"]
        small = image_size(fetcher, thumb, url, light=True) if thumb and fetcher.allowed(thumb) else (0, 0)
    except urllib.error.HTTPError as exc:
        return {"mark": "bad", "text": f"сайт не пускает программы (ошибка {exc.code})" if exc.code in (401, 403, 429, 503)
                else f"страница не открылась (ошибка {exc.code})"}
    except (urllib.error.URLError, OSError, ValueError) as exc:
        return {"mark": "bad", "text": f"не открылся: {str(getattr(exc, 'reason', exc))[:80]}"}
    if min(size) < 500:
        return {"mark": "bad", "text": f"превью {len(tiles)}, но крупных фото за ними не нашёл"
                + (f" (самое большое {size[0]}×{size[1]})" if min(size) else "") + ": похоже, там видео или нужен вход"}
    text = f"превью на странице {len(tiles)}, фото {size[0]}×{size[1]}, отвечает за {spent:.1f} с"
    if min(size) < 800:
        return {"mark": "warn", "text": text + ". Фото мельче 800 точек: из тегов такие не беру"}
    if min(small) < Taste.CLEAR:
        return {"mark": "ok", "text": text + ". Превью мелкие, отбор будет медленнее"}
    return {"mark": "ok", "text": text}


def image_size(fetcher, url, page, light=False):
    """Размер картинки по её началу: целиком фото ради этого не качаем."""
    for whole in (False, True):
        try:
            data = fetcher.image(url, page, light=light)[0] if whole else fetcher.head(url, page, light)
            with Image.open(io.BytesIO(data)) as img:
                return img.size
        except (urllib.error.URLError, TimeoutError, ConnectionError):
            break                                 # не отдали: второй раз не просим
        except Exception:
            continue
    return 0, 0


# ───────────────────────────── сетевое ─────────────────────────────
@functools.lru_cache(maxsize=1)
def tls_context():
    """Один на всю программу: читать список сертификатов на каждый сайт заново телефону дорого."""
    return ssl.create_default_context()


def dial(address, timeout=None, source_address=None, known=(), gap=0.25):
    """Соединиться с тем адресом сайта, который ответит первым. Так делают браузеры: у сайта бывает несколько адресов,
    и если мобильная сеть или VPN до первого не достаёт, ждать его незачем."""
    host, port = address
    found = list(known) or [info[4][0] for info in socket.getaddrinfo(host, port, type=socket.SOCK_STREAM)]
    six, four = [a for a in found if ":" in a], [a for a in found if ":" not in a]
    line = [a for pair in itertools.zip_longest(dict.fromkeys(four), dict.fromkeys(six)) for a in pair if a][:6]
    until, later, error, calls = time.monotonic() + (timeout or 20.0), 0.0, None, {}
    with selectors.DefaultSelector() as ready:
        try:
            while line or calls:
                now = time.monotonic()
                if now >= until:
                    raise TimeoutError("timed out")
                if line and (not calls or now >= later):
                    ip = line.pop(0)
                    later = now + gap
                    try:
                        sock = socket.socket(socket.AF_INET6 if ":" in ip else socket.AF_INET, socket.SOCK_STREAM)
                    except OSError as exc:        # на этом телефоне нет IPv6
                        error = exc
                        continue
                    calls[sock] = ip
                    sock.setblocking(False)
                    code = sock.connect_ex((ip, port))
                    if code not in (0, errno.EINPROGRESS, errno.EWOULDBLOCK, errno.EINTR):
                        error = OSError(code, os.strerror(code))
                        del calls[sock]
                        sock.close()
                        later = now
                        continue
                    ready.register(sock, selectors.EVENT_WRITE)
                for key, _mask in ready.select(max(0.0, (min(until, later) if line else until) - time.monotonic())):
                    sock = key.fileobj
                    code = sock.getsockopt(socket.SOL_SOCKET, socket.SO_ERROR)
                    ready.unregister(sock)
                    del calls[sock]
                    if code:
                        error, later = OSError(code, os.strerror(code)), 0.0
                        sock.close()
                        continue
                    sock.setblocking(True)
                    sock.settimeout(timeout)
                    return sock
        finally:
            for sock in calls:
                sock.close()
    raise error or OSError("адрес не найден")


def inflate(data: bytes, coding: str, limit: int) -> bytes:
    """Сжатый ответ → обычный, не больше limit байт: крошечный архив не должен развернуться в гигабайт."""
    if coding.strip().lower() not in ("gzip", "x-gzip") or not data:
        return data
    try:
        return zlib.decompressobj(31).decompress(data, limit)
    except zlib.error as exc:
        raise urllib.error.URLError("сжатый ответ не распаковался") from exc


class Pace:
    """Темп каждого сайта, общий для всех потоков запуска.

    Сайт ответил «слишком часто» (429/503): ждут все потоки, пауза растёт. Дальше всё спокойно: темп понемногу
    возвращается, но к скорости, на которой сайт возмутился, минуту не подходит. Возмутился снова: вдвое дольше, до 10 минут."""
    CALM, TIRED, HOLD, SLOWEST = 8, 6, 60.0, 5.0     # удачных ответов до ускорения; отказов подряд, чтобы уйти

    def __init__(self):
        self.lock, self.sites, self.asked = threading.Lock(), {}, 0
        self.crawl: dict[str, float] = {}    # сайт → пауза из его robots.txt: одна на все потоки
        self.net: dict[str, list] = {}       # сайт → [запросов, секунд в паузах, секунд на ответ, байт, сколько из секунд качался сам файл]
        self.next: dict[str, float] = {}

    def slow(self, host: str, usual: float, pause: float | None, scale: float = 1.0) -> bool:
        """Сайт просит помедленнее. True: просит снова и снова, пора оставить его в покое."""
        now = time.monotonic()
        with self.lock:
            row = self.sites.setdefault(host, {"delay": usual, "calm": 0, "until": 0.0, "refused": 0,
                                              "edge": 0.0, "hold": 0.0, "wait": self.HOLD})
            if now >= row["until"]:          # ответы соседних потоков на ту же волну запросов второй раз не считаем
                if 0 < row["hold"] <= now:   # попробовали быстрее, и опять рано
                    row["wait"] = min(row["wait"] * 2, 600.0)
                row["edge"], row["hold"] = row["delay"] * 1.25, now + row["wait"]
                row["delay"] = min(max(row["delay"] * 2, 0.5), self.SLOWEST)
                row["refused"] += 1
                self.asked += 1
            if pause is None:                # сайт не сказал, сколько ждать: с каждым разом дольше
                pause = min(60.0, 2.0 * 2 ** row["refused"])
            row["calm"], row["until"] = 0, max(row["until"], now + pause * scale)
            return row["refused"] >= self.TIRED

    def fine(self, host: str, usual: float):
        now = time.monotonic()
        with self.lock:
            row = self.sites.get(host)
            if row is None or now < row["until"]:
                return
            row["refused"], row["calm"] = 0, row["calm"] + 1
            if row["calm"] >= self.CALM:
                row["calm"], row["delay"] = 0, max(row["delay"] * 0.5, row["edge"] if now < row["hold"] else 0.0)
                if row["delay"] <= usual:
                    del self.sites[host]

    def note(self, host, pause, answer, size, body=0.0):
        with self.lock:
            row = self.net.setdefault(host, [0, 0.0, 0.0, 0, 0.0])
            for i, value in enumerate((1, pause, answer, size, body)):
                row[i] += value

    def ask(self, host: str) -> tuple[float, float, float]:
        """(пауза по просьбе сайта, до какого времени молчать, пауза из robots.txt); 0 = не просил."""
        with self.lock:
            row = self.sites.get(host) or {}
            return row.get("delay", 0.0), row.get("until", 0.0), self.crawl.get(host, 0.0)

    def slowed(self) -> dict[str, float]:
        with self.lock:
            return {host: round(row["delay"], 1) for host, row in self.sites.items()}


SAFE_URL = "%/:=&?~#+!$,;'@()*[]|"
VPN_FAKE, VPN_FAKE6 = ipaddress.ip_network("198.18.0.0/15"), ipaddress.ip_network("fc00::/7")


class Fetcher:
    def __init__(self, delay: float, allow_local: bool, timeout: float = 20.0, workers: int = 1, pace: Pace | None = None, tries: int = 3):
        self.tries = tries
        self.delay, self.allow_local, self.timeout = delay, allow_local, timeout
        self.pace = pace or Pace()
        self._next: dict[str, float] = {}    # сайт → когда к нему можно обратиться снова
        self._used: set = set()              # уже отдано основному потоку: наперёд второй раз не качаем
        self._since: dict = {}               # когда заказана загрузка наперёд
        self._closed = False
        self._idle: dict = {}                # открытые соединения: не здороваться с сайтом ради каждого фото
        self._checked: dict[str, float] = {}
        self.retry_scale = 1.0
        self._lock, self._took = threading.Lock(), threading.local()
        self.workers = max(1, int(workers))
        self._pool = None
        self._pending: dict = {}             # заранее запущенные загрузки (страницы и фото)
        self._plock = threading.Lock()
        self.slowed = self.tired = False     # сайт просил притормозить; просил столько раз подряд, что пора уйти
        self._robots: dict[str, urllib.robotparser.RobotFileParser | None] = {}
        self.whole: float | None = None      # срок на ответ целиком, а не на каждый его кусочек
        self._found: dict[str, list] = {}    # сайт → его проверенные адреса: второй раз имя не спрашиваем
        self.silent: dict = {}               # сайт → ошибка, если он промолчал уже на robots.txt

    def _check_host(self, url: str):
        parts = urllib.parse.urlsplit(url)
        if parts.scheme not in ("http", "https") or not parts.hostname:
            raise ValueError("Разрешены только ссылки http/https.")
        if self.allow_local or time.monotonic() - self._checked.get(parts.hostname, -1e9) < 300:
            return
        try:
            infos = socket.getaddrinfo(parts.hostname, parts.port or 80)
        except socket.gaierror as exc:
            raise ValueError(f"Адрес не найден: {parts.hostname}") from exc
        found = [ipaddress.ip_address(info[4][0]) for info in infos]
        vpn = any(a.version == 4 and a in VPN_FAKE for a in found)     # VPN отдаёт вместо адреса сайта свой условный номер
        for address in found:
            if vpn and (address in VPN_FAKE if address.version == 4 else address in VPN_FAKE6):
                continue
            if (address.is_private or address.is_loopback or address.is_link_local
                    or address.is_reserved or address.is_multicast):
                raise ValueError("Локальные и частные адреса запрещены.")
        self._found[parts.hostname] = [str(address) for address in found]
        self._checked[parts.hostname] = time.monotonic()

    def allowed(self, url: str) -> bool:
        parts = urllib.parse.urlsplit(url)
        origin = f"{parts.scheme}://{parts.netloc}"
        if origin not in self._robots:
            parser = urllib.robotparser.RobotFileParser()
            try:
                raw = self._get(origin + "/robots.txt", limit=500_000, check_robots=False)[0]
                parser.parse(raw.decode("utf-8", "replace").splitlines())
                self._robots[origin] = parser
            except urllib.error.HTTPError as exc:
                # 404 = правил нет, можно; 401/403 = сайт закрыт для роботов, нельзя.
                self._robots[origin] = None if exc.code in (404, 410) else False
            except (urllib.error.URLError, OSError, ValueError) as exc:
                self._robots[origin] = None
                if isinstance(getattr(exc, "reason", exc), TimeoutError):
                    self.silent[parts.netloc.lower()] = exc
        rules = self._robots[origin]
        if rules and not getattr(rules, "_neiro_cd", False):
            rules._neiro_cd = True
            try:
                wanted = rules.crawl_delay(USER_AGENT)
            except Exception:
                wanted = None
            if wanted:
                self.pace.crawl[parts.netloc.lower()] = min(float(wanted), 30.0)   # сайт просит паузу — соблюдаем
        if rules is False:
            return False
        return True if rules is None else rules.can_fetch(USER_AGENT, url)

    def _open(self, url, headers, limit, jump=False):
        """Скачать не больше limit+1 байт: (данные, тип). Соединение с сайтом остаётся открытым для следующего фото."""
        until = time.monotonic() + self.whole if self.whole else None
        left = lambda: max(0.3, min(self.timeout, until - time.monotonic())) if until else self.timeout
        for _hop in range(6):
            parts = urllib.parse.urlsplit(url)      # пробелы и русские буквы в имени файла сайты не кодируют, а просить надо закодированное
            parts = parts._replace(path=urllib.parse.quote(parts.path, safe=SAFE_URL), query=urllib.parse.quote(parts.query, safe=SAFE_URL))
            url = urllib.parse.urlunsplit(parts)
            proxied = parts.scheme in urllib.request.getproxies() and not urllib.request.proxy_bypass(parts.netloc)
            if jump and proxied:
                raise ValueError("через прокси перенаправление само не видно")
            if proxied or "@" in parts.netloc:
                with urllib.request.urlopen(urllib.request.Request(url, headers=headers), timeout=self.timeout) as response:
                    self._check_host(response.geturl())      # после редиректов тоже
                    data = response.read(limit + 1)
                    return inflate(data, response.headers.get("Content-Encoding", ""), limit + 1), response.headers.get("Content-Type", "")
            key = (parts.scheme, parts.netloc)
            path = urllib.parse.urlunsplit(("", "", parts.path or "/", parts.query, ""))
            for fresh in (False, True):
                with self._plock:
                    conn = None if fresh or not self._idle.get(key) else self._idle[key].pop()
                if conn and time.monotonic() - conn.idle_since > IDLE_MAX:      # телефон мог сменить сеть: такое соединение молча висит
                    conn.close()
                    conn = None
                reused = conn is not None
                if conn is None:
                    if parts.scheme == "https":
                        conn = http.client.HTTPSConnection(parts.hostname, parts.port, timeout=left(), context=tls_context())
                    else:
                        conn = http.client.HTTPConnection(parts.hostname, parts.port, timeout=left())
                    conn._create_connection = functools.partial(dial, known=self._found.get(parts.hostname, ()))
                elif until:
                    conn.sock.settimeout(left())
                cut = False
                try:
                    conn.request("GET", path, headers=headers)
                    sock = conn.sock
                    if until:
                        sock.settimeout(left())
                    response = conn.getresponse()
                    began = time.monotonic()
                    data, cut = self._read(response, sock, limit + 1, until) if until else (response.read(limit + 1), False)
                    self._took.body = time.monotonic() - began
                    if len(data) <= limit and response.length and not cut:
                        raise urllib.error.URLError("соединение оборвалось на середине")
                    break
                except (OSError, http.client.HTTPException) as exc:
                    conn.close()
                    if reused and not isinstance(exc, TimeoutError):      # сайт закрыл старое соединение: это не ошибка, открываем новое
                        continue
                    self._checked.pop(parts.hostname, None)               # включили VPN: адрес мог стать другим, спросим заново
                    raise exc if isinstance(exc, OSError) else urllib.error.URLError(str(exc) or type(exc).__name__)
            if response.will_close or len(data) > limit or cut or self._closed:
                conn.close()
            else:
                conn.idle_since = time.monotonic()
                with self._plock:
                    self._idle.setdefault(key, []).append(conn)
            if response.status in (301, 302, 303, 307, 308) and response.headers.get("Location"):
                url = urllib.parse.urljoin(url, response.headers["Location"])
                if jump:                         # спрашивали только, куда ведёт
                    return b"", url
                self._check_host(url)
                continue
            if response.status >= 300:
                raise urllib.error.HTTPError(url, response.status, response.reason, response.headers, io.BytesIO())
            return inflate(data, response.headers.get("Content-Encoding", ""), limit + 1), response.headers.get("Content-Type", "")
        raise urllib.error.URLError("слишком много перенаправлений")

    @staticmethod
    def _read(response, sock, limit, until):
        """Ответ по частям до срока: (данные, срок ли вышел). Полстраницы с превью лучше, чем ничего, а пол-фото не нужно."""
        got, size = [], 0
        while size < limit and not response.isclosed():      # прочитан до конца: соединение может быть уже закрыто
            rest = until - time.monotonic()
            try:
                if rest <= 0:
                    raise TimeoutError("timed out")
                sock.settimeout(rest)
                piece = response.read1(min(65536, limit - size))
            except TimeoutError:
                if size < 4000 or "html" not in response.headers.get("Content-Type", "").lower():
                    raise
                return b"".join(got), True
            if not piece:
                break
            got.append(piece)
            size += len(piece)
        return b"".join(got), False

    def _turn(self, host, light):
        """Дождаться своей очереди к сайту: пауза у каждого сайта своя и общая для загрузок этого потока."""
        while True:
            asked, until, crawl = self.pace.ask(host)
            delay = max(self.delay * (0.25 if light and not asked and not crawl else 1.0), asked, crawl)
            lock, slots = (self.pace.lock, self.pace.next) if crawl else (self._lock, self._next)
            with lock:
                now = time.monotonic()
                at = max(now, slots.get(host, 0.0), until)
                slots[host] = at + delay
            if at > now:
                time.sleep(at - now)
            if self._closed or self.pace.ask(host)[1] <= time.monotonic():
                return                       # пока ждали, сайт не попросил помолчать

    def _get(self, url, limit, referer=None, check_robots=True, want_image=False, light=False, part=False):
        """light: маленькое превью. Пауза перед следующим запросом вчетверо короче, если сайт не просил большей.
        part: хватит и начала файла."""
        self._check_host(url)
        host = urllib.parse.urlsplit(url).netloc.lower()
        headers = {"User-Agent": USER_AGENT,
                   "Accept": "image/*,*/*;q=0.5" if want_image else "text/html,*/*;q=0.5"}
        if not want_image:                        # страницы сжимаются в 5–10 раз, фото сжаты и так
            headers["Accept-Encoding"] = "gzip"
        if not want_image and PORTION_RE.search(url):    # следующая порция списка: сайты отдают её данными, как своему скрипту
            headers.update({"Accept": "application/json,text/html;q=0.9,*/*;q=0.5", "X-Requested-With": "XMLHttpRequest"})
        if referer:
            headers["Referer"] = referer
        # Повторы при временных сбоях (429/5xx/таймаут) с нарастающей паузой.
        # Это честные повторы, а не обход защиты: 403/401 и запреты robots не обходятся.
        for attempt in range(self.tries):
            began = time.monotonic()
            self._turn(host, light)
            asked, self._took.body = time.monotonic(), 0.0
            try:
                data, kind = self._open(url, headers, limit)
                self.pace.note(host, asked - began, time.monotonic() - asked, len(data), self._took.body)
                self.pace.fine(host, self.delay)
                break
            except urllib.error.HTTPError as exc:
                if exc.code in (429, 503):                # сайт просит притормозить: ждут все потоки
                    self.slowed = True
                    try:
                        pause = max(1.0, min(600.0, float(exc.headers.get("Retry-After", ""))))
                    except ValueError:
                        pause = None
                    self.tired = self.pace.slow(host, self.delay, pause, self.retry_scale) or self.tired
                if exc.code not in (429, 500, 502, 503, 504) or attempt == self.tries - 1 or self.tired:
                    raise
                if exc.code not in (429, 503):
                    time.sleep(2.0 * (attempt + 1) * self.retry_scale)
            except (urllib.error.URLError, TimeoutError, socket.timeout):
                if attempt == self.tries - 1:
                    raise
                time.sleep(2.0 * (attempt + 1) * self.retry_scale)
        if len(data) > limit and not part:
            raise ValueError("слишком большой ответ")
        return data, kind

    def _prefetch(self, key, call, room=3):
        with self._plock:
            if self.workers <= 1 or self._closed or key in self._pending or key in self._used:
                return
            if len(self._pending) >= self.workers * room:     # забытое (галерею бросили) не должно занимать место
                stale = next((k for k, f in self._pending.items() if f.done() and time.monotonic() - self._since[k] > 90), None)
                if stale is None:
                    return
                self._pending.pop(stale)
            if self._pool is None:
                self._pool = concurrent.futures.ThreadPoolExecutor(max_workers=self.workers)
            self._since[key] = time.monotonic()
            self._pending[key] = self._pool.submit(call)

    def prefetch_page(self, url, then=None):
        """then(html) → список (картинка, страница): их загрузка начнётся сразу, как придёт страница."""
        def job():
            got = self._get(url, MAX_PAGE_BYTES)
            if then is not None:
                try:
                    for image_url in then(got[0].decode("utf-8", "replace")):
                        if self.allowed(image_url):
                            self.prefetch_image(image_url, url, room=5)
                except Exception:
                    pass
            return got
        self._prefetch(("p", url), job)

    def prefetch_image(self, url, referer, room=3, light=False, then=None):
        """then(данные) вызывается сразу, как придёт картинка: модель смотрит её, пока качаются следующие."""
        def job():
            got = self._get(url, MAX_IMAGE_BYTES, referer=referer, want_image=True, light=light)
            if then is not None:
                then(got[0])
            return got
        self._prefetch(("i", url), job, room)

    def _take(self, key):
        with self._plock:
            self._used.add(key)
            future = self._pending.pop(key, None)
        return future.result() if future is not None else None

    def close(self):
        self._closed = True
        if self._pool is not None:
            self._pool.shutdown(wait=False, cancel_futures=True)
            self._pool = None
        with self._plock:
            self._pending.clear()
            self._since.clear()
            idle, self._idle = [c for group in self._idle.values() for c in group], {}
        for conn in idle:
            conn.close()

    def page(self, url):
        got = self._take(("p", url))
        data, kind = got if got is not None else self._get(url, MAX_PAGE_BYTES)
        if "json" in kind.lower() or data[:200].lstrip()[:1] in (b"[", b"{"):
            listed = json_page(data.decode("utf-8", "replace"), url)
            if listed or "html" not in kind.lower():
                return listed
        if "html" not in kind.lower() and b"<html" not in data[:2000].lower():
            return None
        return data.decode("utf-8", "replace")

    def image(self, url, referer, light=False):
        got = self._take(("i", url))
        data, kind = got if got is not None else self._get(url, MAX_IMAGE_BYTES, referer=referer, want_image=True, light=light)
        return data, kind

    def head(self, url, referer, light=False):
        """Начало картинки: по нему виден её размер."""
        got = self._take(("i", url))
        return (got if got is not None else self._get(url, HEAD_BYTES, referer=referer, want_image=True, light=light, part=True))[0]


# ───────────────────────────── сохранённые страницы ─────────────────────────────
PAGES_KEPT, PAGES_MAX = "pages_kept", 600         # прочитанные страницы сайтов: открыть ещё раз можно без сети


def _page_file(folder, url):
    return Path(folder) / (hashlib.sha1(url.encode()).hexdigest()[:24] + ".z")


def keep_page(folder, url: str, html: str):
    with contextlib.suppress(OSError):
        Path(folder).mkdir(parents=True, exist_ok=True)
        file = _page_file(folder, url)
        part = file.with_suffix(f".{threading.get_ident()}")
        part.write_bytes(zlib.compress(html.encode("utf-8", "replace"), 3))
        os.replace(part, file)


def kept_page(folder, url: str):
    """(страница, сколько ей секунд) или (None, 0)."""
    try:
        file = _page_file(folder, url)
        return zlib.decompress(file.read_bytes()).decode("utf-8", "replace"), max(0.0, time.time() - file.stat().st_mtime)
    except (OSError, zlib.error):
        return None, 0.0


def prune_pages(folder, most: int = PAGES_MAX):
    with contextlib.suppress(OSError):
        files = sorted(Path(folder).iterdir(), key=lambda f: f.stat().st_mtime, reverse=True)
        for file in files[most:]:
            file.unlink(missing_ok=True)


# ───────────────────────────── вспомогательное ─────────────────────────────
@functools.lru_cache(maxsize=20000)          # одну и ту же ссылку страницы разбираем по три-четыре раза
def clean_url(base: str, link: str) -> str | None:
    link = (link or "").strip()
    if not link or link.startswith(("javascript:", "mailto:", "tel:", "data:", "#")):
        return None
    absolute = urllib.parse.urljoin(base, link)
    parts = urllib.parse.urlsplit(absolute)
    if parts.scheme not in ("http", "https"):
        return None
    return urllib.parse.urlunsplit((parts.scheme, parts.netloc, parts.path, parts.query, ""))


def safe_name(text: str) -> str:
    text = re.sub(r"[^\w.-]+", "_", text, flags=re.UNICODE).strip("._")
    return text[:60] or "site"


def dhash(img) -> int:
    small = img.convert("L").resize((9, 8))
    px = list(small.tobytes())           # режим L: один байт на пиксель
    value = 0
    for row in range(8):
        for col in range(8):
            value = (value << 1) | (px[row * 9 + col] > px[row * 9 + col + 1])
    return value


class Near:
    """Отпечатки фото с мгновенным вопросом «есть ли почти такой же» (не больше limit бит различия).

    64 бита делим на limit+1 частей: у похожих отпечатков хотя бы одна часть совпадает целиком, остальных не проверяем."""

    def __init__(self, limit: int, values=()):
        self.limit, self.count = limit, 0
        edges = [64 * i // (limit + 1) for i in range(limit + 2)]
        self.parts = [(a, (1 << (b - a)) - 1, {}) for a, b in zip(edges, edges[1:])]
        for value in values:
            self.add(value)

    def add(self, value: int):
        self.count += 1
        for shift, mask, table in self.parts:
            table.setdefault((value >> shift) & mask, []).append(value)

    def has(self, value: int) -> bool:
        return any(bin(value ^ other).count("1") <= self.limit
                   for shift, mask, table in self.parts for other in table.get((value >> shift) & mask, ()))

    def __len__(self):
        return self.count


KNOWN_LIMIT = 6                       # как в NEIRO: ≤ 6 бит различия = то же фото
KNOWN_HASHES = Near(KNOWN_LIMIT)      # отпечатки фото, которые уже есть в вашей галерее

def gallery_hash(img) -> int:
    """Тот же отпечаток, что считает NEIRO (миниатюра 256 → 64×64 → 9×8), чтобы
    сравнивать с вашей галереей без пересчёта 20 тысяч файлов."""
    rgb = img.convert("RGB")
    rgb.thumbnail((256, 256))
    gray = rgb.resize((64, 64), Image.Resampling.BILINEAR).convert("L")
    px = gray.resize((9, 8), Image.Resampling.BILINEAR).tobytes()
    value = 0
    for row in range(8):
        for col in range(8):
            value = (value << 1) | (px[row * 9 + col] > px[row * 9 + col + 1])
    return value


def load_known(path: str | None) -> int:
    KNOWN_HASHES.__init__(KNOWN_LIMIT)
    if path and Path(path).is_file():
        for line in Path(path).read_text(encoding="utf-8", errors="replace").split():
            try:
                KNOWN_HASHES.add(int(line, 16))
            except ValueError:
                continue
    return len(KNOWN_HASHES)


def in_gallery(img, shared=None, value=None) -> bool:
    """Такое фото уже есть в галерее или только что скачано в этом запуске. value: отпечаток, если он уже посчитан."""
    value = gallery_hash(img) if value is None else value
    return KNOWN_HASHES.has(value) or shared is not None and shared.known.has(value)


def url_key(url: str) -> str:
    """Адрес без того, что меняется от раза к разу: у файла картинки параметры — это подпись или размер кэша."""
    scheme, mark, rest = url.partition("://")
    if mark and "?" not in rest and "#" not in rest and rest.isprintable() and scheme.isalpha() and " " not in rest:
        host, slash, path = rest.partition("/")       # обычный адрес: в журнале их десятки тысяч, urlsplit втрое дольше
        if "[" not in host and "]" not in host:
            if os.path.splitext(path)[1].lower() in IMAGE_EXT:
                return f"{host.lower()}{slash}{path}"
            return f"{host.lower()}{(slash + path).rstrip('/')}?"
    parts = urllib.parse.urlsplit(url)
    if os.path.splitext(parts.path)[1].lower() in IMAGE_EXT:
        return f"{parts.netloc.lower()}{parts.path}"
    return f"{parts.netloc.lower()}{parts.path.rstrip('/')}?{parts.query}"


def same_scope(url: str, start: str, stay_in_path: bool) -> bool:
    a, b = urllib.parse.urlsplit(url), urllib.parse.urlsplit(start)
    if a.netloc.lower() != b.netloc.lower():
        return False
    if not stay_in_path:
        return True
    prefix = b.path.rsplit("/", 1)[0] if not b.path.endswith("/") else b.path
    return a.path.startswith(prefix or "/")


def image_metrics(img, size=None) -> dict:
    """Техническая оценка кадра: размер, резкость, «плоская графика». Вкус тут не оценивается.

    size: настоящий размер, если img уже уменьшено."""
    width, height = size or img.size
    gray = img.convert("L")
    gray.thumbnail((256, 256))
    edges = ImageStat.Stat(gray.filter(ImageFilter.FIND_EDGES)).stddev[0]
    tiny = img.convert("RGB").resize((48, 48))
    colors = len(tiny.getcolors(maxcolors=48 * 48) or [])
    megapixels = width * height / 1e6
    quality = 6.0 * min(megapixels, 8.0) / 8.0 + 4.0 * min(edges, 30.0) / 30.0
    return {"sharp": round(edges, 2), "colors": colors, "quality": round(quality, 2),
            "ratio": round(max(width, height) / max(1, min(width, height)), 2)}


def junk_reason(metrics: dict) -> str | None:
    if metrics["ratio"] > 3.2:
        return "banner-shape"                    # очень вытянутый баннер/шапка
    if metrics["colors"] < 40:
        return "flat-graphic"                    # логотип, иконка, схема (мало цветов)
    if metrics["sharp"] < 2.0:
        return "blank-or-blurry"                 # пустая или сильно размытая картинка
    return None


def variants(url: str) -> list[str]:
    """Запасные адреса главной страницы: с/без www и http/https (только если основной не открылся)."""
    parts = urllib.parse.urlsplit(url)
    host = parts.netloc
    alt_hosts = [host[4:] if host.startswith("www.") else "www." + host]
    out = []
    for scheme in (parts.scheme, "http" if parts.scheme == "https" else "https"):
        for h in [host] + alt_hosts:
            candidate = urllib.parse.urlunsplit((scheme, h, parts.path, parts.query, ""))
            if candidate != url and candidate not in out:
                out.append(candidate)
    return out


MAP_MARK = "#map"                # «https://сайт/#map»: качать новое по карте сайта, а не листать списки
MAP_FILE, MAP_INFO = "site_map.tsv", "site_map.json"
MAP_DAYS, MAP_FILES, MAP_MOST, MAP_BYTES, MAP_SECONDS = 7, 150, 150_000, 15_000_000, 240.0
MAP_LEAST, MAP_SEEDS = 30, 1500  # меньше стольких похожих адресов: это не съёмки; столько новых съёмок даём за один раз
MAP_BORING, MAP_AHEAD = 2, 4     # обложки у карты обычно нет: столько неудачных первых кадров, и съёмку бросаем; сколько съёмок открывать заранее
MAP_LATER = re.compile(r"tag|categor|model|star|author|user|news|blog|channel|page", re.I)      # такие части карты читаем последними
MAP_LISTS = {"page", "pages", "search", "user", "users", "author", "blog", "news", "about", "channel", "channels", "site", "sites", "photographer", "studio"}
LOC_RE = re.compile(r"<loc>\s*(?:<!\[CDATA\[)?\s*([^<\s\]]+)", re.I)


def walk_sitemaps(fetcher, start: str, files: int = MAP_FILES, seconds: float = MAP_SECONDS, trouble=None):
    """Адреса, которые сайт сам публикует для программ (sitemap.xml). По одному файлу: [(адрес, дата, обложка)].

    trouble: сюда запишем сбои связи, чтобы не принять их за «карты нет»."""
    def failed(exc):
        if trouble is not None and not isinstance(exc, ValueError) and getattr(exc, "code", 599) in (429, *range(500, 600)):
            trouble.append(str(exc))
    parts = urllib.parse.urlsplit(start)
    origin = f"{parts.scheme}://{parts.netloc}"
    pending, seen, until = [origin + "/sitemap.xml"], set(), time.monotonic() + seconds
    try:
        raw = fetcher._get(origin + "/robots.txt", 500_000, check_robots=False)[0]
        for line in raw.decode("utf-8", "replace").splitlines():
            if line.lower().startswith("sitemap:"):
                pending.insert(0, line.split(":", 1)[1].strip())
    except (urllib.error.URLError, OSError, ValueError) as exc:
        failed(exc)
    while pending and len(seen) < files and time.monotonic() < until:
        url = clean_url(origin, pending.pop(0))
        if not url or url in seen or not fetcher.allowed(url):
            continue
        seen.add(url)
        try:
            data = fetcher._get(url, MAP_BYTES, check_robots=False, part=True)[0]
            if data[:2] == b"\x1f\x8b":
                data = inflate(data, "gzip", MAP_BYTES)
        except (urllib.error.URLError, OSError, ValueError) as exc:
            failed(exc)
            continue
        text = data.decode("utf-8", "replace")
        rows, blocks = [], re.findall(r"<url\b[^>]*>(.*?)</url>", text, re.S | re.I)
        for block in blocks:
            loc = LOC_RE.search(block)
            if loc:
                day = re.search(r"<lastmod>\s*(\d{4}-\d\d-\d\d)", block, re.I)
                cover = re.search(r"<image:loc>\s*(?:<!\[CDATA\[)?\s*([^<\s\]]+)", block, re.I)
                rows.append((unescape(loc[1]), day[1] if day else "", unescape(cover[1]) if cover else ""))
        if not blocks:
            found = [unescape(loc) for loc in LOC_RE.findall(text)] or (re.findall(r"(?m)^https?://\S+", text) if "<" not in text[:200] else [])
            inner = [loc for loc in found if re.search(r"\.xml(?:\.gz)?(?:$|\?)|sitemap", loc, re.I)] if "<" in text[:200] else []
            inner = [loc for loc in inner if not re.search(r"video|movie|clip", loc.rsplit("/", 1)[-1], re.I)]
            pending = sorted(inner, key=lambda loc: bool(MAP_LATER.search(loc.rsplit("/", 1)[-1]))) + pending
            rows = [(loc, "", "") for loc in found if loc not in set(inner)] if not inner else []
        if rows:
            yield rows


def discover_sitemap(fetcher, start: str, limit: int, log=print) -> list[str]:
    """Адреса страниц из sitemap.xml (обычного, который сайт сам публикует для роботов)."""
    pages = []
    for rows in walk_sitemaps(fetcher, start, files=20):
        pages += [loc for loc, _day, _cover in rows[:limit - len(pages)]]
        if len(pages) >= limit:
            break
    log(f"  sitemap: найдено страниц {len(pages)}")
    return pages


class SiteMap:
    """Карта сайта: все его съёмки, какие у вас уже есть и какие новые.

    Список адресов сайт публикует сам (sitemap). Вычитаем скачанное и то, что не понравилось модели: остаются новые съёмки,
    и листать ради них ничего не нужно. Карта лежит в папке сайта и обновляется раз в MAP_DAYS."""

    def __init__(self, folder: Path, log: "SiteLog"):
        self.folder, self.log, self.rows, self.info = Path(folder), log, {}, {}
        try:
            self.info = json.loads((self.folder / MAP_INFO).read_text(encoding="utf-8"))
            with (self.folder / MAP_FILE).open(encoding="utf-8") as handle:
                for line in handle:
                    path, day, cover = (line.rstrip("\n") + "\t\t").split("\t")[:3]
                    self.rows[path] = (day, cover)
        except (OSError, ValueError, AttributeError):
            self.info = self.info if isinstance(self.info, dict) else {}

    def old(self, now=None) -> bool:
        age = ((now or time.time()) - float(self.info.get("ts") or 0)) / 86400
        if self.info.get("way") == "fail":
            return age > 1 / 24                   # сайт не открылся: попробуем ещё раз через час
        return age > MAP_DAYS or age > 1 and self.info.get("way") == "map" and not self.info.get("left")

    def build(self, fetcher, start: str, log=print):
        host, rows, origin, trouble = site_host(start), {}, "", []
        for part in walk_sitemaps(fetcher, start, trouble=trouble):
            for loc, day, cover in part:
                link = clean_url(start, loc)
                if (not link or site_host(link) != host or is_image_link(link) or film_link(link)
                        or UNSAFE.search(urllib.parse.unquote(link))):
                    continue
                parts = urllib.parse.urlsplit(link)
                origin = origin or f"{parts.scheme}://{parts.netloc}"
                rows[(parts.path or "/") + (f"?{parts.query}" if parts.query else "")] = (day, cover if cover.startswith("http") else "")
            log(f"  карта сайта: адресов {len(rows)}")
            if len(rows) >= MAP_MOST:
                break
        rows = self.galleries(rows)
        if trouble and len(rows) < len(self.rows):        # связь пропала на середине: прежняя карта полнее
            return
        self.rows = rows
        self.info = {"frames": self.info.get("frames") or [0, 0], "site": host, "ts": round(time.time()), "way": "map" if rows else "fail" if trouble else "none",
                     "origin": origin, "more": len(rows) >= MAP_MOST}
        self.write(MAP_FILE, "".join(f"{path}\t{day}\t{cover}\n" for path, (day, cover) in rows.items()))
        self.count()

    def write(self, name, text):
        self.folder.mkdir(parents=True, exist_ok=True)
        with contextlib.suppress(OSError):
            part = self.folder / (name + ".part")
            part.write_text(text, encoding="utf-8")
            os.replace(part, self.folder / name)

    @staticmethod
    def shape(path, heads):
        """Вид адреса: «/galleries/anna-red-12/» → ("galleries", "*"), «/2024/05/x» → ("#", "#", "*")."""
        plain, _mark, query = path.partition("?")
        parts = [part for part in plain.split("/") if part]
        return tuple("#" if part.isdigit() else part if not n and len(parts) > 1 and part in heads else "*"
                     for n, part in enumerate(parts)) + (("?",) if query else ())

    def taken(self, rows):
        """Съёмки карты, из которых фото уже у вас. Страница кадра лежит глубже, поэтому поднимаемся до адреса из карты."""
        plain = {path.rstrip("/"): path for path in rows}
        out = set()
        for page in self.log.leaves():
            while page:
                if page in plain:
                    above = page.rsplit("/", 1)[0]
                    out.add(plain[above] if page.rsplit("/", 1)[1].isdigit() and above.count("/") >= 2 and above in plain else plain[page])
                    break
                page = page.rpartition("/")[0]
        return out

    def galleries(self, rows):
        """Из всех адресов сайта оставить съёмки: тот же вид, что у страниц, откуда фото уже брали, а на новом сайте самый частый."""
        first = Counter(path.split("/", 2)[1] for path in rows if path.count("/") > 1)
        heads = {name for name, n in first.items() if n >= max(20, len(rows) / 100)}
        known, kinds = Counter(self.shape(path, heads) for path in self.taken(rows)), Counter(self.shape(path, heads) for path in rows)
        most = max(known.values(), default=0)
        if most >= 3:
            good = {kind for kind, n in known.items() if n >= max(3, most / 5)}
        else:
            fit = {kind: n for kind, n in kinds.items() if n >= MAP_LEAST and kind and str(kind[0]).lower() not in MAP_LISTS | TAG_SEGMENTS
                   and not TAG_PATH_RE.search(f"/{kind[0]}/")}
            good = {max(fit, key=fit.get)} if fit else set()
        return {path: row for path, row in rows.items() if self.shape(path, heads) in good}

    def link(self, path):
        return self.info.get("origin", "") + path

    def split(self):
        """(уже у вас, не в вашем вкусе, новые): адреса съёмок."""
        have, passed, left = self.taken(self.rows), set(), []
        for path in self.rows:
            if path in have:
                continue
            why = self.log.urls.get(url_key(self.link(path)))
            if why is None:
                left.append(path)
            else:
                (have if why == "dup" else passed).add(path)
        return have, passed, left

    def count(self, parts=None):
        """Записать для панели, сколько всего, сколько есть и сколько осталось."""
        have, passed, left = parts or self.split()
        frames = [a + b for a, b in zip(self.info.get("frames") or [0, 0], self.log.frames)]
        self.log.frames = [0, 0]
        if frames[1] > 2000:
            frames = [n / 2 for n in frames]
        self.info.update(total=len(self.rows), have=len(have), passed=len(passed), left=len(left), frames=frames, at=round(time.time()))
        self.write(MAP_INFO, json.dumps(self.info, ensure_ascii=False))

    @staticmethod
    def words(path):
        return set(re.findall(r"[^\W\d_]{3,}", urllib.parse.unquote(path).casefold()))

    def fresh(self, likes=None, limit=MAP_SEEDS):
        """Новые съёмки, вероятно вкусные первыми: [(адрес, обложка)]. Каждая пятая наугад, чтобы находить новые вкусы.

        По словам в адресе: что вы лайкали и что модель отвергла на этом же сайте, и ваши любимые теги."""
        have, passed, left = parts = self.split()
        self.count(parts)
        likes = likes or {}
        marks, tags = likes.get("marks") or {}, likes.get("tags") or {}
        votes = {}
        for page, name, judged in self.log.files:     # ваши оценки фото этой съёмки, а без них мнение модели
            if name in marks or judged:
                votes.setdefault(page, []).append(marks[name] if name in marks else 0.8)
        plain = {path.rstrip("/"): path for path in have}
        scored = {path: 0.0 for path in passed}
        for page, own in votes.items():
            while page and page not in plain:
                page = page.rpartition("/")[0]
            if page:
                scored[plain[page]] = sum(own) / len(own)
        base = sum(scored.values()) / len(scored) if scored else 0.0
        seen, good = Counter(), Counter()
        for path, value in scored.items():
            for word in self.words(path):
                seen[word] += 1
                good[word] += value
        worth = {word: (good[word] + 8 * base) / (n + 8) - base for word, n in seen.items() if n >= 3}
        usual = float(likes.get("base") or 0)
        loved = [(set(re.findall(r"[^\W\d_]{3,}", tag.casefold())), rate - usual) for tag, rate in tags.items()]
        by_word = {}                                  # «red dress» ищем только среди адресов со словом red
        for need, more in loved:
            if need:
                by_word.setdefault(min(need), []).append((need, more))

        def value(path):
            own = self.words(path)
            strong = sorted((worth[word] for word in own if word in worth), key=abs)[-2:]
            return sum(strong) + max((v for word in own if word in by_word for need, v in by_word[word] if need <= own), default=0.0)
        rank = {path: value(path) for path in left}
        newest = {path: self.rows[path][0] for path in left}
        left.sort(key=lambda path: (rank[path], newest[path]), reverse=True)
        best, rest = left[:limit - limit // 5], left[limit - limit // 5:]
        try_out = random.sample(rest, min(len(rest), limit // 5))
        order = []
        for n, path in enumerate(best, 1):
            order.append(path)
            if n % 4 == 0 and try_out:
                order.append(try_out.pop())
        return [(self.link(path), self.rows[path][1]) for path in order + try_out]


def list_size(numbers, per: int) -> dict:
    """Сколько страниц в списке, судя по ссылкам на страницы: {last, per, sure}. sure: сайт показал последнюю («1 2 3 … 57»)."""
    pages = sorted(set(numbers) | {1})
    return {"last": pages[-1], "per": per, "sure": len(pages) > 1 and pages[-1] - pages[-2] > 1}


def count_list(fetcher, url: str) -> dict | None:
    """Размер одного тега или раздела по его первой странице."""
    html = fetcher.page(url) if fetcher.allowed(url) else None
    if not html:
        return None
    parser = PageParser()
    with contextlib.suppress(Exception):
        parser.feed(html)
    base = clean_url(url, parser.base) if parser.base else url
    tiles = page_view(html, url, True)["tiles"]
    return list_size([page_number(link) for link in {clean_url(base or url, raw) or "" for raw in parser.links} if link and same_list(link, url)], len(tiles))


def same_list(link: str, start: str) -> bool:
    """Ссылка ведёт на другую страницу того же списка (/tag/x/2/, ?page=2), а не на чужой тег."""
    if search_words(start):
        return search_words(link) == search_words(start)          # страницы 2, 3… того же запроса
    parts, folder = urllib.parse.urlsplit(link), urllib.parse.urlsplit(start).path.rstrip("/")
    paged = "page" in parts.query.lower() or re.search(r"/(page/)?\d{1,3}/?$", parts.path) is not None
    return paged and (parts.path.rstrip("/") == folder or parts.path.startswith(folder + "/"))


class Manifest:
    def __init__(self, folder: Path):
        self.path = folder / MANIFEST
        self.urls, self.hashes, self.dhashes = set(), set(), Near(4)
        self.count, self.start = 0, ""        # start: ссылка, с которой начали (по ней видно удачные источники)
        if self.path.is_file():
            for line in self.path.read_text(encoding="utf-8", errors="replace").splitlines():
                try:
                    row = json.loads(line)
                except ValueError:
                    continue
                self.urls.add(row.get("url"))
                self.hashes.add(row.get("sha256"))
                if row.get("dhash") is not None:
                    self.dhashes.add(row["dhash"])
                self.count += 1

    def add(self, row):
        if self.start:
            row = {**row, "start": self.start}
        with self.path.open("a", encoding="utf-8") as handle:
            handle.write(json.dumps(row, ensure_ascii=False) + "\n")
        self.urls.add(row["url"])
        self.hashes.add(row["sha256"])
        if row.get("dhash") is not None:
            self.dhashes.add(row["dhash"])
        self.count += 1

    def near_duplicate(self, value: int) -> bool:
        return self.dhashes.has(value)


class Taste:
    """Ваша обученная модель прямо в сборщике: смотрит превью и фото и решает, стоит ли их скачивать.

    Модель и нейросеть берутся из панели (файл настроек от неё). Одна на все потоки, смотрит crowd фото сразу."""
    THUMB_SLACK, COVER_SLACK = 1.0, 1.5  # превью мелкое, а обложка говорит о галерее лишь примерно: к ним мягче
    # Доля скачанного, которую берём на пробу чуть ниже порога (до 1 балла). Без проб модель видит только то, в чём и так
    # уверена, и за неделю глупеет: проверено на 32 вкусах, 🔥 в топе 35% без проб и 42% с ними за те же 6 дней.
    TRY, TRY_BAND, TRY_START = 0.3, 1.0, 5
    CLEAR = 150                          # короткая сторона превью, с которой нейросеть судит по нему не хуже, чем по полному фото:
    # 228 настоящих фото, оценки 14 человек: 80,5% против 80,8% и 80,9% против 81,0% (две похожие нейросети)
    BULK, BULK_MOST = 4, 12              # «съёмки целиком»: столько кадров после понравившегося берём без просмотра; каждый
    # следующий понравившийся подряд удваивает запас, но не больше второго числа
    SURE, SURE_FROM = 0.9, 15            # кадр после понравившегося почти всегда удачен (столько из последних 40): проверяем вдвое реже
    TRUST = 0.75                         # удачен реже этого: без просмотра не берём ничего, пока съёмки снова не станут ровными
    EARLY = 1                            # сколько картинок ждёт просмотра наперёд сверх тех, что модель уже смотрит

    def __init__(self, judge, gate: float, floor: float, rejected=None, bulk=False, memory=None):
        self.judge, self.gate, self.floor, self.rejected, self.bulk = judge, gate, floor, rejected, bulk
        self.lock, self.guard, self.mine = threading.Lock(), threading.Lock(), threading.local()
        self.good = self.tries = 0
        self.checks = deque(maxlen=40)       # понравился ли кадр, который идёт в съёмке после понравившегося
        self.memory = memory                 # файл, где это помнится между сборами: иначе каждый начинал бы с доверия
        with contextlib.suppress(OSError, ValueError, TypeError, AttributeError):
            self.checks.extend(bool(x) for x in json.loads(memory.read_text(encoding="utf-8")))
        self.crowd = max(1, getattr(judge, "crowd", 1))      # сколько фото нейросеть смотрит одновременно
        self.turn, self.free, self.urgent = threading.Condition(), self.crowd, 0
        self.pool, self.early = None, {}
        self.reused = 0                      # сколько фото обошлось без второго просмотра
        self.spent, self.count = 0.0, 0      # сколько секунд смотрела модель и сколько картинок

    @classmethod
    def load(cls, path):
        import importlib.util
        conf = json.loads(Path(path).read_text(encoding="utf-8"))
        spec = importlib.util.spec_from_file_location("neiro_panel", conf["panel"])
        module = importlib.util.module_from_spec(spec)
        sys.modules["neiro_panel"] = module
        spec.loader.exec_module(module)
        return cls(module.Judge(conf), float(conf["gate"]), float(conf.get("floor") or 0),
                   Rejected(Path(conf["vectors"]).parent / "refused"), bool(conf.get("bulk")),
                   Path(conf["vectors"]).parent / "harvest_checks.json")

    def checked(self, good):
        """Кадр после понравившегося (рядом или через несколько взятых без просмотра): тоже хорош?"""
        with self.lock:
            self.checks.append(bool(good))
            if self.memory:
                with contextlib.suppress(OSError):        # не записалось: в следующий раз проверим съёмки заново
                    self.memory.write_text(json.dumps([int(x) for x in self.checks]), encoding="utf-8")

    def steps(self):
        """(сколько кадров взять без просмотра сначала, сколько самое большее)."""
        with self.lock:
            count, good = len(self.checks), sum(self.checks)
        if count < self.SURE_FROM or self.TRUST * count <= good < self.SURE * count:
            return self.BULK, self.BULK_MOST
        return (self.BULK * 2, self.BULK_MOST * 2) if good >= self.SURE * count else (0, 0)

    @contextlib.contextmanager
    def _slot(self, urgent):
        """Место у нейросети. urgent: этого фото уже ждут, оно идёт раньше просмотра наперёд."""
        with self.turn:
            self.urgent += urgent
            self.turn.wait_for(lambda: self.free and (urgent or not self.urgent))
            self.urgent -= urgent
            self.free -= 1
        try:
            yield
        finally:
            with self.turn:
                self.free += 1
                self.turn.notify_all()

    def _score(self, data, urgent=False):
        with self._slot(urgent):
            began = time.monotonic()
            try:
                if hasattr(self.judge, "measure"):
                    return self.judge.measure(data)
                return self.judge.score(data, keep=True), getattr(self.judge, "last", None)
            finally:
                with self.lock:
                    self.spent += time.monotonic() - began
                    self.count += 1

    def warm(self, data, slack=0.0, good=None, alive=None):
        """Посмотреть заранее, пока основной поток занят сетью. good(найденное) — картинка подходит: можно качать дальше."""
        with self.guard:
            key = hashlib.sha1(data).digest()
            room = self.crowd * 3 if self.crowd > 1 else 1 + self.EARLY       # смотрит несколько: запас больше
            if key in self.early or sum(not f.done() for f in self.early.values()) >= room:
                return
            while len(self.early) >= 32:
                self.early.pop(next(iter(self.early))).cancel()
            if self.pool is None:
                self.pool = concurrent.futures.ThreadPoolExecutor(max_workers=self.crowd)

            def job():
                if alive is not None and not alive():
                    return None                # эту галерею уже бросили: время нейросети не тратим
                found = self._score(data)
                if good is not None and found[0] >= self.gate - slack:
                    good(found)                # до ответа: иначе основной поток начнёт качать то же самое сам
                return found
            self.early[key] = self.pool.submit(job)

    def close(self):
        with self.guard:
            pool, self.pool = self.pool, None
            self.early.clear()
        if pool is not None:
            pool.shutdown(wait=False, cancel_futures=True)

    def preview(self, data, found):
        """Превью, которое нейросеть уже посмотрела: {кадр, найденное} или None, если оно слишком мелкое."""
        if Image is None or not hasattr(self.judge, "again"):
            return None
        try:
            with Image.open(io.BytesIO(data)) as img:
                return {"shape": img.width / img.height, "hash": gallery_hash(img), "found": found} if min(img.size) >= self.CLEAR else None
        except Exception:
            return None

    @staticmethod
    def same(data, before):
        """Полное фото показывает то же, что превью: не обрезано и не подменено. Второй просмотр ничего не добавит."""
        if not before:
            return False
        try:
            with Image.open(io.BytesIO(data)) as img:
                return (abs(img.width / img.height / before["shape"] - 1) <= 0.03
                        and bin(gallery_hash(img) ^ before["hash"]).count("1") <= KNOWN_LIMIT)
        except Exception:
            return False

    def look(self, data: bytes, slack: float = 0.0, before=None):
        """(брать ли, балл). Не удалось оценить: берём, пусть решает человек. before: что нейросеть увидела на превью этого кадра."""
        with self.guard:
            ready = self.early.pop(hashlib.sha1(data).digest(), None)
        try:
            if ready is None and self.same(data, before):
                score, self.mine.last = self.judge.again(data, before["found"])
                with self.lock:
                    self.reused += 1
                return self.verdict(score, slack)
            # запас большой, а эта картинка ещё не начата: смотрим сами, не дожидаясь остальных
            found = ready.result() if ready is not None and not (self.crowd > 1 and ready.cancel()) else None
            score, self.mine.last = found or self._score(data, urgent=True)
        except Exception:
            return True, None
        return self.verdict(score, slack)

    def verdict(self, score, slack=0.0):
        self.mine.score = score
        if slack:                              # превью: решает полное фото, здесь отсекаем только явно слабое
            return score >= self.gate - slack, score
        with self.lock:
            if score >= self.gate:
                self.good += 1
                return True, score
            if (score >= max(self.floor, self.gate - self.TRY_BAND)
                    and self.tries < self.TRY_START + self.good * self.TRY / (1 - self.TRY)):
                self.tries += 1
                return True, score
        return False, score

    def saved(self):
        """Фото, которое этот поток только что оценил, сохранено: его вектор пригодится панели."""
        with self.lock:
            self.judge.last = getattr(self.mine, "last", None)
            self.judge.keep()

    def reject(self, data, url, page, score, kind):
        if self.rejected is not None and score is not None:
            self.rejected.add(data, url, page, score, kind)


class Rejected:
    """Превью того, что модель забраковала до скачивания: в панели среди них можно найти пропущенный топ."""
    KEEP, SIDE, NAME = 1500, 480, "list.jsonl"

    def __init__(self, folder: Path):
        self.folder, self.lock = Path(folder), threading.Lock()
        try:
            self.folder.mkdir(parents=True, exist_ok=True)
            rows = {}
            journal = self.folder / self.NAME
            for line in journal.read_text(encoding="utf-8", errors="replace").splitlines() if journal.is_file() else []:
                try:
                    row = json.loads(line)
                    rows.pop(row["f"], None)
                    rows[row["f"]] = line
                except (ValueError, KeyError, TypeError):
                    continue
            keep = dict(list(rows.items())[-self.KEEP:])
            if len(keep) < len(rows):              # память телефона: старые превью забываем
                for name in rows.keys() - keep.keys():
                    (self.folder / Path(name).name).unlink(missing_ok=True)
                part = journal.with_suffix(".part")
                part.write_text("\n".join(keep.values()) + "\n", encoding="utf-8")
                os.replace(part, journal)
        except OSError:
            pass

    def add(self, data, url, page, score, kind):
        name = hashlib.sha1(url_key(url).encode()).hexdigest()[:16] + ".jpg"
        try:
            with Image.open(io.BytesIO(data)) as img:
                img.draft("RGB", (self.SIDE, self.SIDE))
                small = img.convert("RGB")
            small.thumbnail((self.SIDE, self.SIDE))
            small.save(self.folder / name, "JPEG", quality=80)
            row = json.dumps({"f": name, "url": url, "page": page, "score": round(score, 1), "kind": kind, "ts": time.time()})
            with self.lock, (self.folder / self.NAME).open("a", encoding="utf-8") as handle:
                handle.write(row + "\n")
        except Exception:
            pass                                   # это лишь подсказка для человека: сбор из-за неё не прерываем


class SiteLog:
    """Что по журналам уже было на сайте: адреса, которые качать незачем, и галереи, из которых фото взяты.

    Читается один раз за запуск и на все потоки. Раньше каждый поток перечитывал журналы на каждой ссылке:
    на десятках тысяч адресов телефон тратил на это три четверти времени сбора."""
    DAYS = {"dup": 365, "small": 60, "junk": 60, "broken": 7, "taste": 30}    # потом вкус модели или сайт уже другие
    NEAR_DAYS = 5                        # не хватило меньше балла: модель за это время поумнеет, пусть посмотрит ещё раз
    NAME = "seen.jsonl"

    def __init__(self, folder: Path, site_root: Path, taste: bool):
        self.urls, self.done, self.lock = {}, set(), threading.Lock()
        self.files, self.frames = [], [0, 0]      # [(страница, файл, смотрела ли модель)] и сколько кадров было в скольких открытых съёмках: для карты сайта
        now = time.time()
        for row in self.rows({folder / self.NAME, site_root / self.NAME, *site_root.glob("part*/" + self.NAME),
                              site_root / "refused.jsonl", *site_root.glob("part*/refused.jsonl")}):
            try:
                why = row.get("why", "taste")
                days = self.NEAR_DAYS if row.get("near") else self.DAYS[why]
                if now - float(row["ts"]) < days * 86400 and (taste or why != "taste"):
                    self.urls[url_key(row["url"])] = why
            except (ValueError, KeyError, TypeError, AttributeError):
                continue
        for row in self.rows([site_root / MANIFEST, *site_root.glob("part*/" + MANIFEST)]):
            try:
                self.took(row.get("url") or "", row.get("page") or "", row.get("file") or "", row.get("score") is not None)
            except (ValueError, TypeError, AttributeError):
                continue

    @staticmethod
    def rows(journals):
        for journal in journals:
            try:
                with journal.open(encoding="utf-8", errors="replace") as handle:
                    for line in handle:
                        try:
                            yield json.loads(line)
                        except ValueError:
                            continue
            except OSError:
                continue

    def took(self, url, page, file="", judged=False):
        """Фото скачано: его адрес больше не нужен, а его галерею следующие ссылки пропустят."""
        path = urllib.parse.urlsplit(page).path.rstrip("/")
        with self.lock:
            self.urls[url_key(url)] = "dup"
            self.files.append((sys.intern(path), file, judged))
            while path.count("/") >= 2 and path not in self.done:      # в наборе уже есть и всё, что выше
                self.done.add(path)
                path = path.rsplit("/", 1)[0]

    def galleries(self):
        with self.lock:
            return set(self.done)

    def leaves(self):
        """Страницы, с которых взяты фото."""
        with self.lock:
            return {page for page, _file, _judged in self.files if page}


class Seen:
    """Память сайта о том, что скачивать незачем: дубли, мелочь, оформление и то, что не понравилось модели.

    Такие адреса пропускаются сразу, без единого запроса, и в следующих сборах тоже."""

    def __init__(self, folder: Path, site_root: Path, taste: bool, log: SiteLog | None = None):
        self.path = folder / SiteLog.NAME
        self.log = log or SiteLog(folder, site_root, taste)
        self.urls = self.log.urls

    def why(self, url):
        return self.urls.get(url_key(url), "")

    def add(self, url, why, score=None, near=False):
        key = url_key(url)
        if self.urls.get(key) == why:
            return
        self.urls[key] = why
        with self.path.open("a", encoding="utf-8") as handle:
            handle.write(json.dumps({"url": url, "why": why, "ts": time.time(),
                                     **({"near": True} if near else {}),
                                     **({"score": round(score, 1)} if score is not None else {})}) + "\n")


class Pager:
    """Страницы одного списка (тега): как быстро дойти до первой, где есть новое.

    Тысячи фото тега уже скачаны, и новое лежит на сотой странице. Подряд не листаем: после знакомой страницы прыгаем
    вперёд на 1, 2, 4… LEAP страниц. Конец списка ищем делением пополам. Дошли до нового: дальше по порядку, а
    пропущенное прыжком посмотрим в конце. Место запоминается, в следующий раз начнём с него."""
    LEAP, GUESSES = 64, 4

    def __init__(self, start, mark=None):
        mark = mark if isinstance(mark, dict) else {}
        self.start, self.shape, self.unit = start, None, 0
        self.mark = int(mark.get("page") or 0)                # докуда дошли в прошлый раз
        self.back = [int(n) for n in mark.get("back") or []]  # страницы, которые тогда перепрыгнули
        self.low, self.high, self.far, self.step = 0, None, 0, 0
        self.seen, self.faces, self.guesses, self.trying = set(), set(), [], None

    def learn(self, url, unit=0):
        """Запомнить, где в адресе номер страницы. unit: в адресе не номер, а «начиная с какого фото»."""
        found = PORTION_RE.search(url) if unit else page_spot(url)
        if found and not self.shape and int(found.group(1)) > 1:
            self.shape, self.unit = (url[:found.start(1)], url[found.end(1):]), unit

    def url(self, number):
        return self.start if number == 1 else f"{self.shape[0]}{(number - 1) * self.unit if self.unit else number}{self.shape[1]}"

    def number(self, url):
        """Какая это страница нашего списка; 0: адрес не отсюда."""
        if url == self.start:
            return 1
        if not self.shape or not (url.startswith(self.shape[0]) and url.endswith(self.shape[1])):
            return 0
        text = url[len(self.shape[0]):len(url) - len(self.shape[1]) or None]
        if not text.isdigit():
            return 0
        return int(text) // self.unit + 1 if self.unit else int(text)

    def after(self, number, state):
        """Посмотрели страницу: new (есть новое), old (всё знакомо), none (такой нет). Ответ: какую открыть следующей или None."""
        self.seen.add(number)
        if number in self.back:
            self.back.remove(number)
            if state != "new":                       # выше пропущенного тоже всё знакомо
                self.back = [n for n in self.back if n > number]
            return self._left()
        if state == "none":
            self.high = min(number, self.high or number)
        elif state == "new":
            skipped = [n for n in range(self.low + 1, number) if n not in self.seen]
            self.back = sorted({*self.back, *skipped}, reverse=True)[:200]
            self.low = self.far = max(self.low, number)
            self.step = 0
        else:
            self.low = self.far = max(self.low, number)
        if self.high:
            follow = (self.low + self.high) // 2
        elif state == "new":
            follow = number + 1
        elif self.mark > self.low:
            follow, self.mark = self.mark, 0
        else:
            self.step = min(self.LEAP, max(1, self.step * 2))
            follow = self.low + self.step
        return follow if follow not in self.seen and follow > self.low else self._left()

    def _left(self):
        return self.back[0] if self.back else None

    def keep(self):
        return {"page": self.far, "back": self.back[:200]}


class Marks:
    """Закладки сайта: до какой страницы каждого тега дошли. Общие для всех потоков, переживают перезапуск."""
    NAME, DAYS, lock = "pages.json", 60, threading.Lock()

    def __init__(self, folder):
        self.path = Path(folder) / self.NAME

    def _read(self):
        try:
            data = json.loads(self.path.read_text(encoding="utf-8"))
            return data if isinstance(data, dict) else {}
        except (OSError, ValueError):
            return {}

    def get(self, key):
        row = self._read().get(key)
        return row if isinstance(row, dict) and time.time() - row.get("ts", 0) < self.DAYS * 86400 else {}

    def put(self, key, row):
        with self.lock:
            data = {**self._read(), key: {**row, "ts": round(time.time())}}
            try:
                part = self.path.with_suffix(".part")
                part.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
                os.replace(part, self.path)
            except OSError:
                pass


class Clock:
    """На что уходит время потоков сбора: ждут сайт, ждут нейросеть. Остальное время поток разбирает страницы и файлы."""

    def __init__(self):
        self.lock, self.spent, self.lanes = threading.Lock(), {"site": 0.0, "judge": 0.0}, {}

    @contextlib.contextmanager
    def of(self, name):
        began = time.monotonic()
        try:
            yield
        finally:
            with self.lock:
                self.spent[name] += time.monotonic() - began

    @contextlib.contextmanager
    def lane(self):
        key = object()
        with self.lock:
            self.lanes[key] = [time.monotonic(), None]
        try:
            yield
        finally:
            with self.lock:
                self.lanes[key][1] = time.monotonic()

    def read(self):
        """{site, judge: секунды ожидания, wall: сколько всего работали потоки, lanes: сколько их сейчас}."""
        now = time.monotonic()
        with self.lock:
            rows = list(self.lanes.values())
            return {**{k: round(v, 1) for k, v in self.spent.items()}, "lanes": sum(end is None for _a, end in rows),
                    "wall": round(sum((end or now) - began for began, end in rows), 1)}


class RunShared:
    """Общая память всех потоков одного запуска: какие галереи уже открыты, какие фото уже взяты.

    Без неё разные теги одного сайта открывали одну и ту же галерею в разных потоках
    (дубли, лишний трафик, низкая скорость новых фото)."""

    def __init__(self):
        self.pace, self.clock = Pace(), Clock()
        self.turns: dict[str, int] = {}      # сайт без кнопки «дальше» → какая догадка об адресе подошла; отрицательное: сколько раз ни одна
        self.lock = threading.Lock()
        self.galleries: set[tuple[str, str]] = set()
        self.urls: set[str] = set()
        self.hashes: set[str] = set()
        self.dhashes, self.known = Near(4), Near(KNOWN_LIMIT)
        self.journals: dict[tuple, list] = {}      # журналы сайтов и папок: читаем один раз на запуск
        self.away: dict[str, dict] = {}            # чужие сайты, на которые ссылались страницы: их проверит искатель сайтов

    def saw_sites(self, parser, page_url):
        found, here = outside_links(parser, page_url), site_key(page_url)
        with self.lock:
            for site, (url, text) in found.items():
                if site in self.away or len(self.away) < 2000:
                    row = self.away.setdefault(site, {"url": url, "text": text, "from": []})
                    if here not in row["from"]:
                        row["from"].append(here)

    def keep_sites(self, path: Path):
        """Дописать увиденные чужие сайты в файл рядом с базой."""
        with self.lock:
            if not self.away:
                return
            try:
                known = json.loads(path.read_text(encoding="utf-8"))
            except (OSError, ValueError):
                known = {}
            merged = known if isinstance(known, dict) else {}
            for site, row in self.away.items():
                old = merged.pop(site, None) or {"from": []}
                merged[site] = {**row, "from": list(dict.fromkeys(old["from"] + row["from"]))[-20:]}
            with contextlib.suppress(OSError):
                part = path.with_suffix(".part")
                part.write_text(json.dumps(dict(list(merged.items())[-3000:]), ensure_ascii=False), encoding="utf-8")
                os.replace(part, path)

    def once(self, key, load):
        """Прочитать один раз и отдать всем потокам; остальные ждут первого, а не читают то же самое."""
        with self.lock:
            slot = self.journals.setdefault(key, [threading.Lock(), None])
        with slot[0]:
            if slot[1] is None:
                slot[1] = load()
            return slot[1]

    def claim_gallery(self, host: str, path: str) -> bool:
        """True — галерея наша (никто её ещё не открывал); False — её уже открыл другой поток."""
        key = (host.lower(), path.rstrip("/"))
        with self.lock:
            if key in self.galleries:
                return False
            self.galleries.add(key)
            return True

    def release_gallery(self, host: str, path: str):
        """Передумали открывать: пусть возьмёт другой поток."""
        with self.lock:
            self.galleries.discard((host.lower(), path.rstrip("/")))

    def claim_url(self, url: str) -> bool:
        with self.lock:
            if url in self.urls:
                return False
            self.urls.add(url)
            return True

    def claim_hash(self, digest: str) -> bool:
        with self.lock:
            if digest in self.hashes:
                return False
            self.hashes.add(digest)
            return True

    def claim_dhash(self, value: int) -> bool:
        with self.lock:
            if self.dhashes.has(value):
                return False
            self.dhashes.add(value)
            return True


def pid_alive(pid: int, marker: str = "neiro_harvest") -> bool:
    """Жив ли процесс pid и это ли наш парсер (pid после перезагрузки мог достаться другой программе)."""
    try:
        pid = int(pid)
        os.kill(pid, 0)
    except (OSError, ValueError, TypeError):
        return False
    try:
        cmd = Path(f"/proc/{pid}/cmdline").read_bytes().replace(b"\0", b" ").decode("utf-8", "replace")
    except OSError:
        return True                            # нет /proc (не Linux): считаем живым
    return marker in cmd


# ───────────────────────────── список тегов ─────────────────────────────
_COUNT_RE = re.compile(r"^(.*?)[\s(\[]*(\d[\d\s.,]*)\s*([kк])?[)\]]*$", re.I)
_NEXT_WORDS = {"next", "prev", "previous", "»", "«", "›", "‹", "→", "←", "следующая", "назад", "вперёд"}


def split_tag_label(text: str, link: str):
    """«Blonde (1 234)» → («Blonde», 1234). Если числа нет, число None."""
    text = " ".join((text or "").split())
    name, count = text, None
    match = _COUNT_RE.match(text)
    if match and match.group(1).strip():
        digits = re.sub(r"[\s.,]", "", match.group(2))
        if digits.isdigit():
            count = int(digits) * (1000 if match.group(3) else 1)
            name = match.group(1).strip()
    if not name:
        slug = urllib.parse.unquote(urllib.parse.urlsplit(link).path.rstrip("/").rsplit("/", 1)[-1])
        name = slug.replace("-", " ").replace("_", " ") or link
    return name, count


def list_tags(start_url: str, *, delay=1.0, max_pages=40, allow_local=False, log=print,
              fetcher: Fetcher | None = None) -> list[dict]:
    """Найти теги/категории в разделе (только внутри пути ссылки) и показать, не скачивая фото.

    Листает страницы самого списка (page=2, /2). Популярность — это число рядом с названием,
    если сайт его показывает; иначе остаётся порядок сайта. Возвращает [{url, name, count}].
    """
    fetcher = fetcher or Fetcher(delay, allow_local)
    start = clean_url(start_url, start_url)
    if not start:
        raise ValueError("Нужна ссылка вида https://сайт/tag/")
    fetcher._check_host(start)
    start_path = urllib.parse.urlsplit(start).path.rstrip("/")
    queue, seen, found, pages = [start], {start}, {}, 0
    while queue and pages < max_pages:
        url = queue.pop(0)
        if not fetcher.allowed(url):
            log(f"  robots.txt запрещает: {url}")
            continue
        try:
            html = fetcher.page(url)
        except (urllib.error.URLError, OSError, ValueError) as exc:
            log(f"  страница не открылась ({exc}): {url}")
            continue
        pages += 1
        parser = PageParser()
        try:
            parser.feed(html)
        except Exception:
            pass
        base = clean_url(url, parser.base) if parser.base else url
        for raw, text in parser.link_items:
            link = clean_url(base or url, raw)
            if not link or link in seen or not same_scope(link, start, True):
                continue
            parts = urllib.parse.urlsplit(link)
            if os.path.splitext(parts.path)[1].lower() in IMAGE_EXT or (parts.path.rstrip("/") == start_path and not parts.query):
                continue
            seen.add(link)
            paged = ("page" in parts.query.lower()
                     or re.search(r"/(page/)?\d{1,3}/?$", parts.path) is not None
                     or text.strip().lower() in _NEXT_WORDS)
            if paged:
                queue.append(link)
                continue
            name, count = split_tag_label(text, link)
            found[link] = {"url": link, "name": name, "count": count, "order": len(found)}
        log(f"Страница списка {pages}: найдено тегов {len(found)}")
    tags = list(found.values())
    if any(t["count"] for t in tags):
        tags.sort(key=lambda t: (-(t["count"] or 0), t["order"]))
    return [{"url": t["url"], "name": t["name"], "count": t["count"]} for t in tags]


# ───────────────────────────── теги фото ─────────────────────────────
# Ссылки вида /tag/blonde, /category/outdoor, /model/anna на странице фото — это её теги.
TAG_SEGMENTS = {"tag", "tags", "category", "categories", "cat", "genre", "niche", "topic",
                "model", "models", "pornstar", "actress", "label", "theme", "style", "keyword"}
TAG_LINKS = "tag_links.json"
NEAR_SITES = "sites_near.json"    # чужие сайты, на которые ссылаются ваши
BORING, BORING_LATER = 6, 8   # столько кадров подряд не понравилось: бросаем галерею (позже — если что-то уже взяли)
BULK_COVERS = 2              # «съёмки целиком»: сравнить столько обложек и сразу качать
FIRST_COVERS, COVERS_PER_PICK = 16, 5    # сколько обложек сравнить, прежде чем открывать галереи
KNOWN_GALLERY_DUPS = 3       # столько дублей подряд без новых фото: галерея уже есть у вас
PAGE_RETRIES = 2             # столько раз вернуться к странице, которая не открылась из-за сбоя
DRY_GALLERY_PAGES = 2        # столько страниц/кадров галереи без единого нового фото — и она считается скачанной
MAX_PAGE_TAGS = 40
CODE_MARK = zlib.crc32(Path(__file__).read_bytes())      # по нему панель видит, что идёт сбор ещё прошлой версией программы
PATIENCE, PATIENCE_FEW = 150.0, 8   # другие ссылки сайта ждут, а тут за столько секунд меньше стольких новых фото: уступить
LOW_SPACE = 2_000_000_000    # меньше свободного места: сбор останавливается, иначе телефон встанет
SITE_COUNTS = ("saved", "pages", "errors", "duplicates", "small", "looked", "refused", "skipped", "trusted", "robots")     # что видит панель
MAX_LANES_TOTAL = 14         # всего потоков одновременно (разные сайты); на один сайт — не больше «lanes» режима
SITE_LANES = 3               # выбранные теги одного сайта обходятся в столько потоков одновременно
# Режимы скорости: пауза между запросами к сайту, параллельные загрузки внутри потока, потоков на сайт.
SPEEDS = {"polite": {"delay": 1.0, "workers": 2, "lanes": 3},     # второй поток качает, пока модель смотрит; пауза та же
          "fast": {"delay": 0.5, "workers": 4, "lanes": 4},
          "max": {"delay": 0.25, "workers": 8, "lanes": 6}}
TAG_DRY_GALLERIES = 5        # столько галерей тега подряд без новых фото — тег считается исчерпанным, идём к следующему
DRY_TAG_DAYS = 14            # исчерпанный тег в следующих запусках пропускается столько дней
DRY_TAG_TRUST = 1798779710   # более ранним пометкам не верим: тег считался исчерпанным и тогда, когда сайт просто не отдавал фото


def clean_tag(text: str) -> str:
    """«  Big   Boobs (1 234) » → «big boobs». Пустая строка, если это не похоже на тег."""
    name = " ".join(str(text or "").replace("#", " ").split())
    if name:
        name = split_tag_label(name, "")[0]            # «Blonde (1 234)» → «Blonde»
    name = name.strip(" ,;:-_/|").casefold()
    if len(name) < 2 or len(name) > 40 or name.isdigit() or name in _NEXT_WORDS:
        return ""
    return name


def slug_tag(url: str) -> str:
    """Имя тега из адреса /tag/big-boobs/ → «big boobs»."""
    if search_words(url):
        return search_words(url)[:40]
    path = urllib.parse.unquote(urllib.parse.urlsplit(url).path.rstrip("/"))
    parts = [p for p in path.split("/") if p]
    while parts and (parts[-1].isdigit() or parts[-1].lower() in ("page", "all")):
        parts.pop()
    name = " ".join(parts[-1].replace("-", " ").replace("_", " ").split()).casefold() if parts else ""
    return name if name and len(name) <= 40 and not name.isdigit() else ""


def page_tag_links(parser, base_url: str) -> dict[str, str]:
    """Теги, которые страница показывает ссылками /tag/…, /category/…: {имя: адрес}."""
    found: dict[str, str] = {}
    for raw, text in parser.link_items:
        link = clean_url(base_url, raw)
        if not link:
            continue
        segments = {p.lower() for p in urllib.parse.urlsplit(link).path.split("/") if p}
        if not segments & TAG_SEGMENTS:
            continue
        name = clean_tag(split_tag_label(text, link)[0]) or slug_tag(link)
        if name:
            found.setdefault(name, link)
    return found


def extract_page_tags(parser, base_url: str) -> list[str]:
    """Теги страницы: из ссылок и из meta keywords."""
    names = list(page_tag_links(parser, base_url)) + [clean_tag(word) for word in parser.keywords]
    return [name for name in dict.fromkeys(names) if name][:MAX_PAGE_TAGS]


def save_tag_links(folder: Path, links: dict, lock=None):
    """Запомнить, где на сайте открываются теги: по ним панель сама найдёт новые места по вашему вкусу."""
    path = folder / TAG_LINKS
    with lock or threading.Lock():
        try:
            known = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            known = {}
        merged = {**(known if isinstance(known, dict) else {}), **links}
        if merged != known:
            try:
                part = path.with_suffix(".part")
                part.write_text(json.dumps(dict(list(merged.items())[-5000:]), ensure_ascii=False), encoding="utf-8")
                os.replace(part, path)
            except OSError:
                pass


def final_tags(rows: list[dict]) -> dict[str, list[str]]:
    """файл → теги. Тег, который есть почти на всех страницах (меню сайта), — не признак фото.

    Тег, по которому вы сами шли (source_tag), всегда остаётся.
    """
    pages = {r.get("page") for r in rows if r.get("page")}
    counts: dict[str, int] = {}
    seen_on: dict[str, set] = {}
    for r in rows:
        for tag in r.get("tags") or []:
            seen_on.setdefault(tag, set()).add(r.get("page"))
    for tag, where in seen_on.items():
        counts[tag] = len(where)
    chrome = set()
    if len(pages) >= 6:
        chrome = {t for t, n in counts.items() if n > 0.5 * len(pages)}
    result = {}
    for r in rows:
        tags = [t for t in (r.get("tags") or []) if t not in chrome]
        for extra in r.get("source_tags") or []:
            if extra and extra not in tags:
                tags.append(extra)
        if tags and r.get("file"):
            result[r["file"]] = tags
    return result


# ───────────────────────────── основной сбор ─────────────────────────────
def viewer_images(page_url):
    """Для страницы одного фото: две самые крупные картинки (их можно качать сразу, вместе со страницей)."""
    def pick(html):
        parser = PageParser()
        try:
            parser.feed(html)
        except Exception:
            return []
        base = clean_url(page_url, parser.base) if parser.base else page_url
        out = []
        for _p, raw in sorted(parser.images, key=lambda row: -row[0]):
            link = clean_url(base, raw)
            ext = os.path.splitext(urllib.parse.urlsplit(link or "").path)[1].lower()
            if link and (not ext or ext in IMAGE_EXT) and link not in out:
                out.append(link)
            if len(out) >= 2:
                break
        return out
    return pick


def harvest(start_url: str, out_dir: Path, *, max_photos=100, depth=1, max_pages=60,
            min_side=500, min_bytes=30_000, delay=1.0, stay_in_path=True,
            allow_local=False, log=print, fetcher: Fetcher | None = None,
            smart=False, deep=False, best=False, tags=False, per_tag=6, max_tags=30,
            exact_tag=False, stall_pages=80, workers=1, progress=None, shared=None, taste=None,
            patience=0.0, waiting=None, from_map=None) -> dict:
    """Скачать до max_photos картинок. Возвращает счётчики.

    tags=True — режим «теги → галереи»: стартовая страница это список тегов/категорий.
    Заходим в теги (до max_tags), на странице тега открываем первые per_tag галерей (ссылки,
    внутри которых превью — «клик по фото»), в галерее берём все крупные кадры и её страницы
    (2, 3…), но не уходим по «похожим» галереям. Порядок на странице тега — это порядок
    самого сайта (обычно популярное выше); «топ» определяет он и фильтр качества, не вкус.

    patience: если за столько секунд почти ничего нового, а другие ссылки ждут (waiting()), уступить им: stats["later"].
    from_map: [(адрес съёмки, обложка)] из карты сайта: открываем сразу их, списки не листаем.
    """
    fetcher = fetcher or Fetcher(delay, allow_local, workers=workers, pace=shared.pace if shared is not None else None)
    run_started = time.time()
    start = clean_url(start_url, start_url)
    if not start:
        raise ValueError("Нужна ссылка вида https://сайт/путь")
    fetcher._check_host(start)
    out_dir.mkdir(parents=True, exist_ok=True)
    once = shared.once if shared is not None else lambda _key, load: load()
    manifest = once(("folder", str(out_dir)), lambda: Manifest(out_dir))      # папка у каждого потока своя
    manifest.start = start_url
    stats = {"pages": 0, "saved": 0, "small": 0, "duplicates": 0, "broken": 0,
             "robots": 0, "errors": 0, "junk": 0, "chrome": 0, "below_top": 0, "looked": 0, "refused": 0, "skipped": 0,
             "trusted": 0}
    queue = deque([(start, 0)])
    seen_pages = {start}
    post_urls: set[str] = set()               # страницы галерей (режим тегов)
    viewer_urls: set[str] = set()             # страницы одного фото внутри галереи («клик по фото»)
    gallery_root: dict[str, str] = {}         # url галереи -> её путь (чтобы не уйти в «похожие»)
    tag_pages = tags_found = 0
    inherited: dict[str, tuple[list, list]] = {}   # страница → (теги родителя, теги-источники)
    page_source_tag = slug_tag(start) if exact_tag or tags else ""

    def is_list(link: str) -> bool:
        """Список (тег, раздел, ответ поиска), а не галерея."""
        return bool(search_words(link)) if search_words(start) else same_scope(link, start, True)

    def own_pagination(link: str) -> bool:
        """exact_tag: ссылка принадлежит тому же тегу (его страницы 2, 3… или ?page=2), другие теги — нет."""
        return same_list(link, start)

    if tags:
        depth = max(depth, 6)                  # границы задают max_pages / max_tags / per_tag
        deep = False                           # sitemap и «весь сайт» ломают разделение «тег/галерея»
    if deep:                                   # страницы из sitemap.xml — «до головы» по сайту
        for loc in discover_sitemap(fetcher, start, max_pages, log):
            link = clean_url(start, loc)
            if link and link not in seen_pages and same_scope(link, start, stay_in_path):
                seen_pages.add(link)
                queue.append((link, 1))
    tried_images: set[str] = set()
    page_hits: dict[str, int] = {}            # на скольких страницах встретилась картинка
    junk_urls: set[str] = set()
    target = max_photos * 3 if best else max_photos     # с запасом: потом оставим лучшие
    domain = safe_name(urllib.parse.urlsplit(start).netloc)
    dry_galleries: set[str] = set()           # галереи, где первая страница не дала НИ ОДНОГО нового фото
    gallery_progress: dict[str, list[int]] = {}   # галерея → [страниц/кадров открыто, сохранено]
    dry_tags_file = out_dir / "dry_tags.json"
    dry_tags: dict[str, float] = {}           # тег → когда признан исчерпанным (память между запусками)
    try:
        dry_tags = {k: float(v) for k, v in json.loads(dry_tags_file.read_text(encoding="utf-8")).items()
                    if float(v) > max(DRY_TAG_TRUST, time.time() - DRY_TAG_DAYS * 86400)}
    except (OSError, ValueError, TypeError, AttributeError):
        dry_tags = {}
    if exact_tag and slug_tag(start) in dry_tags:
        log(f"  Тег «{slug_tag(start)}» был исчерпан раньше; вы выбрали его снова, проверяю заново.")
        dry_tags.pop(slug_tag(start), None)
    # Галереи, из которых фото уже скачаны (по журналам этого сайта): их не открываем, а идём глубже в тег.
    site_root = out_dir.parent if out_dir.name.startswith("part") else out_dir
    journal = once(("site", str(site_root)), lambda: SiteLog(out_dir, site_root, bool(taste)))
    seen, done_galleries = Seen(out_dir, site_root, bool(taste), journal), journal.galleries()
    covers: dict[str, str] = {}               # страница (галерея или кадр) → превью, по которому решаем, открывать ли
    look_limit = max(200, max_photos * 12)    # вкусного мало: не перебирать сайт до бесконечности
    tasteless: set[str] = set()               # галереи, где фото были, но не понравились (это не «всё скачано»)

    gallery_link: dict[str, str] = {}         # путь галереи → её адрес
    gallery_dups: dict[str, int] = {}
    saved_before = 0
    saved_in: dict[str, int] = {}             # галерея → сколько из неё взяли
    bad_run: dict[str, int] = {}              # галерея → сколько кадров подряд не понравилось
    cover_score: dict[str, float] = {}
    previews: dict[str, dict | None] = {}     # фото или страница кадра → что нейросеть увидела на его превью
    suspect: set[str] = set()                 # галереи, где уже встретился дубль
    bulk = bool(taste) and taste.bulk
    trust: dict[str, int] = {}                # галерея → сколько следующих кадров берём без просмотра: предыдущий понравился
    streak: dict[str, int] = {}               # галерея → сколько дал последний понравившийся кадр
    unseen: set[str] = set()                  # галереи, где после кадров без просмотра проверки ещё не было
    hot: dict[str, str] = {}                  # галерея → кадр, который понравился последним
    relied: set[str] = set()                  # фото и страницы кадров, которые взяли так
    clock = shared.clock if shared is not None else Clock()
    site_tags: dict[str, str] = {}
    boring, opened = MAP_BORING if from_map is not None else BORING, []      # opened: съёмки из карты, которые открыли
    if from_map is not None:
        queue.clear()
        for link, cover in from_map:
            parts = urllib.parse.urlsplit(link)
            if link in seen_pages or parts.path.rstrip("/") in done_galleries or seen.why(link):
                continue
            seen_pages.add(link)
            post_urls.add(link)
            gallery_root[link] = parts.path.rstrip("/") + "/"
            gallery_link[gallery_root[link]] = link
            inherited[link] = ([], [])
            if cover:
                covers[link] = cover
            queue.append((link, 1))

    def follow(root, url, good):
        """Посмотрели кадр. Если перед ним в съёмке был удачный, это проверка: можно ли брать следующие не глядя."""
        before = hot.pop(root, None)
        if root in unseen or before not in (None, url):
            unseen.discard(root)
            taste.checked(good)
        if good:
            hot[root] = url

    def note_bad(root, url):
        """Кадр не понравился. Съёмка однородная: после нескольких таких подряд остальное не смотрим."""
        tasteless.add(root)
        bad_run[root] = bad_run.get(root, 0) + 1
        if bulk:
            follow(root, url, False)
        if (root in gallery_link and root not in dry_galleries
                and bad_run[root] >= (BORING_LATER if saved_in.get(root) else boring)):
            dry_galleries.add(root)
            if not saved_in.get(root):
                seen.add(gallery_link[root], "taste")
            log("    (эта съёмка не в вашем вкусе, иду к следующей)")

    def like(root, score, url):
        """Кадр (или обложка) понравился: если съёмки у вас ровные, следующие несколько кадров берём не глядя."""
        if bulk and score is not None:
            follow(root, url, score >= taste.gate)
            first, most = taste.steps()
            streak[root] = min(most, max(first, streak.get(root, 0) * 2)) if score >= taste.gate else 0
            trust[root] = streak[root]

    def rely(root, url):
        """Взять кадр без просмотра? Если в галерее уже встретился дубль, она может быть вашей: смотрим как обычно."""
        if url in relied:
            return True
        if trust.get(root, 0) <= 0 or root in suspect and not saved_in.get(root):
            return False
        trust[root] -= 1
        unseen.add(root)
        relied.add(url)
        return True

    def glance(target_url, slack, page, only_look=False):
        """Превью пришло: модель смотрит его заранее, а понравившееся сразу начинает качаться."""
        root = gallery_root.get(target_url) or gallery_root.get(page, "")

        def good(data, found):
            previews[target_url] = taste.preview(data, found)
            if root in suspect and not saved_in.get(root) or root in dry_galleries or not fetcher.allowed(target_url):
                return                        # похоже, эта галерея у вас уже есть: наперёд не качаем
            if target_url in gallery_root:        # страница: галерея или кадр
                fetcher.prefetch_page(target_url, viewer_images(target_url) if target_url in viewer_urls else None)
            else:
                fetcher.prefetch_image(target_url, page, room=4, then=glance_full(target_url))

        def then(data):
            if known_photo(data):
                suspect.add(root)
            else:
                taste.warm(data, slack, None if only_look else functools.partial(good, data), lambda: root not in dry_galleries)
        return then

    def first_frames(link):
        """Съёмка из карты, обложки нет: вместо неё заранее смотрим первые кадры, пока идёт предыдущая съёмка."""
        def then(html):
            for tile in page_view(html, link, True)["tiles"][:MAP_BORING]:
                if tile["src"] and tile["src"] != tile["url"] and not seen.why(tile["url"]) and fetcher.allowed(tile["src"]):
                    fetcher.prefetch_image(tile["src"], link, room=5, light=True, then=glance(tile["url"], taste.THUMB_SLACK, link, only_look=True))
            return ()
        return then

    def glance_full(key):
        """Пришло полное фото: смотрим заранее, но только если нейросеть не видела этот кадр на превью. key: фото или его страница."""
        def then(data):
            if not known_photo(data) and not taste.same(data, previews.get(key)):
                taste.warm(data)
        return then

    def known_photo(data):
        try:
            with Image.open(io.BytesIO(data)) as img:
                return in_gallery(img, shared)
        except Exception:
            return False                      # Pillow нет или картинка не читается

    def best_first(found, take, page):
        """Из галерей страницы сначала те, чья обложка нравится модели больше. take: взять только столько (0 — все)."""
        # съёмками целиком: одна понравившаяся уже надолго займёт загрузку, первых фото не ждём минутами
        first = max(BULK_COVERS, take * 2) if bulk else FIRST_COVERS
        head, rest, ranked = found[:first], found[first:], []
        for n, (link, lvl) in enumerate(head):
            if stats["looked"] >= look_limit:
                rest = head[n:] + rest
                break
            for ahead, _lvl in head[n:n + fetcher.workers * 2]:
                if covers.get(ahead) and not seen.why(ahead) and fetcher.allowed(covers[ahead]):
                    fetcher.prefetch_image(covers[ahead], page, room=5, light=True,
                                           then=glance(ahead, taste.COVER_SLACK, page, only_look=True))
            if worth(link, covers.pop(link, ""), page, taste.COVER_SLACK, gallery_root[link]):
                ranked.append((-cover_score.get(link, taste.gate), n, (link, lvl)))
            if progress:
                progress(stats)
        ranked = [item for *_order, item in sorted(ranked)] + rest
        for link, _lvl in ranked[take:] if take else []:       # не вошли: откроются в другой раз или в другом потоке
            if shared is not None:
                parts = urllib.parse.urlsplit(link)
                shared.release_gallery(parts.netloc, parts.path)
        return ranked[:take] if take else ranked

    def note_dup(root):
        """Дубль в галерее. Три дубля и ни одного нового фото: она уже есть у вас, остальное не качаем."""
        gallery_dups[root] = gallery_dups.get(root, 0) + 1
        if (root in gallery_link and root not in dry_galleries and gallery_dups[root] >= KNOWN_GALLERY_DUPS
                and stats["saved"] == saved_before and gallery_progress.get(root, [0, 0])[1] == 0):
            dry_galleries.add(root)
            seen.add(gallery_link[root], "dup")
            log("    (эта галерея у вас уже есть, иду к следующей)")
            note_dry_gallery(root)

    def worth(url, thumb, page, slack, root):
        """Стоит ли открывать страницу или качать полное фото: смотрим на превью (сначала дубль ли это, потом вкус)."""
        why = seen.why(url)
        if why:
            stats["skipped"] += 1
            if why == "dup":
                note_dup(root)
            return False
        if url not in post_urls and rely(root, url):
            return True
        if not thumb or thumb == url or not fetcher.allowed(thumb):
            return True                       # судить не по чему: решит само фото
        try:
            with clock.of("site"):
                data = fetcher.image(thumb, page, light=True)[0]
        except (urllib.error.URLError, OSError, ValueError):
            return True
        if known_photo(data):                 # модель такое фото уже смотрела: не тратим на него время
            stats["duplicates"] += 1
            seen.add(url, "dup")
            note_dup(root)
            return False
        stats["looked"] += 1
        with clock.of("judge"):
            good, score = taste.look(data, slack)
        like(root, score, url)
        if score is not None:
            cover_score[url] = score
            if good and url not in post_urls:
                previews[url] = taste.preview(data, (score, getattr(taste.mine, "last", None)))
        if not good:
            seen.add(url, "taste", score, near=score >= taste.gate - slack - 1)
            cover = url in post_urls
            taste.reject(data, url, page, score, "gallery" if cover else "frame" if url in viewer_urls else "photo")
            stats["refused"] += 1
            if cover:
                tasteless.add(root)
            else:
                note_bad(root, url)
        return good

    if exact_tag and stall_pages:
        # выбранный тег листаем глубоко, но терпение по размеру задачи: ради 25 фото
        # не листать 400 пустых страниц (это и были «17 минут на тег»)
        stall_pages = max(stall_pages, min(400, max(60, max_photos * 3)))
    gallery_tag: dict[str, str] = {}          # галерея → тег, из которого она открыта
    tag_dry_run: dict[str, int] = {}          # тег → сколько галерей подряд ничего не дали
    def note_dry_gallery(root_of: str):
        tag_key = gallery_tag.get(root_of, "")
        if not tag_key or root_of in counted_dry or root_of in tasteless:
            return
        counted_dry.add(root_of)
        tag_dry_run[tag_key] = tag_dry_run.get(tag_key, 0) + 1
        if tag_dry_run[tag_key] >= TAG_DRY_GALLERIES and tag_key not in dry_tags and not exact_tag:
            dry_tags[tag_key] = time.time()
            log(f"    (тег «{tag_key}» исчерпан: {TAG_DRY_GALLERIES} галерей подряд без новых фото. "
                "Перехожу к другому тегу.)")
            try:
                dry_tags_file.write_text(json.dumps(dry_tags), encoding="utf-8")
            except OSError:
                pass

    def mine(link):
        """Съёмка из карты: занять её для этого потока. Нет, если её уже взял поток, который листает тег."""
        if link not in claimed and gallery_link.get(gallery_root.get(link)) == link:
            parts = urllib.parse.urlsplit(link)
            claimed[link] = shared is None or shared.claim_gallery(parts.netloc, parts.path)
        return claimed.get(link, True)
    claimed: dict[str, bool] = {}
    marks = Marks(site_root)
    pager = Pager(start, marks.get(start))
    size = {key: marks.get(start)[key] for key in ("last", "per", "sure") if key in marks.get(start)}      # сколько всего в этом списке
    counted_at = (time.monotonic(), 0)

    def turn_page(number, state):
        """Страница списка разобрана: поставить в очередь следующую нужную."""
        follow = pager.after(number, state)
        if pager.high and pager.high - pager.low <= 1:          # дошли до конца списка
            size.update(last=pager.high - 1, sure=True)
        if pager.shape and pager.far > 1 or size:
            marks.put(start, {**size, **pager.keep()})
        if follow is not None and pager.shape:
            open_list(pager.url(follow))

    def open_list(link):
        seen_pages.add(link)
        queue.appendleft((link, 0))

    def guess_page(page):
        """Кнопки «дальше» нет, сайт догружает скриптом: пробуем обычные адреса второй страницы, не больше нескольких."""
        known = shared.turns.get(domain, 0) if shared is not None else 0
        if page == start and not pager.guesses and known > -2:
            count = len(set(parser.thumb_links))
            ways = [(n, url, count if re.search(r"[?&](?:start|offset)=\d+$", url) else 0)
                    for n, url in enumerate(next_guesses(start, count), 1)]
            if known > 0:
                ways = [way for way in ways if way[0] == known]
            pager.guesses = [(0, url, 0) for url in next_hints(html, start)[:1]] + (ways if known > 0 else ways[:3] + [w for w in ways if w[2]][-1:])
        while pager.guesses:
            way, link, unit = pager.guesses.pop(0)
            if link not in seen_pages and fetcher.allowed(link):
                pager.trying = (way, link, unit)
                open_list(link)
                return
        if shared is not None and pager.trying and known <= 0:
            shared.turns[domain] = known - 1          # не вышло: на других ссылках сайта долго не гадаем
        pager.trying = None

    counted_dry: set[str] = set()
    retried: dict[str, int] = {}              # страница → сколько раз отложена из-за сбоя
    idle_pages = 0                            # подряд страниц без новых фото (сайт «исчерпан» → переходим дальше)
    try:
        while queue and stats["saved"] < target and stats["pages"] < max_pages:
            if stall_pages and idle_pages >= stall_pages:
                log(f"  {stall_pages} страниц подряд без новых фото — тут всё уже скачано, перехожу дальше.")
                break
            if taste and stats["looked"] >= look_limit:
                log(f"  Просмотрено {stats['looked']}, по вкусу подошло {stats['saved']}. Дальше тут искать нет смысла.")
                break
            if low_space(out_dir):
                log("  В телефоне мало места: сбор остановлен.")
                stats["full"] = 1
                break
            if fetcher.tired:
                log("  Сайт снова и снова просит подождать. Оставляю его в покое, вернусь в другой раз.")
                break
            if patience and time.monotonic() - counted_at[0] >= patience:
                if stats["saved"] - counted_at[1] < PATIENCE_FEW and (waiting is None or waiting()):
                    log("  Здесь почти нет нового: пока уступаю место другим ссылкам, вернусь позже.")
                    stats["later"] = 1
                    break
                counted_at = (time.monotonic(), stats["saved"])
            page_url, level = queue.popleft()
            queue_before = len(queue)
            if from_map is not None and not mine(page_url):
                continue                                # её уже открыл другой поток, который листает тег
            if gallery_root.get(page_url) in dry_galleries and (page_url in post_urls or page_url in viewer_urls):
                continue                                # галерея уже скачана раньше: не открываем её страницы
            if tags and page_url != start:
                tag_key = gallery_tag.get(gallery_root.get(page_url, "")) or (
                    slug_tag(page_url) if page_url not in post_urls and page_url not in viewer_urls else "")
                if tag_key and tag_key in dry_tags:
                    continue                            # тег исчерпан (в этом или недавнем запуске)
            if not fetcher.allowed(page_url):
                stats["robots"] += 1
                log(f"  robots.txt запрещает: {page_url}")
                continue
            if taste and page_url in covers:
                slack = taste.COVER_SLACK if page_url in post_urls else taste.THUMB_SLACK
                if not worth(page_url, covers.pop(page_url), page_url, slack, gallery_root.get(page_url, "")):
                    if progress:
                        progress(stats)
                    continue
            if fetcher.workers > 1:            # пока разбираем эту страницу, следующие уже грузятся
                galleries = free = checks = 0
                for ahead, _lvl in list(itertools.islice(queue, fetcher.workers * 2)):
                    if gallery_root.get(ahead) in dry_galleries:
                        continue
                    if from_map is not None and not mine(ahead):
                        continue
                    if taste and ahead in post_urls:    # до дальних галерей дело может и не дойти: не занимаем очередь к сайту
                        galleries += 1
                        if galleries > (1 if from_map is None else MAP_AHEAD):
                            break
                    if taste and ahead in viewer_urls and trust.get(gallery_root.get(ahead), 0) > free:
                        free += 1                       # этот кадр возьмём без просмотра: сразу его страница и фото
                        if fetcher.allowed(ahead):
                            fetcher.prefetch_page(ahead, viewer_images(ahead))
                        continue
                    if bulk and ahead in viewer_urls:
                        checks += 1
                        if checks > 1:                  # что делать с остальными кадрами, решит этот
                            break
                    if taste and ahead in covers:       # сначала превью: страницу, может, и открывать не придётся
                        if covers[ahead] and not seen.why(ahead) and fetcher.allowed(covers[ahead]):
                            fetcher.prefetch_image(covers[ahead], page_url, room=5, light=True, then=glance(
                                ahead, taste.COVER_SLACK if ahead in post_urls else taste.THUMB_SLACK, page_url))
                        continue
                    if gallery_root.get(ahead) not in dry_galleries and fetcher.allowed(ahead):
                        # с моделью фото галереи сначала смотрим по превью, вслепую не качаем
                        fetcher.prefetch_page(ahead, viewer_images(ahead)
                                              if ahead in viewer_urls or ahead in post_urls and not taste else
                                              first_frames(ahead) if from_map is not None and ahead in post_urls else None)
            try:
                with clock.of("site"):
                    html = fetcher.page(page_url)
            except (urllib.error.URLError, OSError, ValueError) as exc:
                html = None
                if page_url == start and stats["pages"] == 0:
                    # Главная не открылась: пробуем соседние адреса (www/без www, http/https).
                    for alt in variants(start):
                        try:
                            html = fetcher.page(alt)
                            log(f"  основной адрес не открылся, работает: {alt}")
                            break
                        except (urllib.error.URLError, OSError, ValueError):
                            continue
                if html is None and retried.get(page_url, 0) < PAGE_RETRIES and not fetcher.tired and (
                        exc.code in (429, 500, 502, 503, 504) if isinstance(exc, urllib.error.HTTPError) else isinstance(exc, OSError)):
                    # сбой временный, а на странице списка могла быть единственная ссылка на следующие
                    retried[page_url] = retried.get(page_url, 0) + 1
                    queue.append((page_url, level))
                    log(f"  страница пока не открылась ({exc}), вернусь к ней: {page_url}")
                    continue
                if html is None:
                    gone = isinstance(exc, urllib.error.HTTPError) and exc.code in (404, 410)
                    if not (gone and (pager.trying and page_url == pager.trying[1] or pager.number(page_url) > 1)):      # дальше конца списка: это не ошибка
                        stats["errors"] += 1
                        log(f"  страница не открылась ({exc}): {page_url}")
                    if gone and from_map is not None and page_url in post_urls:
                        seen.add(page_url, "broken")       # в карте есть, а на сайте уже нет
            if html is None:
                if pager.trying and page_url == pager.trying[1]:
                    guess_page(page_url)
                elif exact_tag and pager.number(page_url) > 1:
                    turn_page(pager.number(page_url), "none")
                continue
            stats["pages"] += 1
            parser = PageParser()
            try:
                parser.feed(html)
            except Exception:
                pass
            base = clean_url(page_url, parser.base) if parser.base else page_url
            films = {raw for raw in parser.thumb_links if film_link(clean_url(base or page_url, raw))}
            if films and len(set(parser.thumb_links)) - len(films) >= 4:      # рядом с роликами есть фото: ролики не открываем
                parser.thumb_links = [raw for raw in parser.thumb_links if raw not in films]
                parser.link_items = [row for row in parser.link_items if row[0] not in films]
            if shared is not None:
                shared.saw_sites(parser, page_url)
            log(f"Страница {stats['pages']}: {page_url}  (скачано {stats['saved']}/{target})")
            saved_before, errors_before = stats["saved"], stats["errors"]
            counted = stats["saved"] + stats["skipped"] + stats["duplicates"]
            for raw_url in {clean_url(base or page_url, r) for _p, r in parser.images}:
                if raw_url:
                    page_hits[raw_url] = page_hits.get(raw_url, 0) + 1
            thumb_of = ({t["url"]: t["src"] for t in page_view(html, page_url, True)["tiles"] if t["src"] != t["url"]}
                        if taste else {})
            full_of = {src: url for url, src in thumb_of.items()}      # превью → его полное фото
            settled: set[str] = set()                  # с этими фото уже всё решено: их превью отдельно не качаем
            parent_tags, parent_src = inherited.get(page_url, ([], []))
            here_tags = extract_page_tags(parser, base or page_url)
            site_tags.update(page_tag_links(parser, base or page_url))
            cur_tags = list(dict.fromkeys(list(parent_tags) + here_tags))[:MAX_PAGE_TAGS]
            cur_src = list(parent_src)
            if page_url not in post_urls and page_url not in viewer_urls and tags:
                own = slug_tag(page_url)           # страница тега: «этот тег я выбрал сам»
                if own and same_scope(page_url, start, True):
                    page_source_tag = own
            if smart:
                junk_urls |= {clean_url(base or page_url, j) for j in parser.junk} - {None}
            if not tags and page_url == start:
                here_host = urllib.parse.urlsplit(page_url).netloc.lower()
                clicks = {clean_url(base or page_url, r) for r in parser.thumb_links}
                clicks = {c for c in clicks if c and urllib.parse.urlsplit(c).netloc.lower() == here_host
                          and not same_scope(c, start, True)}
                if len(clicks) >= 6:
                    # страница-список превью (категория, модель, поиск): открываем каждое превью и берём фото оттуда
                    tags, exact_tag, depth, per_tag = True, True, max(depth, 4), 0
                    page_source_tag = slug_tag(start)
                    log(f"  Это страница с превью ({len(clicks)} шт.): открываю каждое и скачиваю фото изнутри.")
            # приоритет: полный размер → srcset → data-* → src
            candidates = sorted(parser.images, key=lambda row: -row[0])
            if tags and page_url not in post_urls and page_url not in viewer_urls and parser.thumb_links:
                candidates = [c for c in candidates if c[0] >= 4]        # список превью: сами превью не качаем
            elif parser.preview_imgs:
                # картинка внутри ссылки на другую страницу — это превью (кадра, похожей галереи, «ещё»):
                # само превью не качаем, крупная версия берётся со страницы, куда ведёт ссылка
                candidates = [c for c in candidates if c[1] not in parser.preview_imgs or c[0] >= 4]
            coming = []                        # что с этой страницы понадобится: (адрес, превью ли это)
            if fetcher.workers > 1:
                for _priority, raw in candidates[:600]:
                    image_url = clean_url(base or page_url, raw)
                    if (not image_url or image_url in tried_images or seen.why(image_url)
                            or smart and image_url in junk_urls):
                        continue
                    if os.path.splitext(urllib.parse.urlsplit(image_url).path)[1].lower() not in {"", *IMAGE_EXT}:
                        continue
                    if image_url in full_of:
                        continue
                    small = thumb_of.get(image_url)
                    coming.append((image_url, small or image_url, bool(small)))
                if page_url in viewer_urls:
                    del coming[2:]

            def fetch_ahead():
                """Следующие фото страницы качаются, пока текущее рассматривает модель."""
                free = trust.get(root_here, 0)
                for n, (image, ahead, light) in enumerate(coming[:fetcher.workers * 2]):
                    if n < free:                       # возьмём без просмотра: превью не нужно, сразу полное фото
                        if fetcher.allowed(image):
                            fetcher.prefetch_image(image, page_url, room=4)
                    elif bulk and n > free:            # дальше решит этот кадр: наперёд нейросеть не занимаем
                        break
                    elif fetcher.allowed(ahead):
                        fetcher.prefetch_image(ahead, page_url, light=light, then=None if not taste else
                                               glance(image, taste.THUMB_SLACK, page_url) if light else
                                               glance_full(page_url if page_url in viewer_urls else image))
            root_here = gallery_root.get(page_url, "")
            attempts = 0
            for _priority, raw in candidates:
                if stats["saved"] >= target:
                    break
                if page_url in viewer_urls and attempts >= 4:
                    break                     # страница одного фото: главная картинка в первых кандидатах
                if root_here in dry_galleries:
                    break                     # выяснилось, что эта галерея у вас уже есть
                image_url = clean_url(base or page_url, raw)
                if not image_url or image_url in tried_images or full_of.get(image_url) in settled:
                    continue
                if smart and image_url in junk_urls:
                    tried_images.add(image_url)
                    stats["junk"] += 1
                    continue
                tried_images.add(image_url)
                ext = os.path.splitext(urllib.parse.urlsplit(image_url).path)[1].lower()
                if ext and ext not in IMAGE_EXT:
                    continue
                why = seen.why(image_url)
                if why:                       # знакомый адрес: ни запроса, ни паузы
                    settled.add(image_url)
                    stats["skipped"] += 1
                    if why == "dup":
                        note_dup(root_here)
                    elif why == "taste":
                        tasteless.add(root_here)
                    continue
                if coming:
                    fetch_ahead()
                    coming = [c for c in coming if c[0] != image_url]
                if shared is not None and not shared.claim_url(image_url):
                    stats["duplicates"] += 1
                    continue                      # эту картинку уже взял другой поток
                if not fetcher.allowed(image_url):
                    stats["robots"] += 1
                    continue
                attempts += 1
                if taste and page_url not in viewer_urls and not worth(
                        image_url, thumb_of.get(image_url), page_url, taste.THUMB_SLACK, root_here):
                    settled.add(image_url)
                    continue
                if bulk and coming:
                    fetch_ahead()                     # кадр понравился: следующие можно качать сразу
                refused_before, dups_before = stats["refused"], stats["duplicates"]
                seen_as = page_url if page_url in viewer_urls else image_url
                result = save_image(fetcher, image_url, page_url, out_dir, manifest,
                                    domain, min_side, min_bytes, stats, smart,
                                    tags=cur_tags, source_tags=cur_src, shared=shared, taste=taste, seen=seen,
                                    before=previews.get(seen_as), blind=bulk and seen_as in relied, clock=clock)
                if bulk and result and seen_as not in relied and not trust.get(root_here):
                    like(root_here, getattr(taste.mine, "score", None), seen_as)
                if seen_as == image_url:
                    previews.pop(seen_as, None)        # только теперь: загрузка наперёд тоже смотрит сюда
                if stats["refused"] > refused_before:
                    note_bad(root_here, seen_as)
                if stats["duplicates"] > dups_before:
                    note_dup(root_here)
                    if page_url in viewer_urls:
                        seen.add(page_url, "dup")    # и страницу этого кадра больше не открывать
                if result or stats["refused"] > refused_before or stats["duplicates"] > dups_before:
                    settled.add(image_url)
                if result:
                    saved_in[root_here] = saved_in.get(root_here, 0) + 1
                    bad_run[root_here] = 0
                    log(f"    ✓ {result}")
            failed = stats["errors"] > errors_before      # сайт не отдал фото: это не значит, что нового здесь нет
            idle_pages = 0 if stats["saved"] > saved_before else idle_pages + (not failed)
            if progress:
                progress(stats)
            root_of = gallery_root.get(page_url)
            if root_of and gallery_link.get(root_of) == page_url:      # сколько кадров в съёмке: панель прикинет, сколько фото на сайте
                inner = {clean_url(base or page_url, raw) for raw in parser.thumb_links} - {None, page_url}
                count = (len({raw for weight, raw in parser.images if weight == 4})           # превью ведёт сразу на фото
                         + sum(urllib.parse.urlsplit(link).path.startswith(root_of) for link in inner))      # или на страницу кадра
                if count:
                    journal.frames = [journal.frames[0] + count, journal.frames[1] + 1]
                if from_map is not None and not failed:
                    opened.append(root_of)
            if tags and root_of and (page_url in post_urls or page_url in viewer_urls):
                done = gallery_progress.setdefault(root_of, [0, 0])
                done[0] += not failed
                done[1] += stats["saved"] - saved_before
                if done[0] >= DRY_GALLERY_PAGES and done[1] == 0 and root_of not in dry_galleries:
                    dry_galleries.add(root_of)         # первые страницы/кадры галереи ничего нового не дали
                    log("    (в этой галерее нет новых фото, иду к следующей)")
                    note_dry_gallery(root_of)
            if tags and root_of and (page_url in post_urls or page_url in viewer_urls) \
                    and stats["saved"] > saved_before and gallery_tag.get(root_of):
                tag_dry_run[gallery_tag[root_of]] = 0   # нашлись новые фото: тег ещё жив
            if tags and level < depth:
                here = urllib.parse.urlsplit(page_url)
                if page_url in post_urls:
                    # Галерея: идём только по её страницам (/post/1/2, ?page=2), не по «похожим».
                    # страницы галереи лежат внутри её пути (/g/x/2) или отличаются запросом (?page=2)
                    folder = gallery_root.get(page_url) or (here.path.rsplit("/", 1)[0] + "/")
                    for raw in parser.links:
                        link = clean_url(base or page_url, raw)
                        if not link or link in seen_pages or link in post_urls:
                            continue
                        parts = urllib.parse.urlsplit(link)
                        ext = os.path.splitext(parts.path)[1].lower()
                        paged = ("page" in parts.query.lower()
                                 or re.search(r"/(page/)?\d{1,3}/?$", parts.path) is not None)
                        if (ext not in IMAGE_EXT and parts.netloc.lower() == here.netloc.lower()
                                and (parts.path.startswith(folder)
                                     or parts.path.rstrip("/") + "/" == folder) and paged):
                            seen_pages.add(link)
                            post_urls.add(link)
                            gallery_root[link] = gallery_root.get(page_url, "")
                            inherited[link] = (cur_tags, cur_src)
                            queue.appendleft((link, level + 1))
                    # «Клик по фото»: страницы отдельных кадров этой же галереи. Берём только ссылки
                    # внутри пути галереи, поэтому «похожие» галереи не открываются. На странице кадра
                    # лежит версия крупнее той, что видна в списке.
                    root = gallery_root.get(page_url, "")
                    if root:
                        for raw in parser.thumb_links:
                            link = clean_url(base or page_url, raw)
                            if not link or link in seen_pages:
                                continue
                            if seen.why(link):
                                seen_pages.add(link)
                                stats["skipped"] += 1
                                if seen.why(link) == "dup":
                                    note_dup(root)
                                elif seen.why(link) == "taste":
                                    tasteless.add(root)
                                continue
                            parts = urllib.parse.urlsplit(link)
                            if (parts.netloc.lower() == here.netloc.lower()
                                    and parts.path.startswith(root) and parts.path != root):
                                seen_pages.add(link)
                                viewer_urls.add(link)
                                covers[link] = thumb_of.get(link, "")
                                gallery_root[link] = root
                                inherited[link] = (cur_tags, cur_src)
                                queue.appendleft((link, level + 1))
                elif page_url in viewer_urls:
                    pass                               # страница кадра: ссылок дальше не берём
                else:
                    tag_pages += 1
                    # 1) галереи по клику на превью — первые per_tag, сразу (до остальных тегов)
                    taken = met = 0
                    fresh = []
                    for raw in parser.thumb_links:
                        link = clean_url(base or page_url, raw)
                        if not link or link in seen_pages:
                            continue
                        parts = urllib.parse.urlsplit(link)
                        if parts.netloc.lower() != here.netloc.lower():
                            continue
                        if is_list(link):
                            continue                   # это другой тег/страница списка, не галерея
                        # 0 = все галереи тега; с моделью берём с запасом и откроем лучшие по обложке
                        if per_tag and taken >= per_tag * (COVERS_PER_PICK if taste else 1):
                            break
                        seen_pages.add(link)
                        met += 1
                        if parts.path.rstrip("/") in done_galleries or seen.why(link):
                            stats["known_galleries"] = stats.get("known_galleries", 0) + 1
                            stats["skipped"] += 1
                            continue                   # эту галерею уже качали раньше: не открываем, листаем дальше
                        if shared is not None and not shared.claim_gallery(parts.netloc, parts.path):
                            stats["known_galleries"] = stats.get("known_galleries", 0) + 1
                            stats["skipped"] += 1
                            continue                   # её прямо сейчас качает другой поток (из другого тега)
                        taken += 1
                        post_urls.add(link)
                        gallery_root[link] = parts.path.rstrip("/") + "/"
                        gallery_link[gallery_root[link]] = link
                        if page_source_tag:
                            gallery_tag[gallery_root[link]] = page_source_tag
                        inherited[link] = ([], [page_source_tag] if page_source_tag else [])
                        covers[link] = thumb_of.get(link, "")
                        fresh.append((link, level + 1))
                    if exact_tag and page_number(start) == 1:      # дальше по списку ведёт pager
                        for link in sorted({clean_url(base or page_url, raw) or "" for raw in parser.links}, key=page_number):
                            if link and page_number(link) > 1 and own_pagination(link):
                                pager.learn(link)
                        if page_url == start and met and not per_tag:
                            shown = list_size([page_number(link) for link in {clean_url(base or page_url, raw) or "" for raw in parser.links}
                                               if link and own_pagination(link)], met)
                            size.update(shown if shown["last"] >= size.get("last", 0) or shown["sure"] else {"per": met})
                        met += stats["saved"] + stats["skipped"] + stats["duplicates"] - counted      # фото прямо на странице списка
                        face = frozenset(parser.thumb_links)
                        state = "none" if not met or face in pager.faces else "new" if taken or stats["saved"] > saved_before else "old"
                        pager.faces.add(face)
                        if pager.trying and page_url == pager.trying[1]:
                            if state == "none" or met < 3:
                                guess_page(page_url)
                            else:
                                pager.learn(page_url, pager.trying[2])
                                if shared is not None and pager.trying[0]:
                                    shared.turns[domain] = pager.trying[0]
                                pager.trying, pager.guesses = None, []
                                turn_page(2, state)
                        else:
                            turn_page(pager.number(page_url) or 1, state)
                            if page_url == start and not pager.shape:
                                guess_page(page_url)
                    if taste and len(fresh) > 1:
                        fresh = best_first(fresh, per_tag, page_url)
                    for item in reversed(fresh):       # без модели порядок сайта сохраняем
                        queue.appendleft(item)
                    # 2) другие теги и страницы списка — в конец очереди (с потолком max_tags)
                    for raw in parser.links:
                        link = clean_url(base or page_url, raw)
                        if not link or link in seen_pages or link in post_urls:
                            continue
                        ext = os.path.splitext(urllib.parse.urlsplit(link).path)[1].lower()
                        if ext in IMAGE_EXT or not same_scope(link, start, True) or leads_away(link):
                            continue
                        if exact_tag and (not own_pagination(link) or pager.shape and pager.number(link)):
                            continue                   # выбран конкретный тег: чужие теги не трогаем, а свои страницы листает pager
                        if not re.search(r"/(page/)?\d{1,4}/?$|[?&]page=", link):    # страницы 2, 3… это не новые теги
                            if max_tags and tags_found >= max_tags:                 # 0 = все теги
                                continue
                            tags_found += 1
                        seen_pages.add(link)
                        # страницы 2, 3… того же списка вглубь не считаются: новое может лежать и на сотой
                        queue.append((link, level if exact_tag else level + 1))
            elif level < depth:
                for raw in parser.links:
                    link = clean_url(base or page_url, raw)
                    if not link or link in seen_pages:
                        continue
                    ext = os.path.splitext(urllib.parse.urlsplit(link).path)[1].lower()
                    if ext in IMAGE_EXT or not same_scope(link, start, stay_in_path) or leads_away(link):
                        continue
                    seen_pages.add(link)
                    queue.append((link, level + 1))
            # Галерея из одной страницы без новых фото и без продолжения: она тоже «пустая» для тега.
            if (tags and page_url in post_urls and gallery_root.get(page_url)
                    and stats["saved"] == saved_before and len(queue) <= queue_before):
                root_now = gallery_root[page_url]
                if gallery_progress.get(root_now, [0, 0])[1] == 0 and not failed:
                    note_dry_gallery(root_now)
    except KeyboardInterrupt:
        log("\nОстановлено вручную — то, что скачано, сохранено.")
    finally:
        fetcher.close()
        busy = {gallery_root.get(link) for link, _level in queue}
        for root in opened[:-1]:                  # открыли, а брать нечего: в следующий раз карта их не предложит
            if not saved_in.get(root) and root not in busy and not seen.why(gallery_link[root]):
                seen.add(gallery_link[root], "taste" if root in tasteless else "dup" if gallery_dups.get(root) else "small")
        host = urllib.parse.urlsplit(start).netloc.lower()
        save_tag_links(site_root, {name: link for name, link in site_tags.items()
                                   if urllib.parse.urlsplit(link).netloc.lower() == host}, shared.lock if shared else None)
    if stats.get("known_galleries"):
        log(f"  Пропущено галерей, скачанных раньше: {stats['known_galleries']} (не открывались).")
    if fetcher.slowed:
        log("  Сайт просил притормозить (ответ 429/503): делал паузы, потом понемногу ускорялся.")
    if smart:
        _move_site_chrome(out_dir, manifest, page_hits, stats, log)
    if best:
        _keep_best(out_dir, manifest, max_photos, stats, log, since=run_started)
    stats["folder"] = str(out_dir)
    return stats


def _move_aside(out_dir: Path, rows, folder_name: str, why: str):
    """Уводим СВОИ скачанные файлы в служебную подпапку «_…» (NEIRO её не считает галереей)."""
    target = out_dir / folder_name
    target.mkdir(exist_ok=True)
    log_path = out_dir / "harvest_filtered.jsonl"
    for row in rows:
        source = out_dir / row["file"]
        if not source.is_file():
            continue
        destination = target / source.name
        if destination.exists():
            continue
        shutil.move(str(source), str(destination))
        with log_path.open("a", encoding="utf-8") as handle:
            handle.write(json.dumps({"file": row["file"], "url": row.get("url"), "why": why,
                                     "moved_to": f"{folder_name}/{row['file']}"},
                                    ensure_ascii=False) + "\n")


def _manifest_rows(out_dir: Path):
    rows = []
    path = out_dir / MANIFEST
    if path.is_file():
        for line in path.read_text(encoding="utf-8", errors="replace").splitlines():
            try:
                rows.append(json.loads(line))
            except ValueError:
                pass
    return rows


def _move_site_chrome(out_dir, manifest, page_hits, stats, log):
    """Картинка, которая повторяется на многих страницах, — часть оформления сайта, не контент."""
    pages = max(1, stats["pages"])
    if pages < 4:
        return
    limit = max(3, int(pages * 0.3))
    often = {url for url, count in page_hits.items() if count >= limit}
    rows = [r for r in _manifest_rows(out_dir) if r.get("url") in often] if often & manifest.urls else []
    if rows:
        _move_aside(out_dir, rows, "_site_chrome", "repeats-on-many-pages")
        stats["chrome"] = len(rows)
        log(f"  оформление сайта (повторяется на {limit}+ страницах) убрано: {len(rows)}")


def _keep_best(out_dir, manifest, keep, stats, log, since=0.0):
    """Оставляем `keep` кадров ЭТОГО запуска с лучшей технической оценкой; остальные — в _below_top.
    Фото прошлых запусков не трогаются."""
    present = [r for r in _manifest_rows(out_dir)
               if (out_dir / r["file"]).is_file() and float(r.get("ts") or 0) >= since]
    if len(present) <= keep:
        return
    present.sort(key=lambda r: -(r.get("quality") or 0))
    worse = present[keep:]
    _move_aside(out_dir, worse, "_below_top", "below-top-quality")
    stats["below_top"] = len(worse)
    log(f"  оставлено лучших по техкачеству: {keep}, остальные ({len(worse)}) в _below_top")


def low_space(folder) -> bool:
    try:
        return shutil.disk_usage(folder).free < LOW_SPACE
    except OSError:
        return False


def save_image(fetcher, url, page_url, out_dir, manifest, domain, min_side, min_bytes, stats,
               smart=False, tags=None, source_tags=None, shared=None, taste=None, seen=None, before=None, blind=False, clock=None):
    """blind: эту съёмку модель уже одобрила, кадр берём без просмотра."""
    remember, clock = seen.add if seen is not None else lambda *_, **_k: None, clock or Clock()
    try:
        with clock.of("site"):
            data, kind = fetcher.image(url, page_url)
    except (urllib.error.URLError, OSError, ValueError):
        stats["errors"] += 1
        return None
    if len(data) < min_bytes:
        stats["small"] += 1
        remember(url, "small")
        return None
    digest = hashlib.sha256(data).hexdigest()
    if digest in manifest.hashes or (shared is not None and digest in shared.hashes):
        stats["duplicates"] += 1
        remember(url, "dup")
        return None
    width = height = None
    value = None
    metrics = {}
    ext = ".jpg"
    if Image is not None:
        try:
            ImageFile.LOAD_TRUNCATED_IMAGES = False        # недокачанное — брак
            with Image.open(io.BytesIO(data)) as img:
                width, height = img.size
                fmt = (img.format or "").upper()
                img.draft("RGB", (512, 512))           # раскодируем один раз и сразу мельче: в 3 раза быстрее, отпечатки те же
                img = img.convert("RGB")
            value, mark = dhash(img), gallery_hash(img)
            already = in_gallery(img, shared, mark)
            if smart:
                metrics = image_metrics(img, (width, height))
            ext = {"JPEG": ".jpg", "PNG": ".png", "WEBP": ".webp"}.get(fmt)
            if ext is None:
                stats["broken"] += 1
                return None
        except Exception:
            stats["broken"] += 1
            remember(url, "broken")
            return None
        if min(width, height) < min_side:
            stats["small"] += 1
            remember(url, "small")
            return None
        if smart and junk_reason(metrics):
            stats["junk"] += 1
            remember(url, "junk")
            return None
        if manifest.near_duplicate(value):
            stats["duplicates"] += 1
            remember(url, "dup")
            return None
        if already:                                    # это фото уже есть в вашей галерее
            stats["duplicates"] += 1
            stats["in_gallery"] = stats.get("in_gallery", 0) + 1
            remember(url, "dup")
            return None
    else:
        guessed = os.path.splitext(urllib.parse.urlsplit(url).path)[1].lower()
        ext = guessed if guessed in IMAGE_EXT else ".jpg"
        if "image" not in kind.lower():
            stats["broken"] += 1
            return None
    if shared is not None:                         # последняя проверка: то же фото у другого потока
        if not shared.claim_hash(digest) or (value is not None and not shared.claim_dhash(value)):
            stats["duplicates"] += 1
            return None
    score = None
    if taste is not None and blind:
        stats["trusted"] += 1
    elif taste is not None:                        # главный вопрос: понравится ли вам. Нет: файл не сохраняем
        stats["looked"] += not before                      # кадр уже посчитан по превью
        with clock.of("judge"):
            good, score = taste.look(data, before=before)
        if not good:
            remember(url, "taste", score, near=score >= taste.gate - 1)
            taste.reject(data, url, page_url, score, "photo")
            stats["refused"] += 1
            return None
    name = f"{domain}_{manifest.count + 1:05d}_{digest[:8]}{ext}"
    target = out_dir / name
    part = target.with_name(name + ".part")
    part.write_bytes(data)
    os.replace(part, target)                       # файл появляется только целым
    manifest.add({"file": name, "url": url, "page": page_url, "sha256": digest,
                  "dhash": value, "w": width, "h": height, "bytes": len(data),
                  "ts": time.time(), **({"quality": metrics.get("quality"),
                                          "sharp": metrics.get("sharp")} if metrics else {}),
                  **({"score": round(score, 1)} if score is not None else {}),
                  **({"tags": list(tags)} if tags else {}),
                  **({"source_tags": list(source_tags)} if source_tags else {})})
    if seen is not None:
        seen.log.took(url, page_url, name, score is not None)
    if shared is not None and value is not None:
        with shared.lock:
            shared.known.add(mark)                 # второй раз это фото узнаем уже по превью
    if score is not None:
        taste.saved()
    stats["saved"] += 1
    return f"{name} ({width}x{height})" if width else name


# ───────────────────────────── меню ─────────────────────────────
def ask(question: str, default, cast=str):
    raw = input(f"{question} [{default}]: ").strip()
    if not raw:
        return default
    try:
        return cast(raw)
    except ValueError:
        print("  Не понял, беру значение по умолчанию.")
        return default


def interactive(args):
    print("\n=== NEIRO Harvest — сбор фото с сайта ===")
    print("Скачивайте только то, что вам разрешено использовать. robots.txt соблюдается.\n")
    while True:
        print("1) Скачать фото по ссылке\n2) Как потом выбрать лучшие\n0) Выход")
        choice = input("Выбор: ").strip()
        if choice == "0":
            return 0
        if choice == "2":
            print("\nПосле скачивания откройте панель NEIRO →\n"
                  "  1. «🔄 Найти новые фото и папки» (скан)\n"
                  "  2. Выберите папку Harvest/<сайт> в верхнем списке\n"
                  "  3. «⭐ Лучшие фото» → оценивайте → «💾 Сохранить лучшие»\n")
            continue
        if choice != "1":
            continue
        raw = input("Ссылка (или несколько через пробел): ").strip()
        if not raw:
            continue
        urls = [u if re.match(r"^https?://", u) else "https://" + u for u in raw.split()]
        url = urls[0]
        number = ask("Сколько фото скачать", 100, int)
        depth = ask("Глубина обхода (0 — только эта страница, 1 — + ссылки, 2 — ещё глубже)", 1, int)
        pages = ask("Максимум страниц", 60, int)
        side = ask("Минимальная сторона фото, px", 500, int)
        delay = ask("Пауза между запросами, сек (не меньше 0.5)", 1.0, float)
        mode = input("Только эта категория (Enter), весь сайт (s) или «до головы» с sitemap (d)? "
                     ).strip().lower()
        stay, deep = mode not in ("s", "d"), mode == "d"
        if deep:
            depth, pages = max(depth, 4), max(pages, 500)
        best = input("Оставить только лучшие по техкачеству? (y/Enter=нет) ").strip().lower() == "y"
        root = Path(args.root).expanduser()
        folder = root / "Harvest" / (safe_name(urllib.parse.urlsplit(url).netloc)
                                     if len(urls) == 1 else "Collection")
        print(f"\nПапка: {folder}\nСтарт…  (остановить: Ctrl+C)\n")
        for one in urls:
            print(f"=== {one} ===")
            print_summary(run_one(one, folder, number, depth, pages, side, delay, stay,
                                  args.allow_local, deep=deep, best=best))


TAG_PATH_RE = re.compile(r"/(tags?|categories|category|cats?|topics?|collections?|niches?|genres?|themes?|keywords?)(/|$)", re.I)


def looks_like_tag_index(url: str) -> bool:
    """Ссылка вида https://сайт/tag/ или /categories/ — список тегов, а не одна галерея."""
    return bool(TAG_PATH_RE.search(urllib.parse.urlsplit(url).path) or search_words(url))


def is_single_tag(url: str) -> bool:
    """https://сайт/tag/blonde — один тег (а /tag/ и /tag/?page=2 — список всех)."""
    if search_words(url):                          # ответ поиска самого сайта: такой же список на одну тему
        return True
    parts = [p for p in urllib.parse.urlsplit(url).path.split("/") if p]
    for i, part in enumerate(parts):
        if TAG_PATH_RE.search(f"/{part}/"):
            rest = parts[i + 1:]
            return bool(rest) and rest[0].lower() != "page" and not rest[0].isdigit()
    return False


def run_one(url, folder, number, depth, pages, side, delay, stay, allow_local,
            smart=True, deep=False, best=False, tags=False, per_tag=6, max_tags=30, exact_tag=False,
            log=print, stall_pages=80, workers=1, progress=None, shared=None, taste=None, patience=0.0, waiting=None, from_map=None):
    try:
        return harvest(url, folder, max_photos=number, depth=max(0, min(depth, 6)),
                       max_pages=max(1, min(pages, 2000)), min_side=max(0, side),
                       delay=max(0.2, delay), stay_in_path=stay, allow_local=allow_local,
                       smart=smart, deep=deep, best=best, tags=tags,
                       per_tag=max(0, min(per_tag, 1000)), max_tags=max(0, min(max_tags, 5000)),
                       exact_tag=exact_tag, log=log, stall_pages=stall_pages,
                       workers=workers, progress=progress, shared=shared, taste=taste, patience=patience, waiting=waiting, from_map=from_map)
    except ValueError as exc:
        print(f"Ошибка: {exc}")
        return {"saved": 0, "folder": str(folder), "pages": 0, "small": 0, "duplicates": 0,
                "broken": 0, "robots": 0, "errors": 1, "junk": 0, "chrome": 0, "below_top": 0}


def read_links(args) -> list[str]:
    """Ссылки из командной строки и из файла (по одной в строке, # — комментарий)."""
    raw = list(args.url or [])
    if args.list:
        for line in Path(args.list).expanduser().read_text(encoding="utf-8").splitlines():
            line = line.split("#", 1)[0].strip() + (MAP_MARK if line.strip().endswith("/" + MAP_MARK) else "")
            if line:
                raw.append(line)
    links, seen = [], set()
    for item in raw:
        for piece in item.split():
            link = piece if re.match(r"^https?://", piece) else "https://" + piece
            if link not in seen:
                seen.add(link)
                links.append(link)
    return links


def print_summary(stats):
    print("\nГотово.")
    print(f"  Скачано: {stats['saved']}   Страниц: {stats['pages']}")
    print(f"  Пропущено: мелких {stats['small']}, дубликатов {stats['duplicates']}, "
          f"битых {stats['broken']}, запрещено robots.txt {stats['robots']}, ошибок {stats['errors']}")
    print(f"  Отсеяно: логотипы/иконки/баннеры {stats.get('junk', 0)}, "
          f"оформление сайта {stats.get('chrome', 0)}, ниже топа {stats.get('below_top', 0)} "
          "(отсеянное лежит в подпапках «_…», ничего не удалено)")
    print(f"  Папка: {stats['folder']}")
    print("  Дальше: панель NEIRO → «🔄 Найти новые фото и папки» → выберите эту папку "
          "→ «⭐ Лучшие фото».\n")


def map_seeds(url, folder, shared, args, log):
    """Новые съёмки сайта для «https://сайт/#map»: карту, если её нет или она устарела, сначала строим."""
    site_root = folder.parent if folder.name.startswith("part") else folder
    journal = shared.once(("site", str(site_root)), lambda: SiteLog(folder, site_root, bool(args.judge)))

    def load():
        site = SiteMap(site_root, journal)
        if site.old():
            log("Строю карту сайта: беру список страниц, который сайт сам публикует для программ.")
            fetcher = Fetcher(args.delay, args.allow_local, pace=shared.pace)
            try:
                site.build(fetcher, url, log)
            finally:
                fetcher.close()
        return site
    site = shared.once(("map", str(site_root)), load)
    if not site.rows:
        log("Сайт не открылся, карту построю в другой раз." if site.info.get("way") == "fail"
            else "Сайт не публикует список своих съёмок: новое ищу по тегам и разделам.")
        return site, []
    likes = {}
    if args.likes:
        with contextlib.suppress(OSError, ValueError):
            likes = json.loads(Path(args.likes).read_text(encoding="utf-8"))
    seeds = site.fresh(likes)
    log(f"Карта сайта: съёмок {site.info['total']}, у вас {site.info['have']}, не в вашем вкусе {site.info['passed']}, новых {site.info['left']}. Иду сразу к новым.")
    return site, seeds


def run_count(links, args) -> int:
    """Только посчитать: карта каждого сайта и размер каждой ссылки. Фото не качаются."""
    sites = {}
    for url in links:
        sites.setdefault(urllib.parse.urlsplit(url).netloc.lower(), []).append(url)

    def one(urls):
        folder = Path(args.root).expanduser() / "Harvest" / safe_name(urllib.parse.urlsplit(urls[0]).netloc)
        fetcher, marks = Fetcher(args.delay if args.delay is not None else 1.0, args.allow_local), Marks(folder)
        try:
            site = SiteMap(folder, SiteLog(folder, folder, True))
            site.build(fetcher, urls[0], lambda *_: None)
            print(f"{site_host(urls[0])}: " + (f"съёмок {site.info['total']}, новых {site.info['left']}" if site.rows else "списка страниц нет"), flush=True)
            for url in urls:
                if url.endswith(MAP_MARK):
                    continue
                with contextlib.suppress(urllib.error.URLError, OSError, ValueError):
                    size = count_list(fetcher, url)
                    if size and size["per"] >= 3:
                        folder.mkdir(parents=True, exist_ok=True)
                        marks.put(url, {**marks.get(url), **size})
        except (urllib.error.URLError, OSError, ValueError) as exc:
            print(f"{site_host(urls[0])}: не получилось посчитать ({exc})", flush=True)
        finally:
            fetcher.close()
    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        list(pool.map(one, sites.values()))
    return 0


def run_list_tags(links, args) -> int:
    """--list-tags: найти теги и записать их в JSON (панель показывает галочки)."""
    if not links:
        print("Ошибка: нужна ссылка на раздел с тегами, например https://сайт/tag/")
        return 1
    try:
        tags = list_tags(links[0], delay=max(0.5, args.delay or 1.0), allow_local=args.allow_local)
    except ValueError as exc:
        print(f"Ошибка: {exc}")
        return 1
    if args.out_json:
        Path(args.out_json).expanduser().write_text(
            json.dumps({"source": links[0], "tags": tags}, ensure_ascii=False), encoding="utf-8")
    for tag in tags[:50]:
        print(f"  {tag['name']}" + (f"  ({tag['count']})" if tag["count"] else ""))
    print(f"Найдено тегов: {len(tags)}" if tags else "Теги не найдены: страница не отдала ссылки на теги.")
    return 0 if tags else 1


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description="Сборщик фото с сайта для NEIRO")
    parser.add_argument("url", nargs="*", help="одна или несколько ссылок (сайт или категория)")
    parser.add_argument("--list", help="файл со списком ссылок (по одной в строке)")
    parser.add_argument("--max", type=int, default=100, help="сколько фото оставить (на каждую ссылку)")
    parser.add_argument("--depth", type=int, default=1, help="глубина обхода ссылок (0–6)")
    parser.add_argument("--pages", type=int, default=60, help="максимум страниц (до 2000)")
    parser.add_argument("--min-side", type=int, default=None,
                        help="минимальная сторона, px (500; в режиме тегов 800: только крупные кадры)")
    parser.add_argument("--delay", type=float, default=None, help="пауза между запросами, сек")
    parser.add_argument("--speed", choices=sorted(SPEEDS), default="polite",
                        help="polite — вежливо, fast — быстро, max — максимум (выше риск блокировки по IP)")
    parser.add_argument("--stats", help="файл JSON с живой статистикой (для панели)")
    parser.add_argument("--whole-site", action="store_true",
                        help="ходить по всему сайту, а не только по этой категории")
    parser.add_argument("--deep", action="store_true",
                        help="обойти сайт «до головы»: sitemap.xml + глубина 4 + до 500 страниц + весь сайт")
    parser.add_argument("--best", action="store_true",
                        help="скачать с запасом ×3 и оставить лучшие по техкачеству (размер, резкость)")
    parser.add_argument("--no-filter", action="store_true",
                        help="не отсеивать логотипы/иконки/баннеры/оформление сайта")
    parser.add_argument("--root", default=os.environ.get("NEIRO_PHOTO_ROOT", DEFAULT_ROOT),
                        help="корень галереи; результат: <root>/Harvest/<сайт> или Harvest/Collection")
    parser.add_argument("--out", help="своя папка вывода (одна на все ссылки)")
    parser.add_argument("--sequential", action="store_true",
                        help="несколько сайтов по очереди в одну папку (по умолчанию — одновременно, у каждого своя папка)")
    parser.add_argument("--stall-pages", type=int, default=80,
                        help="сколько страниц подряд без новых фото терпеть, прежде чем идти дальше (0 = без лимита)")
    parser.add_argument("--tags", action="store_true",
                        help="режим «теги → галереи»: ссылка это список тегов/категорий; заходит в теги, "
                             "открывает галереи по клику на превью и берёт все крупные кадры")
    parser.add_argument("--no-tags", action="store_true", help="не включать режим тегов автоматически")
    parser.add_argument("--per-tag", type=int, default=0, help="сколько галерей брать с каждого тега (0 = все, по умолчанию)")
    parser.add_argument("--max-tags", type=int, default=0, help="сколько тегов обойти (0 = все, по умолчанию)")
    parser.add_argument("--spread", action="store_true",
                        help="список тегов: брать по 2 галереи с тега, чтобы хватило на разные теги")
    parser.add_argument("--exact-tags", action="store_true",
                        help="ссылки — конкретные теги (из списка): ходить только по ним и их страницам")
    parser.add_argument("--list-tags", action="store_true",
                        help="только найти теги/категории по ссылке и вывести список, фото не скачивать")
    parser.add_argument("--count", action="store_true", help="только посчитать, сколько на сайтах съёмок и сколько ещё не скачано")
    parser.add_argument("--likes", help="файл JSON от панели: ваши оценки и любимые теги, чтобы по карте сайта сначала идти к похожему")
    parser.add_argument("--out-json", help="куда записать список тегов (для --list-tags)")
    parser.add_argument("--shares", help="файл JSON {ссылка: сколько фото}: своё число для каждой ссылки вместо --max")
    parser.add_argument("--judge", help="файл JSON от панели: качать только то, что понравится по мнению вашей модели")
    parser.add_argument("--judge-test", help="проверить отбор на одном фото и выйти (для панели)")
    parser.add_argument("--known", help="файл с отпечатками фото вашей галереи (по одному в строке): "
                                         "такие фото не скачиваются повторно")
    parser.add_argument("--allow-local", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args(argv)
    if args.judge_test:                       # тот же путь, что при настоящем сборе: модель, нейросеть, оценка
        judge, data = Taste.load(args.judge).judge, Path(args.judge_test).read_bytes()
        judge.score(data)
        started = time.time()
        print(json.dumps({"score": round(judge.score(data), 2), "seconds": round(time.time() - started, 2)}))
        return 0
    if args.stats:                            # запущен из панели: её кнопки важнее, сбор берёт свободное время процессора
        with contextlib.suppress(OSError, AttributeError):
            os.nice(5)
    links = read_links(args)
    if args.list_tags:
        return run_list_tags(links, args)
    if args.count:
        return run_count(links, args)
    known = load_known(args.known)
    if known:
        print(f"Учтено фото вашей галереи (не буду скачивать копии): {known}")
    if not links:
        return interactive(args)
    shares = json.loads(Path(args.shares).read_text(encoding="utf-8")) if args.shares else {}
    speed = SPEEDS[args.speed]
    if args.delay is None:
        args.delay = speed["delay"]
    depth, pages, whole = args.depth, args.pages, args.whole_site
    if args.deep:
        depth, pages, whole = max(depth, 4), max(pages, 500), True
    by_site: dict[str, list[tuple[int, str]]] = {}
    lanes: dict[str, int] = {}
    for number, url in enumerate(links, 1):
        host = urllib.parse.urlsplit(url).netloc.lower()
        key = host
        if (args.exact_tags or args.speed != "polite") and not args.out and not args.sequential:
            # несколько ссылок одного сайта: несколько потоков на сайт, у каждого своя пауза
            lane = lanes[host] = (lanes.get(host, -1) + 1) % speed["lanes"]
            key = f"{host}#{lane}" if lane else host
        by_site.setdefault(key, []).append((number, url))
    # потоков больше, чем можно сразу: сначала по одному каждому сайту, потом вторые, третьи
    by_site = dict(sorted(by_site.items(), key=lambda kv: int(kv[0].partition("#")[2] or 0)))
    todo: dict[str, deque] = {}                # сайт → ссылки, которые ждут: их берёт любой освободившийся поток этого сайта
    for number, url in enumerate(links, 1):
        host = urllib.parse.urlsplit(url).netloc.lower()
        todo.setdefault(host, deque()).append((number, url, 0))
    parallel = len(by_site) > 1 and not args.out and not args.sequential
    if args.out:
        folder = Path(args.out).expanduser()
    elif len(by_site) > 1 and not parallel:
        folder = Path(args.root).expanduser() / "Harvest" / "Collection"   # одна папка на все сайты
    else:
        folder = Path(args.root).expanduser() / "Harvest" / safe_name(urllib.parse.urlsplit(links[0]).netloc)
    if parallel:
        print(f"Сайтов: {len(by_site)}. Обхожу их одновременно, у каждого своя папка в {Path(args.root).expanduser() / 'Harvest'} "
              "(пауза между запросами к каждому сайту сохраняется).")
    else:
        print(f"Папка для всех фото: {folder}")
    pid_file = Path(args.stats).with_name("harvest.pid") if args.stats else None
    if pid_file is not None:
        try:
            other = int(pid_file.read_text(encoding="utf-8").split()[0])
        except (OSError, ValueError, IndexError):
            other = 0
        if other and other != os.getpid() and pid_alive(other):
            print(f"Уже идёт другой сбор (процесс {other}). Два сбора сразу мешают друг другу: "
                  "остановите его в панели («⏹ Остановить сбор») и запустите снова.")
            return 3
        try:
            pid_file.write_text(str(os.getpid()), encoding="utf-8")
        except OSError:
            pid_file = None
    taste, taste_error = None, ""
    if args.judge:
        try:
            taste = Taste.load(args.judge)
            print(f"Модель смотрит фото до скачивания: беру только с баллом от {taste.gate:g}.", flush=True)
        except Exception as exc:               # без отбора лучше, чем совсем без фото
            taste_error = f"{type(exc).__name__}: {str(exc)[:200]}"
            print(f"Отбор по вкусу не запустился, качаю без него: {taste_error}", flush=True)
    shared = RunShared()                       # одна память на все потоки этого запуска
    total = {"saved": 0, "errors": 0}
    lock = threading.Lock()
    live = {"started": time.time(), "speed": args.speed, "target": sum(shares.get(url, args.max) for url in links),
            "links": len(links), "sites": {}, "done": False, "pid": os.getpid(), "taste": taste.gate if taste else 0,
            "taste_error": taste_error, "code": CODE_MARK}

    def write_live():
        if not args.stats:
            return
        with lock:
            live["asked"], live["slow"] = shared.pace.asked, shared.pace.slowed()
            live["time"] = shared.clock.read()
            live["net"] = {host: [round(v, 1) for v in row] for host, row in list(shared.pace.net.items())}
            if taste:                              # что тормозит: нейросеть или сайт
                live["model"] = getattr(taste.judge, "stamp", 0)      # когда обучена модель, которая сейчас судит
                live["taught"] = getattr(taste.judge, "taught", 0)    # последняя ваша оценка, которую она уже учла
                live["judge"] = [round(taste.spent, 1), taste.count, round(time.time() - live["started"], 1), taste.crowd, taste.reused]
            data = json.dumps(live, ensure_ascii=False)
        try:
            tmp = Path(args.stats).with_suffix(".tmp")
            tmp.write_text(data, encoding="utf-8")
            os.replace(tmp, args.stats)
        except OSError:
            pass

    left: set[str] = set()                     # ссылки, которые уже один раз уступили место, ничего не дав
    stop_writer = threading.Event()

    near_file = Path(args.stats).with_name(NEAR_SITES) if args.stats else None

    def count_maps():
        """Сколько нового осталось на сайтах, где идём по карте: панель показывает это и во время сбора."""
        for key, (_lock, site_map) in list(shared.journals.items()):
            if key[0] == "map" and site_map is not None and site_map.rows:
                site_map.count()

    def writer():
        turn = 0
        while not stop_writer.wait(2.0):
            write_live()
            turn += 1
            if turn % 30 == 0:                 # сбор могут остановить в любую минуту
                shared.keep_sites(near_file)
            if turn % 30 == 10:
                count_maps()
    if args.stats:
        threading.Thread(target=writer, daemon=True).start()

    def work(site, items):
        site_folder = (Path(args.root).expanduser() / "Harvest" / safe_name(site.split("#")[0])) if parallel else folder
        if "#" in site:                       # второй/третий поток сайта: своя подпапка (свой журнал, без гонок)
            site_folder = site_folder / f"part{int(site.split('#')[1]) + 1}"
        mark = f"[{site}] " if parallel else ""

        def say(text=""):
            with lock:
                print(mark + str(text), flush=True)
        waiting = todo[site.split("#")[0]]
        while True:
            with lock:
                if not waiting:
                    return
                number, url, had = waiting.popleft()
            say(f"\n=== [{number}/{len(links)}] {url} ===")
            by_map = url.endswith(MAP_MARK)
            tags = args.tags or by_map or (not args.no_tags and looks_like_tag_index(url))
            # ссылка на один тег: качаем именно его, в соседние теги не уходим
            exact = args.exact_tags or by_map or (tags and not args.tags and is_single_tag(url))
            per_tag = args.per_tag or (2 if args.spread and tags and not exact else 0)
            if by_map:
                pass
            elif exact and not args.exact_tags:
                say("Это один тег: качаю только его.")
            elif tags:
                say("Режим «теги → галереи»: захожу в теги, открываю галереи по превью "
                    f"({'все теги' if not args.max_tags else 'до %d тегов' % args.max_tags}, "
                    f"{'все галереи' if not per_tag else 'по %d галерей' % per_tag} с каждого тега).")
            side = args.min_side if args.min_side is not None else (800 if tags else 500)
            key = site.split("#")[0]
            base_saved = {}

            def on_progress(stats, key=key, base_saved=base_saved, url=url):
                with lock:
                    row = live["sites"].setdefault(key, dict.fromkeys(SITE_COUNTS, 0))
                    prev = base_saved.get(url, {})
                    for name in SITE_COUNTS:
                        row[name] += stats.get(name, 0) - prev.get(name, 0)
                    base_saved[url] = {n: stats.get(n, 0) for n in SITE_COUNTS}
                    live["full"] = live.get("full") or stats.get("full", 0)
            site_map, seeds = map_seeds(url, site_folder, shared, args, say) if by_map else (None, None)
            if by_map and not seeds:
                continue
            with shared.clock.lane():
                stats = run_one(url, site_folder, max(1, shares.get(url, args.max) - had), depth, max(pages, 2000) if tags else pages,
                                side, args.delay, True if tags else not whole, args.allow_local,
                                smart=not args.no_filter, deep=args.deep and not tags, best=args.best,
                                tags=tags, per_tag=per_tag, max_tags=args.max_tags,
                                exact_tag=exact, log=say, stall_pages=args.stall_pages,
                                workers=speed["workers"], progress=on_progress, shared=shared, taste=taste,
                                patience=PATIENCE, waiting=lambda: bool(waiting), from_map=seeds)
            if by_map:
                site_map.count()
            with lock:
                if stats.get("later") and (stats["saved"] or url not in left):      # дважды подряд пусто: в этом сборе не возвращаемся
                    waiting.append((number, url, had + stats["saved"]))
                    (left.discard if stats["saved"] else left.add)(url)
                if not parallel:
                    print_summary(stats)
                else:
                    print(f"{mark}итого: скачано {stats['saved']}, страниц {stats['pages']}, ошибок {stats['errors']}")
                row = live.setdefault("by_link", {}).setdefault(url, {})
                row.update({k: row.get(k, 0) + stats.get(k, 0) for k in ("saved", "looked", "refused", "skipped", "pages")})
                total["saved"] += stats["saved"]
                total["errors"] += stats["errors"]

    try:
        if parallel:
            with concurrent.futures.ThreadPoolExecutor(max_workers=min(MAX_LANES_TOTAL, len(by_site))) as pool:
                for future in [pool.submit(work, site, items) for site, items in by_site.items()]:
                    future.result()
        else:
            for site, items in by_site.items():
                work(site, items)
    finally:
        if pid_file is not None:
            try:
                if pid_file.read_text(encoding="utf-8").strip() == str(os.getpid()):
                    pid_file.unlink()
            except OSError:
                pass
    if taste:
        taste.close()
    stop_writer.set()
    count_maps()
    live["done"] = True
    write_live()
    if near_file:
        shared.keep_sites(near_file)
    if len(links) > 1:
        print(f"ИТОГО скачано: {total['saved']} фото")
    return 0 if total["saved"] or not total["errors"] else 1


if __name__ == "__main__":
    code = main()
    with contextlib.suppress(OSError, ValueError):
        sys.stdout.flush()
    os._exit(code)                 # всё уже сохранено: сайт, который так и не ответил, не ждём
