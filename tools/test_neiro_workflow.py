#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Регрессионные проверки основного цикла NEIRO:
выбрал папку → увидел настоящие фото → оценил → получил подборку → сохранил в NEIRO_Best.

Без доступа к пользовательским фото: галерея создаётся во временной папке.
Тесты 'HTTP' поднимают настоящую панель отдельным процессом.
"""
from __future__ import annotations

import contextlib
import copy
import hashlib
import importlib.util
import io
import json
import os
import random
import re
import shutil
import signal
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time
import unittest
import urllib.error
import urllib.request
import zipfile
import zlib
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

from PIL import Image, ImageDraw

ROOT = Path(__file__).resolve().parents[1]
APP_FILE = ROOT / "curator_ai_pro_v4 (1).py"
SPEC = importlib.util.spec_from_file_location("neiro_workflow_under_test", APP_FILE)
APP = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(APP)


# ───────────────────────────── вспомогательное ─────────────────────────────
def make_photo(path: Path, warm: float, seed: int, ext: str | None = None) -> Path:
    """Небольшое настоящее изображение (разные цвета и фигуры)."""
    rnd = random.Random(seed)
    image = Image.new("RGB", (320, 240), (int(40 + 200 * warm), rnd.randint(40, 200),
                                          int(230 - 200 * warm)))
    draw = ImageDraw.Draw(image)
    for _ in range(rnd.randint(4, 25)):
        x, y, size = rnd.randint(0, 260), rnd.randint(0, 190), rnd.randint(15, 90)
        draw.ellipse([x, y, x + size, y + size],
                     fill=tuple(rnd.randint(0, 255) for _ in range(3)))
    path.parent.mkdir(parents=True, exist_ok=True)
    image.save(path.with_suffix(ext) if ext else path)
    return path


def make_gallery(root: Path) -> dict[str, int]:
    """Вложенные папки, кириллица, пробелы, % и _ в именах; разные форматы."""
    layout = {"Camera": 6, "Travel/Горы": 5, "Travel/Море": 5, "Travel/Cities/Алматы центр": 4,
              "Мои фото/Семья 2024": 4, "100%_done": 3, "100X_done": 3}
    seed = 0
    for rel, count in layout.items():
        for i in range(count):
            seed += 1
            ext = [".jpg", ".png", ".webp", ".jpeg"][i % 4]
            make_photo(root / rel / f"фото {i:02d}{ext}", warm=(seed % 10) / 10, seed=seed)
    return layout


def make_app(tmp: Path, source: Path, **extra) -> "APP.App":
    args = SimpleNamespace(db=str(tmp / "curator.db"), home=str(source), source=str(source),
                           workers=2, move=False, liked_from=None, vision_model=None, **extra)
    return APP.App(args)


@contextlib.contextmanager
def silence():
    """Заглушить вывод программы (панели и прогресс-бары) на время вызова."""
    with open(os.devnull, "w") as sink, mock.patch("sys.stdout", new=sink):
        yield


def scan_quietly(app):
    with silence():
        return APP.scan(app)


def train_on_gallery(app, count=24):
    """Реальные оценки реальных фото и реальное обучение (быстрый режим)."""
    rows = app.store.db.execute(
        "SELECT path,size,mtime,feats,dhash,w,h FROM photos WHERE feats IS NOT NULL "
        "ORDER BY path").fetchall()
    session = 1
    for index, (path, size, mtime, blob, hsh, w, h) in enumerate(rows[:count]):
        warm = APP.unpack(blob)[APP.NAMES.index("теплота")]
        score = 9.0 if warm > 0 else 1.0
        item = {"path": path, "key": APP.file_key(size, mtime, path), "blob": blob,
                "dhash": int(hsh, 16), "w": w, "h": h, "score": 5.0}
        with silence():
            APP.apply_rating(app, item, score, session, None)
    with silence():
        return APP.train(app.store, quick=True, verbose=False)


# ───────────────────────────── режимы просмотра ────────────────────────────
class FolderViewTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "JuicyVault"
        self.layout = make_gallery(self.root)
        self.app = make_app(Path(self.tmp.name), self.root)
        scan_quietly(self.app)

    def tearDown(self):
        self.app.store.db.close()
        self.tmp.cleanup()

    def paths(self, mode="v_all"):
        total = APP.browse_total(self.app, mode)
        rows = []
        while len(rows) < total:
            page = APP.browse_rows(self.app, mode, len(rows), 7)
            self.assertTrue(page)
            rows += page
        return [row["path"] for row in rows], total

    def test_whole_gallery_lists_every_photo_once(self):
        paths, total = self.paths()
        self.assertEqual(total, sum(self.layout.values()))
        self.assertEqual(len(paths), len(set(paths)))
        self.assertTrue(all(Path(p).is_file() for p in paths))

    def test_selected_folder_includes_nested_folders(self):
        self.app.focus = "Travel"
        paths, total = self.paths()
        self.assertEqual(total, 5 + 5 + 4)
        self.assertTrue(all("/Travel/" in p for p in paths))

    def test_nested_folder_only_its_own_photos_with_cyrillic_and_spaces(self):
        self.app.focus = "Travel/Cities/Алматы центр"
        paths, total = self.paths()
        self.assertEqual(total, 4)
        self.assertTrue(all("/Travel/Cities/Алматы центр/" in p for p in paths))

    def test_percent_and_underscore_in_folder_names_do_not_leak(self):
        """Диапазон пути вместо LIKE: '100%_done' не должен цеплять '100X_done'."""
        self.app.focus = "100%_done"
        paths, total = self.paths()
        self.assertEqual(total, 3)
        self.assertTrue(all("/100%_done/" in p for p in paths))

    def test_sibling_folders_with_similar_names_do_not_leak(self):
        """«Travel» не должна подтягивать «Travel2», «Travel_old» и «Travel-x»."""
        for sibling in ("Travel2", "Travel_old", "Travel-x", "Travel Копия"):
            make_photo(self.root / sibling / "a.jpg", 0.3, hash(sibling) % 1000)
        scan_quietly(self.app)
        self.app.focus = "Travel"
        paths, total = self.paths()
        self.assertEqual(total, 14)
        self.assertTrue(all("/Travel/" in p for p in paths), paths)
        self.app.focus = "Travel2"
        self.assertEqual(APP.browse_total(self.app, "v_all"), 1)

    def test_paging_has_no_gaps_or_repeats(self):
        first = APP.browse_rows(self.app, "v_all", 0, 10)
        second = APP.browse_rows(self.app, "v_all", 10, 10)
        self.assertFalse({r["path"] for r in first} & {r["path"] for r in second})

    def test_result_and_label_folders_are_not_gallery_photos(self):
        make_photo(self.root / "NEIRO_Best" / "Camera" / "copy.jpg", 0.5, 999)
        make_photo(self.root / "Liked" / "x.jpg", 0.9, 998)
        make_photo(self.root / "review" / "r.jpg", 0.1, 997)
        before = APP.browse_total(self.app, "v_all")
        scan_quietly(self.app)       # повторный скан не должен «найти» копии
        self.assertEqual(APP.browse_total(self.app, "v_all"), before)
        listed, _ = self.paths()
        self.assertFalse([p for p in listed if "/NEIRO_Best/" in p or "/Liked/" in p
                          or "/review/" in p])
        self.assertEqual(self.app.store.db.execute(
            "SELECT COUNT(*) FROM photos WHERE path LIKE '%/NEIRO_Best/%'").fetchone()[0], 0)

    def test_liked_and_disliked_views_are_scoped_by_folder(self):
        rows = self.app.store.db.execute(
            "SELECT path,size,mtime,feats,dhash,w,h FROM photos ORDER BY path").fetchall()
        for path, size, mtime, blob, hsh, w, h in rows:
            score = 9.0 if "/Travel/" in path else 1.0 if "/Camera/" in path else None
            if score is None:
                continue
            item = {"path": path, "key": APP.file_key(size, mtime, path), "blob": blob,
                    "dhash": int(hsh, 16), "w": w, "h": h, "score": 5.0}
            with silence():
                APP.apply_rating(self.app, item, score, 1, None)
        self.assertEqual(APP.browse_total(self.app, "v_liked"), 14)
        self.assertEqual(APP.browse_total(self.app, "v_disliked"), 6)
        self.app.focus = "Travel/Горы"
        self.assertEqual(APP.browse_total(self.app, "v_liked"), 5)
        self.assertEqual(APP.browse_total(self.app, "v_disliked"), 0)

    def test_hash_index_matches_brute_force_duplicate_search(self):
        rnd = random.Random(5)
        base = [rnd.getrandbits(64) for _ in range(500)]
        index = APP.HashIndex(base)
        for _ in range(5000):
            value = rnd.choice(base)
            for _ in range(rnd.randint(0, 9)):
                value ^= 1 << rnd.randrange(64)
            if rnd.random() < 0.3:
                value = rnd.getrandbits(64)
            self.assertEqual(index.near(value), APP.is_dup(value, base))

    def test_duplicate_search_in_one_batch_gives_the_same_answers(self):
        rnd = random.Random(6)
        base = [rnd.getrandbits(64) for _ in range(400)] + [0, 2 ** 64 - 1] + [rnd.getrandbits(18) for _ in range(300)]
        asked = [rnd.getrandbits(64) for _ in range(500)]
        for _ in range(3000):
            value = rnd.choice(base)
            for _ in range(rnd.randint(0, 9)):
                value ^= 1 << rnd.randrange(64)
            asked.append(value)
        index = APP.HashIndex(base)
        got = index.near_many(asked)
        self.assertEqual(got, [index.near(v) for v in asked])
        self.assertTrue(any(got) and not all(got))
        self.assertEqual((APP.HashIndex().near_many([1, 2]), index.near_many([])), ([False, False], []))


# ───────────────────────────── оценки ──────────────────────────────────────
class RatingSafetyTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "JuicyVault"
        make_gallery(self.root)
        self.app = make_app(Path(self.tmp.name), self.root)
        scan_quietly(self.app)
        self.photo = APP.browse_rows(self.app, "v_all", 0, 1)[0]

    def tearDown(self):
        self.app.store.db.close()
        self.tmp.cleanup()

    def ratings(self):
        return self.app.store.db.execute("SELECT score FROM ratings ORDER BY ts").fetchall()

    def test_rerating_replaces_previous_and_undo_restores_it(self):
        with silence():
            first = APP.apply_rating(self.app, dict(self.photo), 9.0, 1, None)
            again = dict(self.photo)
            second = APP.apply_rating(self.app, again, 2.0, 1, None)
        self.assertEqual(self.ratings(), [(2.0,)])          # не две конфликтующие записи
        APP.undo(self.app, second)
        self.assertEqual(self.ratings(), [(9.0,)])          # прежняя оценка вернулась
        APP.undo(self.app, first)
        self.assertEqual(self.ratings(), [])

    def test_rerating_a_photo_that_has_an_old_format_rating_does_not_duplicate_it(self):
        """В старых базах оценки лежат под ключом «размер:время» — не должно быть двух записей."""
        photo = dict(self.photo)
        stat = Path(photo["path"]).stat()
        with self.app.store.db:
            self.app.store.db.execute(
                "INSERT INTO ratings VALUES(?,?,?,?,?,?,?,?,?,?)",
                (APP.legacy_file_key(stat.st_size, int(stat.st_mtime)),
                 f"{photo['dhash']:016x}", photo["path"], 9.0, photo["blob"],
                 1, 1.0, None, "manual", APP.FEATURE_VERSION))
        with silence():
            record = APP.apply_rating(self.app, photo, 2.0, 2, None)
        self.assertEqual(self.ratings(), [(2.0,)])            # заменена, а не добавлена вторая
        APP.undo(self.app, record)
        self.assertEqual(self.ratings(), [(9.0,)])            # старая оценка вернулась как была

    def test_same_photo_is_never_copied_twice_into_label_folder(self):
        with silence():
            APP.apply_rating(self.app, dict(self.photo), 9.0, 1, None)
            APP.apply_rating(self.app, dict(self.photo), 9.5, 1, None)
        copies = list((self.root / "Liked").glob("*"))
        self.assertEqual(len(copies), 1, copies)

    def test_undo_never_deletes_a_file_it_did_not_create(self):
        liked = self.root / "Liked"
        original = Path(self.photo["path"])
        existing = liked / original.name
        shutil.copyfile(original, existing)                  # такая копия уже была
        with silence():
            record = APP.apply_rating(self.app, dict(self.photo), 9.0, 1, None)
        APP.undo(self.app, record)
        self.assertTrue(existing.is_file())
        self.assertTrue(original.is_file())

    def test_technical_quality_is_separate_from_taste(self):
        model = train_on_gallery(self.app)
        dark = [0.0] * len(APP.NAMES)
        item = {"blob": APP.pack(dark), "w": 100, "h": 100}
        APP.apply_model(model, item)
        raw, _ = model.predict(dark)
        self.assertAlmostEqual(item["score"], APP.clamp(raw), places=6)   # без штрафа качества
        quality, flags = APP.technical_quality(dark, 100, 100)
        self.assertLess(quality, APP.MIN_BEST_QUALITY)
        self.assertIn("смаз", flags)


# ───────────────────────────── NEIRO_Best ──────────────────────────────────
class BestFolderTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "JuicyVault"
        make_gallery(self.root)
        self.app = make_app(Path(self.tmp.name), self.root)
        scan_quietly(self.app)
        self.model = train_on_gallery(self.app)
        self.assertIsNotNone(self.model)

    def tearDown(self):
        self.app.store.db.close()
        self.tmp.cleanup()

    def originals(self):
        return {str(p): hashlib.sha256(p.read_bytes()).hexdigest()
                for p in self.root.rglob("*") if p.is_file()
                and "NEIRO_Best" not in p.parts and p.parent.name not in ("Liked", "Disliked")}

    def best_files(self):
        return [p for p in (self.root / "NEIRO_Best").rglob("*")
                if p.is_file() and p.suffix != ".jsonl"]

    def test_copies_only_originals_stay_untouched(self):
        before = self.originals()
        with silence():
            result = APP.save_best(self.app, "gallery", 10, 0.0)
        self.assertTrue(result["ok"])
        self.assertEqual(result["copied"], len(self.best_files()))
        self.assertGreater(result["copied"], 0)
        self.assertEqual(self.originals(), before)           # ни изменено, ни удалено, ни перенесено

    def test_manifest_records_source_destination_and_score(self):
        with silence():
            result = APP.save_best(self.app, "gallery", 5, 0.0)
        lines = (self.root / "NEIRO_Best" / "manifest.jsonl").read_text(encoding="utf-8").splitlines()
        self.assertEqual(len(lines), result["copied"])
        entry = json.loads(lines[0])
        self.assertTrue(Path(entry["source"]).is_file())
        self.assertTrue(Path(entry["dest"]).is_file())
        self.assertIn("score", entry)

    def test_repeat_save_does_not_make_duplicate_copies(self):
        with silence():
            first = APP.save_best(self.app, "gallery", 6, 0.0)
            second = APP.save_best(self.app, "gallery", 6, 0.0)
        files = self.best_files()
        self.assertEqual(len(files), first["copied"] + second["copied"])
        digests = [hashlib.sha256(p.read_bytes()).hexdigest() for p in files]
        self.assertEqual(len(digests), len(set(digests)))     # одна фотография — одна копия
        self.assertGreaterEqual(second["existing"], first["copied"])

    def test_folder_scope_groups_into_selected_folder_name(self):
        self.app.focus = "Travel"
        with silence():
            result = APP.save_best(self.app, "folder", 50, 0.0)
        self.assertGreater(result["copied"], 0)
        self.assertTrue(all(p.parent == self.root / "NEIRO_Best" / "Travel"
                            for p in self.best_files()))
        sources = [json.loads(x)["source"] for x in
                   (self.root / "NEIRO_Best" / "manifest.jsonl").read_text(encoding="utf-8").splitlines()]
        self.assertTrue(all("/Travel/" in s for s in sources))

    def test_gallery_scope_groups_by_top_level_folder(self):
        with silence():
            APP.save_best(self.app, "gallery", 500, 0.0)
        names = {p.parent.name for p in self.best_files()}
        self.assertTrue(names <= {"Camera", "Travel", "Мои фото", "100%_done", "100X_done"}, names)

    def test_failed_copies_are_reported_and_not_counted_as_saved(self):
        with mock.patch.object(APP, "transfer", side_effect=OSError("диск полон")):
            with silence():
                result = APP.save_best(self.app, "gallery", 5, 0.0)
        self.assertEqual(result["copied"], 0)
        self.assertGreater(len(result["failed"]), 0)
        self.assertEqual(self.app.store.db.execute(
            "SELECT COUNT(*) FROM best_copies").fetchone()[0], 0)
        self.assertEqual(self.best_files(), [])

    def test_threshold_limits_what_is_saved(self):
        with silence():
            strict = APP.save_best(self.app, "gallery", 500, 10.01)
        self.assertEqual(strict["copied"], 0)

    def test_new_ratings_change_next_selection(self):
        """Новые оценки влияют на следующие подборки: после переобучения прогнозы меняются."""
        photos = APP.browse_rows(self.app, "v_all", 0, 200)
        with silence():
            before = {p["path"]: APP.clamp(self.model.predict(APP.unpack(p["blob"]))[0])
                      for p in photos}
            for p in photos[-12:]:                    # внезапно все эти кадры — «минус»
                APP.apply_rating(self.app, dict(p), 0.5, 9, None)
            fresh = APP.train(self.app.store, quick=True, verbose=False)
        after = {p["path"]: APP.clamp(fresh.predict(APP.unpack(p["blob"]))[0]) for p in photos}
        self.assertNotEqual(before, after)


# ───────────────────────────── порог и задачи ──────────────────────────────
class PanelLogicTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "JuicyVault"
        make_gallery(self.root)
        self.app = make_app(Path(self.tmp.name), self.root)
        scan_quietly(self.app)
        self.model = train_on_gallery(self.app)
        self.args = SimpleNamespace(db=str(self.app.db_path), threshold=7.0, workers=2,
                                    liked_from=None, port=0)
        self.panel = APP.Panel(self.app, self.args)
        self.panel.scores = {}
        with silence():
            APP.score_all(self.app, self.model, include_rated=True)
        self.panel.model = self.model
        self.panel.scores = APP.load_scores(self.app.store)

    def tearDown(self):
        self.app.store.db.close()
        self.tmp.cleanup()

    def test_grid_batch_saves_likes_and_weaker_dislikes_and_can_be_undone(self):
        batch = self.panel.grid({"n": 6})
        self.assertGreaterEqual(len(batch["items"]), 6)
        ids = [x["id"] for x in batch["items"]]
        before = self.app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        with silence():
            nxt = self.panel.grid_save({"shown": ids, "liked": ids[:2], "n": 6})
        rows = self.app.store.db.execute(
            "SELECT score, origin FROM ratings ORDER BY ts DESC LIMIT 6").fetchall()
        self.assertEqual(sorted(r[0] for r in rows), [1.0] * 4 + [9.0] * 2)
        self.assertEqual({r[1] for r in rows if r[0] == 1.0}, {"grid"})
        self.assertEqual(self.app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0], before + 6)
        self.assertTrue(set(x["id"] for x in nxt["items"]).isdisjoint(ids))   # пачка не повторяется
        with silence():
            self.panel.grid_undo({"n": 6})
        self.assertEqual(self.app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0], before)

    def test_second_tap_in_the_grid_is_the_middle_grade(self):
        ids = [x["id"] for x in self.panel.grid({"n": 6})["items"]]
        with silence():
            self.panel.grid_save({"shown": ids, "liked": ids[:1], "middle": ids[1:3], "n": 6})
        rows = self.app.store.db.execute("SELECT score,origin FROM ratings ORDER BY ts DESC LIMIT 6").fetchall()
        self.assertEqual(sorted(rows), [(1.0, "grid")] * 3 + [(6.0, "manual")] * 2 + [(9.0, "manual")])

    def test_grid_dislike_has_lower_training_weight_and_files_are_untouched(self):
        batch = self.panel.grid({"n": 6})
        ids = [x["id"] for x in batch["items"]]
        paths = [self.panel.grid_items[i]["path"] for i in ids]
        with silence():
            self.panel.grid_save({"shown": ids, "liked": [], "n": 6})
        self.assertTrue(all(Path(p).is_file() for p in paths))            # оригиналы на месте
        self.assertFalse(any(self.app.disliked.rglob("*") if self.app.disliked.exists() else []))
        grid = self.app.store.db.execute("SELECT COUNT(*) FROM ratings WHERE origin='grid'").fetchone()[0]
        self.assertEqual(grid, 6)

    def test_best_does_not_show_the_same_series_back_to_back(self):
        import numpy as np
        self.panel.best_auto = True
        self.panel.reply("best")
        first = list(self.panel.queue[:6])
        self.assertGreaterEqual(len(first), 4)
        same = np.ones(8, dtype=np.float32) / np.sqrt(8)
        rnd = np.random.default_rng(0)
        try:
            for k, item in enumerate(first):
                if k < 3:
                    APP.EMB_VECS[item["dhash"]] = same          # три почти одинаковых кадра наверху
                else:
                    v = rnd.normal(size=8).astype(np.float32)
                    APP.EMB_VECS[item["dhash"]] = v / np.linalg.norm(v)
            self.panel.queue = []
            self.panel.reply("best")
            top = [i["dhash"] for i in self.panel.queue[:3]]
            self.assertEqual(sum(1 for h in top if h in {first[0]["dhash"], first[1]["dhash"], first[2]["dhash"]}), 1)
            self.assertIn(first[1]["dhash"], [i["dhash"] for i in self.panel.queue])   # не пропали, а отложены
        finally:
            APP.EMB_VECS.clear()

    def test_strict_selection_keeps_only_top_share_and_is_remembered(self):
        self.panel.best_auto = True
        everything = []
        for _ in range(400):
            r = self.panel.reply("best")
            if not r["item"]:
                break
            everything.append(self.panel.queue[0]["score"])
            self.panel.seen_best.add(self.panel.queue[0]["path"])
            self.panel.queue.pop(0)
        self.panel.seen_best.clear()
        self.panel.queue = []
        self.panel.set_best_top({"best_top": 5})
        self.assertEqual(self.panel.best_top, 5)
        self.panel.reply("best")
        self.assertLessEqual(len(self.panel.queue), max(60, len(everything) * 5 // 100 + 1))
        self.assertEqual(APP.Panel(self.app, self.args).best_top, 5)
        self.panel.set_best_top({"best_top": 33})          # недопустимое значение игнорируется
        self.assertEqual(self.panel.best_top, 5)

    def test_threshold_changes_best_results_and_is_persisted(self):
        self.panel.best_auto = False                         # ручной порог
        low = self.panel.reply("best", min_score=0)
        self.assertIsNotNone(low["item"])
        high = self.panel.reply("best", min_score=10)
        self.assertIsNone(high["item"])
        self.assertIn("10.0", high["msg"])                   # сообщение называет порог
        self.assertEqual(self.app.store.get("panel_min_score"), 10.0)
        again = APP.Panel(self.app, self.args)               # «перезапуск»
        self.assertEqual(again.min_score, 10.0)

    def test_auto_best_shows_top_even_when_threshold_is_unreachable(self):
        """Прогнозы сжаты к середине шкалы: «Авто» не должно зависеть от порога 7–10."""
        self.assertTrue(self.panel.best_auto)
        reply = self.panel.reply("best", min_score=10)
        self.assertIsNotNone(reply["item"])
        scores = [i["score"] for i in self.panel.queue]
        self.assertEqual(scores, sorted(scores, reverse=True))   # лучшие первыми

    def test_auto_switch_persists_and_manual_mode_explains_the_maximum(self):
        self.panel.set_best_auto({"best_auto": False})
        self.assertFalse(APP.Panel(self.app, self.args).best_auto)
        reply = self.panel.reply("best", min_score=10)
        self.assertIsNone(reply["item"])
        self.assertIn("максимум", reply["msg"])
        self.assertIn("Авто", reply["msg"])

    def test_save_best_in_auto_mode_ignores_the_threshold(self):
        self.panel.min_score = 9.5
        with mock.patch.object(APP.subprocess, "Popen") as popen:
            self.panel.act({"mode": "best", "act": "save-best", "count": 5})
        command = popen.call_args[0][0]
        self.assertEqual(command[len(command) - 1 - command[::-1].index("--threshold") + 1], "0")

    def test_background_jobs_use_the_slider_threshold_not_the_cli_default(self):
        self.panel.min_score = 8.5
        with mock.patch.object(APP.subprocess, "Popen") as popen:
            self.panel.start("save-best", ("--scope", "gallery", "--count", "5"))
        command = popen.call_args[0][0]
        self.assertEqual(command[command.index("--threshold") + 1], "8.5")
        self.assertIn("--scope", command)

    def test_folder_selection_really_changes_the_source(self):
        self.panel.folder({"mode": "v_all", "name": "Travel/Море"})
        reply = self.panel.reply("v_all")
        self.assertEqual(reply["source"]["label"], "Travel/Море")
        self.assertEqual(reply["source"]["count"], 5)
        self.assertIn("/Travel/Море/", self.panel.queue[0]["path"])
        self.panel.folder({"mode": "v_all", "name": ""})
        self.assertEqual(self.panel.reply("v_all")["source"]["count"], 30)

    def test_folder_selection_rejects_paths_outside_the_source(self):
        for bad in ("..", "../etc", "/etc", "Travel/../..", "нет такой"):
            reply = self.panel.folder({"mode": "v_all", "name": bad})
            self.assertEqual(self.app.focus, "")
            self.assertIn("нет", reply["msg"].lower())

    def test_folder_lists_show_label_and_service_folders_only_for_training(self):
        make_photo(self.root / "Liked" / "a.jpg", 0.9, 901)
        make_photo(self.root / "Disliked" / "b.jpg", 0.1, 902)
        make_photo(self.root / "_CURATED_BEST" / "c.jpg", 0.8, 903)
        make_photo(self.root / "Travel" / "_old" / "d.jpg", 0.7, 904)
        panel = APP.Panel(self.app, self.args)
        reply = panel.reply("v_all")
        for name in ("Liked", "Disliked", "_CURATED_BEST", "Travel/_old"):
            self.assertIn(name, reply["folders"])                # для обучения видны
            self.assertNotIn(name, reply["focus_folders"])       # для просмотра — нет
        self.assertIn("Travel/Море", reply["focus_folders"])
        self.assertEqual(reply["folder_counts"]["_CURATED_BEST"], 1)
        # служебные фото не попадают в счётчик родителя
        self.assertEqual(dict(panel.folder_rows)["Travel"], 14)
        # такую папку теперь можно выбрать: это просмотр прямо с диска, оценки сохраняются
        panel.folder({"mode": "v_all", "name": "Travel/Море"})
        chosen = panel.folder({"mode": "teach", "name": "Liked"})
        self.assertEqual(self.app.focus, "Liked")
        self.assertEqual(chosen["mode"], "v_all")          # «Оценивать» для неё заменяется просмотром
        on_disk = len([p for p in (self.root / "Liked").rglob("*") if p.suffix.lower() in APP.EXTENSIONS])
        self.assertEqual(chosen["source"]["count"], on_disk)   # считается прямо с диска
        self.assertIsNotNone(chosen["item"])
        self.assertTrue(Path(panel.items[chosen["item"]["id"]]["path"]).is_file())

    def test_best_mode_never_repeats_rated_or_skipped_photos_even_after_restart(self):
        seen, rated_now = [], []
        for round_number in range(6):
            reply = self.panel.reply("best", min_score=0)
            if not reply["item"]:
                break
            top = self.panel.queue[0]
            seen.append(top["path"])
            # чередуем: оценка, пропуск
            score = "9" if round_number % 2 == 0 else "skip"
            if score == "9":
                rated_now.append(top["path"])
            self.panel.rate({"mode": "best", "id": reply["item"]["id"], "score": score})
        self.assertGreaterEqual(len(seen), 4)
        self.assertEqual(len(seen), len(set(seen)))
        restarted = APP.Panel(self.app, self.args)              # перезапуск панели
        restarted.model = self.model
        restarted.scores = APP.load_scores(self.app.store)
        restarted.reply("best", min_score=0)
        shown = {item["path"] for item in restarted.queue}
        # Оценённые не возвращаются никогда; пропущенные — только когда круг пройден.
        self.assertFalse(shown & set(rated_now))

    def test_stale_or_double_click_saves_one_rating(self):
        reply = self.panel.reply("v_all")
        item_id = reply["item"]["id"]
        self.panel.rate({"mode": "v_all", "id": item_id, "score": "9"})
        before = self.app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        again = self.panel.rate({"mode": "v_all", "id": item_id, "score": "9"})
        after = self.app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        self.assertEqual(before, after)
        self.assertIn("уже обработано", again["msg"])

    def test_browse_back_and_forward_and_undo_keep_position(self):
        first = self.panel.reply("v_all")["item"]["text"]
        self.panel.nav({"mode": "v_all", "dir": 1})
        self.panel.nav({"mode": "v_all", "dir": -1})
        self.assertEqual(self.panel.reply("v_all")["item"]["text"], first)
        item = self.panel.reply("v_all")["item"]
        self.panel.rate({"mode": "v_all", "id": item["id"], "score": "6"})
        self.assertEqual(self.panel.browse_pos, 1)
        self.panel.undo({"mode": "v_all"})
        self.assertEqual(self.panel.browse_pos, 0)

    def test_missing_files_are_skipped_without_breaking_the_view(self):
        paths = [r["path"] for r in APP.browse_rows(self.app, "v_all", 0, 3)]
        for p in paths[:2]:
            Path(p).unlink()                                  # файл пропал
        reply = self.panel.reply("v_all")
        self.assertIsNotNone(reply["item"])
        self.assertTrue(Path(self.panel.queue[0]["path"]).is_file())
        # запись о пропавшем файле из базы НЕ удалена
        self.assertEqual(self.app.store.db.execute(
            "SELECT COUNT(*) FROM photos WHERE path IN (?,?)", paths[:2]).fetchone()[0], 2)

    def test_training_status_counts_and_retrain_hint(self):
        info = self.panel.reply("v_all")["train"]
        self.assertGreater(info["pos"], 0)
        self.assertGreater(info["neg"], 0)
        self.assertIn("ts", info)
        item = self.panel.reply("v_all")["item"]
        self.panel.rate({"mode": "v_all", "id": item["id"], "score": "9"})
        # оценка новее модели -> панель подсказывает переобучить
        self.assertGreaterEqual(self.panel.reply("v_all")["train"]["new_since"], 1)

    def test_best_mode_does_not_restart_score_job_in_a_loop(self):
        self.panel.scores = {}                                # прогнозов нет
        with mock.patch.object(APP, "BEST_ONTHEFLY", 0), mock.patch.object(APP.subprocess, "Popen") as popen:
            popen.return_value.poll.return_value = 0          # задача мгновенно «кончилась»
            for _ in range(4):
                self.panel.pending = False
                self.panel.queue = []
                self.panel.reply("best", min_score=0)
        self.assertEqual(popen.call_count, 1)


# ───────────────────────────── надёжность ──────────────────────────────────
class UsabilityFixTests(unittest.TestCase):
    """Повторы фото, выбор папки после «лайков», вложенные папки, показ битых файлов."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "JuicyVault"
        make_gallery(self.root)
        self.app = make_app(Path(self.tmp.name), self.root)
        scan_quietly(self.app)
        self.model = train_on_gallery(self.app)
        self.args = SimpleNamespace(db=str(self.app.db_path), threshold=7.0, workers=2,
                                    liked_from=None, port=0)
        self.panel = APP.Panel(self.app, self.args)
        with silence():
            APP.score_all(self.app, self.model, include_rated=True)
        self.panel.model = self.model
        self.panel.scores = APP.load_scores(self.app.store)

    def tearDown(self):
        self.app.store.db.close()
        self.tmp.cleanup()

    def test_shown_photos_do_not_come_back_within_a_round_and_after_restart(self):
        seen = []
        for _ in range(12):
            reply = self.panel.reply("teach")
            if not reply["item"]:
                break
            seen.append(self.panel.queue[0]["path"])
            reply = self.panel.nav({"mode": "teach", "dir": 1})  # «Дальше» = пропуск
            if "новый круг" in reply["msg"]:
                break
        self.assertGreaterEqual(len(seen), 4)
        self.assertEqual(len(seen), len(set(seen)))

    def test_restart_in_the_middle_of_a_round_does_not_repeat_shown_photos(self):
        seen = []
        for _ in range(3):
            self.panel.reply("teach")
            seen.append(self.panel.queue[0]["path"])
            self.panel.nav({"mode": "teach", "dir": 1})
        restarted = APP.Panel(self.app, self.args)
        restarted.model = self.model
        restarted.reply("teach")
        self.assertFalse({i["path"] for i in restarted.queue} & set(seen))

    def test_when_everything_was_shown_nothing_repeats_without_a_request(self):
        """Раньше тут молча начинался «новый круг» и фото возвращались."""
        total = self.app.store.db.execute("SELECT COUNT(*) FROM photos").fetchone()[0]
        reply, shown = self.panel.reply("teach"), []
        for _ in range(total + 5):
            if not reply["item"]:
                break
            shown.append(self.panel.items[reply["item"]["id"]]["path"])
            reply = self.panel.nav({"mode": "teach", "dir": 1})
        self.assertEqual(len(shown), len(set(shown)))
        self.assertIn("повторов не будет", reply["msg"])

    def test_choosing_a_folder_after_liked_search_leaves_liked_mode(self):
        self.panel.reply("liked")
        self.panel.folder({"mode": "liked", "name": "Travel/Море"})
        self.assertEqual(self.app.focus, "Travel/Море")
        self.assertNotEqual(self.panel.mode, "liked")

    def test_nested_folders_inside_liked_are_listed_for_training(self):
        before = dict(APP.Panel(self.app, self.args).folder_rows).get("Liked", 0)
        make_photo(self.root / "Liked" / "sub" / "deep" / "a.jpg", 0.9, 951)
        make_photo(self.root / "Liked" / "top.jpg", 0.9, 952)
        counts = dict(APP.Panel(self.app, self.args).folder_rows)
        self.assertEqual(counts["Liked"], before + 2)
        self.assertEqual(counts["Liked/sub"], 1)
        self.assertEqual(counts["Liked/sub/deep"], 1)

    def test_recent_image_ids_stay_valid_for_late_image_requests(self):
        ids = []
        for _ in range(3):
            ids.append(self.panel.reply("teach")["item"]["id"])
            self.panel.nav({"mode": "teach", "dir": 1})
        self.assertTrue(all(i in self.panel.items for i in ids))

    def test_truncated_and_transparent_images_still_display(self):
        good = (self.root / "Camera" / "фото 00.jpg").read_bytes()
        cut = self.root / "Camera" / "cut.jpg"
        cut.write_bytes(good[: len(good) * 2 // 3])
        self.assertGreater(len(APP.jpeg(cut, 400)), 500)
        rgba = self.root / "Camera" / "alpha.png"
        Image.new("RGBA", (50, 50), (255, 0, 0, 0)).save(rgba)
        self.assertGreater(len(APP.jpeg(rgba, 400)), 100)

    def test_folder_made_by_the_harvester_appears_after_rescan_and_can_be_browsed(self):
        for i in range(3):
            make_photo(self.root / "Harvest" / "site.example" / f"s_{i}.jpg", 0.5, 970 + i)
        self.panel._refresh_folders()                 # то же, что делает кнопка «Найти новые»
        reply = self.panel.reply("v_all")
        self.assertIn("Harvest/site.example", reply["focus_folders"])
        scan_quietly(self.app)
        self.panel.folder({"mode": "v_all", "name": "Harvest/site.example"})
        self.assertEqual(self.app.focus, "Harvest/site.example")
        self.assertTrue(self.panel.reply("v_all")["item"])

    def test_autopilot_queues_scan_import_and_train(self):
        started = []
        with mock.patch.object(self.panel, "start",
                               side_effect=lambda act, extra=(), **_hand: started.append(act) or ""):
            self.panel.act({"mode": "teach", "act": "autopilot"})
        self.assertEqual(started, ["scan"])
        self.assertEqual([w[0] for w in self.panel.waiting], ["import", "train"])


class MissingFilesTests(unittest.TestCase):
    """«Не все файлы видно»: форматы, битые файлы, служебные папки объясняются."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "JuicyVault"
        make_gallery(self.root)
        make_photo(self.root / "Formats" / "a.jfif", 0.2, 901, ".jfif") if False else None
        for name, fmt in (("a.jfif", "JPEG"), ("b.tif", "TIFF"), ("c.tiff", "TIFF"), ("d.jpe", "JPEG")):
            folder = self.root / "Formats"
            folder.mkdir(parents=True, exist_ok=True)
            Image.new("RGB", (120, 90), (200, 80, 40)).save(folder / name, fmt)
        (self.root / "Formats" / "broken.jpg").write_bytes(b"not a jpeg at all")
        service = self.root / "_CURATED_BEST"
        service.mkdir()
        Image.new("RGB", (100, 80), (10, 120, 10)).save(service / "x.jpg")
        self.app = make_app(Path(self.tmp.name), self.root)
        scan_quietly(self.app)
        self.args = SimpleNamespace(db=str(self.app.db_path), threshold=7.0, workers=2,
                                    liked_from=None, port=0)
        self.panel = APP.Panel(self.app, self.args)

    def tearDown(self):
        self.app.store.db.close()
        self.tmp.cleanup()

    def test_more_photo_formats_are_indexed(self):
        names = {Path(r[0]).name for r in self.app.store.db.execute(
            "SELECT path FROM photos WHERE feats IS NOT NULL")}
        self.assertTrue({"a.jfif", "b.tif", "c.tiff", "d.jpe"} <= names, names)

    def test_broken_files_are_counted_listed_and_shown(self):
        self.panel.folder({"mode": "v_all", "name": "Formats"})
        source = self.panel.reply("v_all")["source"]
        self.assertEqual(source["broken"], 1)
        self.assertEqual(source["count"], 4)
        listing = (self.app.db_path.parent / "broken_files.txt").read_text(encoding="utf-8")
        self.assertIn("broken.jpg", listing)

    def test_service_folders_are_listed_for_the_picker_but_not_as_gallery(self):
        reply = self.panel.reply("v_all")
        special = {name for name, _count in reply["special_folders"]}
        self.assertIn("_CURATED_BEST", special)
        self.assertNotIn("_CURATED_BEST", reply["focus_folders"])
        self.assertTrue(all(APP.is_special_folder(n) for n in special))

    def test_service_folders_are_reported_not_silently_hidden(self):
        source = self.panel.reply("v_all")["source"]
        self.assertEqual(source["service"].get("_CURATED_BEST"), 1)

    def test_fold_assignment_does_not_depend_on_rating_order(self):
        hashes = [(i * 0x9E3779B97F4A7C15) & (2 ** 64 - 1) for i in range(1, 60)]
        samples = [([0.0], 5.0, 1.0, h) for h in hashes]
        a = dict(zip(hashes, APP.make_folds(samples, 5)))
        b = dict(zip(hashes[::-1], APP.make_folds(samples[::-1], 5)))
        same = sum(a[h] == b[h] for h in hashes)
        self.assertGreater(same, len(hashes) * 0.9)     # дубли-серии могут чуть сдвинуть


class TrainingSetTests(unittest.TestCase):
    """Обучение не должно «забывать» старые оценки при большой базе."""

    def make_store(self, count):
        db = sqlite3.connect(":memory:")
        db.execute("CREATE TABLE ratings(feats BLOB, score REAL, session INT, dhash TEXT, "
                   "origin TEXT, ver INT, ts REAL)")
        blob = APP.pack([0.5] * len(APP.NAMES))
        rnd = random.Random(3)
        db.executemany("INSERT INTO ratings VALUES(?,?,?,?,?,?,?)", [
            (blob, float(i % 10), 1 + i // 500, f"{rnd.getrandbits(64):016x}",
             "import" if i < 1400 else "panel", APP.FEATURE_VERSION, float(i))
            for i in range(count)])
        return SimpleNamespace(db=db)

    def test_full_training_sees_far_more_than_the_old_2500_cap(self):
        store = self.make_store(4858)
        self.assertEqual(len(APP.load_samples(store)), 4858)

    def test_quick_training_is_capped_but_spread_over_all_ratings(self):
        store = self.make_store(4858)
        quick = APP.load_samples(store, quick=True)
        self.assertLessEqual(len(quick), APP.MAX_TRAIN_QUICK * 1.1)
        self.assertGreater(len(quick), APP.MAX_TRAIN_QUICK * 0.8)

    def test_quick_selection_is_stable_for_the_same_ratings(self):
        store = self.make_store(4000)
        first = sorted(s[3] for s in APP.load_samples(store, quick=True))
        again = sorted(s[3] for s in APP.load_samples(store, quick=True))
        self.assertEqual(first, again)


class ServiceFolderViewTests(unittest.TestCase):
    """Служебные/«Liked»/«_…» папки можно открыть, листать и оценивать фото из них."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "JuicyVault"
        make_gallery(self.root)
        for index in range(5):
            make_photo(self.root / "_CURATED_BEST" / "Sub" / f"p{index}.jpg", index / 5, 700 + index)
        self.app = make_app(Path(self.tmp.name), self.root)
        scan_quietly(self.app)
        args = SimpleNamespace(db=str(self.app.db_path), threshold=7.0, workers=2,
                               liked_from=None, port=0)
        self.panel = APP.Panel(self.app, args)

    def tearDown(self):
        self.app.store.db.close()
        self.tmp.cleanup()

    def test_service_folder_can_be_opened_browsed_and_rated(self):
        reply = self.panel.folder({"mode": "teach", "name": "_CURATED_BEST"})
        self.assertEqual(reply["source"]["count"], 5)
        self.assertEqual(reply["mode"], "v_all")
        first = self.panel.items[reply["item"]["id"]]["path"]
        nxt = self.panel.nav({"mode": "v_all", "dir": 1})
        self.assertNotEqual(self.panel.items[nxt["item"]["id"]]["path"], first)
        with silence():
            rated = self.panel.rate({"mode": "v_all", "id": nxt["item"]["id"], "score": "9"})
        count = self.app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        self.assertGreaterEqual(count, 1)

    def test_service_photos_never_leak_into_the_main_gallery(self):
        self.panel.folder({"mode": "v_all", "name": "_CURATED_BEST"})
        self.panel.folder({"mode": "v_all", "name": ""})
        paths = [r[0] for r in self.app.store.db.execute("SELECT path FROM photos")]
        self.assertFalse(any("_CURATED_BEST" in p for p in paths))
        self.assertFalse(any("_CURATED_BEST" in i["path"] for i in APP.all_photo_items(self.app)))

    def test_originals_in_service_folder_are_not_modified(self):
        files = sorted((self.root / "_CURATED_BEST").rglob("*.jpg"))
        before = {p: hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
        self.panel.folder({"mode": "v_all", "name": "_CURATED_BEST"})
        for _ in range(3):
            self.panel.nav({"mode": "v_all", "dir": 1})
        after = {p: hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
        self.assertEqual(before, after)


class ReportTests(unittest.TestCase):
    """«📊 Открыть графики»: свежий отчёт с графиками и лучшими находками."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "JuicyVault"
        make_gallery(self.root)
        self.app = make_app(Path(self.tmp.name), self.root)
        scan_quietly(self.app)
        self.model = train_on_gallery(self.app)

    def tearDown(self):
        self.app.store.db.close()
        self.tmp.cleanup()

    def build(self):
        with silence():
            APP.score_all(self.app, self.model)            # кэш прогнозов, как после «scores»
            APP.report(self.app, open_it=False, web=True)
        return (self.app.home / "report.html").read_text(encoding="utf-8")

    def test_report_has_all_sections_and_real_best_photos(self):
        page = self.build()
        for title in ("Оценок по дням", "История качества ранжирования", "Лучшие находки",
                      "Ваши оценки", "Прогноз по неоценённым"):
            self.assertIn(title, page)
        self.assertGreaterEqual(page.count("<figure>"), 1)
        self.assertIn("data:image/jpeg;base64,", page)
        self.assertNotIn("NaN", page)
        self.assertNotIn("inf%", page)

    def test_best_finds_exclude_rated_photos_and_are_sorted(self):
        items = list(APP.score_all(self.app, self.model, "t", cached_only=False))
        with silence():
            cards = APP.best_cards(self.app, items, 24)
        shown = [float(c.split("прогноз ")[1].split(" ")[0]) for c in cards]
        self.assertEqual(shown, sorted(shown, reverse=True))
        self.assertTrue(cards)

    def test_web_report_ignores_photos_without_a_cached_forecast(self):
        with silence():
            APP.report(self.app, open_it=False, web=True)  # кэша прогнозов нет
        page = (self.app.home / "report.html").read_text(encoding="utf-8")
        self.assertEqual(page.count("<figure>"), 0)
        self.assertIn("Пока нечего показать", page)


class CoachTests(unittest.TestCase):
    """Пошаговый «Тренер»: подсказка зависит от состояния и считает цикл."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "JuicyVault"
        make_gallery(self.root)
        self.app = make_app(Path(self.tmp.name), self.root)
        scan_quietly(self.app)
        self.args = SimpleNamespace(db=str(self.app.db_path), threshold=7.0, workers=2,
                                    liked_from=None, port=0)

    def tearDown(self):
        self.app.store.db.close()
        self.tmp.cleanup()

    def test_steps_follow_the_state(self):
        panel = APP.Panel(self.app, self.args)
        self.assertEqual(panel.coach({"total": 3, "pos": 1, "neg": 2})["step"], 1)
        train_on_gallery(self.app)
        panel = APP.Panel(self.app, self.args)
        info = {"total": 40, "pos": 12, "neg": 12}
        panel.model = None
        self.assertEqual(panel.coach(info)["step"], 2)
        panel.model = APP.load_model(self.app.store)
        self.assertEqual(panel.coach(info)["step"], 3)
        panel.app.store.put("coach", {"ts": panel._last_full_ts(), "teach": APP.COACH_TEACH, "best": 0})
        self.assertEqual(panel.coach(info)["step"], 4)
        panel.app.store.put("coach", {"ts": panel._last_full_ts(), "teach": APP.COACH_TEACH,
                                      "best": APP.COACH_BEST})
        self.assertEqual(panel.coach(info)["step"], 5)

    def test_counters_reset_after_a_full_training(self):
        panel = APP.Panel(self.app, self.args)
        panel.coach_bump("teach")
        panel.coach_bump("best")
        panel.coach_bump("v_all")                       # просмотр цикл не двигает
        self.assertEqual(panel.coach_counts()["teach"], 1)
        self.assertEqual(panel.coach_counts()["best"], 1)
        self.app.store.put("train_history", [{"ts": 12345, "n": 10, "acc": .8, "pairs": .7, "quick": False}])
        self.assertEqual(panel.coach_counts()["teach"], 0)

    def test_reply_contains_the_coach(self):
        panel = APP.Panel(self.app, self.args)
        with silence():
            reply = panel.reply("teach")
        self.assertIn("title", reply["coach"])


class ImportBatchTests(unittest.TestCase):
    """Папка «топ-фото» добавляется порциями и не заглушает остальные оценки."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "JuicyVault"
        make_gallery(self.root)
        self.top = self.root / "Мои топы"
        for i in range(12):
            make_photo(self.top / f"top{i:02d}.jpg", 0.9 if i % 2 else 0.1, 700 + i)
        self.app = make_app(Path(self.tmp.name), self.root)
        scan_quietly(self.app)

    def tearDown(self):
        self.app.store.db.close()
        self.tmp.cleanup()

    def count(self):
        return self.app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]

    def test_import_takes_a_limited_batch_then_the_next_one(self):
        before = self.count()
        with silence():
            first = APP.import_folders(self.app, ((self.top, 9.0),), limit=5)
        self.assertEqual(first, {"added": 5, "left": 7})
        self.assertEqual(self.count(), before + 5)
        with silence():
            second = APP.import_folders(self.app, ((self.top, 9.0),), limit=5)
        self.assertEqual(second["added"], 5)
        self.assertEqual(second["left"], 2)
        with silence():
            third = APP.import_folders(self.app, ((self.top, 9.0),), limit=5)
        self.assertEqual(third, {"added": 2, "left": 0})
        self.assertEqual(self.count(), before + 12)

    def test_import_without_limit_keeps_the_old_behaviour(self):
        with silence():
            result = APP.import_folders(self.app, ((self.top, 9.0),))
        self.assertEqual(result["added"], 12)

    def test_originals_untouched_by_import(self):
        shas = {p: hashlib.sha256(p.read_bytes()).hexdigest() for p in self.top.iterdir()}
        with silence():
            APP.import_folders(self.app, ((self.top, 9.0),), limit=4)
        self.assertEqual(shas, {p: hashlib.sha256(p.read_bytes()).hexdigest()
                                for p in self.top.iterdir()})


try:
    import numpy as _np
except ImportError:                      # на машине без numpy эти проверки пропускаются
    _np = None


@unittest.skipIf(_np is None, "нужен numpy")
class VisionSeriesCheckTests(unittest.TestCase):
    """Проверка визуальной модели по целым сериям: серии не делятся между обучением и проверкой."""

    def unit(self, rng, v):
        return v / _np.linalg.norm(v)

    def balanced_series(self):
        rng = _np.random.default_rng(2)
        rows, h = [], 0
        for _ in range(60):
            center = self.unit(rng, rng.normal(size=512))
            for y in [1] * 5 + [0] * 5:             # в каждой серии поровну: серия сама ничего не говорит
                h += 1
                rows.append((self.unit(rng, center + 0.05 * rng.normal(size=512)).astype(_np.float32),
                             y, 1.0, h * 7919))
        return rows

    def test_split_series_look_worse_than_chance_but_grouped_check_is_honest(self):
        rows = self.balanced_series()
        grouped = APP._vision_cv(rows)
        folds = APP.make_folds(rows, 5)
        plain = []
        for f in range(5):
            test = [r for r, g in zip(rows, folds) if g == f]
            train = [r for r, g in zip(rows, folds) if g != f]
            w, b = APP._fit_vision_linear(train, seed=23 + f)
            plain.append(APP._vision_metrics(test, w, b)["pairwise"])
        self.assertLess(sum(plain) / 5, 0.45)               # обычная проверка «анти-учится»
        self.assertTrue(0.40 <= grouped["pairwise"] <= 0.60, grouped["pairwise"])   # честно: нет сигнала
        self.assertTrue(grouped["grouped"])

    def test_real_signal_is_found_across_series(self):
        rng = _np.random.default_rng(3)
        sig = self.unit(rng, rng.normal(size=512))
        rows, h = [], 0
        for _ in range(60):
            center = self.unit(rng, rng.normal(size=512))
            for y in [1] * 5 + [0] * 5:
                h += 1
                v = center + 0.05 * rng.normal(size=512) + (0.06 if y else -0.06) * sig
                rows.append((self.unit(rng, v).astype(_np.float32), y, 1.0, h * 7919))
        self.assertGreater(APP._vision_cv(rows)["pairwise"], 0.75)

    def test_groups_keep_whole_series_together(self):
        rows = self.balanced_series()
        groups = APP._vision_groups([r[0] for r in rows])
        series = _np.repeat(_np.arange(60), 10)
        split = sum(len(set(groups[series == c])) > 1 for c in range(60))
        self.assertLessEqual(split, 5)


class ReportBestPhotosTests(unittest.TestCase):
    """Отчёт: лучшие находки кликабельны, с процентилем, без секретного токена в файле."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "JuicyVault"
        make_gallery(self.root)
        self.app = make_app(Path(self.tmp.name), self.root)
        scan_quietly(self.app)
        train_on_gallery(self.app)

    def tearDown(self):
        self.app.store.db.close()
        self.tmp.cleanup()

    def build(self, web):
        with silence():
            APP.report(self.app, open_it=False)                # считает и кэширует прогнозы
            if web:
                APP.report(self.app, open_it=False, web=True)
        return (self.app.home / "report.html").read_text(encoding="utf-8")

    def test_cards_have_rank_and_percentile(self):
        page = self.build(False)
        self.assertIn("лучше, чем", page)
        self.assertIn("№1", page)
        self.assertNotIn("/pic?", page)                         # из файла ссылки на панель не работают

    def test_web_cards_are_links_and_the_real_token_is_not_written_to_disk(self):
        self.app.store.put("token", "SECRET-TOKEN-123")
        page = self.build(True)
        self.assertIn('href="/pic?t=__TOKEN__&p=', page)
        self.assertIn('target="_blank"', page)
        self.assertNotIn("SECRET-TOKEN-123", page)

    def test_full_photo_route_only_serves_indexed_files(self):
        source = APP_FILE.read_text(encoding="utf-8")
        start = source.index('elif route == "/pic":')
        block = source[start:start + 900]
        self.assertIn("SELECT 1 FROM photos WHERE path=?", block)
        self.assertIn("is_file()", block)
        self.assertIn('replace(b"__TOKEN__", token.encode())', source)


class BestAfterQuickTrainTests(unittest.TestCase):
    """«Лучшие» не пустеют после быстрого дообучения: оно считает прогнозы только неоценённых фото."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "JuicyVault"
        make_gallery(self.root)
        self.app = make_app(Path(self.tmp.name), self.root)
        scan_quietly(self.app)
        train_on_gallery(self.app)
        self.args = SimpleNamespace(db=str(self.app.db_path), threshold=0.0, workers=2,
                                    liked_from=None, port=0)

    def tearDown(self):
        self.app.store.db.close()
        self.tmp.cleanup()

    def test_best_shows_photos_without_waiting_for_a_scores_job(self):
        model = APP.load_model(self.app.store)
        self.app.focus = ""
        with silence():
            APP.score_all(self.app, model, "t", include_rated=False)     # как делает train-quick
        panel = APP.Panel(self.app, self.args)
        started = []
        panel.start = lambda act, extra=(): started.append(act) or ""
        panel.busy = lambda: False
        panel.scores = APP.load_scores(self.app.store)
        reply = panel.reply("best", min_score=0)
        self.assertIsNotNone(reply["item"], reply.get("msg"))
        self.assertNotIn("scores", started)

    def test_a_few_missing_forecasts_are_computed_on_the_fly(self):
        model = APP.load_model(self.app.store)
        self.app.focus = ""
        with silence():
            APP.score_all(self.app, model, "t", include_rated=False)
        panel = APP.Panel(self.app, self.args)
        panel.start = lambda act, extra=(): ""
        panel.busy = lambda: False
        panel.scores = dict(list(APP.load_scores(self.app.store).items())[3:])   # у трёх фото прогноза нет
        reply = panel.reply("best", min_score=0)
        self.assertIsNotNone(reply["item"])
        self.assertFalse(panel.scores_incomplete)


class ModelHealthTests(unittest.TestCase):
    """«Что с моделью»: честная проверка по прогнозам, сделанным до оценки."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.store = APP.Store(Path(self.tmp.name) / "h.db")
        self.app = SimpleNamespace(store=self.store)

    def tearDown(self):
        self.store.db.close()
        self.tmp.cleanup()

    def fill(self, count, quality, start=0, likes_every=4):
        """quality 0 = прогноз случайный, 1 = прогноз точный."""
        import random
        rnd = random.Random(start + 5)
        with self.store.db:
            for i in range(start, start + count):
                like = i % likes_every == 0
                pred = (quality * (8.0 if like else 2.0) + (1 - quality) * rnd.uniform(0, 10)
                        + rnd.uniform(-0.5, 0.5))
                self.store.db.execute(
                    "INSERT INTO ratings VALUES(?,?,?,?,?,?,?,?,?,?)",
                    (f"k{i}", f"{rnd.getrandbits(64):016x}", f"/x/{i}.jpg", 9.0 if like else 1.0,
                     APP.pack([0.0] * len(APP.NAMES)), 1, 1000.0 + i, pred, "manual", APP.FEATURE_VERSION))

    def test_no_predictions_means_no_honest_check_yet(self):
        report = APP.model_health(self.app)
        self.assertIsNone(report["auc"])
        self.assertIn("пока невозможна", report["text"])

    def test_growth_is_detected_and_errors_are_counted(self):
        self.fill(150, 0.0)                    # раньше: модель угадывала случайно
        self.fill(150, 0.8, start=150)         # теперь: заметно лучше
        report = APP.model_health(self.app)
        self.assertGreater(report["auc"], report["prev"] + 0.2)
        self.assertEqual(report["trend"], "up")
        self.assertIn("растёт ↑", report["text"])
        self.assertIn("Ошибки: завысила", report["text"])
        self.assertIn("выигрыш ×", report["text"])

    def test_flat_model_gets_the_ceiling_advice_and_few_likes_warning(self):
        self.fill(150, 0.0)
        self.fill(150, 0.0, start=150)
        report = APP.model_health(self.app)
        self.assertEqual(report["trend"], "flat")
        self.assertIn("Рост замедлился", report["text"])
        self.assertIn("«Обучение»", report["text"])
        self.assertIn("Мало ваших лайков", report["text"])      # лайков вручную меньше 300

    def test_constant_predictions_are_not_scored(self):
        with self.store.db:
            for i in range(60):
                self.store.db.execute(
                    "INSERT INTO ratings VALUES(?,?,?,?,?,?,?,?,?,?)",
                    (f"c{i}", f"{i + 1:016x}", f"/c/{i}.jpg", 9.0 if i % 2 else 1.0,
                     APP.pack([0.0] * len(APP.NAMES)), 1, float(i), 5.0, "manual", APP.FEATURE_VERSION))
        self.assertIsNone(APP.model_health(self.app)["auc"])    # старая ошибка «все 5.0» не даёт ложных цифр

    def test_panel_reply_carries_the_health_box_and_js_is_valid(self):
        source = APP_FILE.read_text(encoding="utf-8")
        self.assertIn('"health": self.health_info()', source)
        self.assertIn('id="health_box"', source)


class AutoTrainSchedulerTests(unittest.TestCase):
    """Автодообучение: по числу новых оценок, по одному, с догоном очереди."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "JuicyVault"
        make_gallery(self.root)
        self.app = make_app(Path(self.tmp.name), self.root)
        scan_quietly(self.app)
        train_on_gallery(self.app)
        args = SimpleNamespace(db=str(self.app.db_path), threshold=7.0, workers=2,
                               liked_from=None, port=0)
        self.panel = APP.Panel(self.app, args)
        self.started = []
        self.panel.start = lambda act, extra=(): self.started.append(act) or ""
        self.panel.busy = lambda: False

    def tearDown(self):
        self.app.store.db.close()
        self.tmp.cleanup()

    def bump(self, n):
        """Имитируем n новых оценок: сдвигаем «штамп модели» в прошлое."""
        count = self.app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        self.panel.model.d["stamp"] = 0           # все оценки новее модели
        self.app.store.put("autotrain_n", max(0, count - n))

    def test_gap_grows_with_the_amount_of_data(self):
        self.assertEqual([APP.retrain_gap(n) for n in (10, 99, 100, 299, 300, 799, 800, 5000)],
                         [10, 10, 20, 20, 30, 30, APP.RETRAIN_EVERY, APP.RETRAIN_EVERY])

    def test_waits_until_enough_new_ratings(self):
        total = self.app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        self.app.store.put("autotrain_n", total)           # только что обучали
        self.assertFalse(self.panel.autotrain())
        self.assertEqual(self.started, [])

    def test_starts_quick_training_when_enough_new_ratings(self):
        total = self.app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        self.bump(APP.retrain_gap(total))
        self.assertTrue(self.panel.autotrain())
        self.assertEqual(self.started, ["train-quick"])

    def test_not_while_busy_or_queued_and_never_two_at_once(self):
        total = self.app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        self.bump(APP.retrain_gap(total))
        self.panel.busy = lambda: True
        self.assertFalse(self.panel.autotrain())
        self.panel.busy = lambda: False
        self.panel.waiting.append(("self", ()))
        self.assertFalse(self.panel.autotrain())
        self.assertEqual(self.started, [])

    def test_failed_training_does_not_restart_in_a_loop(self):
        total = self.app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        self.panel.model.d["stamp"] = 0                    # модель так и не обновилась
        self.app.store.put("autotrain_n", total)           # но попытка уже была
        self.assertFalse(self.panel.autotrain())

    def test_training_waits_in_best_mode_and_resumes_in_teach(self):
        total = self.app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        self.bump(APP.retrain_gap(total))
        for mode in ("best", "fix"):
            self.panel.mode = mode
            self.assertFalse(self.panel.autotrain())
        self.assertEqual(self.started, [])
        self.panel.mode = "teach"
        self.assertTrue(self.panel.autotrain())
        self.assertEqual(self.started, ["train-quick"])

    def test_auto_cycle_best_stage_ignores_the_threshold(self):
        source = APP_FILE.read_text(encoding="utf-8")
        self.assertIn('not self.best_auto and not getattr(self, "_auto_req", False)', source)

    def test_toggle_button_turns_autotraining_off_and_on_and_is_remembered(self):
        total = self.app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        self.bump(APP.retrain_gap(total))
        self.panel.mode = "teach"
        self.assertTrue(self.panel.autotrain_info()["on"])
        reply = self.panel.act({"mode": "teach", "act": "autotrain-toggle"})       # выключаем
        self.assertFalse(self.panel.autotrain_on)
        self.assertIn("ВЫКЛ", reply["autotrain"]["text"])
        self.assertFalse(self.app.store.get("autotrain_on"))
        self.assertFalse(self.panel.autotrain())
        self.assertEqual(self.started, [])
        args = SimpleNamespace(db=str(self.app.db_path), threshold=7.0, workers=2, liked_from=None, port=0)
        self.assertFalse(APP.Panel(self.app, args).autotrain_on)                   # после перезапуска так же
        self.panel.act({"mode": "teach", "act": "autotrain-toggle"})               # включаем: сразу догоняет
        self.assertTrue(self.panel.autotrain_on)
        self.assertEqual(self.started, ["train-quick"])

    def test_info_text_says_when_the_next_training_comes(self):
        total = self.app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        self.app.store.put("autotrain_n", total)
        self.panel.mode = "teach"
        text = self.panel.autotrain_info()["text"]
        self.assertIn("ВКЛ", text)
        self.assertIn("следующее через", text)
        self.panel.mode = "best"
        self.assertIn("на паузе", self.panel.autotrain_info()["text"])

    def test_no_model_means_no_autotrain(self):
        self.panel.model = None
        self.assertFalse(self.panel.autotrain())

    def test_backlog_is_picked_up_when_a_job_finishes(self):
        total = self.app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        with self.app.store.db:               # collect() заново грузит модель: делаем оценки «новее» неё
            self.app.store.db.execute("UPDATE ratings SET ts=ts+1000000")
        self.app.store.put("autotrain_n", max(0, total - APP.retrain_gap(total)))
        self.panel.pending = True
        self.panel.job_act = "train-quick"
        self.panel.worker = None
        self.panel.collect()
        self.assertEqual(self.started, ["train-quick"])

    def test_vision_threads_are_configurable(self):
        source = APP_FILE.read_text(encoding="utf-8")
        self.assertIn("NEIRO_VISION_THREADS", source)
        self.assertNotIn("opts.intra_op_num_threads = 2\n", source)

    def test_start_records_the_rating_count(self):
        source = APP_FILE.read_text(encoding="utf-8")
        self.assertIn('self.app.store.put("autotrain_n"', source)


class AutoRetrainTests(unittest.TestCase):
    """Автодообучение быстрое и не обнуляет шаги «Тренера»."""

    def test_auto_retrain_uses_the_quick_act_everywhere(self):
        source = APP_FILE.read_text(encoding="utf-8")
        self.assertNotIn('self.start("train")', source)
        self.assertIn('self.start("train-quick")', source)
        self.assertGreaterEqual(source.count("self.autotrain()"), 3)   # оценка, оценка в «liked», конец задачи
        self.assertNotIn("% RETRAIN_EVERY == 0 and not self.busy()", source)

    def test_quick_training_is_flagged_and_does_not_reset_the_coach(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "JuicyVault"
            make_gallery(root)
            app = make_app(Path(tmp), root)
            scan_quietly(app)
            train_on_gallery(app)                          # быстрое обучение (quick=True)
            args = SimpleNamespace(db=str(app.db_path), threshold=7.0, workers=2,
                                   liked_from=None, port=0)
            panel = APP.Panel(app, args)
            history = app.store.get("train_history")
            self.assertTrue(history and all(p["quick"] for p in history))
            panel.coach_bump("teach")
            with silence():
                APP.train(app.store, quick=True, verbose=False)
            self.assertEqual(panel.coach_counts()["teach"], 1)   # цикл не сброшен
            with silence():
                APP.train(app.store, quick=False, verbose=False)
            self.assertEqual(panel.coach_counts()["teach"], 0)   # полное обучение закрывает цикл
            app.store.db.close()


class RealPredictionsTests(unittest.TestCase):
    """score_all обязан применять модель: раньше все прогнозы были ровно 5.0."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "JuicyVault"
        make_gallery(self.root)
        self.app = make_app(Path(self.tmp.name), self.root)
        scan_quietly(self.app)
        self.model = APP.load_model(self.app.store) or train_on_gallery(self.app, 24)

    def tearDown(self):
        self.app.store.db.close()
        self.tmp.cleanup()

    def warm(self, item):
        return APP.unpack(item["blob"])[APP.NAMES.index("теплота")]

    def test_predictions_are_not_constant_and_follow_the_ratings(self):
        with silence():
            items = APP.score_all(self.app, self.model)
        scores = {round(i["score"], 2) for i in items}
        self.assertGreater(len(scores), 2, f"прогнозы одинаковы: {scores}")
        ranked = sorted(items, key=lambda i: -i["score"])
        top, bottom = ranked[:2], ranked[-2:]
        # обучали: тёплые кадры = 9, холодные = 1
        self.assertGreater(sum(map(self.warm, top)), sum(map(self.warm, bottom)))

    def test_cache_does_not_store_constant_scores(self):
        with silence():
            APP.score_all(self.app, self.model)
        cached = {v[0] for v in (self.app.store.get("scores") or {}).get("s", {}).values()}
        self.assertGreater(len(cached), 2)

    @unittest.skipIf(_np is None, "нужен numpy")
    def test_ready_scores_survive_new_ratings_and_only_newly_seen_photos_are_scored_again(self):
        self.model.d["emb2"] = {"share": 0.0}                  # модель со «зрением»: её баллы от новых оценок не меняются
        counted = []

        def score():
            counted.clear()
            real = APP.apply_model
            with silence(), mock.patch.object(APP, "apply_model", side_effect=lambda m, i: (counted.append(i["dhash"]), real(m, i))), \
                    mock.patch.object(APP, "vision_profile", side_effect=AssertionError("старый ранжировщик не нужен")):
                return APP.score_all(self.app, self.model)
        store = self.app.store
        try:
            items = score()
            self.assertEqual(len(counted), len(items))
            with store.db:
                store.db.execute("UPDATE ratings SET ts=ts+1000")
            score()
            self.assertEqual(counted, [])
            seen = items[0]["dhash"]
            with store.db:
                store.db.execute("INSERT INTO phone_vectors VALUES(?,?,?)", (
                    f"{seen:016x}", _np.ones(512, dtype="float16").tobytes(), APP.VisionEngine.MODEL_ID))
            score()
            self.assertEqual(set(counted), {seen})
            score()
            self.assertEqual(counted, [])
            other = next(i for i in items if Path(i["path"]).parent != Path(items[0]["path"]).parent)
            with store.db:                                     # посмотрели два фото, но выбрана папка только с одним
                store.db.executemany("INSERT OR REPLACE INTO phone_vectors VALUES(?,?,?)", [
                    (f"{h:016x}", _np.ones(512, dtype="float16").tobytes(), APP.VisionEngine.MODEL_ID)
                    for h in (seen, other["dhash"])])
            with mock.patch.object(APP, "candidates", return_value=[{k: items[0][k] for k in ("path", "key", "blob", "dhash", "w", "h")}]):
                score()
            self.assertEqual(set(counted), {seen})
            score()
            self.assertEqual(set(counted), {other["dhash"]})   # второе пересчитано, а не осталось со старым баллом
            score()
            self.assertEqual(counted, [])
            with store.db:                                     # векторы удалили: чему верить, неизвестно
                store.db.execute("DELETE FROM phone_vectors")
            score()
            self.assertEqual(len(counted), len(items))
        finally:
            PhoneVectorTests.reset()

    def test_old_constant_cache_is_not_trusted(self):
        self.assertGreaterEqual(APP.SCORE_VERSION, 3)
        self.app.store.put("scores", {"stamp": self.model.d.get("stamp"), "sv": 2,
                                      "vision_stamp": 0, "s": {"x": (5.0, 1.0)}})
        self.assertEqual(APP.load_scores(self.app.store), {})

    def test_copies_in_review_and_label_folders_are_not_candidates(self):
        review = self.app.review
        review.mkdir(parents=True, exist_ok=True)
        copy = make_photo(review / "2026-12-17" / "copy.jpg", 0.5, 4242)
        with silence():
            APP.scan(self.app)
        db = self.app.store.db
        row = list(db.execute("SELECT * FROM photos WHERE feats IS NOT NULL LIMIT 1").fetchone())
        row[0] = str(copy)                          # как будто старый скан успел её проиндексировать
        db.execute("INSERT OR REPLACE INTO photos VALUES(" + ",".join("?" * len(row)) + ")", row)
        db.commit()
        paths = {i["path"] for i in APP.candidates(self.app)}
        self.assertNotIn(str(copy), paths)
        self.assertNotIn(str(copy), {i["path"] for i in APP.all_photo_items(self.app)})


class AutoCycleTests(unittest.TestCase):
    """Авто-цикл: этапы меняются сами, в конце цикла запускается обучение, ведётся статистика."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "JuicyVault"
        make_gallery(self.root)
        self.app = make_app(Path(self.tmp.name), self.root)
        scan_quietly(self.app)
        train_on_gallery(self.app)
        self.args = SimpleNamespace(db=str(self.app.db_path), threshold=7.0, workers=2,
                                    liked_from=None, port=0)
        self.panel = APP.Panel(self.app, self.args)
        self.panel.scores = {}

    def tearDown(self):
        self.app.store.db.close()
        self.tmp.cleanup()

    def set_counts(self, teach, best):
        self.app.store.put("coach", {"ts": self.panel._last_full_ts(), "teach": teach, "best": best})

    def test_stage_follows_the_counters(self):
        self.assertEqual(self.panel.auto_stage(), "teach")
        self.set_counts(APP.COACH_TEACH, 0)
        self.assertEqual(self.panel.auto_stage(), "best")

    def test_finishing_a_cycle_starts_full_training_once_and_counts_it(self):
        self.set_counts(APP.COACH_TEACH, APP.COACH_BEST)
        with mock.patch.object(APP.subprocess, "Popen") as popen:
            self.assertEqual(self.panel.auto_stage(), "teach")
        self.assertEqual(popen.call_count, 1)
        command = popen.call_args[0][0]
        self.assertEqual(command[command.index("--act") + 1], "train")
        self.assertEqual(self.app.store.get("auto_cycles"), 1)
        self.assertIn(("self", ()), self.panel.waiting)        # затем самообучение
        with mock.patch.object(APP.subprocess, "Popen") as popen:
            self.panel.auto_stage()                            # повторно не запускается
        self.assertEqual(popen.call_count, 0)
        self.assertEqual(self.app.store.get("auto_cycles"), 1)

    def test_auto_reply_carries_info_and_survives_rating(self):
        with silence():
            first = self.panel.reply("auto")
        self.assertTrue(first["auto"])
        self.assertEqual(first["auto"]["stage"], "teach")
        self.assertIsNotNone(first["item"])
        with silence():
            second = self.panel.rate({"mode": "auto", "id": first["item"]["id"], "score": "9"})
        self.assertTrue(second["auto"])                        # ответ остаётся «авто»
        self.assertEqual(self.panel.coach_counts()["teach"], 1)

    def test_hit_rate_counts_only_best_mode_ratings(self):
        self.panel.record_hit("teach", 9)
        self.assertEqual(self.app.store.get("best_hits", []), [])
        for score in (9, 2, 8, 1):
            self.panel.record_hit("best", score)
        self.assertEqual(self.app.store.get("best_hits"), [1, 0, 1, 0])
        info = self.panel.auto_info("best")
        self.assertEqual(info["hit"], 50)
        self.assertEqual(info["hit_n"], 4)

    def test_level_labels(self):
        self.app.store.put("train_history", [{"ts": 1, "n": 9, "acc": .8, "pairs": .72, "quick": False}])
        self.assertEqual(self.panel.auto_info("teach")["level"], "хорошо")
        self.app.store.put("train_history", [{"ts": 1, "n": 9, "acc": .8, "pairs": .60, "quick": False}])
        self.assertEqual(self.panel.auto_info("teach")["level"], "новичок")


class HarvestPanelTests(unittest.TestCase):
    """Сбор фото из панели: запуск, защита от плохих ссылок, известные фото, скан после окончания."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "JuicyVault"
        make_gallery(self.root)
        self.app = make_app(Path(self.tmp.name), self.root)
        scan_quietly(self.app)
        self.args = SimpleNamespace(db=str(self.app.db_path), threshold=7.0, workers=2,
                                    liked_from=None, port=0)
        self.panel = APP.Panel(self.app, self.args)

    def tearDown(self):
        self.app.store.db.close()
        self.tmp.cleanup()

    def test_harvest_left_by_old_panel_is_adopted_not_doubled_and_can_be_stopped(self):
        import sys as _sys
        fake = APP.subprocess.Popen([_sys.executable, "-c", "import time; time.sleep(30)", "neiro_harvest.py"])
        for _ in range(100):                      # дождаться exec: до него в cmdline ещё родитель
            if APP._harvest_module().pid_alive(fake.pid):
                break
            time.sleep(0.05)
        try:
            folder = Path(self.app.db_path).parent
            (folder / "harvest.pid").write_text(str(fake.pid), encoding="utf-8")
            (folder / "harvest_live.json").write_text(json.dumps(
                {"started": time.time() - 60, "target": 100, "sites": {"a": {"saved": 30}}}), encoding="utf-8")
            with mock.patch.object(APP.subprocess, "Popen") as popen:
                self.assertIn("уже идёт", self.panel.harvest_start({"links": "https://a.example/x"}))
            popen.assert_not_called()
            state = self.panel.harvest_state()
            self.assertTrue(state["running"])
            self.assertIn("Скачано 30 из 100", state["text"])
            self.assertIn("остановлен", self.panel.harvest_stop())
            fake.wait(timeout=10)
        finally:
            if fake.poll() is None:
                fake.kill()
                fake.wait()

    def test_speed_never_negative_when_counter_restarts(self):
        folder = Path(self.app.db_path).parent
        live = folder / "harvest_live.json"
        self.panel.harvest = {"proc": mock.Mock(), "live": live, "samples": []}
        now = time.time()
        live.write_text(json.dumps({"started": now - 100, "sites": {"a": {"saved": 5000}}}), encoding="utf-8")
        self.panel.harvest["samples"] = [(now - 30, 5000)]
        self.panel.harvest["run"] = now - 100
        live.write_text(json.dumps({"started": now - 10, "sites": {"a": {"saved": 10}}}), encoding="utf-8")
        text = self.panel.harvest_live()
        self.assertNotIn("-", text.split("фото/мин")[0].split("·")[-1])

    def test_liked_tags_are_remembered_by_name(self):
        self.panel.tag_list = [{"name": "Redhead", "url": "https://a.example/tag/redhead"},
                               {"name": "Other", "url": "https://a.example/tag/other"}]
        self.assertIn("любимых", self.panel.tag_like({"i": 0}))
        rows = self.panel.tag_rows()
        self.assertEqual([r[6] for r in rows], [1, 0])
        self.panel.tag_list = [{"name": "redhead", "url": "https://b.example/c/redhead"}]   # другой сайт
        self.assertEqual(self.panel.tag_rows()[0][6], 1)
        self.panel.tag_like({"i": 0})
        self.assertEqual(self.panel.tag_rows()[0][6], 0)
        self.assertIn("не найден", self.panel.tag_like({"i": 9}))

    def test_bad_input_is_rejected_without_starting_anything(self):
        with mock.patch.object(APP.subprocess, "Popen") as popen:
            self.assertIn("ссылку", self.panel.harvest_start({"links": "ftp://x  file:///etc/passwd", "count": 5}))
            self.assertIn("ссылку", self.panel.harvest_start({"links": "", "count": 5}))
        popen.assert_not_called()

    def test_start_builds_a_safe_command_with_count_links_and_known_hashes(self):
        fake = mock.Mock()
        fake.poll.return_value = None
        with mock.patch.object(APP.subprocess, "Popen", return_value=fake) as popen:
            msg = self.panel.harvest_start({"links": "https://a.example/x,\nhttps://b.example/y https://a.example/x",
                                            "count": 99999})
        command = popen.call_args[0][0]
        self.assertIn("Сбор запущен", msg)
        listed = Path(command[command.index("--list") + 1]).read_text(encoding="utf-8").split()
        self.assertEqual(listed.count("https://a.example/x"), 1)            # без повторов ссылок
        self.assertIn("https://b.example/y", listed)
        self.assertEqual(command[command.index("--max") + 1], "50000")       # потолок количества
        self.assertEqual(command[command.index("--speed") + 1], "polite")    # по умолчанию вежливо
        self.assertIn("--stats", command)
        self.assertEqual(command[command.index("--max-tags") + 1], "0")      # по умолчанию все теги
        self.assertEqual(command[command.index("--per-tag") + 1], "0")       # и все галереи
        self.assertNotIn("--best", command)               # отбирает модель, а не техкачество
        self.assertEqual(command[command.index("--root") + 1], str(self.root))
        known = Path(command[command.index("--known") + 1]).read_text().split()
        self.assertGreater(len(known), 0)                                    # отпечатки галереи переданы
        self.assertNotIn("shell", popen.call_args[1])

    def test_tag_and_gallery_limits_are_passed_and_sanitized(self):
        with mock.patch.object(APP.subprocess, "Popen") as popen:
            popen.return_value = mock.Mock(poll=lambda: None)
            self.panel.harvest_start({"links": "https://a.example/tag/", "count": 50,
                                      "tags": 25, "per_tag": 30})
        command = popen.call_args[0][0]
        self.assertEqual(command[command.index("--max-tags") + 1], "25")
        self.assertEqual(command[command.index("--per-tag") + 1], "30")
        self.panel.harvest = None
        with mock.patch.object(APP.subprocess, "Popen") as popen:
            popen.return_value = mock.Mock(poll=lambda: None)
            self.panel.harvest_start({"links": "https://a.example/tag/", "count": 50,
                                      "tags": "мусор", "per_tag": -5})
        command = popen.call_args[0][0]
        self.assertEqual(command[command.index("--max-tags") + 1], "0")
        self.assertEqual(command[command.index("--per-tag") + 1], "0")

    def test_find_tags_runs_the_list_command_and_loads_the_result(self):
        with mock.patch.object(APP.subprocess, "Popen") as popen:
            fake = mock.Mock()
            fake.poll.return_value = None
            popen.return_value = fake
            msg = self.panel.tags_find({"links": "https://a.example/tag/"})
        command = popen.call_args[0][0]
        self.assertIn("--list-tags", command)
        self.assertIn("https://a.example/tag/", command)
        self.assertNotIn("--best", command)                  # фото при поиске тегов не качаются
        self.assertIn("Ищу теги", msg)
        target = Path(command[command.index("--out-json") + 1])
        target.write_text(json.dumps({"tags": [{"url": "https://a.example/tag/x", "name": "X", "count": 5},
                                                {"url": "https://a.example/tag/y", "name": "Y", "count": None}]}),
                          encoding="utf-8")
        fake.poll.return_value = 0
        fake.returncode = 0
        self.panel.start = lambda *a, **k: self.fail("после поиска тегов скан не нужен")
        state = self.panel.harvest_state()
        self.assertIn("Найдено тегов: 2", state["text"])
        full = self.panel.status({"tags_rev": 0})
        # после ссылки и числа идут: ваша доля лайков (пока неизвестна), число оценок, флаг «нравится»
        self.assertEqual(full["tags"], [["X", "https://a.example/tag/x", 5, None, 0, 0, 0],
                                        ["Y", "https://a.example/tag/y", None, None, 0, 0, 0]])
        again = self.panel.status({"tags_rev": full["tags_rev"]})
        self.assertIsNone(again["tags"])                     # список не гоняем по сети, пока он тот же

    def test_find_tags_needs_a_link(self):
        self.assertIn("Вставьте ссылку", self.panel.tags_find({"links": "  "}))

    def test_selected_tags_start_exact_harvest_without_deep(self):
        with mock.patch.object(APP.subprocess, "Popen") as popen:
            popen.return_value = mock.Mock(poll=lambda: None)
            self.panel.tag_list = [{"name": "x", "url": "https://a.example/tag/x"},
                                   {"name": "y", "url": "https://a.example/tag/y"},
                                   {"name": "z", "url": "https://a.example/tag/z"}]
            self.panel.harvest_start({"tag_idx": [0, 1, 99, "2"], "count": 300, "exact": True, "per_tag": 20})
        command = popen.call_args[0][0]
        listed = Path(command[command.index("--list") + 1]).read_text(encoding="utf-8").split()
        self.assertEqual(listed, ["https://a.example/tag/x", "https://a.example/tag/y"])   # мусор отброшен
        self.assertIn("--exact-tags", command)
        self.assertNotIn("--deep", command)
        self.assertEqual(command[command.index("--per-tag") + 1], "20")


    def _circle_panel(self, names=("alpha", "beta", "gamma", "delta"), liked=("alpha", "gamma", "delta")):
        self.panel.tag_list = [{"name": n, "url": f"https://a.example/tag/{n}"} for n in names]
        self.app.store.put("liked_tags", list(liked))
        return self.panel

    def test_circle_takes_next_liked_tags_each_time_and_wraps_around(self):
        self._circle_panel()
        seen = []
        for _ in range(3):
            with mock.patch.object(APP.subprocess, "Popen") as popen:
                popen.return_value = mock.Mock(poll=lambda: None)
                self.assertIn("Круг начался", self.panel.circle_start({"tags": 2, "count": 25, "copy": 40}))
            command = popen.call_args[0][0]
            seen.append(Path(command[command.index("--list") + 1]).read_text(encoding="utf-8").split())
            self.assertEqual(command[command.index("--max") + 1], "25")
            self.assertIn("--exact-tags", command)
            self.panel.harvest = None                           # считаем, что сбор закончился
        urls = lambda *n: [f"https://a.example/tag/{x}" for x in n]
        self.assertEqual(seen, [urls("alpha", "gamma"), urls("delta", "alpha"), urls("gamma", "delta")])
        self.assertEqual(self.panel.circle_get()["copy"], 40)
        self.assertNotIn("beta", " ".join(map(" ".join, seen)))   # не любимый тег в круг не попал

    def test_circle_needs_tags_and_does_not_start_twice(self):
        self.assertIn("Найти теги", self.panel.circle_start({}))
        self._circle_panel(liked=())
        self.panel.tag_rows = lambda: [[n, "", None, None, 0, 0, 0] for n in ("alpha", "beta")]
        self.assertIn("Нет любимых", self.panel.circle_start({}))
        self.panel.tag_rows = lambda: [["alpha", "", None, 80, 9, 1, 0], ["beta", "", None, 10, 9, 0, 0]]
        with mock.patch.object(APP.subprocess, "Popen") as popen:
            popen.return_value = mock.Mock(poll=lambda: None)
            self.assertIn("теги по вашему вкусу", self.panel.circle_start({"tags": 5}))
            self.assertIn("уже идёт", self.panel.circle_start({}))     # второй сбор рядом не стартует

    def test_circle_copies_best_only_after_vectors_and_full_training(self):
        self.panel.circle_set(state="colab", copy=77, vectors=False)
        self.panel.job_act = "train"
        self.assertIsNone(self.panel.circle_advance())              # обучение без векторов копию не запускает
        self.panel.job_act = "emb-import"
        self.assertIsNone(self.panel.circle_advance())
        self.assertTrue(self.panel.circle_get()["vectors"])
        self.assertIn("Обучить", self.panel.circle_text())
        self.panel.job_act = "train-quick"
        self.assertIsNone(self.panel.circle_advance())              # быстрое дообучение тоже не считается
        self.panel.job_act = "train"
        act, extra = self.panel.circle_advance()
        self.assertEqual(act, "take")
        self.assertEqual(extra[extra.index("--count") + 1], "77")
        self.assertIn("копирую", self.panel.circle_text())
        self.panel.job_act, self.panel.done = "take", "В NEIRO_Best скопировано: 12."
        self.assertIsNone(self.panel.circle_advance())
        self.assertEqual(self.panel.circle_get()["state"], "done")
        self.assertIn("скопировано: 12", self.panel.circle_text())

    def test_finished_harvest_inside_a_circle_moves_it_to_the_colab_step(self):
        self.panel.circle_set(state="harvest", copy=10, vectors=False)
        proc = mock.Mock(returncode=0)
        proc.poll.return_value = 0
        self.panel.harvest = {"proc": proc, "log": Path(self.tmp.name) / "h.log", "count": 5, "links": 1,
                              "live": Path(self.tmp.name) / "live.json", "samples": [], "after": True}
        with mock.patch.object(self.panel, "start", return_value=""):
            self.panel.harvest_state()
        self.assertEqual(self.panel.circle_get()["state"], "colab")
        self.assertIn("Colab", self.panel.circle_text())

    def test_second_start_while_running_is_refused_and_stop_works(self):
        fake = mock.Mock()
        fake.poll.return_value = None
        with mock.patch.object(APP.subprocess, "Popen", return_value=fake):
            self.panel.harvest_start({"links": "https://a.example/x", "count": 5})
            self.assertIn("уже идёт", self.panel.harvest_start({"links": "https://a.example/x", "count": 5}))
        self.assertIn("остановлен", self.panel.harvest_stop())
        fake.terminate.assert_called_once()

    def test_finished_harvest_triggers_a_scan_once(self):
        fake = mock.Mock()
        fake.poll.return_value = None
        with mock.patch.object(APP.subprocess, "Popen", return_value=fake):
            self.panel.harvest_start({"links": "https://a.example/x", "count": 5, "after": False})
        fake.poll.return_value = 0
        fake.returncode = 0
        with mock.patch.object(self.panel, "start") as start:
            state = self.panel.harvest_state()
            again = self.panel.harvest_state()
        self.assertFalse(state["running"])
        start.assert_called_once_with("scan")
        self.assertEqual(again["text"], "")

    def test_speed_live_stats_and_after_harvest_chain(self):
        fake = mock.Mock()
        fake.poll.return_value = None
        with mock.patch.object(APP.subprocess, "Popen", return_value=fake) as popen:
            msg = self.panel.harvest_start({"links": "https://a.example/x https://b.example/y",
                                            "count": 30000, "speed": "max", "after": True})
            self.assertIn("максимум", msg)
            command = popen.call_args[0][0]
        self.assertEqual(command[command.index("--speed") + 1], "max")
        live = Path(command[command.index("--stats") + 1])
        live.write_text(json.dumps({"started": time.time() - 60, "target": 60000, "sites": {
            "a.example": {"saved": 300, "errors": 2, "duplicates": 10},
            "b.example": {"saved": 100, "errors": 0, "duplicates": 5}}}), encoding="utf-8")
        text = self.panel.harvest_state()["text"]
        self.assertIn("Скачано 400 из 60000", text)
        self.assertIn("фото/мин", text)
        self.assertIn("до цели", text)
        self.assertIn("a.example: 300", text)
        fake.poll.return_value = 0
        fake.returncode = 0
        calls = []
        self.panel.start = lambda act, extra=(): calls.append(act)
        state = self.panel.harvest_state()
        self.assertEqual(calls, ["scan", "scores"])
        self.assertTrue(self.panel.after_harvest)
        self.assertIn("Скачано 400", state["text"])
        # после рейтинга запускается архив миниатюр для Colab
        self.panel.pending, self.panel.job_act = True, "scores"
        self.panel.busy = lambda: False
        with mock.patch.object(APP.subprocess, "Popen", return_value=mock.Mock(poll=lambda: None)) as popen:
            self.panel.collect()
        self.assertIn("make_thumbs.py", " ".join(popen.call_args[0][0]))
        self.assertFalse(self.panel.after_harvest)
        self.assertIn("Готовлю архив", self.panel.harvest_state()["text"])

    def test_bad_speed_falls_back_to_polite(self):
        with mock.patch.object(APP.subprocess, "Popen") as popen:
            popen.return_value = mock.Mock(poll=lambda: None)
            self.panel.harvest_start({"links": "https://a.example/x", "count": 5, "speed": "rm -rf"})
        command = popen.call_args[0][0]
        self.assertEqual(command[command.index("--speed") + 1], "polite")

    def test_percentile_is_shown_next_to_the_score(self):
        self.panel.scores = {f"/p{i}": (i / 20.0, 0.1) for i in range(200)}
        share = self.panel.percentile(9.0)
        self.assertGreater(share, 85)
        self.assertLess(self.panel.percentile(0.5), 10)


class VisionStatusTests(unittest.TestCase):
    """Диагностика «зрения»: понятная причина и следующий шаг, без тяжёлых вычислений."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "JuicyVault"
        make_gallery(self.root)
        self.app = make_app(Path(self.tmp.name), self.root)
        scan_quietly(self.app)

    def tearDown(self):
        self.app.store.db.close()
        self.tmp.cleanup()

    def status(self, **found):
        import importlib.util as iu
        real = iu.find_spec
        def fake(name, *a, **k):
            return object() if found.get(name, True) and name in ("numpy", "onnxruntime") else \
                (None if name in ("numpy", "onnxruntime") else real(name, *a, **k))
        with mock.patch("importlib.util.find_spec", side_effect=fake):
            return APP.vision_status(self.app)

    def test_missing_runtime_is_named_with_a_next_step(self):
        st = self.status(onnxruntime=False)
        self.assertIn("onnxruntime", st["verdict"])
        self.assertTrue(st["next"])

    def test_missing_model_file_shows_the_expected_path(self):
        st = self.status()
        self.assertFalse(st["model_file"])
        self.assertIn(str(self.app.vision_model), st["next"])

    def test_reply_carries_the_status_and_js_stays_valid(self):
        args = SimpleNamespace(db=str(self.app.db_path), threshold=7.0, workers=2, liked_from=None, port=0)
        with silence():
            reply = APP.Panel(self.app, args).reply("teach")
        self.assertIn("verdict", reply["vision"])


class NoRepeatTests(unittest.TestCase):
    """Фото не возвращаются само по себе; вернуть показанные можно только кнопкой."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "JuicyVault"
        make_gallery(self.root)
        self.app = make_app(Path(self.tmp.name), self.root)
        scan_quietly(self.app)
        train_on_gallery(self.app)
        args = SimpleNamespace(db=str(self.app.db_path), threshold=7.0, workers=2,
                               liked_from=None, port=0)
        self.panel = APP.Panel(self.app, args)
        self.panel.scores = {}

    def tearDown(self):
        self.app.store.db.close()
        self.tmp.cleanup()

    def walk(self, limit=60):
        shown, last = [], None
        for index in range(limit):
            with silence():
                reply = self.panel.reply("teach") if index == 0 else self.panel.rate(
                    {"mode": "teach", "id": max(self.panel.items), "score": "skip"})
            if not reply.get("item"):
                return shown, reply
            shown.append(self.panel.items[reply["item"]["id"]]["path"])
        return shown, reply

    def test_skipping_never_shows_a_photo_twice(self):
        shown, reply = self.walk()
        self.assertGreater(len(shown), 0)
        self.assertEqual(len(shown), len(set(shown)), "фото повторилось")
        self.assertIn("повторов не будет", reply["msg"])

    def test_new_round_button_brings_them_back_on_request(self):
        shown, _ = self.walk()
        with silence():
            reply = self.panel.act({"mode": "teach", "act": "new-round"})
        self.assertIn("Новый круг", reply["msg"])
        again, _ = self.walk(3)
        self.assertTrue(set(again) & set(shown))

    def test_shown_photos_survive_restart(self):
        shown, _ = self.walk(3)
        args = SimpleNamespace(db=str(self.app.db_path), threshold=7.0, workers=2,
                               liked_from=None, port=0)
        again = APP.Panel(self.app, args)
        again.scores = {}
        with silence():
            reply = again.reply("teach")
        if reply.get("item"):
            self.assertNotIn(again.items[reply["item"]["id"]]["path"], shown)


class SafetyInfrastructureTests(unittest.TestCase):
    def test_only_one_heavy_job_and_one_panel_at_a_time(self):
        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp) / "c.db"
            with APP.job_lock(db, "train"):
                with self.assertRaises(APP.JobBusy):
                    with APP.job_lock(db, "import"):
                        pass
            with APP.job_lock(db, "train"):                   # после выхода блокировка свободна
                pass
            first = APP.single_instance(db, "panel")
            self.assertIsNotNone(first)
            self.assertIsNone(APP.single_instance(db, "panel"))
            first.close()
            self.assertIsNotNone(APP.single_instance(db, "panel"))

    def test_backup_is_verified_and_old_copies_are_pruned(self):
        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp) / "c.db"
            store = APP.Store(db)
            store.put("marker", "важно")
            store.db.close()
            first = APP.backup_db(db, keep=2, min_age=0)
            copy = sqlite3.connect(first)
            self.assertEqual(copy.execute("PRAGMA integrity_check").fetchone()[0], "ok")
            self.assertEqual(copy.execute("SELECT v FROM meta WHERE k='marker'").fetchone()[0],
                             json.dumps("важно"))
            copy.close()
            for i in range(3):                                 # разные имена по времени
                stamp = Path(tmp) / "backups" / f"curator-2000010{i}-000000.db"
                shutil.copyfile(first, stamp)
            APP.backup_db(db, keep=2, min_age=0)
            self.assertLessEqual(len(list((Path(tmp) / "backups").glob("curator-*.db"))), 2)

    def test_training_job_makes_a_backup_before_touching_the_model(self):
        source = APP_FILE.read_text(encoding="utf-8")
        start = source.index("def _run_job_locked(")
        body = source[start:source.index("def self_train", start) if "def self_train" in source[start:]
                      else start + 4000]
        self.assertLess(body.index("backup_db(app.db_path)"), body.index('act == "train"'))

    def test_panel_javascript_is_valid_and_number_buttons_have_no_help_icon(self):
        script = re.search(r"<script>(.*)</script>", APP.PANEL, re.S).group(1)
        self.assertIn("b.closest('#nums')", script)            # касание не должно уходить в «ⓘ»
        node = shutil.which("node")
        if node:
            with tempfile.TemporaryDirectory() as tmp:
                path = Path(tmp) / "panel.js"
                path.write_text(script, encoding="utf-8")
                result = subprocess.run([node, "--check", str(path)], capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stderr)
        ids = re.findall(r'id="([^"]+)"', APP.PANEL)
        self.assertEqual(len(ids), len(set(ids)), "повторяющиеся id в панели")
        made = set(re.findall(r"\.id='([a-z_]+)'", script)) | {"f_weak"}         # эти элементы создаёт сам скрипт
        self.assertEqual(set(re.findall(r"\$\('([a-z_]+)'\)", script)) - set(ids) - made, set(), "скрипт ищет то, чего нет на странице")


# ───────────────────────────── настоящий HTTP ──────────────────────────────
class HttpPanelEndToEndTests(unittest.TestCase):
    """Запускает панель отдельным процессом и ходит по ней так же, как браузер."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "JuicyVault"
        self.layout = make_gallery(self.root)
        (self.root / "Camera" / "broken.jpg").write_bytes(b"not an image")
        self.db = Path(self.tmp.name) / "home" / "c.db"
        self.env = dict(os.environ, HOME=str(Path(self.tmp.name) / "home"))
        (Path(self.tmp.name) / "home").mkdir()
        self.proc = None

    def tearDown(self):
        if self.proc and self.proc.poll() is None:
            self.proc.send_signal(signal.SIGINT)
            try:
                self.proc.communicate(timeout=60)
            except subprocess.TimeoutExpired:
                self.proc.kill()
        self.tmp.cleanup()

    def command(self):
        return [sys.executable, "-u", str(APP_FILE), "panel", "--db", str(self.db), "--source",
                str(self.root), "--home", str(self.root), "--port", "0", "--workers", "2"]

    def start(self):
        self.proc = subprocess.Popen(self.command(), stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT, text=True, env=self.env)
        for line in self.proc.stdout:
            if line.startswith("http://"):
                self.base, self.token = line.strip().split("/?t=")
                return
        self.fail("панель не напечатала адрес")

    def post(self, path, body):
        request = urllib.request.Request(f"{self.base}{path}?t={self.token}",
                                         data=json.dumps(body).encode(), method="POST")
        return json.load(urllib.request.urlopen(request, timeout=60))

    def get(self, path):
        sep = "&" if "?" in path else "?"
        return urllib.request.urlopen(f"{self.base}{path}{sep}t={self.token}", timeout=60)

    def wait_idle(self):
        deadline = time.time() + 90
        while time.time() < deadline:
            status = self.post("/status", {})
            count = sqlite3.connect(self.db).execute(
                "SELECT COUNT(*) FROM photos").fetchone()[0] if self.db.exists() else 0
            if not status["job"] and count >= sum(self.layout.values()):
                return
            time.sleep(0.3)
        self.fail("сканирование не завершилось")

    def test_choose_folder_see_real_photos_rate_and_restart(self):
        self.start()
        self.wait_idle()
        first = self.post("/next", {"mode": "v_all"})
        self.assertIn("Travel/Cities/Алматы центр", first["folders"])
        self.assertIn("Мои фото/Семья 2024", first["folders"])
        reply = self.post("/folder", {"mode": "v_all", "name": "Travel/Море"})
        self.assertEqual(reply["source"]["count"], 5)
        shown = set()
        for _ in range(5):
            reply = self.post("/next", {"mode": "v_all"})
            image = self.get(f"/img?id={reply['item']['id']}")
            payload = image.read()
            self.assertEqual(image.status, 200)
            self.assertEqual(payload[:3], b"\xff\xd8\xff")      # настоящий JPEG
            Image.open(__import__("io").BytesIO(payload)).verify()
            shown.add(reply["item"]["text"].split(" · ")[-1])
            self.post("/nav", {"mode": "v_all", "dir": 1})
        self.assertEqual(len(shown), 5)
        self.assertTrue(all(name.startswith("Travel/Море/") for name in shown))
        # оценка сохраняется в SQLite; Like копируется, оригинал остаётся
        self.post("/folder", {"mode": "v_all", "name": "Camera"})
        reply = self.post("/next", {"mode": "v_all"})
        name = reply["item"]["text"].split(" · ")[-1]
        original = self.root / name
        digest = hashlib.sha256(original.read_bytes()).hexdigest()
        self.post("/rate", {"mode": "v_all", "id": reply["item"]["id"], "score": "9"})
        rows = sqlite3.connect(self.db).execute("SELECT score,path FROM ratings").fetchall()
        self.assertEqual(len(rows), 1)
        self.assertEqual(rows[0][0], 9.0)
        self.assertTrue(original.is_file())
        self.assertEqual(hashlib.sha256(original.read_bytes()).hexdigest(), digest)
        # повреждённый файл не ломает панель
        broken = [r for r in APP.browse_rows(
            SimpleNamespace(store=APP.Store(self.db), source=self.root, focus="Camera"), "v_all", 0, 60)
            if r["path"].endswith("broken.jpg")]
        self.assertEqual(broken, [])        # битый файл не попал в индекс как фото
        # вторая панель не запускается
        second = subprocess.run(self.command(), capture_output=True, text=True,
                                env=self.env, timeout=30)
        self.assertNotEqual(second.returncode, 0)
        self.assertIn("уже запущена", second.stdout + second.stderr)
        # перезапуск: оценки и выбранная папка сохранились, адрес тот же
        old_token = self.token
        self.proc.send_signal(signal.SIGINT)
        self.proc.communicate(timeout=60)
        self.start()
        self.assertEqual(self.token, old_token)
        again = self.post("/next", {"mode": "v_all"})
        self.assertEqual(again["source"]["label"], "Camera")
        self.assertEqual(again["train"]["total"], 1)

    def test_deleted_file_gives_clear_404_and_panel_keeps_working(self):
        self.start()
        self.wait_idle()
        reply = self.post("/next", {"mode": "v_all"})
        image_id = reply["item"]["id"]
        shown = Path(self.root / reply["item"]["text"].split(" · ")[-1])
        shown.unlink()
        with self.assertRaises(urllib.error.HTTPError) as caught:
            self.get(f"/img?id={image_id}")
        self.assertEqual(caught.exception.code, 404)
        self.assertIsNotNone(self.post("/next", {"mode": "v_all"})["item"])   # панель жива

    def test_wrong_token_is_rejected(self):
        self.start()
        request = urllib.request.Request(f"{self.base}/status?t=wrong", data=b"{}", method="POST")
        with self.assertRaises(urllib.error.HTTPError) as caught:
            urllib.request.urlopen(request, timeout=10)
        self.assertEqual(caught.exception.code, 403)


class PhotoTagsPanelTests(unittest.TestCase):
    """Теги фото: импорт из файлов парсера, статистика вкуса, честная проверка, поправка к прогнозу."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.store = APP.Store(self.root / "t.db")
        self.app = SimpleNamespace(store=self.store, source=self.root / "gallery")
        APP.TAG_ADJUST.clear()

    def tearDown(self):
        APP.TAG_ADJUST.clear()
        self.store.db.close()
        self.tmp.cleanup()

    def add(self, number, tags, score=None):
        dhash = f"{number:016x}"
        with self.store.db:
            for tag in tags:
                self.store.db.execute("INSERT OR IGNORE INTO photo_tags VALUES(?,?)", (dhash, tag))
            if score is not None:
                self.store.db.execute(
                    "INSERT INTO ratings VALUES(?,?,?,?,?,?,?,?,?,?)",
                    (f"k{number}", dhash, f"/x/{number}.jpg", score, APP.pack([0.0] * len(APP.NAMES)),
                     1, 1000.0 + number, None, "manual", APP.FEATURE_VERSION))
        return dhash

    def galleries(self, signal, seed=3):
        """40 галерей по 3 фото. signal=True: лайки только в галереях с тегом «sun», дизлайки — с «gray»."""
        rnd = random.Random(seed)
        number = 1
        for g in range(40):
            tags = [f"series{g}", rnd.choice(["sun", "gray"]), rnd.choice(["red", "blue", "green"])]
            like = (tags[1] == "sun") if signal else rnd.random() < 0.5
            for _ in range(3):
                self.add(number, tags, 9.0 if like else 1.0)
                number += 1
        return number

    def test_import_reads_parser_manifest_by_photo_fingerprint(self):
        folder = self.app.source / "Harvest" / "site"
        folder.mkdir(parents=True)
        rows = [{"file": "a.jpg", "page": "p1", "tags": ["sun", "beach"], "source_tags": ["blonde"]},
                {"file": "gone.jpg", "page": "p2", "tags": ["sun"]}]
        (folder / "harvest_manifest.jsonl").write_text(
            "\n".join(json.dumps(r) for r in rows), encoding="utf-8")
        with self.store.db:
            self.store.db.execute("INSERT INTO photos(path,dhash) VALUES(?,?)",
                                  (str(folder / "a.jpg"), "00000000000000aa"))
        self.assertEqual(APP.import_tags(self.app, quiet=True), 3)
        self.assertEqual(APP.import_tags(self.app, quiet=True), 0)          # повторно ничего не дублируется
        tags = {r[0] for r in self.store.db.execute(
            "SELECT tag FROM photo_tags WHERE dhash='00000000000000aa'")}
        self.assertEqual(tags, {"sun", "beach", "blonde"})
        self.assertEqual(self.store.db.execute("SELECT COUNT(*) FROM photo_tags").fetchone()[0], 3)

    def test_site_of_a_photo_is_remembered_even_without_tags(self):
        folder = self.app.source / "Harvest" / "site"
        folder.mkdir(parents=True)
        rows = [{"file": "a.jpg", "page": "https://www.Site.com/g/1", "start": "https://www.site.com/tag/x"},
                {"file": "b.jpg", "page": "https://other.org/g/2"}, {"file": "late.jpg", "page": "https://site.com/g/3"}]
        (folder / "harvest_manifest.jsonl").write_text("\n".join(json.dumps(r) for r in rows), encoding="utf-8")
        add = lambda name, code: self.store.db.execute("INSERT INTO photos(path,dhash) VALUES(?,?)", (str(folder / name), code))
        with self.store.db:
            add("a.jpg", "00000000000000aa")
            add("b.jpg", "00000000000000bb")
        APP.import_tags(self.app, quiet=True)
        found = lambda: dict(self.store.db.execute("SELECT dhash,site FROM photo_from"))
        self.assertEqual(found(), {"00000000000000aa": "site.com", "00000000000000bb": "other.org"})
        with self.store.db:
            add("late.jpg", "00000000000000cc")
        APP.import_tags(self.app, quiet=True)                                # файл тот же, но фото проиндексировано позже
        self.assertEqual(found()["00000000000000cc"], "site.com")
        with mock.patch.object(APP.json, "loads", side_effect=AssertionError("файл не менялся")):
            self.assertEqual(APP.import_tags(SimpleNamespace(source=self.app.source, store=SimpleNamespace(
                db=self.store.db, get=lambda key: {str(folder): [(folder / "harvest_manifest.jsonl").stat().st_size, 3]},
                put=lambda *a: None)), quiet=True), 0)

    def test_site_of_a_moved_or_deleted_photo_is_taken_from_the_file_name(self):
        with self.store.db:
            self.store.db.executemany("INSERT INTO photos(path,dhash) VALUES(?,?)", [
                ("/s/NEIRO_Best/Авто/9.8_www.site.com_00012_0a1b2c3d.jpg", "00000000000000a1"), ("/s/Camera/IMG_20240101_123456.jpg", "00000000000000a2")])
            self.store.db.execute("INSERT INTO ratings(fkey,dhash,path,score,ts) VALUES('x','00000000000000a3','/s/other.org_100000_ffffffff.webp',1,1)")
        APP.import_tags(self.app, quiet=True)
        self.assertEqual(dict(self.store.db.execute("SELECT dhash,site FROM photo_from")),
                         {"00000000000000a1": "site.com", "00000000000000a3": "other.org"})

    def test_few_ratings_give_an_honest_reason_not_numbers(self):
        self.add(1, ["sun"], 9.0)
        stats = APP.tag_stats(self.app)
        self.assertIsNone(stats["base"])
        self.assertFalse(stats["enabled"])
        self.assertIn("мало оценённых фото с тегами", stats["reason"])

    def test_real_signal_is_found_and_turns_tags_on(self):
        last = self.galleries(signal=True)
        stats = APP.tag_stats(self.app)
        self.assertGreater(stats["auc"], 0.9)
        self.assertTrue(stats["enabled"])
        self.assertEqual(stats["liked"][0][0], "sun")
        self.assertEqual(stats["disliked"][0][0], "gray")
        unseen_like = int(self.add(last + 1, ["sun", "new-series"]), 16)
        unseen_dislike = int(self.add(last + 2, ["gray", "new-series"]), 16)
        APP.refresh_tag_adjust(self.store, stats)
        self.assertGreater(APP.TAG_ADJUST[unseen_like], 0.3)
        self.assertLess(APP.TAG_ADJUST[unseen_dislike], -0.3)
        self.assertLessEqual(abs(APP.TAG_ADJUST[unseen_like]), APP.TAG_MAX_ADJ)

    def test_random_tags_are_not_added_to_the_forecast(self):
        self.galleries(signal=False)
        stats = APP.tag_stats(self.app)
        self.assertFalse(stats["enabled"])
        self.assertLess(stats["auc"], APP.TAG_AUC_ON)
        self.assertEqual(APP.refresh_tag_adjust(self.store, stats), 0)
        self.assertEqual(APP.TAG_ADJUST, {})
        self.assertIn("в прогноз не добавлены", APP.tag_text(stats))

    def test_a_series_does_not_vouch_for_itself(self):
        """Серия с уникальным тегом не должна «угадывать» сама себя: иначе проверка нарисованная."""
        number = 1
        for g in range(40):
            for _ in range(3):
                self.add(number, [f"series{g}"], 9.0 if g % 2 else 1.0)
                number += 1
        stats = APP.tag_stats(self.app)
        self.assertFalse(stats["enabled"])

    def test_forecast_gets_the_small_tag_shift_only_when_enabled(self):
        class Flat:
            sees = staticmethod(lambda _dhash: False)

            def predict(self, feats, dhash=None):
                return 5.0, 0.5

        item = {"blob": APP.pack([0.0] * len(APP.NAMES)), "dhash": 0xABC}
        APP.apply_model(Flat(), item)
        self.assertEqual(item["score"], 5.0)
        APP.TAG_ADJUST[0xABC] = 1.2
        APP.apply_model(Flat(), item)
        self.assertAlmostEqual(item["score"], 6.2)
        item2 = {"blob": APP.pack([0.0] * len(APP.NAMES)), "dhash": 0xDEF}
        APP.apply_model(Flat(), item2)
        self.assertEqual(item2["score"], 5.0)                  # у фото без тегов поправки нет

    def test_panel_shows_tags_under_photo_and_taste_in_tag_list(self):
        self.galleries(signal=True)
        stats = APP.tag_stats(self.app)
        shown = self.add(9001, ["sun", "gray", "mystery"])
        fake = SimpleNamespace(app=self.app, tag_info=lambda: stats, liked_tags=lambda: set())
        line = APP.Panel.photo_tag_line(fake, int(shown, 16))
        self.assertTrue(line.startswith("теги: "))
        self.assertIn("❤sun", line)
        self.assertIn("👎gray", line)
        self.assertIn("mystery", line)
        fake.tag_list = [{"name": "Sun (50)", "url": "https://x/tag/sun", "count": 50},
                         {"name": "Unknown", "url": "https://x/tag/u", "count": 3}]
        rows = APP.Panel.tag_rows(fake)
        self.assertEqual(rows[0][5], 1)                        # «Sun» вам нравится
        self.assertIsNotNone(rows[0][3])
        self.assertIsNone(rows[1][3])                          # про неизвестный тег ничего не придумываем


class ExportTrainingDataTests(unittest.TestCase):
    def test_export_has_labels_and_features_but_no_paths_and_leaves_db_alone(self):
        import gzip
        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp) / "c.db"
            store = APP.Store(db)
            with store.db:
                store.db.execute("INSERT INTO ratings VALUES(?,?,?,?,?,?,?,?,?,?)",
                                 ("k1", "00000000000000aa", "/secret/folder/photo.jpg", 9.0,
                                  APP.pack([0.5] * len(APP.NAMES)), 1, 1000.0, 6.5, "manual", APP.FEATURE_VERSION))
                store.db.execute("INSERT INTO photo_tags VALUES('00000000000000aa','sun')")
            store.db.close()
            out = Path(tmp) / "out.csv.gz"
            spec = importlib.util.spec_from_file_location("exp", ROOT / "tools" / "export_training_data.py")
            module = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(module)
            before = db.read_bytes()
            self.assertEqual(module.export(db, out), 1)
            text = gzip.open(out, "rt", encoding="utf-8").read()
            self.assertIn("00000000000000aa", text)
            self.assertIn("sun", text)
            self.assertNotIn("secret", text)
            self.assertNotIn("photo.jpg", text)
            self.assertEqual(len(text.splitlines()[0].split(",")), 8 + len(APP.NAMES))


class PhotoVectorTests(unittest.TestCase):
    """Векторы из готовой нейросети: импорт, участие в прогнозе, безопасное отключение."""

    def setUp(self):
        APP.EMB_VECS.clear()
        APP._EMB_COUNT[0] = -1

    def tearDown(self):
        APP.EMB_VECS.clear()
        APP._EMB_COUNT[0] = -1

    @staticmethod
    def world(count=500, dim=32, seed=3):
        import numpy as np
        rnd = random.Random(seed)
        taste = np.array([rnd.gauss(0, 1) for _ in range(dim)])
        samples, vecs = [], {}
        for _ in range(count):
            vec = np.array([rnd.gauss(0, 1) for _ in range(dim)], dtype=np.float32)
            like = float(vec @ taste) + rnd.gauss(0, 1.5) > 0       # вкус виден только в векторе
            hsh = rnd.getrandbits(64)
            vecs[hsh] = vec / np.linalg.norm(vec)
            samples.append(([rnd.random() for _ in APP.NAMES], 9.0 if like else 1.0, 1.0, hsh))
        return samples, vecs

    def test_vectors_join_the_forecast_when_they_help_and_rank_photos(self):
        samples, vecs = self.world()
        APP.EMB_VECS.update(vecs)
        model = APP.train(None, verbose=False, samples=samples, save=False)
        self.assertIn("emb", model.d)
        self.assertGreaterEqual(model.d["emb"]["share"], 0.5)
        probe = [0.5] * len(APP.NAMES)
        scored = sorted(((model.predict(probe, h)[0], samples[i][1]) for i, h in
                         enumerate(s[3] for s in samples)), key=lambda x: -x[0])
        top = scored[:100]
        self.assertGreater(sum(t >= 5.5 for _s, t in top) / 100, 0.8)

    def test_photo_without_vector_uses_the_base_forecast(self):
        samples, vecs = self.world()
        APP.EMB_VECS.update(vecs)
        model = APP.train(None, verbose=False, samples=samples, save=False)
        probe = [0.5] * len(APP.NAMES)
        self.assertEqual(model.predict(probe, 12345)[0], model.predict(probe)[0])

    def test_no_vectors_means_old_behaviour(self):
        samples, _vecs = self.world()
        model = APP.train(None, verbose=False, samples=samples, save=False)
        self.assertNotIn("emb", model.d)

    def test_useless_vectors_are_not_used(self):
        import numpy as np
        samples, _ = self.world()
        rnd = np.random.default_rng(1)
        APP.EMB_VECS.update({s[3]: rnd.normal(size=32).astype(np.float32) for s in samples})
        model = APP.train(None, verbose=False, samples=samples, save=False)
        share = model.d.get("emb", {}).get("share", 0.0)
        self.assertLessEqual(share, 0.2)

    def test_import_roundtrip_dimension_guard_and_persistence(self):
        import numpy as np
        samples, vecs = self.world(count=400)
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp) / "e.npz"
            keys = sorted(vecs)
            np.savez_compressed(file, hashes=np.array([f"{h:016x}" for h in keys]),
                                vecs=np.stack([vecs[h] for h in keys]).astype(np.float16),
                                model=np.array("test"))
            store = APP.Store(Path(tmp) / "v.db")
            try:
                self.assertEqual(APP.import_embeddings(store, file), len(keys))
                self.assertEqual(APP.import_embeddings(store, file), len(keys))      # повтор безопасен
                self.assertEqual(store.db.execute("SELECT COUNT(*) FROM photo_vectors").fetchone()[0], len(keys))
                empty = Path(tmp) / "b.npz"
                np.savez_compressed(empty, hashes=np.array(["zz"]), vecs=np.zeros((1, 32), dtype=np.float16))
                with self.assertRaises(ValueError):
                    APP.import_embeddings(store, empty)
                model = APP.train(store, verbose=False, samples=samples)
                self.assertIn("emb", model.d)
                APP.EMB_VECS.clear()
                APP._EMB_COUNT[0] = -1
                again = APP.load_model(store)
                probe = [0.5] * len(APP.NAMES)
                h = samples[0][3]
                self.assertAlmostEqual(model.predict(probe, h)[0], again.predict(probe, h)[0], places=2)
            finally:
                store.db.close()

    def test_bigger_network_replaces_old_vectors_and_old_model_ignores_them(self):
        import numpy as np
        samples, vecs = self.world(count=400)
        with tempfile.TemporaryDirectory() as tmp:
            store = APP.Store(Path(tmp) / "v.db")
            try:
                keys = sorted(vecs)
                small = Path(tmp) / "s.npz"
                np.savez_compressed(small, hashes=np.array([f"{h:016x}" for h in keys]),
                                    vecs=np.stack([vecs[h] for h in keys]).astype(np.float16), model=np.array("B"))
                APP.import_embeddings(store, small)
                model = APP.train(store, verbose=False, samples=samples)
                self.assertIn("emb", model.d)
                big = Path(tmp) / "l.npz"
                np.savez_compressed(big, hashes=np.array([f"{h:016x}" for h in keys[:100]]),
                                    vecs=np.ones((100, 48), dtype=np.float16), model=np.array("L"))
                self.assertEqual(APP.import_embeddings(store, big), 100)
                self.assertEqual(store.db.execute("SELECT COUNT(*) FROM photo_vectors").fetchone()[0], 100)
                APP.emb_vectors(store)
                probe = [0.5] * len(APP.NAMES)
                self.assertEqual(model.predict(probe, keys[0])[0], model.predict(probe)[0])   # не падает
            finally:
                store.db.close()

    def test_colab_notebook_contains_the_current_script(self):
        notebook = json.loads((ROOT / "tools" / "NEIRO_vectors.ipynb").read_text(encoding="utf-8"))
        code = "".join(notebook["cells"][1]["source"])
        script = (ROOT / "tools" / "embed_photos.py").read_text(encoding="utf-8")
        self.assertEqual(code, "%%writefile /content/embed_photos.py\n" + script,
                         "запустите python tools/build_colab_notebook.py")
        run = "".join(notebook["cells"][2]["source"])
        self.assertIn("ViT-L-14", run)
        self.assertIn("neiro_embeddings_L14.npz", run)

    def test_panel_has_the_import_button_and_the_script_hash_matches(self):
        self.assertIn('data-act="emb-import"', APP.PANEL)
        spec = importlib.util.spec_from_file_location("embed_photos", ROOT / "tools" / "embed_photos.py")
        script = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(script)
        with tempfile.TemporaryDirectory() as tmp:
            for seed in (1, 4, 8):
                path = Path(tmp) / f"p{seed}.jpg"
                img = Image.new("RGB", (300, 200))
                rnd = random.Random(seed)
                img.putdata([(rnd.randint(0, 255),) * 3 for _ in range(300 * 200)])
                img.save(path)
                self.assertEqual(script.photo_hash(path)[0], int(APP.extract(str(path))[1], 16))



class FakeVision:
    """Вместо MobileCLIP: 512 чисел из самой картинки. Считает вызовы."""
    MODEL_ID = APP.VisionEngine.MODEL_ID

    def __init__(self):
        self.calls = []

    def encode(self, path):
        import numpy as np
        self.calls.append(str(path))
        with Image.open(path) as im:
            v = np.asarray(im.convert("RGB").resize((16, 11)), dtype=np.float32).ravel()[:512]
        v = np.pad(v, (0, 512 - v.size)) - v.mean()
        return (v / max(float(np.linalg.norm(v)), 1e-6)).astype(np.float32).tobytes()


class LauncherTests(unittest.TestCase):
    def run_with(self, codes):
        """Запуск run_panel.sh с поддельным python: он падает с заданными кодами."""
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            (tmp / "bin").mkdir()
            (tmp / "codes").write_text("\n".join(map(str, codes)) + "\n")
            fake = tmp / "bin" / "python"
            fake.write_text(f"""#!/bin/bash
[ "$1" = --version ] && exit 0
echo run >> "{tmp}/runs"
code=$(sed -n "$(wc -l < '{tmp}/runs')p" "{tmp}/codes")
exit "${{code:-0}}"
""")
            fake.chmod(0o755)
            env = {**os.environ, "PATH": f"{tmp / 'bin'}:{os.environ['PATH']}", "HOME": str(tmp), "NEIRO_ROOT": str(tmp),
                   "NEIRO_PHOTOS": str(tmp), "NEIRO_RESTART_DELAY": "0"}
            done = subprocess.run(["bash", str(APP_FILE.parent / "run_panel.sh")], env=env, capture_output=True, text=True, timeout=60)
            return done, len((tmp / "runs").read_text().split())

    def test_crashed_panel_is_started_again_but_not_forever(self):
        done, runs = self.run_with([137, 0])                 # Android убил, потом человек остановил сам
        self.assertEqual((done.returncode, runs), (0, 2))
        self.assertIn("Перезапускаю", done.stdout)
        done, runs = self.run_with([1, 1, 1, 1, 1])
        self.assertEqual((done.returncode, runs), (1, 3))
        done, runs = self.run_with([130, 0])
        self.assertEqual((done.returncode, runs), (130, 1))


class GoldJudgeTests(unittest.TestCase):
    def setUp(self):
        import numpy as np
        r = np.random.default_rng(3)
        self.vecs = r.normal(size=(600, 32)).astype(np.float16)
        gold = self.vecs[:, 0] > 0.8
        self.samples = [([0.0], 10.0 if gold[i] else 8.5 if self.vecs[i, 1] > 0 else 1.0, 1.0, i + 1) for i in range(600)]
        patch = mock.patch.dict(APP.EMB_VECS, {i + 1: v for i, v in enumerate(self.vecs)}, clear=True)
        patch.start()
        self.addCleanup(patch.stop)
        patch = mock.patch.dict(APP.PHONE_VECS, {}, clear=True)
        patch.start()
        self.addCleanup(patch.stop)

    def test_among_equal_scores_the_ones_like_your_gold_come_first(self):
        half = self.samples[:400]
        with mock.patch.object(APP, "GOLD_MIN", 20):
            state = APP.gold_fit(half)
        model = APP.Model({"nets": [], "gold": state})
        items = APP.top_order(model, [{"score": 9.0, "dhash": s[3]} for s in self.samples[400:]])
        gold = {s[3] for s in self.samples if s[1] == 10}
        self.assertGreater(sum(i["dhash"] in gold for i in items[:20]), 14)

    def test_ceiling_is_how_often_a_person_repeats_their_own_answers(self):
        r = random.Random(2)
        rows = [["", old, old if r.random() < 0.8 else 10.0 - old] for old in (9.0, 1.0) * 100]
        rate, error = APP.mirror_rate(rows)
        self.assertAlmostEqual(rate, 0.8, delta=0.06)
        self.assertLess(error, 0.1)
        self.assertGreater(APP.mirror_rate(rows[:40])[1], error)        # мало ответов: погрешность больше
        self.assertEqual(APP.mirror_rate([["", old, old] for old in (9.0, 1.0) * 20]), (1.0, 0.05))
        self.assertIsNone(APP.mirror_rate(rows[:10]))
        self.assertIsNone(APP.mirror_rate([["", 9.0, 9.0]] * 50))

    def test_ceiling_is_higher_than_your_own_repeat(self):
        """Повторный ответ случаен дважды, поэтому модель может угадывать лучше, чем человек повторяет сам себя."""
        self.assertAlmostEqual(APP.mirror_top(0.73), 0.856, places=2)
        self.assertEqual((APP.mirror_top(0.3), APP.mirror_top(0.5), APP.mirror_top(1.0)), (0.5, 0.5, 1.0))
        tops = [APP.mirror_top(r / 100) for r in range(50, 101)]
        self.assertEqual(tops, sorted(tops))
        self.assertTrue(all(top >= r / 100 for r, top in zip(range(50, 101), tops)))
        rows = [["", 9.0, 9.0 if n % 100 < 73 else 1.0] for n in range(200)] + [["", 1.0, 1.0 if n % 100 < 73 else 9.0] for n in range(200)]
        store = {"mirror": rows, "model": {"metrics": {"pairs": 0.9, "check": {"strict": 0.84}}}}
        line = APP.mirror_line(mock.Mock(get=store.get))
        self.assertIn("повторили в 73%", line)
        self.assertIn("около 86%", line)
        self.assertIn("сейчас угадывает 84%: на таких оценках она уже почти у потолка", line)
        store["model"]["metrics"]["check"]["strict"] = 0.78
        self.assertIn("запас ещё около 8 пунктов", APP.mirror_line(mock.Mock(get=store.get)))

    def test_accuracy_is_shown_for_each_grade(self):
        r = random.Random(3)
        y = [10.0, 8.5, 6.0, 1.0] * 300
        rates = APP.level_rates([t + r.gauss(0, 4) for t in y], y)
        self.assertEqual(list(rates), ["🔥", "👍", "👌"])
        self.assertEqual(sorted(rates.values(), reverse=True), list(rates.values()))
        self.assertEqual(APP.level_rates([1.0] * 10, [10.0] * 5 + [1.0] * 5), {})
        self.assertIn("🔥 94%", " ".join(APP.check_lines({"pairs": 0.9, "levels": {"🔥": 0.94}})))

    def test_sure_line_takes_the_widest_top_with_wanted_accuracy(self):
        import numpy as np
        r = np.random.default_rng(5)
        score = r.random(8000)
        good = r.random(8000) < score                                   # шанс честный: балл и есть шанс
        found = APP.sure_line(score, good)
        self.assertGreaterEqual(found["good"], APP.SURE)
        self.assertAlmostEqual(found["score"], 0.92, delta=0.04)        # среди верхних 10% нравятся 95%
        self.assertAlmostEqual(found["share"], float((score >= found["score"]).mean()), delta=0.001)
        wider = [step for step in found["steps"] if step[2] > found["share"]]
        self.assertTrue(wider and all(step[1] < APP.SURE for step in wider))
        weak = APP.sure_line(score, r.random(8000) < score * 0.8)
        self.assertLess(weak["good"], APP.SURE)                         # такой точности нет: самая узкая верхушка и честная цифра
        self.assertEqual(weak["share"], weak["steps"][0][2])
        self.assertIsNone(APP.sure_line(score[:100], good[:100]))

    def test_sure_mode_narrows_itself_when_picked_photos_disappoint(self):
        import numpy as np
        db = sqlite3.connect(":memory:")
        db.execute("CREATE TABLE ratings(dhash TEXT, score REAL, ts REAL, pred REAL, origin TEXT)")
        kept = {}
        store = SimpleNamespace(db=db, get=kept.get, put=kept.__setitem__)
        steps = [[9.0, 0.97, 0.01], [8.5, 0.96, 0.02], [8.0, 0.95, 0.04], [7.0, 0.8, 0.09]]
        sure = {"score": 8.0, "good": 0.95, "share": 0.04, "steps": steps}
        model = SimpleNamespace(d={"metrics": {"top": {"sure": sure}}})
        self.assertEqual(APP.sure_rule(store, model), {"score": 8.0, "good": 0.95, "share": 0.04, "liked": 0, "seen": 0})
        rate = lambda code, score, pred=8.2: db.execute("INSERT INTO ratings VALUES(?,?,?,?,'manual')", (code, score, time.time(), pred))
        for n in range(20):
            rate(f"good{n}", 9.0)
        APP.sure_note(store, [f"good{n}" for n in range(20)] + ["good1", "unrated"])
        self.assertEqual(len(kept["sure_picked"]), 21)
        self.assertEqual(APP.sure_rule(store, model)["score"], 8.0)     # всё понравилось: шире проверенного не берём
        for n in range(3):
            rate(f"bad{n}", 1.0)
        APP.sure_note(store, [f"bad{n}" for n in range(3)])
        rule = APP.sure_rule(store, model)                              # промахи у 8.2: выше 8.5 их не было
        self.assertEqual((rule["score"], rule["liked"], rule["seen"]), (8.5, 20, 23))
        for n in range(30):
            rate(f"worse{n}", 6.0, 8.7)                                 # 👌 это ещё не «вкусно»
        APP.sure_note(store, [f"worse{n}" for n in range(30)])
        self.assertEqual(APP.sure_rule(store, model)["score"], 9.0)
        db.execute("DELETE FROM ratings")
        for n in range(60):
            rate(f"good{n}", 9.0)
        for n in range(15):
            rate(f"top{n}", 1.0, 9.5)                                   # промахи на самом верху
        rule = APP.sure_rule(store, model)
        self.assertEqual(rule["score"], 8.0)                            # 95% нет нигде: берём верхушку, где на деле нравится чаще
        self.assertAlmostEqual(rule["good"], (60 + 0.95 * 40) / (75 + 40), places=3)      # и честно пишем, сколько выходит
        self.assertIsNone(APP.sure_rule(store, SimpleNamespace(d={"metrics": {"top": {"sure": {"line": 70, "good": 0.9}}}})))
        self.assertIsNone(APP.sure_rule(store, None))

    def test_growth_compares_half_of_ratings_with_all_of_them(self):
        import numpy as np
        r = np.random.default_rng(7)
        X = r.normal(size=(1600, 8)).astype(np.float16)
        y = np.where(X[:, 0] * X[:, 1] + X[:, 2] * X[:, 3] > 0, 9.0, 1.0).tolist()      # такой вкус без сотен примеров не понять
        samples = [([0.0], y[i], 1.0, i + 1) for i in range(1600)]
        members = {"emb": {"strict": dict.fromkeys(range(1600), 0.0), "state": {"kern": {"gamma": 1.0, "lam": 0.5}}}}
        with mock.patch.dict(APP.EMB_VECS, {i + 1: v for i, v in enumerate(X)}, clear=True):
            half, whole = APP.growth_rate(samples, y, [1.0] * 1600, [i % 5 for i in range(1600)], members)
            self.assertGreater(whole, half)
            self.assertGreater(half, 0.6)
            members["emb"]["strict"] = dict.fromkeys(range(500), 0.0)
            self.assertIsNone(APP.growth_rate(samples, y, [1.0] * 1600, [i % 5 for i in range(1600)], members))
        text = " ".join(APP.check_lines({"pairs": 0.9, "growth": [0.81, 0.825]}))
        self.assertIn("1.5%", text)
        self.assertNotIn("Рост", " ".join(APP.check_lines({"pairs": 0.9, "growth": [0.83, 0.825]})))

    def test_chance_is_honest_and_never_grows_when_the_score_falls(self):
        r = random.Random(4)
        blind = [r.uniform(0, 10) for _ in range(3000)]
        y = [8.5 if r.random() < p / 10 else 6.0 for p in blind]     # 👌 вкусным не считается
        model = APP.Model({"nets": [], "odds": APP.odds_table(blind, y)})
        chances = [APP.odds(model, p / 10) for p in range(0, 101)]
        self.assertEqual(chances, sorted(chances))
        for p in (2, 5, 8):
            self.assertAlmostEqual(APP.odds(model, p), p / 10, delta=0.09)
        self.assertIsNone(APP.odds(None, 5))

    def test_top_metrics_are_blind_and_show_the_price_of_strictness(self):
        r = random.Random(6)
        y = [s[1] for s in self.samples]
        blind = [max(0, min(10, v + r.gauss(0, 2.5))) for v in y]
        with mock.patch.object(APP, "GOLD_MIN", 40):
            top = APP.top_check(self.samples, y, blind, APP.make_folds(self.samples, 5))
        self.assertGreater(top["p10"], 0.8)
        self.assertGreaterEqual(top["ndcg"], top["before"]["ndcg"] - 0.03)
        fill = [top["strict"][k][0] for k in ("50", "70", "90")]
        self.assertEqual(fill, sorted(fill, reverse=True))
        text = " ".join(APP.check_lines({"pairs": 0.9, "top": top}))
        self.assertIn("P@10", text)
        self.assertIn(f"верхние {top['sure']['share']:.1%}", text)
        self.assertIsNone(APP.top_check(self.samples[:100], y[:100], blind[:100], [0] * 100))

    def test_being_a_reference_photo_gives_no_hint_about_the_answer(self):
        """Лайков среди образцов больше, чем среди всех фото: образцы из проверяемого фолда молчат."""
        import numpy as np
        r = np.random.default_rng(3)
        X = r.normal(size=(300, 12)).astype(np.float32)
        y, fold, marks = np.where(X[:, 0] > 0, 9.0, 1.0), np.arange(300) % 5, np.arange(0, 300, 2)
        for part in range(5):
            own = marks[fold[marks] != part]
            full, clean = (APP.kernel_blind(*APP.head_rows(X, X.mean(0), m, 2.0), m, y, np.ones(300), fold, range(5), (1.0,))[1.0]
                           for m in (marks, own))
            self.assertLess(np.abs(full - clean)[fold == part].max(), 1e-6)

    def test_judge_changes_its_mind_when_the_network_sees_the_photo(self):
        with mock.patch.object(APP, "GOLD_MIN", 40):
            model = APP.Model({"nets": [], "gold": APP.gold_fit(self.samples)})
        known = self.samples[0][3]
        vec = APP.EMB_VECS.pop(known)
        self.assertEqual(model.gold(known), 0.0)
        APP.EMB_VECS[known] = vec
        self.assertNotEqual(model.gold(known), 0.0)

    def test_too_few_gold_photos_do_not_make_a_judge(self):
        with mock.patch.object(APP, "GOLD_MIN", 5000):
            self.assertEqual(APP.gold_fit(self.samples), {})
        items = [{"score": 1.0, "dhash": 1}, {"score": 2.0, "dhash": 2}]
        self.assertEqual([i["score"] for i in APP.top_order(APP.Model({"nets": [], "gold": {}}), items)], [2.0, 1.0])

    def test_scoring_in_batches_gives_the_same_numbers_as_one_by_one(self):
        r = random.Random(5)
        for i in range(0, 600, 2):
            APP.PHONE_VECS[i + 1] = self.vecs[i][:16]
        samples = [([r.random() for _ in range(113)], y, w, h) for _f, y, w, h in self.samples]
        model = APP.train(None, samples=samples, save=False, verbose=False, quick=True)
        self.assertTrue(model.d.get("emb"))
        feats, hashes = [s[0] for s in samples[:90]], [s[3] if i % 3 else None for i, s in enumerate(samples[:90])]
        for one, many in zip([model.predict(f, h) for f, h in zip(feats, hashes)], model.predict_many(feats, hashes)):
            self.assertAlmostEqual(one[0], many[0], places=5)
            self.assertAlmostEqual(one[1], many[1], places=5)
        with mock.patch.object(APP.Model, "predict_many", side_effect=ImportError):       # без numpy: по одному
            items = [{"blob": APP.pack(feats[0]), "dhash": hashes[1]}]
            self.assertNotIn("_guess", next(APP.guess_ahead(model, items)))

    def test_near_copies_share_a_fold(self):
        samples = [(0, 0, 0, h) for h in (1 << 62, 7, (1 << 62) | 0b111, 1 << 40 | 0xFFFF, 7)]
        folds = APP.make_folds(samples, 5)
        self.assertEqual((folds[0], folds[1]), (folds[2], folds[4]))
        self.assertEqual(APP.bit_count(__import__("numpy").asarray([0, 7, 2 ** 64 - 1], dtype="uint64")).tolist(), [0, 3, 64])

    def test_opposite_ratings_of_almost_the_same_photo_are_found(self):
        APP.EMB_VECS[1] = APP.EMB_VECS[2] * 1
        pairs = APP.find_conflicts(self.samples, [9.0, 1.0] + [5.0] * 598)
        self.assertEqual(pairs, [f"{1:016x}", f"{2:016x}"])


class PhoneVectorTests(unittest.TestCase):
    """Нейросеть на телефоне: векторы без Colab, отдельно от векторов Colab."""

    def setUp(self):
        self.reset()
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "JuicyVault"
        make_gallery(self.root)
        self.app = make_app(Path(self.tmp.name), self.root)
        scan_quietly(self.app)
        self.app.vision = FakeVision()

    def tearDown(self):
        self.app.store.db.close()
        self.tmp.cleanup()
        self.reset()

    @staticmethod
    def reset():
        APP.EMB_VECS.clear()
        APP.PHONE_VECS.clear()
        APP.CENTER_VECS.clear()
        APP.DEEP_VECS.clear()
        APP._EMB_COUNT[0] = APP._PHONE_COUNT[0] = APP._DEEP_COUNT[0] = -1

    def index(self, **kw):
        with silence():
            return APP.phone_vector_index(self.app, **kw)

    def test_whole_photo_is_seen_with_head_and_legs(self):
        import numpy as np
        path = self.root / "tall.png"
        tall = Image.new("RGB", (200, 400), (0, 0, 255))
        tall.paste((255, 0, 0), (0, 350, 200, 400))                # «ноги»: вне среднего квадрата
        tall.save(path)
        engine = APP.VisionEngine.__new__(APP.VisionEngine)
        engine.np = np
        red = lambda e: float((e.load(path)[0][0] > 0.9).mean())
        whole = APP.eye(engine, "whole")
        self.assertEqual(whole.load(path).shape, (1, 3, 256, 256))
        self.assertEqual(red(engine), 0.0)
        self.assertAlmostEqual(red(whole), 0.5 * 50 / 400, delta=0.01)
        self.assertFalse(engine.whole)
        self.assertNotEqual(whole.MODEL_ID, engine.MODEL_ID)

    def compared(self, whole_is_better):
        """500 оценок: вкус виден только в одном из двух взглядов."""
        import numpy as np
        rng, store = np.random.default_rng(1), self.app.store
        taste = rng.normal(size=512)
        with store.db:
            store.db.execute("DELETE FROM ratings")
            for i in range(500):
                good, noise, code = rng.normal(size=512), rng.normal(size=512), f"{int(rng.integers(1, 2**62)):016x}"
                score = 9.0 if good @ taste > 0 else 1.0
                feats = [float(v) for v in rng.normal(size=len(APP.extract(str(next(self.root.rglob("*.jpg"))))[0]))]
                store.db.execute("INSERT INTO ratings VALUES(?,?,?,?,?,?,?,?,?,?)", (
                    f"k{i}", code, "", score, APP.pack(feats), 1, time.time(), None, "manual", APP.FEATURE_VERSION))
                center, whole = (noise, good) if whole_is_better else (good, noise)
                for table, vec, name in (("phone_vectors", center, ""), ("whole_vectors", whole, "/whole")):
                    store.db.execute(f"INSERT OR REPLACE INTO {table} VALUES(?,?,?)", (
                        code, vec.astype("float16").tobytes(), APP.VisionEngine.MODEL_ID + name))
        with mock.patch.multiple(APP, VIEW_FROM=100, VIEW_TOP=0), silence():
            self.assertEqual(APP.view_targets(store), {})
            APP.train(store, verbose=False)
        return store

    def test_new_view_is_used_only_if_it_wins_on_your_ratings(self):
        store = self.compared(True)
        check, model = store.get("view_check"), APP.load_model(store)
        self.assertTrue(check["win"] and check["whole"] > check["center"] + 0.1, check)
        self.assertEqual((APP.phone_view(store), model.d["view"], store.get("view_new")), ("whole", "whole", True))
        self.assertGreater(model.d["metrics"]["pairs"], 0.7)
        some = store.db.execute("SELECT dhash,vec FROM whole_vectors LIMIT 1").fetchone()
        self.assertEqual(APP.PHONE_VECS[int(some[0], 16)].tobytes(), some[1])    # прогноз берёт те же векторы
        self.assertIn("фото целиком", APP.model_health(self.app)["text"])
        with silence():
            APP.train(store, quick=True, verbose=False)
        self.assertEqual(APP.phone_view(store), "whole")                         # быстрое обучение вид не меняет

    def test_photos_not_yet_seen_whole_keep_the_opinion_of_the_old_view(self):
        store = self.compared(False)                             # сначала модель на прежнем взгляде
        before = APP.load_model(store)
        self.assertTrue(before.d.get("emb2"))
        code = store.db.execute("SELECT dhash FROM phone_vectors WHERE dhash NOT IN (SELECT value FROM json_each(?)) LIMIT 1",
                                (json.dumps((before.d["emb2"].get("kern") or {}).get("marks", [])),)).fetchone()
        code = (code or store.db.execute("SELECT dhash FROM phone_vectors LIMIT 1").fetchone())[0]
        feats = APP.unpack(store.db.execute("SELECT feats FROM ratings WHERE dhash=?", (code,)).fetchone()[0])
        head = before.phone_score(int(code, 16))
        with store.db:                                           # целиком это фото ещё не посмотрено
            store.db.execute("DELETE FROM whole_vectors WHERE dhash=?", (code,))
        store.put("view_check", {"center": .7, "whole": .8, "n": 500, "rated": 500, "win": True, "ts": 1})
        with mock.patch.multiple(APP, VIEW_FROM=100), silence():
            APP.train(store, verbose=False)
        model = APP.load_model(store)
        self.assertEqual((APP.phone_view(store), model.d["emb2old"]), ("whole", before.d["emb2"]))
        self.assertNotIn(int(code, 16), APP.PHONE_VECS)
        self.assertTrue(model.sees(int(code, 16)))
        base, share = model.predict(feats)[0], before.d["emb2"]["share"]
        self.assertAlmostEqual(model.predict(feats, int(code, 16))[0], APP.clamp((1 - share) * base + share * head), places=3)
        self.assertAlmostEqual(model.predict_many([feats], [int(code, 16)])[0][0], model.predict(feats, int(code, 16))[0], places=3)
        with silence():
            APP.train(store, quick=True, verbose=False)          # следующее обучение прежнего судью не теряет
        self.assertEqual(APP.load_model(store).d["emb2old"], before.d["emb2"])

    def test_after_a_win_all_rated_photos_are_looked_at_before_the_switch(self):
        store = self.app.store
        train_on_gallery(self.app, 20)
        with mock.patch.multiple(APP, VIEW_FROM=10, view_spare=lambda s: 0), silence():
            store.put("view_check", {"center": .7, "whole": .8, "n": 9, "rated": 20, "win": True, "ts": 1})
            left = APP.view_targets(store)
            rated = {r[0] for r in store.db.execute("SELECT dhash FROM ratings")}
            self.assertTrue(rated <= set(left))
            self.assertIn(f"осталось {len(left)}", APP.view_line(store))
            self.assertEqual(APP.choose_view(store, [], [], [], [], [], []), "center")
            self.index()
            self.assertTrue(store.get("view_ready"))
            self.assertEqual(APP.choose_view(store, [], [], [], [], [], []), "whole")

    def test_new_view_that_does_not_help_is_dropped(self):
        store = self.compared(False)
        self.assertFalse(store.get("view_check")["win"])
        self.assertEqual((APP.phone_view(store), store.get("view_new")), ("center", None))
        self.assertIn("оставил как было", APP.view_line(store))

    def test_sample_for_the_new_view_waits_for_usual_work_by_day_and_goes_first_at_night(self):
        store = self.app.store
        train_on_gallery(self.app, 20)
        count = lambda table: store.db.execute(f"SELECT COUNT(*) FROM {table}").fetchone()[0]
        with mock.patch.multiple(APP, VIEW_FROM=10):
            for night, first in ((False, "phone_vectors"), (True, "whole_vectors")):
                with store.db:
                    store.db.execute("DELETE FROM phone_vectors")
                    store.db.execute("DELETE FROM whole_vectors")
                store.put("night", {"stage": "look"} if night else {})
                store.put("view_ready", None)
                rated = len(APP.phone_vector_targets(store)[0])
                left = iter([True] * (rated + 5))
                with mock.patch.object(APP, "portion", return_value=lambda: next(left, False)):
                    made, _rated, rest = self.index()
                self.assertGreater(rest, 0)
                self.assertGreater(count(first), rated if first == "phone_vectors" else 0)
                self.assertEqual(count("whole_vectors") > 0, night)
                self.assertIsNone(store.get("view_ready"))
                self.assertEqual(self.index()[1:], (0, 0))
                self.assertTrue(store.get("view_ready"))
                self.assertEqual(APP.view_targets(store), {})

    def test_vectors_from_the_harvester_go_to_their_own_table(self):
        import base64
        store, folder = self.app.store, Path(self.app.db_path).parent
        rows = [{"h": f"{n:016x}", "net": "emb2", "model": APP.VisionEngine.MODEL_ID + tail, "v": base64.b64encode(b"ab").decode()}
                for n, tail in ((1, ""), (2, "/whole"))]
        (folder / APP.JUDGED_FILE).write_text("".join(json.dumps(r) + "\n" for r in rows), encoding="utf-8")
        self.assertEqual(APP.take_judged(store, folder), 2)
        for table, code in (("phone_vectors", 1), ("whole_vectors", 2)):
            self.assertEqual(store.db.execute(f"SELECT dhash FROM {table}").fetchall(), [(f"{code:016x}",)])

    def test_whole_gallery_is_indexed_rated_first_and_resumed(self):
        train_on_gallery(self.app, 10)
        rated, rest = APP.phone_vector_targets(self.app.store)
        self.assertTrue(rated and rest)
        self.assertEqual(self.index(seconds=-1), (0, len(rated), len(rest)))      # время вышло: ничего не потеряно
        made, left_rated, left_rest = self.index()
        self.assertEqual((made, left_rated, left_rest), (len(rated) + len(rest), 0, 0))
        hashes = {r[0]: r[1] for r in self.app.store.db.execute("SELECT path,dhash FROM photos")}
        first = [hashes.get(p) for p in self.app.vision.calls[:len(rated)]]
        self.assertTrue(all(h is None or h in rated for h in first))
        calls = len(self.app.vision.calls)
        self.assertEqual(self.index(), (0, 0, 0))                                 # повтор ничего не пересчитывает
        self.assertEqual(len(self.app.vision.calls), calls)

    def test_only_new_and_best_photos_are_seen_not_the_whole_gallery(self):
        train_on_gallery(self.app, 10)
        rated, every = APP.phone_vector_targets(self.app.store)
        order = list(every)
        self.app.store.put("scores", {"sv": APP.SCORE_VERSION, "s": {
            p: [float(n), 0, 0] for n, h in enumerate(order[1:]) for p in every[h]}})
        with mock.patch.object(APP, "PHONE_TOP", 3):
            rest = APP.phone_vector_targets(self.app.store)[1]
            self.assertEqual(set(rest), {order[0], *order[-3:]})          # новое без рейтинга и три лучших
            self.index()
            self.assertEqual(APP.phone_vector_targets(self.app.store), ({}, {}))   # дальше вниз по списку не идёт

    def test_deleted_files_do_not_hold_the_places_of_the_living(self):
        store = self.app.store
        train_on_gallery(self.app, 30)
        with mock.patch.multiple(APP, VEC_RATED=12, VEC_RECENT=0):
            queue = list(APP.rated_for_vectors(store, set())[0])
            self.assertGreaterEqual(len(queue), 12)
            gone = set(queue[:8])
            for hsh, paths in APP.rated_for_vectors(store, set())[0].items():
                for path in paths if hsh in gone else ():
                    Path(path).unlink(missing_ok=True)
            again = APP.rated_for_vectors(store, set())[0]
            self.assertFalse(gone & set(again))
            self.assertEqual(len(again), len(queue))             # вместо удалённых пришли другие
            self.assertEqual(APP.rated_for_vectors(store, set(again))[0], {})

    def test_network_joins_the_model_after_a_thousand_rated_photos(self):
        self.assertEqual([APP.vectors_needed(n) for n in (100, 1500, 3000, 9737, 50000)], [300, 500, 1000, 1000, 1000])

    def test_remaining_time_is_said_in_words(self):
        self.assertEqual([APP.how_long(x) for x in (5, 600, 5400, 96000)],
                         ["меньше минуты", "≈10 мин", "≈1 ч 30 мин", "≈26 ч"])

    def test_unreadable_photo_is_marked_and_not_retried_forever(self):
        real, bad = self.app.vision.encode, []

        def encode(path):
            if not bad or str(path) in bad:
                bad.append(str(path))
                raise OSError("битый файл")
            return real(path)
        self.app.vision.encode = encode
        self.index()
        self.assertEqual(len(bad), 1)
        self.assertEqual(self.index(), (0, 0, 0))
        self.assertEqual(len(bad), 1)
        self.assertTrue(all(v.size == 512 for v in APP.phone_vectors(self.app.store).values()))

    def test_ready_vision_embedding_is_reused(self):
        import numpy as np
        path = self.app.store.db.execute("SELECT path FROM photos LIMIT 1").fetchone()[0]
        with self.app.store.db:
            self.app.store.db.execute("INSERT INTO vision_embeddings VALUES(?,1,1,?,?,1)",
                                      (path, np.ones(512, dtype=np.float32).tobytes(), FakeVision.MODEL_ID))
        self.index()
        self.assertNotIn(path, self.app.vision.calls)

    def test_phone_vectors_improve_blind_ranking_and_help_only_without_colab_vector(self):
        import numpy as np
        samples, vecs = PhotoVectorTests.world()
        plain = APP.train(None, verbose=False, samples=samples, save=False)
        APP.PHONE_VECS.update(vecs)
        phone = APP.train(None, verbose=False, samples=samples, save=False)
        self.assertGreater(phone.d["metrics"]["pairs"], plain.d["metrics"]["pairs"] + 0.15)
        probe, known = [0.5] * len(APP.NAMES), samples[0][3]
        self.assertNotEqual(phone.predict(probe, known)[0], phone.predict(probe)[0])
        self.assertEqual(phone.predict(probe, 12345)[0], phone.predict(probe)[0])
        rnd = np.random.default_rng(5)          # векторы Colab: другая нейросеть, другая размерность
        APP.EMB_VECS.update({h: np.concatenate([v, rnd.normal(size=16) * 0.01]) for h, v in vecs.items()})
        both = APP.train(None, verbose=False, samples=samples, save=False)
        self.assertIn("emb", both.d)
        self.assertIn("emb2", both.d)
        with_colab = both.predict(probe, known)[0]
        APP.PHONE_VECS.clear()
        self.assertEqual(both.predict(probe, known)[0], with_colab)               # Colab главнее
        APP.PHONE_VECS.update(vecs)
        APP.EMB_VECS.pop(known)
        self.assertNotEqual(both.predict(probe, known)[0], both.predict(probe)[0])  # иначе работает телефон

    def test_useless_phone_vectors_are_not_used(self):
        import numpy as np
        samples, _ = PhotoVectorTests.world()
        rnd = np.random.default_rng(1)
        APP.PHONE_VECS.update({s[3]: rnd.normal(size=32).astype(np.float32) for s in samples})
        model = APP.train(None, verbose=False, samples=samples, save=False)
        self.assertLessEqual(model.d.get("emb2", {}).get("share", 0.0), 0.2)


class NearLikesTests(unittest.TestCase):
    """Вкус из нескольких «островков»: линейная модель его не видит, сходство с лайками видит."""

    setUp = tearDown = lambda self: PhoneVectorTests.reset()

    @staticmethod
    def islands(count, seed, dim=48):
        """Нравятся группы 0, 1, 2; не нравятся 3, 4, 5, лежащие между ними."""
        import numpy as np
        rng = np.random.default_rng(seed)
        axes = np.linalg.qr(np.random.default_rng(0).normal(size=(dim, dim)))[0]
        a, b = axes[0], axes[1]
        centers = [a, -a, (a + b) * 0, b, -b, (a + b) * 0.7]
        samples, vecs = [], {}
        for _ in range(count):
            group = int(rng.integers(6))
            vec = centers[group] * 1.2 + axes[2] * 0.8 + rng.normal(size=dim) * 0.11
            hsh = int(rng.integers(1, 2 ** 63))
            vecs[hsh] = (vec / np.linalg.norm(vec)).astype(np.float32)
            samples.append((rng.random(len(APP.NAMES)).tolist(), 9.0 if group < 3 else 1.0, 1.0, hsh))
        return samples, vecs

    def test_new_photos_are_ranked_much_better_and_model_survives_storage(self):
        samples, vecs = self.islands(700, 1)
        fresh, more = self.islands(400, 2)
        APP.PHONE_VECS.update({**vecs, **more})

        def quality(model):
            rows = sorted(((model.predict(f, h)[0], t) for f, t, _w, h in fresh), reverse=True)[:80]
            return sum(t > 5 for _p, t in rows) / len(rows)
        model = APP.train(None, quick=True, verbose=False, samples=samples, save=False)
        self.assertIn("kern", model.d["emb2"])
        with mock.patch.object(APP, "kernel_blind", return_value={}):
            linear = APP.train(None, quick=True, verbose=False, samples=samples, save=False)
        self.assertGreater(quality(model), 0.9)
        self.assertGreater(quality(model), quality(linear) + 0.1)
        stored = json.dumps(model.d, default=lambda _cache: None)
        self.assertLess(len(stored), 3_000_000)          # в модели лежат номера фото, а не сами векторы
        self.assertAlmostEqual(quality(APP.Model(json.loads(stored))), quality(model), places=2)
        probe = fresh[0]
        APP.PHONE_VECS.clear()
        APP.PHONE_VECS[probe[3]] = more[probe[3]]         # образцы пропали: работает линейная часть
        self.assertTrue(0 <= APP.Model(model.d).predict(probe[0], probe[3])[0] <= 10)

    def test_series_copies_do_not_fake_the_quality(self):
        import numpy as np
        rng = np.random.default_rng(3)
        rows, y = [], []
        for _ in range(100):                              # случайный вкус, но каждая серия из 5 почти одинаковых кадров
            base, like = rng.normal(size=48), rng.random() > 0.5
            for _k in range(5):
                rows.append(base + rng.normal(size=48) * 0.05)
                y.append(9.0 if like else 1.0)
        X = np.stack(rows)
        fold = rng.integers(0, 5, 500)                    # кадры серии попали в разные фолды
        strict = APP.series_folds(X, fold)
        self.assertTrue(all(len(set(strict[at:at + 5])) == 1 for at in range(0, 500, 5)))
        samples = [([], t, 1.0, h) for h, t in enumerate(y, 1)]
        found = APP.emb_fit(samples, y, [1.0] * 500, fold.tolist(), [0, 1, 2, 3, 4], True, [5.0] * 500,
                            vectors={h: v for h, v in enumerate(X, 1)})
        self.assertIsNone(found)                          # вкуса здесь нет, узнавать соседний кадр не засчитывается

    def test_two_networks_work_together_only_if_it_helps(self):
        rng = random.Random(2)
        y = [9.0 if i % 2 else 1.0 for i in range(600)]
        noisy = lambda: {"strict": {i: min(10, max(0, y[i] + rng.gauss(0, 4))) for i in range(600)}}
        one, two = noisy(), noisy()
        found = APP.both_fit(one, two, y, [1.0] * 600, [5.0] * 600)
        self.assertTrue(0.2 <= found["w"] <= 0.8)
        self.assertIsNone(APP.both_fit(one, one, y, [1.0] * 600, [5.0] * 600))

    def test_quick_training_keeps_the_big_model(self):
        """Быстрое дообучение обновляет «зрение» на всех оценках и не выбрасывает полную модель."""
        samples, vecs = self.islands(500, 1)
        with tempfile.TemporaryDirectory() as tmp:
            store = APP.Store(Path(tmp) / "c.db")
            with store.db:
                for i, (feats, score, _w, hsh) in enumerate(samples):
                    store.db.execute("INSERT INTO ratings VALUES(?,?,?,?,?,?,?,?,?,?)", (
                        f"k{i}", f"{hsh:016x}", "", score, APP.pack(feats), 1, time.time(), None, "manual",
                        APP.FEATURE_VERSION))
                    store.db.execute("INSERT INTO phone_vectors VALUES(?,?,?)", (
                        f"{hsh:016x}", vecs[hsh].astype("float16").tobytes(), APP.VisionEngine.MODEL_ID))
            self.assertIsNone(APP.refresh_heads(store))   # полной модели ещё нет
            APP.train(store, verbose=False)
            before = store.get("model")
            store.db.execute("UPDATE ratings SET score=10-score")
            self.assertIsNotNone(APP.refresh_heads(store))
            after = store.get("model")
            store.db.close()
        self.assertEqual(before["nets"], after["nets"])
        self.assertEqual(before["emb2"]["share"], after["emb2"]["share"])
        self.assertGreater(after["stamp"], before["stamp"])
        feats, score, _w, hsh = samples[0]
        self.assertNotEqual(APP.Model(before).phone_score(hsh) > 5, APP.Model(after).phone_score(hsh) > 5)

    def test_fixed_ratings_move_the_scale_without_full_training(self):
        """12% оценок нажаты случайно. Исправили подозрительные: шкала выросла сразу, а сама себя она не завышает."""
        samples, vecs = self.islands(700, 1)
        rng = random.Random(3)
        wrong = {hsh for _f, _s, _w, hsh in samples if rng.random() < 0.12}
        truth = {hsh: score for _f, score, _w, hsh in samples}
        with tempfile.TemporaryDirectory() as tmp:
            store = APP.Store(Path(tmp) / "c.db")
            self.addCleanup(store.db.close)
            with store.db:
                for i, (feats, score, _w, hsh) in enumerate(samples):
                    store.db.execute("INSERT INTO ratings VALUES(?,?,?,?,?,?,?,?,?,?)", (
                        f"k{i}", f"{hsh:016x}", "", 10 - score if hsh in wrong else score, APP.pack(feats), 1, time.time() - 50, None, "manual", APP.FEATURE_VERSION))
                    store.db.execute("INSERT INTO phone_vectors VALUES(?,?,?)", (f"{hsh:016x}", vecs[hsh].astype("float16").tobytes(), APP.VisionEngine.MODEL_ID))
            APP.train(store, verbose=False)
            first = store.get("progress")
            self.assertEqual(len(first), 1)
            asked = store.get("suspects")[:60]
            self.assertGreater(sum(int(h, 16) in wrong for h in asked), 30)          # среди подозрительных в основном промахи
            self.assertEqual(APP.doubted(store), {int(h, 16) for h in store.get("suspects")})
            self.assertIsNotNone(APP.refresh_heads(store))                          # оценки те же: шкала стоит
            same = store.get("progress")[-1]
            self.assertLess(abs(same["pairs"] - first[0]["pairs"]), 0.02)
            with store.db:
                for h in asked:
                    store.db.execute("UPDATE ratings SET score=? WHERE dhash=?", (truth[int(h, 16)], h))
            store.put("confirmed", asked)
            self.assertFalse(APP.doubted(store) & {int(h, 16) for h in asked})      # перепроверенным модель верит полностью
            model = APP.refresh_heads(store)
            last = store.get("progress")[-1]
            self.assertGreater(last["pairs"], first[0]["pairs"] + 0.02)
            self.assertAlmostEqual(model.d["metrics"]["check"]["strict"], last["pairs"], places=3)
            self.assertFalse(set(store.get("suspects")) & set(asked))               # спрашиваем дальше уже других
            store.db.execute("INSERT INTO ratings SELECT 'new',?,path,1,feats,session,ts,pred,origin,ver FROM ratings LIMIT 1", (f"{1 << 40:016x}",))
            self.assertIsNotNone(APP.refresh_heads(store))                          # новое фото, которого полное обучение не видело
            self.assertEqual(store.get("progress")[-1]["n"], 701)
            with mock.patch.object(APP, "shoot_folds", lambda _s, _rows, folds: (folds, False)):
                self.assertIsNotNone(APP.refresh_heads(store))                      # съёмки не разделить: шкала всё равно считается
            self.assertEqual(len(store.get("progress")), 5)
            self.assertLess(abs(store.get("progress")[-1]["pairs"] - store.get("progress")[-2]["pairs"]), 0.05)

    def test_doubted_ratings_weigh_less_only_in_the_final_model(self):
        import numpy as np
        rng = np.random.default_rng(5)
        X = rng.normal(size=(600, 40))
        y = [9.0 if row[0] > 0 else 1.0 for row in X]
        odd = [n for n in range(600) if X[n][1] > 1.4]
        for n in odd:
            y[n] = 10 - y[n]
        samples = [([], t, 1.0, h) for h, t in enumerate(y, 1)]
        fit = lambda soft: APP.emb_fit(samples, y, [1.0] * 600, [n % 5 for n in range(600)], [0, 1, 2, 3, 4], True, [5.0] * 600,
                                       vectors={h: v for h, v in enumerate(X, 1)}, soft=soft)
        plain, soft = fit(()), fit({n + 1 for n in odd})
        self.assertEqual(plain["strict"], soft["strict"])                           # проверка вслепую не подыгрывает
        vecs, codes = {h: v for h, v in enumerate(X, 1)}, [n + 1 for n in odd]
        want = np.asarray([X[n][0] > 0 for n in odd])
        gap = lambda found: (lambda own: own[want].mean() - own[~want].mean())(
            np.asarray(APP.Model({"nets": []})._heads(found["state"], "emb2", vecs, codes)))
        self.assertGreater(gap(soft), gap(plain) + 0.5)                             # промахи меньше сбивают итоговый балл

    def test_tags_only_hint_when_the_network_saw_the_photo(self):
        model = mock.Mock(predict=lambda *_a: (5.0, 0.0))
        got = []
        for sees in (True, False):
            model.sees = lambda _h, s=sees: s
            item = {"blob": APP.pack([0.0] * len(APP.NAMES)), "dhash": 7}
            with mock.patch.dict(APP.TAG_ADJUST, {7: 1.0}):
                APP.apply_model(model, item)
            got.append(item["score"])
        self.assertEqual(got, [5.0 + APP.TAG_HELP, 6.0])


class QuickLearningTests(unittest.TestCase):
    """Честная проверка по съёмкам и поправка баллов сразу после вашей оценки."""

    def setUp(self):
        import numpy as np
        PhoneVectorTests.reset()
        self.addCleanup(PhoneVectorTests.reset)
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.store = APP.Store(Path(self.tmp.name) / "c.db")
        self.addCleanup(self.store.db.close)
        rng = np.random.default_rng(1)
        self.shoots = rng.normal(size=(100, 32))
        self.vecs = {n + 1: (self.shoots[n // 5] + rng.normal(size=32) * 0.1).astype(np.float16) for n in range(500)}
        for vec in self.vecs.values():
            vec /= np.linalg.norm(vec)

    def rate(self, codes, score, ts, origin="manual"):
        with self.store.db as db:
            db.executemany("INSERT OR REPLACE INTO ratings(fkey,dhash,path,score,feats,session,ts,pred,origin,ver) VALUES(?,?,?,?,?,1,?,5,?,?)",
                           [(f"k{c}", f"{c:016x}", f"/p/{c}.jpg", score, APP.pack([0.0] * len(APP.NAMES)), ts, origin, APP.FEATURE_VERSION)
                            for c in codes])

    def model(self, stamp=100.0, **extra):
        return SimpleNamespace(d={"stamp": stamp, "emb": {"share": 0.9, "w": [0] * 32, "mean": [0.0] * 32}, **extra},
                               predict_many=lambda feats, hashes: [(7.0, 0.0)] * len(hashes))

    def test_one_shoot_is_checked_as_a_whole_for_every_part_of_the_model(self):
        with self.store.db as db:
            db.executemany("INSERT INTO photo_vectors VALUES(?,?,?)", [(f"{n:016x}", v.tobytes(), APP._big_module().MODEL_ID) for n, v in self.vecs.items()])
        samples = [([0.0], 8.5 if n % 2 else 1.0, 1.0, n + 1) for n in range(500)]
        folds = [(n * 7 + n // 5) % 5 for n in range(500)]   # кадры одной съёмки разложены по разным частям
        strict, done = APP.shoot_folds(self.store, samples, folds)
        self.assertTrue(done)
        self.assertTrue(all(len(set(strict[at:at + 5])) == 1 for at in range(0, 500, 5)))
        self.assertEqual(set(strict), set(range(5)))
        with self.store.db as db:                            # непохожие кадры, но с одной страницы сайта
            db.executemany("INSERT INTO photo_shoot VALUES(?,?)", [(f"{n + 1:016x}", f"page{n // 10}") for n in range(500)])
        self.rate(range(1, 501), 9.0, 50)
        strict, done = APP.shoot_folds(self.store, samples, folds)
        self.assertTrue(done and all(len(set(strict[at:at + 10])) == 1 for at in range(0, 500, 10)))
        self.assertEqual(APP.shoot_folds(self.store, samples[:200], folds[:200]), (folds[:200], False))       # мало фото: как раньше

    def test_neighbours_of_a_rated_photo_move_at_once(self):
        APP.EMB_VECS.update(self.vecs)
        model = self.model()
        self.assertEqual(APP.Fresh(model, self.store).sides, {})               # новых оценок нет
        self.rate([1, 2], 1.0, 200)                                            # 👎 двум кадрам первой съёмки
        self.rate([11], 10.0, 210)
        self.rate([21], 1.0, 90)                                               # эта оценка уже была в обучении
        self.rate([31], 1.0, 220, "import")                                    # папки целиком сюда не берём
        fresh = APP.Fresh(model, self.store)
        self.assertEqual((fresh.count, fresh.last), (3, 210))
        moves = fresh.shifts(range(1, 501))
        self.assertLess(moves[3], -3)
        self.assertGreater(moves[13], 1.2)
        self.assertLess(max(abs(moves[n]) for n in range(41, 501)), 0.9)       # чужие съёмки почти не тронуты
        self.assertLess(abs(moves[33]), 0.9)
        model.d.update(stamp=300.0, until=205)                                  # обучение началось до последней оценки, а кончилось после
        self.assertEqual(APP.Fresh(model, self.store).count, 1)

    def test_rating_from_a_photo_seen_after_the_panel_started(self):
        self.rate([1], 1.0, 200)
        with self.store.db as db:
            db.execute("INSERT INTO photo_vectors VALUES(?,?,?)", (f"{1:016x}", self.vecs[1].tobytes(), "m"))
        fresh = APP.Fresh(self.model(), self.store)
        self.assertEqual(fresh.count, 1)
        APP.EMB_VECS[2] = self.vecs[2]
        self.assertLess(fresh.shifts([2, 999])[2], -2)

    def test_fast_network_judges_the_harvest_even_if_the_model_does_without_it(self):
        scout = {"share": 0.7, "w": [0.0]}
        data = {"emb": {"share": 0.9}, "scout": scout}
        self.assertIs(APP.judge_model(data, "emb2")["emb2"], scout)
        self.assertIs(APP.judge_model(data, "emb"), data)
        own = {**data, "emb2": {"share": 0.4}}
        self.assertIs(APP.judge_model(own, "emb2"), own)

    def test_accuracy_of_different_checks_is_not_compared(self):
        row = lambda ts, pairs, **kw: {"ts": ts, "n": 9, "acc": .8, "pairs": pairs, "quick": False, **kw}
        self.store.put("train_history", [row(1, .92), row(2, .91), {**row(3, .5), "quick": True}])
        self.assertEqual((len(APP.full_runs(self.store)), APP.strict_note(self.store)), (2, ""))
        self.store.put("train_history", [row(1, .92), row(2, .91), row(4, .8, check=2)])
        self.assertEqual([p["ts"] for p in APP.full_runs(self.store)], [4])
        self.assertIn("не значит, что она поглупела", APP.strict_note(self.store))
        self.assertEqual([APP.full_gap(n) for n in (100, 2000, 5000, 20000)], [60, 60, 150, 300])


class DeepEyesTests(unittest.TestCase):
    """Подробности из глубины сильной нейросети: просмотр, хранение, обучение, прежний судья для остальных фото."""

    def setUp(self):
        PhoneVectorTests.reset()
        self.addCleanup(PhoneVectorTests.reset)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir, self.big = Path(tmp.name), APP._big_module()

    def store(self, name="c.db"):
        store = APP.Store(self.dir / name)
        self.addCleanup(store.db.close)
        return store

    def test_installed_file_learns_details_without_a_new_download(self):
        file, tail = self.dir / "v.onnx", self.big.DEEP_TAIL
        file.write_bytes(b"x" * 50)
        file.with_suffix(".speed.json").write_text('{"key": ["1.2", 8, 50, []], "threads": 4}')
        self.big.deepen(file, 50)
        self.assertEqual(file.read_bytes(), b"x" * 50 + tail)
        self.assertEqual(json.loads(file.with_suffix(".speed.json").read_text())["key"][2], 50 + len(tail))      # скорость заново не меряем
        self.big.deepen(file, 50)
        self.assertEqual(file.read_bytes(), b"x" * 50 + tail)
        file.write_bytes(b"x" * 50 + tail[:9])                # Android закрыл Termux посреди записи
        self.big.deepen(file, 50)
        self.assertEqual(file.read_bytes(), b"x" * 50 + tail)
        for strange in (b"x" * 49, b"x" * 500):               # другой файл не трогаем
            file.write_bytes(strange)
            self.big.deepen(file, 50)
            self.assertEqual(file.read_bytes(), strange)
        self.assertEqual(self.big.DEEP_FILE.stat().st_size, 2 * self.big.DEEP * 1024)

    def test_answer_is_the_same_vector_and_details_after_it(self):
        import numpy as np
        rnd, eye = np.random.default_rng(0), self.big.BigVision.__new__(self.big.BigVision)
        vec, layer = rnd.normal(size=(1, 768)).astype(np.float32), rnd.normal(size=(257, 1, 1024)).astype(np.float32)
        answers = [vec]
        eye.np, eye.name, eye.session = np, "x", SimpleNamespace(run=lambda *_a: answers)
        eye.deep = np.fromfile(self.big.DEEP_FILE, dtype=np.float16).reshape(256, 1024).T.astype(np.float32) * self.big.DEEP_GAIN
        plain = eye.infer(None)
        answers.append(layer)
        both = eye.infer(None)
        self.assertEqual((len(plain), len(both), both[:1536]), (1536, APP.DEEP_BYTES, plain))
        short, deep = APP.split_strong(both)
        self.assertEqual((short, APP.split_strong(plain)), (plain, (plain, b"")))
        self.assertLess(np.linalg.norm(np.frombuffer(deep, dtype=np.float16)), self.big.DEEP_GAIN + 0.01)

    def test_known_photos_are_seen_again_only_at_night(self):
        root = self.dir / "JuicyVault"
        make_gallery(root)
        app = make_app(self.dir, root)
        self.addCleanup(app.store.db.close)
        scan_quietly(app)
        train_on_gallery(app, 14)
        job = SimpleNamespace(act="scores", folder=None, label=None, scope=None, count=None, threshold=0)
        plain, eye = FakeBig(), FakeBig()
        eye.deep, one = True, eye.encode
        eye.encode = lambda path: one(path) + b"\x00\x3c" * 256
        count = lambda table: app.store.db.execute(f"SELECT COUNT(*) FROM {table} WHERE length(vec)>0").fetchone()[0]
        with silence():
            APP.run_job(app, job)
            seen = APP.big_vector_index(app, plain)[0]
            self.assertEqual((count("photo_vectors"), count("deep_vectors")), (seen, 0))
            self.assertEqual(APP.big_vector_index(app, eye), (0, 0, 0))              # днём телефон не занимаем
            app.store.put("night", {"stage": "look"})
            self.assertEqual(APP.big_vector_index(app, plain)[1:], (0, 0))           # файл без подробностей: пересматривать незачем
            rated, rest = APP.deep_targets(app.store)
            self.assertTrue(rated and rest)
            APP.big_vector_index(app, eye)
            self.assertEqual(eye.seen[:len(rated)], [paths[0] for paths in rated.values()])      # сначала то, на чём учимся
            self.assertEqual(APP.big_vector_index(app, eye), (0, 0, 0))
        self.assertEqual(APP.deep_targets(app.store), ({}, {}))
        self.assertEqual(count("deep_vectors"), count("photo_vectors"))
        APP.emb_vectors(app.store)
        some = next(iter(APP.DEEP_VECS))
        self.assertEqual((some in APP.EMB_DEEP, len(APP.EMB_DEEP[some]), len(APP.EMB_VECS[some])), (True, 1024, 768))
        self.assertIsNone(APP.EMB_DEEP.get(5))

    def taste(self, store, count=420, blind=40, hint=0.02):
        """Вкус виден только в подробностях. У последних blind фото подробностей нет."""
        import numpy as np
        rnd = np.random.default_rng(4)
        vec, deep = rnd.normal(size=(count, 768)), rnd.normal(size=(count, 256))
        vec /= np.linalg.norm(vec, axis=1, keepdims=True)
        taste = deep[:, :3].sum(1)
        deep[:, :3] *= 6
        deep *= 2.5 / np.linalg.norm(deep, axis=1, keepdims=True)
        vec[:, 0] += hint * taste                             # в обычном векторе только слабый намёк
        with store.db as db:
            for n in range(count):
                h = f"{n + 1:016x}"
                db.execute("INSERT INTO photo_vectors VALUES(?,?,?)", (h, vec[n].astype(np.float16).tobytes(), self.big.MODEL_ID))
                db.execute("INSERT INTO ratings(fkey,dhash,path,score,feats,session,ts,pred,origin,ver) VALUES(?,?,?,?,?,1,?,5,'manual',?)",
                           (f"k{n}", h, f"/p/{n}.jpg", 9.0 if taste[n] > 0 else 1.0,
                            APP.pack(rnd.normal(size=len(APP.NAMES)).tolist()), 100 + n, APP.FEATURE_VERSION))
                if n < count - blind:
                    db.execute("INSERT INTO deep_vectors VALUES(?,?,0)", (h, deep[n].astype(np.float16).tobytes()))
        return taste

    def test_model_moves_to_details_when_they_help_and_keeps_the_old_judge(self):
        import numpy as np
        store = self.store()
        taste = self.taste(store)
        with silence():
            with mock.patch.object(APP, "deep_targets", lambda _s: ({n: [] for n in range(99)}, {})):
                first = APP.train(store, verbose=False)       # оценённые ещё не досмотрены: учимся как раньше
            self.assertFalse(store.get("deep") or (first.d.get("emb") or {}).get("deep"))
            self.assertIn("установите сильную нейросеть", APP.deep_line(store))
            store.put("model", {**first.d, "emb": first.d.get("emb") or self.old_judge(store)})
            model = APP.train(store, verbose=False)
        emb = model.d["emb"]
        self.assertTrue(store.get("deep") and emb["deep"] and store.get("deep_check")["win"])
        self.assertEqual((len(emb["w"]), len(emb["old"]["w"]), emb["n"]), (1024, 768, 380))
        self.assertNotIn("old", emb["old"])
        feats, hashes = [[0.0] * len(APP.NAMES)] * 420, list(range(1, 421))
        APP.emb_vectors(store)
        many = [score for score, _doubt in model.predict_many(feats, hashes)]
        self.assertGreater(np.corrcoef(many[:380], taste[:380])[0, 1], 0.6)
        self.assertTrue(all(v is not None for v in model._strong(hashes)))                      # и тех, у кого подробностей нет
        for n in (1, 420):
            self.assertAlmostEqual(model.predict(feats[0], n)[0], many[n - 1], places=4)
        self.assertIn("подробности", APP.deep_line(store))
        with silence():
            again = APP.refresh_heads(store)                  # быстрое дообучение ничего не теряет
        self.assertTrue(again.d["emb"]["deep"] and again.d["emb"]["old"] and store.get("deep"))
        fresh_rating = ("UPDATE ratings SET score=1, ts=? WHERE dhash=?", (again.d["stamp"] + 5, f"{400:016x}"))
        with store.db as db:
            db.execute(*fresh_rating)
        self.assertEqual(APP.Fresh(again, store).count, 1)    # правка фото без подробностей тоже учит сразу
        APP.save_model(store, {**first.d})                    # вернули вечернюю модель: и глаза прежние
        self.assertFalse(store.get("deep"))

    @staticmethod
    def old_judge(store):
        import numpy as np
        APP.emb_vectors(store)
        rows = sorted(APP.EMB_VECS)
        state = APP.head_state(np.stack([APP.EMB_VECS[h] for h in rows]).astype(np.float64), np.linspace(1, 9, len(rows)),
                               np.ones(len(rows)), rows, 800.0, None)
        return {**state, "share": 0.5, "mood": {}}

    def test_details_that_do_not_help_are_not_used(self):
        store = self.store()
        self.taste(store, hint=0.2)
        with store.db as db:                                  # подробности перепутаны между фото
            rows = db.execute("SELECT dhash,vec FROM deep_vectors ORDER BY dhash").fetchall()
            db.executemany("UPDATE deep_vectors SET vec=? WHERE dhash=?", [(v, h) for (h, _v), (_h, v) in zip(rows, rows[7:] + rows[:7])])
        with silence():
            APP.train(store, verbose=False)
        self.assertFalse(store.get("deep"))
        self.assertFalse(store.get("deep_check")["win"])
        self.assertIn("оставил как было", APP.deep_line(store))

    def test_harvest_judge_uses_and_hands_over_details(self):
        import base64
        import numpy as np
        seen, judge = [], APP.Judge.__new__(APP.Judge)
        judge.net, judge.guard, judge.fresh, judge.engine = "emb", threading.Lock(), None, SimpleNamespace(MODEL_ID="m")
        judge.model = SimpleNamespace(predict=lambda _f, h: (len(APP.EMB_DEEP.get(h, [])) + len(APP.EMB_VECS[h]), seen.append(h)))
        vec = np.arange(1024, dtype=np.float16)
        APP.DEEP_VECS[8] = vec[:256]
        self.assertEqual(judge.weigh([], f"{7:016x}", vec)[0], 1792)
        self.assertEqual(judge.weigh([], f"{7:016x}", vec[:768])[0], 768)            # сеть без подробностей
        self.assertEqual((7 in APP.EMB_VECS, list(APP.DEEP_VECS)), (False, [8]))     # чужого в таблицах не осталось
        row = judge.weigh([], f"{7:016x}", vec)[1]
        store = self.store()
        (self.dir / APP.JUDGED_FILE).write_text(json.dumps(row) + "\n", encoding="utf-8")
        self.assertEqual(APP.take_judged(store, self.dir), 1)
        self.assertEqual(store.db.execute("SELECT vec FROM photo_vectors").fetchone()[0], vec[:768].tobytes())
        self.assertEqual(store.db.execute("SELECT vec FROM deep_vectors").fetchone()[0], vec[768:].tobytes())
        self.assertEqual(base64.b64decode(row["v"]), vec.tobytes())


class ThirdEyesTests(unittest.TestCase):
    """Третья нейросеть: поправляет готовый балл, смотрит сначала оценённое, без неё всё работает как раньше."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.dir, self.big = Path(self.tmp.name), APP._big_module()
        for known in (APP.EMB_VECS, APP.DEEP_VECS, APP.PHONE_VECS, APP.THIRD_VECS):
            known.clear()
            self.addCleanup(known.clear)

    def store(self, name="c.db"):
        store = APP.Store(self.dir / name)
        self.addCleanup(store.db.close)
        return store

    CODES = [(n + 1) * 0x9E3779B97F4A7C15 % 2 ** 64 for n in range(460)]           # непохожие отпечатки: иначе всё одна серия

    def taste(self, store, count=460, blind=60, useful=True):
        """Половину вкуса видит сильная нейросеть, другую только третья. Последние blind фото она не смотрела."""
        import numpy as np
        rnd = np.random.default_rng(6)
        vec, look = rnd.normal(size=(count, 768)), rnd.normal(size=(count, 320))
        vec[:, 0] *= 20
        look[:, 0] *= 12
        taste = vec[:, 0] / 20 + look[:, 0] / 12 * useful
        vec /= np.linalg.norm(vec, axis=1, keepdims=True)
        look /= np.linalg.norm(look, axis=1, keepdims=True)
        with store.db as db:
            for n in range(count):
                h = f"{self.CODES[n]:016x}"
                db.execute("INSERT INTO photo_vectors VALUES(?,?,?)", (h, vec[n].astype(np.float16).tobytes(), self.big.MODEL_ID))
                db.execute("INSERT INTO ratings(fkey,dhash,path,score,feats,session,ts,pred,origin,ver) VALUES(?,?,?,?,?,1,?,5,'manual',?)",
                           (f"k{n}", h, f"/p/{n}.jpg", 9.0 if taste[n] > 0 else 1.0,
                            APP.pack(rnd.normal(size=len(APP.NAMES)).tolist()), 100 + n, APP.FEATURE_VERSION))
                if n < count - blind:
                    db.execute("INSERT INTO third_vectors VALUES(?,?,?)", (h, look[n].astype(np.float16).tobytes(), self.big.THIRD_ID))
        return taste

    def test_files_fit_the_network(self):
        import numpy as np
        look = np.fromfile(self.big.THIRD_LOOK, dtype="<f2").reshape(5, 65, 1536)
        self.assertTrue(np.isfinite(look).all())
        head, _rest = self.big.load_recipe(self.big.THIRD_RECIPE)
        self.assertLess(head["source_size"], 372e6)                                # качаем только зрительную часть
        eye = self.big.ThirdVision.__new__(self.big.ThirdVision)
        look = look.astype(np.float32)
        answer = [np.random.default_rng(n).normal(size=(1, 768)).astype(np.float32) * (n + 1) for n in range(10)]
        eye.np, eye.name, eye.middle, eye.look = np, "x", look[:, 0], look[:, 1:]
        eye.session = SimpleNamespace(run=lambda *_a: answer)
        vec = np.frombuffer(eye.infer(None), dtype=np.float16)
        first = np.concatenate([a[0] / np.linalg.norm(a) for a in answer[:2]]) / 2 ** 0.5
        self.assertEqual(vec.size, self.big.THIRD_DIM)
        np.testing.assert_allclose(vec[:64], look[0, 1:] @ (first - look[0, 0]), atol=2e-3)
        answer[3] = answer[3] * float("nan")
        self.assertRaises(RuntimeError, eye.infer, None)

    def test_whole_photo_is_shown_to_the_network(self):
        import numpy as np
        from PIL import Image
        photo = Image.new("RGB", (100, 300), "white")
        photo.paste((0, 0, 0), (0, 0, 100, 40))                                    # голова у верхнего края
        photo.save(self.dir / "a.png")
        eye = self.big.ThirdVision.__new__(self.big.ThirdVision)
        eye.np = np
        x = eye.load(self.dir / "a.png")
        self.assertEqual((x.shape, x.dtype), ((1, 3, 224, 224), np.float32))
        self.assertLess(x[0, :, 5].max(), -0.9)
        self.assertGreater(x[0, :, 200].min(), 0.9)

    def test_model_listens_to_the_third_network_where_it_looked(self):
        import numpy as np
        store = self.store()
        taste = self.taste(store)
        with silence():
            model = APP.train(store, verbose=False)
        third, check = model.d["third"], store.get("third_check")
        self.assertTrue(0 < third["share"] <= APP.THIRD_SHARE and check["win"] and check["after"] > check["before"])
        self.assertEqual((len(third["w"]), third["n"], model.d["metrics"]["third"]), (320, 400, third["share"]))
        feats, hashes = [[0.0] * len(APP.NAMES)] * 460, self.CODES
        without = APP.Model({key: value for key, value in model.d.items() if key != "third"})
        many, plain = ([score for score, _doubt in m.predict_many(feats, hashes)] for m in (model, without))
        self.assertEqual(many[400:], plain[400:])                                  # эти она не видела
        self.assertGreater(np.corrcoef(many[:400], taste[:400])[0, 1], np.corrcoef(plain[:400], taste[:400])[0, 1] + 0.01)
        for n in (1, 460):
            self.assertAlmostEqual(model.predict(feats[0], self.CODES[n - 1])[0], many[n - 1], places=4)
        self.assertEqual(set(APP.eyes_state(store, model)), {"emb", "third"})
        self.assertIn("Третья нейросеть проверяет лучших", APP.third_line(store))
        self.assertAlmostEqual(sum(part for _name, part, _color in APP.deciders(model.d)), 100, delta=3)
        self.assertIn("третья", [name for name, _part, _color in APP.deciders(model.d)])
        with silence():
            again = APP.refresh_heads(store)                                       # быстрое дообучение её не теряет
        self.assertEqual((again.d["third"]["share"], again.d["third"]["n"]), (third["share"], 400))
        strict = again.d["metrics"]["check"]["strict"]
        self.assertAlmostEqual(strict, model.d["metrics"]["check"]["strict"], delta=0.03)      # и шкала считается вместе с ней
        APP.THIRD_VECS.clear()                                                     # сборщик её векторов не держит
        self.assertEqual(again.predict(feats[0], self.CODES[0]), APP.Model({k: v for k, v in again.d.items() if k != "third"}).predict(feats[0], self.CODES[0]))

    def test_training_is_the_same_without_third_vectors(self):
        store = self.store()
        self.taste(store, blind=460)
        with silence():
            model = APP.train(store, verbose=False)
        self.assertNotIn("third", model.d)
        self.assertEqual((model.d["metrics"]["third"], store.get("third_check")), (0.0, None))

    def gallery(self):
        root = self.dir / "JuicyVault"
        make_gallery(root)
        app = make_app(self.dir, root)
        self.addCleanup(app.store.db.close)
        scan_quietly(app)
        train_on_gallery(app, 14)
        with silence():
            APP.run_job(app, self.job("scores"))
        return app

    @staticmethod
    def job(act):
        return SimpleNamespace(act=act, folder=None, label=None, scope=None, count=None, threshold=0)

    def test_rated_photos_go_first_and_nothing_is_seen_twice(self):
        app, seen = self.gallery(), []

        def encode(path):
            seen.append(str(path))
            if len(seen) == 2:
                raise OSError("битый файл")
            return b"\x00\x3c" * 320
        eye = SimpleNamespace(encode=encode)
        rated, top = APP.big_vector_targets(app.store, third=True)
        self.assertEqual(len(rated), 14)                                           # все оценённые, не выборка
        self.assertTrue(top)
        with silence():
            made, left_rated, left_top = APP.third_vector_index(app, eye)
            self.assertEqual((made, left_rated, left_top), (len(rated) + len(top) - 1, 0, 0))
            self.assertEqual(APP.third_vector_index(app, eye), (0, 0, 0))
        self.assertEqual(seen[:14], [paths[0] for paths in rated.values()])
        self.assertEqual(len(APP.third_vectors(app.store)), made)

    def test_strong_network_waits_until_the_third_has_seen_the_ratings(self):
        app, store, left, strong = self.gallery(), None, [(600, 5, 9), (40, 0, 3), (3, 0, 0)], []
        store = app.store
        store.put("model", {**store.get("model"), "full": True})
        here = self.dir / "net.onnx"
        here.write_bytes(b"1")
        with silence(), mock.patch.object(self.big, "third_path", lambda: here), mock.patch.object(self.big, "model_path", lambda: here), \
                mock.patch.object(APP, "third_vector_index", lambda _a: left.pop(0)), \
                mock.patch.object(APP, "big_vector_index", lambda _a: strong.append(1) or (7, 2, 4)):
            APP.run_job(app, self.job("big-vec"))
            row = store.get("big_vec")
            self.assertEqual((strong, row["rated"], row["made"], row["third"]), ([], 5, 600, {"rated": 5, "top": 9}))
            self.assertIsNone(store.get("view_ready"))
            APP.run_job(app, self.job("big-vec"))
            row = store.get("big_vec")
            self.assertEqual((strong, row["rated"], row["top"], row["made"]), ([1], 2, 7, 47))
            self.assertTrue(store.get("view_ready"))                               # пора учиться с третьей нейросетью
            store.put("view_ready", None)
            APP.run_job(app, self.job("big-vec"))
            self.assertIsNone(store.get("view_ready"))                             # и только один раз: иначе училась бы по кругу

    def test_install_button_and_step(self):
        app = self.gallery()
        here, asked = self.dir / "third.onnx", []
        self.assertIn('data-act="third-install"', APP.PANEL)
        self.assertIn("third_btn", APP.TRAIN_MUST)
        self.assertEqual(self.big.third_path().parent.name, "siglip2_b16")
        with silence(), mock.patch.object(self.big, "install_third", lambda say: asked.append(1)), \
                mock.patch.object(self.big, "ThirdVision", lambda: None), mock.patch.object(self.big, "measure", lambda _e: 0.25):
            app.store.put("big_vec", {"rated": 0, "top": 0})
            APP.run_job(app, self.job("third-install"))
        self.assertEqual((asked, app.store.get("third_speed"), app.store.get("big_vec")), ([1], 0.25, None))
        panel = APP.Panel(app, SimpleNamespace(db=str(app.db_path), threshold=7.0, workers=2, liked_from=None, port=0))
        steps = lambda: [row["open"] for row in panel.trainer_steps(time.time())]
        with mock.patch.object(self.big, "third_path", lambda: here), mock.patch.object(panel, "ratings_count", lambda: 5000):
            self.assertIn("third_btn", steps())
            self.assertFalse(panel.third_installed())
            here.write_bytes(b"1")
            self.assertNotIn("third_btn", steps())
            self.assertTrue(panel.third_installed())


class InstantPanelTests(unittest.TestCase):
    """Кнопки не ждут: списки готовы заранее, долгое считается в стороне, ваша задача первая. И раздел «Тренер»."""

    def setUp(self):
        PhoneVectorTests.reset()
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name) / "JuicyVault"
        make_gallery(self.root)
        self.app = make_app(Path(self.tmp.name), self.root)
        self.addCleanup(lambda: self.app.store.db.close())
        scan_quietly(self.app)
        self.app.vision = FakeVision()
        train_on_gallery(self.app, 14)
        with silence():
            APP.score_all(self.app, APP.load_model(self.app.store))
        self.panel = APP.Panel(self.app, SimpleNamespace(db=str(self.app.db_path), threshold=7.0, workers=2, liked_from=None, port=0))
        self.addCleanup(PhoneVectorTests.reset)

    def rate(self, path, score, ts=None, pred=5.0):
        code = self.app.store.db.execute("SELECT dhash FROM photos WHERE path=?", (path,)).fetchone()[0]
        with self.app.store.db as db:
            db.execute("INSERT OR REPLACE INTO ratings(fkey,dhash,path,score,feats,session,ts,pred,origin,ver) VALUES(?,?,?,?,?,1,?,?,'manual',?)",
                       (path, code, path, score, b"", ts or time.time(), pred, APP.FEATURE_VERSION))
        return code

    def wait(self, ready):
        until = time.time() + 20
        while not ready() and time.time() < until:
            time.sleep(0.02)
        self.assertTrue(ready())

    def test_lists_are_ready_before_you_open_them_and_follow_your_ratings(self):
        panel, patch = self.panel, mock.patch.object(APP, "TOP_SHOW", 3)
        patch.start()
        self.addCleanup(patch.stop)
        usual = [i["path"] for i in panel.top_items()]
        panel.ready_round()
        self.assertTrue(panel.ready)
        with mock.patch.object(APP, "candidates", side_effect=AssertionError("список должен быть готов")):
            shown = [i["path"] for i in panel.top_items()]
            self.assertEqual(shown, usual)
            self.rate(shown[0], 2)
            self.assertNotIn(shown[0], [i["path"] for i in panel.top_items()])      # оценённое сразу уходит
        made = panel.ready
        panel.ready_round()
        self.assertIs(panel.ready, made)                          # ничего не изменилось: заново не считаем
        panel.scores = dict(panel.scores)
        made["ts"] -= APP.READY_IDLE + 1
        panel.ready_round()
        self.assertIsNot(panel.ready, made)                       # новые баллы: пересчитали
        panel.settings_rev += 1
        self.assertIsNone(panel.ready_for({}))                    # другие настройки: прежний список не годится

    def test_results_of_a_job_are_read_aside(self):
        panel, gate, load = self.panel, threading.Event(), APP.load_scores
        panel.later = panel.pending = True
        panel.job_act, panel.worker = "scores", None
        before = panel.scores

        def slow(store):
            gate.wait(20)
            return load(store)
        with mock.patch.object(APP, "load_scores", side_effect=slow):
            began = time.time()
            panel.collect()
            self.assertLess(time.time() - began, 1.0)             # кнопки не ждут, пока читаются баллы
            self.assertIs(panel.scores, before)
            gate.set()
            self.wait(lambda: panel.loaded is not None)
            panel.collect()
        self.assertFalse(panel.pending)
        self.assertIsNot(panel.scores, before)
        self.assertEqual(panel.scores, before)

    def test_your_button_goes_before_what_the_autopilot_queued(self):
        panel, store = self.panel, self.app.store
        panel.pending, panel.job_act = True, "scan"
        with mock.patch.object(panel, "busy", return_value=True):
            panel.start("phone-vec")
            self.assertFalse(store.get("hurry"))
            text = panel.start("train", hand=True)
            panel.start("scores", hand=True)
            self.assertEqual([w[0] for w in panel.waiting], ["train", "scores", "phone-vec"])
            self.assertTrue(store.get("hurry"))                   # скан уступит сейчас, а не через десять минут
            self.assertIn("следующая", text)
            panel.start("phone-vec", hand=True)
            self.assertEqual([w[0] for w in panel.waiting], ["train", "scores", "phone-vec"])
        started = []
        with mock.patch.object(APP.subprocess, "Popen", side_effect=lambda cmd, **kw: started.append(cmd[cmd.index("--act") + 1]) or SimpleNamespace(poll=lambda: None, pid=0)):
            store.put("hurry", True)
            panel.collect()
        self.assertEqual(started, ["train"])
        self.assertEqual([w[0] for w in panel.waiting], ["scores", "phone-vec", "scan"])      # прерванный скан досмотрит потом

    def test_take_button_does_not_wait_in_the_queue(self):
        panel = self.panel
        panel.pending, panel.job_act = True, "big-vec"
        with mock.patch.object(panel, "busy", return_value=True), mock.patch.object(APP, "take_look", side_effect=AssertionError("смотреть некогда")), silence():
            self.assertIn("Отбираю", panel.take({"count": 10}, hand=True))
        self.assertEqual(panel.waiting, [])
        self.assertTrue(list(self.app.best_dir.glob("Авто/*")))
        panel.collect()
        self.assertEqual(panel.job_act, "big-vec")
        self.assertTrue(self.app.store.get("take_done"))

    def test_vectors_are_topped_up_not_reread(self):
        store, known, mark = self.app.store, {}, [-1]
        vec = lambda x: __import__("numpy").array([x, 1.0], dtype="float16").tobytes()
        put = lambda n, x: store.db.execute("INSERT OR REPLACE INTO photo_vectors(dhash,vec,model) VALUES(?,?,'m')", (f"{n:016x}", vec(x)))
        with store.db:
            store.db.execute("DELETE FROM photo_vectors")
            put(1, 1.0), put(2, 2.0)
        self.assertIs(APP.top_up(store, "photo_vectors", known, mark), known)
        first = known[1]
        with store.db:
            put(3, 3.0), put(2, 5.0)
        APP.top_up(store, "photo_vectors", known, mark)
        self.assertEqual(sorted(known), [1, 2, 3])
        self.assertIs(known[1], first)                            # прежние не перечитаны
        self.assertEqual(float(known[2][0]), 5.0)
        with store.db:
            store.db.execute("DELETE FROM photo_vectors WHERE dhash=?", (f"{1:016x}",))
        APP.top_up(store, "photo_vectors", known, mark)
        self.assertEqual(sorted(known), [2, 3])

    def test_autopilot_folder_opens_without_reading_every_photo(self):
        panel = self.panel
        with silence():
            panel.take({"count": 10}, hand=True)
        with mock.patch.object(APP, "extract", side_effect=AssertionError("фото разбираем только при оценке")):
            got = panel.recent_photos({"kind": "auto"})
        self.assertTrue(got["items"])

    def test_answers_to_buttons_are_light_when_details_are_not_visible(self):
        panel = self.panel
        with mock.patch.object(panel, "health_info", side_effect=AssertionError("лишний расчёт")):
            got = panel.act({"mode": "teach", "act": "pilot-toggle", "light": 1})
        self.assertEqual(set(got), {"light", "msg"})
        self.assertFalse(panel.light)
        self.assertIn("health", panel.act({"mode": "teach", "act": "pilot-toggle"}))

    def test_cleanup_covers_the_folders_of_picked_photos(self):
        panel, best = self.panel, self.app.best_dir
        with silence():
            panel.take({"count": 10}, hand=True)
        files = sorted((best / "Авто").glob("*.jpg"))
        source = {str(f): code for f, code in panel.kept_files("auto")}
        path_of = dict(self.app.store.db.execute("SELECT dhash,path FROM photos"))
        liked, bad = files[0], files[1]
        self.rate(path_of[source[str(liked)]], 9)
        self.rate(path_of[source[str(bad)]], 1)
        mine = make_photo(best / "Авто" / "моё.jpg", 0.9, 777) or best / "Авто" / "моё.jpg"      # о таком фото в базе ничего нет
        got = panel.sweep_list({})
        self.assertEqual(got["folders"][:2], [APP.BEST_DIR_NAME, f"{APP.BEST_DIR_NAME}/Авто"])
        self.assertEqual(got["names"][f"{APP.BEST_DIR_NAME}/Авто"], "Папка автопилота")
        for folder in got["folders"][:2]:
            with mock.patch.object(APP, "MIN_BEST_QUALITY", -1), mock.patch.object(panel, "fresh_line", return_value=-5.0):
                got = panel.sweep_list({"folder": folder, "fresh": True})
            why = {Path(panel.sweep_items[x["id"]]["path"]).name: x["why"] for x in got["items"]}
            self.assertIn("ваш 👎", why[bad.name])
            self.assertNotIn(liked.name, why)
        with mock.patch.object(APP, "safe_extract", side_effect=AssertionError("уже разобрано")), mock.patch.object(panel, "fresh_line", return_value=11.0):
            got = panel.sweep_list({"folder": f"{APP.BEST_DIR_NAME}/Авто", "fresh": True})      # модель поумнела и этого уже не взяла бы
        why = {Path(panel.sweep_items[x["id"]]["path"]).name: (x["id"], x["why"]) for x in got["items"]}
        self.assertNotIn(liked.name, why)
        self.assertTrue(any("модель передумала" in text for _id, text in why.values()))
        self.assertIn("Убрал фото: 1", panel.sweep_go({"ids": [why[bad.name][0]]})["msg"])
        moved = self.root / APP.SWEEP_DIR / APP.BEST_DIR_NAME / "Авто" / bad.name
        self.assertTrue(moved.is_file() and not bad.exists())
        self.assertIn("Вернул на место фото: 1", panel.sweep_go({"undo": True})["msg"])
        self.assertTrue(bad.is_file() and Path(mine).is_file())

    def harvested(self, count):
        """Фото сборщика: чётные модель смотрела до скачивания, нечётные взяты съёмкой."""
        home, rows = self.root / "Harvest" / "a.test", []
        for n in range(count):
            make_photo(home / f"{n}.jpg", 0.9, 9000 + n)
            rows.append({"file": f"{n}.jpg", "page": "https://a.test/g/1", **({} if n % 2 else {"score": 6.5})})
        (home / APP._harvest_module().MANIFEST).write_text("\n".join(map(json.dumps, rows)), encoding="utf-8")
        scan_quietly(self.app)
        return [str(home / f"{n}.jpg") for n in range(count)]

    def test_photos_taken_without_a_look_pass_the_same_line_afterwards(self):
        panel, last = self.panel, self.app.store.db.execute("SELECT MAX(rowid) FROM photos").fetchone()[0]
        files = self.harvested(50)
        panel.smart_on, panel.later = True, True
        panel.model.d["metrics"]["pairs"] = 0.9
        panel.smart_set(floor_ts=1, blind_ts=1, vision_error="нет")
        panel.scores = {path: (4.5 if n % 2 or n < 20 else 8.0,) for n, path in enumerate(files)}
        text = "\n".join(panel.night_harvest({"last": last, "began": 0}))
        self.assertIn("Балл 6 и выше у 60% фото, которые модель выбрала сама, и у 0% взятых без просмотра", text)
        with mock.patch.object(APP, "SWEEP_PART", 10):
            self.assertEqual(panel.auto_sweep(), 10)                  # частями: кнопки между ними отвечают
            self.rate(files[49], 9)                                   # пока ждало очереди, вы его оценили
            while panel.sweep_moves:
                panel.sweep_some(10)
        left = [n for n, path in enumerate(files) if Path(path).exists()]
        self.assertEqual(left, [*range(0, 50, 2), 49])                # просмотренные с тем же баллом остаются: порог уборки у них 4
        panel.smart_set(blind_ts=time.time() + 60)
        again = self.harvested(50)
        panel.scores = dict.fromkeys(again, (4.5,))
        self.assertEqual(panel.auto_sweep(), 0)                       # скачанное до обновления само не убирается

    def test_cleanup_can_take_everything_at_once_and_bring_it_back(self):
        panel, files = self.panel, self.harvested(50)
        panel.folder_rows = panel.scan_folders()
        panel.scores = {path: (5.0 if n < 45 else 8.0,) for n, path in enumerate(files)}
        with mock.patch.object(APP, "SWEEP_PART", 7), mock.patch.object(APP, "MIN_BEST_QUALITY", -1):
            self.assertEqual(panel.sweep_list({"folder": "Harvest", "kind": "junk", "fresh": True})["items"], [])
            got = panel.sweep_list({"folder": "Harvest", "kind": "weak", "fresh": True})
            self.assertEqual((len(got["items"]), got["left"]), (30, 15))
            moved = panel.sweep_go({"ids": [x["id"] for x in got["items"][1:]]})["n"]      # первое решили оставить
            while True:
                part = panel.sweep_go({"rest": True, "more": True})
                moved += part["n"]
                if not part["left"]:
                    break
            self.assertEqual((moved, sum(Path(p).exists() for p in files)), (44, 6))
            self.assertEqual(len(self.app.store.get("sweeps")), 1)
            back = panel.sweep_go({"undo": True})
            while back["left"]:
                back = panel.sweep_go({"undo": True})
        self.assertTrue(all(Path(p).exists() for p in files))
        self.assertIn("нечего", panel.sweep_go({"undo": True})["msg"])

    def test_harvest_gives_way_to_the_training_of_the_fast_network(self):
        panel, now = self.panel, time.time()
        panel.smart_on = True
        panel.smart_set(pilot=True, fast_pause=now, harvest_next=0)
        panel.smart_settings({"links": "https://a.example/tag/x/"})
        quiet = dict(harvest_running=lambda: False, busy=lambda: True, start=lambda *a, **k: "")
        with mock.patch.multiple(panel, **quiet), mock.patch.object(panel, "smart_harvest") as go:
            panel.smart_tick()
            self.assertFalse(go.called)
            self.assertIn("в разы быстрее", panel.trainer_auto(now)[0]["text"])
            panel.job_act, panel.done = "train", "Ошибка: мало памяти"
            panel.smart_collect()                                 # обучение закончилось, пусть и неудачей: сбор идёт дальше
            panel.smart_tick()
            self.assertTrue(go.called)

    def test_trainer_picks_the_step_by_what_is_missing_now(self):
        panel, store, now = self.panel, self.app.store, time.time()

        def first():
            panel._trainer = (0.0, {})
            got = panel.trainer()
            return next((row for row in got["steps"] if not row["done"]), None), got
        self.assertEqual(first()[0]["open"], "grid_btn")          # оценок меньше 30
        for path in panel.scores:
            self.rate(path, 9 if len(path) % 2 else 1, now - 90000, None)
        with store.db as db:
            for n in range(40):
                db.execute("INSERT INTO ratings(fkey,dhash,path,score,feats,session,ts,pred,origin,ver) VALUES(?,?,'',9,?,1,100,NULL,'manual',?)",
                           (f"x{n}", f"{n + 1:016x}", b"", APP.FEATURE_VERSION))
        self.assertEqual(first()[0]["open"], "p_btn")             # автопилот выключен: остальное потом
        panel.smart_on = True
        panel.smart_set(pilot=True)
        panel.smart_settings({"links": "https://a.example/tag/x/ https://b.example/tag/y/"})
        facts = {"line": 6, "today": 0, "low": (0.05, 90), "low_today": 0, "top_today": 0, "doubt_today": 0, "lessons_today": 0, "met": 1000, "repeats": 0.1,
                 "hosts": 2, "links_new": False, "suspects": 0, "own": None, "guess": 0.84, "top10": 0.91, "growth": None}
        steps = lambda **kw: [row["open"] for row in panel.trainer_steps(now, {**facts, **kw}) if not row["done"]]
        self.assertEqual(steps()[0], "l_open")
        self.assertEqual(steps(repeats=0.48, lessons_today=0)[0], "nav_sites")            # половина фото уже есть
        self.assertNotIn("nav_sites", steps(repeats=0.48, links_new=True))               # ссылки только что добавили: ждём сбора
        self.assertEqual(steps(low=(0.44, 100))[0], "low_open")                       # модель теряет хорошее
        self.assertNotIn("low_open", steps(low=(0.44, 100), low_today=APP.TRAIN_LOW))  # на сегодня хватит
        self.assertNotIn("l_open", steps(lessons_today=APP.TRAIN_LESSONS))
        self.assertIn("c_open", steps(suspects=40, own=(0.72, 0.08)))
        ids = set(re.findall(r'id="([^"]+)"', APP.PANEL))
        self.assertLessEqual({"nav_sites", "low_open", "l_open", "t_open", "u_open", "c_open", "y_open", "s_night", "live_open", "p_btn"}, ids)
        every = re.findall(r'\bid="([^"]+)"', APP.PANEL)
        self.assertEqual(sorted(i for i in set(every) if every.count(i) > 1), [])       # два элемента с одним именем: нажмётся не тот
        got = first()[1]
        self.assertEqual([row["title"] for row in got["auto"]], ["Качает", "Смотрит", "Учится", "Отбирает", "Ночная учёба"])
        self.assertTrue(got["have"])
        panel._home_cache = (0.0, {})
        self.assertEqual(panel.status()["home"]["next"]["open"], "g_super")           # всё включено: остаётся супер-обучение
        self.assertEqual(got["super"]["button"], "Начать подход")
        self.assertEqual({row["open"] for row in got["steps"] if row["must"]} - set(APP.TRAIN_MUST), set())
        self.assertIn("l_open", {row["open"] for row in got["steps"] if not row["must"]})

    def test_slow_answers_are_named_in_the_log(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out), mock.patch.object(APP, "SLOW_NOTE", 0.01):
            with APP.slow_note("/recent"):
                time.sleep(0.03)
        self.assertIn("/recent", out.getvalue())
        out = io.StringIO()
        with contextlib.redirect_stdout(out), APP.slow_note("/recent"):
            pass
        self.assertEqual(out.getvalue(), "")


class SmartModeTests(unittest.TestCase):
    """«Умный режим»: сам решает, что делать дальше; человек только лайкает и скачивает."""

    def setUp(self):
        PhoneVectorTests.reset()
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "JuicyVault"
        make_gallery(self.root)
        self.app = make_app(Path(self.tmp.name), self.root)
        scan_quietly(self.app)
        self.app.vision = FakeVision()
        train_on_gallery(self.app, 14)
        self.args = SimpleNamespace(db=str(self.app.db_path), threshold=7.0, workers=2, liked_from=None, port=0)
        self.panel = APP.Panel(self.app, self.args)
        patcher = mock.patch.object(APP, "NIGHT_HOURS", ())          # сама ночь не начнётся, в котором бы часу ни шли проверки
        patcher.start()
        self.addCleanup(patcher.stop)
        self.ran, self.harvests = [], []
        for name, fake in (("start", self.fake_start), ("harvest_running", lambda: False),
                           ("harvest_start", self.fake_harvest), ("smart_free_gb", lambda: 50.0)):
            patcher = mock.patch.object(self.panel, name, side_effect=fake)
            patcher.start()
            self.addCleanup(patcher.stop)

    def tearDown(self):
        self.app.store.db.close()
        self.tmp.cleanup()
        PhoneVectorTests.reset()

    def fake_harvest(self, data):
        self.harvests.append(data)
        return "Сбор запущен"

    def fake_start(self, act, extra=(), hand=False):
        """Настоящая задача, но в этом же процессе."""
        self.ran.append(act)
        args = SimpleNamespace(act=act, folder=None, label=None, scope=None, threshold=0,
                               count=int(extra[extra.index("--count") + 1]) if "--count" in extra else None)
        with silence():
            APP.run_job(self.app, args)
        self.panel.pending, self.panel.job_act = True, act
        self.panel.collect()
        return ""

    def spin(self, count=8):
        for _ in range(count):
            self.panel.smart_tick()

    def test_off_by_default_and_does_nothing(self):
        self.spin()
        self.assertEqual((self.ran, self.harvests), ([], []))
        self.assertFalse(self.panel.status()["smart"]["on"])

    def test_runs_the_whole_chain_alone_and_then_rests(self):
        self.panel.tag_list = [{"name": n, "url": f"https://a.example/tag/{n}"} for n in "abc"]
        self.panel.smart_settings({"count": 40, "speed": "fast"})
        self.panel.smart_toggle({})
        self.spin()
        self.assertEqual(self.ran, ["phone-vec", "train"])            # train сам считает прогнозы для всей галереи
        self.assertEqual(len(self.harvests), 1)
        self.assertEqual((self.harvests[0]["count"], self.harvests[0]["after"]), (40, False))
        self.assertEqual(self.panel.circle_get().get("state"), None)   # Colab не нужен
        self.assertTrue(self.panel.scores)
        for i in range(3):                                            # сбор принёс новые фото
            make_photo(self.root / "Harvest" / "a" / f"new{i}.jpg", 0.9, 900 + i)
        self.fake_start("scan")
        self.spin()
        self.assertEqual(self.ran, ["phone-vec", "train", "scan", "phone-vec", "scores"])
        self.assertTrue(any("Harvest" in p for p in self.panel.scores))
        self.assertEqual(len(self.harvests), 1)                       # следующий сбор не раньше чем через 12 ч
        self.panel.smart_set(harvest_next=0)
        self.spin(1)
        self.assertEqual(len(self.harvests), 2)

    def test_without_vision_model_keeps_learning_and_explains(self):
        with mock.patch.object(APP, "get_vision", side_effect=RuntimeError("нет onnxruntime")):
            self.panel.smart_toggle({})
            self.panel.smart_set(need_scores=True)
            self.spin()
        self.assertEqual(self.ran.count("phone-vec"), 1)              # не долбится каждые 15 секунд
        self.assertIn("scores", self.ran)
        self.assertIn("нет onnxruntime", self.panel.smart_info()["text"])

    def test_low_disk_and_missing_tags_pause_harvest_with_a_reason(self):
        self.panel.smart_toggle({})
        self.assertIn("Выбрать теги списком", self.panel.smart_info()["text"])
        self.panel.tag_list = [{"name": "a", "url": "https://a.example/tag/a"}]
        with mock.patch.object(self.panel, "smart_free_gb", return_value=1.0):
            self.spin(1)
            self.assertIn("свободно 1.0 ГБ", self.panel.smart_info()["text"])
        self.assertEqual(self.harvests, [])

    def test_ranking_is_not_changed_while_the_user_is_in_best(self):
        self.panel.smart_toggle({})
        self.ran.clear()
        self.panel.mode, self.panel.last_user = "best", time.time()
        self.panel.smart_set(need_scores=True, sighted=False)
        self.spin()
        self.assertNotIn("scores", self.ran)
        self.assertNotIn("train", self.ran)
        self.panel.last_user = 0
        self.spin()
        self.assertTrue({"train", "scores"} & set(self.ran))

    def tags(self, *names):
        self.panel.tag_list = [{"name": n, "url": f"https://a.example/tag/{n}"} for n in names]

    def test_search_button_works_any_time_with_its_own_settings(self):
        self.tags("a", "b")
        reply = self.panel.smart_config({"go": True, "speed": "max", "count": "700", "tags": 1, "hours": 5})
        self.assertIn("Собираю", reply["msg"])
        self.assertFalse(self.panel.smart_on)                         # умный режим включать не нужно
        sent = self.harvests[0]
        self.assertEqual((sent["speed"], sent["count"], len(sent["tag_idx"])), ("max", 700, 1))
        self.panel.harvest_last = "Последний сбор: Скачано 0 из 700"
        self.fake_start("scan")                                       # сбор закончился, панель запустила скан
        self.spin()
        self.assertTrue({"train", "scores"} & set(self.ran))
        self.assertIn("Поиск закончен. Последний сбор: Скачано 0 из 700", self.panel.smart_info()["text"])
        ran = len(self.ran)
        self.spin()
        self.assertEqual((len(self.ran), len(self.harvests)), (ran, 1))   # разовый: дальше тишина
        self.panel.smart_config({"links": "https://b.example/x\nhttps://c.example/y", "go": True})
        self.assertIn("https://c.example/y", self.harvests[1]["links"])
        self.assertTrue(self.harvests[1]["spread"])
        self.assertEqual(self.harvests[1]["speed"], "max")            # настройки запомнились
        fresh = APP.Panel(self.app, self.args)
        self.assertEqual(fresh.smart_settings()["hours"], 5)

    def test_bad_settings_are_clamped_and_running_search_is_not_doubled(self):
        self.panel.smart_config({"count": "abc", "tags": 999, "hours": -4, "speed": "warp"})
        self.assertEqual(self.panel.smart_settings(),
                         {"speed": "polite", "count": 50, "tags": 60, "hours": 1, "links": "", "total": 0, "take": 100, "floor": 4, "gate": 6, "strict": 60, "variety": 1, "sure": 0, "bulk": 1, "night": 1, "findgoal": 5})
        with mock.patch.object(self.panel, "harvest_running", return_value=True):
            self.assertIn("уже идёт", self.panel.smart_config({"go": True})["msg"])
        self.assertEqual(self.harvests, [])

    def test_tags_follow_taste_with_some_exploration_and_rest_after_use(self):
        self.tags(*(f"tag{c}{c}" for c in "abcdefghij"))
        rates = {"tagcc": (0.7, 40, 28), "tagee": (0.5, 40, 20), "tagaa": (0.05, 40, 2), "tagbb": (0.04, 40, 1)}
        stats = {"rates": rates, "base": 0.25}
        with mock.patch.object(self.panel, "tag_info", return_value=stats):
            chosen, _why = self.panel.smart_tags(5)
            self.assertEqual(chosen[:2], [2, 4])                      # сначала самые любимые
            self.assertFalse({0, 1} & set(chosen))                    # где дизлайки, не качаем
            self.assertEqual(len(chosen), 5)                          # остальное: новые на пробу
            self.assertEqual(self.panel.smart_tags(1)[0], [2])
            self.app.store.put("smart_tag_used", {"https://a.example/tag/tagcc": time.time()})
            self.assertEqual(self.panel.smart_tags(1)[0], [4])        # недавно собранный отдыхает

    def test_model_forecast_reveals_a_good_tag_before_any_rating(self):
        self.tags("beach", "forest")
        rows = self.app.store.db.execute("SELECT dhash,path FROM photos").fetchall()
        with self.app.store.db:
            self.app.store.db.executemany("INSERT OR IGNORE INTO photo_tags VALUES(?,?)",
                                          [(h, "forest" if n < 10 else "beach") for n, (h, _p) in enumerate(rows)])
        self.panel.scores = {p: (9.0 - n / 100 if n < 10 else 3.0, 0) for n, (_h, p) in enumerate(rows)}
        self.assertEqual(self.panel.smart_tags(1)[0], [1])

    def test_rest_as_dislikes_only_when_asked(self):
        self.fake_start("scores")
        page = self.panel.best_grid({})
        ids, db = [x["id"] for x in page["items"]], self.app.store.db
        self.assertIsNotNone(page["items"][0]["chance"])
        before = db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        with mock.patch.object(APP.shutil, "which", return_value=None):
            reply = self.panel.best_download({"chosen": ids[:1], "shown": ids, "rest_bad": True})
        self.assertIn(f"Не понравилось: {len(ids) - 1}", reply["msg"])
        self.assertEqual(db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0], before + len(ids))
        self.assertEqual(db.execute("SELECT COUNT(*) FROM ratings WHERE origin='grid'").fetchone()[0], len(ids) - 1)

    def test_best_grid_downloads_chosen_as_likes_and_never_repeats_a_page(self):
        self.fake_start("scores")
        db = self.app.store.db
        page = self.panel.best_grid({})
        ids = [x["id"] for x in page["items"]]
        self.assertGreaterEqual(len(ids), 3)
        scores = [x["score"] for x in page["items"]]
        self.assertEqual(scores, sorted(scores, reverse=True))
        items = dict(self.panel.best_items)
        chosen, before = ids[:2], db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        with mock.patch.object(APP.shutil, "which", return_value=None):
            after = self.panel.best_download({"chosen": chosen, "shown": ids})
        self.assertIn("Скачано 2", after["msg"])
        for number in chosen:
            path = items[number]["path"]
            dest = db.execute("SELECT dest FROM best_copies WHERE src_path=?", (path,)).fetchone()[0]
            self.assertEqual(Path(dest).read_bytes(), Path(path).read_bytes())
            self.assertTrue(Path(path).is_file())
        # выбранные стали лайками, невыбранные дизлайками не стали
        self.assertEqual(db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0], before + 2)
        again = {i["path"] for i in self.panel.best_items.values()}
        self.assertFalse(again & {i["path"] for i in items.values()})
        # чужие и повторные номера безопасны
        self.assertNotIn("Скачано", self.panel.best_download({"chosen": chosen + ["x", 5], "shown": []})["msg"])

    def test_best_grid_does_not_bring_back_what_was_seen(self):
        import numpy as np
        self.fake_start("scores")
        hashes = lambda: [i["dhash"] for i in self.panel.best_items.values()]
        self.panel.best_grid({})
        first = hashes()
        self.panel.best_opened = time.time()
        self.panel.best_grid({})
        self.assertEqual(hashes(), first)                       # мелькнула: ещё не видели
        self.panel.best_opened -= 60                            # посмотрели и закрыли крестиком
        source = next(iter(self.panel.best_items.values()))["path"]
        twin = self.root / "Harvest" / "copy" / "twin.jpg"      # копия увиденного в другой папке
        twin.parent.mkdir(parents=True)
        shutil.copyfile(source, twin)
        APP.scan(self.app)
        self.panel.scores[str(twin)] = (9.9, 0)
        self.panel.best_grid({})
        self.assertFalse(set(hashes()) & set(first))
        left = hashes()
        self.assertTrue(left)
        # кадры той же съёмки, что уже видели, не приходят, пока их не попросят
        self.panel.best_opened = time.time()
        with mock.patch.dict(APP.EMB_VECS, {h: np.ones(4, dtype=np.float32) / 2 for h in [first[0], *left]}, clear=True):
            page = self.panel.best_grid({})
            self.assertEqual((page["items"], page["more"]), ([], True))
            self.assertIn("тех же съёмок", page["msg"])
            self.assertTrue(self.panel.best_grid({"all": True})["items"])

    def test_tap_downloads_at_once_and_second_tap_cancels(self):
        self.fake_start("scores")
        db, ids = self.app.store.db, [x["id"] for x in self.panel.best_grid({})["items"]]
        item = self.panel.best_items[ids[0]]
        before = db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        with mock.patch.object(APP.shutil, "which", return_value=None):
            reply = self.panel.grab({"id": ids[0]})
            self.assertTrue(reply["on"])
            dest = Path(db.execute("SELECT dest FROM best_copies WHERE src_path=?", (item["path"],)).fetchone()[0])
            self.assertEqual(dest.read_bytes(), Path(item["path"]).read_bytes())
            self.assertEqual(db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0], before + 1)
            self.assertFalse(self.panel.grab({"id": ids[0]})["on"])
            self.assertFalse(dest.exists())
            self.assertTrue(Path(item["path"]).is_file())             # оригинал на месте
            self.assertEqual(db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0], before)
            self.assertEqual(db.execute("SELECT COUNT(*) FROM best_copies").fetchone()[0], 0)
            # скачанное не становится дизлайком на следующей странице
            self.panel.grab({"id": ids[1]})
            path = self.panel.best_items[ids[1]]["path"]
            self.panel.best_download({"shown": ids, "rest_bad": True})
        self.assertEqual(db.execute("SELECT score FROM ratings WHERE path=?", (path,)).fetchone()[0], 9.0)
        self.assertFalse(self.panel.grab({"id": 5})["on"])

    def test_big_photo_can_be_downloaded_in_any_mode_and_keeps_my_rating(self):
        db = self.app.store.db
        with mock.patch.object(APP.shutil, "which", return_value=None):
            for mode in ("teach", "v_all", "v_disliked"):
                shown = self.panel.reply(mode)["item"]
                self.assertTrue(self.panel.grab({"id": shown["id"]})["on"], mode)
        disliked = self.panel.items[shown["id"]]
        rows = [r[3] for r in APP.prior_ratings(db, disliked)]
        self.assertTrue(rows and max(rows) <= 3.5)                    # свой дизлайк не превращается в лайк
        self.panel.grab({"id": shown["id"]})
        self.assertTrue(APP.prior_ratings(db, disliked))              # отмена не стирает прежнюю оценку

    def test_comparison_gives_a_new_photo_an_exact_score(self):
        db = self.app.store.db
        count = lambda: db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        before, page = count(), self.panel.versus_step({})
        path = self.panel.versus["now"]["path"]
        score = lambda p: db.execute("SELECT score FROM ratings WHERE path=? ORDER BY ts DESC", (p,)).fetchone()
        self.assertIsNone(score(path))
        self.assertGreaterEqual(score(self.panel.versus["like"]["path"])[0], APP.STRONG_PLUS)
        self.assertLessEqual(score(self.panel.versus["bad"]["path"])[0], APP.STRONG_MINUS)
        following = self.panel.versus_step({"answer": "wow", "id": page["now"]["id"]})
        self.assertEqual(score(path)[0], 10.0)
        self.assertNotEqual(self.panel.versus["now"]["path"], path)
        self.panel.versus_step({"answer": "bad", "id": page["now"]["id"]})       # двойное нажатие: старое фото
        self.assertEqual(count(), before + 1)
        self.assertTrue(following["undo"])
        again = self.panel.versus_step({"answer": "undo"})
        self.assertEqual((count(), self.panel.versus["now"]["path"]), (before, path))
        self.panel.versus_step({"answer": "skip", "id": again["now"]["id"]})
        self.assertEqual(count(), before)
        self.assertNotEqual(self.panel.versus["now"]["path"], path)

    def test_self_check_asks_again_without_hints_and_meets_in_the_middle(self):
        store, db = self.app.store, self.app.store.db
        rated = lambda: dict(db.execute("SELECT dhash,score FROM ratings"))
        with mock.patch.object(APP, "MIRROR_REST", -60):
            with db:                                            # только что оценённое не переспрашиваем
                late = db.execute("SELECT dhash FROM ratings LIMIT 1").fetchone()[0]
                db.execute("UPDATE ratings SET ts=? WHERE dhash=?", (time.time() + 9999, late))
            before, page = rated(), self.panel.mirror_step({})
            queue = [self.panel.mirror["now"], *self.panel.mirror_queue]
            self.assertNotIn(late, [q["hash"] for q in queue])
            self.assertEqual({q["score"] >= APP.LIKE_LINE for q in queue}, {True, False})
            self.assertEqual((set(page["now"]), page["score"]), ({"id"}, None))      # прошлая оценка не выдаётся
            first = self.panel.mirror["now"]
            other = "bad" if first["score"] >= APP.LIKE_LINE else "wow"
            self.panel.mirror_step({"answer": other, "id": page["now"]["id"]})
            self.assertEqual(rated()[first["hash"]], (first["score"] + APP.Panel.VERSUS[other]) / 2)
            page = self.panel.mirror_step({"answer": "undo"})
            self.assertEqual((rated(), store.get("mirror")), (before, []))
            self.assertEqual(self.panel.mirror["now"]["hash"], first["hash"])
            while page.get("now"):                              # на остальное отвечаем как в прошлый раз
                same = self.panel.recent_mark(self.panel.mirror["now"]["score"])
                page = self.panel.mirror_step({"answer": same, "id": page["now"]["id"]})
            self.assertEqual(rated(), before)
            asked = {row[0] for row in store.get("mirror")}
            self.assertEqual(asked, {q["hash"] for q in queue})
            again = self.panel.mirror_step({})                  # второй заход: только новые фото
            left = [self.panel.mirror["now"], *self.panel.mirror_queue] if again.get("now") else []
            self.assertFalse(asked & {q["hash"] for q in left})

    def test_lesson_records_guesses_trains_and_reports(self):
        store = self.app.store
        self.panel.start("scores")
        self.ran.clear()
        with mock.patch.multiple(APP, LESSON_TOP=3, LESSON_NEW=0):
            page = self.panel.versus_step({"lesson": True})
            self.assertIsNone(page["score"])                    # балл модели до ответа скрыт
            self.assertIn("Фото 1 из 3", page["msg"])
            guess = self.panel.versus["now"]["score"]
            page = self.panel.versus_step({"lesson": True, "answer": "wow", "id": page["now"]["id"]})
            self.assertEqual(store.get("lesson"), [[round(guess, 2), 10.0, "top"]])
            self.assertIn("угадала", page["msg"])
            page = self.panel.versus_step({"lesson": True, "answer": "undo", "id": page["now"]["id"]})
            self.assertEqual(store.get("lesson"), [])
            page = self.panel.versus_step({"lesson": True, "answer": "like", "id": page["now"]["id"]})
            self.panel.versus, self.panel.versus_queue = {}, []      # панель перезапустили посреди урока
            page = self.panel.versus_step({"lesson": True})
            self.assertIn("Фото 2 из 3", page["msg"])
            page = self.panel.versus_step({"lesson": True, "answer": "skip", "id": page["now"]["id"]})
            self.assertEqual(self.ran, [])                      # во время урока модель не переучивается
            page = self.panel.versus_step({"lesson": True, "answer": "bad", "id": page["now"]["id"]})
        self.assertNotIn("now", page)
        self.assertIn("Урок 1 окончен. Модель выбрала как лучшие 2 фото, вам понравились 1 (50%)", page["msg"])
        self.assertIn("train-quick", self.ran)
        self.assertEqual((store.get("lesson"), store.get("lessons")[0]["top"]), ([], [1, 2]))
        self.assertIn("Фото 1 из", self.panel.versus_step({"lesson": True})["msg"])

    def suspects(self, count):
        """Оценённые фото галереи, которые модель сочла подозрительными."""
        rows = [r for r in self.app.store.db.execute("SELECT dhash,score,path FROM ratings WHERE dhash!='' ORDER BY path") if Path(r[2]).is_file()][:count]
        self.app.store.put("suspects", [r[0] for r in rows])
        return rows

    def answer_super(self, *answers):
        """Ответы со страницы: [(номер фото, ответ)]. Возвращает то же, что получает страница."""
        self.super_key = getattr(self, "super_key", 0) + len(answers)
        return self.panel.super_step({"answers": [{"key": f"k{self.super_key - n}", "id": code, "answer": answer}
                                                  for n, (code, answer) in zip(range(len(answers), 0, -1), answers)]})

    def test_super_training_mixes_old_doubts_with_new_photos_and_trains_itself(self):
        store, db, panel = self.app.store, self.app.store.db, self.panel
        panel.start("scores")
        self.ran.clear()
        old, total = self.suspects(2), db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        self.assertEqual(len(old), 2)
        score = lambda code: db.execute("SELECT score FROM ratings WHERE dhash=?", (code,)).fetchone()[0]
        flip = lambda item: "bad" if item["score"] >= 5.5 else "wow"
        with mock.patch.object(APP, "SUPER", {"check": 2, "top": 3, "low": 0, "doubt": 0, "new": 0}):
            page, seen, kinds = self.answer_super(), [], []
            self.assertGreater(len(page["line"]), 5)                  # уже видны и фото следующего подхода
            self.assertNotIn("score", page["line"][0])                # балл модели до ответа скрыт
            self.assertTrue(all(Path(panel.super[row["id"]]["path"]).is_file() for row in page["line"]))      # картинки можно грузить заранее
            for n in range(5):
                row = page["line"][0]
                now = panel.super[row["id"]]
                self.assertEqual((page["done"], page["total"], page["over"]), (n, 5, ""))
                self.assertEqual(row["old"], now["kind"] == "check")
                self.assertNotIn(now["path"], seen)
                seen.append(now["path"])
                kinds.append(now["kind"])
                ahead = [r["id"] for r in page["line"][1:]]
                if now["kind"] == "check" and "check" not in kinds[:-1]:
                    was, answer = now["score"], flip(now)
                    page = self.answer_super((row["id"], answer))
                    self.assertEqual(score(now["hash"]), APP.Panel.VERSUS[answer])       # ответ заменил прежнюю оценку
                    self.assertIn("исправлено", page["note"])
                    page = self.answer_super((0, "undo"))
                    self.assertEqual((score(now["hash"]), page["line"][0]["id"], page["done"]), (was, row["id"], n))
                    self.assertNotIn(now["hash"], store.get("confirmed"))
                    page = self.answer_super((row["id"], answer))
                elif now["kind"] == "check":
                    page = self.answer_super((row["id"], panel.recent_mark(now["score"])))
                    self.assertEqual(score(now["hash"]), now["score"])
                else:
                    page = self.answer_super((row["id"], "like"))
                self.assertEqual([r["id"] for r in page["line"]][:len(ahead)], ahead)     # то, что страница уже загрузила, не меняется
                if n == 1:                                        # панель перезапустили посреди подхода
                    gone = page["line"][0]["id"]
                    panel.super, panel.super_line, panel.super_past = {}, [], []
                    page = self.answer_super((gone, "like"))
                    self.assertIn("не записано: 1", page["note"])
                    self.assertEqual(page["done"], 2)
                self.assertEqual(self.ran, ["train-quick"] if n == 4 and "train-quick" in self.ran else ["train"] if n == 4 else [])
        self.assertEqual(sorted(kinds), ["check"] * 2 + ["top"] * 3)
        self.assertIn("Подход 1: старых оценок исправлено 1 из 2", page["over"])
        self.assertIn("понравились 3 из 3", page["over"])
        self.assertTrue(page["line"] and page["done"] == 0)       # фото идут дальше без остановки
        self.assertEqual(db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0], total + 3)
        self.assertEqual(panel.super_checks(5), [])               # перепроверенное больше не спрашиваем
        done = store.get("super")
        self.assertEqual((done["past"][0]["check"], done["past"][0]["top"], done.get("rows")), ([1, 2], [3, 3], None))

    def test_super_answers_survive_a_lost_reply_and_a_failure(self):
        store, db, panel = self.app.store, self.app.store.db, self.panel
        panel.start("scores")
        store.put("suspects", [])
        page, total = self.answer_super(), db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        one, two, three, four = [row["id"] for row in page["line"][:4]]
        acts = [{"key": "a", "id": one, "answer": "like"}, {"key": "b", "id": two, "answer": "skip"}, {"key": "c", "id": three, "answer": "bad"}]
        count = lambda: db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0] - total
        page = panel.super_step({"answers": acts})                # пачка: человек отвечал быстрее панели
        self.assertEqual((count(), page["done"], page["line"][0]["id"]), (2, 2, four))
        page = panel.super_step({"answers": acts + [{"key": "u", "id": 0, "answer": "undo"}]})      # отклик потерялся, страница прислала снова
        self.assertEqual((count(), page["done"], page["line"][0]["id"]), (1, 1, three))
        with mock.patch.object(APP, "add_rating", side_effect=sqlite3.OperationalError("locked")), self.assertRaises(sqlite3.OperationalError):
            panel.super_step({"answers": [{"key": "d", "id": three, "answer": "bad"}]})
        page = panel.super_step({"answers": [{"key": "d", "id": three, "answer": "bad"}]})          # после сбоя ответ не потерян
        self.assertEqual((count(), page["done"]), (2, 2))
        Path(panel.super[four]["path"]).unlink()
        self.assertNotIn(four, [row["id"] for row in panel.super_step({})["line"]])
        kept = [row["id"] for row in panel.super_step({})["line"]]
        panel.model = APP.Model(copy.deepcopy(panel.model.d))      # модель переучилась: на странице всё то же, дальше выбирает новая
        self.assertEqual([row["id"] for row in panel.super_step({})["line"]], kept)
        self.assertIs(panel.super_model, panel.model)
        self.assertGreater(min(kept), 10 ** 12)                   # номера не повторяются после перезапуска панели
        panel.learn_timer.cancel()

    def test_super_training_follows_your_answers(self):
        plan = self.panel.super_plan
        self.assertEqual(plan([]), APP.SUPER)
        self.assertEqual(sum(APP.SUPER.values()), 40)
        clean = plan([{"check": [0, 16], "low": [1, 5]}] * 3)     # старые оценки чистые: больше новых
        self.assertLess(clean["check"], APP.SUPER["check"])
        lost = plan([{"check": [5, 16], "low": [2, 5]}] * 3)      # среди отброшенного много хорошего: ищем там
        self.assertGreater(lost["low"], APP.SUPER["low"])
        none = plan([{"check": [5, 16], "low": [0, 5]}] * 3)
        self.assertLess(none["low"], APP.SUPER["low"])
        dirty = plan([{"check": [9, 20], "low": [1, 4]}] * 2)     # случайных нажатий много: сначала исправляем их
        self.assertGreater(dirty["check"], APP.SUPER["check"])
        self.assertEqual({sum(p.values()) for p in (clean, lost, none, dirty)}, {40})
        both = plan([{"check": [9, 20], "low": [3, 4]}] * 3)
        self.assertEqual((sum(both.values()), min(both.values()) >= 0), (40, True))

    def test_scale_shows_what_changed_today(self):
        store, panel, midnight = self.app.store, self.panel, time.time() - 3600
        self.assertEqual(panel.progress_info(midnight)[0], [])
        metrics = {"check": {"strict": 0.78}, "top": {"sure": {"steps": [[9.1, 0.93, 0.004], [8.9, 0.91, 0.011], [8.0, 0.8, 0.049]]}}}
        with mock.patch.dict(panel.model.d, {"metrics": metrics}):                  # сразу после обновления: числа прежнего обучения
            meters, about = panel.progress_info(midnight)
        self.assertEqual([m["value"] for m in meters], [0.91, 0.8, 0.78])
        self.assertIn("последнего обучения", about)
        row = lambda ago, value: {"ts": time.time() - ago, "n": 9, "one": value, "five": value - 0.1, "pairs": value - 0.2}
        store.put("progress", [row(9000, 0.9)])
        self.assertIsNone(panel.progress_info(midnight)[0][0]["was"])               # сегодня ещё не считали
        store.put("progress", [row(99000, 0.8), row(9000, 0.9), row(900, 0.91), row(60, 0.96)])
        meters, about = panel.progress_info(midnight)
        self.assertEqual([(m["value"], m["was"]) for m in meters], [(0.96, 0.9), (0.86, 0.8), (0.76, 0.7)])
        self.assertIn("взята", about)
        self.assertIn("дали исправленные старые оценки", about)
        store.put("super", {"past": [{"ts": 1, "n": 40, "top": [7, 10]}] * 3})
        about = panel.super_info(time.time(), 45)["about"]
        self.assertIn("понравились 21 из 30", about)
        self.assertIn("осталось 45, это подходов: 3", about)

    def test_scale_growth_is_shown_by_day_and_after_each_round(self):
        store, panel, now = self.app.store, self.panel, time.time()
        midnight = time.mktime((*time.localtime(now)[:3], 0, 0, 0, 0, 0, -1))
        self.assertEqual(panel.progress_days(midnight), ([], ""))
        row = lambda ts, pairs: {"ts": ts, "n": 9, "one": 0.9, "five": 0.8, "pairs": pairs}
        rows = [row(midnight - 5 * 86400, 0.77), row(midnight - 40000, 0.775), row(midnight - 30000, 0.78), row(midnight + 1, 0.782), row(midnight + 2, 0.781)]
        store.put("progress", rows)
        store.put("super", {"past": [{"ts": midnight + 1, "n": 40}, {"ts": midnight + 2, "n": 40}, {"ts": midnight - 30000, "n": 40}]})
        days, whole = panel.progress_days(midnight)
        self.assertEqual([(d["day"], d["more"], d["rounds"]) for d in days], [("сегодня", "+0,1", 2), ("вчера", "+1,0", 1)])
        self.assertEqual(whole, "+1,1")
        self.assertEqual([APP.signed(v) for v in (0.0004, -0.002, 0.0123)], ["0", "−0,2", "+1,2"])
        self.assertEqual(panel.progress_news(midnight), "")                       # старое не новость
        store.put("progress", rows + [row(midnight + 3, 0.784)])
        self.assertEqual(panel.progress_news(midnight), "📈 Шкала 78,4%: +0,3 за круг, +0,4 за сегодня.")
        self.assertEqual(panel.progress_news(midnight), "")

    def test_first_scale_is_compared_with_the_last_training_and_old_days_shrink(self):
        store, now = self.app.store, time.time()
        y, strict = [9.0, 1.0] * 200, [7.0, 3.0] * 200
        sure = {"steps": [[9.1, 0.93, 0.01], [8.0, 0.8, 0.05]]}
        store.put("model", {**store.get("model"), "stamp": now - 86400, "metrics": {"check": {"strict": 0.78}, "top": {"sure": sure}}})
        APP.note_progress(store, strict, y, range(400))
        rows = store.get("progress")
        self.assertEqual([(r["one"], r["five"], r["pairs"]) for r in rows][0], (0.93, 0.8, 0.78))
        self.assertEqual((len(rows), rows[1]["pairs"]), (2, 1.0))
        store.put("progress", [{**rows[0], "ts": now - 6 * 86400 + n, "pairs": n / 100} for n in range(3)] + rows)
        APP.note_progress(store, strict, y, range(400))
        self.assertIn(len(store.get("progress")), (4, 5))                         # от давнего дня остался последний замер
        self.assertEqual(store.get("progress")[-4]["pairs"], 0.02)

    def test_checked_ratings_leave_room_for_other_suspects(self):
        samples = [(None, None, None, n + 1) for n in range(1000)]
        y, strict = [9.0] * 500 + [1.0] * 500, [float(n) for n in range(1000)]
        found = APP.find_suspects(samples, y, strict)
        self.assertEqual(len(found), 300)
        rest = APP.find_suspects(samples, y, strict, set(found[:100]))
        self.assertFalse(set(rest) & set(found[:100]))

    def test_night_looks_at_everything_trains_and_reports(self):
        store = self.app.store
        limit = mock.patch.object(APP, "PHONE_TOP", 2)
        limit.start()
        self.addCleanup(limit.stop)
        few = len(APP.phone_vector_targets(store)[1])
        self.panel.night_toggle({"hour": 7})
        self.assertGreater(len(APP.phone_vector_targets(store)[1]) + self.panel.night_counts()["seen"], few)
        self.assertTrue(self.panel.smart_on)
        night = store.get("night")
        self.assertTrue(APP.NIGHT_FINISH < night["until"] - time.time() <= 25 * 3600 + APP.NIGHT_FINISH)
        self.assertEqual(time.localtime(night["until"])[3:5], (7, 0))
        self.spin(12)
        self.ran.clear()
        store.put("night", {**store.get("night"), "stage": "look", "until": time.time() + 60, "finish": 3600})
        self.spin(3)
        self.assertEqual(self.ran[0], "train")
        report = self.panel.night_info()
        self.assertFalse(report["on"])
        self.assertIn("Угадывает ваш вкус вслепую", report["text"])
        self.assertIn("Почему нет новых: ", report["text"])
        self.assertFalse(self.panel.smart_on)                    # вернулось, как было вечером

    def test_night_keeps_the_evening_model_when_training_got_worse(self):
        store = self.app.store
        evening = store.get("model")
        with mock.patch.object(self.panel, "night_quality", side_effect=[(None, 0.9), (None, 0.8), (None, 0.9)]):
            self.panel.night_toggle({"hour": 7})
            store.put("night", {**store.get("night"), "stage": "look", "until": time.time() + 60, "finish": 3600})
            self.spin(1)
            kept = store.get("night_model")
            self.assertEqual(store.get("night")["stage"], "train")
            self.spin(2)
        self.assertEqual((store.get("model")["stamp"], kept["stamp"]), (evening["stamp"],) * 2)
        self.assertIn("оставил вечернюю", self.panel.night_info()["text"])

    def test_autopilot_starts_the_night_by_itself_while_the_phone_is_idle(self):
        panel, store = self.panel, self.app.store
        panel.start("scores")
        now = time.time()
        with mock.patch.object(APP, "NIGHT_HOURS", (time.localtime(now).tm_hour,)):
            self.assertFalse(panel.night_due(now))                # автопилот выключен
            panel.smart_on = True
            panel.smart_set(pilot=True)
            self.assertTrue(panel.night_due(now))
            panel.last_user = now - 60
            self.assertFalse(panel.night_due(now))                # телефоном пользуются
            panel.last_user = 0
            panel.smart_settings({"night": 0})
            self.assertFalse(panel.night_due(now))
            panel.smart_settings({"night": 1})
            panel.smart_tick()
            self.assertTrue(panel.night_info()["on"])
            panel.night_toggle({})
            self.assertFalse(panel.night_due(now + 60))           # остановили вручную: этой ночью больше не начинает
        self.assertTrue(panel.smart_on)
        self.assertFalse(panel.night_due(now + 86400))            # не те часы

    def test_home_screen_offers_one_useful_step(self):
        panel, store = self.panel, self.app.store

        def step():
            panel._home_cache = (0.0, {})
            return panel.status()["home"]["next"]["open"]
        with store.db:
            kept = store.db.execute("SELECT * FROM ratings").fetchall()
        self.assertEqual(step(), "grid_btn")                      # оценок меньше 30
        with store.db as db:
            for n in range(40):
                db.execute("INSERT INTO ratings(fkey,dhash,path,score,feats,session,ts,pred,origin,ver) VALUES(?,?,?,?,?,1,?,5,'manual',?)",
                           (f"x{n}", f"{n + 1:016x}", "", 9.0 if n % 2 else 1.0, b"", 100.0, APP.FEATURE_VERSION))
            db.execute("UPDATE ratings SET pred=NULL")            # прогнозов ещё не было: об ошибках модели судить рано
        self.assertGreater(len(kept), 0)
        self.assertEqual(step(), "p_btn")
        panel.smart_on = True
        panel.smart_set(pilot=True)
        self.assertEqual(step(), "nav_sites")
        panel.smart_settings({"links": "https://a.example/tag/x/"})
        self.assertEqual(step(), "g_super")
        store.put("super", {"rows": [["top", 8.0, 9.0, True]], "plan": dict(APP.SUPER)})
        panel._home_cache = (0.0, {})
        self.assertEqual(panel.status()["home"]["next"]["button"], "Продолжить подход")
        panel.smart_settings({"night": 0})
        self.assertEqual(step(), "s_night")                       # без ночной учёбы модель теряет больше
        ids = set(re.findall(r'id="([^"]+)"', APP.PANEL))
        self.assertLessEqual({"grid_btn", "p_btn", "nav_sites", "l_open", "live_open", "t_open", "g_super"}, ids)

    def test_night_does_not_go_back_to_a_model_checked_the_old_way(self):
        store = self.app.store
        store.put("model", {**store.get("model"), "rev": 1})
        with mock.patch.object(self.panel, "night_quality", side_effect=[(None, 0.92), (None, 0.8), (None, 0.8)]):
            self.panel.night_toggle({"hour": 7})
            store.put("night", {**store.get("night"), "stage": "look", "until": time.time() + 60, "finish": 3600})
            self.spin(3)
        self.assertEqual(store.get("model")["rev"], APP.MODEL_REV)
        self.assertIn("80.0%. С вечерним числом не сравниваю", self.panel.night_info()["text"])

    def test_night_compares_with_the_model_that_knows_your_night_ratings(self):
        store, panel = self.app.store, self.panel
        with mock.patch.object(panel, "night_quality", side_effect=[(None, 0.9), (None, 0.8), (None, 0.81), (None, 0.81)]):
            panel.night_toggle({"hour": 7})
            learned = {**store.get("model"), "stamp": time.time() + 1}       # днём бы это сделало дообучение после урока
            store.put("model", learned)
            store.put("night", {**store.get("night"), "ratings": panel.ratings_count() - 40,
                                "until": time.time() + 60, "finish": 3600})
            self.spin(1)
            self.assertEqual(store.get("night_model")["stamp"], learned["stamp"])
            self.spin(2)
        text = panel.night_info()["text"]
        self.assertIn("90.0% → 81.0%", text)                 # честно: новые оценки труднее
        self.assertNotIn("не получилось лучше", text)         # но модель, которая их знает, осталась

    def test_looking_at_photos_gives_way_to_training_on_your_ratings(self):
        store, panel = self.app.store, self.panel
        panel.job_act, panel.model = "phone-vec", APP.load_model(store)
        store.put("hurry", None)
        go_on = APP.portion(store, time.time() + 600)
        self.assertTrue(go_on())
        with mock.patch.object(panel, "busy", return_value=True), mock.patch.object(APP, "retrain_gap", return_value=0):
            store.put("autotrain_n", 0)
            panel.start = lambda act, extra=(): APP.Panel.start(panel, act, extra)     # настоящая очередь
            self.assertTrue(panel.autotrain())
            self.assertEqual(panel.waiting, [("train-quick", ())])
            self.assertFalse(go_on())                          # порция закончится сейчас, а не через 10 минут
            self.assertFalse(panel.autotrain())                # второй раз в очередь не встаёт
            panel.waiting.clear()
            panel.job_act = "train"
            self.assertFalse(panel.autotrain())
        self.assertFalse(APP.portion(store, time.time() - 1)())

    def test_night_returns_the_old_view_together_with_the_old_model(self):
        store = self.app.store
        with mock.patch.object(self.panel, "night_quality", side_effect=[(None, 0.9), (None, 0.8), (None, 0.9)]):
            self.panel.night_toggle({"hour": 7})
            store.put("night", {**store.get("night"), "stage": "look", "until": time.time() + 60, "finish": 3600})
            self.spin(1)
            store.put("phone_view", "whole")                       # обучение переключило взгляд, но стало хуже
            store.put("view_check", {"center": .8, "whole": .82, "n": 9, "rated": 9, "win": True, "ts": 1})
            self.spin(2)
        self.assertEqual(APP.phone_view(store), "center")
        self.assertFalse(store.get("view_check")["win"])

    def test_comparison_of_views_starts_by_itself(self):
        store, panel = self.app.store, self.panel
        panel.start("scores")
        panel.smart_on = True
        panel.smart_set(full_ts=time.time(), harvest_next=time.time() + 999, vision_next=time.time() + 999, sighted=True)
        store.put("view_ready", True)
        self.ran.clear()
        panel.smart_tick()
        self.assertEqual((self.ran, store.get("view_ready")), (["train"], None))

    def test_day_does_not_look_again_at_photos_colab_has_seen(self):
        store = self.app.store
        targets = lambda: APP.phone_vector_targets(store)[1]
        some = list(targets())[:2]
        self.assertEqual(len(some), 2)
        with store.db:
            store.db.executemany("INSERT INTO photo_vectors VALUES(?,?,?)", [(h, b"12", "m") for h in some])
        store.put("model", {**store.get("model"), "emb": {"share": 0.5, "both": {"w": 0.5, "share": 0.5}}})
        self.assertFalse(set(some) & set(targets()))             # днём хватает мнения сильной нейросети
        store.put("night", {"stage": "look"})
        self.assertTrue(set(some) <= set(targets()))             # ночью нужно второе

    def test_night_trial_is_short(self):
        self.panel.night_toggle({"hour": "0"})
        night = self.app.store.get("night")
        self.assertAlmostEqual(night["until"] - time.time(), 1200, delta=5)
        self.assertEqual(night["finish"], 600)

    def test_lessons_show_fewer_unfamiliar_photos_when_they_are_disliked(self):
        self.assertEqual(self.panel.lesson_new(), 10)
        self.app.store.put("lessons", [{"ts": 1, "top": [20, 30], "new": [n, 10]} for n in (1, 0, 0)])
        self.assertEqual(self.panel.lesson_new(), 3)
        self.app.store.put("lessons", [{"ts": 1, "top": [20, 30], "new": [n, 10]} for n in (4, 2)])
        self.assertEqual(self.panel.lesson_new(), 10)

    def test_copy_of_a_liked_photo_is_not_offered_again(self):
        """Тот же кадр под другим именем (скачан с другого сайта) не должен вернуться в «Лучшие»."""
        page = self.panel.best_grid({})["items"]
        item = self.panel.best_items[page[0]["id"]]
        with self.app.store.db as db:
            db.execute("INSERT INTO ratings VALUES('other',?,?,9,?,1,1,NULL,'manual',?)",
                       (f"{item['dhash'] ^ 1:016x}", "/elsewhere.jpg", b"", APP.FEATURE_VERSION))
        shown = [self.panel.best_items[x["id"]]["path"] for x in self.panel.best_grid({})["items"]]
        self.assertNotIn(item["path"], shown)

    def test_seen_but_not_downloaded_photos_are_remembered_as_weak_hints(self):
        self.panel.start("scores")
        db = self.app.store.db
        ids = [x["id"] for x in self.panel.best_grid({})["items"]]
        items = [self.panel.best_items[i] for i in ids]
        self.panel.best_grid({"shown": []})                      # новая страница, первая ушла без просмотра
        ids = [x["id"] for x in self.panel.best_grid({})["items"]]
        items = [self.panel.best_items[i] for i in ids]
        ratings = db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        self.panel.grab({"id": ids[0]})
        self.panel.best_opened -= 10
        self.panel.best_grid({"shown": ids})
        seen = APP.ignored_photos(self.app.store)
        self.assertEqual(set(seen), {i["dhash"] for i in items[1:]} - {items[0]["dhash"]})
        self.assertEqual(db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0], ratings + 1)   # это не оценки
        page = [x["id"] for x in self.panel.best_grid({})["items"]]
        self.panel.best_grid({"shown": page})                    # промелькнула меньше чем за 4 секунды
        self.assertEqual(APP.ignored_photos(self.app.store), seen)

    def test_ignored_photos_pull_similar_ones_down(self):
        import numpy as np
        rng = np.random.default_rng(1)
        X = rng.normal(size=(90, 6))
        y = np.where(X[:, 0] > 0, 9.0, 1.0)
        spot = np.array([2.0, 3.0, 0, 0, 0, 0])
        vectors = {n: (spot + rng.normal(size=6) * 0.1) for n in range(1000, 1020)}
        fit = lambda ignored: APP.head_state(X, y, np.ones(90), list(range(90)), 1.0, None, vectors, ignored)
        score = lambda s: float((spot - s["mean"]) / np.array(s["std"]) @ s["w"] + s["bias"])
        plain, taught = fit(()), fit(list(vectors))
        self.assertLess(score(taught), score(plain))
        self.assertEqual(taught["n"], 90)

    def test_autopilot_puts_the_best_new_photos_into_a_folder(self):
        store, panel = self.app.store, self.panel
        panel.start("scores")
        rated = {r[0] for r in store.db.execute("SELECT path FROM ratings")}
        ratings = store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        panel.smart_settings({"take": 3})
        self.spin(1)
        self.assertNotIn("take", self.ran)                       # выключен: ничего не копирует
        with mock.patch.multiple(APP, SERIES_SIMILAR=2.0, AUTO_PICK_FROM=5, MIN_BEST_QUALITY=-1):
            self.assertIn("негде искать", panel.pilot_toggle({}))
            self.spin()
            files = sorted(self.app.best_dir.glob("Авто/*"))
            self.assertEqual((len(files), self.ran.count("take")), (3, 1))      # раз в день
            self.assertEqual(len(store.get("auto_picked")), 3)
            source = next(p for p in panel.scores if Path(p).read_bytes() == files[0].read_bytes())
            self.assertNotIn(source, rated)
            panel.smart_set(pick_ts=0)
            self.spin(1)
            again = store.get("auto_picked")
            self.assertEqual((len(again), len(set(again))), (6, 6))             # уже отложенное не повторяется
            shown = panel.recent_photos({"kind": "picked"})["items"]
            self.assertEqual([f"{panel.recent_items[x['id']]['dhash']:016x}" for x in shown], again[3:] + again[:3][::-1])
            self.assertEqual([p.name for p in self.app.best_dir.iterdir()], ["Авто"])    # всё в одной папке
            self.assertEqual({code for _f, code in panel.kept_files("auto")}, set(again))
        self.assertEqual(store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0], ratings)   # это не лайки
        self.assertTrue(panel.smart_info()["pilot"])
        panel.pilot_toggle({})
        self.assertFalse(panel.smart_on or panel.smart_info().get("pilot"))

    def test_take_gives_exactly_the_asked_number_best_first_from_all_folders(self):
        store, panel = self.app.store, self.panel
        for folder in ("Harvest/x", "Camera", "DCIM/deep/er"):
            for i in range(6):
                make_photo(self.root / folder / f"t{i}.jpg", 0.9 - 0.12 * i, 7000 + i + 40 * len(folder))
        with mock.patch.multiple(APP, MIN_BEST_QUALITY=-1, SERIES_SIMILAR=2.0):
            panel.start("scan")
            panel.start("scores")
            self.app.focus = "Camera"                            # выбранная в панели папка отбору не мешает
            text = panel.take({"count": 12})
            self.assertIn("12", text)
            codes, scores = store.get("auto_picked"), {}
            for path, hsh in store.db.execute("SELECT path,dhash FROM photos"):
                scores[hsh] = panel.scores.get(path, (0,))[0]
            self.assertEqual(len(codes), 12)
            self.assertEqual(panel.smart_settings()["take"], 12)
            got = [scores[c] for c in codes]
            self.assertEqual(got, sorted(got, reverse=True))     # сначала самые высокие баллы
            self.assertIn("Отобрал 12", panel.done)
            self.assertIn("/10: ", panel.done)
            rated = {r[0] for r in store.db.execute("SELECT dhash FROM ratings")}
            self.assertFalse(rated & set(codes))
            panel.smart_settings({"floor": 0})
            panel.take({"count": 500})                           # больше, чем есть: честно сказать сколько
            self.assertIn("Просили 500", panel.done)
            panel.take({"count": 5})
            self.assertIn("Новых достойных фото нет", panel.done)

    def test_take_goes_lower_only_when_the_worthy_ones_run_out(self):
        item = lambda n, score: {"dhash": n, "score": score, "path": str(n)}
        pool = [item(n, 9 - n * 0.5) for n in range(8)]
        model = SimpleNamespace(d={"odds": [[9, 0.9], [0, 0.0]]})
        plain = lambda items, taken, variety=True, series=None: (i for i in items if i["dhash"] not in taken and not taken.add(i["dhash"]))
        last = lambda items, seen: ((i, i["dhash"] == 0) for i in items)       # самое высокое: кадр уже виденной съёмки
        with mock.patch.multiple(APP, distinct=plain, series_last=last):
            order = [i["dhash"] for i in APP.take_order(model, pool, set(), [], 70, True)]
            self.assertEqual(order, [1, 2, 3, 4, 0, 5, 6, 7])
            self.assertEqual([i["dhash"] for i in APP.take_order(model, pool, set(), [], 70, False)], list(range(8)))
            rule = {"score": 8.0}                                   # «режим 95%»: до нужного числа слабыми не добиваем
            self.assertEqual([i["dhash"] for i in APP.take_order(model, pool, set(), [], 70, False, rule)], [0, 1, 2])

    def test_sure_mode_works_in_top_picking_and_download(self):
        store, panel = self.app.store, self.panel
        for i in range(12):
            make_photo(self.root / "Harvest/x" / f"t{i}.jpg", 0.9 - 0.06 * i, 7000 + 41 * i)
        with mock.patch.multiple(APP, MIN_BEST_QUALITY=-1, SERIES_SIMILAR=2.0):
            panel.start("scan")
            panel.start("scores")
            new = sorted((panel.scores[i["path"]][0] for i in APP.candidates(self.app)), reverse=True)
            line = new[4]
            data = store.get("model")
            data["metrics"]["top"] = {"p5": 1, "p10": 1, "ndcg": 1, "gold10": 1, "before": {"p10": 1, "ndcg": 1}, "strict": {},
                                      "sure": {"score": line, "good": 0.96, "share": 0.02, "steps": [[line, 0.96, 0.02]]}}
            store.put("model", data)
            panel.model = APP.load_model(store)
            above = sum(score >= line for score in new)
            page = panel.recent_photos({"kind": "top"})
            self.assertEqual((page["sure"]["on"], page["sure"]["good"]), (False, 0.96))
            panel.smart_settings({"sure": 1})
            page = panel.recent_photos({"kind": "top"})
            self.assertEqual((page["sure"]["on"], page["sure"]["now"]), (True, above))
            self.assertTrue(page["items"] and len(page["items"]) <= above)
            panel.recent_rate({"id": page["items"][0]["id"], "answer": "bad"})
            code = f"{panel.recent_items[page['items'][0]['id']]['dhash']:016x}"
            self.assertEqual(store.get("sure_picked"), [code])      # на своих ошибках режим себя проверяет
            self.assertEqual(panel.recent_photos({"kind": "top"})["sure"]["seen"], 1)
            panel.take({"count": 50})
            picked = store.get("auto_picked")
            self.assertTrue(0 < len(picked) < above)
            scores = {hsh: panel.scores[path][0] for path, hsh in store.db.execute("SELECT path,dhash FROM photos") if path in panel.scores}
            self.assertTrue(all(scores[c] >= line - 0.001 for c in picked))
            self.assertIn("Режим 95%", panel.done)
            self.assertEqual(set(store.get("sure_picked")), {code, *picked})
            panel.take({"count": 50})
            self.assertIn("почти верных сейчас нет", panel.done)
            self.assertIsNone(panel.recent_photos({"kind": "doubt"})["sure"])

    def test_candidates_are_looked_at_before_the_choice(self):
        import numpy as np
        pool = [{"dhash": n, "path": f"/{n}", "score": 9 - n / 10, "doubt": 0, "blob": b""} for n in range(30)]
        model = SimpleNamespace(d={"emb2": {"share": 1}})
        store, looked = self.app.store, []
        store.put("scores", {"s": {i["path"]: (i["score"], 0) for i in pool}})
        def look(app, seconds, only):
            looked.append(sorted(int(h, 16) for h in only))
            APP.PHONE_VECS.update({int(h, 16): np.ones(2) for h in only})
            return len(only), 0, 0
        def score(model, item):
            item["score"] = 1.0 if item["dhash"] < 6 else 9 - item["dhash"] / 10      # вблизи первые шесть оказались плохими
        with mock.patch.multiple(APP, phone_vector_index=look, apply_model=score, guess_ahead=lambda m, items: items,
                                 phone_vectors=lambda s: None, emb_vectors=lambda s: None), \
                mock.patch.dict(APP.PHONE_VECS, clear=True):
            deep = lambda: [i for i in sorted(pool, key=lambda i: -i["score"]) if i["dhash"] not in (6, 7, 8)][:3]
            self.assertEqual(APP.take_look(self.app, model, pool, 3, deep), 12)
            self.assertTrue(all(i["dhash"] in APP.PHONE_VECS for i in deep()))
        self.assertEqual(looked, [list(range(9)), [9, 10, 11]])  # отбор дошёл глубже просмотренного: досмотрели и этих
        self.assertEqual(store.get("scores")["s"]["/0"][0], 1.0)
        with mock.patch.object(APP, "phone_vector_index", side_effect=RuntimeError("нет сети")), silence(), \
                mock.patch.dict(APP.PHONE_VECS, clear=True):
            self.assertEqual(APP.take_look(self.app, model, pool, 3, lambda: pool[:3]), 0)   # нейросети нет: отбор всё равно состоится

    def test_failed_take_is_retried_in_an_hour_not_every_tick(self):
        with mock.patch.multiple(APP, AUTO_PICK_FROM=5):
            self.panel.start("scores")
            self.panel.smart_set(pilot=True)
            self.panel.smart_on = True
            with mock.patch.object(APP, "take_best", side_effect=OSError("диск")):
                self.spin()
            self.assertEqual(self.ran.count("take"), 1)
            self.assertFalse(self.panel.take_due(time.time()))
            self.assertTrue(self.panel.take_due(time.time() + 3700))
            store = self.app.store
            store.put("night", {"stage": "look"})                # ночью сначала учёба, отбор утром
            self.assertFalse(self.panel.take_due(time.time() + 3700))

    def test_new_photos_are_listed_first_and_scores_can_be_corrected(self):
        db, panel = self.app.store.db, self.panel
        panel.start("scores")
        with db:
            db.execute("UPDATE photos SET mtime=mtime+99999 WHERE path=(SELECT path FROM photos WHERE dhash NOT IN "
                       "(SELECT dhash FROM ratings) ORDER BY path LIMIT 1)")
        newest = db.execute("SELECT path FROM photos ORDER BY mtime DESC").fetchone()[0]
        items = panel.recent_photos({})["items"]
        first = items[0]
        self.assertEqual((panel.recent_items[first["id"]]["path"], first["mine"]), (newest, ""))
        count = lambda: db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        before = count()
        self.assertEqual(panel.recent_rate({"id": first["id"], "answer": "wow"})["mine"], "wow")
        self.assertEqual(panel.recent_rate({"id": first["id"], "answer": "bad"})["mine"], "bad")    # передумали
        self.assertEqual(count(), before + 1)
        self.assertEqual(panel.recent_rate({"id": first["id"], "answer": "bad"})["mine"], "")       # отменили
        self.assertEqual(count(), before)
        self.assertFalse([x for x in items if x["mine"]])        # оценённое среди новых не показывается
        panel.recent_rate({"id": first["id"], "answer": "like"})
        paths = lambda got: [panel.recent_items[x["id"]]["path"] for x in got["items"]]
        self.assertNotIn(newest, paths(panel.recent_photos({})))
        mine = panel.recent_photos({"kind": "mine"})             # зато есть в своём списке, последнее первым
        self.assertEqual(paths(mine)[0], newest)
        self.assertTrue(all(x["mine"] for x in mine["items"]))
        self.assertEqual(panel.recent_rate({"id": mine["items"][0]["id"], "answer": "bad"})["mine"], "bad")
        with db:
            db.execute("DELETE FROM ratings WHERE path=?", (newest,))
        old = panel.recent_photos({"kind": "mine"})["items"][0]  # исправленное можно вернуть
        other = "bad" if old["mine"] != "bad" else "like"
        self.assertEqual(panel.recent_rate({"id": old["id"], "answer": other})["mine"], other)
        self.assertEqual(panel.recent_rate({"id": old["id"], "answer": other})["mine"], old["mine"])
        self.assertEqual(count(), before)

    def test_restarting_the_panel_does_not_make_old_ratings_fade(self):
        store = self.app.store
        weights = lambda: sorted((s[3], s[2]) for s in APP.load_samples(store))
        before = weights()
        with store.db:
            store.db.execute("UPDATE ratings SET session=session+40 WHERE rowid%2")
        self.assertEqual(weights(), before)
        with store.db:
            store.db.execute("UPDATE ratings SET ts=ts-86400*3650 WHERE rowid%2")
        self.assertAlmostEqual(min(w for _h, w in weights()) / min(w for _h, w in before), 0.7, places=2)

    def test_mood_of_a_day_is_found_only_when_there_is_enough_to_judge(self):
        y = [8.5, 1.0] * 30
        kind, strict = [v - 0.2 for v in y], [min(10, v + 1.5) for v in y]     # вслепую: обычный день и строгий
        moods = APP.day_moods(["a"] * 60 + ["b"] * 60 + ["c"] * 9 + ["d"] * 60, y + y + y[:9] + [1.0] * 60,
                              kind + strict + strict[:9] + [5.0] * 60)
        self.assertEqual(set(moods), {"a", "b"})              # мало оценок и одни дизлайки не считаются
        self.assertLess(moods["b"], moods["a"])
        self.assertLessEqual(max(map(abs, moods.values())), APP.MOOD_MAX)
        self.assertEqual(APP.day_moods(["a"] * 60, y, strict), {})             # один день сравнить не с чем

    def test_more_photos_are_taken_where_they_are_tastier(self):
        panel, db = self.panel, self.app.store.db
        folder = self.root / "Harvest" / "x"
        folder.mkdir(parents=True)
        good, poor, new = "https://a.example/tag/good", "https://a.example/tag/poor", "https://b.example/tag/new"
        rows = []
        with db:
            for i in range(120):
                name, liked = f"{i}.jpg", i < 60 and i % 2 == 0
                rows.append(json.dumps({"file": name, "start": good if i < 60 else poor, "page": "https://a.example/p"}))
                db.execute("INSERT INTO photos(path,dhash) VALUES(?,?)", (str(folder / name), f"{i:016x}"))
                db.execute("INSERT INTO ratings VALUES(?,?,?,?,?,1,1,NULL,'manual',1)",
                           (f"k{i}", f"{i:016x}", name, 9 if liked else 1, b""))
        (folder / "harvest_manifest.jsonl").write_text("\n".join(rows + ["broken"]), encoding="utf-8")
        shares, _value = panel.source_shares([good, poor, new], 300)
        self.assertGreater(shares[good], shares[new])
        self.assertGreater(shares[new], shares[poor])
        self.assertGreaterEqual(shares[poor], 20)             # слабому источнику остаётся шанс
        self.assertAlmostEqual(sum(shares.values()), 300, delta=3)
        self.assertEqual(panel.favourite_links(), [good])     # поле ссылок пустое: идём туда, где уже нравилось

    def test_cleaning_a_folder_moves_only_marked_photos_and_can_be_undone(self):
        panel, store, folder = self.panel, self.app.store, self.root / "Мои фото"
        for i in range(6):
            make_photo(folder / f"{i}.jpg", 0.9, 4000 + i)
        shutil.copyfile(folder / "5.jpg", folder / "copy.jpg")
        APP.scan(self.app)
        panel.folder_rows = panel.scan_folders()
        hashes = dict(store.db.execute("SELECT path,dhash FROM photos"))
        with store.db:
            for name, score in (("0.jpg", 9), ("1.jpg", 1), ("copy.jpg", 9)):
                path = str(folder / name)
                store.db.execute("INSERT OR REPLACE INTO ratings VALUES(?,?,?,?,?,1,?,NULL,'manual',?)",
                                 (name, hashes[path], path, score, b"", time.time(), APP.FEATURE_VERSION))
        self.assertIn("Выберите", panel.sweep_list({"folder": "../x"})["msg"])
        with mock.patch.object(APP, "MIN_BEST_QUALITY", -1):
            got = panel.sweep_list({"folder": "Мои фото", "kind": "junk", "fresh": True})
        found = {Path(panel.sweep_items[x["id"]]["path"]).name: x for x in got["items"]}
        self.assertEqual({n: x["why"] for n, x in found.items()}, {"1.jpg": "ваш 👎"})      # лайк и его копия под защитой
        self.assertIn("Убрал фото: 1", panel.sweep_go({"ids": [found["1.jpg"]["id"], 999999]})["msg"])
        moved = self.root / APP.SWEEP_DIR / "Мои фото" / "1.jpg"
        self.assertTrue(moved.is_file() and not (folder / "1.jpg").exists())
        APP.scan(self.app)
        self.assertFalse([i for i in APP.candidates(self.app) if APP.SWEEP_DIR in i["path"]])
        self.assertIn("Вернул на место фото: 1", panel.sweep_go({"undo": True})["msg"])
        self.assertTrue((folder / "1.jpg").is_file() and not moved.exists())
        self.assertIn("нечего", panel.sweep_go({"undo": True})["msg"])
        self.assertEqual(store.db.execute("SELECT path FROM ratings WHERE fkey='1.jpg'").fetchone()[0], str(folder / "1.jpg"))

    def test_autopilot_looks_elsewhere_when_links_ran_dry(self):
        panel, live = self.panel, Path(self.app.db_path).parent / "harvest_live.json"
        panel.toggle_tag("beach", "https://a.example/tag/beach")
        links = "https://a.example/tag/old"
        self.assertEqual(panel.fresh_places(links), [])                  # сборов ещё не было
        beach = ["https://a.example/tag/beach"]
        for saved, wanted in ((30, []), (3, beach), (0, beach)):          # собрал меньше четверти: новое кончается
            live.write_text(json.dumps({"done": True, "target": 100, "sites": {"a": {"saved": saved}}}), encoding="utf-8")
            self.assertEqual(panel.fresh_places(links), wanted)
        live.unlink()
        self.assertEqual(panel.fresh_places(links, True), beach)          # автопилот пробует свои места всегда
        self.assertEqual(panel.fresh_places("https://a.example/tag/beach"), [])

    def test_places_come_from_tags_seen_on_your_sites_and_take_turns(self):
        panel, now = self.panel, time.time()
        site = self.root / "Harvest" / "a.example"
        site.mkdir(parents=True)
        tags = {name: f"https://a.example/tag/{name}" for name in ("beach", "sea", "forest", "city", "night", "snow")}
        panel._tag_files = (0.0, {}, {})
        (site / "tag_links.json").write_text(json.dumps(tags), encoding="utf-8")
        for name in tags:
            panel.toggle_tag(name, "")
        first = panel.fresh_places("https://a.example/", True)
        self.assertEqual(len(first), APP.PLACES_MORE)
        self.app.store.put("place_used", dict.fromkeys(first, now))
        second = panel.fresh_places("https://a.example/", True)
        self.assertFalse(set(first) & set(second))
        self.assertTrue(set(first) | set(second) <= set(tags.values()))

    def test_autopilot_takes_many_places_when_links_give_only_repeats(self):
        panel, live = self.panel, Path(self.app.db_path).parent / "harvest_live.json"
        site = self.root / "Harvest" / "a.example"
        site.mkdir(parents=True)
        names = [a + b for a in ("beach", "sea", "forest", "city", "night", "snow", "lake") for b in ("", " red", " blue", " old", " new", " big", " wide")]
        tags = {name: "https://a.example/tag/" + name.replace(" ", "-") for name in names}
        panel._tag_files = (0.0, {}, {})
        (site / "tag_links.json").write_text(json.dumps(tags), encoding="utf-8")
        for name in tags:
            panel.toggle_tag(name, "")
        for skipped, pilot, count in ((800, True, APP.PLACES_STUCK), (100, True, APP.PLACES_MORE), (800, False, 0)):
            live.write_text(json.dumps({"done": False, "target": 9000, "sites": {
                "a": {"saved": 130, "skipped": skipped, "looked": 100, "trusted": 100}}}), encoding="utf-8")
            self.assertEqual(len(panel.fresh_places("https://a.example/", pilot)), count)

    def test_second_network_waits_while_the_harvester_uses_it(self):
        panel = self.panel
        panel.start("scores")
        panel.smart_on = True
        panel.model.d["rev"] = APP.MODEL_REV
        panel.smart_set(full_ts=time.time(), scores_ts=time.time(), harvest_next=time.time() + 999, need_scores=False)
        live = Path(self.app.db_path).parent / "live.json"
        for until, busy, ran in ((time.time() + 60, 90, []), (0, 90, ["phone-vec"]), (time.time() + 60, 20, ["phone-vec"])):
            live.write_text(json.dumps({"judge": [busy * 2, 50, 100, 2]}), encoding="utf-8")     # занята busy% времени
            with mock.patch.object(panel, "harvest_running", return_value=True):
                panel.harvest = {"judge_until": until, "live": str(live)}
                self.app.store.put("phone_vec", None)
                panel.smart_set(sighted=True, sighted_big=True, need_scores=False)
                self.ran.clear()
                panel.smart_tick()
                self.assertEqual(self.ran, ran)

    def running(self, live, **more):
        """Идущий сбор с таким табло."""
        path = Path(self.app.db_path).parent / "live.json"
        path.write_text(json.dumps(live), encoding="utf-8")
        proc = SimpleNamespace(poll=lambda: None, returncode=0, terminate=lambda: None)
        self.panel.harvest = {"proc": proc, "live": str(path), "log": str(path), **more}
        return mock.patch.object(self.panel, "harvest_running", return_value=True)

    def strong_only(self, seen, need):
        """Модель, где судит только сильная нейросеть, а быстрая посмотрела seen оценённых из need."""
        eye = Path(self.app.db_path).parent / "fast.onnx"
        eye.write_bytes(b"x")
        self.panel.model = SimpleNamespace(d={"emb": {"share": 0.9}, "metrics": {"pairs": 0.8}, "stamp": 1, "rev": APP.MODEL_REV})
        return mock.patch.multiple(self.panel, fast_missing=lambda: (seen, need)), mock.patch.object(self.app, "vision_model", eye)

    def test_fast_network_is_prepared_even_while_the_strong_one_is_harvesting(self):
        store, started = self.app.store, []
        self.panel.smart_on = True
        self.panel.smart_set(harvest_next=time.time() + 9999, sighted=True, sighted_big=True, full_ts=time.time())
        for seen, queue, want in ((200, None, "phone-vec"), (1000, {"rated": 0, "rest": 0}, "full"),
                                  (999, {"rated": 900, "rest": 0}, "phone-vec"), (1000, {"rated": 900, "rest": 0}, "full")):
            short, eye = self.strong_only(seen, 1000)
            self.panel.smart_set(fast_ts=0)
            self.panel.fast_asked = queue is not None
            store.put("phone_vec", queue)
            with short, eye, mock.patch.multiple(
                    self.panel, judge_busy=lambda now: True, judge_stale=lambda now: "", harvest_running=lambda: True, harvest_waiting=lambda now: False,
                    take_due=lambda now: False, busy=lambda: False, start=lambda act, *a: started.append(act), start_full=lambda: started.append("full"),
                    harvest_stop=lambda who: started.append("пауза")):
                self.panel.smart_tick()
            self.assertEqual(started, {"full": ["пауза", "full"], "phone-vec": ["phone-vec"]}[want], (seen, queue))      # на время обучения сбор уступает
            started.clear()
        self.panel.fast_left = (200, 1000)
        self.assertIn("посмотрела 200 оценённых фото из 1000", self.panel.smart_info()["text"])

    def test_nothing_interrupts_the_fast_network_until_it_has_seen_enough(self):
        panel, now, started = self.panel, time.time(), []
        panel.smart_on = panel.autotrain_on = True
        panel.smart_set(harvest_next=now + 9999, sighted=True, sighted_big=True, full_ts=now)
        quiet = dict(judge_busy=lambda now: True, judge_stale=lambda now: "", harvest_running=lambda: True, harvest_waiting=lambda now: True,
                     busy=lambda: False, start=lambda act, *a: started.append(act), start_full=lambda: started.append("full"), harvest_stop=lambda who: None)

        def tick(seen, **state):
            started.clear()
            panel.smart_set(**{"rush_ts": 0, "vision_next": 0, "fast_ts": 0, **state})
            short, eye = self.strong_only(seen, 1000)
            with short, eye, mock.patch.multiple(panel, **quiet):
                panel.smart_tick()
                trains = bool(panel.autotrain())
            return started[:1], trains
        with self.app.store.db:                                       # оценок уже хватает на дообучение
            self.app.store.db.execute("UPDATE ratings SET ts=?", (now,))
        self.app.store.put("autotrain_n", -999)
        with mock.patch.object(APP, "retrain_gap", lambda total: 5):
            self.assertEqual(tick(300), (["phone-vec"], False))       # ни скан, ни дообучение её не перебивают
            self.assertEqual(tick(300, rush_ts=now - APP.RUSH_MAX - 5), (["scan"], True))      # но не дольше 45 минут подряд
            self.assertEqual(tick(300, vision_next=now + 500), (["scan"], True))               # просмотр не вышел: учимся как обычно
            self.app.store.put("phone_vec", {"rated": 0, "rest": 5})
            self.assertEqual(tick(300), (["scan"], True))             # смотреть больше нечего: по кругу не запускаем
            self.app.store.put("phone_vec", None)
            quiet["harvest_waiting"] = lambda now: False
            self.assertEqual(tick(1000)[0], ["full"])                 # насмотрелась: обучение с ней
            # обучение оборвал перезапуск панели: 6 часов не ждём, но и по кругу не запускаем
            panel.fast_tried = False
            self.assertEqual(tick(1000, fast_ts=now - 60)[0], ["full"])
            self.assertNotEqual(tick(1000, fast_ts=now - 60)[0], ["full"])
            self.assertEqual(tick(1000, fast_ts=now - 1900)[0], ["full"])
            self.app.store.put("train_history", [{"ts": now, "quick": False}])      # обучение дошло до конца, быстрая не помогла
            self.assertNotEqual(tick(1000, fast_ts=now - 1900)[0], ["full"])

    def test_cut_viewing_is_repeated_sooner_for_the_fast_network(self):
        panel = self.panel
        for left, pause in (((1, 9), 600), (None, 3600)):
            panel.fast_left, panel.job_act, panel.done = left, "phone-vec", "Задача прервана, нажмите ещё раз."
            panel.smart_collect()
            self.assertAlmostEqual(panel.smart_get()["vision_next"] - time.time(), pause, delta=5)
        short, eye = self.strong_only(300, 1000)
        with short, eye:
            self.assertIn("Android закрыл подготовку", panel.fast_line())
            panel.smart_on = True
            panel.smart_set(vision_next=0)
            self.app.store.put("phone_vec", {"speed": 1.2})
            self.assertIn("посмотрела 300 из 1000 нужных фото, осталось ≈14 мин.", panel.fast_line())
            self.app.store.put("phone_vec", {"rated": 0, "rest": 5})
            self.assertIn("все 300 оценённых фото, что есть на телефоне, а нужно 1000", panel.fast_line())
        short, eye = self.strong_only(1000, 1000)
        panel.fast_seen = 0
        with short, eye:
            self.assertIn("осталось обучение", panel.fast_line())

    def test_harvest_restarts_when_the_fast_network_is_ready_or_the_model_has_grown(self):
        live, now = {"started": time.time() - 600, "taste": 6, "sites": {}, "code": APP._harvest_module().CODE_MARK}, time.time()
        self.panel.model = SimpleNamespace(d={"stamp": now})
        with self.running(live), mock.patch.object(self.panel, "judge_conf", lambda folder: {"net": "emb2"}):
            self.panel.harvest["net"] = "emb"
            self.assertIn("быстрая", self.panel.judge_stale(now))
            self.panel.harvest["net"] = "emb2"
            self.assertEqual(self.panel.judge_stale(now), "")                # та же нейросеть, сбор недавний
            self.assertIn("новой моделью", self.panel.judge_stale(now + 7 * 3600))
            self.panel.model.d["stamp"] = live["started"] - 5                # модель с тех пор не менялась
            self.assertEqual(self.panel.judge_stale(now + 7 * 3600), "")
        with self.running({**live, "code": 1}):                              # сборщик остался от прошлой версии программы
            self.assertIn("программа обновилась", self.panel.judge_stale(now))

    def test_fast_network_is_not_missing_when_there_is_nothing_to_replace(self):
        self.panel.model = SimpleNamespace(d={"emb2": {"share": 0.5}})
        self.assertIsNone(self.panel.fast_missing())
        eye = self.strong_only(0, 0)[1]
        self.assertIsNone(self.panel.fast_missing())                          # файла быстрой нейросети нет
        with eye:
            total = self.app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
            self.assertEqual(self.panel.fast_missing(), (0, APP.vectors_needed(total)))

    def test_counter_explains_why_it_is_slow_and_what_to_do(self):
        def says(saved=20, looked=100, known=0, refused=30, judge=50, site=50, net=(100, 10, 40, 1e7), ago=600, **more):
            live = {"started": time.time() - ago, "target": 500, "judge": [judge, 100, 600, 1], "speed": "fast",
                    "time": {"wall": 1000, "judge": judge * 10, "site": site * 10, "lanes": 9}, "net": {"a.example": list(net)},
                    "sites": {"a.example": {"saved": saved, "looked": looked, "skipped": known, "refused": refused}}, **more}
            with self.running(live, net=more.get("net_kind", "emb2")):
                return self.panel.harvest_card(self.panel.harvest_numbers(), True)["text"]
        text = says()
        self.assertIn("🐢 Почему 2 в минуту, а не 150", text)
        self.assertIn("🧠 нейросеть смотрит фото 50%, 🌐 сайты отвечают 40%, ⏸ паузы между запросами 10%", text)
        self.assertIn("не в вашем вкусе 60, скачано 40", text)
        self.assertIn("a.example 2/мин (отвечает 0.4 с)", text)
        self.assertIn("Потоков: 9. Судит быстрая нейросеть: 0.5 с на фото, занята 8%", text)
        self.assertIn("➡ 1) Нейросеть не успевает", text)
        self.assertIn("➡ 1) Почти всё на этих ссылках у вас уже есть", says(known=900))
        self.assertIn("повторов 90%", says(known=900))
        self.assertIn("просит делать паузы (a.example)", says(slow={"a.example": 2.0}))
        self.assertIn("Интернет: 0.02 МБ/с, запросов в минуту 10, на один 0.4 с, почти всё это время сайт молчит.", text)
        self.assertIn("из них почти всё качается сам файл", says(net=(100, 10, 40, 1e7, 39)))
        self.assertIn("🚀 Быстро", says(judge=10, site=80, net=(100, 90, 10, 1), speed="polite"))
        self.assertIn("добавьте ещё сайты", says(judge=10, site=80, net=(100, 90, 10, 1)).lower())
        self.assertIn("процессор занят файлами", says(judge=10, site=10).lower())
        self.assertIn("модель отсеивает больше двух третей", says(refused=90))
        self.assertNotIn("🐢", says(saved=1600))                  # быстро: объяснять нечего
        self.assertNotIn("🐢", says(ago=20))                      # только начали
        self.assertIn("сбор остановлен. Освободите место", says(full=1))

    def test_report_names_the_site_that_became_slow_and_why_others_give_nothing(self):
        panel, row = self.panel, lambda seconds, n=20: [n, 0, seconds * n, 1e6, 0]
        self.assertEqual(panel.late_site({"a.example": row(1.6), "b.example": row(1.5)}), "")
        self.assertEqual(self.app.store.get("site_usual"), {"a.example": 1.6, "b.example": 1.5})
        self.assertIn("a.example отвечает за 11.0 с, а обычно за 1.6 с.", panel.late_site({"a.example": row(11), "b.example": row(1.5)}))
        self.assertIn("c.example отвечает за 11.0 с, а b.example за 1.5 с.", panel.late_site({"c.example": row(11), "b.example": row(1.5)}))
        self.assertEqual(panel.late_site({"c.example": row(11, 3), "b.example": row(1.5)}), "")      # трёх запросов мало для вывода
        panel._usual_ts = 0
        panel.late_site({"a.example": row(11)})
        self.assertAlmostEqual(self.app.store.get("site_usual")["a.example"], 1.63)                  # плохой час обычным не становится
        why = lambda **row: " ".join(panel.why_nothing(row))
        self.assertIn("запрещает программам", why(robots=3, pages=1))
        self.assertIn("ошибок 4", why(errors=4, pages=4))
        self.assertEqual(why(skipped=50, pages=9), "")
        self.assertIn("фото мелкие: 9", why(small=9, pages=3))
        self.assertIn("не в вашем вкусе: 9", why(refused=9, pages=3))
        self.assertIn("открыл страниц 5, фото не нашёл", why(pages=5))
        self.assertIn("ещё не дошла очередь", why())

    def test_slowness_is_judged_by_the_last_minutes_not_by_the_whole_run(self):
        now = time.time()
        live = lambda saved, wall: {"started": now - 7200, "target": 500, "time": {"wall": wall, "judge": wall / 2, "site": 0},
                                    "sites": {"a.example": {"saved": saved}}, "net": {}}
        with self.running(live(5000, 7200)):
            self.panel.harvest["points"] = [(now - 400, live(4000, 6000)), (now - 310, live(4990, 6900)), (now - 20, live(5000, 7100))]
            last = self.panel.harvest_recent(live(5000, 7200))
        self.assertEqual((last["sites"]["a.example"]["saved"], last["time"]["wall"]), (10, 300))
        self.assertAlmostEqual(last["minutes"], 310 / 60, places=1)

    def test_whole_shoots_are_taken_unless_switched_off(self):
        self.panel.model = SimpleNamespace(d={"metrics": {"pairs": 0.9}})
        folder = Path(self.app.db_path).parent
        self.assertTrue(self.panel.judge_conf(folder)["bulk"])
        self.panel.smart_settings({"bulk": 0})
        self.assertFalse(self.panel.judge_conf(folder)["bulk"])

    def test_pasted_sites_are_checked_in_the_background(self):
        harvest = mock.Mock(probe=lambda _f, url: {"mark": "ok" if "good" in url else "bad", "text": "т"}, UNSAFE=re.compile("teen"))
        with mock.patch.object(APP, "_harvest_module", return_value=harvest):
            self.panel.probe(["https://good.example/tag/", "https://bad.example/", "https://good.example/tag/"])
            self.assertEqual(list(self.panel.probes), ["https://good.example/tag/", "https://bad.example/"])
            for _ in range(100):
                if all(self.panel.probes.values()):
                    break
                time.sleep(0.02)
        self.assertEqual([r["mark"] for r in self.panel.probes.values()], ["ok", "bad"])

    def site_photos(self, site, url, count, score, rated=0, start=0, gap=6):
        """Фото сайта в базе и в журнале сборщика: с баллом модели, первые rated оценены лайком."""
        folder = self.root / "Harvest" / site
        folder.mkdir(parents=True, exist_ok=True)
        db, now = self.app.store.db, time.time() - 5000
        with open(folder / "harvest_manifest.jsonl", "a", encoding="utf-8") as log:
            for i in range(start, start + count):
                path, code = str(folder / f"{i}.jpg"), f"{zlib.crc32(f'{site}{i}'.encode()):016x}"
                db.execute("INSERT INTO photos(path,size,mtime,ver,dhash,w,h) VALUES(?,1,?,1,?,900,1200)", (path, now + i * gap, code))
                db.execute("INSERT INTO photo_from VALUES(?,?)", (code, site))
                if i - start < rated:
                    db.execute("INSERT INTO ratings(fkey,dhash,path,score,ts,origin) VALUES(?,?,?,9,1,'manual')", (path, code, path))
                else:
                    self.panel.scores[path] = (score, 0.0)
                log.write(json.dumps({"file": f"{i}.jpg", "start": url, "page": url, "score": 5}) + "\n")
        db.commit()
        self.panel._site_table, self.panel._site_cache, self.panel._journals = (0.0, 0.0, None, None), (0.0, {}, None), (0.0, {})

    def test_sites_page_counts_what_each_site_gave(self):
        panel = self.panel
        panel.scores = {}
        panel.smart_settings({"links": "https://www.a.example/tag/x/"})
        self.site_photos("a.example", "https://www.a.example/tag/x/", 40, 9.0, rated=10)
        self.site_photos("old.example", "https://old.example/all/", 100, 2.0)
        panel.harvest_log_add({"started": 50.0, "sites": {"www.a.example": {"saved": 40, "looked": 50, "skipped": 30, "duplicates": 20, "pages": 9}}}, 90.0)
        got = panel.sites({})
        rows = {row["site"]: row for row in got["rows"]}
        a, old = rows["a.example"], rows["old.example"]
        self.assertEqual((a["n"], a["top"], a["good"], a["pace"], a["on"], a["old"]), (40, 40, 100, 10, True, False))      # 10 лайков и 30 с баллом 9; фото раз в 6 секунд
        self.assertIn("Из 100 встреченных 50 уже есть", a["more"])
        self.assertIn("40 фото", a["more"])
        self.assertEqual(a["mark"], "good")
        self.assertEqual((old["on"], old["old"], [x["url"] for x in old["links"]]), (False, True, ["https://old.example/all/"]))     # качали раньше, а из списка он пропал
        self.assertIn("Отмечено сайтов: 1 из 2", got["head"])
        panel.harvest_log_add({"started": 50.0, "sites": {"www.a.example": {"saved": 1}}}, 95.0)         # тот же сбор второй раз не считается
        self.assertEqual(panel.site_counts()["a.example"]["last"]["saved"], 40)
        (Path(self.app.db_path).parent / "harvest_live.json").write_text(json.dumps({"started": 99.0, "sites": {"a.example": {"saved": 7, "skipped": 900}}}), encoding="utf-8")
        self.assertGreater(panel.site_repeats(panel.site_counts()["a.example"]), 0.8)                    # новый сбор весит больше старого

    def site_map(self, host, lists=None, **info):
        folder = self.root / "Harvest" / host
        folder.mkdir(parents=True, exist_ok=True)
        (folder / "site_map.json").write_text(json.dumps({"site": host, "ts": time.time(), "way": "map", "origin": f"https://{host}", **info}), encoding="utf-8")
        (folder / "pages.json").write_text(json.dumps({url: {"ts": time.time(), **row} for url, row in (lists or {}).items()}), encoding="utf-8")

    def test_sites_page_shows_how_much_is_left_on_the_site(self):
        panel, tag = self.panel, "https://a.example/tag/x/"
        panel.smart_settings({"links": f"{tag} https://b.example/ https://c.example/"})
        self.site_photos("a.example", tag, 40, 9.0)
        panel.harvest_log_add({"started": 50.0, "sites": {"a.example": {"saved": 5, "looked": 5, "skipped": 900, "pages": 9}}}, 90.0)
        self.site_map("a.example", {tag: {"last": 50, "per": 20, "sure": True, "page": 30, "back": [7, 8]}, "https://a.example/tag/y/": {"last": 4, "per": 20, "sure": False}},
                      total=1500, have=900, passed=200, left=400, frames=[300, 20], at=time.time())
        self.site_map("b.example", way="none")
        rows = {row["site"]: row for row in panel.sites({})["rows"]}
        a = rows["a.example"]
        self.assertIn("примерно 1 500, новых осталось 400", a["map"])
        self.assertIn("около 22 500 фото", a["size"])                              # 15 кадров на съёмку
        self.assertEqual([link["url"] for link in a["links"]], [tag, "https://a.example/#map"])
        self.assertEqual(a["links"][0]["size"], "≈1 000 съёмок, ещё не смотрела ≈440")
        self.assertEqual(panel.list_say({"last": 4, "per": 20, "sure": False}), "не меньше 80 съёмок")
        self.assertEqual(("", ""), (panel.list_say({"last": 1, "per": 20, "sure": False}), panel.list_say(None)))
        self.assertIn("новых съёмок ещё 400", a["say"])                            # повторов много, но сайт не кончился
        self.assertIn("не публикует", rows["b.example"]["size"])
        self.assertEqual((rows["c.example"]["map"], rows["c.example"]["size"]), ("", ""))
        self.site_map("a.example", way="fail")
        self.assertIn("не открылся", {row["site"]: row for row in panel.sites({})["rows"]}["a.example"]["map"])

    def test_map_link_joins_the_harvest_and_can_be_switched_off(self):
        panel, tag = self.panel, "https://a.example/tag/x/"
        self.site_map("a.example", total=100, left=60)
        self.site_map("b.example", way="none")
        links = [tag, "https://b.example/", "https://new.example/"]
        a_map, new_map = "https://a.example/#map", "https://new.example/#map"
        self.assertEqual(panel.map_links(links, True), [a_map, new_map])           # у b списка нет, new ещё не считали
        self.assertEqual(panel.map_links(links, False), [new_map])                 # по кнопке: только где отмечен сайт целиком
        self.assertEqual(panel.map_links([tag, a_map], True), [])                  # уже отмечена вами
        self.site_map("a.example", total=100, left=0)
        self.assertEqual(panel.map_links([tag], True), [])                         # новое кончилось: заглянем через день
        self.site_map("a.example", total=100, left=0, ts=time.time() - 2 * 86400)
        self.assertEqual(panel.map_links([tag], True), [a_map])
        self.site_map("a.example", total=100, left=60)
        panel.smart_settings({"links": tag})
        panel.smart_set(pilot=True)
        row = lambda got: {link["url"]: link["on"] for link in got["rows"][0]["links"]}
        self.assertEqual(row(panel.sites({})), {tag: True, a_map: True})
        self.assertEqual(row(panel.sites({"do": "tick", "urls": [a_map], "on": False})), {tag: True, a_map: False})
        self.assertEqual((panel.my_links(), panel.map_links(panel.my_links(), True)), ([tag], []))
        panel.sites({"do": "tick", "urls": [a_map], "on": True})
        asked = []
        with mock.patch.object(panel, "harvest_start", side_effect=lambda r: asked.append(r["links"].split()) or "Сбор запущен"), \
                mock.patch.object(panel, "smart_free_gb", return_value=50.0), mock.patch.object(panel, "fresh_places", return_value=[]):
            panel.smart_harvest(time.time())
        self.assertEqual(asked, [[tag, a_map]])

    def test_map_gets_a_bigger_share_where_tags_are_used_up(self):
        panel, tag, link = self.panel, "https://a.example/tag/x/", "https://a.example/#map"

        def share(known):
            with mock.patch.object(panel, "site_repeats", return_value=known):
                got = panel.source_shares([tag, link], 1000)[0]
            return got[link] / got[tag]
        self.assertLess(share(0.05), 0.5)
        self.assertGreater(share(0.95), 2)

    def test_harvester_gets_your_marks_and_tags_for_the_map(self):
        panel = self.panel
        add = lambda name, score: self.app.store.db.execute("INSERT INTO ratings(fkey,dhash,path,score,ts,origin) VALUES(?,?,?,?,1,'manual')", (name, name, name, score))
        add("/x/a.example_00001_abcdef12.jpg", 9)
        add("/x/a.example_00002_abcdef12.jpg", 1)
        add("/x/mine.jpg", 9)
        with mock.patch.object(panel, "fav_tags", return_value={"tags": [{"name": "beach", "rate": 60}, {"name": "sea", "rate": None}]}):
            got = panel.map_likes()
        self.assertEqual(got["marks"], {"a.example_00001_abcdef12.jpg": 1.0, "a.example_00002_abcdef12.jpg": 0.0})
        self.assertEqual(got["tags"]["beach"], 0.6)
        self.assertGreater(got["tags"]["sea"], got["base"])

    def test_sites_are_counted_one_batch_at_a_time(self):
        panel, started = self.panel, []
        busy = SimpleNamespace(poll=lambda: None)
        with mock.patch.object(APP.subprocess, "Popen", side_effect=lambda command, **_kw: started.append(command) or busy):
            panel.map_count(["https://a.example/"])
            panel.map_count(["https://b.example/"])
            self.assertEqual(len(started), 1)
            self.assertIn("--count", started[0])
            self.assertTrue(panel.counting("a.example", None) and panel.counting("b.example", None))
            self.assertFalse(panel.counting("c.example", None) or panel.counting("a.example", {"ts": time.time() + 5}))
            busy.poll = lambda: 0
            panel.map_count()
            self.assertEqual(len(started), 2)
            self.assertEqual(Path(started[1][started[1].index("--list") + 1]).read_text(encoding="utf-8"), "https://b.example/\n")
            panel.map_count()
        self.assertEqual(len(started), 2)                                          # ждать больше некого

    def test_reddit_is_not_added_and_the_reason_is_told(self):
        panel = self.panel
        with mock.patch.object(panel, "probe"), mock.patch.object(panel, "map_count"):
            got = panel.sites({"text": "https://www.reddit.com/r/pics/comments/1/x/"})
            self.assertTrue(got["refused"])
            self.assertIn(str(self.app.source), got["msg"])
            got = panel.sites({"text": "https://i.redd.it/x.jpg https://a.example/"})
            self.assertIn("Reddit не добавила", got["msg"])
        self.assertEqual(panel.my_links(), ["https://a.example/"])

    def test_ticks_decide_what_is_harvested(self):
        panel, a, b = self.panel, "https://a.example/tag/x", "https://b.example/"
        asked = []
        with mock.patch.object(panel, "harvest_start", side_effect=lambda r: asked.append(r["links"].split()) or "Сбор запущен"), \
                mock.patch.object(panel, "probe") as probe, mock.patch.object(panel, "smart_free_gb", return_value=50.0), \
                mock.patch.object(panel, "map_count"):
            panel.harvest = {"proc": SimpleNamespace(poll=lambda: 0)}
            got = panel.sites({"text": f"{a}\nb.example, {a}"})
            self.assertEqual((panel.my_links(), [r["on"] for r in got["rows"]]), ([a, b], [True, True]))
            probe.assert_called_once_with([a, b])                                          # вписанное сразу проверяется
            self.assertIn("уже есть", panel.sites({"text": a})["msg"])
            self.assertIn("Не вижу", panel.sites({"text": "привет"})["msg"])
            self.assertIn("безопасности", panel.sites({"text": "https://x.example/tag/teen/"})["msg"])
            self.assertTrue(panel.sites({"text": "привет", "do": "go"})["refused"])           # вписанное с ошибкой: поле не очищаем и сбор не запускаем
            self.assertEqual(asked, [])
            rev = panel.settings_rev
            panel.sites({"do": "tick", "urls": [b], "on": False})
            self.assertEqual((panel.my_links(), panel.links_off(), panel.settings_rev), ([a], [b], rev))
            panel.toggle_tag("beach", "https://b.example/tag/beach")
            panel.toggle_tag("sea", "https://a.example/tag/sea")
            self.assertEqual(panel.fresh_places(a, True), ["https://a.example/tag/sea"])       # свои места только на отмеченных сайтах
            panel.sites({"do": "go"})
            self.assertEqual(asked[-1], [a])
            panel.sites({"do": "tick", "urls": [a], "on": False})
            self.assertIn("Ни один сайт не отмечен", panel.sites({"do": "go"})["msg"])
            self.assertEqual(len(asked), 1)
            panel.sites({"do": "tick", "urls": [b], "on": True})
            panel.sites({"do": "drop", "urls": [a]})
            self.assertEqual((panel.my_links(), panel.links_off()), ([b], []))
            self.assertTrue(panel.sites({"do": "undo"})["rows"][1]["links"][0]["url"] == a)

    def test_marked_sites_replace_the_running_harvest(self):
        panel = self.panel
        panel.smart_settings({"links": "https://a.example/"})
        panel.harvest = {"live": "нет", "marked": time.time() + 5}
        with mock.patch.object(panel, "harvest_running", return_value=True) as runs, mock.patch.object(panel, "harvest_stop") as stop, mock.patch.object(panel, "smart_harvest") as start, \
                mock.patch.object(panel, "night_tick", return_value=True):
            self.assertIn("Уже качаю", panel.sites({"do": "go"})["msg"])
            panel.harvest["marked"] = 1.0
            self.assertIn("сразу начинаю", panel.sites({"do": "go"})["msg"])
            stop.assert_called_once()
            panel.smart_tick()
            self.assertFalse(start.called)                                     # прежний ещё не остановился
            runs.return_value = False
            panel.smart_tick()
            panel.smart_tick()
            start.assert_called_once()

    def test_advice_names_the_best_the_empty_and_the_dead_sites(self):
        panel = self.panel
        panel.scores = {}
        good, weak, dry, dead = (f"https://{name}.example/" for name in ("good", "weak", "dry", "dead"))
        panel.smart_settings({"links": "\n".join([weak, dry, dead])})
        self.site_photos("good.example", good, 60, 9.0)
        self.site_photos("weak.example", weak, 200, 1.0)
        self.site_photos("dry.example", dry, 60, 5.0, rated=12)
        (self.root / "Harvest" / "dry.example" / "tag_links.json").write_text(json.dumps({"Sea": dry + "tag/sea", "teen": dry + "tag/teen"}), encoding="utf-8")
        panel._tag_files = (0.0, {}, {})
        panel.toggle_tag("sea")
        panel.toggle_tag("teen")
        panel.harvest_log_add({"started": 50.0, "sites": {"dry.example": {"saved": 2, "looked": 5, "skipped": 95, "pages": 9},
                                                          "dead.example": {"errors": 3}, "weak.example": {"saved": 9, "pages": 9, "looked": 60}}}, 90.0)
        panel.probes[dead] = {"mark": "bad", "text": "страница не открылась"}
        got = panel.sites({})
        self.assertEqual({r["site"].split(".")[0]: r["mark"] for r in got["rows"]}, {"good": "good", "weak": "weak", "dry": "dry", "dead": "bad"})
        text = " ".join(got["advice"])
        for words in ("Поставьте галочку: good.example", "Снимите галочку: weak.example", "Снимите галочку: dead.example", "другие теги: sea."):
            self.assertIn(words, text)
        self.assertNotIn("teen", text)
        got = panel.sites({"do": "plan"})
        self.assertEqual(panel.my_links(), [dry, good, dry + "tag/sea"])
        self.assertEqual(set(panel.links_off()), {weak, dead})
        self.assertTrue(got["undo"])
        panel.sites({"do": "undo"})
        self.assertEqual(panel.my_links(), [weak, dry, dead])
        shares, _value = panel.source_shares([dry, good], 1000)
        self.assertGreater(shares[good], 2 * shares[dry])                     # где одни повторы, туда почти не идём

    def found(self, ended=100.0, **rows):
        """Файл, который пишет искатель сайтов."""
        base = {"mark": "ok", "text": "фото 900×1200", "judged": True, "seen": 16, "good": 8, "known": 0, "shots": [], "from": ["a.example"]}
        checked = {f"{name}.example": {**base, "url": f"https://{name}.example/", "places": [
            {"url": f"https://{name}.example/tag/{t}/", "name": t, "seen": 8, "good": 4} for t in ("x", "y")], **row} for name, row in rows.items()}
        live = {"stage": "", "done": 3, "total": 3, "good": len(rows), "note": "", "pid": 1, **({"ended": ended} if ended else {})}
        path = Path(self.app.db_path).parent / "sites_found.json"
        path.write_text(json.dumps({"live": live, "queue": {"q.example": {}}, "checked": checked}), encoding="utf-8")
        os.utime(path, ns=(int(ended * 1e9),) * 2)

    def test_sites_are_searched_by_query(self):
        panel, folder = self.panel, Path(self.app.db_path).parent
        panel.smart_settings({"links": "https://mine.example/tag/x/"})
        conf = lambda: json.loads((folder / "finder.json").read_text(encoding="utf-8"))
        self.assertIn("правила безопасности", panel.finder_start(query="школьница"))
        self.assertIn("нет адресов", panel.finder_start(query="latex", paste="просто текст 12.05.2024"))
        with mock.patch.object(APP.subprocess, "Popen", return_value=SimpleNamespace(poll=lambda: None)) as run:
            got = panel.finds({"do": "go", "q": "красное платье", "paste": "Red dress pics\nhttps://www.one.example › gallery\ntwo.example\n12.05.2024"})
            self.assertIn("Скопировано сайтов: 2", got["msg"])
            self.assertEqual((conf()["phrase"], conf()["found"], conf()["own"]), ("red dress", ["https://www.one.example", "https://two.example"], ["https://mine.example/"]))
            self.assertEqual(run.call_args.kwargs["env"]["NEIRO_SEARCH_KEY"], "")
            panel.finder = None
            self.assertTrue(panel.finds({"do": "key", "key": "A" * 24})["key"])
            panel.finder_start(query="latex")
            self.assertEqual(run.call_args.kwargs["env"]["NEIRO_SEARCH_KEY"], "A" * 24)
            self.assertNotIn("A" * 24, (folder / "finder.json").read_text(encoding="utf-8"))
            panel.finder = None
            self.assertFalse(panel.finds({"do": "key", "key": ""})["key"])
        self.assertEqual([panel.ask_name(p) for p in ("latex", "a, b, c", "a, b, c, d")], ["latex", "a, b, c", "a, b и ещё 2"])
        place = lambda url, **more: {"url": url, "name": "red dress", "seen": 8, "good": 1, **more}
        self.found(liked={"good": 16}, late={"query": "red dress", "ts": 20, "good": 9, "places": [place("https://late.example/?s=red+dress", ask=True)]},
                   early={"query": "red dress", "ts": 10, "good": 0, "places": [place("https://early.example/tag/red/", ask=True)]},
                   mine={"query": "red dress", "ts": 15, "places": [place("https://mine.example/tag/red/", ask=True)]}, old={"query": "latex"})
        state = json.loads((folder / "sites_found.json").read_text(encoding="utf-8"))
        for live, order in (({"ask": "red dress"}, ["early", "mine", "late", "liked", "old"]), ({"ask": "red dress", "ended": 30}, ["late", "mine", "early", "liked", "old"])):
            state["live"] = {"done": 5, "total": 5, "good": 3, "pid": 1, **live}
            (folder / "sites_found.json").write_text(json.dumps(state), encoding="utf-8")
            os.utime(folder / "sites_found.json", ns=(len(live) * 10**9,) * 2)
            got = panel.finds({})
            self.assertEqual([r["site"].split(".")[0] for r in got["rows"]], order)
        self.assertIn("«red dress» нашла на 3", got["head"])
        self.assertIn("red%20dress", got["web"])
        self.assertEqual([r["own"] for r in got["rows"]], [False, True, False, False, False])
        panel.finds({"do": "add", "site": "mine.example"})
        self.assertIn("https://mine.example/tag/red/", panel.my_links())
        self.assertNotIn("mine.example", [r["site"] for r in panel.finds({})["rows"]])

    def test_found_sites_are_ranked_and_added_with_one_tap(self):
        panel = self.panel
        panel.smart_settings({"links": "https://mine.example/"})
        shots = Path(self.app.db_path).parent / "sites_shots"
        shots.mkdir()
        (shots / "weak.jpg").write_bytes(b"x")
        self.found(best={"good": 12}, weak={"good": 1, "shots": ["weak.jpg"]}, dull={"mark": "weak", "text": "модели нравится 1 из 16 превью", "ts": 200}, copy={"good": 12, "known": 16}, mine={}, broken={"mark": "bad", "text": "не открылся: timed out", "ts": 200},
                   blank={"mark": "bad", "text": "не вижу превью: сайт рисует их скриптом", "ts": 200},
                   small={"mark": "bad", "text": "превью 20, но крупных фото за ними не нашёл (самое большое 320×180): похоже, там видео", "ts": 200},
                   nasty={"mark": "bad", "text": "не подходит по правилам безопасности", "ts": 200})
        got = panel.finds({})
        self.assertEqual([r["site"] for r in got["rows"]], ["best.example", "copy.example", "weak.example"])
        self.assertIn("12 из 16", got["rows"][0]["text"])
        self.assertIn("x, y", got["rows"][0]["text"])
        self.assertIn("Ещё ждут проверки: 1", got["head"])
        why = {title.split(":")[0]: names for title, _n, names in got["why"]}
        self.assertEqual(why, {"Не открылись": "broken.example", "Модели почти ничего не понравилось": "dull.example",
                               "На странице нет превью": "blank.example",
                               "Превью есть, но крупных фото за ними не нашла (в скобках самое большое)": "small.example (320×180)", "Отсеяны по опасным словам": ""})
        panel.smart_set(finder_given=["https://best.example/", "https://mine.example/a", "https://blank.example/", "https://q.example/", "https://facebook.com/x"])
        self.assertEqual([(x["mark"], x["text"].split(",")[0].split(":")[0]) for x in panel.finds({})["given"]],
                         [("ok", "подходит"), ("ok", "уже подключён"), ("bad", "не вижу превью"), ("wait", "ещё не проверен"),
                          ("bad", "такие не проверяю")])
        got = panel.finds({"do": "add", "site": "best.example"})
        self.assertEqual(got["added"], ["https://best.example/tag/x/", "https://best.example/tag/y/"])
        self.assertEqual(panel.my_links(), ["https://mine.example/", *got["added"]])
        self.assertEqual([r["site"] for r in panel.finds({"do": "no", "site": "weak.example"})["rows"]], ["copy.example"])
        self.assertFalse((shots / "weak.jpg").exists())
        panel.smart_settings({"links": "https://mine.example/"})                       # убрали из списка сами: снова не предлагаем
        self.assertEqual([r["site"] for r in panel.finds({})["rows"]], ["copy.example"])

    def test_site_search_never_starts_by_itself(self):
        panel, now = self.panel, time.time()
        panel.smart_settings({"links": "https://mine.example/"})
        self.found(200.0, a={"good": 9})
        panel.smart_on = True
        panel.smart_set(pilot=True, harvest_next=0)
        with mock.patch.object(panel, "finder_start") as start, mock.patch.object(panel, "harvest_running", return_value=False), \
                mock.patch.object(panel, "smart_harvest") as harvest:
            with mock.patch.object(panel, "finder_running", return_value=True):
                panel.smart_tick()
                self.assertFalse(harvest.called)                                       # пока ищет по вашей кнопке, сбор ждёт
            panel.smart_tick()
            self.assertTrue(harvest.called)
            self.assertFalse(start.called)
        self.assertEqual(panel.my_links(), ["https://mine.example/"])

    def test_search_cut_by_the_phone_goes_on_but_a_stopped_one_does_not(self):
        panel, now = self.panel, time.time()
        panel.smart_settings({"links": "https://mine.example/"})
        found = Path(self.app.db_path).parent / "sites_found.json"
        state = {"v": 9, "live": {"started": now - 60, "done": 40, "total": 41, "good": 2, "reading": 0, "goal": 5, "pid": 999999999, "left": 1},
                 "queue": {"next.example": {"url": "https://next.example/", "text": "", "from": []}}, "checked": {}, "read": {}}
        alive = SimpleNamespace(poll=lambda: None, terminate=lambda: None, wait=lambda timeout=0: None)
        with mock.patch.object(APP.subprocess, "Popen", return_value=alive) as run:
            found.write_text(json.dumps(state), encoding="utf-8")
            self.assertFalse(panel.finds({})["running"])           # поиск из прошлой версии: сама не продолжаю
            panel.finds({"do": "go"})
            for n in range(APP.FINDER_TRIES + 2):                  # телефон снова и снова убивает искателя
                panel.finder = None
                got = panel.finds({})
                self.assertEqual(got["running"], n < APP.FINDER_TRIES)
            self.assertEqual(run.call_count, 1 + APP.FINDER_TRIES)
            self.assertIn("Искать дальше", got["head"])
            panel.finds({"do": "go"})
            panel.finds({"do": "stop"})
            panel.finder = None
            self.assertFalse(panel.finds({})["running"])           # остановили вы

    def test_finder_process_gets_your_sites_tags_and_taste(self):
        panel, folder = self.panel, Path(self.app.db_path).parent
        self.assertIn("хотя бы один сайт", panel.finds({"do": "go"})["msg"])
        panel.smart_settings({"links": "https://www.mine.example/tag/a/\nhttps://www.mine.example/tag/b/"})
        panel.toggle_tag("red dress", "https://www.mine.example/tag/red-dress/")
        (Path(self.app.source) / "Harvest" / "www.old.example").mkdir(parents=True)
        self.app.store.put("site_finds", {"no.example": "no", "again.example": "no"})
        (folder / "sites_near.json").write_text(json.dumps({"n.example": {"url": "https://n.example/", "from": ["mine.example"]}}), encoding="utf-8")
        with mock.patch.object(APP.subprocess, "Popen", return_value=SimpleNamespace(poll=lambda: None)) as run:
            got = panel.finds({"do": "go", "from": "https://again.example/list мусор plain.example/top и ещё a@b.example"})
        self.assertTrue(got["running"])
        self.assertIn("neiro_finder.py", run.call_args[0][0][2])
        conf = json.loads((folder / "finder.json").read_text(encoding="utf-8"))
        self.assertEqual(conf["seeds"][:2], ["https://www.mine.example/", "https://www.mine.example/tag/a/"])
        self.assertEqual((conf["given"], conf["skip"]), (["https://again.example/list", "https://plain.example/top"], ["mine.example", "no.example", "old.example"]))
        self.assertEqual((conf["tags"]["red dress"], list(conf["near"])), (1.0, ["n.example"]))
        self.assertTrue(Path(conf["known"]).is_file())
        self.assertEqual([x["url"] for x in got["given"]], conf["given"])            # вставленное не пропадает
        self.assertIn("проверю первыми", got["msg"])
        self.assertEqual((conf["goal"], conf["budget"], conf["again"]), (5, APP.FINDER_TIME, False))
        panel.finder = None
        with mock.patch.object(APP.subprocess, "Popen", return_value=SimpleNamespace(poll=lambda: None)):
            self.assertEqual(panel.finds({"do": "again", "goal": "12"})["goal"], 12)
        conf = json.loads((folder / "finder.json").read_text(encoding="utf-8"))
        self.assertEqual((conf["goal"], conf["again"]), (12, True))
        self.assertIn("Уже ищу", panel.finder_start())

    def test_photos_reach_the_gallery_while_the_harvest_is_still_running(self):
        panel, now = self.panel, time.time()
        with self.running({"sites": {"a": {"saved": 60}, "b": {"saved": 30}}}):
            self.assertFalse(panel.harvest_waiting(now))                       # только начали
            self.assertFalse(panel.harvest_waiting(now + APP.SCAN_EVERY - 5))
            self.assertTrue(panel.harvest_waiting(now + APP.SCAN_EVERY))
            self.assertFalse(panel.harvest_waiting(now + 2 * APP.SCAN_EVERY))    # нового с тех пор нет
            self.assertFalse(panel.harvest_waiting(now + 9 * APP.SCAN_EVERY))
        with self.running({"sites": {"a": {"saved": 3}}}, scanned=(now - APP.SCAN_EVERY, 0)):
            self.assertFalse(panel.harvest_waiting(now))                       # ради трёх фото подождём час
            self.assertTrue(panel.harvest_waiting(now + APP.SCAN_EVERY))
        with self.running({"sites": {"a": {"saved": 99}}}, scanned=(now - APP.SCAN_EVERY - 1, 0)):
            panel.smart_on = True
            panel.smart_tick()
            self.assertEqual(self.ran[0], "scan")

    def test_night_harvest_goes_on_until_the_sites_run_dry(self):
        panel, store = self.panel, self.app.store
        panel.tag_list = [{"name": "a", "url": "https://a.example/tag/a"}]
        panel.night_toggle({"hour": 7})

        def finish(saved, errors=0, rest=APP.NIGHT_REST, **more):
            panel.smart_set(harvest_next=time.time() + 9 * 3600)
            live = {"started": time.time() - 3600, "target": 500, "asked": 2, "judge": [1000, 90, 3600, 2],
                    "sites": {"a": {"saved": saved, "looked": 900, "refused": 700, "skipped": 50, "duplicates": 5,
                                    "errors": errors}}}
            with self.running(live, **more):
                pass                                                   # вышли: сбор закончился
            panel.harvest_state()
            return rest - 60 < panel.smart_get()["harvest_next"] - time.time() <= rest
        store.put("night", {**store.get("night"), "began": time.time() - 9000})
        self.assertEqual([finish(300), finish(10), finish(200), finish(10), finish(10)], [True, True, True, True, False])
        self.assertFalse(finish(300, stopped=True))                    # остановили сами: не начинаем заново
        store.put("night", {**store.get("night"), "dry": 1})
        self.assertTrue(finish(0, errors=40, rest=6 * APP.NIGHT_REST))     # пропала связь: попробуем через полчаса
        self.assertEqual(store.get("night")["dry"], 1)
        text = "\n".join(panel.night_harvest(store.get("night")))
        self.assertIn("скачано 830 за ≈7 ч", text)
        self.assertIn("модель посмотрела 6300 и отсеяла 4900", text)
        self.assertIn("сайты 14 раз просили помедленнее", text)
        panel.night_toggle({})
        self.assertFalse(finish(300))                                  # днём по расписанию

    def finished(self, saved, started=None, **more):
        """Сбор закончился с таким итогом, панель это заметила."""
        live = {"started": started or time.time() - 600, "target": 300, "done": True,
                "sites": {"a": {"saved": saved, "looked": 90, "refused": 30}}}
        with self.running(live, **more):
            pass
        return self.panel.harvest_state()

    def test_autopilot_harvests_one_after_another_while_there_is_something_new(self):
        panel = self.panel
        panel.smart_on = True
        rests = lambda: round((panel.smart_get()["harvest_next"] - time.time()) / 60)
        later = lambda: panel.smart_set(harvest_next=time.time() + 9 * 3600)
        later()
        self.finished(200)
        self.assertEqual(rests(), 540)                                 # умный режим без автопилота: по расписанию
        panel.smart_set(pilot=True)
        plan = []
        for saved in (200, 3, 150, 2, 1, 2, 200):
            later()
            self.finished(saved, time.time() - 600 - len(plan))
            plan.append(rests())
        self.assertEqual(plan, [5, 5, 5, 5, 540, 540, 5])              # новое кончилось: ждём, появилось: снова подряд
        later()
        self.finished(200, stopped="остановлен вами")
        self.assertEqual((rests(), panel.smart_get()["dry"]), (540, APP.NIGHT_DRY))      # остановили кнопкой: сразу не начинаем
        self.finished(200, time.time() - 90, stopped="остановлен перед утренним обучением")
        self.assertEqual(rests(), 0)                                   # а ночь кончилась: качаем дальше
        self.assertIn("скачано 200, отсеяно 30, остановлен перед утренним обучением", panel.harvest_state()["card"]["past"][0])
        with self.running({}):
            self.assertIn("выключите автопилот", panel.harvest_stop())

    def test_restarted_panel_does_not_make_the_autopilot_wait_for_hours(self):
        store = self.app.store
        for dry, pilot, minutes in ((0, True, 5), (2, True, 540), (0, False, 540)):
            store.put("smart_on", True)
            store.put("smart", {"pilot": pilot, "dry": dry, "harvest_next": time.time() + 9 * 3600})
            again = APP.Panel(self.app, self.panel.args)
            self.assertEqual(round((again.smart_get()["harvest_next"] - time.time()) / 60), minutes)

    def test_top_card_counts_the_running_harvest_and_the_whole_day(self):
        panel, store = self.panel, self.app.store
        self.assertEqual(panel.harvest_state()["card"], {"text": "", "nums": {"rate": None, "day": 0, "good": 0, "seen": 0}, "share": None, "past": []})
        for i in range(4):
            make_photo(self.root / "Harvest" / "a" / f"n{i}.jpg", 0.9, 7000 + i)
        self.fake_start("scan")
        paths = [r[0] for r in store.db.execute("SELECT path FROM photos WHERE path LIKE '%/Harvest/%'")]
        panel.scores = {**dict.fromkeys(paths, (6.0, 0.1)), paths[0]: (9.1, 0.1)}
        with mock.patch.object(APP.time, "time", lambda at=time.mktime((2026, 5, 4, 18, 30, 0, 0, 0, -1)): at):
            now = APP.time.time()
            with store.db:
                store.db.execute("UPDATE photos SET mtime=? WHERE path LIKE '%/Harvest/%'", (now - 60,))
            store.put("harvest_log", [{"start": now - 86400 * 3, "end": now - 86400 * 3 + 600, "saved": 500},
                                      {"start": now - 7200, "end": now - 3600, "saved": 40, "refused": 7}])
            live = {"started": now - 600, "target": 200, "sites": {"a": {"saved": 30, "looked": 80, "refused": 50}, "b": {"saved": 20}}}
            with self.running(live):
                card = panel.harvest_state()["card"]
                self.assertEqual(card["share"], 0.25)
                self.assertEqual(card["text"], "⬇ Качаю: 50 из 200 · 5 фото в минуту · осталось ≈30 мин\n"
                                               "Модель посмотрела 80, не понравилось 50.\n"
                                               f"Начал сегодня в 18:20. Сегодня скачано: 90. Ещё не оценённых вами проверено моделью: {len(paths)}, из них 8/10 и выше: 1.")
                self.assertEqual(card["past"], ["сегодня в 16:30, ≈1 ч: скачано 40, отсеяно 7", "01.05 в 18:30, ≈10 мин: скачано 500"])
            panel.harvest["proc"].poll = lambda: 0
            with mock.patch.object(panel, "start"):
                state = panel.harvest_state()
            self.assertEqual(state["card"]["text"], "Сейчас не качаю. Последний сбор: сегодня в 18:30, скачано 50.\n"
                                                    f"Сегодня скачано: 90. Ещё не оценённых вами проверено моделью: {len(paths)}, из них 8/10 и выше: 1.")
            self.assertIn("оборвался", state["card"]["past"][0])        # парсер не дописал «готово»
            self.assertNotIn("до цели", state["text"])
            self.assertIn("закончился сегодня в 18:30: Скачано 50 из 200 · 5 фото/мин", panel.harvest_last)
        with mock.patch.object(APP.time, "time", lambda at=now + 86400: at):
            self.assertIn("Последний сбор: вчера в 18:30, скачано 50.\nСегодня ещё не качал.", panel.harvest_state()["card"]["text"])

    def test_harvest_cut_by_a_dead_phone_is_counted_once(self):
        live = Path(self.app.db_path).parent / "harvest_live.json"
        began = time.time() - 900
        live.write_text(json.dumps({"started": began, "pid": 999999999, "sites": {"a": {"saved": 12}}}), encoding="utf-8")
        for _ in range(2):
            runs = APP.Panel(self.app, self.panel.args).harvest_runs()
        self.assertEqual([(r["start"], r["saved"], r.get("cut")) for r in runs], [(began, 12, True)])
        live.write_text(json.dumps({"started": began + 5, "pid": os.getpid(), "sites": {}}), encoding="utf-8")
        with mock.patch.object(APP._harvest_module(), "pid_alive", return_value=True):
            self.assertEqual(len(APP.Panel(self.app, self.panel.args).harvest_runs()), 1)       # ещё идёт: рано
        live.write_text("[1]", encoding="utf-8")
        self.assertEqual(len(APP.Panel(self.app, self.panel.args).harvest_runs()), 1)

    def test_old_circle_and_reports_do_not_look_like_news(self):
        self.panel.circle_set(state="done", result="скопировано: 12", ts=time.time())
        self.assertIn("скопировано: 12", self.panel.circle_text())
        self.panel.circle_set(ts=time.time() - 3 * 86400)
        self.assertEqual(self.panel.circle_text(), "")
        self.panel.night_end({"smart": True}, "🌅 Ночь закончена.")
        self.assertRegex(self.panel.night_info()["text"], r"^\(сегодня в \d\d:\d\d\) 🌅 Ночь закончена\.$")

    def test_morning_report_counts_good_new_photos(self):
        panel, store = self.panel, self.app.store
        last = store.db.execute("SELECT MAX(rowid) FROM photos").fetchone()[0]
        self.assertEqual(panel.night_counts()["last"], last)
        for i in range(4):
            make_photo(self.root / "Harvest" / "a" / f"n{i}.jpg", 0.9, 7000 + i)
        self.fake_start("scan")
        paths = [r[0] for r in store.db.execute("SELECT path FROM photos WHERE rowid>?", (last,))]
        panel.scores = {**dict.fromkeys(paths, (6.0, 0.1)), paths[0]: (9.1, 0.1)}
        self.assertEqual(panel.night_harvest({"last": last, "began": 0}),
                         ["Среди новых по мнению модели 8/10 и выше: 1, 6–7/10: 3."])

    def test_gallery_viewing_gives_way_to_the_harvester(self):
        for act, wanted in (("phone-vec", 19), ("train", 10)):       # просмотр уступает и обучению, обучение уступает сборщику
            with mock.patch.object(APP, "run_job"), mock.patch.object(APP.os, "nice") as nice, silence():
                APP.run_unlocked(self.app, "job", SimpleNamespace(act=act))
            nice.assert_called_once_with(wanted)

    def refuse(self, *rows):
        folder = Path(self.app.db_path).parent / "refused"
        folder.mkdir(exist_ok=True)
        with (folder / "list.jsonl").open("a", encoding="utf-8") as handle:
            for name, score, kind in rows:
                make_photo(folder / name, 0.4, 9000 + int(score * 10))
                handle.write(json.dumps({"f": name, "url": f"https://a.example/{name}", "page": "https://a.example/g/",
                                         "score": score, "kind": kind, "ts": 1}) + "\n")
            handle.write("мусор\n")

    def test_missed_photos_are_found_among_low_scores(self):
        panel, store = self.panel, self.app.store
        panel.start("scores")
        rated = {r[0] for r in store.db.execute("SELECT dhash FROM ratings")}
        paths = [p for p, h in store.db.execute("SELECT path,dhash FROM photos ORDER BY path") if h not in rated]
        panel.scores = {p: (score, 0.0) for p, score in zip(paths, (9.0, 5.7, 4.2, 1.0))}
        self.refuse(("a.jpg", 5.8, "photo"), ("b.jpg", 3.3, "gallery"), ("c.jpg", 2.0, "photo"))
        got = panel.recent_photos({"kind": "low"})
        with mock.patch.object(APP.HashIndex, "near", return_value=False):       # пробные фото похожи: здесь это не важно
            got = panel.recent_photos({"kind": "low"})
        self.assertEqual([x["score"] for x in got["items"]], [5.8, 5.7, 4.2, 3.3, 2.0, 1.0])
        self.assertEqual([x["kind"] for x in got["items"]], ["refused", "", "", "refused", "refused", ""])
        self.assertEqual([x["whole"] for x in got["items"]], [False, False, False, True, False, False])
        self.assertEqual({b["name"]: b["n"] for b in got["bands"]}, {"5–6": 2, "4–5": 1, "3–4": 1, "ниже 3": 2})
        self.assertEqual([x["score"] for x in panel.recent_photos({"kind": "low", "band": "3-4"})["items"]], [3.3])
        before = store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        one = panel.recent_photos({"kind": "low"})["items"][0]
        self.assertEqual(panel.recent_rate({"id": one["id"], "answer": "bad"})["mine"], "bad")   # согласны: просто убрать
        self.assertEqual(store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0], before)
        self.assertNotIn(5.8, [x["score"] for x in panel.recent_photos({"kind": "low"})["items"]])
        fresh = panel.recent_photos({})
        self.assertEqual([x["score"] for x in fresh["items"]], [9.0])            # в «Новых» только удачные
        self.assertEqual(fresh["weak"], 3)
        panel.scores[paths[0]] = (3.0, 0.0)
        self.assertIn("от 6 сейчас нет", panel.recent_photos({})["note"])

    def test_autopilot_folder_is_one_and_can_be_corrected(self):
        panel, store, best = self.panel, self.app.store, self.app.best_dir
        panel.start("scores")
        rated = {r[0] for r in store.db.execute("SELECT dhash FROM ratings")}
        pool = {h: p for p, h in store.db.execute("SELECT path,dhash FROM photos ORDER BY path") if h not in rated}
        codes = list(pool)[:4]
        self.assertEqual(len(codes), 4)
        store.put("auto_picked", codes)
        for n, code in enumerate(codes):                           # как раскладывала прошлая версия: по папке на день
            day = best / f"Авто 2026-12-0{1 + n // 2}"
            day.mkdir(parents=True, exist_ok=True)
            shutil.copy(pool[code], day / f"0{n + 1}_{code[:6]}_x.jpg")
        (best / "Авто 2026-12-02" / "sub").mkdir()                 # чужое не трогаем
        panel.scores.update({pool[c]: (float(9 - n), 0.0) for n, c in enumerate(codes)})
        got = panel.recent_photos({"kind": "auto"})
        self.assertEqual([x["score"] for x in got["items"]], [6.0, 7.0, 8.0, 9.0])          # слабые сверху
        self.assertEqual(got["folder"], "NEIRO_Best/Авто")
        self.assertEqual({p.name for p in best.iterdir()}, {"Авто", "Авто 2026-12-02"})
        inside = lambda: len(list((best / "Авто").iterdir()))
        self.assertEqual(inside(), 4)
        weak, second, *rest = [x["id"] for x in got["items"]]
        count = lambda: store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        before = count()
        self.assertTrue(panel.kept_edit({"id": weak})["gone"])     # ✖ убирает без оценки, ещё раз возвращает
        self.assertEqual((inside(), count()), (3, before))
        self.assertFalse(panel.kept_edit({"id": weak})["gone"])
        self.assertEqual(inside(), 4)
        panel.recent_rate({"id": second, "answer": "bad"})         # 👎 убирает и учит
        self.assertEqual((inside(), count()), (3, before + 1))
        panel.recent_rate({"id": second, "answer": "bad"})         # отменили
        self.assertEqual((inside(), count()), (4, before))
        panel.recent_rate({"id": second, "answer": "bad"})
        panel.kept_edit({"id": weak})
        self.assertEqual(panel.kept_edit({"ids": [weak, second, *rest]})["done"], 2)        # остальные хорошие
        self.assertEqual(count(), before + 3)
        self.assertTrue(all(Path(p).is_file() for p in pool.values()))                      # оригиналы на месте
        got = panel.recent_photos({"kind": "auto"})                # оценённое лежит в папке, но второй раз не показывается
        self.assertEqual((got["total"], got["rated"], got["gone"], got["items"]), (2, 2, 2, []))
        self.assertEqual(got["first"], "Без оценки · 0")
        self.assertIn("Здесь всё оценено: 2 фото", got["note"])
        shown = panel.recent_photos({"kind": "mine"})["items"]
        mine = {f"{panel.recent_items[x['id']]['dhash']:016x}": x for x in shown}
        liked, hated = mine[codes[0]], mine[codes[2]]
        self.assertEqual((liked["mine"], hated["mine"]), ("like", "bad"))
        self.assertEqual(panel.recent_rate({"id": hated["id"], "answer": "like"})["msg"], "Вернул в папку.")
        self.assertEqual(inside(), 3)                              # правка в «Моих оценках» правит и папку
        self.assertEqual(panel.recent_rate({"id": liked["id"], "answer": "bad"})["msg"], "Убрал из папки.")
        self.assertEqual(inside(), 2)
        for x, answer in ((hated, "bad"), (liked, "like")):
            panel.recent_rate({"id": x["id"], "answer": answer})
        self.assertEqual(inside(), 2)
        self.assertEqual(panel.kept_edit({"ids": [x["id"] for x in shown]})["done"], 0)
        shutil.copy(pool[codes[0]], best / "Авто" / f"2026-12-05_01_{codes[0]}_y.jpg")      # 👎 в другом разделе
        with store.db:
            store.db.execute("UPDATE ratings SET score=1 WHERE dhash=?", (codes[0],))
        kept = best / "Топ" / f"{codes[0][:8]}_x.jpg"              # и в «Топ» оно тоже лежит
        kept.parent.mkdir()
        shutil.copy(pool[codes[0]], kept)
        store.put("top_saved", [codes[0]])
        told = []
        panel.job_act, panel.done = "train-quick", "Готово"         # уберёт ближайшее дообучение, открывать папку не нужно
        with mock.patch.object(APP.shutil, "which", return_value="x"), mock.patch.object(APP.subprocess, "Popen", lambda args, **_k: told.append(args)):
            panel.smart_collect()
        self.assertEqual((inside(), kept.exists()), (1, False))
        self.assertTrue((self.app.source / "_Отсев NEIRO" / "NEIRO_Best" / "Топ" / kept.name).is_file())
        self.assertIn(str(kept), told[0])                          # галерее телефона сказали и прежнее место: там фото больше нет
        self.assertEqual(panel.gallery_todo, [])

    def test_score_buttons_and_order_work_in_every_list(self):
        panel, store = self.panel, self.app.store
        panel.start("scores")
        rated = {r[0] for r in store.db.execute("SELECT dhash FROM ratings")}
        paths = [p for p, h in store.db.execute("SELECT path,dhash FROM photos ORDER BY path") if h not in rated]
        marks = [9.6, 9.0, 8.96, 8.2, 7.4, 5.0, 4.9, 1.2]
        panel.scores = dict.fromkeys(panel.scores, (2.0, 0.0))
        panel.scores = {p: (v, 0.0) for p, v in zip(paths, marks)}
        seen = lambda kind, **more: [x["score"] for x in panel.recent_photos({"kind": kind, **more})["items"]]
        panel.smart_settings({"strict": 0, "variety": 0, "gate": 6})
        del panel.model.d["gold"]
        folder = self.app.best_dir / "Авто"
        folder.mkdir(parents=True)
        code = dict(store.db.execute("SELECT path,dhash FROM photos"))
        for n, p in enumerate(paths[:len(marks)]):
            shutil.copy(p, folder / f"{n:02}_{code[p][:6]}_x.jpg")
        store.put("auto_picked", [code[p] for p in paths])
        with mock.patch.multiple(APP, MIN_BEST_QUALITY=-1), mock.patch.object(APP, "odds", lambda _m, score: score / 10):
            panel.smart_settings({"strict": 80})
            best = [9.6, 9.0, 9.0, 8.2]
            self.assertEqual(seen("top"), best)                                     # строгость 80%
            self.assertEqual(seen("top", order="low"), best[::-1])
            self.assertEqual(seen("top", band="7-8"), [7.4])                        # баллы выбраны: строгость не мешает
            self.assertEqual(seen("top", band="0-5", order="low"), [1.2, 4.9])
            got = panel.recent_photos({"kind": "top", "band": "9-11"})
            self.assertEqual([x["score"] for x in got["items"]], best[:3])          # 8.96 на фото написано «9»: там и ищут
            self.assertEqual({b["name"]: b["n"] for b in got["bands"]}, {"9–10": 3, "8–9": 1, "7–8": 1, "5–7": 1, "ниже 5": 2})
            self.assertEqual(got["first"], "🏆 Топ-48")
            self.assertFalse(any(i.get("sure") for i in panel.recent_items.values()))
            self.assertEqual(seen("", order="best"), [9.6, 9.0, 9.0, 8.2, 7.4])     # «Новые»: от 6 баллов
            self.assertEqual(seen("", order="low"), [7.4, 8.2, 9.0, 9.0, 9.6])
            self.assertEqual(seen("", band="0-5", order="best"), [4.9, 1.2])
            self.assertEqual(panel.recent_photos({"kind": ""})["first"], "Удачные · 5")
            self.assertEqual(seen("auto"), [1.2, 4.9, 5.0, 7.4, 8.2, 9.0, 9.0, 9.6])
            self.assertEqual(seen("auto", order="best", band="9-11"), [9.6, 9.0, 9.0])
            self.assertEqual(seen("top", band="мусор"), best)
            panel.scores = {p: (9.5, 0.0) for p in paths[:3]}
            self.assertIn("с такими баллами здесь нет", panel.recent_photos({"kind": "top", "band": "5-7"})["note"])
            self.assertIn("С такими баллами", panel.recent_photos({"kind": "auto", "band": "5-7"})["note"])

    def test_score_buttons_count_only_photos_that_will_be_shown(self):
        panel, store = self.panel, self.app.store
        panel.start("scores")
        rated = [r[0] for r in store.db.execute("SELECT dhash FROM ratings ORDER BY dhash")]
        paths = [p for p, h in store.db.execute("SELECT path,dhash FROM photos ORDER BY path") if h not in rated]
        twin, gone, fine = paths[:3]
        with store.db:                            # почти копия оценённого: отпечаток отличается на один бит
            store.db.execute("UPDATE photos SET dhash=? WHERE path=?", (f"{int(rated[0], 16) ^ 1:016x}", twin))
        Path(gone).unlink()
        panel.scores = {p: (9.5, 0.0) for p in (twin, gone, fine)}
        panel.smart_settings({"strict": 0, "variety": 0})
        number = lambda got: next(b["n"] for b in got["bands"] if b["key"] == "9-11")
        with mock.patch.multiple(APP, MIN_BEST_QUALITY=-1):
            for kind in ("top", ""):
                got = panel.recent_photos({"kind": kind, "band": "9-11"})
                self.assertEqual((number(got), len(got["items"])), (1, 1), kind)
            panel.recent_rate({"id": panel.recent_photos({"kind": "top"})["items"][0]["id"], "answer": "like"})
            got = panel.recent_photos({"kind": "top", "band": "9-11"})
            self.assertEqual((number(got), got["items"]), (0, []))
            with store.db:                        # оценку сняли: её копия снова неоценённая
                store.db.execute("DELETE FROM ratings WHERE dhash=?", (rated[0],))
            self.assertEqual(number(panel.recent_photos({"kind": "top", "band": "9-11"})), 1)

    def test_score_buttons_show_how_forecasts_came_true(self):
        panel, db = self.panel, self.app.store.db
        panel.start("scores")
        with db:
            db.execute("UPDATE ratings SET pred=NULL")
            for n in range(30):
                db.execute("INSERT INTO ratings VALUES(?,?,?,?,?,?,?,?,?,?)", (
                    f"live{n}", f"{n:016x}", None, 8.5 if n < 24 else 1.0, None, 1, time.time(), 9.3, "manual", APP.FEATURE_VERSION))
        self.assertEqual(APP.live_rates(self.app.store), {"9-11": (0.8, 30)})
        self.assertIn("9–10: понравилось 80% (из 30)", APP.live_line(self.app.store))
        self.assertEqual([b["rate"] for b in panel.recent_photos({"kind": "top"})["bands"]], [80, None, None, None, None])

    def test_health_shows_what_was_promised_and_that_the_best_ran_out(self):
        store = self.app.store
        def fill(liked):
            with store.db as db:
                db.execute("DELETE FROM ratings")
                for n in range(240):
                    db.execute("INSERT INTO ratings VALUES(?,?,?,?,?,?,?,?,?,?)", (
                        f"p{n}", f"{n + 1:016x}", None, 8.5 if n < liked else 1.0 if n % 2 else 6.0, None, 1, 9000.0 + n,
                        7.5 if n < 60 else 3.0, "manual", APP.FEATURE_VERSION))
        fill(30)
        store.put("best_hits", [0] * 60)                                            # прежний режим оценки давно не используется
        store.put("model", {**(store.get("model") or {}), "odds": [[9.0, 0.95], [7.5, 0.8], [3.0, 0.1]]})
        text = APP.live_line(store)
        self.assertIn("7–8: понравилось 50% (из 60), ждала 80%; ниже 5: понравилось 0% (из 180), ждала 10%", text)
        self.assertIn("обещает заметно больше", text)
        self.assertIn("среди последних 240 было только 0", text)
        self.assertNotIn("Лучшие попадают", APP.model_health(self.app)["text"])
        fill(48)
        self.assertIn("обещания сбываются", APP.live_line(store))
        store.put("model", {**store.get("model"), "odds": None})                    # модель ещё без таблицы шансов
        self.assertNotIn("ждала", APP.live_line(store))

    def test_rechecked_ratings_are_not_a_check_on_new_photos(self):
        """Переспрошенное старое фото: ответ свежий, прогноз старый. Таких после десятков подходов больше, чем новых."""
        panel, store = self.panel, self.app.store
        add = lambda db, n, pred, good: db.execute("INSERT INTO ratings VALUES(?,?,?,?,?,?,?,?,?,?)", (
            f"q{n}", f"{n + 1:016x}", f"/new/{n}.jpg", 8.5 if good else 1.0, None, 1, 5000.0 + n, pred, "manual", APP.FEATURE_VERSION))
        with store.db as db:
            db.execute("UPDATE ratings SET pred=NULL")
            for n in range(40):
                add(db, n, 9.3 if n < 20 else 2.0, n < 18)                         # новые: угадала почти всё
            for n in range(40, 740):
                add(db, n, 9.3, False)                                             # перепроверенные позже: все «ошибки»
        self.assertEqual(APP.live_rates(store)["9-11"][0], 0.0)
        store.put("confirmed", [f"{n + 1:016x}" for n in range(40, 700)])
        store.put("mirror", [[f"{n + 1:016x}", 9.0, 1.0] for n in range(700, 740)])
        self.assertEqual(APP.live_rates(store)["9-11"], (0.9, 20))
        self.assertEqual(len(APP.live_rows(store)), 40)
        self.assertGreater(APP.model_health(self.app)["auc"], 0.9)
        panel.model.d.setdefault("metrics", {})["top"] = {"sure": {"score": 9.0, "good": 0.97, "share": 0.02, "steps": [[9.0, 0.97, 0.02]]}}
        panel.scores = {"/new/1.jpg": (9.5, 0), "/other/1.jpg": (9.1, 0), "/other/2.jpg": (8.0, 0)}
        text = panel.sure_life()
        self.assertIn("из новых фото с баллом от 9,0 вам понравились 18 из 20", text)
        self.assertIn("сейчас 1: самое вкусное из скачанного вы уже оценили", text)      # оценённое и слабое не в счёт
        panel.scores = {f"/other/{n}.jpg": (9.5, 0) for n in range(50)}
        self.assertTrue(panel.sure_life().endswith("сейчас 50."))
        self.assertIn("Проверка жизнью", panel.super_info(time.time(), 0)["about"])
        panel.model.d["metrics"]["top"] = None
        self.assertEqual(panel.sure_life(), "")

    def test_changed_rating_keeps_the_forecast_made_before_the_first_one(self):
        panel, db = self.panel, self.app.store.db
        panel.start("scores")
        item = panel.recent_photos({})["items"][0]
        row = panel.recent_items[item["id"]]
        row["score"] = 7.7
        panel.recent_rate({"id": item["id"], "answer": "like"})
        code = f"{row['dhash']:016x}"
        panel.scores[row["path"]] = (9.9, 0.0)      # модель это фото уже выучила
        again = panel.recent_photos({"kind": "mine"})["items"][0]
        panel.recent_rate({"id": again["id"], "answer": "bad"})
        self.assertEqual(db.execute("SELECT score,pred FROM ratings WHERE dhash=?", (code,)).fetchall(), [(1.0, 7.7)])

    def test_my_ratings_can_be_filtered_by_mark(self):
        panel, db = self.panel, self.app.store.db
        every = panel.recent_photos({"kind": "mine"})
        count = {b["key"]: b["n"] for b in every["bands"]}
        self.assertEqual(sum(count.values()), db.execute("SELECT COUNT(DISTINCT dhash) FROM ratings").fetchone()[0])
        for key in ("like", "bad"):
            got = panel.recent_photos({"kind": "mine", "band": key})
            self.assertEqual({x["mine"] for x in got["items"]}, {key})
            seen, at = len(got["items"]), got["next"]
            while at is not None:
                got = panel.recent_photos({"kind": "mine", "band": key, "from": at})
                seen, at = seen + len(got["items"]), got["next"]
            self.assertEqual(seen, count[key])

    def test_model_of_an_older_version_is_retrained_once(self):
        self.panel.start("scores")
        self.panel.model.d["rev"] = 1
        self.panel.smart_on = True
        self.panel.smart_set(full_ts=time.time(), harvest_next=time.time() + 999, vision_next=time.time() + 999)
        self.ran.clear()
        self.panel.smart_tick()
        self.assertEqual(self.ran, ["train"])
        self.assertGreater(self.panel.smart_get()["rev_ts"], 0)

    def test_weak_new_photos_are_hidden_and_put_aside_and_a_like_brings_them_back(self):
        panel, store = self.panel, self.app.store
        panel.start("scores")
        panel.smart_on = True
        panel.smart_set(floor_ts=1, vision_error="нет", pick_ts=time.time())
        folder = self.root / "Harvest" / "new"
        for i in range(4):
            make_photo(folder / f"{i}.jpg", 0.9, 7000 + i)
        APP.scan(self.app)
        path = lambda n: str(folder / f"{n}.jpg")
        camera = next(p for p in panel.scores if "Harvest" not in p)
        panel.scores.update({path(0): (1.5, 0), path(1): (2.0, 0), path(2): (8.0, 0), camera: (0.5, 0)})
        hashes = dict(store.db.execute("SELECT path,dhash FROM photos"))
        with store.db:                                         # второе слабое фото вы уже лайкнули
            store.db.execute("INSERT INTO ratings VALUES('k',?,?,9,?,1,1,NULL,'manual',?)",
                             (hashes[path(1)], path(1), b"", APP.FEATURE_VERSION))
        got = panel.recent_photos({})
        names = {Path(panel.recent_items[x["id"]]["path"]).name for x in got["items"] if "/new/" in panel.recent_items[x["id"]]["path"]}
        self.assertEqual(names, {"2.jpg"})                     # слабое и оценённое скрыты, непроверенное ждёт
        self.assertGreaterEqual((got["weak"], got["waiting"]), (1, 1))
        with mock.patch.object(APP, "FLOOR_PAIRS", 0):
            panel.smart_settings({"floor": 0})
            self.assertEqual(panel.auto_sweep(), 0)
            panel.smart_settings({"floor": 4})
            self.assertEqual(panel.auto_sweep(), 1)
            self.assertEqual(panel.auto_sweep(), 0)
        self.assertFalse(Path(path(0)).exists())
        self.assertTrue(Path(path(1)).exists() and Path(path(3)).exists() and Path(camera).exists())
        swept = panel.recent_photos({"kind": "swept"})["items"]
        self.assertEqual([x["score"] for x in swept], [1.5])
        self.assertIn("Вернул", panel.recent_rate({"id": swept[0]["id"], "answer": "like"})["msg"])
        self.assertTrue(Path(path(0)).exists())
        self.assertEqual(panel.recent_photos({"kind": "swept"})["items"], [])
        self.assertIn("Отсеял", panel.smart_info()["text"])

    def test_photos_being_downloaded_are_shown_and_rated_before_any_scan(self):
        panel, db, now = self.panel, self.app.store.db, time.time()
        panel.start("scores")
        self.assertIn("новых фото нет", panel.recent_photos({"kind": "live"})["note"])      # и пустоту не запоминает
        home = self.root / "Harvest" / "a.example" / "part2"
        rows = []
        for i, age in enumerate((5, 20 * 60, 2 * 3600, 30 * 3600, 60)):
            make_photo(home / f"n{i}.jpg", 0.5, 7000 + i)
            with Image.open(home / f"n{i}.jpg") as img:
                code = APP._harvest_module().dhash(img)
            rows.append({"file": f"n{i}.jpg", "url": "x", "page": "https://www.a.example/g/1/", "ts": now - age, "dhash": code,
                         "tags": ["beach"], **({"score": 7.5 + i / 10} if i != 1 else {})})
        rows.append({"file": "gone.jpg", "ts": now - 3, "dhash": 12345})
        journal = home / APP._harvest_module().MANIFEST
        journal.write_text('ts": 1}\n' + "".join(json.dumps(r) + "\n" for r in rows), encoding="utf-8")
        name = lambda x: Path(panel.recent_items[x["id"]]["path"]).name
        page = panel.recent_photos({"kind": "live"})
        self.assertEqual([name(x) for x in page["items"]], ["n0.jpg", "n4.jpg", "n1.jpg", "n2.jpg"])      # старше суток и пропавшие не здесь
        self.assertEqual([x["score"] for x in page["items"]], [7.5, 7.9, None, 7.7])
        self.assertEqual((page["items"][0]["ago"], page["items"][0]["from"]), (0, {"site": "a.example", "tags": [{"name": "beach", "like": False}]}))
        self.assertEqual([name(x) for x in panel.recent_photos({"kind": "live", "band": "15m"})["items"]], ["n0.jpg", "n4.jpg"])
        self.assertEqual([name(x) for x in panel.recent_photos({"kind": "live", "order": "best"})["items"]], ["n4.jpg", "n2.jpg", "n0.jpg", "n1.jpg"])
        # оценка без сканирования: признаки считаются на месте, догадка модели до оценки сохранена
        first = next(x for x in panel.recent_photos({"kind": "live"})["items"] if name(x) == "n0.jpg")
        self.assertEqual(db.execute("SELECT COUNT(*) FROM photos WHERE path LIKE '%part2%'").fetchone()[0], 0)
        self.assertEqual(panel.recent_rate({"id": first["id"], "answer": "wow"})["mine"], "wow")
        score, feats, pred = db.execute("SELECT score,feats,pred FROM ratings WHERE path=?", (str(home / "n0.jpg"),)).fetchone()
        self.assertEqual((score, len(feats) > 50, pred), (10.0, True, 7.5))
        self.assertEqual(panel.recent_rate({"id": first["id"], "answer": "wow"})["msg"], "Отменено.")
        self.assertEqual(panel.recent_rate({"id": first["id"], "answer": "bad"})["mine"], "bad")
        self.assertNotIn("n0.jpg", [name(x) for x in panel.recent_photos({"kind": "live"})["items"]])      # оценённое не возвращается
        scan_quietly(self.app)
        self.assertEqual(db.execute("SELECT COUNT(*) FROM ratings WHERE path LIKE '%n0.jpg'").fetchone()[0], 1)
        # экран открыт: сколько прибавилось; сам список при этом не сбрасывается
        shown = dict(panel.recent_items)
        with journal.open("a", encoding="utf-8") as handle:
            handle.write(json.dumps({**rows[2], "file": "n3.jpg", "ts": now + 5}) + "\n")
        self.assertEqual(panel.recent_photos({"kind": "live", "since": page["live"]})["n"], 1)
        self.assertEqual(panel.recent_items, shown)
        lost = next(x for x in panel.recent_photos({"kind": "live"})["items"] if name(x) == "n3.jpg")
        (home / "n3.jpg").unlink()
        panel.recent_items[lost["id"]]["blob"] = None
        self.assertIn("файла уже нет", panel.recent_rate({"id": lost["id"], "answer": "like"})["msg"])

    def test_harvester_takes_the_retrained_model_without_a_restart(self):
        panel, store = self.panel, self.app.store
        with mock.patch.object(APP, "FLOOR_PAIRS", 0):
            conf = panel.judge_conf(Path(self.app.db_path).parent)
        judge = APP.Judge(conf)
        old, data = judge.model, store.get("model")
        self.assertFalse(judge.renew())                               # ничего не изменилось
        APP.save_model(store, {**data, "stamp": judge.stamp + 100})
        photo = next(r[0] for r in store.db.execute("SELECT path FROM photos"))
        judge.score(Path(photo).read_bytes())
        self.assertIs(judge.model, old)                               # проверяет раз в минуту
        judge.look = 0
        with contextlib.redirect_stdout(io.StringIO()):
            judge.score(Path(photo).read_bytes())
            for _ in range(200):
                if judge.look:
                    break
                time.sleep(0.02)
        self.assertIsNot(judge.model, old)
        self.assertEqual(judge.stamp, data["stamp"] + 100)
        # новой модели нужна другая нейросеть: судим прежней, сбор перезапустит панель
        judge.net, kept = "emb2", judge.model
        APP.save_model(store, {**data, "stamp": judge.stamp + 100, "emb2": {"share": 0}})
        self.assertFalse(judge.renew())
        self.assertIs(judge.model, kept)
        # панель видит, что сборщик судит свежей моделью, и зря его не перезапускает
        now = time.time()
        live = {"started": now - 7 * 3600, "code": APP._harvest_module().CODE_MARK, "taste": 6}
        with mock.patch.multiple(panel, harvest={"net": ""}, harvest_running=lambda: True, judge_conf=lambda folder: {"net": ""}), \
                mock.patch.dict(panel.model.d, {"stamp": now - 60}):
            for model, restart in ((0, True), (now - 60, False)):
                with mock.patch.object(panel, "harvest_read", lambda: {**live, "model": model}):
                    self.assertEqual(bool(panel.judge_stale(now)), restart)

    def test_scores_follow_your_rating_without_training(self):
        import numpy as np
        panel, store = self.panel, self.app.store
        panel.start("scores")
        rows = store.db.execute("SELECT path,dhash FROM photos WHERE dhash!='' AND dhash NOT IN (SELECT dhash FROM ratings) ORDER BY path").fetchall()
        (mine, code), (near, near_code), (far, far_code) = rows[0], rows[1], rows[2]
        for hsh, side in ((code, 0), (near_code, 0), (far_code, 5)):
            APP.EMB_VECS[int(hsh, 16)] = np.eye(8, dtype=np.float16)[side]
        panel.model.d["emb"] = {"share": 0.9, "w": [0.0] * 8, "mean": [0.1] * 8}
        before = dict(panel.scores)
        with mock.patch.object(APP.Model, "predict_many", lambda self, feats, hashes: [(7.0, 0.0)] * len(hashes)):
            self.assertEqual((panel.learn_now(), panel.learned_line()), (0, ""))           # новых оценок нет
            rate = lambda score, ts: store.db.execute("INSERT OR REPLACE INTO ratings(fkey,dhash,path,score,feats,session,ts,pred,origin,ver) "
                                                      "SELECT 'q',dhash,path,?,feats,1,?,5,'manual',ver FROM photos WHERE path=?", (score, ts, mine))
            with store.db:
                rate(1.0, time.time() + 1)
            self.assertGreaterEqual(panel.learn_now(), 1)
            dropped = panel.scores[near][0]
            self.assertLess(dropped, max(0.5, before[near][0] - 2))
            self.assertLess(abs(panel.scores[far][0] - before[far][0]), 1)
            self.assertIn("уже учтены", panel.learned_line())
            panel.learn_now()
            self.assertEqual(panel.scores[near][0], dropped)                              # поправка не копится
            with store.db:
                rate(10.0, time.time() + 2)                                               # передумали
            panel.learn_now()
            self.assertGreater(panel.scores[near][0], before[near][0])
            # сборщик узнаёт об оценке сам, без перезапуска
            with mock.patch.object(APP, "FLOOR_PAIRS", 0), mock.patch.dict(panel.model.d, {"emb": {}}):
                judge = APP.Judge({**panel.judge_conf(Path(self.app.db_path).parent)})
            self.assertEqual(judge.learn(), 0)                                            # судит без нейросети: сравнивать нечем
            judge.net, judge.model.d["emb"] = "emb", panel.model.d["emb"]
            self.assertEqual(judge.learn(), 1)
            self.assertGreater(judge.fresh.shift("emb", np.eye(8, dtype=np.float32)[:1])[0], 1)
            self.assertGreater(judge.taught, judge.stamp)
            self.assertEqual(judge.learn(), 0)                                            # то же самое второй раз не считает
        before_saved = APP.load_scores(store)
        self.assertEqual(before_saved[near][0], before[near][0])                          # в базе остаются баллы модели

    def test_rating_schedules_the_correction_once(self):
        panel = self.panel
        panel.start("scores")
        panel.learn_timer = None
        with mock.patch.object(APP.threading, "Timer") as timer:
            panel.autotrain()
            panel.autotrain()
        timer.assert_called_once_with(2.0, panel.learn_now)

    def test_downloads_of_the_day_are_never_fewer_than_files(self):
        panel = self.panel
        panel.start("scores")
        for n in range(3):
            make_photo(self.root / "Harvest" / "new" / f"{n}.jpg", 0.9, 8100 + n)
        scan_quietly(self.app)
        panel.scores.update({str(self.root / "Harvest" / "new" / f"{n}.jpg"): (9.0, 0) for n in range(3)})
        now = time.time()
        self.app.store.put("harvest_log", [{"start": now - 60, "end": now, "saved": 1, "looked": 1, "refused": 0, "known": 0, "asked": 1, "busy": 0}])
        self.assertIn("Сегодня скачано: 3. Ещё не оценённых вами проверено моделью: 3", panel.harvest_card({}, False)["text"])
        self.assertEqual(panel.why_nothing({"pages": 9, "small": 2, "refused": 3}), ["открыл страниц 9: не в вашем вкусе 3, мелких 2"])

    def test_harvester_gets_the_model_and_scores_like_the_panel(self):
        import numpy as np
        panel, store = self.panel, self.app.store
        folder = Path(self.app.db_path).parent
        with mock.patch.object(APP, "FLOOR_PAIRS", 1.1):
            self.assertIsNone(panel.judge_conf(folder))               # слабой модели отбор не доверяем
        with mock.patch.object(APP, "FLOOR_PAIRS", 0):
            conf = panel.judge_conf(folder)
            self.assertEqual((conf["gate"], conf["floor"], conf["net"]), (6, 4, ""))
            with mock.patch.object(APP.subprocess, "Popen") as popen:
                self.assertIn("запущен", APP.Panel.harvest_start(panel, {"links": "https://a.example/x", "count": 5}))
            command = popen.call_args[0][0]
            self.assertEqual(json.loads(Path(command[command.index("--judge") + 1]).read_text(encoding="utf-8")), conf)
            panel.harvest = None
            panel.smart_settings({"gate": 0})
            self.assertIsNone(panel.judge_conf(folder))
            panel.smart_settings({"gate": 6})
            with mock.patch.dict(panel.model.d, {"emb2": {"share": 0.5}}):
                self.assertIsNone(panel.judge_conf(folder))           # модель училась с нейросетью, а её здесь нет
        path = next(iter(panel.scores)) if panel.scores else next(r[0] for r in store.db.execute("SELECT path FROM photos"))
        feats, code, _w, _h = APP.extract(path)
        dhash = int(code, 16)
        judge = APP.Judge(conf)
        self.assertAlmostEqual(judge.score(Path(path).read_bytes()), panel.model.predict(feats, dhash)[0], places=6)
        judge.keep()
        self.assertFalse(Path(conf["vectors"]).exists())
        # с нейросетью: вектор сохранённого фото достаётся панели, повторно его не считают
        vec = np.full(512, 512 ** -0.5, dtype=np.float32)
        judge.net, judge.engine = "emb2", mock.Mock(MODEL_ID=APP.VisionEngine.MODEL_ID, encode=lambda src: vec.tobytes())
        seen = []
        judge.model = mock.Mock(predict=lambda f, h: (seen.append(h in APP.PHONE_VECS) or 7.0, 0))
        self.assertEqual(judge.score(Path(path).read_bytes()), 7.0)
        self.assertEqual(seen, [True])                                # модель видела вектор этого фото
        small = judge.measure(Path(path).read_bytes())                # кадр уже виден на превью: нейросеть второй раз не зовём
        judge.engine.encode = mock.Mock(side_effect=AssertionError("второй просмотр"))
        self.assertEqual(judge.again(Path(path).read_bytes(), small), small)
        self.assertEqual(small[1]["h"], code)
        self.assertNotIn(dhash, APP.PHONE_VECS)
        judge.keep()
        judge.keep()
        with open(conf["vectors"], "a", encoding="utf-8") as handle:
            handle.write("{оборванная строка\n")
        self.assertEqual(APP.take_judged(store, folder), 1)
        self.assertEqual(APP.take_judged(store, folder), 0)
        got = store.db.execute("SELECT vec FROM phone_vectors WHERE dhash=?", (code,)).fetchone()[0]
        self.assertTrue(np.allclose(np.frombuffer(got, dtype=np.float16), vec, atol=1e-3))

    def test_weak_photos_stay_while_the_model_guesses_badly_or_were_downloaded_before(self):
        panel = self.panel
        panel.start("scores")
        panel.smart_on = True
        make_photo(self.root / "Harvest" / "new" / "0.jpg", 0.9, 7100)
        APP.scan(self.app)
        panel.scores[str(self.root / "Harvest" / "new" / "0.jpg")] = (1.0, 0)
        panel.smart_set(floor_ts=1, vision_error="нет")
        with mock.patch.object(APP, "FLOOR_PAIRS", 1.1):
            self.assertEqual(panel.auto_sweep(), 0)
        with mock.patch.object(APP, "FLOOR_PAIRS", 0):
            panel.smart_set(vision_error="")
            self.assertEqual(panel.auto_sweep(), 0)            # нейросеть это фото ещё не видела
            panel.smart_set(floor_ts=time.time() + 60, vision_error="нет")
            self.assertEqual(panel.auto_sweep(), 0)

    def test_top_can_be_rated_and_saved_to_a_folder(self):
        panel, store, folder = self.panel, self.app.store, self.app.best_dir / "Топ"
        self.assertEqual(panel.top_items() if not panel.scores else [], [])
        panel.start("scores")
        with mock.patch.multiple(APP, TOP_SHOW=4, SERIES_SIMILAR=2.0, MIN_BEST_QUALITY=-1):
            page = panel.recent_photos({"kind": "top"})
            items = page["items"]
            self.assertTrue(len(items) == 4 and page["next"] is None)
            scores = [x["score"] for x in items]
            self.assertEqual(scores, sorted(scores, reverse=True))
            hashes = [panel.recent_items[x["id"]]["dhash"] for x in items]
            self.assertFalse(set(hashes) & set(APP.rated_hashes(store)))
            panel.recent_rate({"id": items[0]["id"], "answer": "bad"})
            panel.recent_rate({"id": items[1]["id"], "answer": "wow"})
            ids = [x["id"] for x in items]
            self.assertIn("Сохранил новых фото: 3", panel.top_save({"ids": [*ids, 999999]})["msg"])   # 👎 не сохраняется
            files = list(folder.iterdir())
            self.assertEqual(len(files), 3)
            self.assertIn("Новых для сохранения нет", panel.top_save({"ids": ids})["msg"])
            self.assertEqual(len(list(folder.iterdir())), 3)
            again = panel.recent_photos({"kind": "top"})["items"]        # оценённые ушли, сохранённые отмечены
            seen = {panel.recent_items[x["id"]]["dhash"]: x["saved"] for x in again}
            self.assertFalse(set(hashes[:2]) & set(seen))
            self.assertTrue(seen[hashes[2]] and seen[hashes[3]])
        APP.scan(self.app)
        self.assertFalse([p for (p,) in store.db.execute("SELECT path FROM photos") if "Топ" in p])      # копии не кандидаты

    def test_strict_top_is_honestly_empty_and_doubtful_photos_have_their_list(self):
        panel = self.panel
        panel.start("scores")
        table = [[9.0, 0.9], [5.0, 0.5], [1.0, 0.1]]
        with mock.patch.multiple(APP, SERIES_SIMILAR=2.0, MIN_BEST_QUALITY=-1), mock.patch.dict(panel.model.d, {"odds": table}), \
                mock.patch.object(type(panel.model), "sees", return_value=True):
            for n, path in enumerate(panel.scores):
                panel.scores[path] = (n % 10 + 0.0, 0)
            panel.smart_config({"strict": 80})
            top = panel.recent_photos({"kind": "top"})
            self.assertTrue(top["items"] and all(x["score"] >= 8 for x in top["items"]))
            self.assertEqual((top["strict"], top["variety"]), (80, 1))
            self.assertTrue(all(i["score"] >= 8 for i in (panel.best_grid({}), panel.best_items.values())[1]))
            doubt = panel.recent_photos({"kind": "doubt"})["items"]
            self.assertEqual(doubt[0]["score"], 5.0)
            gaps = [min(4, abs(x["score"] - 5)) for x in doubt]          # за краями таблицы шанс одинаковый
            self.assertEqual(gaps, sorted(gaps))
            panel.smart_config({"strict": 95})
            empty = panel.recent_photos({"kind": "top"})
            self.assertEqual(empty["items"], [])
            self.assertIn("9–10 не найдено", empty["note"])
            page = panel.best_grid({})
            self.assertTrue(page["items"] == [] and page["more"])
            self.assertTrue(panel.best_grid({"all": True})["items"])

    def test_ready_check_runs_the_real_judge_and_says_what_to_fix(self):
        panel = self.panel
        rows = lambda got: {r["name"]: r for r in got["rows"]}
        with mock.patch.object(APP, "FLOOR_PAIRS", 0):
            got = panel.ready_check({"start": True})
            self.assertTrue(got["wait"])
            for _ in range(200):
                if panel.judge_test:
                    break
                time.sleep(0.1)
            got = panel.ready_check({"start": False})
            self.assertFalse(got["wait"])
            judged = rows(got)["Отбор до скачивания"]
            self.assertEqual(judged["mark"], "ok", judged)
            self.assertEqual(rows(got)["База оценок"]["mark"], "ok")
            self.assertEqual(rows(got)["Где искать"]["mark"], "bad")
            self.assertIn("Вставьте ссылки", rows(got)["Где искать"]["todo"])
            self.assertIn("Готово", got["title"])
            self.assertTrue(all(r["todo"] for r in got["rows"] if r["mark"] in ("bad", "warn")), got["rows"])
        broken = {}
        panel.run_judge_test({"panel": "/нет.py", "gate": 6}, self.root, next(self.root.rglob("*.jpg")), broken)
        self.assertIn("не запустился", broken["error"])

    def test_night_can_be_stopped(self):
        self.panel.night_toggle({"hour": 6})
        self.assertTrue(self.panel.night_info()["on"])
        self.assertIn("остановлена", self.panel.night_toggle({}))
        self.assertFalse(self.panel.smart_on or self.panel.night_info()["on"])

    def test_lesson_adds_photos_unlike_everything_rated(self):
        import numpy as np
        self.panel.versus_fill()
        pool = list(self.panel.versus_queue)
        rated = [int(r[0], 16) for r in self.app.store.db.execute("SELECT dhash FROM ratings")]
        APP.EMB_VECS.clear()
        for h in rated + [i["dhash"] for i in pool]:
            APP.EMB_VECS[h] = np.eye(8, dtype=np.float32)[0]
        odd = pool[-1]
        APP.EMB_VECS[odd["dhash"]] = np.eye(8, dtype=np.float32)[5]
        self.assertEqual(self.panel.unfamiliar(pool)[0]["path"], odd["path"])
        self.panel.versus_fill([[9.0, 10.0, "new"]] * (APP.LESSON_NEW - 1))
        self.assertEqual([i["path"] for i in self.panel.versus_queue if i["kind"] == "new"], [odd["path"]])
        self.assertEqual(len({i["path"] for i in self.panel.versus_queue}), len(self.panel.versus_queue))

    def test_comparison_shows_the_most_similar_photos(self):
        import numpy as np
        self.panel.versus_step({})
        item, (likes, _bad) = self.panel.versus["now"], self.panel.versus_refs
        for n, (hsh, _path) in enumerate(likes):
            APP.PHONE_VECS[hsh] = np.eye(8, dtype=np.float16)[n % 7]
        APP.PHONE_VECS[item["dhash"]] = np.eye(8, dtype=np.float16)[3]
        like = self.panel.versus_near(item)[0]
        self.assertEqual((like["path"], like["same"]), (likes[3][1], 100))

    def test_saved_photos_are_listed_newest_first(self):
        ids = [x["id"] for x in self.panel.best_grid({})["items"]][:2]
        for number in ids:
            self.panel.grab({"id": number})
        page = self.panel.saved_photos({})
        self.assertEqual((len(page["items"]), page["total"], page["next"]), (2, 2, None))
        self.assertTrue(all(Path(self.panel.saved_items[i]["path"]).is_file() for i in page["items"]))

    def test_recheck_flips_and_remembers_what_is_right(self):
        db = self.app.store.db
        hashes = [r[0] for r in db.execute("SELECT DISTINCT dhash FROM ratings ORDER BY dhash LIMIT 3")]
        self.app.store.put("suspects", hashes)
        score = lambda h: db.execute("SELECT score FROM ratings WHERE dhash=?", (h,)).fetchone()[0]
        old = [score(h) for h in hashes]
        page = self.panel.recheck({})["items"]
        self.assertEqual([i["like"] for i in page], [v > 5 for v in old])
        self.assertTrue(self.panel.flip({"id": page[0]["id"]})["changed"])
        self.assertNotEqual(score(hashes[0]) > 5, old[0] > 5)
        self.assertFalse(self.panel.flip({"id": page[0]["id"]})["changed"])
        self.assertEqual(score(hashes[0]), old[0])
        self.assertEqual(len(self.panel.recheck({})["items"]), 3)      # сетку просто закрыли: ничего не подтверждено
        self.assertEqual(self.panel.recheck({"done": True})["items"], [])

    def test_best_grid_can_show_one_tag(self):
        db = self.app.store.db
        every = [x["id"] for x in self.panel.best_grid({})["items"]]
        hashes = [f"{self.panel.best_items[i]['dhash']:016x}" for i in every[:3]]
        with db:
            db.executemany("INSERT INTO photo_tags VALUES(?,'beach')", [(h,) for h in hashes])
        self.panel._sieve_cache = (None, 0.0, None)
        button = {"name": "beach", "mine": False, "like": False, "rate": None, "n": 3}
        self.assertEqual(self.panel.best_grid({})["sieve"]["tags"], [button])
        self.panel.toggle_tag("Beach")
        self.assertEqual(self.panel.best_grid({})["sieve"]["tags"], [{**button, "mine": True, "like": True}])
        page = self.panel.best_grid({"tag": "beach"})
        self.assertEqual({f"{self.panel.best_items[x['id']]['dhash']:016x}" for x in page["items"]}, set(hashes))
        last = self.panel.best_grid({"tag": "beach", "shown": [x["id"] for x in page["items"]]})
        self.assertEqual(last["items"], [])
        self.assertIn("закончились", last["msg"])

    def places(self):
        """Новые фото делим по двум сайтам и двум тегам: {отпечаток: (сайт, тег)}."""
        db = self.app.store.db
        fresh = sorted({f"{i['dhash']:016x}" for i in APP.candidates(self.app)})
        where = {h: (("a.com", "b.com")[n % 2], ("sun", "sea", "sun")[n % 3]) for n, h in enumerate(fresh)}
        with db:
            db.executemany("INSERT INTO photo_from VALUES(?,?)", [(h, w[0]) for h, w in where.items()])
            db.executemany("INSERT INTO photo_tags VALUES(?,?)", [(h, w[1]) for h, w in where.items()])
        return where

    def test_top_new_and_disputed_photos_can_be_filtered_by_site_tag_and_favourites(self):
        self.fake_start("scores")
        where, codes = self.places(), lambda page: {f"{self.panel.recent_items[x['id']]['dhash']:016x}" for x in page["items"]}
        self.panel.smart_settings({"strict": 0, "variety": 0})
        with mock.patch.multiple(APP, MIN_BEST_QUALITY=-1, TOP_SHOW=500):
            for kind in ("top", "", "doubt"):
                every = codes(self.panel.recent_photos({"kind": kind, "all": True}))
                self.assertTrue(every, kind)
                page = self.panel.recent_photos({"kind": kind, "all": True, "site": "a.com", "tag": "sun"})
                self.assertEqual(codes(page), {h for h in every if where[h] == ("a.com", "sun")}, kind)
                self.assertTrue(all(x["from"] == {"site": "a.com", "tags": [{"name": "sun", "like": False}]} for x in page["items"]))
                counts = {x["name"]: x["n"] for x in page["sieve"]["sites"]}
                self.assertEqual(counts, {name: sum(w == (name, "sun") for w in where.values()) for name in ("a.com", "b.com")})
            self.assertEqual(self.panel.recent_photos({"kind": "top", "mine": True})["items"], [])     # любимых ещё нет
            self.assertIn("в любимых", self.panel.site_fav({"site": "b.com"})["msg"])
            self.panel.toggle_tag("sea")
            page = self.panel.recent_photos({"kind": "top", "all": True, "mine": True})
            self.assertEqual(codes(page), {h for h, w in where.items() if w[0] == "b.com" or w[1] == "sea"} & codes(
                self.panel.recent_photos({"kind": "top", "all": True})))
            self.assertEqual([(x["name"], x["mine"]) for x in self.panel.recent_photos({"kind": "top"})["sieve"]["sites"]],
                             [("b.com", True), ("a.com", False)])
            self.assertIn("убран", self.panel.site_fav({"site": "b.com"})["msg"])
            best = self.panel.best_grid({"site": "a.com"})["items"]
            self.assertTrue(best and all(x["from"]["site"] == "a.com" for x in best))

    def test_show_all_ignores_strictness_goes_on_page_by_page_and_does_not_fool_the_sure_mode(self):
        self.fake_start("scores")
        self.places()
        line = max(v[0] for v in self.panel.scores.values()) + 1        # черта, которую не проходит никто
        rule = {"score": line, "good": 0.96, "share": 0.01, "liked": 0, "seen": 0}
        self.panel.smart_settings({"sure": 1, "variety": 0})
        with mock.patch.multiple(APP, MIN_BEST_QUALITY=-1, TOP_SHOW=5), mock.patch.object(APP, "sure_rule", return_value=rule):
            empty = self.panel.recent_photos({"kind": "top", "site": "a.com"})
            self.assertEqual(empty["items"], [])
            self.assertIn("Показать все", empty["note"])
            seen, at = [], 0
            while at is not None:
                page = self.panel.recent_photos({"kind": "top", "all": True, "site": "a.com", "from": at})
                seen += [(x["score"], self.panel.recent_items[x["id"]]["path"]) for x in page["items"]]
                at = page["next"]
            self.assertGreater(len(seen), 5)
            self.assertEqual(len({path for _score, path in seen}), len(seen))
            self.assertEqual([score for score, _path in seen], sorted((score for score, _path in seen), reverse=True))
            self.panel.recent_rate({"id": page["items"][-1]["id"] if page["items"] else max(self.panel.recent_items), "answer": "bad"})
        self.assertFalse(self.app.store.get("sure_picked"))             # это не выбор режима, а ваш просмотр

    def test_sites_you_like_more_often_become_favourites_and_get_a_bigger_share(self):
        db = self.app.store.db
        with db:
            for n in range(60):
                site, liked = ("good.com", n % 4 != 0) if n < 30 else ("dull.com", n % 10 == 0)
                db.execute("INSERT INTO photo_from VALUES(?,?)", (f"{900000 + n:016x}", site))
                db.execute("INSERT INTO ratings(fkey,dhash,path,score,ts) VALUES(?,?,?,?,?)",
                           (f"s{n}", f"{900000 + n:016x}", f"/s/{n}.jpg", 9.0 if liked else 6.0, time.time()))      # 👌 это не «нравится»
        self.assertEqual(self.panel.fav_sites(), {"good.com": False})
        self.assertIn("good.com 73% (22/30), dull.com 10% (3/30)", self.panel.site_text())
        urls = ["https://www.one.com/tag/x", "https://two.com/tag/x"]
        shares = lambda: self.panel.source_shares(urls, 100)[0]
        self.assertEqual(shares()[urls[0]], shares()[urls[1]])
        self.panel.site_fav({"site": "one.com"})
        self.assertGreater(shares()[urls[0]], shares()[urls[1]])

    def test_often_liked_tags_follow_the_favourites(self):
        rates = {"sun": (0.6, 10, 6), "cat": (0.8, 10, 8), "dull": (0.1, 10, 1), "mine": (0.2, 10, 2)}
        self.panel.toggle_tag("mine")
        with mock.patch.object(self.panel, "tag_info", lambda: {"rates": rates, "base": 0.3}):
            self.assertEqual([t["name"] for t in self.panel.fav_tags()["tags"]], ["mine", "cat", "sun"])

    def test_grid_works_before_the_first_model(self):
        self.panel.scores = {}
        self.assertIn("Рейтинг ещё не посчитан", self.panel.best_grid({})["msg"])
        self.panel.model = None
        page = self.panel.best_grid({})
        self.assertTrue(page["items"])
        self.assertIn("не обучена", page["msg"])

    def test_failed_copy_is_reported_and_not_counted_as_like(self):
        self.fake_start("scores")
        ids = [x["id"] for x in self.panel.best_grid({})["items"]]
        before = self.app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        with mock.patch.object(APP, "transfer_once", side_effect=OSError("нет места")):
            page = self.panel.best_download({"chosen": ids[:1], "shown": ids})
        self.assertIn("нет места", page["msg"])
        self.assertIn(ids[0], [x["id"] for x in page["items"]])
        self.assertEqual(self.app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0], before)


class FakeBig:
    """Вместо ViT-L-14: 768 чисел, в которых есть тот же признак, что и у FakeVision."""

    def __init__(self, *_a):
        self.seen = []

    def encode(self, path):
        import numpy as np
        self.seen.append(path)
        vec = np.random.default_rng(zlib.crc32(str(path).encode())).normal(size=768)
        return (vec / np.linalg.norm(vec)).astype(np.float16).tobytes()


class ColabArchiveTests(unittest.TestCase):
    """Архив для Colab: оценённые первыми, посчитанное не повторяется."""

    def pack(self, db, out):
        with silence():
            code = subprocess.run([sys.executable, str(APP_FILE.parent / "tools" / "make_thumbs.py"),
                                   "--db", str(db), "--out", str(out)], capture_output=True, text=True)
        self.assertEqual(code.returncode, 0, code.stderr)
        if not out.exists():
            return []
        with zipfile.ZipFile(out) as z:
            return [Path(n).stem for n in z.namelist()]

    def test_rated_first_known_skipped_and_broken_archive_rebuilt(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            store, out = APP.Store(tmp / "c.db"), tmp / "t.zip"
            hashes = [f"{n:016x}" for n in range(1, 5)]
            for n, h in enumerate(hashes):
                make_photo(tmp / f"{h}.jpg", n / 4, n + 1)
            with store.db:
                for h in hashes[:3]:
                    store.db.execute("INSERT INTO photos VALUES(?,?,?,?,?,?,?,?,?)",
                                     (str(tmp / f"{h}.jpg"), 1, 1, APP.FEATURE_VERSION, b"", h, 9, 9, None))
                store.db.execute("INSERT INTO ratings VALUES('k',?,?,9,?,1,1,NULL,'import',?)",
                                 (hashes[3], str(tmp / f"{hashes[3]}.jpg"), b"", APP.FEATURE_VERSION))
            vector = lambda h: store.db.execute("INSERT INTO photo_vectors VALUES(?,?,?)",
                                                (h, b"12", "ViT-L-14/laion2b_s32b_b82k"))
            with store.db:
                vector(hashes[0])
            self.assertEqual(self.pack(tmp / "c.db", out),
                             [hashes[3], hashes[1], hashes[2]])
            self.assertEqual([p.name for p in tmp.glob("*.part")], [])
            cut, npz = tmp / "cut.zip", tmp / "v.npz"         # на Диск попал недогруженный архив
            whole = out.read_bytes()
            with zipfile.ZipFile(out) as z:
                cut.write_bytes(whole[:z.infolist()[2].header_offset + 200])
            code = subprocess.run([sys.executable, str(APP_FILE.parent / "tools" / "embed_photos.py"), str(cut),
                                   "-o", str(npz), "--model", "dummy"], capture_output=True, text=True)
            self.assertEqual(code.returncode, 0, code.stderr)
            import numpy as np
            with np.load(npz) as made:
                self.assertEqual(sorted(made["hashes"]), sorted([hashes[3], hashes[1]]))
            out.write_bytes(out.read_bytes()[:50])            # Android убил процесс посреди записи
            self.assertEqual(len(self.pack(tmp / "c.db", out)), 3)
            with store.db:
                for h in hashes[1:]:
                    vector(h)
            self.assertEqual(self.pack(tmp / "c.db", out), [])   # всё посчитано: архив не нужен
            store.db.close()


class BigModelTests(unittest.TestCase):
    """Сильная нейросеть: сжатие при скачивании, докачка, проверка файла, порядок фото."""

    def setUp(self):
        PhoneVectorTests.reset()
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = Path(self.tmp.name)
        self.big = APP._big_module()

    def tearDown(self):
        self.tmp.cleanup()
        PhoneVectorTests.reset()

    def fixture(self):
        """Маленький «исходный файл» с двумя матрицами (одна повёрнутая) и рецепт к нему."""
        import hashlib, json, struct
        import numpy as np
        rng = np.random.default_rng(3)
        one, two = rng.normal(size=(6, 4)).astype("<f4"), rng.normal(size=(5, 3)).astype("<f4")
        source = b"head" + one.tobytes() + b"mid" + two.tobytes() + b"same-bytes" + b"tail"
        scales = [np.abs(m).max(0).astype("<f4") / 127 for m in (one, two.T)]
        packed = [np.clip(np.rint(m / k), -128, 127).astype(np.int8).tobytes() for m, k in zip((one, two.T), scales)]
        out = b"AA" + scales[0].tobytes() + packed[0] + b"BB" + scales[1].tobytes() + packed[1] + b"same-bytes" + b"Z"
        at = lambda blob: out.index(blob)
        parts = [[4, one.nbytes, at(packed[0]), at(scales[0].tobytes()), 4, 6, 0],
                 [4 + one.nbytes + 3, two.nbytes, at(packed[1]), at(scales[1].tobytes()), 5, 3, 1],
                 [source.index(b"same-bytes"), 10, at(b"same-bytes")]]
        filler, pos = b"", 0
        for part in sorted(parts, key=lambda p: p[2]):
            filler += out[pos:part[2]]
            pos = part[2] + self.big.part_bytes(part)
        head = json.dumps({"source_size": len(source), "size": len(out), "parts": parts,
                           "sha256": hashlib.sha256(out).hexdigest()}).encode()
        recipe = self.dir / "recipe.bin"
        recipe.write_bytes(struct.pack("<I", len(head)) + head + zlib.compress(filler + out[pos:]))
        (self.dir / "source.onnx").write_bytes(source)
        return out, recipe

    def install(self, recipe, **kw):
        return self.big.install(self.dir / "m" / "v.onnx", source=str(self.dir / "source.onnx"), recipe=recipe,
                                say=lambda _s: None, pause=0, **kw)

    def test_streamed_file_is_exact(self):
        out, recipe = self.fixture()
        self.assertEqual(self.install(recipe).read_bytes(), out)

    def test_broken_connection_resumes(self):
        out, recipe = self.fixture()
        real, calls = self.big.read_exact, []

        def flaky(stream, count):
            calls.append(count)
            if len(calls) == 3:
                raise OSError("обрыв")
            return real(stream, count)
        with mock.patch.object(self.big, "read_exact", flaky):
            self.assertEqual(self.install(recipe).read_bytes(), out)

    def test_fastest_setting_is_measured_once_and_must_keep_the_vector(self):
        import numpy as np
        path, built = self.dir / "v.onnx", []
        path.write_bytes(b"x")

        class Session:
            def __init__(self, _path, sess_options, providers):
                self.threads, self.providers = sess_options.intra_op_num_threads, providers
                built.append((self.threads, providers))

            def get_inputs(self):
                return [SimpleNamespace(name="x")]

            def run(self, _names, _x):
                broken = self.threads == 8             # самая быстрая, но портит вектор
                time.sleep(0.001 if broken else {4: 0.02, 6: 0.01}.get(self.threads, 0.04))
                return [np.array([0.0, 1.0] if broken else [1.0, 0.0])]
        ort = SimpleNamespace(SessionOptions=SimpleNamespace, InferenceSession=Session, __version__="1")
        with mock.patch.dict(sys.modules, {"onnxruntime": ort}), mock.patch.object(os, "cpu_count", lambda: 8), \
                mock.patch.dict(os.environ, {"NEIRO_VISION_THREADS": ""}):
            pick = lambda: self.big.fastest_session(path, (1, 3, 8, 8), say=lambda _s: None).threads
            self.assertEqual(pick(), 6)
            built.clear()
            self.assertEqual((pick(), len(built)), (6, 1))        # второй раз не измеряет

    def test_several_photos_at_once_only_when_it_is_faster(self):
        import numpy as np
        for crowd_helps, wanted in ((True, (1, 6)), (False, (4, 1))):
            path, built, busy = self.dir / f"c{crowd_helps}.onnx", [], []
            path.write_bytes(b"x")

            class Session:
                def __init__(self, _path, sess_options, providers):
                    self.threads = sess_options.intra_op_num_threads
                    built.append(self.threads)

                def get_inputs(self):
                    return [SimpleNamespace(name="x")]

                def run(self, _names, _x):
                    busy.append(1)
                    time.sleep({4: 0.03}.get(self.threads, 0.06) * (1 if crowd_helps else len(busy)))
                    busy.pop()
                    return [np.array([1.0, 0.0])]
            ort = SimpleNamespace(SessionOptions=SimpleNamespace, InferenceSession=Session, __version__="1")
            with mock.patch.dict(sys.modules, {"onnxruntime": ort}), mock.patch.object(os, "cpu_count", lambda: 8), \
                    mock.patch.dict(os.environ, {"NEIRO_VISION_THREADS": ""}):
                pick = lambda: self.big.crowd_session(path, (1, 3, 8, 8), say=lambda _s: None)
                session, crowd = pick()
                self.assertEqual((session.threads, crowd), wanted)
                built.clear()
                session, crowd = pick()                      # второй раз не измеряет
                self.assertEqual((session.threads, crowd), wanted)
                self.assertLessEqual(len(built), 2)
                with mock.patch.dict(os.environ, {"NEIRO_VISION_THREADS": "2"}):     # щадящий режим
                    self.assertEqual(pick()[1], 1)

    def test_crowd_keeps_order_and_errors(self):
        now, most = [], []

        def infer(x):
            now.append(x)
            most.append(len(now))
            time.sleep(0.01 * (6 - x))
            now.remove(x)
            return x * 10

        def load(path):
            if path == 3:
                raise OSError("битый")
            return path
        got = list(self.big.encode_ahead(SimpleNamespace(load=load, infer=infer, crowd=3), list(range(6))))
        self.assertEqual([i for i, _v in got], list(range(6)))
        self.assertIsInstance(got[3][1], OSError)
        self.assertEqual([v for i, v in got if i != 3], [0, 10, 20, 40, 50])
        self.assertEqual(max(most), 3)

    def test_reading_ahead_keeps_order_errors_and_stops_in_time(self):
        def load(path):
            time.sleep(0.02 if path % 2 else 0)
            if path == 3:
                raise OSError("битый")
            return path
        engine = SimpleNamespace(load=load, infer=lambda x: x * 10)
        got = list(self.big.encode_ahead(engine, list(range(6))))
        self.assertEqual([i for i, _v in got], list(range(6)))
        self.assertIsInstance(got[3][1], OSError)
        self.assertEqual([v for i, v in got if i != 3], [0, 10, 20, 40, 50])
        left = iter([True, True, False])
        self.assertEqual(len(list(self.big.encode_ahead(engine, list(range(6)), lambda: next(left)))), 2)

    def test_wrong_file_is_rejected(self):
        _out, recipe = self.fixture()
        source = self.dir / "source.onnx"
        data = bytearray(source.read_bytes())
        data[data.index(b"same-bytes")] ^= 1
        source.write_bytes(bytes(data))
        with self.assertRaises(OSError):
            self.install(recipe)
        self.assertEqual([p.name for p in (self.dir / "m").iterdir()], [])

    def test_shipped_recipe_is_consistent(self):
        head, filler = self.big.load_recipe()
        covered = sum(self.big.part_bytes(p) for p in head["parts"])
        self.assertEqual(covered + len(filler), head["size"])
        self.assertEqual([p[0] for p in head["parts"]], sorted(p[0] for p in head["parts"]))

    def app_with_model(self):
        root = self.dir / "JuicyVault"
        make_gallery(root)
        app = make_app(self.dir, root)
        self.addCleanup(app.store.db.close)
        scan_quietly(app)
        train_on_gallery(app, 14)
        with silence():
            APP.run_job(app, SimpleNamespace(act="scores", folder=None, label=None, scope=None, count=None,
                                             threshold=0))
        return app

    def test_all_rated_and_best_new_are_seen_once(self):
        app = self.app_with_model()
        rated, top = APP.big_vector_targets(app.store)
        self.assertTrue(rated and top)
        self.assertFalse(set(rated) & set(top))
        with mock.patch.multiple(APP, VEC_RATED=3, VEC_RECENT=2):
            few = APP.big_vector_targets(app.store)[0]
        newest = {r[0] for r in app.store.db.execute("SELECT dhash FROM ratings ORDER BY ts DESC LIMIT 2")}
        self.assertTrue(newest <= set(few) < set(rated))
        engine = FakeBig()
        with silence():
            made, left_rated, left_top = APP.big_vector_index(app, engine)
        self.assertEqual((made, left_rated, left_top), (len(rated) + len(top), 0, 0))
        with silence():
            self.assertEqual(APP.big_vector_index(app, engine)[0], 0)
        self.assertEqual(len(engine.seen), made)

    def test_other_network_vectors_are_not_deleted(self):
        app = self.app_with_model()
        with app.store.db:
            app.store.db.execute("INSERT INTO photo_vectors VALUES('00ff',?,'ViT-B-32/x')", (b"12",))
        with self.assertRaises(RuntimeError):
            APP.big_vector_index(app, FakeBig())
        self.assertEqual(app.store.db.execute("SELECT COUNT(*) FROM photo_vectors").fetchone()[0], 1)


class ReportNumbersTests(unittest.TestCase):
    """Отчёт: честное «да/нет» и кто на самом деле решает."""

    def test_yes_no_does_not_depend_on_the_scale(self):
        rng = random.Random(3)
        y = [9.0 if rng.random() < 0.6 else 1.0 for _ in range(3000)]
        raw = [rng.gauss(1.35 if t > 5 else 0, 1) for t in y]
        rates = [APP.yes_no_rate([shift + zoom * v for v in raw], y) for shift, zoom in ((5, 1), (3, 1), (5.4, 0.2))]
        self.assertLess(max(rates) - min(rates), 1e-9)
        self.assertGreater(rates[0], 0.72)
        self.assertEqual(APP.yes_no_rate([3.0] * 10, [9.0] * 7 + [1.0] * 3), 0.7)

    def test_big_networks_are_shown_among_deciders(self):
        base = {"blend": [0.1, 0.0, 0.0, 0.9]}
        self.assertEqual([r[:2] for r in APP.deciders(base)], [("цвет", 10), ("деревья", 90)])
        both = {**base, "emb": {"share": 0.7, "both": {"w": 0.5, "share": 0.8}}, "emb2": {"share": 0.6}}
        self.assertEqual([r[:2] for r in APP.deciders(both)],
                         [("сильная", 40), ("на телефоне", 40), ("цвет", 2), ("деревья", 18)])
        self.assertEqual(APP.deciders({**base, "emb2": {"share": 0.6}})[0][:2], ("на телефоне", 60))


class RankingDropTests(unittest.TestCase):
    """Число ранжирования: точный счёт и объяснение, почему оно упало."""

    def test_pair_rate_matches_definition(self):
        rng = random.Random(4)
        scores = [round(rng.random() * 9) for _ in range(300)]
        y = [9.0 if rng.random() < s / 12 else 1.0 for s in scores]
        good = [s for s, t in zip(scores, y) if t > 5]
        bad = [s for s, t in zip(scores, y) if t < 5]
        slow = sum((g > b) + 0.5 * (g == b) for g in good for b in bad) / len(good) / len(bad)
        self.assertAlmostEqual(APP.pair_rate(scores, y), slow, places=9)
        self.assertIsNone(APP.pair_rate([1, 2], [9.0, 9.0]))

    def check(self, old_quality):
        rng = random.Random(5)
        with tempfile.TemporaryDirectory() as tmp:
            store = APP.Store(Path(tmp) / "c.db")
            samples, y, final = [], [], []
            with store.db:
                for i in range(600):
                    fresh, like = i >= 400, i % 2 == 0
                    good = old_quality if not fresh else 0.5
                    final.append((8 if like else 2) if rng.random() < 2 * good - 1 else rng.random() * 10)
                    y.append(9.0 if like else 1.0)
                    samples.append(([], y[-1], 1.0, i + 1))
                    store.db.execute("INSERT INTO ratings VALUES(?,?,?,?,?,?,?,?,?,?)",
                                     (f"k{i}", f"{i + 1:016x}", "", y[-1], b"", 1, 200 if fresh else 50, None,
                                      "manual", APP.FEATURE_VERSION))
            store.put("train_history", [{"ts": 100, "n": 400, "acc": .8, "pairs": .87, "quick": False}])
            pairs = APP.pair_rate(final, y)
            got = APP.train_check(store, samples, final, y, pairs)
            store.db.close()
        return " ".join(APP.check_lines({"pairs": pairs, "check": got}))

    def test_harder_new_ratings_are_named(self):
        text = self.check(0.93)
        self.assertIn("лучшее было 87%", text)
        self.assertIn("модель не стала хуже", text)
        self.assertIn("ещё не видела 600 из 600", text)

    def test_real_loss_is_not_hidden(self):
        self.assertIn("тоже стало хуже", self.check(0.7))


class SiteBrowserTests(unittest.TestCase):
    """Сайт внутри панели: порядок как на сайте, ❤ качает полный размер."""

    def setUp(self):
        import http.server, io, threading
        PhoneVectorTests.reset()
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name) / "JuicyVault"
        make_gallery(self.root)
        self.app = make_app(Path(self.tmp.name), self.root)
        scan_quietly(self.app)

        def jpeg(seed, side):
            rng = random.Random(seed)
            small = Image.new("RGB", (9, 9))
            small.putdata([tuple(rng.randrange(256) for _ in range(3)) for _ in range(81)])
            buf = io.BytesIO()
            noise = Image.effect_noise((side, side), 40).convert("RGB")
            Image.blend(small.resize((side, side)), noise, 0.25).save(buf, "JPEG", quality=85)
            return buf.getvalue()
        page = "<html><head></head><body>%s</body></html>"
        thumb = '<a href="/gallery/%s/"><img src="/t/%s.jpg" alt="set %s"></a>'
        files = {
            "/tags/beach/": page % ('<a href="/"><img src="/logo.png"></a>' + "".join(thumb % (n, n, n) for n in "cab")
                                    + '<a href="/one/7/"><img src="/t/7.jpg"></a>'
                                    + '<a href="http://ads.example/x"><img src="/t/ad1.jpg"></a>'
                                    + '<a href="/tags/beach/2/">2</a><a href="/tags/sun/">sun</a>'),
            "/gallery/c/": page % ("".join(f'<a href="/f/{n}.jpg"><img src="/t/{n}.jpg"></a>' for n in (1, 2, 3))
                                   + thumb % ("a", "a", "a")),
            "/one/7/": page % '<img src="/f/7.jpg">', "/private/x/": page % "no",
            "/robots.txt": "User-agent: *\nDisallow: /private/"}
        self.hits, self.files = [], files

        class Handler(http.server.BaseHTTPRequestHandler):
            def do_GET(handler):
                self.hits.append(handler.path)
                body, kind = files.get(handler.path), "text/html"
                if body is None and handler.path.endswith(".jpg"):
                    body = jpeg(handler.path[3:], 700 if handler.path.startswith("/f/") else 120)
                    kind = "image/jpeg"
                if body is None:
                    return handler.send_error(404)
                handler.send_response(200)
                handler.send_header("Content-Type", kind)
                handler.end_headers()
                handler.wfile.write(body if isinstance(body, bytes) else body.encode())

            def log_message(self, *a):
                pass
        self.server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        threading.Thread(target=self.server.serve_forever, daemon=True).start()
        self.home = f"http://127.0.0.1:{self.server.server_port}"
        args = SimpleNamespace(db=str(self.app.db_path), threshold=7.0, workers=2, liked_from=None, port=0)
        self.panel = APP.Panel(self.app, args)
        self.panel.autotrain = lambda: None
        with mock.patch.dict(os.environ, {"NEIRO_TEST_LOCAL": "1"}):
            self.site = APP.SiteBrowser(self.panel, threading.Lock())
        self.site.fetcher.delay = self.site.look.delay = 0

    def tearDown(self):
        self.server.shutdown()
        self.server.server_close()
        self.app.store.db.close()
        self.tmp.cleanup()
        PhoneVectorTests.reset()

    def wait(self, number):
        for _ in range(200):
            state = self.site.states({"ids": [number]})["states"][number]
            if state[0] != "wait":
                return state
            time.sleep(0.05)
        self.fail("скачивание зависло")

    def test_page_keeps_site_order_without_ads(self):
        got = self.site.show({"url": self.home + "/tags/beach/"})
        self.assertEqual([i["text"] for i in got["items"]], ["set c", "set a", "set b", ""])
        self.assertEqual({i["kind"] for i in got["items"]}, {"page"})
        self.assertEqual(got["next"], self.home + "/tags/beach/2/")
        self.assertEqual([t["name"] for t in got["tags"]], ["sun"])

    def test_open_gallery_like_one_and_undo(self):
        first = self.site.show({"url": self.home + "/tags/beach/"})["items"][0]
        inside = self.site.show({"id": first["id"]})["items"]
        self.assertEqual([i["kind"] for i in inside], ["photo"] * 3 + ["page"])
        one = inside[1]["id"]
        self.site.like({"id": one})
        self.assertEqual(self.wait(one)[0], "ok")
        self.assertIn("/f/2.jpg", self.hits)
        self.assertNotIn("/f/1.jpg", self.hits)
        rows = self.app.store.db.execute("SELECT path,score,origin FROM ratings").fetchall()
        self.assertEqual([r[1:] for r in rows], [(9.0, "manual")])
        self.assertTrue(Path(rows[0][0]).is_file())
        self.assertEqual(len(list(self.app.best_dir.rglob("*.jpg"))), 1)
        scan_quietly(self.app)                    # обычный скан не должен завести файл второй раз
        self.assertEqual(self.app.store.db.execute(
            "SELECT COUNT(*) FROM photos WHERE path=?", (rows[0][0],)).fetchone()[0], 1)
        self.site.like({"id": one})
        self.assertEqual(self.app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0], 0)
        self.assertEqual(len(list(self.app.best_dir.rglob("*.jpg"))), 0)

    def test_like_on_cover_takes_only_that_gallery(self):
        items = self.site.show({"url": self.home + "/tags/beach/"})["items"]
        self.site.like({"id": items[0]["id"]})
        self.site.like({"id": items[3]["id"]})
        self.assertEqual(self.wait(items[0]["id"])[0], "ok")
        self.assertEqual(self.wait(items[3]["id"])[0], "ok")
        self.assertEqual(sorted(h for h in self.hits if h.startswith("/f/")), ["/f/%d.jpg" % n for n in (1, 2, 3, 7)])
        self.assertEqual(sorted(self.app.store.db.execute("SELECT score,origin FROM ratings").fetchall()),
                         [(8.0, "import")] * 3 + [(9.0, "manual")])

    def reopen(self):
        """Панель перезапустили: новый просмотр сайта ничего не помнит, кроме журналов и базы."""
        with mock.patch.dict(os.environ, {"NEIRO_TEST_LOCAL": "1"}):
            self.site = APP.SiteBrowser(self.panel, threading.Lock())
        self.site.fetcher.delay = self.site.look.delay = 0

    def test_silent_site_answers_fast_and_journals_do_not_hold_the_page(self):
        import socket
        quiet = socket.socket()
        quiet.bind(("127.0.0.1", 0))
        quiet.listen(5)                                           # соединение принимает, но молчит
        self.addCleanup(quiet.close)
        self.site.look.timeout = 0.4
        began = time.time()
        page = self.site.show({"url": f"http://127.0.0.1:{quiet.getsockname()[1]}/"})
        self.assertLess(time.time() - began, 2)                   # один раз подождали, второй раз на самой странице не ждём
        self.assertIn("не ответил за", page["msg"])
        go, read = threading.Event(), self.site.read_history
        self.addCleanup(go.set)
        self.reopen()
        self.site.look.timeout = 5
        self.site.read_history = lambda: (go.wait(20), read.__func__(self.site))
        began = time.time()
        page = self.site.show({"url": self.home + "/tags/beach/"})
        self.assertLess(time.time() - began, 6)
        self.assertTrue(page["items"] and page["late"])
        ids = [x["id"] for x in page["items"]]
        self.assertTrue(self.site.states({"ids": ids, "marks": 1})["late"])
        go.set()
        self.site.reader.join(10)
        got = self.site.states({"ids": ids, "marks": 1})
        self.assertEqual(([x["id"] for x in got["marks"]], got["late"]), (ids, False))

    def test_saved_page_opens_without_the_network_and_is_refreshed_after(self):
        harvest, url = self.site.h, self.home + "/tags/beach/"
        found = "http://127.0.0.1:9/"                               # там никто не отвечает: страницу сохранил поиск сайтов
        harvest.keep_page(self.site.kept, found, self.files["/tags/beach/"])
        page = self.site.show({"url": found})
        self.assertEqual((len(page["items"]), page["stale"]), (4, False))
        self.assertEqual(self.hits, [])
        again = self.site.show({"url": found, "fresh": 1})          # обновить не вышло: на экране остаётся прежнее
        self.assertEqual(again["items"], [])
        self.assertIn("не открылась", again["msg"])
        first = self.site.show({"url": url})
        self.assertTrue((self.site.kept.parent / "viewing").exists())      # поиск сайтов уступает вам интернет
        self.files["/tags/beach/"] = self.files["/tags/beach/"].replace("/t/c.jpg", "/t/new.jpg")
        self.reopen()
        hits = len(self.hits)
        file = harvest._page_file(self.site.kept, url)
        os.utime(file, (time.time() - APP.PAGE_OLD - 5,) * 2)
        page = self.site.show({"url": url})
        self.assertEqual(([x["src"] for x in page["items"]], page["stale"], len(self.hits)), ([x["src"] for x in first["items"]], True, hits))
        fresh = self.site.show({"url": url, "fresh": 1})
        self.assertTrue(fresh["items"][0]["src"].endswith("/t/new.jpg"))
        self.assertFalse(fresh["stale"])
        self.reopen()
        os.utime(file, (time.time() - APP.PAGE_KEEP - 5,) * 2)
        self.assertFalse(self.site.show({"url": url})["stale"])     # слишком старая: сначала спросили сайт
        self.files["/v/"] = "".join(f'<a href="/videos/{n}/"><img src="/t/{n}.jpg"></a>' for n in range(6))
        self.assertIn("только видео", self.site.show({"url": self.home + "/v/"})["msg"])
        for n in range(5):
            harvest.keep_page(self.site.kept, f"http://a/{n}", "x")
        harvest.prune_pages(self.site.kept, 3)
        self.assertEqual(len(list(self.site.kept.iterdir())), 3)

    def test_downloaded_photos_are_marked_after_restart(self):
        url = self.home + "/tags/beach/"
        first = self.site.show({"url": url})["items"][0]
        one = self.site.show({"id": first["id"]})["items"][1]["id"]
        self.site.like({"id": one})
        self.assertEqual(self.wait(one)[0], "ok")
        self.reopen()
        items = self.site.show({"url": url})["items"]
        self.assertEqual([(i["state"], i["got"]) for i in items], [("ok", 1), ("", 0), ("", 0), ("", 0)])
        inside = self.site.show({"id": items[0]["id"]})["items"]
        self.assertEqual([i["state"] for i in inside], ["", "ok", "", ""])
        self.site.like({"id": inside[1]["id"]})
        self.assertIn("Уже скачано", self.wait(inside[1]["id"])[1])
        self.assertEqual(self.hits.count("/f/2.jpg"), 1)

    def test_refused_photo_is_downloaded_when_you_like_it(self):
        db, folder = self.app.store.db, Path(self.app.db_path).parent / "refused"
        folder.mkdir()
        rows = [("p.jpg", "/f/2.jpg", "photo", "wow", 10.0), ("v.jpg", "/one/7/", "frame", "like", 9.0)]
        (folder / "list.jsonl").write_text("".join(json.dumps(
            {"f": name, "url": self.home + url, "page": self.home + "/gallery/c/", "score": 3.0, "kind": kind}) + "\n"
            for name, url, kind, *_ in rows), encoding="utf-8")
        for name, *_ in rows:
            make_photo(folder / name, 0.5, 5)
        self.panel.low_queue = []
        for name, url, kind, answer, score in rows:
            item = next(r for r in self.panel.refused_rows() if r["f"] == name)
            number = self.panel.recent_add({"path": item["path"], "score": 3.0, "refused": item, "dhash": None})["id"]
            got = self.site.low({"id": number, "answer": answer})
            self.assertEqual(got["state"], "wait")
            self.assertEqual(self.wait(got["tile"])[0], "ok")
            self.assertEqual(db.execute("SELECT score,origin FROM ratings ORDER BY ts DESC,score LIMIT 1").fetchone()[1], "manual")
            self.assertIn((score,), db.execute("SELECT score FROM ratings").fetchall())
        self.assertEqual(sorted(h for h in self.hits if h.startswith("/f/")), ["/f/2.jpg", "/f/7.jpg"])
        self.assertEqual(self.panel.refused_rows(), [])          # разобрано: второй раз не показываем
        self.assertEqual(self.site.low({"id": 10**9})["state"], "")

    def test_cancelled_photo_can_be_liked_again(self):
        first = self.site.show({"url": self.home + "/tags/beach/"})["items"][0]
        one = self.site.show({"id": first["id"]})["items"][0]["id"]
        for expected in (1, 0, 1):
            self.site.like({"id": one})
            self.wait(one)
            self.assertEqual(self.app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0], expected)
        self.assertEqual(self.hits.count("/f/1.jpg"), 1)                 # второй раз файл берётся с телефона

    def test_scrolling_finds_pages_without_a_next_link(self):
        thumb = '<a href="/gallery/g%d/"><img src="/t/%d.jpg"></a>'
        for number, names in ((1, range(10, 20)), (2, range(20, 30))):
            self.files["/tags/long/" if number == 1 else "/tags/long/?page=2"] = "<html><body>" + "".join(
                thumb % (n, n) for n in names) + "</body></html>"
        self.files["/tags/long/?page=3"] = self.files["/tags/long/"]      # дальше сайт повторяет первую страницу
        url = self.home + "/tags/long/"
        self.assertEqual(len(self.site.show({"url": url})["items"]), 10)
        second = self.site.more({"url": url})
        self.assertEqual((second["url"], len(second["items"])), (url + "?page=2", 10))
        self.assertEqual(self.site.more({"url": second["url"]})["items"], [])

    def grid(self, names, extra=""):
        """Страница тега, где превью ведут прямо на фото."""
        return "<html><body>" + "".join(f'<a href="/f/{n}.jpg"><img src="/t/{n}.jpg"></a>' for n in names) + extra + "</body></html>"

    def scroll(self, url):
        counts, page = [len(self.site.show({"url": url})["items"])], {"url": url}
        while len(counts) < 9:
            page = self.site.more({"url": page["url"]})
            if not page.get("url"):
                return counts, page["msg"]
            counts.append(len(page["items"]))
        return counts, ""

    def test_scrolling_works_on_different_kinds_of_sites(self):
        url = self.home + "/tags/a/"
        self.files["/tags/a/"] = self.grid(range(0, 8))                       # прямые ссылки на фото, ?p=2
        self.files["/tags/a/?p=2"] = self.grid(range(8, 16))
        self.files["/tags/a/?p=3"] = self.grid(range(14, 22))                 # два фото повторяются
        self.assertEqual(self.scroll(url)[0], [8, 8, 6])
        self.assertEqual(list(self.site.habits.values()), [3])
        self.files["/tags/b/"] = self.grid(range(0, 8), '<a rel="next" href="/tags/b/?sort=new">Next</a>')
        self.files["/tags/b/?sort=new"] = self.grid(range(0, 8))              # «дальше» ведёт на то же самое
        self.files["/tags/b/page/2/"] = self.grid(range(8, 16))
        self.assertEqual(self.scroll(self.home + "/tags/b/")[0], [8, 8])
        hidden = '<div data-more="/tags/c/ajax/?page=2"></div>'               # адрес спрятан в кнопке «ещё»
        self.files["/tags/c/"] = self.grid(range(0, 8), hidden)
        self.files["/tags/c/ajax/?page=2"] = self.grid(range(8, 12))
        self.assertEqual(self.scroll(self.home + "/tags/c/")[0][:2], [8, 4])
        self.files["/tags/d/"] = self.grid(range(0, 8))                       # адрес «начиная с»
        self.files["/tags/d/?start=8"] = self.grid(range(8, 16))
        self.files["/tags/d/?start=16"] = self.grid(range(16, 24))
        self.assertEqual(self.scroll(self.home + "/tags/d/")[0], [8, 8, 8])
        self.files["/tags/e/"] = self.grid(range(0, 8))
        counts, why = self.scroll(self.home + "/tags/e/")
        self.assertEqual(counts, [8])
        self.assertIn("Дальше фото не нашлось", why)

    def test_favourite_tag_opens_with_one_tap(self):
        url = self.home + "/tags/beach/"
        page = self.site.show({"url": url})
        self.assertEqual(page["here"], "beach")
        self.assertEqual(self.panel.fav_tags()["tags"], [])
        self.assertEqual(self.panel.tag_fav({"name": "beach", "url": url})["tags"],
                         [{"name": "beach", "mine": True, "url": url, "rate": None}])
        self.assertEqual(self.panel.tag_fav({"name": "beach", "url": url})["tags"], [])

    def test_like_inside_gallery_counts_for_its_tag(self):
        first = self.site.show({"url": self.home + "/tags/beach/"})["items"][0]
        one = self.site.show({"id": first["id"]})["items"][0]["id"]
        self.site.like({"id": one})
        self.assertEqual(self.wait(one)[0], "ok")
        self.assertEqual([r[0] for r in self.app.store.db.execute("SELECT tag FROM photo_tags")], ["beach"])

    def test_robots_and_bad_links_are_explained(self):
        self.assertIn("robots", self.site.show({"url": self.home + "/private/x/"})["msg"])
        self.assertNotIn("/private/x/", self.hits)
        self.assertIn("не открылась", self.site.show({"url": self.home + "/nope/"})["msg"])
        self.assertIn("Вставьте", self.site.show({"url": ""})["msg"])


class GradientTreesTests(unittest.TestCase):
    """Деревья-бустинг как четвёртый участник ансамбля: помогают на сочетаниях признаков, не ломают обучение."""

    @staticmethod
    def synthetic(count, rule, seed=1):
        rnd = random.Random(seed)
        width = len(APP.NAMES)
        samples = []
        for _ in range(count):
            feats = [rnd.random() for _ in range(width)]
            samples.append((feats, 9.0 if rule(feats) else 1.0, 1.0, rnd.getrandbits(64)))
        return samples

    def test_trees_learn_a_feature_combination_that_a_straight_line_cannot(self):
        samples = self.synthetic(900, lambda f: (f[0] > 0.5) != (f[1] > 0.5))        # «или-или»
        model = APP.train(None, quick=False, verbose=False, samples=samples, save=False)
        self.assertIsNotNone(model.gb)
        self.assertEqual(len(model.d["blend"]), 4)
        self.assertGreater(model.d["blend"][3], 0.5)                      # решают в основном деревья
        yes = model.predict([0.9, 0.1] + [0.5] * (len(APP.NAMES) - 2))[0]
        no = model.predict([0.9, 0.9] + [0.5] * (len(APP.NAMES) - 2))[0]
        self.assertGreater(yes, no + 3)

    def test_model_with_trees_survives_saving_to_the_database(self):
        samples = self.synthetic(400, lambda f: (f[0] > 0.5) != (f[1] > 0.5))
        with tempfile.TemporaryDirectory() as tmp:
            store = APP.Store(Path(tmp) / "m.db")
            try:
                model = APP.train(store, verbose=False, samples=samples)
                again = APP.load_model(store)
                probe = [0.9, 0.1] + [0.5] * (len(APP.NAMES) - 2)
                self.assertAlmostEqual(model.predict(probe)[0], again.predict(probe)[0], places=3)
            finally:
                store.db.close()

    def test_training_works_without_numpy_and_without_trees(self):
        samples = self.synthetic(300, lambda f: f[0] > 0.5)
        with mock.patch.object(APP.GBoost, "fit", side_effect=ImportError("no numpy")):
            model = APP.train(None, verbose=False, samples=samples, save=False)
        self.assertIsNone(model.gb)
        self.assertEqual(len(model.d["blend"]), 3)
        self.assertNotIn("gb", model.d)
        self.assertGreater(model.predict([0.9] + [0.5] * (len(APP.NAMES) - 1))[0],
                           model.predict([0.1] + [0.5] * (len(APP.NAMES) - 1))[0])

    def test_old_saved_model_without_trees_still_predicts(self):
        samples = self.synthetic(300, lambda f: f[0] > 0.5)
        with mock.patch.object(APP.GBoost, "fit", side_effect=ImportError):
            old = APP.train(None, verbose=False, samples=samples, save=False)
        restored = APP.Model(json.loads(json.dumps(old.d)))
        probe = [0.9] + [0.5] * (len(APP.NAMES) - 1)
        self.assertAlmostEqual(old.predict(probe)[0], restored.predict(probe)[0], places=6)

    def test_similarity_memory_is_saved_and_used_by_trees(self):
        rnd = random.Random(5)
        n = len(APP.NAMES)
        feats, y, wt = [], [], []
        for _ in range(300):
            like = rnd.random() < 0.5
            feats.append([rnd.gauss(1.0 if like else -1.0, 1.0) if j < 3 else rnd.gauss(0, 1) for j in range(n)])
            y.append(9.0 if like else 1.0)
            wt.append(1.0)
        model = APP.gb_fit(feats, y, wt, list(range(300)), 60)
        self.assertIsNotNone(model)
        self.assertEqual(len(model.ref["like"][0]), n)
        self.assertLessEqual(len(model.ref["like"]), APP.SIM_REF_CAP)
        restored = APP.GBoost.from_state(json.loads(json.dumps(model.state())))
        rows = feats[:20]
        a = APP.gb_logits(model, rows)
        b = APP.gb_logits(restored, rows)
        self.assertTrue(all(abs(x - z) < 1e-3 for x, z in zip(a, b)))
        liked = [v for v, lab in zip(APP.gb_logits(model, feats), y) if lab > 5]
        disliked = [v for v, lab in zip(APP.gb_logits(model, feats), y) if lab < 5]
        self.assertGreater(sum(liked) / len(liked), sum(disliked) / len(disliked))

    @unittest.skipIf(_np is None, "нужен numpy")
    def test_fast_maths_repeats_the_plain_python_answers(self):
        samples = self.synthetic(260, lambda f: f[0] + 0.5 * f[1] > 0.8)
        y, wt, folds = [s[1] for s in samples], [1.0 + (i % 3) for i in range(260)], [i % 5 for i in range(260)]
        table = _np.asarray([[v - 0.5 for v in s[0]] for s in samples])
        rows = table.tolist()
        lams = (10.0, 30.0, 100.0)
        fast, slow = (f(z, y, wt, folds, [0, 1, 2, 3, 4], lams) for f, z in ((APP.ridge_table, table), (APP.ridge_plain, rows)))
        self.assertEqual(fast[0], slow[0])
        self.assertLess(max(abs(a - b) for a, b in zip(fast[1], slow[1])), 1e-6)
        self.assertLess(max(abs(a - b) for a, b in zip([*fast[2], fast[3]], [*slow[2], slow[3]])), 1e-6)
        rel = APP.relevance(rows, y, wt)
        self.assertLess(max(abs(a - b) for a, b in zip(APP.relevance(table, y, wt), rel)), 1e-9)
        memory = [(r, t, w) for r, t, w in zip(rows[:100], y, wt)]
        near = APP.knn_many(table[100:150], tuple(_np.asarray(c) for c in zip(*memory)))
        self.assertLess(max(abs(a - APP.knn_predict(r, memory)) for a, r in zip(near, rows[100:150])), 1e-9)
        net = APP.Net(len(rows[0]), seed=3)
        self.assertLess(max(abs(a - net.predict(r)) for a, r in zip(net.many(table[:20]), rows)), 1e-9)

    def test_work_on_several_cores_survives_a_killed_helper(self):
        here = os.getpid()

        def job(n):
            if n == 1 and os.getpid() != here:
                os.kill(os.getpid(), 9)                       # система остановила помощника на полпути
            return n * n, os.getpid()
        with mock.patch.object(os, "sched_getaffinity", return_value=set(range(8)), create=True):
            self.addCleanup(APP.HELPERS.update, off=False)
            got = APP.spread([lambda n=n: job(n) for n in range(7)])
        self.assertEqual([value for value, _pid in got], [n * n for n in range(7)])
        self.assertGreater(len({pid for _value, pid in got}), 1)      # остальное посчитали помощники
        self.assertEqual(APP.spread([lambda: 5], True), [5])
        self.assertTrue(APP.HELPERS["off"])                        # больше не рискуем
        with mock.patch.object(os, "fork", side_effect=AssertionError("помощники выключены")):
            self.assertEqual(APP.spread([lambda n=n: n for n in range(7)]), list(range(7)))

    @unittest.skipIf(_np is None, "нужен numpy")
    def test_number_of_threads_is_measured_once_and_only_before_numpy_starts(self):
        with tempfile.TemporaryDirectory() as tmp:
            store = APP.Store(Path(tmp) / "c.db")
            clean = {k: v for k, v in os.environ.items() if k not in APP.THREAD_VARS}
            without = {k: v for k, v in sys.modules.items() if k != "numpy"}
            speeds = {"1": "0.9", "2": "0.41", "3": "0.4", "4": "0.5"}

            def measure(_command, env=None, **_kw):
                return SimpleNamespace(stdout=speeds[env["OPENBLAS_NUM_THREADS"]])
            with mock.patch.dict(os.environ, clean, clear=True), mock.patch.object(APP, "free_cores", return_value=4), \
                    mock.patch.object(APP.subprocess, "run", side_effect=measure) as run:
                APP.tune_threads(store)                            # numpy уже загружен: поздно
                self.assertEqual(run.call_count, 0)
                with mock.patch.dict(sys.modules, without, clear=True):
                    APP.tune_threads(store)
                    self.assertEqual((run.call_count, os.environ["OPENBLAS_NUM_THREADS"]), (4, "2"))   # почти так же быстро и легче
                    for name in APP.THREAD_VARS:
                        del os.environ[name]
                    APP.tune_threads(store)
                    self.assertEqual((run.call_count, os.environ["OMP_NUM_THREADS"]), (4, "2"))
            store.db.close()

    def test_pure_noise_does_not_break_training_or_give_wild_scores(self):
        rnd = random.Random(7)
        samples = self.synthetic(500, lambda f: rnd.random() < 0.3)               # метки не связаны с признаками
        model = APP.train(None, verbose=False, samples=samples, save=False)
        for feats, _score, _w, _h in samples[:50]:
            score, doubt = model.predict(feats)
            self.assertTrue(0.0 <= score <= 10.0 and doubt >= 0.0)

    def test_calibration_turns_a_forecast_into_a_chance_of_liking(self):
        rnd = random.Random(3)
        final = [rnd.uniform(0, 10) for _ in range(2000)]
        y = [9.0 if rnd.random() < p / 12 else 1.0 for p in final]       # чем выше прогноз, тем чаще лайк
        table = APP.calibration_table(final, y)
        self.assertEqual(len(table), 9)
        self.assertGreater(APP.calib_rate(table, 9.8), APP.calib_rate(table, 5.0))
        self.assertGreater(APP.calib_rate(table, 5.0), APP.calib_rate(table, 0.1) - 0.001)
        self.assertAlmostEqual(APP.calib_rate(table, -5.0), table[-1][1])     # ниже всех порогов: общая доля
        self.assertIsNone(APP.calib_rate([], 5.0))

    def test_trained_model_stores_calibration_and_full_training_uses_bigger_trees(self):
        samples = self.synthetic(300, lambda f: f[0] > 0.5)
        model = APP.train(None, verbose=False, samples=samples, save=False)
        self.assertEqual(len(model.d["calib"]), 9)
        self.assertEqual(APP.GB_TREES, 400)
        if model.gb is not None:
            self.assertEqual(model.gb.depth, 5)

    def test_blend_grid_matches_the_old_three_way_search_and_adds_a_fourth(self):
        three = list(APP.blend_grid(3, False))
        self.assertEqual(len(three), 66)
        self.assertEqual(three[0], [0.0, 0.0, 1.0])
        self.assertTrue(all(abs(sum(b) - 1.0) < 1e-9 for b in APP.blend_grid(4, False)))
        self.assertEqual(len(list(APP.blend_grid(4, False))), 286)
        quick = list(APP.blend_grid(4, True))
        self.assertTrue(all(b[1] == 0.0 for b in quick))           # в быстром обучении сетей нет

    def test_tree_prediction_is_fast_enough_for_the_whole_gallery(self):
        samples = self.synthetic(400, lambda f: f[0] > 0.5)
        model = APP.train(None, verbose=False, samples=samples, save=False)
        if model.gb is None:
            self.skipTest("деревья не пригодились на этих данных")
        started = time.time()
        for _ in range(500):
            model.predict(samples[0][0])
        self.assertLess(time.time() - started, 5.0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
