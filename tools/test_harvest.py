#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Проверки сборщика фото NEIRO Harvest на локальном тестовом «сайте»."""
from __future__ import annotations

import http.server
import json
import os
import re
import time
import contextlib
import importlib.util
import functools
import io
import socket
import gzip
import random
import subprocess
import sys
import tempfile
import threading
import unittest
import urllib.parse
from pathlib import Path
from unittest import mock

from PIL import Image

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("neiro_harvest_under_test", ROOT / "neiro_harvest.py")
H = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(H)


def noise_image(seed, size=(700, 600), fmt="JPEG", quality=85) -> bytes:
    rnd = random.Random(seed)
    img = Image.new("RGB", size)
    img.putdata([(rnd.randint(0, 255), rnd.randint(0, 255), rnd.randint(0, 255))
                 for _ in range(size[0] * size[1])])
    out = io.BytesIO()
    img.save(out, fmt, quality=quality)
    return out.getvalue()


def smooth_image(seed, size=(700, 600)) -> bytes:
    """Картинка с крупными формами (для проверки «почти дубликатов»)."""
    rnd = random.Random(seed)
    img = Image.new("RGB", size, (rnd.randint(0, 255),) * 3)
    from PIL import ImageDraw
    draw = ImageDraw.Draw(img)
    for _ in range(8):
        x, y = rnd.randint(0, 500), rnd.randint(0, 400)
        draw.rectangle([x, y, x + rnd.randint(50, 250), y + rnd.randint(50, 250)],
                       fill=tuple(rnd.randint(0, 255) for _ in range(3)))
    out = io.BytesIO()
    img.save(out, "JPEG", quality=92)
    return out.getvalue()


def build_site():
    big1, big2, big3 = noise_image(1), noise_image(2), noise_image(3, fmt="PNG")
    smooth = smooth_image(5)
    smooth_again = io.BytesIO()
    Image.open(io.BytesIO(smooth)).save(smooth_again, "JPEG", quality=70)   # почти дубликат
    tiny = noise_image(4, size=(60, 60))
    files = {
        "/gallery/": ("text/html", b"""<html><head><base href="/gallery/"></head><body>
            <a href="full1.jpg"><img src="thumb1.jpg"></a>
            <img srcset="small2.jpg 300w, full2.jpg 1200w">
            <img data-src="/gallery/full3.png">
            <img src="tiny.jpg"><img src="fake.jpg"><img src="smooth.jpg"><img src="smooth_again.jpg">
            <img src="full1_copy.jpg">
            <a href="page2.html">next</a><a href="/other/x.html">other</a>
            <a href="/gallery/private/secret.html">private</a>
            <a href="http://offsite.invalid/gallery/away.html">away</a></body></html>"""),
        "/gallery/page2.html": ("text/html", b"""<html><body><img src="/gallery/p2.jpg">
            <a href="/gallery/page3.html">deeper</a></body></html>"""),
        "/gallery/page3.html": ("text/html", b"<html><body><img src='/gallery/p3.jpg'></body></html>"),
        "/other/x.html": ("text/html", b"<html><body><img src='/other/o.jpg'></body></html>"),
        "/gallery/private/secret.html": ("text/html", b"<html><img src='/gallery/private/s.jpg'></html>"),
        "/gallery/full1.jpg": ("image/jpeg", big1), "/gallery/full1_copy.jpg": ("image/jpeg", big1),
        "/gallery/thumb1.jpg": ("image/jpeg", noise_image(9, size=(80, 80))),
        "/gallery/small2.jpg": ("image/jpeg", noise_image(10, size=(100, 100))),
        "/gallery/full2.jpg": ("image/jpeg", big2),
        "/gallery/full3.png": ("image/png", big3),
        "/gallery/tiny.jpg": ("image/jpeg", tiny),
        "/gallery/fake.jpg": ("image/jpeg", b"not an image at all" * 5000),
        "/gallery/smooth.jpg": ("image/jpeg", smooth),
        "/gallery/smooth_again.jpg": ("image/jpeg", smooth_again.getvalue()),
        "/gallery/p2.jpg": ("image/jpeg", noise_image(21)),
        "/gallery/p3.jpg": ("image/jpeg", noise_image(22)),
        "/other/o.jpg": ("image/jpeg", noise_image(23)),
        "/gallery/private/s.jpg": ("image/jpeg", noise_image(24)),
        "/robots.txt": ("text/plain", b"User-agent: *\nDisallow: /gallery/private/\n"),
    }
    hits = []

    class Handler(http.server.BaseHTTPRequestHandler):
        def log_message(self, *_):
            pass

        def do_GET(self):
            hits.append(self.path)
            item = files.get(self.path.split("?")[0])
            if not item:
                self.send_error(404)
                return
            self.send_response(200)
            self.send_header("Content-Type", item[0])
            self.send_header("Content-Length", str(len(item[1])))
            self.end_headers()
            self.wfile.write(item[1])

    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    return server, hits


class HarvestTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.server, cls.hits = build_site()
        cls.base = f"http://127.0.0.1:{cls.server.server_address[1]}"

    @classmethod
    def tearDownClass(cls):
        cls.server.shutdown()
        cls.server.server_close()

    def run_harvest(self, out, **kw):
        options = dict(max_photos=50, depth=3, delay=0, min_side=300, min_bytes=1000,
                       allow_local=True, log=lambda *_: None)
        options.update(kw)
        return H.harvest(self.base + "/gallery/", out, **options)

    def test_photos_already_in_the_gallery_are_not_downloaded_again(self):
        """--known: отпечатки вашей галереи; копии этих фото пропускаются."""
        known_img = Image.open(io.BytesIO(noise_image(2)))          # это full2.jpg на «сайте»
        with tempfile.TemporaryDirectory() as tmp:
            known = Path(tmp) / "known.txt"
            known.write_text(f"{H.gallery_hash(known_img):016x}\n", encoding="utf-8")
            self.assertEqual(H.load_known(str(known)), 1)
            try:
                out = Path(tmp) / "Harvest" / "site"
                stats = self.run_harvest(out)
            finally:
                H.load_known(None)
            manifest = (out / H.MANIFEST).read_text(encoding="utf-8")
            self.assertNotIn("full2.jpg", manifest)
            self.assertIn("full1.jpg", manifest)
            self.assertGreaterEqual(stats.get("in_gallery", 0), 1)

    def test_gallery_hash_matches_the_hash_neiro_computes(self):
        """Хэш сборщика должен совпадать (±2 бита) с тем, что NEIRO кладёт в базу."""
        spec = importlib.util.spec_from_file_location("neiro_app_for_hash", ROOT / "curator_ai_pro_v4 (1).py")
        app = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(app)
        with tempfile.TemporaryDirectory() as tmp:
            for seed in (1, 5, 9):
                path = Path(tmp) / f"p{seed}.jpg"
                path.write_bytes(smooth_image(seed))
                mine = H.gallery_hash(Image.open(path))
                theirs = int(app.extract(str(path))[1], 16)
                self.assertLessEqual(bin(mine ^ theirs).count("1"), 2)

    def test_collects_full_size_images_and_skips_junk(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "Harvest" / "site"
            stats = self.run_harvest(out)
            names = sorted(p.name for p in out.glob("*.*") if p.suffix != ".jsonl")
            self.assertEqual(stats["saved"], len(names))
            manifest = (out / H.MANIFEST).read_text(encoding="utf-8")
            for expected in ("full1.jpg", "full2.jpg", "full3.png", "p2.jpg", "p3.jpg", "smooth.jpg"):
                self.assertIn(expected, manifest)
            for junk in ("thumb1.jpg", "small2.jpg", "tiny.jpg", "fake.jpg"):
                self.assertNotIn(junk, manifest)
            self.assertFalse(list(out.glob("*.part")))
            self.assertGreaterEqual(stats["small"], 2)
            self.assertGreaterEqual(stats["broken"], 1)

    def test_exact_and_near_duplicates_are_skipped(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "s"
            self.run_harvest(out)
            manifest = (out / H.MANIFEST).read_text(encoding="utf-8")
            self.assertNotIn("full1_copy.jpg", manifest)      # точная копия
            self.assertNotIn("smooth_again.jpg", manifest)    # пережатая копия

    def test_stays_in_category_and_obeys_robots(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "s"
            start = len(self.hits)
            stats = self.run_harvest(out)
            manifest = (out / H.MANIFEST).read_text(encoding="utf-8")
            self.assertNotIn("/other/", manifest)
            self.assertNotIn("/private/", manifest)
            requested = self.hits[start:]
            self.assertFalse([h for h in requested if "/private/" in h],
                             "робот не должен даже открывать запрещённые страницы")
            self.assertFalse([h for h in requested if h.startswith("/other/")])
            self.assertGreaterEqual(stats["robots"], 1)
            self.assertEqual(stats["errors"], 0, "чужой сайт не должен открываться")

    def test_whole_site_mode_enters_other_categories(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "s"
            self.run_harvest(out, stay_in_path=False)
            self.assertIn("/other/o.jpg", (out / H.MANIFEST).read_text(encoding="utf-8"))

    def test_max_photos_and_depth_limits(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "s"
            stats = self.run_harvest(out, max_photos=2)
            self.assertEqual(stats["saved"], 2)
            out2 = Path(tmp) / "d0"
            self.run_harvest(out2, depth=0)
            self.assertNotIn("p2.jpg", (out2 / H.MANIFEST).read_text(encoding="utf-8"))

    def test_rerun_does_not_download_or_overwrite_again(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "s"
            first = self.run_harvest(out)
            before = {p.name: p.read_bytes() for p in out.glob("*.jp*g")}
            second = self.run_harvest(out)
            after = {p.name: p.read_bytes() for p in out.glob("*.jp*g")}
            self.assertEqual(second["saved"], 0)
            self.assertEqual(before, after)
            self.assertGreater(first["saved"], 0)

    def test_local_addresses_are_refused_by_default(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(ValueError):
                H.harvest(self.base + "/gallery/", Path(tmp) / "x", delay=0, log=lambda *_: None)

    def test_only_http_links_are_accepted(self):
        for bad in ("file:///etc/passwd", "ftp://example.com/a", "javascript:alert(1)"):
            self.assertIsNone(H.clean_url("http://example.com/", bad))

    def test_folder_name_is_safe(self):
        self.assertEqual(H.safe_name("a/b:c?d"), "a_b_c_d")
        self.assertEqual(H.safe_name("../.."), "site")


def build_tag_site():
    """Сайт «теги → галереи»: список тегов, страницы тегов с превью, галереи с несколькими ракурсами."""
    def page(body):
        return ("text/html", f"<html><body>{body}</body></html>".encode())

    def thumb_link(href, seed):
        return f'<a href="{href}"><img src="/t/{seed}.jpg"></a>'

    files = {
        "/robots.txt": ("text/plain", b"User-agent: *\nDisallow: /secret/\n"),
        "/tag/": page('<a href="/tag/a">a</a><a href="/tag/b">b</a><a href="/tag/c">c</a>'),
        "/tag/a": page(thumb_link("/gallery/a1", "a1") + thumb_link("/gallery/a2", "a2")
                       + thumb_link("/gallery/a3", "a3") + '<a href="/tag/b">b</a>'),
        "/tag/b": page(thumb_link("/gallery/b1", "b1")),
        "/tag/c": page(thumb_link("/gallery/c1", "c1")),
    }
    seeds = iter(range(100, 1000))
    def gallery(name, extra=""):
        shots = "".join(f'<a href="/img/{name}_{i}.jpg"><img src="/t/{name}_{i}_s.jpg"></a>' for i in (1, 2, 3))
        files[f"/gallery/{name}"] = page(shots + f'<a href="/gallery/{name}/2">2</a>'
                                         + thumb_link("/gallery/related", "rel") + extra)
        files[f"/gallery/{name}/2"] = page(f'<a href="/img/{name}_4.jpg"><img src="/t/{name}_4_s.jpg"></a>')
        for i in (1, 2, 3, 4):
            files[f"/img/{name}_{i}.jpg"] = ("image/jpeg", noise_image(next(seeds)))
            files[f"/t/{name}_{i}_s.jpg"] = ("image/jpeg", noise_image(next(seeds), size=(80, 80)))
        files[f"/t/{name}.jpg"] = ("image/jpeg", noise_image(next(seeds), size=(80, 80)))
    for name in ("a1", "a2", "a3", "b1", "c1"):
        gallery(name, '<a href="/category/outdoor">Outdoor (5)</a>' if name == "a1" else "")
    files["/gallery/related"] = page('<a href="/img/related_1.jpg"><img src="/t/r.jpg"></a>')
    files["/img/related_1.jpg"] = ("image/jpeg", noise_image(999))
    files["/t/rel.jpg"] = ("image/jpeg", noise_image(998, size=(80, 80)))
    hits = []

    class Handler(http.server.BaseHTTPRequestHandler):
        def log_message(self, *_):
            pass

        def do_GET(self):
            hits.append(self.path)
            item = files.get(self.path.split("?")[0])
            if not item:
                self.send_error(404)
                return
            self.send_response(200)
            self.send_header("Content-Type", item[0])
            self.send_header("Content-Length", str(len(item[1])))
            self.end_headers()
            self.wfile.write(item[1])

    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    return server, hits


class PhotoTagsTests(unittest.TestCase):
    def test_extract_page_tags_reads_tag_links_and_keywords(self):
        parser = H.PageParser()
        parser.feed('<meta name="keywords" content="Beach, Summer">'
                    '<a href="/tag/blonde/">Blonde (12)</a><a href="/about">About</a>'
                    '<a href="/category/red-hair">Red hair</a>')
        self.assertEqual(H.extract_page_tags(parser, "https://x.test/g/1"),
                         ["blonde", "red hair", "beach", "summer"])

    def test_clean_tag_drops_counts_numbers_and_junk(self):
        self.assertEqual(H.clean_tag("  Big   Boobs (1 234) "), "big boobs")
        self.assertEqual(H.clean_tag("#Blonde"), "blonde")
        self.assertEqual(H.clean_tag("12"), "")
        self.assertEqual(H.clean_tag("»"), "")
        self.assertEqual(H.slug_tag("https://x.test/tag/big-boobs/2"), "big boobs")

    def test_menu_tags_on_every_page_are_dropped_but_the_chosen_tag_stays(self):
        rows = []
        for i in range(8):                       # 8 разных страниц; «menu» есть на каждой
            rows.append({"file": f"f{i}.jpg", "page": f"https://x.test/g/{i}",
                         "tags": ["menu", f"own{i}"], "source_tags": ["blonde"]})
        result = H.final_tags(rows)
        self.assertNotIn("menu", result["f0.jpg"])
        self.assertIn("own0", result["f0.jpg"])
        self.assertIn("blonde", result["f0.jpg"])      # тег, который выбрали сами, остаётся всегда

    def test_few_pages_do_not_drop_anything(self):
        rows = [{"file": "a.jpg", "page": "p1", "tags": ["x"]}, {"file": "b.jpg", "page": "p2", "tags": ["x"]}]
        self.assertEqual(H.final_tags(rows)["a.jpg"], ["x"])


class TagModeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.server, cls.hits = build_tag_site()
        cls.base = f"http://127.0.0.1:{cls.server.server_address[1]}"

    @classmethod
    def tearDownClass(cls):
        cls.server.shutdown()
        cls.server.server_close()

    def run_tags(self, **kw):
        self.hits.clear()
        options = dict(max_photos=200, delay=0, min_side=300, min_bytes=1000, allow_local=True,
                       log=lambda *_: None, tags=True, per_tag=2, max_tags=3, max_pages=100)
        options.update(kw)
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "Harvest" / "site"
            stats = H.harvest(self.base + "/tag/", out, **options)
            manifest = (out / H.MANIFEST).read_text(encoding="utf-8") if (out / H.MANIFEST).exists() else ""
            files = sorted(p.name for p in out.glob("*.jpg"))
        return stats, manifest, files

    def test_tags_to_galleries_to_all_angles(self):
        stats, manifest, files = self.run_tags()
        # a1 и a2 (per_tag=2) со всеми 4 кадрами (3 на странице + 1 на странице 2), a3 пропущена
        for name in ("a1", "a2"):
            for i in (1, 2, 3, 4):
                self.assertIn(f"{name}_{i}.jpg", manifest)
        self.assertNotIn("a3_1.jpg", manifest)
        self.assertIn("b1_1.jpg", manifest)                       # второй тег тоже обойдён
        self.assertEqual(stats["saved"], len(files))
        self.assertNotIn("_s.jpg", manifest)                      # превью не сохраняются

    def test_manifest_records_tags_and_source_tag_of_each_photo(self):
        _stats, manifest, _files = self.run_tags()
        rows = [json.loads(line) for line in manifest.splitlines()]
        a1 = [r for r in rows if "a1_" in r["url"]]
        self.assertTrue(a1)
        self.assertTrue(all("outdoor" in r.get("tags", []) for r in a1))     # тег со страницы галереи
        self.assertTrue(all(r.get("source_tags") == ["a"] for r in a1))      # тег, по которому пришли
        b1 = [r for r in rows if "b1_" in r["url"]]
        self.assertTrue(b1 and all(r.get("source_tags") == ["b"] for r in b1))

    def test_does_not_wander_into_related_galleries(self):
        self.run_tags()
        self.assertNotIn("/gallery/related", self.hits)
        self.assertNotIn("/img/related_1.jpg", self.hits)

    def test_max_tags_limit_is_respected(self):
        _stats, manifest, _files = self.run_tags(max_tags=2)      # старт + a, b; c не нужен
        self.assertNotIn("c1_1.jpg", manifest)
        self.assertNotIn("/tag/c", self.hits)

    def test_zero_means_no_limit_on_tags_and_galleries(self):
        _stats, manifest, _files = self.run_tags(per_tag=0, max_tags=0)
        for name in ("a1", "a2", "a3", "b1", "c1"):     # a3 и тег c раньше отсекались лимитами
            self.assertIn(f"{name}_1.jpg", manifest)
        self.assertNotIn("/gallery/related", self.hits)

    def test_max_photos_limit_still_applies(self):
        stats, _m, files = self.run_tags(max_photos=5)
        self.assertEqual(len(files), 5)

    def test_exact_tag_does_not_wander_to_other_tags(self):
        self.hits.clear()
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "Harvest" / "site"
            H.harvest(self.base + "/tag/a", out, max_photos=200, delay=0, min_side=300,
                      min_bytes=1000, allow_local=True, log=lambda *_: None, tags=True,
                      per_tag=0, max_tags=0, max_pages=100, exact_tag=True)
            manifest = (out / H.MANIFEST).read_text(encoding="utf-8")
        self.assertIn("a1_1.jpg", manifest)
        self.assertNotIn("/tag/b", self.hits)
        self.assertNotIn("b1_1.jpg", manifest)

    def run_main(self, *links, extra=()):
        """Как из панели: несколько ссылок разом через командную строку."""
        self.hits.clear()
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            H.main([*links, "--root", tmp, "--allow-local", "--deep", "--delay", "0", "--min-side", "300",
                    "--max", "50", *extra])
            return "".join(p.read_text(encoding="utf-8") for p in Path(tmp).rglob(H.MANIFEST))

    def test_next_search_goes_on_to_the_next_pages_when_the_first_is_already_taken(self):
        """Скачанные галереи первой страницы съедали лимит тегов, и вторая страница не открывалась: «0 новых»."""
        calls = []
        pages = {"/tag/x": '<a href="/g/1"><img src="/t/1.jpg"></a><a href="/g/2"><img src="/t/2.jpg"></a>'
                           '<a href="/tag/x/page/2">2</a>',
                 "/tag/x/page/2": '<a href="/g/3"><img src="/t/3.jpg"></a>'}
        pages.update({f"/g/{n}": f'<a href="/i/{n}.jpg"><img src="/t/{n}s.jpg"></a>' for n in (1, 2, 3)})
        images = {n: noise_image(5000 + n) for n in (1, 2, 3)}

        class Handler(http.server.BaseHTTPRequestHandler):
            def log_message(self, *_):
                pass

            def do_GET(self):
                calls.append(self.path)
                image = re.fullmatch(r"/i/(\d)\.jpg", self.path)
                body = images[int(image[1])] if image else pages.get(self.path, "").encode()
                self.send_response(200 if body else 404)
                self.send_header("Content-Type", "image/jpeg" if image else "text/html")
                self.end_headers()
                self.wfile.write(body)
        server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        with tempfile.TemporaryDirectory() as tmp:
            saved = [H.harvest(f"http://127.0.0.1:{server.server_port}/tag/x", Path(tmp) / "s", max_photos=2, delay=0,
                               min_side=300, min_bytes=1000, allow_local=True, log=lambda *_: None, tags=True, per_tag=0,
                               max_tags=1, max_pages=50, exact_tag=True)["saved"] for _ in range(2)]
        self.assertEqual(saved, [2, 1])

    def test_every_link_can_have_its_own_number_of_photos(self):
        few, many = self.base + "/tag/a", self.base + "/tag/b"
        with tempfile.TemporaryDirectory() as tmp:
            shares = Path(tmp) / "shares.json"
            shares.write_text(json.dumps({few: 1}), encoding="utf-8")
            rows = [json.loads(x) for x in self.run_main(few, many, extra=("--shares", str(shares))).splitlines()]
        starts = [r["start"] for r in rows]
        self.assertEqual(starts.count(few), 1)
        self.assertGreater(starts.count(many), 1)            # для остальных ссылок действует общий --max

    def test_pasted_link_to_one_tag_stays_in_that_tag(self):
        manifest = self.run_main(self.base + "/tag/a", extra=("--max-tags", "1"))
        self.assertIn("a3_1.jpg", manifest)
        self.assertNotIn("/tag/b", self.hits)

    def test_pasted_tag_list_is_spread_over_different_tags(self):
        manifest = self.run_main(self.base + "/tag/", extra=("--spread",))
        for name in ("a1", "b1", "c1"):
            self.assertIn(f"{name}_1.jpg", manifest)
        self.assertNotIn("a3_1.jpg", manifest)

    def test_several_different_links_work_together(self):
        manifest = self.run_main(self.base + "/tag/b", self.base + "/tag/c", extra=("--spread",))
        self.assertIn("b1_1.jpg", manifest)
        self.assertIn("c1_1.jpg", manifest)
        self.assertNotIn("a1_1.jpg", manifest)

    def test_single_tag_link_is_told_from_the_list(self):
        for link in ("https://x.com/tag/red", "https://x.com/en/category/red/", "https://x.com/tag/red/page/2"):
            self.assertTrue(H.is_single_tag(link), link)
        for link in ("https://x.com/tag/", "https://x.com/tag/page/2", "https://x.com/tags?page=2", "https://x.com/", "https://x.com/g/1"):
            self.assertFalse(H.is_single_tag(link), link)

    def test_other_tag_section_names_are_detected(self):
        for link in ("https://x.com/niche/blonde/", "https://x.com/genres/", "https://x.com/themes/a"):
            self.assertTrue(H.looks_like_tag_index(link), link)
        self.assertFalse(H.looks_like_tag_index("https://x.com/gallery/some-photos"))

    def test_tag_index_is_detected_from_the_link(self):
        self.assertTrue(H.looks_like_tag_index("https://www.example.com/tag/"))
        self.assertTrue(H.looks_like_tag_index("https://example.com/categories/x"))
        self.assertFalse(H.looks_like_tag_index("https://example.com/gallery/1"))


def build_viewer_site():
    """Галерея, где в списке только маленькие превью, а крупный кадр лежит на странице самого фото."""
    def page(body, head=""):
        return ("text/html", f"<html><head>{head}</head><body>{body}</body></html>".encode())

    files = {"/robots.txt": ("text/plain", b"User-agent: *\nAllow: /\n"),
             "/tag/": page('<a href="/tag/a">a</a>'),
             "/tag/a": page('<a href="/g/x"><img src="/t/x.jpg"></a>')}
    thumbs = "".join(f'<a href="/g/x/photo/{i}"><img src="/t/x{i}.jpg"></a>' for i in (1, 2, 3))
    files["/g/x"] = page(thumbs + '<a href="/g/other/photo/1"><img src="/t/o.jpg"></a>')
    seed = iter(range(2000, 3000))
    for i in (1, 2, 3):
        files[f"/g/x/photo/{i}"] = page(
            f'<img src="/full/x{i}.jpg"><a href="/g/x/photo/{i % 3 + 1}"><img src="/t/x{i % 3 + 1}.jpg"></a>',
            head=f'<meta property="og:image" content="/full/x{i}.jpg">')
        files[f"/full/x{i}.jpg"] = ("image/jpeg", noise_image(next(seed)))
        files[f"/t/x{i}.jpg"] = ("image/jpeg", noise_image(next(seed), size=(90, 90)))
    files["/t/x.jpg"] = ("image/jpeg", noise_image(next(seed), size=(90, 90)))
    files["/t/o.jpg"] = ("image/jpeg", noise_image(next(seed), size=(90, 90)))
    files["/g/other/photo/1"] = page('<img src="/full/o1.jpg">')
    files["/full/o1.jpg"] = ("image/jpeg", noise_image(next(seed)))
    hits = []

    class Handler(http.server.BaseHTTPRequestHandler):
        def log_message(self, *_):
            pass

        def do_GET(self):
            hits.append(self.path)
            item = files.get(self.path.split("?")[0])
            if not item:
                self.send_error(404)
                return
            self.send_response(200)
            self.send_header("Content-Type", item[0])
            self.send_header("Content-Length", str(len(item[1])))
            self.end_headers()
            self.wfile.write(item[1])

    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    return server, hits


def build_taglist_site():
    def page(body):
        return ("text/html", f"<html><body>{body}</body></html>".encode())

    files = {
        "/robots.txt": ("text/plain", b"User-agent: *\nAllow: /\n"),
        "/tag/": page('<a href="/tag/blonde">Blonde (1 234)</a><a href="/tag/red">Red (56)</a>'
                      '<a href="/tag/misc">Misc</a><a href="/tag/?page=2">2</a>'
                      '<a href="/other/x">Other section (7)</a><a href="/gallery/g1">gallery</a>'),
        "/tag/?page=2": page('<a href="/tag/zeta">Zeta (9k)</a><a href="/tag/red">Red (56)</a>'),
    }
    hits = []

    class Handler(http.server.BaseHTTPRequestHandler):
        def log_message(self, *_):
            pass

        def do_GET(self):
            hits.append(self.path)
            item = files.get(self.path)
            if not item:
                self.send_error(404)
                return
            self.send_response(200)
            self.send_header("Content-Type", item[0])
            self.send_header("Content-Length", str(len(item[1])))
            self.end_headers()
            self.wfile.write(item[1])

    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    return server, hits


class TagListTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.server, cls.hits = build_taglist_site()
        cls.base = f"http://127.0.0.1:{cls.server.server_address[1]}"

    @classmethod
    def tearDownClass(cls):
        cls.server.shutdown()
        cls.server.server_close()

    def test_lists_only_tags_of_this_section_with_counts_sorted_by_popularity(self):
        tags = H.list_tags(self.base + "/tag/", delay=0, allow_local=True, log=lambda *_: None)
        names = [(t["name"], t["count"]) for t in tags]
        self.assertEqual(names, [("Zeta", 9000), ("Blonde", 1234), ("Red", 56), ("Misc", None)])
        urls = " ".join(t["url"] for t in tags)
        self.assertNotIn("/other/", urls)                      # чужой раздел не попадает
        self.assertNotIn("/gallery/", urls)
        self.assertNotIn("page=2", urls)                       # страницы списка не считаются тегами

    def test_label_parsing(self):
        self.assertEqual(H.split_tag_label("Blonde (1 234)", "http://x/tag/blonde"), ("Blonde", 1234))
        self.assertEqual(H.split_tag_label("Red 56", "http://x/tag/red"), ("Red", 56))
        self.assertEqual(H.split_tag_label("Zeta (9k)", "http://x/tag/zeta"), ("Zeta", 9000))
        self.assertEqual(H.split_tag_label("2023", "http://x/tag/2023"), ("2023", None))
        self.assertEqual(H.split_tag_label("", "http://x/tag/long-hair"), ("long hair", None))

    def test_cli_writes_json_for_the_panel(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "tags.json"
            code = H.main([self.base + "/tag/", "--list-tags", "--out-json", str(target),
                           "--delay", "0", "--allow-local"])
            data = json.loads(target.read_text(encoding="utf-8"))
        self.assertEqual(code, 0)
        self.assertEqual(len(data["tags"]), 4)


class ViewerPageTests(unittest.TestCase):
    """«Нажать на фото»: берём крупный кадр со страницы фото, а не превью из списка."""

    @classmethod
    def setUpClass(cls):
        cls.server, cls.hits = build_viewer_site()
        cls.base = f"http://127.0.0.1:{cls.server.server_address[1]}"

    @classmethod
    def tearDownClass(cls):
        cls.server.shutdown()
        cls.server.server_close()

    def run_it(self):
        self.hits.clear()
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "Harvest" / "site"
            stats = H.harvest(self.base + "/tag/", out, max_photos=200, delay=0, min_side=300,
                              min_bytes=1000, allow_local=True, log=lambda *_: None,
                              tags=True, per_tag=0, max_tags=0, max_pages=100)
            manifest = (out / H.MANIFEST).read_text(encoding="utf-8")
            sizes = []
            for p in out.glob("*.jpg"):
                with H.Image.open(p) as im:
                    sizes.append(min(im.size))
        return stats, manifest, sizes

    def test_full_size_photos_come_from_the_photo_pages(self):
        stats, manifest, sizes = self.run_it()
        for i in (1, 2, 3):
            self.assertIn(f"/full/x{i}.jpg", manifest)
        self.assertEqual(stats["saved"], 3)
        self.assertTrue(all(side >= 300 for side in sizes))       # ни одного превью

    def test_second_run_skips_finished_galleries_quickly(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "Harvest" / "site"
            def go():
                return H.harvest(self.base + "/tag/", out, max_photos=200, delay=0, min_side=300,
                                 min_bytes=1000, allow_local=True, log=lambda *_: None,
                                 tags=True, per_tag=0, max_tags=0, max_pages=100)
            first = go()
            again = go()
        self.assertGreater(first["saved"], 0)
        self.assertEqual(again["saved"], 0)
        self.assertLessEqual(again["pages"], first["pages"])

    def test_stall_limit_stops_a_site_with_nothing_new(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "Harvest" / "site"
            kwargs = dict(max_photos=200, delay=0, min_side=300, min_bytes=1000, allow_local=True,
                          log=lambda *_: None, tags=True, per_tag=0, max_tags=0, max_pages=100)
            H.harvest(self.base + "/tag/", out, **kwargs)
            lines = []
            kwargs["log"] = lines.append
            stats = H.harvest(self.base + "/tag/", out, stall_pages=2, **kwargs)
        self.assertEqual(stats["saved"], 0)
        self.assertLessEqual(stats["pages"], 3)
        self.assertTrue(any("перехожу дальше" in str(x) or "скачанных раньше" in str(x) for x in lines))

    def test_similar_galleries_are_not_followed(self):
        self.run_it()
        self.assertNotIn("/g/other/photo/1", self.hits)
        self.assertNotIn("/full/o1.jpg", self.hits)



def build_exhausted_tag_site(galleries=8):
    def page(body):
        return ("text/html", f"<html><body>{body}</body></html>".encode())
    files = {"/robots.txt": ("text/plain", b"User-agent: *\nAllow: /\n"),
             "/tag/": page('<a href="/tag/old">old</a><a href="/tag/fresh">fresh</a>')}
    files["/tag/old"] = page("".join(f'<a href="/g/o{i}"><img src="/t/o{i}.jpg"></a>' for i in range(galleries)))
    files["/tag/fresh"] = page('<a href="/g/f0"><img src="/t/f0.jpg"></a>')
    for i in range(galleries):
        files[f"/g/o{i}"] = page(f'<img src="/full/o{i}.jpg">')
        files[f"/full/o{i}.jpg"] = ("image/jpeg", noise_image(5000 + i))
        files[f"/t/o{i}.jpg"] = ("image/jpeg", noise_image(6000 + i, size=(90, 90)))
    files["/g/f0"] = page('<img src="/full/f0.jpg">')
    files["/full/f0.jpg"] = ("image/jpeg", noise_image(7000))
    files["/t/f0.jpg"] = ("image/jpeg", noise_image(7001, size=(90, 90)))
    hits = []

    class Handler(http.server.BaseHTTPRequestHandler):
        def log_message(self, *_):
            pass

        def do_GET(self):
            hits.append(self.path)
            item = files.get(self.path.split("?")[0])
            if not item:
                self.send_error(404)
                return
            self.send_response(200)
            self.send_header("Content-Type", item[0])
            self.send_header("Content-Length", str(len(item[1])))
            self.end_headers()
            self.wfile.write(item[1])

    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    return server, hits, files


class ExhaustedTagTests(unittest.TestCase):
    def test_exhausted_tag_is_dropped_remembered_and_next_tag_still_works(self):
        server, hits, files = build_exhausted_tag_site()
        base = f"http://127.0.0.1:{server.server_address[1]}"
        try:
            with tempfile.TemporaryDirectory() as tmp:
                out = Path(tmp) / "Harvest" / "site"
                kwargs = dict(max_photos=200, delay=0, min_side=300, min_bytes=1000, allow_local=True,
                              tags=True, per_tag=0, max_tags=0, max_pages=200, stall_pages=0)
                first = H.harvest(base + "/tag/", out, log=lambda *_: None, **kwargs)
                self.assertEqual(first["saved"], 9)
                self.assertFalse((out / "dry_tags.json").exists())
                # второй запуск: все галереи тега «old» уже скачаны → тег исчерпан после 5 пустых галерей
                hits.clear()
                lines = []
                again = H.harvest(base + "/tag/", out, log=lines.append, **kwargs)
                self.assertEqual(again["saved"], 0)
                opened = [h for h in hits if h.startswith("/g/o")]
                self.assertLessEqual(len(opened), H.TAG_DRY_GALLERIES + 1)      # остальные галереи не открывались
                # галереи из журнала прошлого запуска даже не открываются
                self.assertEqual(opened, [])
                self.assertTrue(any("скачанных раньше" in str(x) for x in lines))
                # третий запуск: исчерпанный тег пропускается сразу
                hits.clear()
                H.harvest(base + "/tag/", out, log=lambda *_: None, **kwargs)
                self.assertEqual([h for h in hits if h.startswith("/g/o")], [])
        finally:
            server.shutdown()
            server.server_close()

    def test_page_that_failed_for_a_while_is_opened_later(self):
        server, _hits = build_preview_site(previews=8)
        base, real, failed = f"http://127.0.0.1:{server.server_address[1]}", H.Fetcher.page, []
        for code, photos in ((503, 16), (404, 14)):            # временный сбой: вернёмся; страницы нет: не настаиваем
            failed.clear()

            def page(fetcher, url):
                if url.endswith("/set/s1") and len(failed) < 2:
                    failed.append(url)
                    raise H.urllib.error.HTTPError(url, code, "x", {}, None)
                return real(fetcher, url)
            with tempfile.TemporaryDirectory() as tmp, mock.patch.object(H.Fetcher, "page", page):
                stats = H.harvest(base + "/models/anna", Path(tmp), fetcher=H.Fetcher(0.0, True), log=lambda *_: None,
                                  max_photos=100, min_side=300, min_bytes=1000)
            self.assertEqual((stats["saved"], stats["errors"]), (photos, int(code == 404)))
        server.shutdown()
        server.server_close()

    def test_tag_is_not_called_exhausted_when_the_site_did_not_give_photos(self):
        server, _hits, _files = build_exhausted_tag_site()
        base, broken = f"http://127.0.0.1:{server.server_address[1]}", H.urllib.error.URLError("нет связи")
        try:
            with tempfile.TemporaryDirectory() as tmp, mock.patch.object(H.Fetcher, "image", side_effect=broken), \
                    mock.patch.object(H, "TAG_DRY_GALLERIES", 2):
                stats = H.harvest(base + "/tag/", Path(tmp) / "site", log=lambda *_: None, max_photos=200, delay=0,
                                  min_side=300, min_bytes=1000, allow_local=True, tags=True, per_tag=0, max_tags=0,
                                  max_pages=200, stall_pages=0)
                self.assertEqual((stats["saved"], stats["errors"] > 2), (0, True))
                self.assertEqual(list(Path(tmp).rglob("dry_tags.json")), [])
        finally:
            server.shutdown()
            server.server_close()



def build_preview_site(previews=8, latency=0.0):
    """Категория с КРУПНЫМИ превью (900 px): их нельзя качать, нужно открыть каждое и взять фото изнутри."""
    def page(body):
        return ("text/html", f"<html><body>{body}</body></html>".encode())
    files = {"/robots.txt": ("text/plain", b"User-agent: *\nAllow: /\n")}
    files["/models/anna"] = page("".join(f'<a href="/set/s{i}"><img src="/prev/s{i}.jpg"></a>' for i in range(previews)))
    for i in range(previews):
        files[f"/prev/s{i}.jpg"] = ("image/jpeg", noise_image(8000 + i, size=(900, 700)))
        files[f"/set/s{i}"] = page("".join(f'<a href="/set/s{i}/{k}"><img src="/sp/s{i}_{k}.jpg"></a>' for k in range(2)))
        for k in range(2):
            files[f"/sp/s{i}_{k}.jpg"] = ("image/jpeg", noise_image(8500 + i * 10 + k, size=(900, 700)))
            files[f"/set/s{i}/{k}"] = page(f'<img src="/full/s{i}_{k}.jpg">')
            files[f"/full/s{i}_{k}.jpg"] = ("image/jpeg", noise_image(9000 + i * 10 + k, size=(1400, 1000)))
    hits = []

    class Handler(http.server.BaseHTTPRequestHandler):
        def log_message(self, *_):
            pass

        def do_GET(self):
            hits.append(self.path)
            if latency:
                time.sleep(latency)
            item = files.get(self.path.split("?")[0])
            if not item:
                self.send_error(404)
                return
            self.send_response(200)
            self.send_header("Content-Type", item[0])
            self.send_header("Content-Length", str(len(item[1])))
            self.end_headers()
            self.wfile.write(item[1])

    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    return server, hits


class SpeedModeTests(unittest.TestCase):
    def test_parallel_downloads_are_faster_and_get_the_same_photos(self):
        results = {}
        for workers in (1, 6):
            server, _hits = build_preview_site(previews=6, latency=0.25)
            base = f"http://127.0.0.1:{server.server_address[1]}"
            try:
                with tempfile.TemporaryDirectory() as tmp:
                    started = time.time()
                    stats = H.harvest(base + "/models/anna", Path(tmp) / "o", max_photos=100, delay=0.01,
                                      min_side=300, min_bytes=1000, allow_local=True, max_pages=300,
                                      log=lambda *_: None, stall_pages=0, workers=workers)
                    results[workers] = (time.time() - started, stats["saved"])
            finally:
                server.shutdown()
                server.server_close()
        self.assertEqual(results[1][1], results[6][1])
        self.assertEqual(results[1][1], 12)
        self.assertLess(results[6][0], results[1][0] * 0.7, results)

    def test_live_stats_file_and_speed_flag(self):
        server, _hits = build_preview_site(previews=6)
        base = f"http://127.0.0.1:{server.server_address[1]}"
        try:
            with tempfile.TemporaryDirectory() as tmp:
                live = Path(tmp) / "live.json"
                with contextlib.redirect_stdout(io.StringIO()):
                    code = H.main([base + "/models/anna", "--allow-local", "--speed", "fast", "--delay", "0.2",
                                   "--root", tmp, "--max", "50", "--min-side", "300", "--stats", str(live)])
                self.assertEqual(code, 0)
                data = json.loads(live.read_text(encoding="utf-8"))
                self.assertTrue(data["done"])
                self.assertEqual(data["speed"], "fast")
                self.assertEqual(sum(v["saved"] for v in data["sites"].values()), 12)
        finally:
            server.shutdown()
            server.server_close()

    def test_site_asking_to_slow_down_is_respected(self):
        fetcher = H.Fetcher(0.25, True)
        rules = H.urllib.robotparser.RobotFileParser()
        rules.parse(["User-agent: *", "Crawl-delay: 3", "Allow: /"])
        fetcher._robots["http://x.test"] = rules
        self.assertTrue(fetcher.allowed("http://x.test/a"))
        self.assertEqual(fetcher.pace.ask("x.test")[2], 3)
        neighbour = H.Fetcher(0.25, True, pace=fetcher.pace)        # другой поток того же сайта ждёт в той же очереди
        slept = []
        with mock.patch.object(H.time, "sleep", side_effect=slept.append):
            for one in (fetcher, neighbour, fetcher):
                one._turn("x.test", True)
            neighbour._turn("images.test", False)
        self.assertEqual([round(s) for s in slept], [3, 6])

    def test_pace_slows_for_all_lanes_and_comes_back(self):
        pace, now = H.Pace(), [1000.0]
        with mock.patch.object(H.time, "monotonic", side_effect=lambda: now[0]):
            self.assertFalse(pace.slow("a", 0.25, 30))
            pace.slow("a", 0.25, 30)                                # соседний поток получил тот же ответ
            self.assertEqual((pace.ask("a")[:2], pace.asked), ((0.5, 1030.0), 1))
            pace.fine("a", 0.25)                                    # старый ответ пришёл во время паузы: не повод ускоряться
            self.assertEqual(pace.sites["a"]["calm"], 0)
            now[0] += 31
            for _ in range(H.Pace.CALM * 5):
                pace.fine("a", 0.25)
            self.assertAlmostEqual(pace.ask("a")[0], 0.3125)        # чуть медленнее, чем когда сайт возмутился
            now[0] += H.Pace.HOLD
            pace.slow("a", 0.25, 1)
            self.assertEqual(pace.sites["a"]["wait"], H.Pace.HOLD * 2)   # опять рано: следующая проба позже
            now[0] += 2 * H.Pace.HOLD + 1
            for _ in range(H.Pace.CALM * 3):
                pace.fine("a", 0.25)
            self.assertEqual((pace.ask("a")[0], pace.slowed()), (0.0, {}))      # прежняя скорость вернулась
            tired = []
            for _ in range(H.Pace.TIRED):
                tired.append(pace.slow("a", 0.25, None))
                now[0] = pace.ask("a")[1]
            self.assertEqual(tired, [False] * (H.Pace.TIRED - 1) + [True])

    def test_site_that_keeps_refusing_is_left_alone(self):
        calls = []

        def refuse(_self, url, _headers, _limit):
            calls.append(url)
            if url.endswith("robots.txt"):
                raise H.urllib.error.HTTPError(url, 404, "no", {}, None)
            raise H.urllib.error.HTTPError(url, 429, "slow down", {}, None)
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(H.Fetcher, "_open", refuse):
            fetcher = H.Fetcher(0.0, True)
            fetcher.retry_scale = 0.001
            stats = H.harvest("http://127.0.0.1:9/a", Path(tmp), fetcher=fetcher, log=lambda *_: None)
        self.assertEqual(stats["saved"], 0)
        self.assertTrue(fetcher.slowed)
        self.assertLessEqual(len(calls), 12)


@functools.lru_cache(maxsize=None)
def smooth_red(key, size, red):
    """Фото с крупными формами красного или синего тона: превью и полный кадр похожи, разные фото нет."""
    rnd, small = random.Random(key), Image.new("RGB", (9, 12))
    small.putdata([(rnd.randint(150, 250), rnd.randint(0, 200), rnd.randint(0, 90))[::1 if red else -1] for _ in range(108)])
    out = io.BytesIO()
    small.resize((900, 1200), Image.Resampling.BICUBIC).resize(size).save(out, "JPEG", quality=92)
    return out.getvalue()


class RedJudge:
    """Вместо обученной модели: нравятся красные фото."""

    def __init__(self):
        self.kept = 0

    def score(self, data, keep=True):
        if data == b"broken":
            raise ValueError("не картинка")
        r, _g, b = Image.open(io.BytesIO(data)).convert("RGB").resize((1, 1)).getpixel((0, 0))
        return 9.0 if r > b else 1.0

    def keep(self):
        self.kept += 1


class PagerTests(unittest.TestCase):
    """Новое в любимом теге лежит на сотой странице: дойти до него быстро и запомнить место."""

    def walk(self, new_from, end, mark=None, news=3):
        pager = H.Pager("https://a.example/tags/x/", mark)
        pager.learn("https://a.example/tags/x/page/2/")
        number, path = 1, []
        while number and len(path) < 300 and sum(n >= new_from and n <= end for n in path) < news:
            path.append(number)
            number = pager.after(number, "none" if number > end else "new" if number >= new_from else "old")
        return path, pager.keep()

    def test_new_photos_are_found_by_leaps(self):
        path, kept = self.walk(101, 1000)
        self.assertEqual(path, [1, 2, 4, 8, 16, 32, 64, 128, 129, 130])
        self.assertEqual((kept["page"], kept["back"][0], kept["back"][-1]), (130, 127, 65))      # перепрыгнутое не забыто
        again, _kept = self.walk(131, 1000, {"page": 130, "back": []})
        self.assertEqual(again[:3], [1, 130, 131])                       # во второй раз сразу туда

    def test_end_of_the_list_is_found_and_nothing_is_missed(self):
        path, _kept = self.walk(81, 90, news=99)
        self.assertTrue(set(range(81, 91)) <= set(path))
        self.assertLess(len(path), 30)
        path, kept = self.walk(1000, 60)                                 # нового нет вовсе
        self.assertLess(len(path), 15)
        self.assertEqual(kept, {"page": 60, "back": []})
        self.assertEqual(self.walk(1, 3, news=99)[0], [1, 2, 3, 4])      # всё новое: подряд до конца
        self.assertEqual(self.walk(1, 1, news=99)[0], [1, 2])

    def test_page_addresses_of_different_sites(self):
        for start, second, third in (("https://a.example/tag/x/", "https://a.example/tag/x/2/", "https://a.example/tag/x/3/"),
                                     ("https://a.example/x", "https://a.example/x?sort=1&page=2", "https://a.example/x?sort=1&page=3"),
                                     ("https://a.example/x.html", "https://a.example/x-2.html", "https://a.example/x-3.html")):
            pager = H.Pager(start)
            pager.learn(second)
            self.assertEqual((pager.url(1), pager.url(3)), (start, third))
            self.assertEqual([pager.number(u) for u in (start, second, third, start + "zz")], [1, 2, 3, 0])
        pager = H.Pager("https://a.example/?q=x")
        pager.learn("https://a.example/?q=x&offset=20", 20)
        self.assertEqual((pager.url(4), pager.number("https://a.example/?q=x&offset=40")), ("https://a.example/?q=x&offset=60", 3))

    def site(self, pages, link, data=False):
        """Тег из pages страниц по 4 галереи. link(n): как страница n ссылается дальше. data: дальше первой только данные."""
        asked = []

        class Site(http.server.BaseHTTPRequestHandler):
            def do_GET(handler):
                path = handler.path
                asked.append(path)
                found = re.fullmatch(r"/tag/x/(?:page/(\d+)/)?", path)
                number = int(found[1] or 1) if found and not (data and found[1]) else 0
                portion = re.fullmatch(r"/tag/x/\?limit=4&offset=(\d+)", path) if data else None
                photo = re.fullmatch(r"/f/(\d+)\.jpg", path)
                gallery = re.fullmatch(r"/g/(\d+)/", path)
                if portion:
                    first = int(portion[1]) // 4 + 1
                    body, kind = json.dumps([{"g_url": f"{base}/g/{first * 10 + i}/", "t_url": f"{base}/t/{first * 10 + i}.jpg", "desc": 'A "b"', "h": 450}
                                             for i in range(4) if first <= pages]).encode(), "text/html"
                elif path.startswith("/t/"):
                    out = io.BytesIO()
                    Image.new("RGB", (60, 70)).save(out, "JPEG")
                    body, kind = out.getvalue(), "image/jpeg"
                elif photo:
                    rnd = random.Random(int(photo[1]))
                    image = Image.new("RGB", (6, 7))
                    image.putdata([tuple(rnd.randrange(256) for _ in range(3)) for _ in range(42)])
                    out = io.BytesIO()
                    image.resize((600, 700), Image.Resampling.BICUBIC).save(out, "JPEG", quality=90)
                    body, kind = out.getvalue(), "image/jpeg"
                elif gallery:
                    body, kind = f'<a href="/f/{gallery[1]}.jpg"><img src="/t/{gallery[1]}.jpg"></a>'.encode(), "text/html"
                elif number and number <= pages:
                    body, kind = ("".join(f'<a href="/g/{number * 10 + i}/"><img src="/t/{number * 10 + i}.jpg"></a>' for i in range(4))
                                  + link(number)).encode(), "text/html"
                else:
                    return handler.send_error(404)
                handler.send_response(200)
                handler.send_header("Content-Type", kind)
                handler.send_header("Content-Length", str(len(body)))
                handler.end_headers()
                handler.wfile.write(body)

            def log_message(handler, *_):
                pass
        server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Site)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        base = f"http://127.0.0.1:{server.server_port}"
        return base, asked

    def harvest(self, url, out, **kw):
        return H.harvest(url, out, **{"max_photos": 8, "delay": 0, "min_side": 300, "min_bytes": 1000, "allow_local": True, "log": lambda *_: None,
                                      "tags": True, "exact_tag": True, "per_tag": 0, "max_tags": 0, "max_pages": 400, **kw})

    def known(self, out, base, pages):
        out.mkdir(parents=True, exist_ok=True)
        with (out / H.MANIFEST).open("w", encoding="utf-8") as handle:
            for n in range(1, pages + 1):
                for i in range(4):
                    handle.write(json.dumps({"page": f"{base}/g/{n * 10 + i}/", "url": f"{base}/f/{n * 10 + i}.jpg", "sha256": f"{n}-{i}"}) + "\n")

    def test_harvest_reaches_the_first_new_page_and_remembers_it(self):
        following = lambda n: f'<a rel="next" href="/tag/x/page/{n + 1}/">Next</a>'       # видна только следующая страница
        base, asked = self.site(70, following)
        lists = lambda: [int(m[1] or 1) for m in (re.fullmatch(r"/tag/x/(?:page/(\d+)/)?", p) for p in asked) if m]
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "site"
            self.known(out, base, 40)
            self.assertEqual(self.harvest(base + "/tag/x/", out)["saved"], 8)
            self.assertEqual(lists()[:7], [1, 2, 4, 8, 16, 32, 64])
            kept = H.Marks(out).get(base + "/tag/x/")
            self.assertGreaterEqual(kept["page"], 64)
            asked.clear()
            self.assertEqual(self.harvest(base + "/tag/x/", out)["saved"], 8)
            self.assertEqual(lists()[:2], [1, kept["page"]])                 # закладка
            stats = self.harvest(base + "/tag/x/", out, max_photos=1000)
            self.assertEqual(stats["saved"], 30 * 4 - 16)                    # до конца тега, с перепрыгнутым: ничего не пропало
            self.assertEqual(stats["errors"], 0)                             # страница за концом списка это не ошибка

    def test_pages_are_guessed_when_the_site_has_no_button(self):
        base, asked = self.site(5, lambda n: "")
        shared = H.RunShared()
        with tempfile.TemporaryDirectory() as tmp:
            stats = self.harvest(base + "/tag/x/", Path(tmp), max_photos=100, shared=shared)
        self.assertEqual(stats["saved"], 20)
        self.assertGreater(list(shared.turns.values())[0], 0)
        base, asked = self.site(1, lambda n: "")
        with tempfile.TemporaryDirectory() as tmp:
            self.assertEqual(self.harvest(base + "/tag/x/", Path(tmp), max_photos=100)["saved"], 4)
        self.assertLessEqual(sum(p.startswith("/tag/x") for p in asked), 2 + H.Pager.GUESSES)

    def test_rest_of_the_list_that_comes_as_data(self):
        base, asked = self.site(40, lambda n: "", data=True)
        shared = H.RunShared()
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            self.known(out, base, 20)
            stats = self.harvest(base + "/tag/x/", out, max_photos=8, shared=shared)
            self.assertEqual((stats["saved"], stats["errors"]), (8, 0))
            kept = H.Marks(out).get(base + "/tag/x/")["page"]
            self.assertGreater(kept, 20)
        self.assertIn("/tag/x/?limit=4&offset=124", asked)                   # страницы 2, 4, 8, 16, 32
        asked.clear()
        with tempfile.TemporaryDirectory() as tmp:
            self.assertEqual(self.harvest(base + "/tag/x/", Path(tmp), max_photos=12, shared=shared)["saved"], 12)
        self.assertEqual([p for p in asked if p.startswith("/tag/")][:2], ["/tag/x/", "/tag/x/?limit=4&offset=4"])      # уже не гадаем

    def test_data_becomes_a_page(self):
        url = "https://a.example/tag/x/?offset=20"
        nested = {"next": "/tag/x/?offset=40", "items": [{"link": "/g/1/", "title": "<b>", "cover": {"src": "https://cdn.a.example/1.jpg"}},
                                                         {"link": "https://ad.example/x/", "img": "//cdn.a.example/2.jpg"}]}
        view = H.page_view(H.json_page(json.dumps(nested), url), url)
        self.assertEqual([(t["kind"], t["url"]) for t in view["tiles"]][0], ("page", "https://a.example/g/1/"))
        self.assertNotIn("ad.example", H.json_page(json.dumps(nested), url))      # чужие сайты не открываем
        self.assertIn('<a href="/g/5/">', H.json_page(json.dumps({"html": '<a href="/g/5/"><img src="/5.jpg"></a>'}), url))
        for empty in ("[]", "{}", '{"a": 1}', "[" * 5000, "{нет", '["x"]'):
            self.assertIsNone(H.json_page(empty, url))

    def test_link_without_new_photos_gives_way_only_when_others_wait(self):
        base, _asked = self.site(300, lambda n: f'<a href="/tag/x/page/{n + 1}/">{n + 1}</a>')
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            self.known(out, base, 300)
            self.assertEqual(self.harvest(base + "/tag/x/", out, patience=1e-9, waiting=lambda: True)["later"], 1)
            self.assertNotIn("later", self.harvest(base + "/tag/x/", out, patience=1e-9, waiting=lambda: False))


class TasteGateTests(unittest.TestCase):
    """Модель решает до скачивания: некрасивое не сохраняется, слабые галереи не открываются."""

    @classmethod
    def setUpClass(cls):
        cls.hits, cls.sizes = [], {}
        hits = cls.hits

        def picture(seed, red, size):
            rnd = random.Random(seed)
            tone = (200, 90, 40) if red else (40, 90, 200)
            img = Image.new("RGB", (6, 6))
            img.putdata([tuple(max(0, min(255, c + rnd.randint(-40, 40))) for c in tone) for _ in range(36)])
            img = Image.blend(img.resize((640, 700), Image.Resampling.BICUBIC),
                              Image.effect_noise((640, 700), 60).convert("RGB"), 0.25).resize(size)
            out = io.BytesIO()
            img.save(out, "JPEG", quality=85)
            return out.getvalue()

        class Handler(http.server.BaseHTTPRequestHandler):
            def log_message(self, *_):
                pass

            def do_GET(self):
                hits.append(self.path)
                kind, body = "text/html", b""
                name = re.match(r"/(f|s|c)/(\d+)(?:_(\d+))?\.jpg$", self.path)
                if name:
                    where, gallery, frame = name[1], int(name[2]), int(name[3] or 0)
                    red = gallery % 2 == 0 and (where == "c" or frame % 3 != 2)       # в хороших галереях треть кадров синяя
                    kind = "image/jpeg"
                    body = picture(f"{gallery}_{frame}", red, (640, 700) if where == "f" else (160, 175))
                elif self.path.startswith("/tag/x/"):
                    body = "".join(f'<a href="/gallery/{i}/"><img src="/c/{i}.jpg"></a>' for i in range(8)).encode()
                elif self.path.startswith("/gallery/"):
                    g = self.path.split("/")[2]
                    body = "".join(f'<a href="/f/{g}_{i}.jpg"><img src="/s/{g}_{i}.jpg"></a>' for i in range(6)).encode()
                else:
                    self.send_error(404)
                    return
                self.send_response(200)
                self.send_header("Content-Type", kind)
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

        cls.server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        threading.Thread(target=cls.server.serve_forever, daemon=True).start()
        cls.url = f"http://127.0.0.1:{cls.server.server_address[1]}/tag/x/"

    @classmethod
    def tearDownClass(cls):
        cls.server.shutdown()
        cls.server.server_close()

    def collect(self, out, taste, **kw):
        self.hits.clear()
        options = {"max_photos": 100, "delay": 0, "min_side": 300, "min_bytes": 1000, "allow_local": True,
                   "log": lambda *_: None, "tags": True, "exact_tag": True, "per_tag": 0, "max_tags": 0, "taste": taste, **kw}
        return H.harvest(self.url, out, **options)

    def test_only_tasty_photos_are_downloaded(self):
        for workers in (1, 4):
            with self.subTest(workers=workers), tempfile.TemporaryDirectory() as tmp:
                judge = RedJudge()
                taste = H.Taste(judge, 6, 4)
                stats = self.collect(Path(tmp), taste, workers=workers)
                self.assertEqual(stats["saved"], 16)                             # 4 красные галереи по 4 красных кадра
                self.assertEqual(judge.kept, 16)
                opened = {h for h in self.hits if h.startswith("/gallery/")}
                self.assertEqual(opened, {f"/gallery/{i}/" for i in (0, 2, 4, 6)})     # слабые галереи не открывались
                full = {h for h in self.hits if h.startswith("/f/")}
                self.assertEqual(len(full), 16)                                  # и полные версии слабых кадров не качались
                self.assertEqual(stats["refused"], 4 + 8)
                rows = [json.loads(x) for x in (Path(tmp) / H.MANIFEST).read_text(encoding="utf-8").splitlines()]
                self.assertTrue(all(r["score"] == 9.0 for r in rows))
                self.assertFalse((Path(tmp) / "dry_tags.json").exists())         # «не понравилось» не значит «всё скачано»
                self.collect(Path(tmp), taste, workers=workers)                  # отвергнутое второй раз не смотрим
                self.assertFalse([h for h in self.hits if h[:3] in ("/c/", "/s/", "/f/") and int(re.findall(r"\d+", h)[0]) % 2])

    def test_photo_seen_on_its_preview_is_not_looked_at_twice(self):
        class Judge(RedJudge):
            def __init__(self):
                super().__init__()
                self.looks, self.borrowed = [], []

            def measure(self, data):
                self.looks.append(Image.open(io.BytesIO(data)).size)
                return self.score(data), {"v": hash(data)}

            def again(self, data, found):
                self.borrowed.append(found)
                return self.score(data), found[1]
        for workers in (1, 4):
            with self.subTest(workers=workers), tempfile.TemporaryDirectory() as tmp:
                judge = Judge()
                stats = self.collect(Path(tmp), H.Taste(judge, 6, 4), workers=workers)
                self.assertEqual((stats["saved"], judge.kept, len(judge.borrowed)), (16, 16, 16))
                self.assertEqual({size for size in judge.looks}, {(160, 175)})       # полное фото нейросеть второй раз не смотрит
                self.assertEqual(stats["looked"], 8 + 24)                            # обложки и кадры, каждый один раз
                self.assertEqual({found[0] for found in judge.borrowed}, {9.0})

    def test_preview_that_shows_another_frame_does_not_decide_for_the_photo(self):
        taste = H.Taste(mock.Mock(crowd=1, again=lambda data, found: (found[0], None), measure=lambda data: (1.0, None)), 6, 4)
        rnd = random.Random(5)
        photo = Image.new("RGB", (6, 7))
        photo.putdata([tuple(rnd.randrange(256) for _ in range(3)) for _ in range(42)])
        photo = photo.resize((900, 1050), Image.Resampling.BICUBIC)

        def jpeg(img):
            out = io.BytesIO()
            img.save(out, "JPEG", quality=90)
            return out.getvalue()
        full, small = jpeg(photo), taste.preview(jpeg(photo.resize((180, 210))), (9.0, None))
        self.assertEqual(taste.look(full, before=small), (True, 9.0))
        cut = taste.preview(jpeg(photo.crop((0, 75, 900, 975)).resize((200, 200))), (9.0, None))      # обрезано в квадрат
        other = taste.preview(jpeg(photo.rotate(180).resize((180, 210))), (9.0, None))
        for wrong in (cut, other, None):
            self.assertEqual(taste.look(full, before=wrong)[1], 1.0)
        self.assertIsNone(taste.preview(jpeg(photo.resize((120, 140))), (9.0, None)))                 # мелкое: нужен второй взгляд
        self.assertEqual(taste.reused, 1)

    def test_liked_shoot_is_taken_whole_and_checked_now_and_then(self):
        for workers in (1, 4):
            with self.subTest(workers=workers), tempfile.TemporaryDirectory() as tmp:
                judge = RedJudge()
                taste = H.Taste(judge, 6, 4, bulk=True)
                stats = self.collect(Path(tmp), taste, workers=workers)
                plain = self.collect(Path(tmp) / "plain", H.Taste(RedJudge(), 6, 4), workers=workers)
                shoots = lambda place: {json.loads(line)["page"] for line in (place / H.MANIFEST).read_text().splitlines()}
                self.assertEqual(shoots(Path(tmp)), shoots(Path(tmp) / "plain"))      # съёмки те же, ни одной чужой
                self.assertEqual((stats["saved"], plain["saved"]), (24, 16))          # цена скорости: и слабые кадры из них
                self.assertGreater(stats["trusted"], 0)
                self.assertLess(stats["looked"], plain["looked"])
                self.assertEqual(judge.kept + stats["trusted"], stats["saved"])
                self.assertEqual(set(taste.checks), {True})                           # после взятых без просмотра пятый кадр понравился
                rows = [json.loads(line) for f in Path(tmp).glob("*.jsonl") if f.name == H.MANIFEST for line in f.read_text().splitlines()]
                self.assertEqual(sum("score" not in row for row in rows), stats["trusted"])     # балл им поставит панель

    def test_checks_become_rarer_while_they_almost_always_please(self):
        taste = H.Taste(None, 6, 4, bulk=True)
        usual = (taste.BULK, taste.BULK_MOST)
        for _ in range(taste.SURE_FROM - 1):
            taste.checked(True)
        self.assertEqual(taste.steps(), usual)
        taste.checked(True)
        self.assertEqual(taste.steps(), (usual[0] * 2, usual[1] * 2))
        for _ in range(3):
            taste.checked(False)
        self.assertEqual(taste.steps(), usual)

    def test_uneven_shoots_are_no_longer_taken_without_a_look(self):
        with tempfile.TemporaryDirectory() as tmp:
            memory = Path(tmp) / "checks.json"
            taste = H.Taste(RedJudge(), 6, 4, bulk=True, memory=memory)
            for n in range(40):
                taste.checked(n % 3 > 0)                                      # хорош только каждый второй-третий кадр после понравившегося
            self.assertEqual(taste.steps(), (0, 0))
            again = H.Taste(RedJudge(), 6, 4, bulk=True, memory=memory)
            self.assertEqual(again.steps(), (0, 0))                           # следующий сбор это помнит
            stats = self.collect(Path(tmp) / "a", again)
            self.assertEqual((stats["trusted"], stats["saved"]), (0, 16))     # смотрит каждый, слабых кадров нет
            self.assertNotEqual(list(again.checks), list(taste.checks))       # но следит дальше: ровные съёмки вернут доверие
            memory.write_text("{обрыв", encoding="utf-8")
            self.assertEqual(H.Taste(None, 6, 4, bulk=True, memory=memory).steps(), (taste.BULK, taste.BULK_MOST))

    def test_shoot_that_stops_pleasing_is_looked_at_again(self):
        class Fading(RedJudge):                                               # обложка нравится, а кадры нет
            def score(self, data, keep=True):
                self.seen = getattr(self, "seen", 0) + 1
                with Image.open(io.BytesIO(data)) as img:
                    return 9.0 if self.seen == 1 or min(img.size) > 400 else 1.0
        with tempfile.TemporaryDirectory() as tmp:
            taste = H.Taste(Fading(), 6, 4, bulk=True)
            stats = self.collect(Path(tmp), taste, max_photos=5)
            self.assertEqual(set(taste.checks), {False})
            self.assertLessEqual(stats["saved"], H.Taste.BULK)                # больше запаса не взяли
            self.assertGreater(stats["refused"], 0)

    def test_harvest_stops_before_the_phone_is_full(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(H.shutil, "disk_usage", return_value=mock.Mock(free=1e9)):
            stats = self.collect(Path(tmp), None)
            self.assertEqual((stats["saved"], stats["full"]), (0, 1))

    def test_clock_tells_what_the_lanes_were_waiting_for(self):
        shared = H.RunShared()

        class Slow(RedJudge):
            def score(self, data, keep=True):
                time.sleep(0.02)
                return super().score(data, keep)
        with tempfile.TemporaryDirectory() as tmp, shared.clock.lane():
            stats = self.collect(Path(tmp), H.Taste(Slow(), 6, 4), shared=shared)
            got = shared.clock.read()
        self.assertEqual((got["lanes"], shared.clock.read()["lanes"]), (1, 0))
        self.assertGreaterEqual(got["judge"], round(0.02 * stats["looked"] - 0.05, 1))
        self.assertGreaterEqual(got["wall"], got["judge"] + got["site"] - 0.1)
        (asked, _pause, _answer, size, _body), = shared.pace.net.values()
        self.assertGreater(asked, stats["saved"])
        self.assertGreater(size, 30_000)

    def test_links_are_checked_before_they_are_used(self):
        base = self.url.split("/tag/")[0]
        check = lambda url: H.probe(H.Fetcher(0, True, timeout=5.0), url)
        good = check(self.url)
        self.assertEqual(good["mark"], "warn")                # фото 640×700: из тегов берём от 800
        self.assertIn("превью на странице 8, фото 640×700", good["text"])
        with mock.patch.object(H, "image_size", side_effect=lambda _f, url, _p, light=False: (200, 220) if light else (1200, 1800)):
            self.assertEqual(check(self.url)["mark"], "ok")
        with mock.patch.object(H, "image_size", return_value=(320, 180)):
            self.assertIn("похоже, там видео", check(self.url)["text"])
        self.assertIn("ошибка 404", check(base + "/nope/")["text"])
        self.assertIn("не вижу превью", check(base + "/f/0_0.jpg")["text"])
        with mock.patch.object(H.Fetcher, "allowed", return_value=False):
            self.assertIn("robots.txt", check(self.url)["text"])
        self.assertEqual(H.probe(H.Fetcher(0, False), self.url)["mark"], "bad")        # домашнюю сеть не трогаем

    def test_search_stops_when_nothing_fits_the_taste(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(RedJudge, "score", return_value=5.0):
            stats = self.collect(Path(tmp), H.Taste(RedJudge(), 9, 4))
            self.assertEqual((stats["saved"], stats["looked"]), (0, 8))
        self.assertEqual(H.Taste(RedJudge(), 9, 4).look(b"broken"), (True, None))    # не смогла оценить: берём

    def test_a_third_of_downloads_are_trials_just_below_the_gate(self):
        taste = H.Taste(RedJudge(), 6, 4)
        rnd = random.Random(2)
        taken = []
        for _ in range(4000):
            score = rnd.uniform(0, 8)
            taste.judge.score = lambda data, keep=True, score=score: score
            if taste.look(b"")[0]:
                taken.append(score)
        self.assertTrue(all(score >= 5 for score in taken))
        self.assertAlmostEqual(sum(score < 6 for score in taken) / len(taken), 0.3, delta=0.03)
        poor = H.Taste(RedJudge(), 6, 4)                 # вкусного нет совсем: пробы не превращаются в поток середнячков
        poor.judge.score = lambda data, keep=True: 5.5
        self.assertEqual(sum(poor.look(b"")[0] for _ in range(100)), H.Taste.TRY_START)
        self.assertEqual([poor.look(b"", 1.0)[0], H.Taste(poor.judge, 7, 4).look(b"", 1.0)[0]], [True, False])

    def test_harvest_goes_on_without_a_working_judge(self):
        with tempfile.TemporaryDirectory() as tmp:
            conf = Path(tmp) / "judge.json"
            conf.write_text(json.dumps({"panel": str(Path(tmp) / "нет.py"), "gate": 6}), encoding="utf-8")
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                code = H.main([self.url, "--allow-local", "--delay", "0.2", "--speed", "max", "--root", tmp, "--max", "3",
                               "--min-side", "300", "--judge", str(conf)])
            self.assertEqual(code, 0)
            self.assertIn("качаю без него", out.getvalue())
            self.assertEqual(len(list((Path(tmp) / "Harvest").rglob("*.jpg"))), 3)


class SmartCrawlTests(unittest.TestCase):
    """Сборщик с моделью: лучшие галереи первыми, скучные бросает, забракованное показывает, смотрит параллельно сети."""

    @classmethod
    def setUpClass(cls):
        cls.hits, cls.pause = [], [0.0]
        hits, pause = cls.hits, cls.pause

        class Handler(http.server.BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"

            def log_message(self, *_):
                pass

            def do_GET(self):
                hits.append(self.path)
                kind, body, code = "text/html", b"", 200
                name = re.match(r"/(f|s)/(\d+)_(\d+)\.jpg$", self.path)
                if name:
                    time.sleep(pause[0])
                    kind, body = "image/jpeg", cls.photo(int(name[2]), int(name[3]), name[1] == "s")
                elif self.path == "/tags/":
                    body = b'<a href="/tag/x/">Beach</a> <a href="/tag/y/">Red Car</a>'
                elif self.path == "/tag/x/":
                    body = "".join(f'<a href="/gallery/{i}/"><img src="/s/{i}_0.jpg"></a>' for i in range(8)).encode()
                elif self.path.startswith("/gallery/"):
                    g = self.path.split("/")[2]
                    body = ('<a href="/tag/red-car/">Red car</a>' + "".join(
                        f'<a href="/f/{g}_{i}.jpg"><img src="/s/{g}_{i}.jpg"></a>' for i in range(1, 11))).encode()
                else:
                    code = 404
                self.send_response(code)
                self.send_header("Content-Type", kind)
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

        cls.server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        cls.server.daemon_threads = True
        threading.Thread(target=cls.server.serve_forever, daemon=True).start()
        cls.base = f"http://127.0.0.1:{cls.server.server_address[1]}"

    @classmethod
    def tearDownClass(cls):
        cls.server.shutdown()
        cls.server.server_close()

    # яркость красного = балл: обложка (кадр 0) и кадры галереи. Галерея 2 обманывает обложкой.
    COVERS = [3, 6, 9, 3, 7, 9, 3, 8]
    FRAMES = [9, 9, 2, 9, 9, 9, 9, 9]

    @classmethod
    @functools.lru_cache(maxsize=None)
    def photo(cls, gallery, frame, small):
        rnd = random.Random(gallery * 100 + frame)
        value = cls.FRAMES[gallery] if frame else cls.COVERS[gallery]
        img = Image.new("RGB", (7, 7))
        img.putdata([(value * 25, rnd.randrange(256), rnd.randrange(256)) for _ in range(49)])
        img = img.resize((640, 700), Image.Resampling.BICUBIC)
        if small:
            img.thumbnail((200, 220))
        out = io.BytesIO()
        img.save(out, "JPEG", quality=92)
        return out.getvalue()

    def taste(self, tmp, slow=0.0):
        judge = RedJudge()

        def score(data, keep=True):
            time.sleep(slow)
            with Image.open(io.BytesIO(data)) as img:
                red = img.convert("RGB").resize((1, 1), Image.Resampling.BOX).getpixel((0, 0))[0]
            judge.last = {"red": red}
            return red / 25
        judge.score = score
        return H.Taste(judge, 6.5, 0, H.Rejected(Path(tmp) / "refused"))

    def collect(self, tmp, taste, **kw):
        self.hits.clear()
        options = {"max_photos": 100, "delay": 0, "min_side": 300, "min_bytes": 1000, "allow_local": True, "tags": True,
                   "log": lambda *_: None, "exact_tag": True, "per_tag": 0, "max_tags": 0, "shared": H.RunShared(),
                   "workers": 2, "taste": taste, **kw}
        return H.harvest(self.base + "/tag/x/", Path(tmp) / "site", **options)

    def rejected(self, tmp):
        return [json.loads(line) for line in (Path(tmp) / "refused" / "list.jsonl").read_text("utf-8").splitlines()]

    def test_best_covers_first_and_a_boring_gallery_is_left(self):
        with tempfile.TemporaryDirectory() as tmp:
            stats = self.collect(tmp, self.taste(tmp))
            opened = [h for h in dict.fromkeys(self.hits) if h.startswith("/gallery/")]
            self.assertEqual(set(opened[:2]), {"/gallery/2/", "/gallery/5/"})    # обложки на 9 баллов
            self.assertEqual(stats["saved"], 4 * 10)     # галереи 1, 4, 5 и 7; у 2 хороша только обложка

    def test_two_galleries_of_a_tag_are_the_best_two(self):
        with tempfile.TemporaryDirectory() as tmp:
            self.collect(tmp, self.taste(tmp), per_tag=2)
            opened = {h for h in self.hits if h.startswith("/gallery/")}
            self.assertEqual(opened, {"/gallery/2/", "/gallery/5/"})

    def test_refused_photos_can_be_looked_through_later(self):
        with tempfile.TemporaryDirectory() as tmp:
            self.collect(tmp, self.taste(tmp))
            rows = self.rejected(tmp)
            self.assertTrue({"gallery", "photo"} <= {r["kind"] for r in rows}, rows)
            self.assertTrue(all((Path(tmp) / "refused" / r["f"]).is_file() and r["url"].startswith("http") for r in rows))
            boring = [r for r in rows if "/f/2_" in r["url"]]
            self.assertEqual(len(boring), H.BORING)      # шесть кадров мимо: остальные четыре уже не смотрим
            with mock.patch.object(H.Rejected, "KEEP", 3):
                H.Rejected(Path(tmp) / "refused")
            self.assertEqual(len(self.rejected(tmp)), 3)
            self.assertEqual(len(list((Path(tmp) / "refused").glob("*.jpg"))), 3)

    def test_model_looks_while_the_site_is_loading(self):
        self.addCleanup(self.pause.__setitem__, 0, 0.0)
        self.pause[0] = 0.15
        for g in range(8):
            for i in range(11):
                self.photo(g, i, True), self.photo(g, i, False)      # чтобы мерить сборщик, а не рисование
        spent = []
        for early in (-1, H.Taste.EARLY):           # -1: наперёд ничего не смотрит
            with tempfile.TemporaryDirectory() as tmp, mock.patch.object(H.Taste, "EARLY", early):
                started = time.monotonic()
                self.assertEqual(self.collect(tmp, self.taste(tmp, 0.1), max_photos=15, workers=4)["saved"], 15)
                spent.append(time.monotonic() - started)
        self.assertLess(spent[1], spent[0] * 0.9, spent)

    def test_judge_looks_at_several_photos_at_once(self):
        now, most, lock = [], [], threading.Lock()

        class Crowd:
            crowd, last = 3, None

            def measure(self, data):
                with lock:
                    now.append(data)
                    most.append(len(now))
                time.sleep(0.05)
                with lock:
                    now.remove(data)
                return 9.0, data

            def keep(self):
                kept.append(self.last)
        kept, taste = [], H.Taste(Crowd(), 6, 4)
        photos = [bytes([n]) for n in range(8)]
        for data in photos[:4]:
            taste.warm(data)
        threads = [threading.Thread(target=lambda d=d: (taste.look(d), taste.saved())) for d in photos]
        for thread in threads:
            thread.start()
        for thread in threads:
            thread.join()
        taste.close()
        self.assertEqual(max(most), 3)                       # не больше, чем выбрано на этом телефоне
        self.assertEqual(sorted(kept), photos)               # и векторы не перепутаны
        self.assertEqual(taste.count, 8)

    def test_each_thread_keeps_the_vector_of_its_own_photo(self):
        kept = []
        judge = RedJudge()
        judge.score = lambda data, keep=True: setattr(judge, "last", data) or 9.0
        judge.keep = lambda: kept.append(judge.last)
        taste = H.Taste(judge, 6, 4)
        looked, go = threading.Event(), threading.Event()

        def other():
            taste.look(b"first")
            looked.set()
            go.wait(5)
            taste.saved()
        thread = threading.Thread(target=other)
        thread.start()
        looked.wait(5)
        taste.look(b"second")
        go.set()
        thread.join()
        taste.saved()
        self.assertEqual(kept, [b"first", b"second"])

    def test_near_misses_are_looked_at_again_sooner(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            seen = H.Seen(out, out, True)
            seen.add("http://a/near.jpg", "taste", 5.6, near=True)
            seen.add("http://a/far.jpg", "taste", 2.0)
            old = time.time() + 6 * 86400
            with mock.patch.object(H.time, "time", return_value=old):
                later = H.Seen(out, out, True)
            self.assertEqual([later.why("http://a/near.jpg"), later.why("http://a/far.jpg")], ["", "taste"])

    def test_addresses_of_tags_are_remembered(self):
        with tempfile.TemporaryDirectory() as tmp:
            self.collect(tmp, None)
            links = json.loads((Path(tmp) / "site" / H.TAG_LINKS).read_text("utf-8"))
            self.assertEqual(links["red car"], self.base + "/tag/red-car/")


class InstantDuplicateTests(unittest.TestCase):
    """Дубли пропускаются сразу: по памяти адресов и по превью, без полного скачивания."""

    @classmethod
    def setUpClass(cls):
        cls.hits, cls.connections, cls.cut, cls.drop = [], [0], set(), [False]
        hits, connections, cut, drop = cls.hits, cls.connections, cls.cut, cls.drop

        class Handler(http.server.BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"

            def setup(self):
                super().setup()
                connections[0] += 1

            def log_message(self, *_):
                pass

            def do_GET(self):
                hits.append(self.path)
                path, kind, body = self.path.split("?")[0], "text/html", b""
                name = re.match(r"/(f|s)/(\d+)_(\d+)\.jpg$", path)
                if name:
                    kind, body = "image/jpeg", cls.photo(int(name[2]), int(name[3]), name[1] == "s")
                elif path == "/tag/x/":
                    body = "".join(f'<a href="/gallery/{i}/"><img src="/s/{i}_0.jpg"></a>' for i in range(8)).encode()
                elif path.startswith("/gallery/"):
                    g = path.split("/")[2]                       # адреса с подписью: при каждом заходе новые
                    body = "".join(f'<a href="/f/{g}_{i}.jpg?sig={len(hits)}"><img src="/s/{g}_{i}.jpg"></a>'
                                   for i in range(1, 7)).encode()
                elif path == "/moved":
                    self.send_response(302)
                    self.send_header("Location", "/tag/x/")
                    self.send_header("Content-Length", "0")
                    self.end_headers()
                    return
                else:
                    self.send_response(404)
                    self.send_header("Content-Length", "0")
                    self.end_headers()
                    return
                self.send_response(200)
                self.send_header("Content-Type", kind)
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body[:100] if path in cut else body)
                self.close_connection = path in cut or drop[0]

        cls.server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        cls.server.daemon_threads = True
        threading.Thread(target=cls.server.serve_forever, daemon=True).start()
        cls.base = f"http://127.0.0.1:{cls.server.server_address[1]}"

    @classmethod
    def tearDownClass(cls):
        cls.server.shutdown()
        cls.server.server_close()

    def setUp(self):
        self.addCleanup(H.load_known, None)
        self.addCleanup(self.drop.__setitem__, 0, False)
        self.addCleanup(self.cut.clear)
        self.hits.clear()

    @staticmethod
    def photo(gallery, frame, small=False):
        rnd = random.Random(gallery * 100 + frame)
        img = Image.new("RGB", (7, 7))
        img.putdata([tuple(rnd.randrange(256) for _ in range(3)) for _ in range(49)])
        img = img.resize((640, 700), Image.Resampling.BICUBIC)
        if small:
            img.thumbnail((200, 220))
        out = io.BytesIO()
        img.save(out, "JPEG", quality=85)
        return out.getvalue()

    def collect(self, out, taste=True, **kw):
        self.hits.clear()
        judge = RedJudge()
        judge.score = lambda data, keep=True: 9.0
        options = {"max_photos": 100, "delay": 0, "min_side": 300, "min_bytes": 1000, "allow_local": True, "tags": True,
                   "log": lambda *_: None, "exact_tag": True, "per_tag": 0, "max_tags": 0, "shared": H.RunShared(),
                   "taste": H.Taste(judge, 6, 4) if taste else None, **kw}
        return H.harvest(self.base + "/tag/x/", out, **options)

    def know(self, tmp, photos):
        marks = [f"{H.gallery_hash(Image.open(io.BytesIO(self.photo(*p)))):016x}" for p in photos]
        path = Path(tmp) / "known.txt"
        path.write_text("\n".join(marks), encoding="utf-8")
        self.assertEqual(H.load_known(str(path)), len(marks))

    def test_fast_lookup_gives_the_same_answers_as_comparing_with_everything(self):
        rnd = random.Random(1)
        values = [rnd.getrandbits(64) for _ in range(500)]
        for limit in (4, 6):
            near = H.Near(limit, values)
            for _ in range(600):
                value = rnd.choice(values)
                for bit in rnd.sample(range(64), rnd.randint(0, 9)):
                    value ^= 1 << bit
                self.assertEqual(near.has(value), any(bin(value ^ v).count("1") <= limit for v in values))

    def test_photos_you_have_are_recognised_by_preview(self):
        for workers in (1, 4):
            with self.subTest(workers=workers), tempfile.TemporaryDirectory() as tmp:
                # галерея 0 известна по обложке, из галереи 1 у вас три первых кадра, из галереи 2 один
                self.know(tmp, [(0, 0), (1, 1), (1, 2), (1, 3), (2, 2)])
                stats = self.collect(Path(tmp) / "site", workers=workers)
                self.assertNotIn("/gallery/0/", self.hits)
                full = {h.split("?")[0] for h in self.hits if h.startswith("/f/")}
                if workers == 1:                         # с загрузкой наперёд пара лишних кадров могла успеть начаться
                    self.assertFalse([h for h in full if h.startswith("/f/1_")])     # три дубля подряд: галерея ваша
                self.assertFalse(full & {"/f/1_1.jpg", "/f/1_2.jpg", "/f/1_3.jpg"})
                self.assertNotIn("/f/2_2.jpg", full)
                self.assertIn("/f/2_3.jpg", full)
                self.assertEqual(stats["saved"], 5 + 5 * 6)

    def test_duplicates_are_not_downloaded_again_by_the_next_harvest(self):
        for taste in (True, False):
            with self.subTest(taste=taste), tempfile.TemporaryDirectory() as tmp:
                self.know(tmp, [(2, 2), (3, 4)])
                out = Path(tmp) / "site"
                self.assertEqual(self.collect(out, taste, max_photos=20)["saved"], 20)
                self.collect(out, taste)
                third = self.collect(out, taste)
                self.assertEqual(third["saved"], 0)
                self.assertFalse([h for h in self.hits if h.startswith("/f/")])      # ни одного полного фото повторно
                self.assertGreater(third["skipped"], 0)

    def test_connection_is_reused_and_survives_the_site_closing_it(self):
        fetcher = H.Fetcher(0, True)
        fetcher.retry_scale = 0
        self.connections[0] = 0
        for i in range(1, 5):
            self.assertTrue(fetcher.image(f"{self.base}/f/1_{i}.jpg", None)[0].startswith(b"\xff\xd8"))
        self.assertEqual(self.connections[0], 1)
        self.drop[0] = True                              # сайт молча закрывает соединение после ответа
        for i in range(1, 5):
            self.assertTrue(fetcher.image(f"{self.base}/f/2_{i}.jpg", None)[0].startswith(b"\xff\xd8"))
        self.drop[0] = False
        self.assertIn("/gallery/0/", fetcher.page(self.base + "/moved"))
        with self.assertRaises(H.urllib.error.HTTPError) as caught:
            fetcher.page(self.base + "/none")
        self.assertEqual(caught.exception.code, 404)
        self.cut.add("/f/3_1.jpg")
        with self.assertRaises(OSError):                 # половина фото фотографией не считается
            fetcher.image(self.base + "/f/3_1.jpg", None)
        fetcher.close()

    def test_every_site_has_its_own_pause_and_previews_wait_less(self):
        fetcher = H.Fetcher(0.4, True)
        other = self.base.replace("127.0.0.1", "localhost")

        def spent(calls):
            started = time.monotonic()
            for url, light in calls:
                fetcher.image(url, None, light=light)
            return time.monotonic() - started
        small, big = self.base + "/s/1_1.jpg", self.base + "/f/1_1.jpg"
        self.assertLess(spent([(big, False), (other + "/f/1_1.jpg", False)]), 0.35)
        time.sleep(0.4)
        self.assertGreaterEqual(spent([(big, False), (big, False)]), 0.4)
        time.sleep(0.4)
        self.assertLess(spent([(small, True)] * 3), 0.38)
        fetcher.pace.crawl[self.base.split("//")[1]] = 0.4     # сайт сам назвал паузу: соблюдаем полностью
        time.sleep(0.4)
        self.assertGreaterEqual(spent([(small, True)] * 2), 0.4)
        fetcher.close()


class SiteMapTests(unittest.TestCase):
    """Карта сайта: новые съёмки видно сразу, списки листать не нужно."""
    WORDS = ("red", "beach", "office", "garden")

    def setUp(self):
        self.asked, self.gone, self.sitemap, self.packed = [], set(), True, False
        names = self.names = [f"{self.WORDS[n % 4]}-look-{1000 + n}" for n in range(60)]
        test = self

        class Site(http.server.BaseHTTPRequestHandler):
            def do_GET(self):
                path, kind, body = self.path, "text/html", None
                test.asked.append(path)
                gallery, photo = re.fullmatch(r"/gallery/(\w+)-look-(\d+)/", path), re.fullmatch(r"/([ft])/(\d+)_(\d)\.jpg", path)
                if path == "/robots.txt":
                    body, kind = f"User-agent: *\nDisallow: /gallery/garden-look-1003/\nSitemap: {test.base}/index.xml".encode(), "text/plain"
                elif path == "/index.xml" and test.sitemap:
                    body = (f"<sitemapindex><sitemap><loc>{test.base}/tags-1.xml</loc></sitemap><sitemap><loc>{test.base}/videos.xml</loc></sitemap>"
                            f"<sitemap><loc>{test.base}/posts-1.xml.gz</loc></sitemap></sitemapindex>").encode()
                elif path == "/posts-1.xml.gz":
                    urls = [*(f"/gallery/{name}/" for name in names), "/gallery/school-look-1900/", "/video/clip-1/"]
                    body = gzip.compress(("<urlset>" + "".join(f"<url><loc><![CDATA[{test.base}{u}]]></loc><lastmod>2026-01-{n % 28 + 1:02}T00:00:00Z</lastmod></url>"
                                                                for n, u in enumerate(urls)) + "</urlset>").encode())
                elif path == "/tags-1.xml":
                    body = ("<urlset>" + "".join(f"<url><loc>{test.base}/tag/t{n}/</loc></url>" for n in range(80)) + "</urlset>").encode()
                elif path == "/tag/t1/":
                    body = ("".join(f'<a href="/gallery/{name}/"><img src="/t/{name[-4:]}_0.jpg"></a>' for name in names[:12])
                            + "".join(f'<a href="/tag/t1/page/{n}/">{n}</a>' for n in (2, 3, 9))).encode()
                elif gallery and gallery[2] not in test.gone:
                    body = "".join(f'<a href="/f/{gallery[2]}_{k}.jpg"><img src="/t/{gallery[2]}_{k}.jpg"></a>' for k in range(1, 5)).encode()
                elif photo:
                    good, rnd = int(photo[2]) % 4 == 0, random.Random(path[3:])      # нравятся съёмки со словом red
                    image = Image.new("RGB", (48, 56))
                    image.putdata([tuple(v + rnd.randrange(50) for v in ((200, 60, 20) if good else (20, 60, 200))) for _ in range(48 * 56)])
                    out = io.BytesIO()
                    image.resize((60, 70) if photo[1] == "t" else (600, 700), Image.Resampling.BICUBIC).save(out, "JPEG", quality=92)
                    body, kind = out.getvalue(), "image/jpeg"
                if body is None:
                    return self.send_error(404)
                self.send_response(200)
                self.send_header("Content-Type", kind)
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

            def log_message(self, *_):
                pass
        server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Site)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        self.base = f"http://127.0.0.1:{server.server_port}"
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.folder = self.root / "Harvest" / H.safe_name(self.base.split("//")[1])
        self.folder.mkdir(parents=True)

    def rows(self, name, rows):
        with (self.folder / name).open("a", encoding="utf-8") as handle:
            handle.writelines(json.dumps(row) + "\n" for row in rows)

    def have(self, numbers, **more):
        self.rows(H.MANIFEST, [{"page": f"{self.base}/gallery/{self.names[n]}/", "url": f"{self.base}/f/{1000 + n}_1.jpg", "sha256": str(n),
                                "file": f"site_{n:05}_abcdef12.jpg", **more} for n in numbers])

    def map(self, build=True):
        site = H.SiteMap(self.folder, H.SiteLog(self.folder, self.folder, True))
        if build:
            fetcher = H.Fetcher(0, True)
            site.build(fetcher, self.base + "/#map", lambda *_: None)
            fetcher.close()
        return site

    def run_map(self, **kw):
        shared, args = H.RunShared(), mock.Mock(judge="x", delay=0, allow_local=True, likes=None)
        taste = H.Taste(RedJudge(), 6, 4)
        site, seeds = H.map_seeds(self.base + "/#map", self.folder, shared, args, lambda *_: None)
        stats = H.harvest(self.base + "/#map", self.folder, from_map=seeds, **{
            "max_photos": 500, "delay": 0, "min_side": 300, "min_bytes": 1000, "allow_local": True, "log": lambda *_: None, "tags": True,
            "exact_tag": True, "per_tag": 0, "max_tags": 0, "max_pages": 400, "shared": shared, "taste": taste, **kw})
        site.count()
        return stats, site.info

    def test_map_keeps_only_photo_sets_and_subtracts_what_you_have(self):
        self.have([0, 4, 8])
        self.rows("seen.jsonl", [{"url": f"{self.base}/gallery/{self.names[1]}/", "why": "taste", "ts": time.time()}])
        site = self.map()
        self.assertEqual(len(site.rows), 60)                                       # теги, ролики и запрещённое слово не вошли
        self.assertEqual({k: site.info[k] for k in ("way", "total", "have", "passed", "left")}, {"way": "map", "total": 60, "have": 3, "passed": 1, "left": 56})
        self.assertNotIn("/videos.xml", self.asked)
        again = self.map(build=False)                                              # карта прочитана с диска
        self.assertEqual((again.rows, again.old()), (site.rows, False))
        self.assertTrue(again.old(time.time() + 8 * 86400))

    def test_new_site_without_downloads_is_counted_too(self):
        self.assertEqual(self.map().info["total"], 60)                             # тегов 80, но это списки, а не съёмки

    def test_likely_favourites_come_first_and_some_at_random(self):
        self.have(range(0, 20, 4))
        self.have(range(1, 20, 4))
        site = self.map()
        marks = {f"site_{n:05}_abcdef12.jpg": 1.0 if n % 4 == 0 else 0.0 for n in range(20)}
        first = [link for link, _cover in site.fresh({"marks": marks}, limit=10)]
        self.assertEqual(len(first), 10)
        self.assertGreaterEqual(sum("/red-" in link for link in first), 8)
        self.assertLess(sum("/beach-" in link for link in first[:8]), 2)
        loved = [link for link, _cover in site.fresh({"tags": {"office": 0.9}, "base": 0.2}, limit=10)]
        self.assertGreaterEqual(sum("/office-" in link for link in loved), 8)
        self.assertEqual(len(site.fresh({})), 50)                                  # без подсказок идут все новые

    def test_harvest_goes_straight_to_new_sets_and_does_not_offer_them_again(self):
        self.have(range(0, 40, 4))
        self.gone.add("1040")
        for workers in (1, 4):
            with self.subTest(workers=workers):
                self.asked.clear()
                stats, info = self.run_map(workers=workers)
                if workers == 1:
                    self.assertEqual((stats["saved"], stats["errors"]), (4 * 4, 1))          # 5 новых red, одной на сайте уже нет
                    self.assertEqual(info["frames"][0] / info["frames"][1], 4)
                self.assertFalse([path for path in self.asked if path.startswith("/tag/")])
                self.assertNotIn("/gallery/garden-look-1003/", self.asked)                   # запрет сайта действует и на карту
                self.assertLessEqual(info["left"], 2)                                        # запрещённая и последняя открытая
                self.assertFalse([p for p in self.asked if p.startswith("/gallery/")] and workers == 4 and len(
                    [p for p in self.asked if p.startswith("/gallery/")]) > 2)               # второй раз то же самое не открываем

    def test_site_without_a_list_says_so(self):
        self.sitemap = False
        site = self.map()
        self.assertEqual((site.info["way"], site.rows, site.old()), ("none", {}, False))
        seeds = H.map_seeds(self.base + "/#map", self.folder, H.RunShared(), mock.Mock(judge="", delay=0, allow_local=True, likes=None), lambda *_: None)[1]
        self.assertEqual(seeds, [])

    def test_broken_connection_is_not_taken_for_a_missing_map(self):
        def answer(url, *_args, **_kw):
            if url.endswith("robots.txt"):
                return b"", "text/plain"
            raise urllib.error.HTTPError(url, 503, "busy", {}, None)
        broken = mock.Mock(_get=answer, allowed=lambda url: True)
        site = self.map(build=False)
        site.build(broken, self.base + "/#map", lambda *_: None)
        self.assertEqual((site.info["way"], site.old(), site.old(time.time() + 7200)), ("fail", False, True))      # через час попробуем снова
        good = self.map()
        good.build(broken, self.base + "/#map", lambda *_: None)
        self.assertEqual((len(good.rows), good.info["way"]), (60, "map"))          # прежняя карта цела

    def test_shape_of_the_address_is_learned_from_photos_you_have(self):
        rows = {**{f"/{name}/": ("", "") for name in self.names}, **{f"/model/m{n}/": ("", "") for n in range(90)}}
        self.rows(H.MANIFEST, [{"page": f"{self.base}/{name}/{k}/", "url": f"{self.base}/f/{name}{k}.jpg", "sha256": name + str(k)} for name in self.names[:5] for k in (1, 2)])
        site = self.map(build=False)
        self.assertEqual(len(site.galleries(rows)), 60)
        self.assertEqual(len(site.taken(rows)), 5)                                 # страница кадра лежит глубже съёмки
        numbered = {**{f"/set/{n}/": ("", "") for n in range(50)}, **{f"/set/{n}/{k}/": ("", "") for n in range(50) for k in (1, 2, 3)}}
        self.rows(H.MANIFEST, [{"page": f"{self.base}/set/{n}/{k}/", "url": f"{self.base}/f/s{n}{k}.jpg", "sha256": f"s{n}{k}"} for n in range(5) for k in (1, 2)])
        self.assertEqual(len(self.map(build=False).galleries(numbered)), 50)       # съёмки, а не отдельные кадры

    def test_size_of_one_tag(self):
        self.assertEqual(H.list_size([2, 3, 9], 12), {"last": 9, "per": 12, "sure": True})
        self.assertEqual(H.list_size([2, 3, 4], 12)["sure"], False)
        self.assertEqual(H.list_size([], 12)["last"], 1)
        code = H.main([self.base + "/tag/t1/", self.base + "/#map", "--count", "--root", str(self.root), "--allow-local", "--delay", "0"])
        self.assertEqual(code, 0)
        self.assertEqual({k: H.Marks(self.folder).get(self.base + "/tag/t1/")[k] for k in ("last", "per", "sure")}, {"last": 9, "per": 12, "sure": True})
        self.assertEqual(json.loads((self.folder / H.MAP_INFO).read_text(encoding="utf-8"))["total"], 60)
        self.assertFalse(list(self.folder.glob("*.jpg")))

    def test_program_takes_the_map_link_from_the_list_file(self):
        self.have(n for n in range(60) if n not in (0, 4, 48, 52, 56))             # две новые съёмки видны и на странице тега
        listed, live = self.root / "links.txt", self.root / "live.json"
        listed.write_text(f"{self.base}/#map\n{self.base}/tag/t1/  # любимый\n", encoding="utf-8")
        with mock.patch.dict(H.SPEEDS, {"max": {"delay": 0.0, "workers": 2, "lanes": 2}}):
            code = H.main(["--list", str(listed), "--root", str(self.root), "--allow-local", "--speed", "max", "--max", "400", "--min-side", "300",
                           "--stats", str(live), "--no-filter"])
        self.assertEqual(code, 0)
        links = json.loads(live.read_text(encoding="utf-8"))["by_link"]
        self.assertEqual(set(links), {self.base + "/#map", self.base + "/tag/t1/"})
        self.assertGreaterEqual(links[self.base + "/#map"]["saved"], 3 * 4)
        self.assertEqual(sum(row["saved"] for row in links.values()), 5 * 4)
        starts = {json.loads(line).get("start") for path in self.folder.rglob(H.MANIFEST) for line in path.read_text(encoding="utf-8").splitlines()}
        self.assertIn(self.base + "/#map", starts)                                 # панель увидит, сколько удачных дала карта
        pages = [path for path in self.asked if path.startswith("/gallery/")]
        self.assertEqual(len(pages), len(set(pages)))                              # поток по тегу и поток по карте не открывают одно и то же


class SharedRunTests(unittest.TestCase):
    """Один запуск — одна память на все потоки; второй сбор рядом не запускается."""

    def test_shared_registry_claims_each_gallery_and_photo_once(self):
        shared = H.RunShared()
        self.assertTrue(shared.claim_gallery("A.test", "/g/1/"))
        self.assertFalse(shared.claim_gallery("a.test", "/g/1"))
        self.assertTrue(shared.claim_hash("x"))
        self.assertFalse(shared.claim_hash("x"))
        self.assertTrue(shared.claim_dhash(0b1111))
        self.assertFalse(shared.claim_dhash(0b1110))       # почти то же фото
        self.assertTrue(shared.claim_dhash((1 << 63) | 0xFFFF0000))

    def test_journals_of_a_site_are_read_once_for_all_lanes(self):
        now = time.time()
        with tempfile.TemporaryDirectory() as tmp:
            site, lane = Path(tmp) / "a.test", Path(tmp) / "a.test" / "part2"
            lane.mkdir(parents=True)
            (site / "seen.jsonl").write_text("\n".join(json.dumps(row) for row in (
                {"url": "https://a.test/f/1.jpg?sig=1", "why": "small", "ts": now}, {"url": "https://a.test/f/2.jpg", "why": "junk", "ts": now - 90 * 86400},
                {"url": "https://a.test/f/3.jpg", "why": "taste", "ts": now})) + "\nобрыв{", encoding="utf-8")
            shared, made = H.RunShared(), []
            read = lambda: made.append(1) or H.SiteLog(site, site, True)
            first, second = (H.Seen(folder, site, True, shared.once(("site", str(site)), read)) for folder in (site, lane))
            self.assertEqual(len(made), 1)
            self.assertEqual([first.why(f"https://a.test/f/{n}.jpg?sig=9") for n in (1, 2, 3)], ["small", "", "taste"])
            first.add("https://a.test/f/5.jpg", "dup")
            self.assertEqual(second.why("https://A.test/f/5.jpg?x=2"), "dup")      # соседний поток узнаёт сразу, без чтения файла
            self.assertEqual(H.SiteLog(site, site, False).urls.get(H.url_key("https://a.test/f/3.jpg")), None)

    def test_quick_address_key_is_the_same_as_the_full_one(self):
        def full(url):
            parts = urllib.parse.urlsplit(url)
            if Path(parts.path).suffix.lower() in H.IMAGE_EXT:
                return f"{parts.netloc.lower()}{parts.path}"
            return f"{parts.netloc.lower()}{parts.path.rstrip('/')}?{parts.query}"
        for url in ("https://A.test/f/1.JPG", "https://a.test/f/1.jpg?x=1", "https://a.test", "https://a.test/", "http://a.test:80/tag/x/", "https://a.test/tag/x?page=2",
                    "https://a.test/g/1#top", "https://a.test/f;v=1/2.webp", "/only/path.jpg", "https://a.test/ф/фото.png", "https://a.test//x//"):
            self.assertEqual(H.url_key(url), full(url), url)

    def test_two_lanes_of_one_site_do_not_download_the_same_gallery_twice(self):
        server, _hits = build_preview_site(previews=6)
        base = f"http://127.0.0.1:{server.server_address[1]}"
        try:
            with tempfile.TemporaryDirectory() as tmp:
                with contextlib.redirect_stdout(io.StringIO()):
                    code = H.main([base + "/models/anna", base + "/models/anna?sort=new", "--allow-local",
                                   "--speed", "fast", "--delay", "0.2", "--root", tmp, "--max", "50",
                                   "--min-side", "300", "--stats", str(Path(tmp) / "live.json")])
                self.assertEqual(code, 0)
                files = [f for f in (Path(tmp) / "Harvest").rglob("*.jpg")]
                self.assertEqual(len(files), 12)            # раньше каждая «полоса» качала свою копию
                self.assertFalse((Path(tmp) / "harvest.pid").exists())   # по окончании pid убран
        finally:
            server.shutdown()
            server.server_close()

    def test_second_harvest_refuses_to_start_while_first_is_alive(self):
        import subprocess
        import sys
        fake = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(30)", "neiro_harvest.py"])
        for _ in range(100):                      # дождаться exec: до него в cmdline ещё родитель
            if H.pid_alive(fake.pid):
                break
            time.sleep(0.05)
        try:
            with tempfile.TemporaryDirectory() as tmp:
                (Path(tmp) / "harvest.pid").write_text(str(fake.pid), encoding="utf-8")
                out = io.StringIO()
                with contextlib.redirect_stdout(out):
                    code = H.main(["http://127.0.0.1:9/x", "--allow-local", "--root", tmp,
                                   "--stats", str(Path(tmp) / "harvest_live.json")])
                self.assertEqual(code, 3)
                self.assertIn("Уже идёт другой сбор", out.getvalue())
                self.assertFalse(H.pid_alive(999999999))
        finally:
            fake.kill()
            fake.wait()

    def test_small_target_on_exact_tag_gives_up_sooner(self):
        server, hits = build_preview_site(previews=6)
        base = f"http://127.0.0.1:{server.server_address[1]}"
        try:
            with tempfile.TemporaryDirectory() as tmp:
                H.harvest(base + "/models/anna", Path(tmp) / "o", max_photos=100, delay=0.01, min_side=300,
                          min_bytes=1000, allow_local=True, max_pages=300, log=lambda *_: None)
                pages = []
                H.harvest(base + "/models/anna", Path(tmp) / "o", max_photos=25, delay=0.01, min_side=300,
                          min_bytes=1000, allow_local=True, max_pages=2000, exact_tag=True, tags=True,
                          log=pages.append)
                self.assertLess(len(pages), 200)
        finally:
            server.shutdown()
            server.server_close()


class PreviewClickTests(unittest.TestCase):
    def test_second_run_skips_downloaded_galleries_without_opening_them(self):
        server, hits = build_preview_site(previews=7)
        base = f"http://127.0.0.1:{server.server_address[1]}"
        try:
            with tempfile.TemporaryDirectory() as tmp:
                out = Path(tmp) / "out"
                kw = dict(max_photos=100, delay=0, min_side=300, min_bytes=1000, allow_local=True,
                          max_pages=300, stall_pages=0)
                first = H.harvest(base + "/models/anna", out, log=lambda *_: None, **kw)
                self.assertEqual(first["saved"], 14)
                hits.clear()
                lines = []
                again = H.harvest(base + "/models/anna", out, log=lines.append, **kw)
                self.assertEqual(again["saved"], 0)
                self.assertEqual(again.get("known_galleries"), 7)
                self.assertFalse([h for h in hits if h.startswith("/set/")])
                self.assertTrue(any("скачанных раньше" in str(x) for x in lines))
        finally:
            server.shutdown()
            server.server_close()

    def test_any_preview_page_is_opened_and_only_full_photos_are_saved(self):
        server, hits = build_preview_site()
        base = f"http://127.0.0.1:{server.server_address[1]}"
        try:
            with tempfile.TemporaryDirectory() as tmp:
                out = Path(tmp) / "out"
                lines = []
                stats = H.harvest(base + "/models/anna", out, max_photos=100, delay=0, min_side=300,
                                  min_bytes=1000, allow_local=True, depth=1, max_pages=300,
                                  log=lines.append, stall_pages=0)
                rows = [json.loads(x) for x in (out / H.MANIFEST).read_text(encoding="utf-8").splitlines()]
                self.assertEqual(stats["saved"], 16)
                self.assertTrue(all("/full/" in r["url"] for r in rows), [r["url"] for r in rows][:5])
                self.assertFalse(any(h.startswith("/prev/") or h.startswith("/sp/") for h in hits))
                self.assertTrue(any("превью" in str(x) for x in lines))
        finally:
            server.shutdown()
            server.server_close()



class KeepBestTests(unittest.TestCase):
    def test_only_this_runs_photos_are_pruned_older_ones_stay(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            rows = []
            for i in range(6):
                name = f"p{i}.jpg"
                (out / name).write_bytes(b"x")
                rows.append({"file": name, "url": f"u{i}", "sha256": str(i), "quality": i,
                             "ts": 100.0 if i < 3 else 200.0})
            (out / H.MANIFEST).write_text("\n".join(json.dumps(r) for r in rows) + "\n", encoding="utf-8")
            stats = {}
            H._keep_best(out, None, 1, stats, lambda *_: None, since=150.0)
            self.assertTrue(all((out / f"p{i}.jpg").is_file() for i in range(3)))   # старые на месте
            self.assertEqual(sorted(p.name for p in (out / "_below_top").iterdir()), ["p3.jpg", "p4.jpg"])

class HelperTests(unittest.TestCase):
    """Фильтр мусора, запасные адреса и разбор HTML без сети."""

    def test_flat_graphics_and_banners_are_junk_photos_are_not(self):
        flat = Image.new("RGB", (400, 400), (255, 255, 255))
        self.assertEqual(H.junk_reason(H.image_metrics(flat)), "flat-graphic")
        banner = Image.effect_noise((1000, 200), 80).convert("RGB")
        self.assertEqual(H.junk_reason(H.image_metrics(banner)), "banner-shape")
        from PIL import ImageDraw
        rnd = random.Random(5)
        photo = Image.linear_gradient("L").resize((600, 500)).convert("RGB")
        draw = ImageDraw.Draw(photo)
        for _ in range(60):                       # похоже на реальный кадр: плавные цвета и края
            x, y, r = rnd.randint(0, 560), rnd.randint(0, 460), rnd.randint(20, 90)
            draw.ellipse([x, y, x + r, y + r], fill=tuple(rnd.randint(0, 255) for _ in range(3)))
        self.assertIsNone(H.junk_reason(H.image_metrics(photo)))

    def test_parser_marks_logo_and_icon_urls_by_name_class_and_width(self):
        parser = H.PageParser()
        parser.feed('<img src="/a/site-logo.png"><img class="avatar" src="/a/u1.jpg">'
                    '<img width="48" src="/a/small.jpg"><img src="/a/photo123.jpg">')
        self.assertTrue({"/a/site-logo.png", "/a/u1.jpg", "/a/small.jpg"} <= parser.junk)
        self.assertNotIn("/a/photo123.jpg", parser.junk)

    def test_variants_try_www_and_scheme_but_never_the_original(self):
        found = H.variants("https://example.com/cat")
        self.assertNotIn("https://example.com/cat", found)
        self.assertIn("https://www.example.com/cat", found)
        self.assertIn("http://example.com/cat", found)


class SiteFinderTests(unittest.TestCase):
    """Искатель новых сайтов: маленький «интернет», где сайты ссылаются друг на друга."""

    @classmethod
    def setUpClass(cls):
        sys.path.insert(0, str(ROOT))
        cls.addClassCleanup(sys.path.remove, str(ROOT))
        import neiro_finder
        cls.F = neiro_finder
        local = mock.patch.dict("os.environ", {"NEIRO_TEST_LOCAL": "1"})
        local.start()
        cls.addClassCleanup(local.stop)
        cls.town, cls.hits = {}, []
        for name in ("mine", "good", "closed", "empty", "unsafe", "mine2", "second", "blue"):
            cls.town[name] = cls.serve(name)

    @classmethod
    def serve(cls, name):
        def photo(key, size):
            red = name != "blue" and not key.startswith("b")
            return smooth_red(f"{'mine' if name == 'mine2' else name}{key}", size, red)

        class Handler(http.server.BaseHTTPRequestHandler):
            def log_message(self, *_):
                pass

            def do_GET(self):
                cls.hits.append((name, self.path))
                kind, body = "text/html", cls.page(name, self.path)
                if self.path.endswith(".jpg"):
                    _, size, key = self.path.split("/")
                    kind, body = "image/jpeg", photo(key, (900, 1200) if size == "f" else (225, 300))
                if self.path == "/robots.txt":
                    kind, body = "text/plain", "User-agent: *\nDisallow: " + ("/" if name == "closed" else "/private/")
                if body is None:
                    return self.send_error(404)
                body = body if isinstance(body, bytes) else body.encode()
                self.send_response(200)
                self.send_header("Content-Type", kind)
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)
        server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        cls.addClassCleanup(server.server_close)
        cls.addClassCleanup(server.shutdown)
        return f"http://127.0.0.1:{server.server_port}/"

    @classmethod
    def page(cls, name, path):
        grid = lambda mark: "".join(f'<a href="/f/{mark}{i}.jpg"><img src="/t/{mark}{i}.jpg"></a>' for i in range(20))
        if name == "mine":
            return {"/": '<a href="/links.html">Our friends</a>' + grid("m"),
                    "/links.html": f"""<a href="/out.php?url={urllib.parse.quote(cls.town['good'], safe='')}&x=1">Good pictures</a>
                        <a href="{cls.town['closed']}">c</a><a href="{cls.town['empty']}">e</a><a href="{cls.town['unsafe']}">u</a>
                        <a href="{cls.town['blue']}">b</a><a href="{cls.town['mine2']}">copy</a><a href="https://www.facebook.com/x">fb</a>
                        <a href="https://voyeur-pics.example/">v</a>"""}.get(path)
        if name == "good":
            return {"/": f'<title>Good &amp; fine</title><a href="/tags/">Tags</a><a href="{cls.town["second"]}">Second</a>' + grid("b"),
                    "/tags/": '<a href="/tag/red-dresses/">Red dresses (12)</a><a href="/tag/teen/">teen</a><a href="/tag/cars/">Cars</a>',
                    "/tag/red-dresses/": grid("r"), "/tag/cars/": grid("b"), "/tag/teen/": grid("t")}.get(path)
        if name == "unsafe":
            return "<title>Hidden cam archive</title>" + grid("x") if path == "/" else None
        return ("<p>Привет</p>" if name == "empty" else grid("m")) if path == "/" else None

    def conf(self, folder, **more):
        (folder / "shots").mkdir(exist_ok=True)
        key = self.F.harvest.site_key
        return {"out": str(folder / "found.json"), "shots": str(folder / "shots"), "gate": 6, "look": 8, "limit": 20, "delay": 0, "given": [],
                "seeds": [self.town["mine"]], "near": {}, "tags": {"red dress": 1.0, "teen": 1.0}, "rates": {key(self.town["mine"]): 0.9},
                "skip": [key(self.town["mine"])], **more}

    def test_sites_linked_from_yours_are_found_checked_and_ranked(self):
        F, key = self.F, self.F.harvest.site_key
        with tempfile.TemporaryDirectory() as tmp:
            conf, known = self.conf(Path(tmp)), Path(tmp) / "known.txt"
            own = [F.harvest.gallery_hash(Image.open(io.BytesIO(smooth_red(f"minem{i}.jpg", (900, 1200), True)))) for i in range(20)]
            known.write_text("\n".join(f"{h:016x}" for h in own), encoding="utf-8")
            F.harvest.load_known(str(known))
            self.addCleanup(F.harvest.load_known, None)
            finder = F.Finder(conf)
            finder.run(F.harvest.Taste(RedJudge(), 6.0, 0.0))
            state = json.loads((Path(tmp) / "found.json").read_text(encoding="utf-8"))
            found = {name: state["checked"].get(key(url)) for name, url in self.town.items()}
            good = found["good"]
            self.assertEqual((good["mark"], good["title"], good["from"]), ("ok", "Good & fine", [key(self.town["mine"])]))
            self.assertEqual([p["name"] for p in good["places"]], ["red dresses"])             # тег по вкусу, а не весь сайт и не «teen»
            self.assertEqual((good["seen"], good["good"], good["known"], len(good["shots"])), (8, 8, 0, 6))
            self.assertTrue((Path(tmp) / "shots" / good["shots"][0]).is_file())
            self.assertEqual(found["second"]["from"], [key(self.town["good"])])                # хороший сайт сам стал источником
            self.assertEqual((found["blue"]["good"], found["blue"]["mark"]), (0, "weak"))         # пускает, но не по вкусу
            self.assertEqual(found["mine2"]["known"], found["mine2"]["seen"])                  # те же фото, что уже есть у вас
            self.assertIn("robots.txt", found["closed"]["text"])
            self.assertEqual([found[n]["mark"] for n in ("closed", "empty", "unsafe")], ["bad"] * 3)
            self.assertIn("безопасности", found["unsafe"]["text"])
            self.assertIsNone(found["mine"])
            self.assertFalse({"facebook.com", "voyeur-pics.example"} & (state["checked"].keys() | state["queue"].keys()))
            self.assertEqual({path for name, path in self.hits if name == "closed"}, {"/robots.txt"})
            self.assertFalse([path for name, path in self.hits if "teen" in path])
            self.assertTrue(state["live"]["ended"])
            self.hits.clear()                                                                  # второй раз то же самое не открываем
            F.Finder(conf).run(None)
            self.assertEqual(self.hits, [])

    def test_a_given_page_works_even_as_the_only_source_and_without_a_model(self):
        with tempfile.TemporaryDirectory() as tmp:
            finder = self.F.Finder(self.conf(Path(tmp), seeds=[], skip=[], given=[self.town["good"]], tags={}))
            finder.run(None)
            row = finder.checked[self.F.harvest.site_key(self.town["good"])]
            self.assertEqual((row["mark"], row["judged"], row["from"], row["places"][0]["url"]), ("ok", False, ["вы"], self.town["good"]))
            self.assertIn(self.F.harvest.site_key(self.town["second"]), finder.checked)
            self.assertEqual(finder.live["given"], {self.F.harvest.site_key(self.town["good"]): 1})

    def test_without_internet_the_queue_is_kept(self):
        with tempfile.TemporaryDirectory() as tmp:
            near = {f"s{i}.example": {"url": f"https://s{i}.example/", "from": ["a.example"]} for i in range(30)}
            finder = self.F.Finder(self.conf(Path(tmp), seeds=[], near=near))
            with mock.patch.object(self.F.harvest.Fetcher, "allowed", side_effect=ValueError("Адрес не найден: x")):
                finder.run(None)
            self.assertEqual((len(finder.queue), finder.checked), (30, {}))
            self.assertIn("нет интернета", finder.live["note"])

    def test_dead_sites_are_not_taken_for_a_lost_connection(self):
        """Многие старые сайты не открываются. Если ваш сайт отвечает, интернет есть: идём дальше, эти больше не трогаем."""
        with tempfile.TemporaryDirectory() as tmp:
            near = {f"s{i}.example": {"url": f"https://s{i}.example/", "from": ["a.example"]} for i in range(25)}
            near[self.F.harvest.site_key(self.town["blue"])] = {"url": self.town["blue"], "from": ["b.example"]}
            conf = self.conf(Path(tmp), near=near, limit=26, rates={"a.example": 0.9, "b.example": 0.1})
            finder = self.F.Finder(conf)
            finder.read = {self.F.harvest.site_key(self.town["mine"]): time.time()}                # ссылок больше не будет
            with mock.patch.object(self.F.Visitor, "allowed", lambda _s, url: True if "127.0.0.1" in url else self.fail_net()):
                finder.run(None)
            self.assertEqual((finder.queue, finder.live["note"], finder.live["done"]), ({}, "", 26))
            self.assertTrue(finder.checked["s1.example"]["net"])
            self.assertEqual(finder.checked[self.F.harvest.site_key(self.town["blue"])]["mark"], "ok")
            finder.offer({"s1.example": ("https://s1.example/", "")}, "c.example")
            self.assertEqual(finder.queue, {})                                                    # неделю не трогаем
            with mock.patch.object(self.F, "AGAIN_NET", -1):
                finder.offer({"s1.example": ("https://s1.example/", "")}, "c.example")
            self.assertIn("s1.example", finder.queue)

    def test_an_old_site_without_https_is_opened_over_http(self):
        with tempfile.TemporaryDirectory() as tmp:
            finder = self.F.Finder(self.conf(Path(tmp), seeds=[], skip=[], given=[self.town["second"].replace("http:", "https:")], tags={}))
            finder.run(None)
            row = finder.checked[self.F.harvest.site_key(self.town["second"])]
            self.assertEqual((row["mark"], row["places"][0]["url"]), ("ok", self.town["second"]))

    def small_site(self, pages, hits=None):
        """Сайт из словаря {адрес: страница или ("go", куда)}; /t/… маленькое превью, /f/… полное фото."""
        class Handler(http.server.BaseHTTPRequestHandler):
            def log_message(self, *_):
                pass

            def do_GET(self):
                if hits is not None:
                    hits.append(self.path)
                row = pages.get(self.path)
                if isinstance(row, tuple):
                    self.send_response(302)
                    self.send_header("Location", row[1])
                    self.send_header("Content-Length", "0")
                    return self.end_headers()
                if self.path.endswith(".jpg"):
                    row = smooth_red(f"{self.server.server_port}{self.path[3:]}", (900, 1200) if self.path[1] == "f" else (225, 300), True)
                if row is None:
                    return self.send_error(404)
                body = row if isinstance(row, bytes) else row.encode()
                self.send_response(200)
                self.send_header("Content-Type", "image/jpeg" if isinstance(row, bytes) else "text/html")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)
        server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        return f"http://127.0.0.1:{server.server_port}/"

    GRID = "".join(f'<a href="/f/{i}.jpg"><img src="/t/{i}.jpg"></a>' for i in range(8))

    def test_photo_sites_of_different_builds_are_recognised(self):
        tiles = lambda links: "".join(f'<a href="{link}"><img src="/t/c{i}.jpg"></a>' for i, link in enumerate(links))
        inside = {f"/set-{i}/": self.GRID for i in range(6)}
        by_group = self.small_site({"/": tiles(f"/group{i}/" for i in range(6)), **{f"/group{i}/": tiles(inside) for i in range(6)}, **inside})
        mixed = self.small_site({"/": tiles([*(f"/videos/{i}/" for i in range(5)), *inside]), **{f"/videos/{i}/": "<video></video>" for i in range(5)}, **inside})
        galleries = self.small_site(inside)
        through = self.small_site({"/": tiles(f"/out.php?id={i}&url={urllib.parse.quote(galleries + f'set-{i}/', safe='')}" for i in range(6)) * 2})
        films = self.small_site({"/": tiles(f"/videos/{i}/" for i in range(6)), **{f"/videos/{i}/": "<video></video>" for i in range(6)}})
        for name, url, mark in (("рубрики", by_group, "ok"), ("видео и фото", mixed, "ok"), ("галереи на другом сайте", through, "ok"), ("только видео", films, "bad")):
            got = H.probe(H.Fetcher(0, True, timeout=5.0), url)
            self.assertEqual(got["mark"], mark, (name, got["text"]))

    def test_search_goes_on_through_useless_sites_until_enough_good_ones_are_found(self):
        key, hits = self.F.harvest.site_key, []
        good = [self.small_site({"/": self.GRID}) for _ in range(6)]
        # сам без фото, но знает хорошие: часть по имени, часть через счётчик «/out/…»
        lists = self.small_site({"/": '<a href="/friends/">Friends</a><a href="https://big-traffic-click.example/">ad</a>' + "".join(
            f'<a href="http://site{i}.example/">x</a>' for i in range(10)), "/friends/": "".join(f'<a href="/out/{i}">site</a>' for i in range(6)),
            **{f"/out/{i}": ("go", url) for i, url in enumerate(good)}})
        mine = self.small_site({"/": f'<a href="{lists}">top</a>' + self.GRID}, hits)
        with tempfile.TemporaryDirectory() as tmp:
            conf = self.conf(Path(tmp), seeds=[mine], skip=[key(mine)], goal=3, rates={}, limit=100)
            finder = self.F.Finder(conf)
            with mock.patch.object(self.F, "WORKERS", 2):
                finder.run(self.F.harvest.Taste(RedJudge(), 6.0, 0.0))
            found = [site for site, row in finder.checked.items() if row["mark"] == "ok"]
            self.assertIn(len(found), (3, 4))                                    # столько просили; один мог уже проверяться
            self.assertEqual(finder.checked[key(lists)]["mark"], "bad")
            self.assertTrue(finder.queue)                                       # остальное ждёт «Искать дальше»
            self.assertFalse([s for s in {**finder.queue, **finder.checked} if "click" in s])
            again = self.F.Finder({**conf, "goal": 50})
            hits.clear()
            again.run(self.F.harvest.Taste(RedJudge(), 6.0, 0.0))
            self.assertEqual({key(u) for u in good}, {site for site, row in again.checked.items() if row["mark"] == "ok"})
            self.assertEqual(hits.count("/"), 0)                                 # ваш сайт второй раз не читаем
            dead = [site for site, row in again.checked.items() if row.get("net")]
            self.assertEqual(len(dead), 10)
            self.assertEqual(len(self.F.Finder({**conf, "again": True}).queue), 10)    # «Проверить неоткрывшиеся ещё раз»

    def test_harvest_stays_on_the_chosen_site_and_does_not_wait_for_a_dead_neighbour(self):
        hits, lock = [], H.socket.socket()
        self.addCleanup(lock.close)
        lock.bind(("127.0.0.1", 0))
        lock.listen(5)                                                          # соединение примет, но не ответит никогда
        other = self.small_site({"/": self.GRID}, hits)
        tiles = "".join(f'<a href="/set-{i}/"><img src="/t/c{i}.jpg"></a>' for i in range(6))
        site = self.small_site({"/": '<a href="/out/1">a</a><a href="/go.php?id=2">b</a>' + tiles, "/out/1": ("go", other),
                                "/go.php?id=2": ("go", f"http://127.0.0.1:{lock.getsockname()[1]}/"),
                                **{f"/set-{i}/": self.GRID.replace("/f/", f"/f/{i}").replace("/t/", f"/t/{i}") for i in range(6)}})
        with tempfile.TemporaryDirectory() as tmp:
            began = time.time()
            subprocess.run([sys.executable, str(ROOT / "neiro_harvest.py"), site, "--max", "30", "--delay", "0", "--speed", "max", "--root", tmp,
                            "--allow-local", "--deep"], capture_output=True, timeout=60)
            self.assertLess(time.time() - began, 20)
            self.assertGreaterEqual(len(list(Path(tmp).glob("Harvest/*/*.jpg"))), 7)
        self.assertEqual(hits, [])

    def test_query_is_searched_on_every_site(self):
        key, tiles = self.F.harvest.site_key, lambda name, n=6: "".join(f'<a href="/f/{name}{i}.jpg"><img alt="{name} {i}" src="/t/{name}{i}.jpg"></a>' for i in range(n))
        form = '<form action="/search"><input type="text" name="q"></form>'
        by_tag = self.small_site({"/": '<a href="/tag/red-dresses/">Red Dresses</a>' + tiles("usual"), "/tag/red-dresses/": tiles("red dress")})
        by_form = self.small_site({"/": form + tiles("usual"), "/search?q=red+dress": tiles("red dress")})
        deaf = self.small_site({"/": form + tiles("usual"), "/search?q=red+dress": tiles("popular")})            # на любой запрос одно и то же
        closed_hits = []
        closed = self.small_site({"/": form + tiles("usual"), "/robots.txt": b"User-agent: *\nDisallow: /search", "/search?q=red+dress": tiles("red dress")}, closed_hits)
        mine = self.small_site({"/": '<a href="/tag/red-dress/">red dress</a>' + tiles("mine"), "/tag/red-dress/": tiles("red dress")})
        with tempfile.TemporaryDirectory() as tmp:
            conf = self.conf(Path(tmp), seeds=[mine], skip=[key(mine)], tags={"latex": 1.0}, goal=1, limit=100)
            first = self.F.Finder({**conf, "goal": 9, "given": [by_form]})                     # хороший сайт нашли раньше, без запроса
            first.run()
            self.assertEqual(first.checked[key(by_form)]["query"], "")
            phrase, ask = self.F.harvest.ask_words("красное платье")
            finder = self.F.Finder({**conf, "phrase": phrase, "ask": ask, "own": [mine], "found": [by_tag, deaf, closed, "https://duckduckgo.com/"]})
            finder.run()
            hits = {site: [(p["url"], p["name"]) for p in row["places"]] for site, row in finder.checked.items() if row.get("query") == "red dress"}
            self.assertEqual(hits, {key(by_tag): [(by_tag + "tag/red-dresses/", "red dresses")], key(by_form): [(by_form + "search?q=red+dress", "red dress")],
                                    key(mine): [(mine + "tag/red-dress/", "red dress")]})
            self.assertEqual((finder.live["good"], finder.live["done"]), (3, 5))               # цель 1, но сайты из поисковика и ваши проверены все
            self.assertEqual({finder.checked[key(u)]["mark"] for u in (deaf, closed)}, {"ok"})
            self.assertFalse([path for path in closed_hits if path.startswith("/search")])
            self.assertNotIn("duckduckgo.com", {**finder.queue, **finder.checked})
            with mock.patch.object(self.F.harvest.Fetcher, "page", side_effect=urllib.error.URLError("нет")):
                broken = self.F.Finder({**conf, "phrase": phrase, "ask": ask, "own": [], "found": []})
                broken.run()
            self.assertEqual(broken.checked[key(by_form)]["mark"], "ok")                       # не ответил сейчас: хороший ответ не потерян

    def test_query_goes_to_the_search_service_only_with_a_key(self):
        good, asked = self.small_site({"/": self.GRID}), []

        def answer(request, timeout=0):
            asked.append((request.full_url, request.get_header("X-subscription-token")))
            return io.BytesIO(json.dumps({"web": {"results": [{"url": good + "x/", "title": "Latex gallery"}, {"url": "https://teen.example/", "title": "t"}]}}).encode())
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(self.F.urllib.request, "urlopen", side_effect=answer):
            conf = self.conf(Path(tmp), seeds=[], phrase="latex", ask={"latex": 1.0}, goal=5)
            self.F.Finder(conf).run()
            self.assertEqual(asked, [])
            with mock.patch.dict(os.environ, {"NEIRO_SEARCH_KEY": "k" * 20}):
                finder = self.F.Finder(conf)
                finder.run()
                self.assertEqual(list(finder.checked), [self.F.harvest.site_key(good)])
                self.assertEqual(([token for _url, token in asked], "q=latex+photo+gallery" in asked[0][0]), (["k" * 20], True))
                self.assertNotIn("k" * 20, (Path(tmp) / "found.json").read_text(encoding="utf-8"))
                with mock.patch.object(self.F.urllib.request, "urlopen", side_effect=urllib.error.HTTPError("u", 401, "no", {}, None)):
                    finder = self.F.Finder(conf)
                    finder.run()
                self.assertIn("не принял ключ", finder.live["web"])

    def test_search_result_link_is_harvested_as_one_topic(self):
        sets = {f"/set-{i}/": self.GRID.replace("/f/", f"/f/{i}").replace("/t/", f"/t/{i}") for i in range(4)}
        cell = lambda i: f'<a href="/set-{i}/"><img src="/t/c{i}.jpg"></a>'
        hits = []
        site = self.small_site({"/": cell(3), "/?s=red+dress": '<a href="/">home</a><a href="/?s=blue">blue</a>' + cell(0) + cell(1) + '<a rel="next" href="/page/2/?s=red+dress">Next</a>',
                                "/page/2/?s=red+dress": cell(2), "/?s=blue": cell(3), **sets}, hits)
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run([sys.executable, str(ROOT / "neiro_harvest.py"), site + "?s=red+dress", "--max", "60", "--delay", "0", "--speed", "max", "--root", tmp,
                            "--allow-local"], capture_output=True, timeout=60)
            self.assertEqual(len(list(Path(tmp).glob("Harvest/*/*.jpg"))), 24)
        self.assertFalse({"/set-3/", "/?s=blue"} & set(hits))

    def test_russian_queries_and_typos_become_tags(self):
        words = lambda text: H.ask_words(text, ["fishnet", "body suit"])[0]
        for text, want in (("красное платье", "red dress"), ("чюлки", "stockings"), ("stockngs", "stockings"), ("фото блондинки на пляже", "blonde beach"),
                           ("latex", "latex"), ("сарафан", "сарафан"), ("", "")):
            self.assertEqual(words(text), want)
        self.assertEqual(H.ask_words("red dress")[1], {"red dress": 1.0, "dress": 0.4})
        self.assertEqual(H.ask_words("красное платье, latex;, фото, Latex"), ("red dress, latex", {"red dress": 1.0, "dress": 0.4, "latex": 1.0}))
        self.assertEqual(H.ask_words("red dress, dress")[1]["dress"], 1.0)
        self.assertEqual(len(H.ask_words(",".join(f"tag{chr(97 + i)}" for i in range(20)))[0].split(", ")), H.ASK_MAX)

    def test_several_tags_are_searched_at_once(self):
        tiles = lambda name: "".join(f'<a href="/f/{name}{i}.jpg"><img alt="{name} {i}" src="/t/{name}{i}.jpg"></a>' for i in range(6))
        names = ("latex-a", "latex-b", "latex-c", "latex-d", "boots", "blonde")
        many = self.small_site({"/": "".join(f'<a href="/tag/{n}/">{n.replace("-", " ")}</a>' for n in names) + tiles("usual"), **{f"/tag/{n}/": tiles(n) for n in names}})
        form = self.small_site({"/": '<form action="/search"><input name="q"></form>' + tiles("usual"), "/search?q=boots": tiles("boots")})
        with tempfile.TemporaryDirectory() as tmp:
            phrase, ask = H.ask_words("latex, сапоги, sofa")
            finder = self.F.Finder(self.conf(Path(tmp), seeds=[], phrase=phrase, ask=ask, found=[many, form]))
            finder.run()
            places = lambda url: [p["name"] for p in finder.checked[self.F.harvest.site_key(url)]["places"]]
            self.assertEqual((len(places(many)), "boots" in places(many), "blonde" in places(many)), (4, True, False))      # latex не вытеснил boots
            self.assertEqual(places(form), ["boots"])
            self.assertEqual(finder.live["good"], 2)

    def test_video_sites_are_refused_and_a_photo_section_of_a_video_site_is_used(self):
        film = '<meta property="og:video" content="/v.mp4"><img src="/f/one.jpg">'
        clips = lambda n, time="12:30": "".join(f'<a href="/v{i}/"><img src="/t/v{i}.jpg"><span class="d">{time}</span></a>' for i in range(n))
        inside = {f"/v{i}/": film for i in range(8)}
        only = self.small_site({"/": clips(8), **inside})
        hidden = self.small_site({"/": clips(6, ""), **inside})      # о видео говорит только сама страница
        both = self.small_site({"/": '<a href="/galleries/">Photos</a>' + clips(8),
                                "/galleries/": self.GRID, **inside})
        broken = self.small_site({"/": self.GRID.replace("/t/", "/no/").replace('.jpg"></a>', '.png"></a>')})      # фото есть, превью не открываются
        with tempfile.TemporaryDirectory() as tmp:
            pages = Path(tmp) / "pages"
            finder = self.F.Finder(self.conf(Path(tmp), seeds=[], skip=[], given=[only, hidden, both, broken], tags={}, pages=str(pages)))
            finder.run(self.F.harvest.Taste(RedJudge(), 6.0, 0.0))
            row = lambda url: finder.checked[self.F.harvest.site_key(url)]
            self.assertEqual([(row(u)["mark"], row(u)["text"]) for u in (only, hidden)], [("bad", H.ONLY_FILMS)] * 2)
            self.assertIn("картинки не открываются", row(broken)["text"])
            self.assertEqual((row(both)["mark"], row(both)["places"][0]["url"], len(row(both)["shots"])), ("ok", both + "galleries/", 6))
            self.assertIn("/t/3.jpg", H.kept_page(pages, both + "galleries/")[0])       # «Посмотреть» откроет её без сети

    def test_found_sites_stay_in_the_list_while_they_are_checked_again(self):
        films = self.small_site({"/": "".join(f'<a href="/videos/{i}/"><img src="/t/{i}.jpg"></a>' for i in range(8))})
        photos, key = self.small_site({"/": self.GRID}), self.F.harvest.site_key
        with tempfile.TemporaryDirectory() as tmp:
            old = {key(u): {"mark": "ok", "text": "", "url": u, "from": ["m"], "ts": 1, "v": 3, "seen": 8, "good": 8} for u in (films, photos, "http://gone.invalid/")}
            (Path(tmp) / "found.json").write_text(json.dumps({"checked": old, "v": 3}), encoding="utf-8")
            finder = self.F.Finder(self.conf(Path(tmp), seeds=[], skip=[], tags={}))
            self.assertEqual((set(finder.checked), set(finder.queue)), (set(old), set(old)))
            finder.run(self.F.harvest.Taste(RedJudge(), 6.0, 0.0))
            self.assertEqual({site: row["mark"] for site, row in finder.checked.items()}, {key(films): "bad", key(photos): "ok", "gone.invalid": "ok"})
            self.assertEqual(finder.live["good"], 0)

    def test_search_gives_way_while_you_look_at_a_site(self):
        with tempfile.TemporaryDirectory() as tmp:
            mark = Path(tmp) / "viewing"
            finder = self.F.Finder(self.conf(Path(tmp), viewing=str(mark)))
            self.assertFalse(finder.watched())
            mark.touch()
            self.assertTrue(finder.watched())
            os.utime(mark, (1, 1))
            self.assertFalse(finder.watched())

    def test_vpn_with_stand_in_addresses_is_not_taken_for_the_home_network(self):
        def check(*addresses):
            with mock.patch.object(H.socket, "getaddrinfo", return_value=[(0, 0, 0, "", (a, 443)) for a in addresses]):
                H.Fetcher(0, False)._check_host("https://site.example/")
        check("93.184.216.34")
        check("198.18.0.7")
        check("198.18.0.7", "fc00::7")
        for bad in (("192.168.1.1",), ("fc00::7",), ("198.18.0.7", "10.0.0.1"), ("127.0.0.1",)):
            with self.assertRaises(ValueError):
                check(*bad)

    @staticmethod
    def fail_net():
        raise TimeoutError("timed out")

    def test_rejected_by_the_old_check_get_a_second_chance_and_names_in_captions_count(self):
        with tempfile.TemporaryDirectory() as tmp:
            rows = {"a.example": "не вижу превью: скрипт", "b.example": "сайт запрещает программам сюда заходить (robots.txt)"}
            (Path(tmp) / "found.json").write_text(json.dumps({"checked": {
                site: {"mark": "bad", "text": text, "url": f"https://{site}/", "from": ["m"], "ts": 1} for site, text in rows.items()},
                "read": {"https://www.mine.example/tag/": 5}, "v": self.F.CHECK_VER}), encoding="utf-8")
            finder = self.F.Finder(self.conf(Path(tmp)))
            self.assertEqual((list(finder.queue), list(finder.checked), finder.read), (["a.example"], ["b.example"], {"mine.example": 5}))
        page = H.PageParser()
        page.feed('<a href="/out/15">Nice-Pics.com</a><a href="/f/1.jpg">photo.jpg</a><a href="/x">about us</a>')
        self.assertEqual(H.outside_links(page, "https://my.example/"), {"nice-pics.com": ("https://nice-pics.com/", "Nice-Pics.com")})

    def test_names_of_sites_and_unsafe_words(self):
        key, bad = H.site_key, H.UNSAFE.search
        self.assertEqual([key(u) for u in ("https://www.pics.site.com/x", "http://ann.blogspot.com/", "https://a.site.co.uk/", "http://127.0.0.1:80/", "кривой")],
                         ["site.com", "ann.blogspot.com", "site.co.uk", "127.0.0.1:80", ""])
        for word in ("teens", "schoolgirl", "jail bait", "kids-photo", "дети", "leaked", "hidden cam", "скрытая камера", "voyeur"):
            self.assertTrue(bad(word), word)
        for word in ("blonde", "red dress", "skidrow", "детали", "атлетика", "babes", "камера"):
            self.assertFalse(bad(word), word)

    def test_harvest_remembers_the_outside_sites_it_saw(self):
        with tempfile.TemporaryDirectory() as tmp:
            stats = Path(tmp) / "live.json"
            for _ in range(2):
                H.main([self.town["good"], "--max", "1", "--delay", "0", "--root", tmp, "--stats", str(stats), "--allow-local", "--depth", "0"])
            near = json.loads((Path(tmp) / H.NEAR_SITES).read_text(encoding="utf-8"))
            self.assertEqual(near, {H.site_key(self.town["second"]): {"url": self.town["second"], "text": "Second", "from": [H.site_key(self.town["good"])]}})


class FastFetchTests(unittest.TestCase):
    """Сеть телефона: первый адрес сайта молчит, сайт отдаёт страницу по капле, страницы сжаты."""

    def serve(self, answer):
        class Handler(http.server.BaseHTTPRequestHandler):
            def log_message(self, *_):
                pass

            def do_GET(self):
                with contextlib.suppress(OSError):
                    answer(self)
        server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        server.daemon_threads = True
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.shutdown)
        return server.server_port

    @staticmethod
    def reply(handler, body, **headers):
        handler.send_response(200)
        for name, value in {"Content-Type": "text/html", "Content-Length": str(len(body)), **headers}.items():
            handler.send_header(name.replace("_", "-"), value)
        handler.end_headers()
        handler.wfile.write(body)

    def test_silent_address_of_a_site_does_not_hold_the_others(self):
        port = self.serve(lambda h: self.reply(h, b"<html>hi</html>"))
        mute = socket.socket()                                    # очередь полна: новые соединения просто висят
        self.addCleanup(mute.close)
        mute.bind(("127.0.0.2", port))
        mute.listen(0)
        for _ in range(3):
            filler = socket.socket()
            self.addCleanup(filler.close)
            filler.setblocking(False)
            filler.connect_ex(("127.0.0.2", port))
        time.sleep(0.1)
        began = time.monotonic()
        H.dial(("site.example", port), 5.0, known=["127.0.0.2", "127.0.0.1"]).close()
        self.assertLess(time.monotonic() - began, 1.5)
        began = time.monotonic()
        with self.assertRaises(TimeoutError):
            H.dial(("site.example", port), 0.6, known=["127.0.0.2"])
        self.assertLess(time.monotonic() - began, 1.5)
        with self.assertRaises(ConnectionRefusedError):
            H.dial(("site.example", port), 5.0, known=["127.0.0.3"])

    def test_pages_come_compressed_but_a_bomb_does_not_unpack(self):
        asked = []

        def answer(h):
            asked.append(h.headers.get("Accept-Encoding"))
            body = b"<html>" + b"photo " * 5000 if h.path == "/page" else b"<html>" + b"0" * (H.MAX_PAGE_BYTES * 4)
            self.reply(h, gzip.compress(body), Content_Encoding="gzip") if h.path in ("/page", "/bomb") else h.send_error(404)
        site = f"http://127.0.0.1:{self.serve(answer)}"
        net = H.Fetcher(0, True, tries=1)
        self.assertEqual(len(net.page(site + "/page")), 6 + 30000)
        self.assertEqual(asked, ["gzip"])
        with self.assertRaises(ValueError):
            net.page(site + "/bomb")

    def test_page_sent_drop_by_drop_is_shown_as_far_as_it_came(self):
        def answer(h):
            h.send_response(200)
            h.send_header("Content-Type", "text/html" if h.path == "/page" else "image/jpeg")
            h.send_header("Content-Length", "1000000")
            h.end_headers()
            for n in range(200):
                h.wfile.write(f'<a href="/set-{n}/"><img src="/t/{n}.jpg"></a>'.encode() * 3)
                time.sleep(0.02 if n < 50 else 0.1)
        site = f"http://127.0.0.1:{self.serve(answer)}"
        net = H.Fetcher(0, True, timeout=5.0, tries=1)
        net.whole = 2.0
        net.allowed(site + "/page")
        began = time.monotonic()
        tiles = H.page_view(net.page(site + "/page"), site + "/page", True)["tiles"]
        self.assertLess(time.monotonic() - began, 3.0)
        self.assertGreater(len(tiles), 30)
        with self.assertRaises(TimeoutError):                     # пол-фото никому не нужно
            net.image(site + "/photo.jpg", site)

    def test_size_of_a_photo_is_read_from_its_beginning(self):
        image, sent = io.BytesIO(), []
        Image.effect_noise((1600, 2000), 90).convert("RGB").save(image, "JPEG", quality=95)

        def answer(h):
            h.send_response(200)
            h.send_header("Content-Type", "image/jpeg")
            h.send_header("Content-Length", str(len(image.getvalue())))
            h.end_headers()
            for at in range(0, len(image.getvalue()), 65536):
                sent.append(h.wfile.write(image.getvalue()[at:at + 65536]))
                time.sleep(0.01)
        site = f"http://127.0.0.1:{self.serve(answer)}"
        self.assertEqual(H.image_size(H.Fetcher(0, True, tries=1), site + "/a.jpg", site), (1600, 2000))
        self.assertLess(sum(sent), len(image.getvalue()))


class PageViewTests(unittest.TestCase):
    """Просмотр сайта: на экране должно быть столько же превью, сколько видно на самом сайте."""

    def test_lazy_pictures_and_collector_sites_are_shown(self):
        lazy = "".join(f'<a href="/gallery/{n}/"><img src="/img/blank.gif" data-img="/t/{n}.webp"></a>' for n in range(5))
        lazy += '<a href="/gallery/9/"><picture><source srcset="/t/9.webp 1x"></picture></a>'
        view = H.page_view(lazy, "https://a.example/tag/x/")
        self.assertEqual([t["src"][-8:] for t in view["tiles"]], ["t/%d.webp" % n for n in (0, 1, 2, 3, 4, 9)])
        away = "".join(f'<a href="https://site{n}.example/set/{n}/"><img src="/t/{n}.jpg"></a>' for n in range(10))
        self.assertEqual(len(H.page_view(away, "https://a.example/tag/x/")["tiles"]), 10)
        few = away.split("</a>")[0] + "</a>" + lazy                 # одна чужая ссылка среди своих: реклама
        self.assertEqual(len(H.page_view(few, "https://a.example/tag/x/")["tiles"]), 6)

    def test_videos_are_not_shown_among_photos(self):
        tile = lambda link, more="", attrs="": f'<a href="{link}" {attrs}><img src="/t/{abs(hash(link)) % 9999}.jpg">{more}</a>'
        photos = [tile("/set/1/"), tile("/set/2/", "24 photos"), tile("/set/3/", "12.05.2026 12:30"), tile("/tag/video-games/"), tile("/set/4/", "Posted 10:15")]
        films = [tile("/videos/5/"), tile("/a/6/", "<b>12:34</b>"), tile("/a/7/", "", 'data-preview="/p/7.mp4"'), tile("/watch?v=8"),
                 tile("/a/9/") + '<span class="duration">1:02:03</span>']
        view = H.page_view("".join(x for pair in zip(photos, films) for x in pair), "https://a.example/")
        self.assertEqual([urllib.parse.urlsplit(t["url"]).path for t in view["tiles"]], ["/set/1/", "/set/2/", "/set/3/", "/tag/video-games/", "/set/4/"])
        self.assertEqual(view["videos"], 5)

    def test_guessed_next_pages(self):
        self.assertEqual(H.next_guesses("https://a.example/tag/x/?page=2"), ["https://a.example/tag/x/?page=3"])
        self.assertEqual(H.next_guesses("https://a.example/tag/x/4/"), ["https://a.example/tag/x/5/"])
        self.assertIn("https://a.example/tag/x/page/2/", H.next_guesses("https://a.example/tag/x/"))
        self.assertEqual(H.next_guesses("https://a.example/x?start=20", 20), ["https://a.example/x?start=40"])
        self.assertEqual(H.next_guesses("https://a.example/x-2.html"), ["https://a.example/x-3.html"])
        self.assertNotIn("https://a.example/gallery/1235/", H.next_guesses("https://a.example/gallery/1234/"))
        code = '<a data-u="/tag/x/2/"></a><script src="/tag/x/2/a.js"></script><a data-u="/other/2/"></a>'
        self.assertEqual(H.next_hints(code, "https://a.example/tag/x/"), ["https://a.example/tag/x/2/"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
