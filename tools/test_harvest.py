#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Проверки сборщика фото NEIRO Harvest на локальном тестовом «сайте»."""
from __future__ import annotations

import http.server
import importlib.util
import io
import random
import tempfile
import threading
import unittest
from pathlib import Path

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


if __name__ == "__main__":
    unittest.main(verbosity=2)
