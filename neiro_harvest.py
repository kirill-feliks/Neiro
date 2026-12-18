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
import hashlib
import io
import ipaddress
import json
import os
import re
import socket
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import urllib.robotparser
from collections import deque
from html.parser import HTMLParser
from pathlib import Path

try:
    from PIL import Image, ImageFile
except ImportError:                       # без Pillow работаем по размеру в байтах
    Image = None

USER_AGENT = "NEIRO-Harvest/1.0 (personal photo curator; respects robots.txt)"
DEFAULT_ROOT = "/storage/emulated/0/JuicyVault"
IMAGE_EXT = {".jpg", ".jpeg", ".png", ".webp"}
MAX_PAGE_BYTES = 3_000_000
MAX_IMAGE_BYTES = 25_000_000
MANIFEST = "harvest_manifest.jsonl"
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
            self.links.append(a["href"])
        elif tag in ("img", "source"):
            self._anchor_has_img = True
            srcset = a.get("srcset") or a.get("data-srcset") or ""
            best = self._best_from_srcset(srcset) if srcset else None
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

    def handle_endtag(self, tag):
        if tag == "a":
            if self._anchor and self._anchor_has_img and \
                    os.path.splitext(urllib.parse.urlsplit(self._anchor).path)[1].lower() in IMAGE_EXT:
                self.images.append((4, self._anchor))      # ссылка на полный размер
            self._anchor = None

    @property
    def base(self):
        return self._base


# ───────────────────────────── сетевое ─────────────────────────────
class Fetcher:
    def __init__(self, delay: float, allow_local: bool, timeout: float = 20.0):
        self.delay, self.allow_local, self.timeout = delay, allow_local, timeout
        self._last = 0.0
        self._robots: dict[str, urllib.robotparser.RobotFileParser | None] = {}

    def _check_host(self, url: str):
        parts = urllib.parse.urlsplit(url)
        if parts.scheme not in ("http", "https") or not parts.hostname:
            raise ValueError("Разрешены только ссылки http/https.")
        if self.allow_local:
            return
        try:
            infos = socket.getaddrinfo(parts.hostname, parts.port or 80)
        except socket.gaierror as exc:
            raise ValueError(f"Адрес не найден: {parts.hostname}") from exc
        for info in infos:
            address = ipaddress.ip_address(info[4][0])
            if (address.is_private or address.is_loopback or address.is_link_local
                    or address.is_reserved or address.is_multicast):
                raise ValueError("Локальные и частные адреса запрещены.")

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
            except (urllib.error.URLError, OSError, ValueError):
                self._robots[origin] = None
        rules = self._robots[origin]
        if rules is False:
            return False
        return True if rules is None else rules.can_fetch(USER_AGENT, url)

    def _get(self, url, limit, referer=None, check_robots=True, want_image=False):
        self._check_host(url)
        wait = self.delay - (time.monotonic() - self._last)
        if wait > 0:
            time.sleep(wait)
        self._last = time.monotonic()
        headers = {"User-Agent": USER_AGENT,
                   "Accept": "image/*,*/*;q=0.5" if want_image else "text/html,*/*;q=0.5"}
        if referer:
            headers["Referer"] = referer
        request = urllib.request.Request(url, headers=headers)
        with urllib.request.urlopen(request, timeout=self.timeout) as response:
            self._check_host(response.geturl())              # после редиректов тоже
            kind = response.headers.get("Content-Type", "")
            data = response.read(limit + 1)
        if len(data) > limit:
            raise ValueError("слишком большой ответ")
        return data, kind

    def page(self, url):
        data, kind = self._get(url, MAX_PAGE_BYTES)
        if "html" not in kind.lower() and b"<html" not in data[:2000].lower():
            return None
        return data.decode("utf-8", "replace")

    def image(self, url, referer):
        data, kind = self._get(url, MAX_IMAGE_BYTES, referer=referer, want_image=True)
        return data, kind


# ───────────────────────────── вспомогательное ─────────────────────────────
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


def same_scope(url: str, start: str, stay_in_path: bool) -> bool:
    a, b = urllib.parse.urlsplit(url), urllib.parse.urlsplit(start)
    if a.netloc.lower() != b.netloc.lower():
        return False
    if not stay_in_path:
        return True
    prefix = b.path.rsplit("/", 1)[0] if not b.path.endswith("/") else b.path
    return a.path.startswith(prefix or "/")


class Manifest:
    def __init__(self, folder: Path):
        self.path = folder / MANIFEST
        self.urls, self.hashes, self.dhashes = set(), set(), []
        self.count = 0
        if self.path.is_file():
            for line in self.path.read_text(encoding="utf-8", errors="replace").splitlines():
                try:
                    row = json.loads(line)
                except ValueError:
                    continue
                self.urls.add(row.get("url"))
                self.hashes.add(row.get("sha256"))
                if row.get("dhash") is not None:
                    self.dhashes.append(row["dhash"])
                self.count += 1

    def add(self, row):
        with self.path.open("a", encoding="utf-8") as handle:
            handle.write(json.dumps(row, ensure_ascii=False) + "\n")
        self.urls.add(row["url"])
        self.hashes.add(row["sha256"])
        if row.get("dhash") is not None:
            self.dhashes.append(row["dhash"])
        self.count += 1

    def near_duplicate(self, value: int, limit: int = 4) -> bool:
        return any(bin(value ^ other).count("1") <= limit for other in self.dhashes)


# ───────────────────────────── основной сбор ─────────────────────────────
def harvest(start_url: str, out_dir: Path, *, max_photos=100, depth=1, max_pages=60,
            min_side=500, min_bytes=30_000, delay=1.0, stay_in_path=True,
            allow_local=False, log=print, fetcher: Fetcher | None = None) -> dict:
    """Скачать до max_photos картинок. Возвращает счётчики."""
    fetcher = fetcher or Fetcher(delay, allow_local)
    start = clean_url(start_url, start_url)
    if not start:
        raise ValueError("Нужна ссылка вида https://сайт/путь")
    fetcher._check_host(start)
    out_dir.mkdir(parents=True, exist_ok=True)
    manifest = Manifest(out_dir)
    stats = {"pages": 0, "saved": 0, "small": 0, "duplicates": 0, "broken": 0,
             "robots": 0, "errors": 0}
    queue = deque([(start, 0)])
    seen_pages = {start}
    tried_images = set(manifest.urls)
    domain = safe_name(urllib.parse.urlsplit(start).netloc)
    try:
        while queue and stats["saved"] < max_photos and stats["pages"] < max_pages:
            page_url, level = queue.popleft()
            if not fetcher.allowed(page_url):
                stats["robots"] += 1
                log(f"  robots.txt запрещает: {page_url}")
                continue
            try:
                html = fetcher.page(page_url)
            except (urllib.error.URLError, OSError, ValueError) as exc:
                stats["errors"] += 1
                log(f"  страница не открылась ({exc}): {page_url}")
                continue
            if html is None:
                continue
            stats["pages"] += 1
            parser = PageParser()
            try:
                parser.feed(html)
            except Exception:
                pass
            base = clean_url(page_url, parser.base) if parser.base else page_url
            log(f"Страница {stats['pages']}: {page_url}  (скачано {stats['saved']}/{max_photos})")
            # приоритет: полный размер → srcset → data-* → src
            candidates = sorted(parser.images, key=lambda row: -row[0])
            for _priority, raw in candidates:
                if stats["saved"] >= max_photos:
                    break
                image_url = clean_url(base or page_url, raw)
                if not image_url or image_url in tried_images:
                    continue
                tried_images.add(image_url)
                ext = os.path.splitext(urllib.parse.urlsplit(image_url).path)[1].lower()
                if ext and ext not in IMAGE_EXT:
                    continue
                if not fetcher.allowed(image_url):
                    stats["robots"] += 1
                    continue
                result = save_image(fetcher, image_url, page_url, out_dir, manifest,
                                    domain, min_side, min_bytes, stats)
                if result:
                    log(f"    ✓ {result}")
            if level < depth:
                for raw in parser.links:
                    link = clean_url(base or page_url, raw)
                    if not link or link in seen_pages:
                        continue
                    ext = os.path.splitext(urllib.parse.urlsplit(link).path)[1].lower()
                    if ext in IMAGE_EXT or not same_scope(link, start, stay_in_path):
                        continue
                    seen_pages.add(link)
                    queue.append((link, level + 1))
    except KeyboardInterrupt:
        log("\nОстановлено вручную — то, что скачано, сохранено.")
    stats["folder"] = str(out_dir)
    return stats


def save_image(fetcher, url, page_url, out_dir, manifest, domain, min_side, min_bytes, stats):
    try:
        data, kind = fetcher.image(url, page_url)
    except (urllib.error.URLError, OSError, ValueError):
        stats["errors"] += 1
        return None
    if len(data) < min_bytes:
        stats["small"] += 1
        return None
    digest = hashlib.sha256(data).hexdigest()
    if digest in manifest.hashes:
        stats["duplicates"] += 1
        return None
    width = height = None
    value = None
    ext = ".jpg"
    if Image is not None:
        try:
            ImageFile.LOAD_TRUNCATED_IMAGES = False        # недокачанное — брак
            with Image.open(io.BytesIO(data)) as img:
                img.verify()
            with Image.open(io.BytesIO(data)) as img:
                width, height = img.size
                fmt = (img.format or "").upper()
                value = dhash(img)
            ext = {"JPEG": ".jpg", "PNG": ".png", "WEBP": ".webp"}.get(fmt)
            if ext is None:
                stats["broken"] += 1
                return None
        except Exception:
            stats["broken"] += 1
            return None
        if min(width, height) < min_side:
            stats["small"] += 1
            return None
        if manifest.near_duplicate(value):
            stats["duplicates"] += 1
            return None
    else:
        guessed = os.path.splitext(urllib.parse.urlsplit(url).path)[1].lower()
        ext = guessed if guessed in IMAGE_EXT else ".jpg"
        if "image" not in kind.lower():
            stats["broken"] += 1
            return None
    name = f"{domain}_{manifest.count + 1:05d}_{digest[:8]}{ext}"
    target = out_dir / name
    part = target.with_name(name + ".part")
    part.write_bytes(data)
    os.replace(part, target)                       # файл появляется только целым
    manifest.add({"file": name, "url": url, "page": page_url, "sha256": digest,
                  "dhash": value, "w": width, "h": height, "bytes": len(data),
                  "ts": time.time()})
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
        url = input("Ссылка на сайт или категорию: ").strip()
        if not url:
            continue
        if not re.match(r"^https?://", url):
            url = "https://" + url
        number = ask("Сколько фото скачать", 100, int)
        depth = ask("Глубина обхода (0 — только эта страница, 1 — + ссылки, 2 — ещё глубже)", 1, int)
        pages = ask("Максимум страниц", 60, int)
        side = ask("Минимальная сторона фото, px", 500, int)
        delay = ask("Пауза между запросами, сек (не меньше 0.5)", 1.0, float)
        stay = input("Ходить только по этой категории (Enter) или по всему сайту (s)? ").strip().lower() != "s"
        root = Path(args.root).expanduser()
        folder = root / "Harvest" / safe_name(urllib.parse.urlsplit(url).netloc)
        print(f"\nПапка: {folder}\nСтарт…  (остановить: Ctrl+C)\n")
        stats = run_one(url, folder, number, depth, pages, side, delay, stay, args.allow_local)
        print_summary(stats)


def run_one(url, folder, number, depth, pages, side, delay, stay, allow_local):
    try:
        return harvest(url, folder, max_photos=number, depth=max(0, min(depth, 4)),
                       max_pages=max(1, min(pages, 500)), min_side=max(0, side),
                       delay=max(0.5, delay), stay_in_path=stay, allow_local=allow_local)
    except ValueError as exc:
        print(f"Ошибка: {exc}")
        return {"saved": 0, "folder": str(folder), "pages": 0, "small": 0,
                "duplicates": 0, "broken": 0, "robots": 0, "errors": 1}


def print_summary(stats):
    print("\nГотово.")
    print(f"  Скачано: {stats['saved']}   Страниц: {stats['pages']}")
    print(f"  Пропущено: мелких {stats['small']}, дубликатов {stats['duplicates']}, "
          f"битых {stats['broken']}, запрещено robots.txt {stats['robots']}, ошибок {stats['errors']}")
    print(f"  Папка: {stats['folder']}")
    print("  Дальше: панель NEIRO → «🔄 Найти новые фото и папки» → выберите эту папку "
          "→ «⭐ Лучшие фото».\n")


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description="Сборщик фото с сайта для NEIRO")
    parser.add_argument("url", nargs="?", help="ссылка на сайт или категорию")
    parser.add_argument("--max", type=int, default=100, help="сколько фото скачать")
    parser.add_argument("--depth", type=int, default=1, help="глубина обхода ссылок (0–4)")
    parser.add_argument("--pages", type=int, default=60, help="максимум страниц")
    parser.add_argument("--min-side", type=int, default=500, help="минимальная сторона, px")
    parser.add_argument("--delay", type=float, default=1.0, help="пауза между запросами, сек")
    parser.add_argument("--whole-site", action="store_true",
                        help="ходить по всему сайту, а не только по этой категории")
    parser.add_argument("--root", default=os.environ.get("NEIRO_PHOTO_ROOT", DEFAULT_ROOT),
                        help="корень галереи; результат: <root>/Harvest/<сайт>")
    parser.add_argument("--out", help="своя папка вывода (вместо Harvest/<сайт>)")
    parser.add_argument("--allow-local", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args(argv)
    if not args.url:
        return interactive(args)
    url = args.url if re.match(r"^https?://", args.url) else "https://" + args.url
    folder = Path(args.out).expanduser() if args.out else \
        Path(args.root).expanduser() / "Harvest" / safe_name(urllib.parse.urlsplit(url).netloc)
    stats = run_one(url, folder, args.max, args.depth, args.pages, args.min_side,
                    args.delay, not args.whole_site, args.allow_local)
    print_summary(stats)
    return 0 if stats["saved"] or not stats["errors"] else 1


if __name__ == "__main__":
    sys.exit(main())
