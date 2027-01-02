#!/usr/bin/env python3
"""Искатель новых сайтов для NEIRO. Запускает панель: «Сайты» → «Найти новые сайты».

Сайты с фото ссылаются друг на друга: «друзья», «партнёры», каталоги. Искатель собирает такие ссылки на ваших
сайтах и на страницах, которые вы дали, а потом сам заходит на каждый новый сайт: можно ли с него качать, есть ли
там теги по вашему вкусу, нравятся ли превью вашей модели и нет ли этих фото у вас. Хорошие сайты сами становятся
источником ссылок, поэтому поиск растёт. Правила те же, что у сборщика: robots.txt соблюдаем, входы и капчу не обходим."""
import argparse
import collections
import concurrent.futures
import html as html_text
import io
import json
import os
import re
import sys
import threading
import time
import urllib.error
from pathlib import Path
from urllib.parse import urlsplit

import neiro_harvest as harvest
from PIL import Image

WORKERS, READERS = 12, 4          # столько сайтов открываем сразу; из них под чтение ваших сайтов, когда есть что проверять
TIMEOUT = 8.0                     # дольше незнакомый сайт не ждём
PLACES, SHOTS = 4, 6              # тегов взять с сайта; превью сохранить для экрана
THUMB_MIN = 100                   # мельче этого превью судить нельзя
READ_REST = 7 * 86400             # страницы ваших сайтов перечитываем раз в неделю
AGAIN, AGAIN_NET = 45 * 86400, 7 * 86400      # негодный сайт проверяем снова через столько; не открывшийся раньше
CHECK_VER = 2                     # проверка стала лучше: отвергнутое прежней проверим заново
WEAK, WEAK_SEEN = 0.1, 8          # модели нравится меньшая доля превью: сайт не по вкусу
QUEUE_MAX, CHECKED_MAX = 3000, 5000
BUDGET = 15 * 60                  # дольше этого новые проверки не начинаем
OFFLINE = 8                       # столько сайтов подряд не открылись: проверяем, есть ли интернет
FRIENDS = re.compile(r"friend|partner|\blinks?\b|toplist|top[-_ ]?(?:sites|list)|best[-_ ]?sites|blogroll|webring|similar[-_ ]?sites|"
                     r"друзья|партн[её]р|каталог|ссылки|похожие сайты|топ сайтов", re.I)
PHOTOS = re.compile(r"photo|\bpics?\b|pictures|galler|\balbums?\b|\bimages\b|фото|галере|альбом", re.I)     # раздел с фото, если главная про другое
# Не сайты с фото: соцсети, поиск, магазины, службы
SERVICES = re.compile(r"^(?:google\w*|goo|youtube|youtu|facebook|fb|instagram|twitter|x|t|tiktok|pinterest|reddit|linkedin|vk|ok|telegram|"
                      r"whatsapp|discord|snapchat|threads|yandex|ya|mail|bing|yahoo|duckduckgo|amazon|ebay|aliexpress|apple|microsoft|"
                      r"mozilla|github|wikipedia|wikimedia|w3|wordpress|cloudflare|gravatar|paypal|patreon|onlyfans|fansly|boosty|linktr|"
                      r"addtoany|sharethis|creativecommons|schema|rtalabel|asacp|adobe|vimeo|spotify|twitch|steampowered|archive|jquery|"
                      r"doubleclick|statcounter|liveinternet|rambler)\.[a-z.]{2,7}$")
UNSAFE = harvest.UNSAFE


class Refused(Exception):
    """Сайт не подходит; текст показывается человеку."""


class Visitor(harvest.Fetcher):
    """Заход на незнакомый сайт: не открылся сразу, не ждём. Страницу, которую уже читали, второй раз не просим."""

    def __init__(self, delay, local):
        super().__init__(delay, local, timeout=TIMEOUT, workers=4, tries=1)
        self.pages = {}

    def page(self, url):
        if url not in self.pages:
            self.pages[url] = super().page(url)
        return self.pages[url]


def read_page(html, url):
    """Что нужно знать о странице: название, теги, страницы «друзья», ссылки на чужие сайты."""
    parser = harvest.PageParser()
    try:
        parser.feed(html)
    except Exception:
        pass
    base = harvest.clean_url(url, parser.base) if parser.base else url
    found = re.search(r"<title[^>]*>(.*?)</title>", html, re.I | re.S)
    title = " ".join(html_text.unescape(re.sub(r"<[^>]+>", " ", found.group(1))).split())[:120] if found else ""
    about = " ".join(re.findall(r"<meta[^>]+name=[\"']description[\"'][^>]*content=[\"']([^\"']*)", html, re.I)[:1])
    here, index, friends, photos = harvest.site_key(url), [], [], []
    for raw, text in parser.link_items:
        link = harvest.clean_url(base or url, raw)
        if not link or harvest.site_key(link) != here or link.rstrip("/") == url.rstrip("/"):
            continue
        if harvest.looks_like_tag_index(link) and not harvest.is_single_tag(link):
            index.append(link)
        elif len(text) < 40 and FRIENDS.search(text + " " + urlsplit(link).path.replace("/", " ")):
            friends.append(link)
        elif len(text) < 40 and PHOTOS.search(text + " " + urlsplit(link).path.replace("/", " ")):
            photos.append(link)
    return {"title": title, "about": " ".join([title, about, *parser.keywords]), "tags": harvest.page_tag_links(parser, base or url),
            "index": list(dict.fromkeys(index)), "friends": list(dict.fromkeys(friends)),
            "photos": sorted(dict.fromkeys(photos), key=len), "away": harvest.outside_links(parser, base or url)}


def pick_tags(tags, wanted):
    """Теги сайта, похожие на ваши любимые: [(имя, адрес)], самые близкие первыми."""
    one = lambda word: re.sub(r"(?<=ss|sh|ch)es$|(?<=x)es$|(?<=[^s])s$", "", re.sub(r"ies$", "y", word))      # dresses → dress, cars → car
    words = lambda name: frozenset(one(word) for word in re.findall(r"\w+", name.casefold()))
    mine, out = [(words(name), weight) for name, weight in wanted.items() if not UNSAFE.search(name)], []
    for name, url in tags.items():
        if UNSAFE.search(name + " " + url):
            continue
        have = words(name)
        value = max((weight * (1.0 if want == have else 0.7) for want, weight in mine if want and want <= have), default=0)
        if value:
            out.append((-value, len(name), name, url))
    return [(name, url) for _v, _n, name, url in sorted(out)]


def look(fetcher, place, taste, line, seen, best):
    """Показать модели превью одной страницы: сколько посмотрено, понравилось, уже есть в галерее."""
    room, place["seen"], place["good"], place["known"] = place.pop("room"), 0, 0, 0
    view, todo = harvest.page_view(fetcher.page(place["url"]) or "", place["url"]), []
    for src in dict.fromkeys(tile["src"] for tile in view["tiles"]):
        if src and src not in seen and len(todo) < room + 4 and fetcher.allowed(src):
            todo.append(src)
            fetcher.prefetch_image(src, place["url"], room=8, light=True)
    seen.update(todo)
    for src in todo:
        if place["seen"] >= room:
            break
        try:
            data = fetcher.image(src, place["url"], light=True)[0]
            with Image.open(io.BytesIO(data)) as img:
                small = img.convert("RGB")
            if min(small.size) < THUMB_MIN:
                continue
            score = taste._score(data)[0] if taste else None
        except Exception:
            continue
        place["seen"] += 1
        place["good"] += score is not None and score >= line
        place["known"] += harvest.in_gallery(small)
        small.thumbnail((320, 320))
        best.append((-(score or 0), len(best), small))


def examine(fetcher, site, row, conf, taste, offer=lambda *_: None):
    """Зайти на сайт и рассказать о нём. Не подходит: Refused. offer(страница) получает то, на что ссылается годный сайт."""
    parts = urlsplit(row["url"])
    home = f"{parts.scheme}://{parts.netloc}/"
    if not fetcher.allowed(home):
        raise Refused("сайт запрещает программам сюда заходить (robots.txt)")
    page = read_page(fetcher.page(home) or "", home)
    if UNSAFE.search(" ".join([site, row.get("text", ""), page["about"]])):
        raise Refused("не подходит по правилам безопасности")
    picked = pick_tags(page["tags"], conf["tags"])
    for address in page["index"][:2]:
        if len(picked) >= PLACES:
            break
        if fetcher.allowed(address):
            page["tags"].update(read_page(fetcher.page(address) or "", address)["tags"])
            picked = pick_tags(page["tags"], conf["tags"])
    places, verdict = [], None
    for name, url in [*picked[:PLACES], *(("", u) for u in dict.fromkeys([home, row["url"], *page["photos"][:2]]))]:
        if places and not name:                     # теги по вкусу нашлись: главная не нужна
            break
        if verdict is None or verdict["mark"] == "bad":
            verdict = harvest.probe(fetcher, url)   # один тег проверяем полностью, остальные устроены так же
            if verdict["mark"] == "bad":
                continue
        places.append({"url": url, "name": name})
    if not places:
        raise Refused(verdict["text"])
    seen, best = set(), []
    for place in places:
        place["room"] = max(3, conf["look"] // len(places))
        try:
            look(fetcher, place, taste, conf["gate"], seen, best)
        except (urllib.error.URLError, OSError, ValueError):
            place.setdefault("seen", 0)
    places.sort(key=lambda p: -(p.get("good", 0) + 1) / (p["seen"] + 4))
    offer(page["away"])
    total = {key: sum(p.get(key, 0) for p in places) for key in ("seen", "good", "known")}
    if taste and total["seen"] >= WEAK_SEEN and total["good"] < WEAK * total["seen"]:
        return {"mark": "weak", "text": f"модели нравится {total['good']} из {total['seen']} превью", "title": page["title"], "places": places, **total}
    shots = []
    for number, (_score, _n, small) in enumerate(sorted(best, key=lambda b: b[:2])[:SHOTS]):
        name = f"{harvest.safe_name(site)}-{number}.jpg"
        small.save(Path(conf["shots"]) / name, "JPEG", quality=82)
        shots.append(name)
    return {"mark": verdict["mark"], "text": verdict["text"], "title": page["title"], "places": places, "judged": bool(taste),
            "tags": len(page["tags"]), "shots": shots, **total}


class Finder:
    def __init__(self, conf):
        self.conf, self.path, self.lock = conf, Path(conf["out"]), threading.RLock()
        try:
            state = json.loads(self.path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            state = {}
        state = state if isinstance(state, dict) else {}
        self.queue, self.checked, self.read = (dict(state.get(key) or {}) for key in ("queue", "checked", "read"))
        self.read = {harvest.site_key(name) if "://" in name else name: ts for name, ts in self.read.items()}
        for site, row in list(self.checked.items()):
            if row["mark"] == "bad" and row.get("v", 1) < CHECK_VER and not re.search("robots|безопасности|не пускает", row["text"]):
                del self.checked[site]
                self.queue.setdefault(site, {"url": row["url"], "text": "", "from": row.get("from") or []})
        self.skip, self.busy, self.points = set(conf["skip"]), {}, {}
        self.live = {"reading": 0, "done": 0, "total": 0, "good": 0, "given": {}, "started": time.time(), "pid": os.getpid(), "note": ""}
        self.delay, self.local = conf.get("delay", 0.3), bool(os.environ.get("NEIRO_TEST_LOCAL"))
        self.reached = self.saved = 0.0              # когда последний раз отвечал хоть один сайт; когда писали файл

    def save(self, force=False):
        with self.lock:
            if not force and time.time() - self.saved < 2:
                return
            self.saved, rows = time.time(), {**self.queue, **self.busy}          # недопроверенное при остановке не теряется
            queue = dict(sorted(rows.items(), key=lambda kv: -self.rank(*kv))[:QUEUE_MAX])
            checked = dict(sorted(self.checked.items(), key=lambda kv: -kv[1].get("ts", 0))[:CHECKED_MAX])
            part = self.path.with_suffix(".part")
            part.write_text(json.dumps({"live": self.live, "queue": queue, "checked": checked, "read": self.read},
                                       ensure_ascii=False), encoding="utf-8")
            os.replace(part, self.path)

    def rank(self, site, row):
        """worth, посчитанный один раз: очередь длинная, а выбираем из неё часто."""
        key = len(row["from"]), row["url"], row.get("given")
        if self.points.get(site, (None,))[0] != key:
            self.points[site] = key, self.worth(row)
        return self.points[site][1]

    def worth(self, row):
        """Кого проверять раньше: данное вами, потом сайты, на которые ссылаются ваши удачные, и с вашим тегом в названии."""
        rates = self.conf["rates"]
        points = sum(10 if source == "вы" else rates.get(source, 0.5) for source in row["from"])
        text = (row.get("text", "") + " " + row["url"]).casefold()
        return points + 100 * bool(row.get("given")) + any(len(tag) > 3 and tag in text for tag in self.conf["tags"])

    def offer(self, found, source):
        """Ссылки на чужие сайты в очередь на проверку. Сколько новых."""
        fresh = 0
        with self.lock:
            for site, (url, text) in found.items():
                old = self.checked.get(site)
                if (site in self.skip or SERVICES.match(site) or UNSAFE.search(f"{site} {url} {text}")
                        or site in self.busy
                        or old and (old["mark"] != "bad" or time.time() - old["ts"] < (AGAIN_NET if old.get("net") else AGAIN)) and source != "вы"):
                    continue
                row = self.queue.setdefault(site, {"url": url, "text": text, "from": []})
                fresh += not row["from"]
                if source not in row["from"]:
                    row["from"] = (row["from"] + [source])[-20:]
                if source == "вы":
                    row["url"] = url
        return fresh

    def seed(self, urls, given=False):
        """Прочитать страницы одного сайта и его страницы «друзья»: какие чужие сайты там упомянуты. Открылась ли хоть одна."""
        source, fetcher, opened = harvest.site_key(urls[0]), Visitor(self.delay, self.local), False
        try:
            pages, done = list(urls), set()
            while pages and len(done) < 5:
                address = pages.pop(0)
                if address in done:
                    continue
                done.add(address)
                try:
                    if not fetcher.allowed(address):
                        continue
                    page = read_page(fetcher.page(address) or "", address)
                except (urllib.error.URLError, OSError, ValueError):
                    if not opened and len(done) > 1:
                        break                         # сайт не отвечает совсем
                    continue
                opened = True
                fresh = self.offer(page["away"], "вы" if given else source)
                if given:
                    with self.lock:
                        self.live["given"][source] = self.live["given"].get(source, 0) + fresh
                if not given or len(done) == 1:
                    pages += page["friends"][:3]
            return opened
        finally:
            fetcher.close()

    def online(self):
        """Есть ли интернет: отвечает ли хоть один из сайтов, которые раньше открывались."""
        known = {harvest.site_key(u): u for u in [*self.conf["seeds"], *(r["url"] for r in self.checked.values() if r["mark"] != "bad")]}
        for url in list(known.values())[:4]:
            fetcher = Visitor(self.delay, self.local)
            try:
                if not fetcher.allowed(url) or fetcher.page(url) is not False:
                    return True
            except urllib.error.HTTPError:
                return True                           # ответил ошибкой, но ответил
            except (urllib.error.URLError, OSError, ValueError):
                continue
            finally:
                fetcher.close()
        return False

    def check(self, site, row, taste):
        """(ответ о сайте, открылась ли сеть)."""
        fetcher, taste = Visitor(self.delay, self.local), taste.result() if hasattr(taste, "result") else taste
        try:
            return {**examine(fetcher, site, row, self.conf, taste, lambda away: self.offer(away, site)), "url": row["url"]}, True
        except Refused as exc:
            text, online = str(exc), not str(exc).startswith("не открылся")
        except urllib.error.HTTPError as exc:
            text, online = f"сайт не пускает программы (ошибка {exc.code})", True
        except (urllib.error.URLError, OSError) as exc:
            reason = getattr(exc, "reason", exc)
            if row["url"].startswith("https://") and (isinstance(reason, ConnectionRefusedError) or "WRONG_VERSION" in str(reason)):
                return self.check(site, {**row, "url": "http" + row["url"][5:]}, taste)       # старый сайт без https
            slow = isinstance(reason, TimeoutError) or "timed out" in str(reason)
            text, online = "не открылся: " + ("не отвечает" if slow else str(reason)[:80]), False
        except ValueError as exc:                     # адрес не найден, локальный адрес, страница слишком большая
            text, online = str(exc)[:120], not str(exc).startswith("Адрес не найден")
        except Exception as exc:
            text, online = f"не получилось проверить: {type(exc).__name__}", True
        finally:
            fetcher.close()
        return {"mark": "bad", "text": text, "url": row["url"], "ts": time.time()}, online

    def run(self, taste=None):
        conf, now = self.conf, time.time()
        for site in [s for s in self.queue if s in self.skip]:
            del self.queue[site]
        self.save(force=True)
        for site, row in conf.get("near", {}).items():          # их сборщик увидел, пока качал
            for source in row["from"]:
                self.offer({site: (row["url"], row.get("text", ""))}, source)
        for url in conf["given"]:                               # страница со списком сайтов сама может оказаться сайтом с фото
            self.offer({harvest.site_key(url): (url, "")}, "вы")
            if harvest.site_key(url) in self.queue:
                self.queue[harvest.site_key(url)]["given"] = True
        mine = {}
        if len(self.queue) < conf["limit"]:                     # проверять есть что: ваши сайты перечитаем в другой раз
            for url in [*conf["seeds"], *(row["url"] for row in self.checked.values() if row["mark"] != "bad")]:
                if now - self.read.get(harvest.site_key(url), 0) > READ_REST:
                    mine.setdefault(harvest.site_key(url), []).append(url)
        seeds = collections.deque([([url], True) for url in conf["given"]] + [(urls[:2], False) for urls in mine.values()])
        limit, jobs, began, reading, failed, offline = conf["limit"], {}, 0, 0, [], False
        with concurrent.futures.ThreadPoolExecutor(max_workers=WORKERS) as pool:
            while True:
                with self.lock:
                    while len(jobs) < WORKERS and not offline and time.time() - self.live["started"] < BUDGET:
                        ready = self.queue and began < limit
                        if seeds and (not ready or reading < READERS):        # читаем ваши сайты и тут же проверяем найденное
                            urls, given = seeds.popleft()
                            reading += 1
                            jobs[pool.submit(self.seed, urls, given)] = None, urls
                        elif ready:
                            site = max(self.queue, key=lambda name: self.rank(name, self.queue[name]))
                            self.busy[site], began = self.queue.pop(site), began + 1
                            jobs[pool.submit(self.check, site, self.busy[site], taste)] = site, self.busy[site]
                        else:
                            break
                    self.live.update(reading=len(seeds) + reading, total=max(began, min(limit, began + len(self.queue))))
                self.save()
                if not jobs:
                    break
                for job in concurrent.futures.wait(jobs, return_when=concurrent.futures.FIRST_COMPLETED).done:
                    site, row = jobs.pop(job)
                    if site is None:
                        reading, opened = reading - 1, job.result()
                        self.reached = time.time() if opened else self.reached
                        self.read[harvest.site_key(row[0])] = now if opened else now - READ_REST + 86400       # не открылся: завтра
                        continue
                    found, answered = job.result()
                    with self.lock:
                        self.live["done"] += 1
                        if answered:
                            self.reached = time.time()
                            self.keep(site, row, found)
                        else:
                            failed.append((site, row, found))
                if failed and (self.reached > failed[0][2]["ts"] or len(failed) >= OFFLINE):
                    offline = self.settle(failed)
        if failed and self.settle(failed):
            offline = True
        self.live.update(ended=time.time(), reading=0, left=len(self.queue), note="Похоже, нет интернета." if offline else "")
        self.save(force=True)

    def settle(self, failed):
        """Не открывшиеся сайты: интернет есть, значит, дело в них; нет: вернуть в очередь. True: интернета нет."""
        offline = self.reached <= failed[0][2]["ts"] and not self.online()
        with self.lock:
            for site, row, found in failed:
                if offline:
                    self.queue[site] = self.busy.pop(site)
                    self.live["done"] -= 1
                else:
                    self.keep(site, row, {**found, "net": True})
        failed.clear()
        return offline

    def keep(self, site, row, found):
        """Записать ответ о сайте."""
        self.busy.pop(site, None)
        self.checked[site] = {"ts": time.time(), **found, "from": row["from"], "v": CHECK_VER}
        self.read[site] = time.time()                           # на кого он ссылается, уже видели
        good = found["mark"] in ("ok", "warn")
        self.live["good"] += good
        print(f"{site}: {found['mark']}, {found['text']}", flush=True)
        if good:
            self.save(force=True)                               # хорошее показываем сразу


def main(argv=None):
    parser = argparse.ArgumentParser(description="Искатель новых сайтов для NEIRO")
    parser.add_argument("conf", help="файл JSON с настройками от панели")
    conf = json.loads(Path(parser.parse_args(argv).conf).read_text(encoding="utf-8"))
    try:
        os.nice(5)                                    # кнопки панели важнее
    except (OSError, AttributeError):
        pass
    Path(conf["shots"]).mkdir(parents=True, exist_ok=True)
    harvest.load_known(conf.get("known"))

    def load():
        try:
            return harvest.Taste.load(conf["judge"]) if conf.get("judge") else None
        except Exception as exc:                      # без модели тоже полезно: превью увидит человек
            print(f"Модель не запустилась, ищу без неё: {type(exc).__name__}: {str(exc)[:200]}", flush=True)
    finder, loader = Finder(conf), concurrent.futures.ThreadPoolExecutor(1)
    finder.run(loader.submit(load))                   # страницы читаем, пока нейросеть просыпается
    print(f"Проверено: {finder.live['done']}, подошло: {finder.live['good']}, в очереди: {len(finder.queue)}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
