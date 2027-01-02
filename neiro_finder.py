#!/usr/bin/env python3
"""Искатель новых сайтов для NEIRO. Запускает панель: «Сайты» → «Найти новые сайты».

Сайты с фото ссылаются друг на друга: «друзья», «партнёры», каталоги. Искатель собирает такие ссылки на ваших
сайтах и на страницах, которые вы дали, а потом сам заходит на каждый новый сайт: можно ли с него качать, есть ли
там теги по вашему вкусу, нравятся ли превью вашей модели и нет ли этих фото у вас. Хорошие сайты сами становятся
источником ссылок, поэтому поиск растёт. Правила те же, что у сборщика: robots.txt соблюдаем, входы и капчу не обходим."""
import argparse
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

WORKERS = 5                       # столько сайтов проверяем сразу; к каждому сайту запросы идут по одному
PLACES, SHOTS = 4, 6              # тегов взять с сайта; превью сохранить для экрана
THUMB_MIN = 100                   # мельче этого превью судить нельзя
READ_REST = 7 * 86400             # страницы ваших сайтов перечитываем раз в неделю
AGAIN = 45 * 86400                # негодный сайт проверяем снова через столько
QUEUE_MAX, CHECKED_MAX = 3000, 5000
BUDGET = 15 * 60                  # дольше этого новые проверки не начинаем
OFFLINE = 8                       # столько сайтов подряд не открылись по сети: интернета нет, очередь не трогаем
FRIENDS = re.compile(r"friend|partner|\blinks?\b|toplist|top[-_ ]?(?:sites|list)|best[-_ ]?sites|blogroll|webring|similar[-_ ]?sites|"
                     r"друзья|партн[её]р|каталог|ссылки|похожие сайты|топ сайтов", re.I)
# Не сайты с фото: соцсети, поиск, магазины, службы
SERVICES = re.compile(r"^(?:google\w*|goo|youtube|youtu|facebook|fb|instagram|twitter|x|t|tiktok|pinterest|reddit|linkedin|vk|ok|telegram|"
                      r"whatsapp|discord|snapchat|threads|yandex|ya|mail|bing|yahoo|duckduckgo|amazon|ebay|aliexpress|apple|microsoft|"
                      r"mozilla|github|wikipedia|wikimedia|w3|wordpress|cloudflare|gravatar|paypal|patreon|onlyfans|fansly|boosty|linktr|"
                      r"addtoany|sharethis|creativecommons|schema|rtalabel|asacp|adobe|vimeo|spotify|twitch|steampowered|archive|jquery|"
                      r"doubleclick|statcounter|liveinternet|rambler)\.[a-z.]{2,7}$")
UNSAFE = harvest.UNSAFE


class Refused(Exception):
    """Сайт не подходит; текст показывается человеку."""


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
    here, index, friends = harvest.site_key(url), [], []
    for raw, text in parser.link_items:
        link = harvest.clean_url(base or url, raw)
        if not link or harvest.site_key(link) != here or link.rstrip("/") == url.rstrip("/"):
            continue
        if harvest.looks_like_tag_index(link) and not harvest.is_single_tag(link):
            index.append(link)
        elif len(text) < 40 and FRIENDS.search(text + " " + urlsplit(link).path.replace("/", " ")):
            friends.append(link)
    return {"title": title, "about": " ".join([title, about, *parser.keywords]), "tags": harvest.page_tag_links(parser, base or url),
            "index": list(dict.fromkeys(index)), "friends": list(dict.fromkeys(friends)), "away": harvest.outside_links(parser, base or url)}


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
    view = harvest.page_view(fetcher.page(place["url"]) or "", place["url"])
    for tile in view["tiles"]:
        if place["seen"] >= room:
            break
        src = tile["src"]
        if not src or src in seen or not fetcher.allowed(src):
            continue
        seen.add(src)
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
    for name, url in [*picked[:PLACES], ("", home), ("", row["url"])]:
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
        self.skip = set(conf["skip"])
        self.live = {"stage": "read", "done": 0, "total": 0, "good": 0, "started": time.time(), "pid": os.getpid(), "note": ""}
        self.delay, self.local = conf.get("delay", 0.5), bool(os.environ.get("NEIRO_TEST_LOCAL"))

    def save(self):
        with self.lock:
            queue = dict(sorted(self.queue.items(), key=lambda kv: -self.worth(kv[1]))[:QUEUE_MAX])
            checked = dict(sorted(self.checked.items(), key=lambda kv: -kv[1].get("ts", 0))[:CHECKED_MAX])
            part = self.path.with_suffix(".part")
            part.write_text(json.dumps({"live": self.live, "queue": queue, "checked": checked, "read": self.read},
                                       ensure_ascii=False), encoding="utf-8")
            os.replace(part, self.path)

    def worth(self, row):
        """Кого проверять раньше: данное вами, потом сайты, на которые ссылаются ваши удачные, и с вашим тегом в названии."""
        rates = self.conf["rates"]
        points = sum(10 if source == "вы" else rates.get(source, 0.5) for source in row["from"])
        text = (row.get("text", "") + " " + row["url"]).casefold()
        return points + any(len(tag) > 3 and tag in text for tag in self.conf["tags"])

    def offer(self, found, source):
        """Ссылки на чужие сайты в очередь на проверку. Сколько новых."""
        fresh = 0
        with self.lock:
            for site, (url, text) in found.items():
                old = self.checked.get(site)
                if (site in self.skip or SERVICES.match(site) or UNSAFE.search(f"{site} {url} {text}")
                        or old and (old["mark"] != "bad" or time.time() - old["ts"] < AGAIN) and source != "вы"):
                    continue
                row = self.queue.setdefault(site, {"url": url, "text": text, "from": []})
                fresh += not row["from"]
                if source not in row["from"]:
                    row["from"] = (row["from"] + [source])[-20:]
                if source == "вы":
                    row["url"] = url
        return fresh

    def seed(self, url, given=False):
        """Прочитать страницу и её страницы «друзья»: какие чужие сайты там упомянуты."""
        source = harvest.site_key(url)
        fetcher = harvest.Fetcher(self.delay, self.local, timeout=12.0)
        try:
            pages, done = [url], set()
            while pages and len(done) < 5:
                address = pages.pop(0)
                if address in done or not fetcher.allowed(address):
                    continue
                done.add(address)
                page = read_page(fetcher.page(address) or "", address)
                self.offer(page["away"], "вы" if given else source)
                if not given or len(done) == 1:
                    pages += page["friends"][:4]
            return True
        except (urllib.error.URLError, OSError, ValueError):
            return False
        finally:
            fetcher.close()

    def check(self, site, row, taste):
        """(ответ о сайте, открылась ли сеть)."""
        fetcher = harvest.Fetcher(self.delay, self.local, timeout=12.0)
        try:
            return {**examine(fetcher, site, row, self.conf, taste, lambda away: self.offer(away, site)), "url": row["url"]}, True
        except Refused as exc:
            text, online = str(exc), not str(exc).startswith("не открылся")
        except urllib.error.HTTPError as exc:
            text, online = f"сайт не пускает программы (ошибка {exc.code})", True
        except (urllib.error.URLError, OSError) as exc:
            text, online = f"не открылся: {str(getattr(exc, 'reason', exc))[:80]}", False
        except ValueError as exc:                     # адрес не найден, локальный адрес, страница слишком большая
            text, online = str(exc)[:120], not str(exc).startswith("Адрес не найден")
        except Exception as exc:
            text, online = f"не получилось проверить: {type(exc).__name__}", True
        finally:
            fetcher.close()
        return {"mark": "bad", "text": text, "url": row["url"]}, online

    def run(self, taste=None):
        conf, now = self.conf, time.time()
        for site in [s for s in self.queue if s in self.skip]:
            del self.queue[site]
        for site, row in conf.get("near", {}).items():          # их сборщик увидел, пока качал
            for source in row["from"]:
                self.offer({site: (row["url"], row.get("text", ""))}, source)
        seeds = [(url, True) for url in conf["given"]] + [
            (url, False) for url in dict.fromkeys([*conf["seeds"], *(row["url"] for row in self.checked.values() if row["mark"] != "bad")])
            if now - self.read.get(url, 0) > READ_REST]
        for url in conf["given"]:                               # страница со списком сайтов сама может оказаться сайтом с фото
            self.offer({harvest.site_key(url): (url, "")}, "вы")
        self.live["total"] = len(seeds)
        self.save()
        dead = 0
        with concurrent.futures.ThreadPoolExecutor(max_workers=WORKERS) as pool:
            jobs = {pool.submit(self.seed, url, given): url for url, given in seeds}
            for job in concurrent.futures.as_completed(jobs):
                with self.lock:
                    self.live["done"] += 1
                    if job.result():
                        self.read[jobs[job]] = now
                self.save()
            limit, jobs, began = conf["limit"], {}, 0
            self.live.update(stage="check", done=0, total=min(limit, len(self.queue)))
            while True:
                with self.lock:
                    while (len(jobs) < WORKERS and began < limit and self.queue and dead < OFFLINE
                           and time.time() - self.live["started"] < BUDGET):
                        site = max(self.queue, key=lambda name: self.worth(self.queue[name]))
                        row, began = self.queue.pop(site), began + 1
                        jobs[pool.submit(self.check, site, row, taste)] = site, row
                    self.live["total"] = max(began, min(limit, began + len(self.queue)))
                self.save()
                if not jobs:
                    break
                for job in concurrent.futures.wait(jobs, return_when=concurrent.futures.FIRST_COMPLETED).done:
                    site, row = jobs.pop(job)
                    found, online = job.result()
                    with self.lock:
                        dead = 0 if online else dead + 1
                        self.live["done"] += 1
                        tries = row.get("tries", 0) + 1
                        if not online and tries < 2:            # может быть, виноват интернет: попробуем в другой раз
                            self.queue[site] = {**row, "tries": tries}
                            continue
                        self.queue.pop(site, None)
                        self.checked[site] = {**found, "from": row["from"], "ts": time.time()}
                        self.read[row["url"]] = time.time()         # на кого он ссылается, уже видели
                        self.live["good"] += found["mark"] != "bad"
                        print(f"{site}: {found['mark']}, {found['text']}", flush=True)
        self.live.update(stage="", ended=time.time(), left=len(self.queue), note="Похоже, нет интернета." if dead >= OFFLINE else "")
        self.save()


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
    finder, taste = Finder(conf), None
    if conf.get("judge"):
        try:
            taste = harvest.Taste.load(conf["judge"])
        except Exception as exc:                      # без модели тоже полезно: превью увидит человек
            print(f"Модель не запустилась, ищу без неё: {type(exc).__name__}: {str(exc)[:200]}", flush=True)
    finder.run(taste)
    print(f"Проверено: {finder.live['done']}, подошло: {finder.live['good']}, в очереди: {len(finder.queue)}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
