#!/usr/bin/env python3
"""Искатель новых сайтов для NEIRO. Запускает панель: «Сайты» → «Найти новые сайты».

Сайты с фото ссылаются друг на друга: «друзья», «партнёры», каталоги. Искатель собирает такие ссылки на ваших
сайтах и на страницах, которые вы дали, а потом сам заходит на каждый новый сайт: можно ли с него качать, есть ли
там теги по вашему вкусу, нравятся ли превью вашей модели и нет ли этих фото у вас. Хорошие сайты сами становятся
источником ссылок, поэтому поиск растёт. Правила те же, что у сборщика: robots.txt соблюдаем, входы и капчу не обходим."""
import argparse
import collections
import concurrent.futures
import contextlib
import html as html_text
import io
import json
import os
import re
import sys
import threading
import time
import urllib.error
import urllib.request
from pathlib import Path
from urllib.parse import urlencode, urlsplit

import neiro_harvest as harvest
from PIL import Image

WATCHED = 4                       # и столько, пока вы открываете сайт
WORKERS, READERS = 16, 4          # столько сайтов открываем сразу; из них под чтение ваших сайтов, когда есть что проверять
TIMEOUT = 8.0                     # дольше незнакомый сайт не ждём
SHOTS_MIN = 3                     # меньше картинок открылось: показывать нечего
PLACES, SHOTS = 4, 6              # тегов взять с сайта; превью сохранить для экрана
SEARCHES = 3                      # сколько тегов спросить у поиска самого сайта
THUMB_MIN = 100                   # мельче этого превью судить нельзя
READ_REST = 7 * 86400             # страницы ваших сайтов перечитываем раз в неделю
AGAIN, AGAIN_NET = 45 * 86400, 7 * 86400      # негодный сайт проверяем снова через столько; не открывшийся раньше
CHECK_VER = 4                     # проверка стала лучше: отвергнутое прежней проверим заново
WEAK, WEAK_SEEN = 0.1, 8          # модели нравится меньшая доля превью: сайт не по вкусу
QUEUE_MAX, CHECKED_MAX = 3000, 5000
HUNGRY, JUMPS = 150, 10           # очередь короче: собираем ссылки подробнее; столько «/out/15» с сайта проверить, куда ведут
STRONG = 0.2                      # хороший сайт: модели нравится хотя бы такая доля превью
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
# Реклама, счётчики, вебкамеры и прочее, где фото заведомо нет
JUNK = re.compile(r"click|traffic|adserv|adsby|banner|webmaster|^awm|affiliat|sitemap|analytic|counter|webhost|casino|poker|livesex|"
                  r"(?<![a-z])cams?(?![a-z])|webcam|chat|dating|escort|pharm|crypto|auctollo")
PHOTO_NAME = re.compile(r"photo|foto|pics?(?![a-z])|pictur|galler|image|album|babes|nude|erotic|model|lingerie", re.I)
OTHER_NAME = re.compile(r"tube|video|movie|vids?(?![a-z])|xvid|stream|game|stor(?:y|ies)|toon|hentai|comic|anime|manga|rule34", re.I)
UNSAFE = harvest.UNSAFE
SEARCH_API = "https://api.search.brave.com/res/v1/web/search"      # официальный поиск для программ, по ключу человека
ASK_SEARCH, ASK_MINE, ASK_KNOWN = 50, 30, 20      # очередь по запросу: найденное поисковиком, ваши сайты, уже найденные хорошие


class Refused(Exception):
    """Сайт не подходит; текст показывается человеку."""


class Visitor(harvest.Fetcher):
    """Заход на незнакомый сайт: не открылся сразу, не ждём. Страницу, которую уже читали, второй раз не просим."""

    def __init__(self, delay, local):
        super().__init__(delay, local, timeout=TIMEOUT, workers=4, tries=1)
        self.whole = 1.5 * TIMEOUT
        self.pages, self.dead, self.alive = {}, {}, set()

    def _get(self, url, *args, **more):
        host = urlsplit(url).netloc
        if host in self.dead:                         # не ответил один раз, второй раз не ждём
            raise urllib.error.URLError(self.dead[host])
        try:
            got = super()._get(url, *args, **more)
        except urllib.error.HTTPError:
            self.alive.add(host)
            raise
        except (urllib.error.URLError, OSError) as exc:
            if host not in self.alive:
                self.dead[host] = getattr(exc, "reason", exc)
            raise
        self.alive.add(host)
        return got

    def target(self, url):
        """Куда ведёт «/out/15», не открывая сам адрес назначения. Никуда: None."""
        try:
            if not self.allowed(url):
                return None
            self._turn(urlsplit(url).netloc.lower(), True)
            return self._open(url, {"User-Agent": harvest.USER_AGENT}, 1, jump=True)[1]
        except (urllib.error.URLError, OSError, ValueError):
            return None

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
    here, index, friends, photos, jumps = harvest.site_key(url), [], [], [], {}
    for raw, text in parser.link_items:
        link = harvest.clean_url(base or url, raw)
        if not link or harvest.site_key(link) != here or link.rstrip("/") == url.rstrip("/"):
            continue
        if harvest.leads_away(link) and harvest.unwrap(link, url) == link:
            jumps.setdefault(link, text[:80])
        elif harvest.looks_like_tag_index(link) and not harvest.is_single_tag(link):
            index.append(link)
        elif len(text) < 40 and FRIENDS.search(text + " " + urlsplit(link).path.replace("/", " ")):
            friends.append(link)
        elif len(text) < 40 and PHOTOS.search(text + " " + urlsplit(link).path.replace("/", " ")):
            photos.append(link)
    return {"title": title, "about": " ".join([title, about, *parser.keywords]), "tags": harvest.page_tag_links(parser, base or url),
            "index": list(dict.fromkeys(index)), "friends": list(dict.fromkeys(friends)),
            "photos": sorted(dict.fromkeys(photos), key=len), "jumps": jumps, "away": harvest.outside_links(parser, base or url)}


def gather(fetcher, page, links, friends=0):
    """Ссылки страницы на чужие сайты в links. friends: сколько её страниц «друзья» открыть и узнать, куда ведут «/out/15»."""
    links.update(page["away"])
    jumps = dict(page["jumps"])
    for address in page["friends"][:friends]:
        try:
            if fetcher.allowed(address):
                more = read_page(fetcher.page(address) or "", address)
                links.update(more["away"])
                jumps = {**more["jumps"], **jumps}
        except (urllib.error.URLError, OSError, ValueError):
            continue
    for link, text in list(jumps.items())[:JUMPS if friends else 0]:
        goal = fetcher.target(link)
        site = harvest.site_key(goal) if goal and goal.startswith("http") else ""
        if "." in site and site != harvest.site_key(link):
            links.setdefault(site, (goal[:300], text))


def stems(name):
    """Слова без окончаний множественного числа: dresses → dress, cars → car."""
    return frozenset(re.sub(r"(?<=ss|sh|ch)es$|(?<=x)es$|(?<=[^s])s$", "", re.sub(r"ies$", "y", word)) for word in re.findall(r"[^\W_]+", name.casefold()))


def pick_tags(tags, wanted):
    """Теги сайта, похожие на ваши любимые: [(имя, адрес)], самые близкие первыми."""
    mine, out = [(stems(name), weight) for name, weight in wanted.items() if not UNSAFE.search(name)], []
    for name, url in tags.items():
        if UNSAFE.search(name + " " + url):
            continue
        have = stems(name)
        value = max((weight * (1.0 if want == have else 0.7) for want, weight in mine if want and want <= have), default=0)
        if value:
            out.append((-value, len(name), name, url))
    return [(name, url) for _v, _n, name, url in sorted(out)]


def find_tags(fetcher, page, wanted):
    """pick_tags по главной, а если там мало, то и по страницам со списком всех тегов."""
    picked = pick_tags(page["tags"], wanted)
    for address in page["index"][:2]:
        if len(picked) >= PLACES:
            break
        if fetcher.allowed(address):
            page["tags"].update(read_page(fetcher.page(address) or "", address)["tags"])
            picked = pick_tags(page["tags"], wanted)
    return picked


def site_search(fetcher, home, phrase):
    """Поиск самого сайта: адрес ответа на запрос. None: поиска нет, он закрыт для программ или показывает не то."""
    html, need = fetcher.page(home) or "", stems(phrase)
    for form in re.findall(r"<form\b.*?</form>", html, re.I | re.S)[:10]:
        head = form[:form.find(">") + 1]
        field = re.search(r"<input\b[^>]*\bname\s*=\s*[\"']?(q|query|search|search_query|keywords?|s)\b", form, re.I)
        if not field or re.search(r"method\s*=\s*[\"']?post", head, re.I):
            continue
        action = re.search(r"action\s*=\s*[\"']([^\"']*)", head, re.I)
        url = (harvest.clean_url(home, action[1]) if action and action[1] else home) or home
        url = url.split("?")[0] + "?" + urlencode({field[1]: phrase})
        if harvest.site_key(url) != harvest.site_key(home) or not fetcher.allowed(url):
            continue
        answer = fetcher.page(url) or ""
        usual = {t["url"] for t in harvest.page_view(html, home, True)["tiles"]}
        tiles = [t for t in harvest.page_view(answer, url, True)["tiles"] if t["url"] not in usual]
        named = sum(need <= stems(t["text"] + " " + urlsplit(t["url"]).path) for t in tiles)
        if len(tiles) >= 4 and (named >= 2 or not any(t["text"] for t in tiles) and need <= stems(read_page(answer, url)["title"])):
            return url
    return None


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


def examine(fetcher, site, row, conf, taste, links, hungry=False):
    """Зайти на сайт и рассказать о нём. Не подходит: Refused. В links складывает чужие сайты, на которые он ссылается."""
    parts = urlsplit(row["url"])
    home = f"{parts.scheme}://{parts.netloc}/"
    if not fetcher.allowed(home):
        raise Refused("сайт запрещает программам сюда заходить (robots.txt)")
    page, front = read_page(fetcher.page(home) or "", home), harvest.page_view(fetcher.page(home) or "", home, True)
    films = front["videos"] > len(front["tiles"])    # сайт в основном про видео: берём его только ради раздела с фото
    if UNSAFE.search(" ".join([site, row.get("text", ""), page["about"]])):
        raise Refused("не подходит по правилам безопасности")
    if row.get("given") or len(page["away"]) >= 10 or len(front["tiles"]) + front["videos"] >= 4:
        gather(fetcher, page, links, 2 if hungry else 0)      # сайт по теме: его соседи пригодятся, даже если сам не подойдёт
    phrase, asked = conf.get("phrase"), []
    if phrase:                                      # что просили: тег, поиск самого сайта, страница из поисковика
        asks = phrase.split(", ")
        same = [find_tags(fetcher, page, {ask: 1.0}) for ask in asks]      # сначала по одному на каждый тег, потом остальные похожие
        asked = list(dict.fromkeys([*(tags[0] for tags in same if tags), *(t for tags in same for t in tags), *find_tags(fetcher, page, conf["ask"])]))
        for ask in [] if asked else asks[:SEARCHES]:
            with contextlib.suppress(urllib.error.URLError, OSError, ValueError):
                url = site_search(fetcher, home, ask)
                asked += [(ask, url)] if url else []
        if not asked and row["url"] != home:
            asked = [(ask, row["url"]) for ask in asks if stems(ask) <= stems(row.get("text", "") + " " + parts.path)][:1]
    picked = asked or find_tags(fetcher, page, conf["tags"])
    places, verdict, why = [], None, []
    todo = [*picked[:max(PLACES, len(phrase.split(", ")) if phrase else 0)], *(("", u) for u in dict.fromkeys([home, row["url"], *page["photos"][:2]]))]
    if films:
        todo = [*(("", u) for u in page["photos"][:3]), *todo]
    for name, url in todo:
        if places and (not name or films):          # теги по вкусу нашлись: главная не нужна
            break
        if verdict is None or verdict["mark"] == "bad":
            verdict = harvest.probe(fetcher, url)   # один тег проверяем полностью, остальные устроены так же
            if verdict["mark"] == "bad":
                why.append(verdict["text"])
                continue
        places.append({"url": url, "name": name, **({"ask": True} if (name, url) in asked else {})})
    if not places:
        raise Refused(harvest.ONLY_FILMS if films else next((text for text in why if text.startswith("превью")), why[0]))
    seen, best = set(), []
    for place in places:
        place["room"] = max(3, conf["look"] // len(places))
        try:
            look(fetcher, place, taste, conf["gate"], seen, best)
        except (urllib.error.URLError, OSError, ValueError):
            place.setdefault("seen", 0)
    places = [p for p in places if p["seen"]]
    if len(best) < SHOTS_MIN:
        raise Refused("превью есть, но картинки не открываются или совсем мелкие")
    places.sort(key=lambda p: -(p.get("good", 0) + 1) / (p["seen"] + 4))
    total = {key: sum(p.get(key, 0) for p in places) for key in ("seen", "good", "known")}
    hit = any(p.get("ask") for p in places)          # нашла то, что просили: показываем, даже если модели не по вкусу
    if taste and not hit and total["seen"] >= WEAK_SEEN and total["good"] < WEAK * total["seen"]:
        return {"mark": "weak", "text": f"модели нравится {total['good']} из {total['seen']} превью", "title": page["title"], "places": places, **total}
    shots = []
    for number, (_score, _n, small) in enumerate(sorted(best, key=lambda b: b[:2])[:SHOTS]):
        name = f"{harvest.safe_name(site)}-{number}.jpg"
        small.save(Path(conf["shots"]) / name, "JPEG", quality=82)
        shots.append(name)
    for place in places if conf.get("pages") else ():      # «Посмотреть» откроет эти страницы сразу, без сети
        harvest.keep_page(conf["pages"], place["url"], fetcher.page(place["url"]) or "")
    return {"mark": verdict["mark"], "text": verdict["text"], "title": page["title"], "places": places, "judged": bool(taste),
            "tags": len(page["tags"]), "shots": shots, "query": phrase if hit else "", **total}


class Finder:
    def __init__(self, conf):
        self.conf, self.path, self.lock = conf, Path(conf["out"]), threading.RLock()
        try:
            state = json.loads(self.path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            state = {}
        state = state if isinstance(state, dict) else {}
        self.queue, self.checked, self.read = (dict(state.get(key) or {}) for key in ("queue", "checked", "read"))
        self.read = {harvest.site_key(name) if "://" in name else name: ts for name, ts in self.read.items()} if state.get("v", 1) >= CHECK_VER else {}
        for site, row in list(self.checked.items()):
            closed = re.search("robots|безопасности|не пускает", row["text"])
            if row["mark"] == "bad" and (row.get("v", 1) < CHECK_VER and not closed or conf.get("again") and row.get("net")):
                del self.checked[site]
                self.queue.setdefault(site, {"url": row["url"], "text": "", "from": row.get("from") or []})
        self.skip, self.busy, self.points, self.phrase = set(conf["skip"]), {}, {}, conf.get("phrase") or ""
        self.queue = {site: {k: v for k, v in row.items() if k not in ("must", "again")} for site, row in self.queue.items()
                      if (self.checked.get(site) or {"mark": "bad"})["mark"] == "bad"}
        for site, row in self.checked.items():       # найденные прежней проверкой: вдруг там одни видео. Из списка их пока не убираем
            if row["mark"] in ("ok", "warn") and row.get("v", 1) < CHECK_VER and site not in self.skip:
                self.queue[site] = {"url": row["url"], "text": "", "from": row.get("from") or [], "again": True}
        if self.phrase:                              # запрос проверяем и на ваших сайтах, и на уже найденных
            for site, row in self.checked.items():
                if row["mark"] != "bad" and site not in self.skip:
                    self.queue[site] = {"url": row["url"], "text": "", "from": row.get("from") or [], "must": ASK_KNOWN}
            for url in conf.get("own") or []:
                self.skip.discard(harvest.site_key(url))
                self.queue[harvest.site_key(url)] = {"url": url, "text": "", "from": ["ваш сайт"], "must": ASK_MINE}
        self.live = {"reading": 0, "done": 0, "total": 0, "good": 0, "ask": self.phrase, "web": "", "goal": conf.get("goal") or 1000, "left": 0, "given": {}, "started": time.time(), "pid": os.getpid(), "note": ""}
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
            part.write_text(json.dumps({"live": self.live, "queue": queue, "checked": checked, "read": self.read, "v": CHECK_VER},
                                       ensure_ascii=False), encoding="utf-8")
            os.replace(part, self.path)

    def rank(self, site, row):
        """worth, посчитанный один раз: очередь длинная, а выбираем из неё часто."""
        key = len(row["from"]), row["url"], row.get("given"), row.get("must"), row.get("again")
        if self.points.get(site, (None,))[0] != key:
            self.points[site] = key, self.worth(row)
        return self.points[site][1]

    def worth(self, row):
        """Кого проверять раньше: данное вами, потом сайты, на которые ссылаются ваши удачные, и с вашим тегом в названии."""
        points = row.get("must", 0) + 5 * bool(row.get("again")) + sum(10 if source == "вы" else 2 if source == "поиск" else self.rate(source) for source in row["from"])
        text = (row.get("text", "") + " " + row["url"]).casefold()
        points += 0.6 * bool(PHOTO_NAME.search(text)) - 1.2 * bool(OTHER_NAME.search(text))      # «tube» и «video» в последнюю очередь
        return points + 100 * bool(row.get("given")) + any(len(tag) > 3 and tag in text for tag in [*self.conf["tags"], *(self.conf.get("ask") or {})])

    def rate(self, source):
        """Насколько хороши соседи этого сайта: у любимых лучше, у негодных хуже."""
        row = self.checked.get(source)
        if source in self.conf["rates"] or not row:
            return self.conf["rates"].get(source, 0.5)
        return 0.4 + row.get("good", 0) / max(8, row.get("seen", 0)) if row["mark"] in ("ok", "warn") else 0.15

    def web(self, key):
        """Сайты из поисковика по ключу. Возвращает, что сказать человеку, если не вышло."""
        asks = self.phrase.split(", ")
        for number, (page, ask) in enumerate((page, ask) for page in range(max(1, 3 // len(asks))) for ask in asks):
            if number:
                time.sleep(1.1)                       # не чаще раза в секунду: так просит поисковик
            url = SEARCH_API + "?" + urlencode({"q": ask + " photo gallery", "count": 20, "offset": page, "safesearch": "off"})
            try:
                with urllib.request.urlopen(urllib.request.Request(url, headers={"Accept": "application/json", "X-Subscription-Token": key}), timeout=15) as response:
                    rows = (json.loads(response.read(4_000_000)).get("web") or {}).get("results") or []
            except urllib.error.HTTPError as exc:
                return ("Лимит поиска по ключу кончился." if exc.code in (402, 429) else f"Поисковик не принял ключ (ошибка {exc.code}).") if not number else ""
            except (urllib.error.URLError, OSError, ValueError):
                return "Поисковик не ответил." if not number else ""
            self.offer({harvest.site_key(r["url"]): (r["url"][:300], str(r.get("title") or "")[:80]) for r in rows
                        if str(r.get("url")).startswith("http")}, "поиск", ASK_SEARCH)
            if len(rows) < 20 and len(asks) == 1:
                break
        return ""

    def offer(self, found, source, must=0):
        """Ссылки на чужие сайты в очередь на проверку. Сколько новых."""
        fresh = 0
        with self.lock:
            for site, (url, text) in found.items():
                old = self.checked.get(site)
                if (site in self.skip or SERVICES.match(site) or JUNK.search(site) or UNSAFE.search(f"{site} {url} {text}")
                        or site in self.busy
                        or old and (old["mark"] != "bad" or time.time() - old["ts"] < (AGAIN_NET if old.get("net") else AGAIN)) and source != "вы"):
                    continue
                row = self.queue.setdefault(site, {"url": url, "text": text, "from": []})
                fresh += not row["from"]
                if source not in row["from"]:
                    row["from"] = (row["from"] + [source])[-20:]
                if source == "вы":
                    row["url"] = url
                if must:
                    row.update(url=url, text=text, must=must)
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
                links = {}
                gather(fetcher, {**page, "friends": []}, links, 1)      # страницы «друзья» откроем ниже сами
                fresh = self.offer(links, "вы" if given else source)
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
        """(ответ о сайте, открылась ли сеть, на какие сайты он ссылается)."""
        fetcher, links = Visitor(self.delay, self.local), {}
        taste = taste.result() if hasattr(taste, "result") else taste
        try:
            return {**examine(fetcher, site, row, self.conf, taste, links, len(self.queue) < HUNGRY), "url": row["url"]}, True, links
        except Refused as exc:
            text, online = str(exc), not str(exc).startswith("не открылся")
        except urllib.error.HTTPError as exc:
            text, online = f"сайт не пускает программы (ошибка {exc.code})" if exc.code in (401, 403, 429, 503) else f"страница не открылась (ошибка {exc.code})", True
        except (urllib.error.URLError, OSError) as exc:
            reason = getattr(exc, "reason", exc)
            if row["url"].startswith("https://") and (isinstance(reason, ConnectionRefusedError) or "WRONG_VERSION" in str(reason)):
                return self.check(site, {**row, "url": "http" + row["url"][5:]}, taste)       # старый сайт без https
            slow = isinstance(reason, TimeoutError) or "timed out" in str(reason)
            cut = isinstance(reason, ConnectionResetError) or "EOF" in str(reason)
            text, online = "не открылся: " + ("не отвечает" if slow else "соединение оборвалось, так бывает, когда сайт блокирует провайдер" if cut else
                                              "не принимает соединение" if isinstance(reason, ConnectionRefusedError) else str(reason)[:80]), False
        except ValueError as exc:                     # адрес не найден, локальный адрес, страница слишком большая
            text, online = str(exc)[:120], not str(exc).startswith("Адрес не найден")
        except Exception as exc:
            text, online = f"не получилось проверить: {type(exc).__name__}", True
        finally:
            fetcher.close()
        return {"mark": "bad", "text": text, "url": row["url"], "ts": time.time()}, online, links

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
        self.offer({harvest.site_key(url): (url, "") for url in conf.get("found") or []}, "поиск", ASK_SEARCH)      # вы скопировали их из поисковика
        mine = {}
        if len(self.queue) < HUNGRY:                            # проверять есть что: ваши сайты перечитаем в другой раз
            for url in [*conf["seeds"], *(row["url"] for row in self.checked.values() if row["mark"] != "bad")]:
                if now - self.read.get(harvest.site_key(url), 0) > READ_REST:
                    mine.setdefault(harvest.site_key(url), []).append(url)
        seeds = collections.deque([([url], True) for url in conf["given"]] + [(urls[:2], False) for urls in mine.values()])
        limit, jobs, began, reading, failed, offline = conf["limit"], {}, 0, 0, [], False
        goal, until = self.live["goal"], self.live["started"] + conf.get("budget", 900)
        with concurrent.futures.ThreadPoolExecutor(max_workers=WORKERS) as pool:
            if self.phrase and os.environ.get("NEIRO_SEARCH_KEY"):
                jobs[pool.submit(self.web, os.environ["NEIRO_SEARCH_KEY"])] = "", {}
            while True:
                with self.lock:
                    while len(jobs) < (WATCHED if self.watched() else WORKERS) and not offline and time.time() < until:
                        site = max(self.queue, key=lambda name: self.rank(name, self.queue[name])) if self.queue and began < limit else None
                        enough = self.live["good"] >= goal       # нашли сколько просили: доделываем только то, что вы дали сами
                        ready = site and (not enough or self.queue[site].get("given") or self.queue[site].get("must"))
                        if seeds and (seeds[0][1] or not enough) and (not ready or reading < READERS):      # читаем ваши и тут же проверяем найденное
                            urls, given = seeds.popleft()
                            reading += 1
                            jobs[pool.submit(self.seed, urls, given)] = None, urls
                        elif ready:
                            self.busy[site], began = self.queue.pop(site), began + 1
                            jobs[pool.submit(self.check, site, self.busy[site], taste)] = site, self.busy[site]
                        else:
                            break
                    self.live.update(reading=reading, total=began, left=len(self.queue))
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
                    if not site:
                        self.live["web"] = job.result()
                        continue
                    found, answered, links = job.result()
                    with self.lock:
                        self.live["done"] += 1
                        if answered:
                            self.reached = time.time()
                            self.keep(site, row, found)
                            self.offer(links, "вы" if row.get("given") and found["mark"] == "bad" else site)
                        else:
                            failed.append((site, row, found))
                if failed and (self.reached > failed[0][2]["ts"] or len(failed) >= OFFLINE):
                    offline = self.settle(failed)
        if failed and self.settle(failed):
            offline = True
        self.live.update(ended=time.time(), reading=0, late=time.time() >= until, left=len(self.queue), note="Похоже, нет интернета." if offline else "")
        self.save(force=True)

    def watched(self):
        """Вы прямо сейчас открываете сайт: уступаем ему интернет."""
        try:
            return time.time() - os.stat(self.conf.get("viewing") or "").st_mtime < 10
        except OSError:
            return False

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
        old = self.checked.get(site)
        if old and old["mark"] != "bad" and found["mark"] == "bad" and (row.get("must") or found.get("net")):
            return                                              # был хорошим, сейчас не ответил: прежний ответ не теряем
        self.checked[site] = {"ts": time.time(), **found, "from": row["from"], "v": CHECK_VER}
        self.read[site] = time.time()                           # на кого он ссылается, уже видели
        good = found["mark"] in ("ok", "warn") and not row.get("again")      # перепроверенный не новый: в счёт найденных не идёт
        self.live["good"] += bool(found.get("query")) if self.phrase else good and (not found.get("judged") or found["good"] >= STRONG * max(1, found["seen"]) and found["known"] * 2 <= found["seen"])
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
    if conf.get("pages"):
        harvest.prune_pages(conf["pages"])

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
    code = main()
    with contextlib.suppress(OSError, ValueError):
        sys.stdout.flush()
    os._exit(code)                 # всё уже сохранено: сайт, который так и не ответил, не ждём
