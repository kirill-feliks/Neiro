#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Сильная нейросеть для NEIRO: CLIP ViT-L-14 (laion2b_s32b_b82k), зрительная часть.

Та же модель, что считает векторы в блокноте Colab, поэтому векторы взаимозаменяемы.
Официальный файл весит 1,2 ГБ и на телефоне занял бы около 1,8 ГБ памяти. Здесь он скачивается потоком
и сразу сжимается до 309 МБ (числа в 1 байт вместо 4): на диск большой файл не попадает.
Рецепт сжатия лежит в tools/vit_l14_recipe.bin, итог сверяется по SHA-256.

Запуск вручную:  python neiro_bigmodel.py            (скачать, проверить, измерить скорость)
"""
from __future__ import annotations

import hashlib
import json
import os
import struct
import sys
import time
import urllib.error
import urllib.request
import zlib
from pathlib import Path

from PIL import Image, ImageOps

MODEL_ID = "ViT-L-14/laion2b_s32b_b82k"       # так же называет её tools/embed_photos.py
SOURCE = ("https://clip-as-service.s3.us-east-2.amazonaws.com/models-436c69702d61732d53657276696365/"
          "onnx/ViT-L-14-laion2b-s32b-b82k/visual.onnx")
RECIPE = Path(__file__).resolve().parent / "tools" / "vit_l14_recipe.bin"
DIM, SIDE = 768, 224
# Подробности: что сеть видит на 20-м слое из 24. К последнему слою она обобщает фото до смысла, а часть
# сведений о самом кадре теряет. На личных оценках 14 человек добавка даёт +0,6 пункта точности, на 9700 оценках +0,7.
DEEP, DEEP_GAIN = 256, 2.5
DEEP_FILE = RECIPE.with_name("vit_l14_deep.bin")           # 1024 числа слоя → 256 главных, найдены на посторонних фото
# Эти байты в конце файла ONNX объявляют слой вторым выходом. Остальное в файле не меняется.
DEEP_TAIL = b":\x19b\x17\n\x0fonnx::Cast_3127\x12\x04\n\x02\x08\x01"

# Третья нейросеть: SigLIP2 B/16 от Google (лицензия Apache-2.0). Училась иначе и на других фото, поэтому ошибается в других местах, а работает
# вчетверо быстрее сильной. Смотрит фото целиком и отдаёт пять видов на него: итог и четыре слоя по дороге к нему, у каждого среднее по
# кадру и разброс. Каждый вид сжат до 64 чисел по направлениям, найденным на посторонних фото.
THIRD_ID = "siglip2-b16-224/look320"
THIRD_SOURCE = "https://storage.googleapis.com/big_vision/siglip2/siglip2_b16_224.npz"     # зрительная часть лежит в начале файла
THIRD_RECIPE = RECIPE.with_name("siglip2_b16_recipe.bin")
THIRD_LOOK = RECIPE.with_name("siglip2_b16_look.bin")
THIRD_VIEWS, THIRD_DIM = 5, 320


def model_path() -> Path:
    return Path.home() / "curator_models" / "vit_l14" / "vision_int8.onnx"


def third_path() -> Path:
    return Path.home() / "curator_models" / "siglip2_b16" / "vision_int8.onnx"


def deepen(path, size=None):
    """Установленная нейросеть начинает отдавать и подробности. Качать заново ничего не нужно."""
    path = Path(path)
    if size is None:
        with open(RECIPE, "rb") as handle:
            size = json.loads(handle.read(struct.unpack("<I", handle.read(4))[0]))["size"]
    now = path.stat().st_size
    if not size <= now <= size + len(DEEP_TAIL):            # не наш файл: не трогаем
        return
    with open(path, "r+b") as handle:
        handle.seek(size)
        if handle.read() == DEEP_TAIL:
            return
        handle.seek(size)
        handle.write(DEEP_TAIL)
        handle.flush()
        os.fsync(handle.fileno())
    for suffix in (".speed.json", ".crowd.json"):           # скорость та же, заново её не измеряем
        note = path.with_suffix(suffix)
        if note.is_file():
            note.write_text(note.read_text().replace(str(now), str(size + len(DEEP_TAIL))))


def load_recipe(path=RECIPE):
    data = Path(path).read_bytes()
    size = struct.unpack("<I", data[:4])[0]
    return json.loads(data[4:4 + size]), zlib.decompress(data[4 + size:])


def part_bytes(part) -> int:
    """Сколько места часть занимает в сжатом файле (4 байта исходного числа → 1)."""
    return part[1] // 4 if len(part) > 3 else part[1]


def open_at(source: str, offset: int):
    """Поток исходного файла с нужного места (обрыв связи не заставляет качать заново)."""
    if not source.startswith("https://"):
        handle = open(source, "rb")
        handle.seek(offset)
        return handle
    request = urllib.request.Request(source, headers={"Range": f"bytes={offset}-", "User-Agent": "neiro"})
    answer = urllib.request.urlopen(request, timeout=30)
    if offset and answer.status != 206:
        answer.close()
        raise OSError("сервер не умеет докачивать")
    return answer


def read_exact(stream, count: int) -> bytes:
    pieces, left = [], count
    while left:
        piece = stream.read(min(left, 1 << 20))
        if not piece:
            raise OSError("связь оборвалась")
        pieces.append(piece)
        left -= len(piece)
    return b"".join(pieces)


def install_third(target: Path | None = None, source: str = THIRD_SOURCE, **options) -> Path:
    return install(target or third_path(), source, THIRD_RECIPE, title="Третья нейросеть", **options)


def install(target: Path | None = None, source: str = SOURCE, recipe=RECIPE, say=print, retries: int = 8, pause=3.0,
            title="Сильная нейросеть") -> Path:
    """Скачать и сжать. Готовый проверенный файл повторно не качается; прерванный продолжается."""
    import numpy as np
    target = Path(target or model_path())
    head, filler = load_recipe(recipe)
    if target.is_file() and target.stat().st_size in (head["size"], head["size"] + len(DEEP_TAIL)):
        return target
    target.parent.mkdir(parents=True, exist_ok=True)
    draft, mark = target.with_suffix(".part"), target.with_suffix(".progress")
    parts = head["parts"]                       # по порядку исходного файла
    try:
        saved = json.loads(mark.read_text())
        done = saved["done"] if saved["sha256"] == head["sha256"] and draft.stat().st_size == head["size"] else 0
    except (OSError, ValueError, KeyError):
        done = 0
    if not done:
        with open(draft, "wb") as out:          # всё, кроме больших матриц, уже есть в рецепте
            out.truncate(head["size"])
            at = used = 0
            for part in sorted(parts, key=lambda p: p[2]):
                out.seek(at)
                out.write(filler[used:used + part[2] - at])
                used += part[2] - at
                at = part[2] + part_bytes(part)
            out.seek(at)
            out.write(filler[used:])
    failures, stream, where, started = 0, None, 0, time.time()
    with open(draft, "r+b") as out:
        while done < len(parts):
            part = parts[done]
            try:
                if stream is None:
                    where = part[0]
                    stream = open_at(source, where)
                if part[0] > where:
                    read_exact(stream, part[0] - where)
                raw = read_exact(stream, part[1])
                where = part[0] + part[1]
            except (urllib.error.URLError, OSError) as exc:
                if stream is not None:
                    stream.close()
                stream, failures = None, failures + 1
                if failures > retries:
                    raise OSError(f"Загрузка прервалась ({exc}). Нажмите кнопку ещё раз: продолжу с этого места.") from exc
                time.sleep(pause * failures)
                continue
            if len(part) > 3:
                out.seek(part[3])
                scale = np.frombuffer(out.read(part[4] * 4), dtype="<f4")
                rows, turned = part[5], part[6]
                matrix = np.frombuffer(raw, dtype="<f4")
                matrix = matrix.reshape(-1, rows).T if turned else matrix.reshape(rows, -1)
                raw = np.clip(np.rint(matrix / scale), -128, 127).astype(np.int8).tobytes()
            out.seek(part[2])
            out.write(raw)
            done, failures = done + 1, 0
            if done % 4 == 0 or done == len(parts):
                out.flush()
                os.fsync(out.fileno())
                mark.write_text(json.dumps({"sha256": head["sha256"], "done": done}))
                say(f"{title}: скачано {where / 1e6:.0f} из {head['source_size'] / 1e6:.0f} МБ "
                    f"({time.time() - started:.0f} с)")
    if stream is not None:
        stream.close()
    digest = hashlib.sha256()
    with open(draft, "rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    mark.unlink(missing_ok=True)
    if digest.hexdigest() != head["sha256"]:
        draft.unlink(missing_ok=True)
        raise OSError("Файл не прошёл проверку SHA-256 и удалён. Попробуйте ещё раз.")
    os.replace(draft, target)
    return target


def fastest_session(path, shape, providers=("CPUExecutionProvider",), say=print):
    """Самая быстрая настройка нейросети на этом телефоне.

    Больше потоков не всегда быстрее (мешают медленные ядра), ускорители тоже не всегда помогают, поэтому
    один раз измеряем и запоминаем рядом с моделью. Настройка, которая меняет сам вектор, не берётся."""
    import numpy as np
    import onnxruntime as ort
    path, cores = Path(path), os.cpu_count() or 2

    def build(threads, names):
        options = ort.SessionOptions()
        options.intra_op_num_threads, options.inter_op_num_threads = threads, 1
        options.enable_mem_pattern = False
        return ort.InferenceSession(str(path), sess_options=options, providers=list(names))
    try:
        fixed = int(os.environ.get("NEIRO_VISION_THREADS", "") or 0)
    except ValueError:
        fixed = 0
    if fixed:
        return build(max(1, min(fixed, 8)), providers)
    note = path.with_suffix(".speed.json")
    key = [ort.__version__, cores, path.stat().st_size, list(providers)]
    try:
        saved = json.loads(note.read_text())
        if saved["key"] == key:
            return build(saved["threads"], saved["providers"])
    except (OSError, ValueError, KeyError, TypeError):
        pass
    say("Подбираю самую быструю настройку для этого телефона (один раз, около минуты)…")
    x = np.random.default_rng(0).random(shape, dtype=np.float32)
    cpu, usual = ["CPUExecutionProvider"], min(4, cores)
    plans = [(usual, list(providers))] + ([(usual, cpu)] if list(providers) != cpu else [])
    best = main = None

    def attempt(threads, names):
        nonlocal best, main
        try:
            session = build(threads, names)
            name = session.get_inputs()[0].name
            vec = np.asarray(session.run(None, {name: x})[0]).ravel()
            times = []
            for _ in range(3):
                began = time.perf_counter()
                session.run(None, {name: x})
                times.append(time.perf_counter() - began)
        except Exception:
            if main is None:
                raise                                 # не работает и обычная настройка: пусть ошибку увидят
            return
        vec = vec / max(float(np.linalg.norm(vec)), 1e-9)
        if main is None:
            main = vec
        speed = sorted(times)[1]
        if float(vec @ main) > 0.995 and (best is None or speed < best[0] * 0.95):
            best = (speed, threads, names, session)
    for threads, names in plans:
        attempt(threads, names)
    for threads in sorted({2, 3, 6, 8} - {usual}):
        if threads <= cores:
            attempt(threads, best[2])
    speed, threads, names, session = best
    say(f"Выбрано: {threads} потока(ов), {speed:.2f} с на фото.")
    try:
        note.write_text(json.dumps({"key": key, "threads": threads, "providers": names, "seconds": round(speed, 3)}))
    except OSError:
        pass                                          # в следующий раз измерим снова
    return session


def crowd_session(path, shape, providers=("CPUExecutionProvider",), say=print):
    """(нейросеть, сколько фото смотреть одновременно).

    Одно фото на всех ядрах ждёт самое медленное ядро, поэтому несколько фото сразу часто идут быстрее.
    Телефоны разные: один раз измеряем и берём это, только если выигрыш заметный. В памяти всегда одна
    копия нейросети: сильная занимает 300 МБ, и с двумя Android может закрыть Termux."""
    import numpy as np
    import onnxruntime as ort
    from concurrent.futures import ThreadPoolExecutor
    path, cores = Path(path), os.cpu_count() or 2

    def build(threads):
        options = ort.SessionOptions()
        options.intra_op_num_threads, options.inter_op_num_threads = threads, 1
        options.enable_mem_pattern = False
        return ort.InferenceSession(str(path), sess_options=options, providers=["CPUExecutionProvider"])

    def read(suffix):
        try:
            return json.loads(path.with_suffix(suffix).read_text())
        except (OSError, ValueError):
            return {}
    gentle = os.environ.get("NEIRO_VISION_THREADS") or cores < 4
    now, saved = [ort.__version__, cores, path.stat().st_size, list(providers)], read(".crowd.json")
    if not gentle and saved.get("crowd", 1) > 1 and saved.get("key", [None])[0] == now:
        return build(saved["threads"]), saved["crowd"]
    session = fastest_session(path, shape, providers, say)
    plan = read(".speed.json")
    # ускоритель один на всех, а щадящий режим просили сами
    if gentle or plan.get("key") != now or plan.get("providers") != ["CPUExecutionProvider"]:
        return session, 1
    key = [now, plan["threads"]]
    if saved.get("key") == key:
        return session, 1
    say("Проверяю, быстрее ли смотреть несколько фото сразу (один раз, до трёх минут)…")
    x, name = np.random.default_rng(0).random(shape, dtype=np.float32), session.get_inputs()[0].name

    def rate(net, crowd):
        count = crowd * 2 if crowd > 1 else 3
        net.run(None, {name: x})
        with ThreadPoolExecutor(crowd) as pool:
            began = time.perf_counter()
            list(pool.map(lambda _: net.run(None, {name: x}), range(count)))
            return count / (time.perf_counter() - began)
    alone = best = rate(session, 1)
    session, threads, crowd = None, plan["threads"], 1
    room = max(4, cores - 2)                           # пару ядер оставляем панели и самому телефону
    for step in range(3):
        one, many = [(2, 2), (1, 4), (1, 6) if crowd == 4 else (2, 3)][step]     # третий: то, что уже помогло, но больше
        if one * many > room or step == 2 and crowd == 1:
            continue
        try:
            speed = rate(build(one), many)
        except Exception:                              # не хватило памяти: останется прежняя настройка
            continue
        if speed > max(best * 1.05, alone * 1.1):
            best, threads, crowd = speed, one, many
    say(f"Выбрано: фото одновременно {crowd}, {best:.2f} фото в секунду (по одному было {alone:.2f}).")
    try:
        path.with_suffix(".crowd.json").write_text(json.dumps(
            {"key": key, "threads": threads, "crowd": crowd, "rate": round(best, 3), "alone": round(alone, 3)}))
    except OSError:
        pass                                           # в следующий раз измерим снова
    return build(threads), crowd


def encode_ahead(engine, paths, more=lambda: True, ahead=3):
    """Пары (номер, вектор или ошибка). Пока нейросеть занята одним фото, следующие уже читаются с диска."""
    from concurrent.futures import ThreadPoolExecutor
    if not hasattr(engine, "load"):
        for i, path in enumerate(paths):
            if not more():
                return
            try:
                yield i, engine.encode(path)
            except (OSError, ValueError, SyntaxError, Image.DecompressionBombError) as exc:
                yield i, exc
        return
    crowd = max(1, getattr(engine, "crowd", 1))
    many = crowd > 1                              # несколько сразу: читает и смотрит один и тот же поток
    work = (lambda path: engine.infer(engine.load(path))) if many else engine.load
    with ThreadPoolExecutor(crowd if many else 2) as pool:
        waiting, at, ahead = [], 0, crowd + 1 if many else ahead
        try:
            while more():
                while at < len(paths) and len(waiting) < ahead:
                    waiting.append((at, pool.submit(work, paths[at])))
                    at += 1
                if not waiting:
                    return
                i, job = waiting.pop(0)
                try:
                    x = job.result()
                except (OSError, ValueError, SyntaxError, Image.DecompressionBombError) as exc:
                    yield i, exc
                    continue
                yield i, x if many else engine.infer(x)
        finally:
            for _i, job in waiting:
                job.cancel()


class BigVision:
    """Вектор фото (768 чисел, float16), совместимый с neiro_embeddings_L14.npz из Colab, и следом 256 чисел подробностей."""
    MODEL_ID = MODEL_ID

    def __init__(self, path: Path | None = None):
        import numpy as np
        path = Path(path or model_path())
        if not path.is_file():
            raise RuntimeError("Сильная нейросеть не установлена.")
        self.np, self.deep = np, None
        try:
            deepen(path)
            self.deep = np.fromfile(DEEP_FILE, dtype=np.float16).reshape(DEEP, -1).T.astype(np.float32) * DEEP_GAIN
        except (OSError, ValueError) as exc:
            print(f"Сильная нейросеть работает без подробностей: {exc}", flush=True)
        self.session, self.crowd = crowd_session(path, (1, 3, SIDE, SIDE))
        self.name = self.session.get_inputs()[0].name

    def encode(self, path) -> bytes:
        return self.infer(self.load(path))

    def load(self, path):
        np = self.np
        with Image.open(path) as im:
            im.draft("RGB", (SIDE * 2, SIDE * 2))
            im = ImageOps.exif_transpose(im)
            if im.mode in ("RGBA", "LA", "P"):
                rgba = im.convert("RGBA")
                im = Image.alpha_composite(Image.new("RGBA", rgba.size, "white"), rgba)
            im = im.convert("RGB")
            w, h = im.size
            zoom = SIDE / min(w, h)
            im = im.resize((max(SIDE, round(w * zoom)), max(SIDE, round(h * zoom))), Image.Resampling.BICUBIC)
            left, top = (im.width - SIDE) // 2, (im.height - SIDE) // 2
            x = np.asarray(im.crop((left, top, left + SIDE, top + SIDE)), dtype=np.float32)
        # у этой модели нормализация 0.5/0.5 (open_clip: INCEPTION_MEAN/STD), а не обычная для CLIP
        return ((x / 255.0 - 0.5) / 0.5).transpose(2, 0, 1)[None]

    def infer(self, x) -> bytes:
        np = self.np
        vec, *layer = self.session.run(None, {self.name: x})
        vec = np.asarray(vec, dtype=np.float32).reshape(-1)
        norm = float(np.linalg.norm(vec))
        if vec.size != DIM or not np.isfinite(vec).all() or norm < 1e-9:
            raise RuntimeError("Сильная нейросеть вернула некорректный вектор.")
        vec = (vec / norm).astype(np.float16).tobytes()
        if not layer or self.deep is None:
            return vec
        deep = np.asarray(layer[0][0, 0], dtype=np.float32)
        return vec + (deep @ self.deep / max(float(np.linalg.norm(deep)), 1e-9)).astype(np.float16).tobytes()


class ThirdVision:
    """Третий взгляд на фото: 320 чисел, float16."""
    MODEL_ID = THIRD_ID

    def __init__(self, path: Path | None = None):
        import numpy as np
        path = Path(path or third_path())
        if not path.is_file():
            raise RuntimeError("Третья нейросеть не установлена.")
        self.np = np
        look = np.fromfile(THIRD_LOOK, dtype="<f2").reshape(THIRD_VIEWS, 1 + THIRD_DIM // THIRD_VIEWS, -1).astype(np.float32)
        self.middle, self.look = look[:, 0], look[:, 1:]
        self.session, self.crowd = crowd_session(path, (1, 3, SIDE, SIDE))
        self.name = self.session.get_inputs()[0].name

    def encode(self, path) -> bytes:
        return self.infer(self.load(path))

    def load(self, path):
        np = self.np
        with Image.open(path) as im:
            im.draft("RGB", (SIDE * 2, SIDE * 2))
            im = ImageOps.exif_transpose(im)
            if im.mode in ("RGBA", "LA", "P"):
                rgba = im.convert("RGBA")
                im = Image.alpha_composite(Image.new("RGBA", rgba.size, "white"), rgba)
            x = np.asarray(im.convert("RGB").resize((SIDE, SIDE), Image.Resampling.BICUBIC), dtype=np.float32)   # весь кадр, без обрезки
        return ((x / 255.0 - 0.5) / 0.5).transpose(2, 0, 1)[None]

    def infer(self, x) -> bytes:
        np = self.np
        rows = np.concatenate([np.asarray(part, dtype=np.float32).reshape(-1) for part in self.session.run(None, {self.name: x})])
        if rows.size != self.middle.size or not np.isfinite(rows).all():
            raise RuntimeError("Третья нейросеть вернула некорректный вектор.")
        rows = rows.reshape(2 * THIRD_VIEWS, -1)              # среднее и разброс каждого вида равноправны
        rows = rows / np.maximum(np.linalg.norm(rows, axis=1, keepdims=True), 1e-9)
        rows = rows.reshape(THIRD_VIEWS, -1) / 2 ** 0.5 - self.middle
        return np.einsum("vkd,vd->vk", self.look, rows).reshape(-1).astype(np.float16).tobytes()


def measure(engine, count: int = 3) -> float:
    """Секунд на одно фото (первый прогон не считается: он разогревает)."""
    np = engine.np
    x = np.zeros((1, 3, SIDE, SIDE), dtype=np.float32)
    engine.session.run(None, {engine.name: x})
    started = time.time()
    for _ in range(count):
        engine.session.run(None, {engine.name: x})
    return (time.time() - started) / count


if __name__ == "__main__":
    try:
        ready = install()
        print(f"Готово: {ready}")
        print(f"Скорость: {measure(BigVision(ready)):.1f} с на фото")
    except (OSError, RuntimeError, ImportError) as problem:
        sys.exit(f"Ошибка: {problem}")
