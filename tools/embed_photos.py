#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Векторы фото для NEIRO (запускается на КОМПЬЮТЕРЕ или в Google Colab, не на телефоне).

Читает папку с фото, прогоняет каждую фотографию через готовую нейросеть (CLIP) и сохраняет только
отпечаток фото и вектор в файл neiro_embeddings.npz. Сами фото никуда не копируются и не меняются;
в файл не попадают ни пути, ни имена.

Установка (один раз):   pip install torch open_clip_torch pillow numpy
Запуск:                 python embed_photos.py "D:/JuicyVault" -o neiro_embeddings.npz
Продолжить после сбоя:  та же команда (уже посчитанные фото пропускаются).
Файл положите на телефон в домашнюю папку Termux (~/) или в папку с фото и нажмите
в панели «🧠 Подключить векторы фото», затем «Обучить».

Модель по умолчанию ViT-B-32 (laion2b). Крупнее и точнее: --model ViT-L-14 --pretrained laion2b_s32b_b82k
(в 3–5 раз медленнее, нужна видеокарта Colab). Первый запуск скачивает её сам open_clip; здесь ничего
не скачивается кроме этого. Для проверки без нейросети: --model dummy.
"""
from __future__ import annotations

import argparse
import shutil
import struct
import sys
import tempfile
import time
import zipfile
import zlib
from pathlib import Path

import numpy as np
from PIL import Image, ImageOps

EXTENSIONS = {".jpg", ".jpeg", ".png", ".webp", ".bmp", ".gif", ".tif", ".tiff"}


def photo_hash(path: Path) -> tuple[int, Image.Image]:
    """Тот же отпечаток, что считает NEIRO на телефоне (иначе векторы не найдут свои фото)."""
    with Image.open(path) as img:
        img.draft("RGB", (320, 320))
        img = ImageOps.exif_transpose(img)
        if img.mode in ("RGBA", "LA", "P"):
            rgba = img.convert("RGBA")
            img = Image.alpha_composite(Image.new("RGBA", rgba.size, "white"), rgba)
        full = img.convert("RGB")
    small_src = full.copy()
    small_src.thumbnail((256, 256))
    gray = small_src.resize((64, 64), Image.Resampling.BILINEAR).convert("L")
    px = gray.resize((9, 8), Image.Resampling.BILINEAR).tobytes()
    value = 0
    for row in range(8):
        for col in range(8):
            value = (value << 1) | (px[row * 9 + col] > px[row * 9 + col + 1])
    return value, full


def unpack(archive: Path, folder: Path) -> int:
    """Фото <отпечаток>.jpg из архива tools/make_thumbs.py. Обрезанный архив (не догрузился) тоже читается:
    берутся все целые фото, контрольная сумма каждого проверяется."""
    def keep(name, data):
        stem = name[:-4]
        if name.endswith(".jpg") and len(stem) == 16 and all(c in "0123456789abcdef" for c in stem):
            (folder / name).write_bytes(data)
            return 1
        return 0
    try:
        with zipfile.ZipFile(archive) as z:
            return sum(keep(n, z.read(n)) for n in z.namelist())
    except zipfile.BadZipFile:
        print("Архив обрезан, достаю из него целые фото…", flush=True)
    data, at, count = archive.read_bytes(), 0, 0
    while (at := data.find(b"PK\x03\x04", at)) >= 0 and at + 30 <= len(data):
        method, _time, _date, crc, size, _full, name_len, extra = struct.unpack("<HHHIIIHH", data[at + 8:at + 30])
        start = at + 30 + name_len + extra
        body = data[start:start + size]
        if method == 0 and size and len(body) == size and zlib.crc32(body) == crc:
            count += keep(data[at + 30:at + 30 + name_len].decode("ascii", "replace"), body)
            at = start + size
        else:
            at += 4
    return count


class DummyEncoder:
    """Для проверки конвейера без нейросети: вектор из уменьшенной картинки."""
    dim = 64

    def __call__(self, images):
        out = []
        for img in images:
            small = np.asarray(img.convert("L").resize((8, 8)), dtype=np.float32).ravel()
            out.append(small - small.mean())
        return np.stack(out)


class ClipEncoder:
    def __init__(self, name: str, pretrained: str, device: str):
        import torch
        import open_clip
        self.torch = torch
        self.model, _, self.preprocess = open_clip.create_model_and_transforms(name, pretrained=pretrained)
        self.model.eval().to(device)
        self.device = device

    def __call__(self, images):
        batch = self.torch.stack([self.preprocess(img) for img in images]).to(self.device)
        with self.torch.no_grad():
            feats = self.model.encode_image(batch)
        return feats.float().cpu().numpy()


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Векторы фото для NEIRO")
    ap.add_argument("folder", help="папка с фото (обходится вместе с подпапками) или neiro_thumbs.zip")
    ap.add_argument("-o", "--out", default="neiro_embeddings.npz")
    ap.add_argument("--model", default="ViT-B-32", help="имя модели open_clip или dummy")
    ap.add_argument("--pretrained", default="laion2b_s34b_b79k")
    ap.add_argument("--batch", type=int, default=32)
    ap.add_argument("--hash-names", action="store_true",
                    help="имена файлов уже отпечатки (архив из tools/make_thumbs.py)")
    ap.add_argument("--limit", type=int, default=0, help="только первые N фото (для проверки)")
    args = ap.parse_args(argv)

    root = Path(args.folder).expanduser()
    if root.is_file():
        local = Path(tempfile.mkdtemp(prefix="neiro_"))
        try:
            count = unpack(root, local)
            print(f"Фото в архиве: {count}", flush=True)
            args.hash_names = True
            return run(args, local) if count else 1
        finally:
            shutil.rmtree(local, ignore_errors=True)
    return run(args, root)


def run(args, root: Path) -> int:
    if not root.is_dir():
        print(f"Папка не найдена: {root}")
        return 2
    files = sorted(p for p in root.rglob("*") if p.suffix.lower() in EXTENSIONS and p.is_file())
    if args.limit:
        files = files[:args.limit]
    out = Path(args.out)
    hashes: dict[str, np.ndarray] = {}
    model_name = args.model if args.model == "dummy" else f"{args.model}/{args.pretrained}"
    if out.exists():
        with np.load(out, allow_pickle=False) as old:
            if str(old["model"]) == model_name:
                hashes = {str(h): v for h, v in zip(old["hashes"], old["vecs"])}
                print(f"Уже посчитано: {len(hashes)}")
    if args.model == "dummy":
        encoder = DummyEncoder()
    else:
        import torch
        device = "cuda" if torch.cuda.is_available() else "cpu"
        print(f"Устройство: {device}")
        encoder = ClipEncoder(args.model, args.pretrained, device)

    def save():
        keys = sorted(hashes)
        vecs = np.stack([hashes[k] for k in keys]).astype(np.float16)
        np.savez_compressed(out, hashes=np.array(keys), vecs=vecs, model=np.array(model_name))

    pending, started, bad = [], time.time(), 0

    def flush():
        nonlocal pending
        if not pending:
            return
        vecs = encoder([img for _h, img in pending])
        vecs = vecs / np.maximum(np.linalg.norm(vecs, axis=1, keepdims=True), 1e-9)
        for (h, _img), v in zip(pending, vecs):
            hashes[f"{h:016x}"] = v.astype(np.float16)
        pending = []

    for number, path in enumerate(files, 1):
        try:
            if args.hash_names and len(path.stem) == 16:
                value = int(path.stem, 16)
                with Image.open(path) as im:
                    img = im.convert("RGB")
            else:
                value, img = photo_hash(path)
        except Exception:
            bad += 1
            continue
        if f"{value:016x}" in hashes:
            continue
        pending.append((value, img))
        if len(pending) >= args.batch:
            flush()
        if number % 500 == 0:
            flush()
            save()
            speed = number / max(time.time() - started, 1e-6)
            print(f"{number}/{len(files)} фото ({speed:.1f}/с), ошибок чтения: {bad}", flush=True)
    flush()
    if not hashes:
        print("Ни одного фото не обработано.")
        return 1
    save()
    print(f"Готово: {len(hashes)} векторов → {out}. Нечитаемых файлов: {bad}.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
