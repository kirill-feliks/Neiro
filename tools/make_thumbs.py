#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Маленькие копии фото для подсчёта векторов в Google Colab (запускать на телефоне в Termux).

Берёт фото, известные NEIRO (сначала оценённые, в том числе из папок Liked/Disliked, затем вся галерея),
у которых ещё нет вектора ViT-L-14, и делает уменьшенные копии 336 px с именем
<отпечаток>.jpg в один zip. Оригиналы только читаются. В архив не попадают пути и имена файлов.
20 тысяч фото ≈ 300–500 МБ вместо десятков гигабайт.

Запуск:  python tools/make_thumbs.py            (база ~/.curator/curator.db)
Архив:   /storage/emulated/0/neiro_thumbs.zip   (видно в «Файлах» и в приложении Google Диск)
Повторный запуск дописывает только новые фото. Если всё из старого архива уже посчитано, архив собирается заново.
"""
from __future__ import annotations

import argparse
import io
import sqlite3
import sys
import zipfile
from pathlib import Path

from PIL import Image, ImageOps

MODEL = "ViT-L-14/laion2b_s32b_b82k"          # та же, что в блокноте Colab

def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Уменьшенные копии фото для Colab")
    ap.add_argument("--db", default="~/.curator/curator.db")
    ap.add_argument("--out", default="/storage/emulated/0/neiro_thumbs.zip")
    ap.add_argument("--side", type=int, default=336)
    args = ap.parse_args(argv)
    db_path = Path(args.db).expanduser()
    if not db_path.is_file():
        print(f"База не найдена: {db_path}")
        return 2
    db = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)
    rows = db.execute("SELECT path, dhash FROM ratings WHERE path != ''").fetchall()      # на них модель учится
    rows += db.execute("SELECT path, dhash FROM photos WHERE dhash IS NOT NULL").fetchall()
    try:
        ready = {r[0] for r in db.execute(
            "SELECT dhash FROM photo_vectors WHERE model=? AND length(vec)>0", (MODEL,))}
    except sqlite3.OperationalError:              # старая база без таблицы векторов
        ready = set()
    db.close()
    out = Path(args.out).expanduser()
    part = out.with_name(out.stem + "_not_ready.part")     # недописанный архив не должен попасть в Google Диск
    part.unlink(missing_ok=True)
    done = set()
    if out.exists():
        try:
            with zipfile.ZipFile(out) as old:
                done = {Path(n).stem for n in old.namelist()}
        except zipfile.BadZipFile:                # прошлый запуск оборвался на середине
            done = set()
        if done <= ready:                         # сюда же попадает и оборванный архив
            out.unlink()
            done = set()
    todo = {}
    for path, hsh in rows:
        if hsh and hsh not in done and hsh not in ready and (hsh not in todo or not Path(todo[hsh]).is_file()):
            todo[hsh] = path
    print(f"Уже посчитано: {len(ready)}, в архиве: {len(done)}, добавлю: {len(todo)}", flush=True)
    if not todo and not done:
        print("Готово: все фото уже посчитаны, архив не нужен.")
        return 0
    if not todo:
        print(f"Готово: {out} ({out.stat().st_size // 1_000_000} МБ).")
        return 0
    bad = 0
    if out.exists():
        out.replace(part)
    with zipfile.ZipFile(part, "a", compression=zipfile.ZIP_STORED) as z:
        for number, (hsh, path) in enumerate(todo.items(), 1):
            try:
                with Image.open(path) as img:
                    img.draft("RGB", (args.side * 2, args.side * 2))
                    img = ImageOps.exif_transpose(img).convert("RGB")
                    img.thumbnail((args.side, args.side))
                    buf = io.BytesIO()
                    img.save(buf, "JPEG", quality=88)
                z.writestr(f"{hsh}.jpg", buf.getvalue())
            except Exception:
                bad += 1
            if number % 500 == 0:
                print(f"  {number}/{len(todo)}", flush=True)
    part.replace(out)
    print(f"Готово: {out} ({out.stat().st_size // 1_000_000} МБ). Не прочитано: {bad}.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
