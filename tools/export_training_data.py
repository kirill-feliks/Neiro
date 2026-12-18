#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Выгрузка обучающих данных NEIRO в один небольшой файл (без фото и без путей).

В файл попадают: оценка, откуда она (вручную/из папки), время, сессия, прогноз модели до оценки,
отпечаток фото (по нему видно серии одинаковых кадров), теги и 100+ чисел-признаков.
Самих фото, имён файлов и папок в нём нет. Оригиналы и база не меняются (база открывается только на чтение).

Запуск:   python tools/export_training_data.py            → ~/neiro_training_data.csv.gz
          python tools/export_training_data.py --db ~/.curator/curator.db --out /путь/файл.csv.gz
"""
from __future__ import annotations

import argparse
import csv
import gzip
import importlib.util
import sqlite3
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
APP_FILE = ROOT / "curator_ai_pro_v4 (1).py"


def load_app():
    spec = importlib.util.spec_from_file_location("neiro_export_app", APP_FILE)
    module = importlib.util.module_from_spec(spec)
    sys.modules["neiro_export_app"] = module
    spec.loader.exec_module(module)
    return module


def export(db_path: Path, out_path: Path) -> int:
    app = load_app()
    if not db_path.is_file():
        raise SystemExit(f"База не найдена: {db_path}")
    con = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True, timeout=30)
    try:
        tags: dict[str, list[str]] = {}
        try:
            for dhash, tag in con.execute("SELECT dhash,tag FROM photo_tags"):
                tags.setdefault(dhash, []).append(tag)
        except sqlite3.Error:
            pass                                   # старая база без тегов
        rows = con.execute("SELECT dhash,score,origin,ts,session,pred,feats,ver FROM ratings "
                           "WHERE feats IS NOT NULL ORDER BY ts").fetchall()
        out_path.parent.mkdir(parents=True, exist_ok=True)
        count = 0
        with gzip.open(out_path, "wt", encoding="utf-8", newline="") as handle:
            writer = csv.writer(handle)
            writer.writerow(["dhash", "score", "origin", "ts", "session", "pred", "feature_version", "tags",
                             *[f"f{i}:{name}" for i, name in enumerate(app.NAMES)]])
            for dhash, score, origin, ts, session, pred, blob, ver in rows:
                feats = app.unpack(blob)
                if len(feats) != len(app.NAMES):
                    continue
                writer.writerow([dhash, score, origin, ts, session, "" if pred is None else pred, ver,
                                 "|".join(sorted(tags.get(dhash, []))),
                                 *[f"{v:.6g}" for v in feats]])
                count += 1
        return count
    finally:
        con.close()


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--db", default="~/.curator/curator.db")
    parser.add_argument("--out", default="~/neiro_training_data.csv.gz")
    args = parser.parse_args(argv)
    out = Path(args.out).expanduser()
    count = export(Path(args.db).expanduser(), out)
    print(f"Готово: {count} оценок → {out} ({out.stat().st_size / 1024:.0f} КБ). Фото и пути в файл не попали.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
