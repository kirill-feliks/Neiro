#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Read-only Android/Termux diagnostics for Neiro / Curator AI Pro.

This script never scans the full gallery, changes the SQLite database, or
modifies/moves/deletes image files. It checks source paths, image decoding,
SQLite integrity, Python dependencies, and the optional ONNX model.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import sqlite3
import sys
import traceback
from pathlib import Path
from datetime import datetime, timezone


def emit(report: dict, key: str, status: str, detail: str = "") -> None:
    report["checks"].append({"check": key, "status": status, "detail": detail})


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", required=True, help="Gallery root, e.g. /storage/emulated/0/JuicyVault")
    parser.add_argument("--db", required=True, help="Curator SQLite database path")
    parser.add_argument("--model", default="", help="Optional ONNX model path")
    parser.add_argument("--liked", default="Liked", help="Liked reference folder name")
    parser.add_argument("--report", default="", help="Optional JSON report output path")
    parser.add_argument("--sample", type=int, default=12, help="Maximum images to decode (default: 12)")
    args = parser.parse_args()

    source = Path(args.source).expanduser()
    db_path = Path(args.db).expanduser()
    model_path = Path(args.model).expanduser() if args.model else None
    report = {
        "tool": "neiro_readonly_diagnostics",
        "version": 1,
        "created_at": datetime.now(timezone.utc).isoformat(),
        "python": sys.version.split()[0],
        "platform": sys.platform,
        "source": str(source),
        "database": str(db_path),
        "model": str(model_path) if model_path else None,
        "checks": [],
        "summary": {},
    }

    print("NEIRO DIAGNOSTICS — read-only")
    print("Никакие фото и записи базы не изменяются.\n")

    emit(report, "python", "OK", sys.version.split()[0])
    if source.is_dir():
        emit(report, "source_folder", "OK", str(source))
    else:
        emit(report, "source_folder", "ERROR", f"Папка не найдена: {source}")

    liked = source / args.liked
    if not liked.is_dir():
        # Case-insensitive direct-child lookup.
        try:
            liked = next((p for p in source.iterdir()
                          if p.is_dir() and p.name.casefold() == args.liked.casefold()), liked)
        except OSError:
            pass
    if liked.is_dir():
        emit(report, "liked_folder", "OK", str(liked))
        exts = {".jpg", ".jpeg", ".png", ".webp", ".bmp", ".gif", ".tif", ".tiff"}
        try:
            image_paths = [p for p in liked.rglob("*") if p.is_file() and p.suffix.lower() in exts]
            report["summary"]["liked_images_found"] = len(image_paths)
            emit(report, "liked_image_count", "OK", str(len(image_paths)))
        except OSError as exc:
            image_paths = []
            emit(report, "liked_image_count", "ERROR", repr(exc))
    else:
        image_paths = []
        emit(report, "liked_folder", "ERROR", f"Не найдена папка {args.liked} внутри {source}")

    try:
        from PIL import Image, ImageFile
        ImageFile.LOAD_TRUNCATED_IMAGES = False
        good, bad = 0, []
        for path in image_paths[:max(0, args.sample)]:
            try:
                with Image.open(path) as im:
                    im.verify()
                with Image.open(path) as im:
                    im.load()
                    if im.width < 1 or im.height < 1:
                        raise ValueError("нулевой размер")
                good += 1
            except Exception as exc:
                bad.append({"file": str(path), "error": f"{type(exc).__name__}: {exc}"[:240]})
        report["summary"]["images_decoded"] = good
        report["summary"]["sampled_images"] = min(len(image_paths), max(0, args.sample))
        report["summary"]["image_decode_errors"] = bad
        emit(report, "pillow_image_decode", "OK" if not bad and (good or not image_paths) else "WARN",
             f"Успешно: {good}; ошибок: {len(bad)}; проверено: {report['summary']['sampled_images']}")
    except Exception as exc:
        emit(report, "pillow", "ERROR", f"{type(exc).__name__}: {exc}")

    if db_path.is_file():
        try:
            con = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True, timeout=5)
            integrity = con.execute("PRAGMA quick_check").fetchone()[0]
            tables = {row[0] for row in con.execute(
                "SELECT name FROM sqlite_master WHERE type='table'")}
            counts = {}
            for table in ("photos", "ratings", "vision_embeddings"):
                if table in tables:
                    counts[table] = con.execute(f'SELECT COUNT(*) FROM "{table}"').fetchone()[0]
            con.close()
            report["summary"]["database_counts"] = counts
            emit(report, "sqlite_quick_check", "OK" if integrity == "ok" else "ERROR", str(integrity))
            emit(report, "sqlite_tables", "OK", json.dumps(counts, ensure_ascii=False))
        except Exception as exc:
            emit(report, "sqlite", "ERROR", f"{type(exc).__name__}: {exc}")
    else:
        emit(report, "database", "ERROR", f"База не найдена: {db_path}")

    if model_path:
        if model_path.is_file():
            try:
                digest = sha256_file(model_path)
                report["summary"]["model_size_bytes"] = model_path.stat().st_size
                report["summary"]["model_sha256"] = digest
                emit(report, "onnx_file", "OK", f"{model_path.stat().st_size} bytes; sha256={digest}")
                try:
                    import onnxruntime as ort
                    session = ort.InferenceSession(str(model_path), providers=["CPUExecutionProvider"])
                    inputs = [{"name": x.name, "shape": x.shape, "type": x.type} for x in session.get_inputs()]
                    outputs = [{"name": x.name, "shape": x.shape, "type": x.type} for x in session.get_outputs()]
                    report["summary"]["onnx_inputs"] = inputs
                    report["summary"]["onnx_outputs"] = outputs
                    emit(report, "onnx_runtime", "OK", json.dumps(
                        {"providers": session.get_providers(), "inputs": inputs, "outputs": outputs},
                        ensure_ascii=False, default=str))
                except Exception as exc:
                    emit(report, "onnx_runtime", "ERROR", f"{type(exc).__name__}: {exc}")
            except Exception as exc:
                emit(report, "onnx_file", "ERROR", f"{type(exc).__name__}: {exc}")
        else:
            emit(report, "onnx_file", "ERROR", f"Файл модели не найден: {model_path}")
    else:
        emit(report, "onnx_model", "SKIP", "Путь к модели не передан")

    errors = sum(x["status"] == "ERROR" for x in report["checks"])
    warnings = sum(x["status"] == "WARN" for x in report["checks"])
    report["summary"]["errors"] = errors
    report["summary"]["warnings"] = warnings
    report["summary"]["result"] = "ERROR" if errors else ("WARN" if warnings else "OK")

    for item in report["checks"]:
        print(f'[{item["status"]}] {item["check"]}: {item["detail"]}')
    print(f'\nИТОГ: {report["summary"]["result"]} | ошибок: {errors} | предупреждений: {warnings}')

    payload = json.dumps(report, ensure_ascii=False, indent=2, default=str)
    if args.report:
        out = Path(args.report).expanduser()
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(payload + "\n", encoding="utf-8")
        print(f"Отчёт сохранён: {out}")
    else:
        print("\n--- JSON REPORT ---")
        print(payload)
    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
