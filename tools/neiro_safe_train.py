#!/usr/bin/env python3
"""Create and verify a SQLite snapshot before running the classic taste trainer.

This command does not scan or modify gallery files. The backup is made with
SQLite's online backup API, so committed WAL content is included consistently.
"""
from __future__ import annotations

import argparse
import importlib.util
import os
from pathlib import Path
import shutil
import sqlite3
import sys
import time
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[1]
APP_FILE = ROOT / "curator_ai_pro_v4 (1).py"


def _counts(connection):
    tables = {row[0] for row in connection.execute(
        "SELECT name FROM sqlite_master WHERE type='table'")}
    result = {}
    for table in ("photos", "ratings", "vision_embeddings"):
        if table in tables:
            result[table] = connection.execute(
                f'SELECT COUNT(*) FROM "{table}"').fetchone()[0]
    return result


def backup_database(db_path: Path) -> Path:
    db_path = db_path.expanduser().resolve()
    if not db_path.is_file():
        raise FileNotFoundError(f"База не найдена: {db_path}")
    backup_dir = db_path.parent / "backups"
    backup_dir.mkdir(parents=True, exist_ok=True)
    stamp = time.strftime("%Y%m%d-%H%M%S")
    target = backup_dir / f"curator-{stamp}.sqlite3"
    temp = target.with_suffix(".sqlite3.part")
    sidecars = [db_path, Path(str(db_path) + "-wal"), Path(str(db_path) + "-shm")]
    estimate = sum(p.stat().st_size for p in sidecars if p.exists())
    required = max(64 * 1024 * 1024, int(estimate * 1.25))
    if shutil.disk_usage(backup_dir).free < required:
        raise OSError(
            f"Недостаточно места для резервной копии: нужно примерно "
            f"{required // (1024 * 1024)} MiB свободного места.")
    uri = "file:" + quote(str(db_path), safe="/") + "?mode=ro"
    source = sqlite3.connect(uri, uri=True, timeout=30)
    destination = sqlite3.connect(temp, timeout=30)
    try:
        source_counts = _counts(source)
        source.backup(destination)
        destination.commit()
        result = destination.execute("PRAGMA quick_check").fetchone()[0]
        if result != "ok":
            raise sqlite3.DatabaseError(f"Проверка резервной копии: {result}")
        if _counts(destination) != source_counts:
            raise sqlite3.DatabaseError("Количество записей в копии не совпадает с оригиналом.")
    except Exception:
        destination.close()
        source.close()
        temp.unlink(missing_ok=True)
        raise
    destination.close()
    source.close()
    os.replace(temp, target)
    return target


def load_app_module():
    spec = importlib.util.spec_from_file_location("neiro_curator_app", APP_FILE)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Не удалось загрузить приложение: {APP_FILE}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    parser = argparse.ArgumentParser(
        description="Backup + verified classic taste-model training; no gallery scan.")
    parser.add_argument("--db", default="~/.curator/curator.db")
    parser.add_argument("--source", default="/storage/emulated/0/JuicyVault")
    parser.add_argument("--model", default="/storage/emulated/0/JuicyVault/models/vision_model.onnx")
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--skip-vision-index", action="store_true",
                        help="train classic model only; do not encode rated photos")
    args = parser.parse_args()
    db_path = Path(args.db).expanduser()

    backup = backup_database(db_path)
    print(f"[OK] Проверенная резервная копия: {backup}", flush=True)

    app_module = load_app_module()
    cli = app_module.build_parser().parse_args([
        "train", "--source", args.source, "--db", str(db_path),
        "--vision-model", args.model, "--workers", str(args.workers)])
    app = app_module.App(cli)
    try:
        before = app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        print("[INFO] Импортирую папки Liked (плюс) и Disliked (минус). "
              "Повторно уже учтённые фото не добавляются.", flush=True)
        app_module.import_folders(app)
        after = app.store.db.execute("SELECT COUNT(*) FROM ratings").fetchone()[0]
        print(f"[OK] Новых размеченных фото: {after - before}; "
              f"всего оценок: {after}", flush=True)
        model = app_module.train(app.store, quick=False, verbose=True, save=True)
        if model is None:
            raise RuntimeError("Обучение не стартовало: недостаточно пригодных оценок.")
        verified = app_module.load_model(app.store)
        if verified is None or verified.d.get("count", 0) != model.d.get("count", -1):
            raise RuntimeError("Проверка сохранённой модели не прошла.")
        print("[OK] Классическая модель обучена и повторно загружена из базы.")
        print(f"[OK] Обучающих оценок: {model.d['metrics']['n']}")
        print(f"[OK] Метрики: {model.d['metrics']}")
        if not args.skip_vision_index:
            print("[INFO] Запускаю MobileCLIP только для уже оценённых фото. "
                  "Полная галерея не сканируется; результат сохраняется по одному фото.", flush=True)
            try:
                app_module.vision_index(app)
                profile = app_module.vision_profile(
                    app.store, app_module.VisionEngine.MODEL_ID)
                if profile:
                    print(f"[INFO] Visual ranker: enabled={profile.get('enabled', True)}; "
                          f"positive={profile.get('positive')}; "
                          f"negative={profile.get('negative')}; "
                          f"metrics={profile.get('metrics')}")
                else:
                    print("[WARN] Visual ranker пока не собран: недостаточно примеров обоих классов.")
                liked_folder = getattr(app, "public_liked", Path(args.source) / "Liked")
                if liked_folder.is_dir():
                    print("[INFO] Строю отдельный положительный профиль из Liked "
                          "(без превращения лайков в дизлайки и без изменения файлов).", flush=True)
                    try:
                        print(app_module.liked_only_search(app, liked_folder, batch_size=300))
                    except Exception as liked_exc:
                        print(f"[WARN] Профиль Liked не завершён: "
                              f"{type(liked_exc).__name__}: {liked_exc}")
            except Exception as exc:
                print(f"[WARN] MobileCLIP index не завершён: {type(exc).__name__}: {exc}")
                print("[INFO] Уже сохранённые эмбеддинги останутся в базе; повторный запуск продолжит с пропуском готовых.")
        print(f"[OK] Резервная копия: {backup}")
    finally:
        app.store.db.close()


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print(f"[ERROR] {type(exc).__name__}: {exc}", file=sys.stderr)
        sys.exit(1)
