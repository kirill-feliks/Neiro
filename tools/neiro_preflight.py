#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Read-only NEIRO preflight: database, labels, embeddings, dry-run training and ONNX inference.

This tool does not write to SQLite, change photo files, create folders, or start indexing.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import sqlite3
import sys
import time
from collections import Counter
from pathlib import Path
from types import SimpleNamespace


ROOT = Path(__file__).resolve().parents[1]
APP_FILE = ROOT / "curator_ai_pro_v4 (1).py"


def load_app_module():
    spec = importlib.util.spec_from_file_location("neiro_preflight_app", APP_FILE)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load application module: {APP_FILE}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class ReadOnlyStore:
    """Minimal Store facade. put() deliberately discards cache writes."""
    def __init__(self, connection):
        self.db = connection

    def get(self, key, default=None):
        row = self.db.execute("SELECT v FROM meta WHERE k=?", (key,)).fetchone()
        if not row:
            return default
        try:
            return json.loads(row[0])
        except (TypeError, ValueError):
            return default

    def put(self, _key, _value):
        # Training/profile functions may cache results; preflight must not write.
        return None


def connect_readonly(path: Path):
    return sqlite3.connect(path.resolve().as_uri() + "?mode=ro", uri=True, timeout=5)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", required=True)
    parser.add_argument("--db", required=True)
    parser.add_argument("--model", default="")
    parser.add_argument("--liked", default="Liked")
    parser.add_argument("--report", default="")
    parser.add_argument("--sample", type=int, default=3)
    args = parser.parse_args()

    source = Path(args.source).expanduser().resolve()
    db_path = Path(args.db).expanduser().resolve()
    model_path = Path(args.model).expanduser().resolve() if args.model else None
    result = {
        "tool": "neiro_readonly_preflight",
        "version": 1,
        "python": sys.version.split()[0],
        "source": str(source),
        "database": str(db_path),
        "model": str(model_path) if model_path else None,
        "checks": [],
        "summary": {},
    }

    def check(name, status, detail):
        result["checks"].append({"check": name, "status": status, "detail": str(detail)})

    print("NEIRO PREFLIGHT — READ ONLY")
    print("База и фото не изменяются; индексация и обучение не запускаются с сохранением.\n")

    if not source.is_dir():
        check("source_folder", "ERROR", f"Не найдена папка: {source}")
        result["summary"]["result"] = "ERROR"
        return finish(result, args.report)
    check("source_folder", "OK", source)

    try:
        app = load_app_module()
    except Exception as exc:
        check("application_import", "ERROR", f"{type(exc).__name__}: {exc}")
        result["summary"]["result"] = "ERROR"
        result["summary"]["errors"] = 1
        return finish(result, args.report)

    liked = source / args.liked
    if not liked.is_dir():
        try:
            liked = next(p for p in source.iterdir()
                         if p.is_dir() and p.name.casefold() == args.liked.casefold())
        except (OSError, StopIteration):
            pass
    liked_files = []
    if liked.is_dir():
        try:
            liked_files = list(app.walk(str(liked), set()))
            check("liked_folder", "OK", f"{liked}; files={len(liked_files)}")
        except Exception as exc:
            check("liked_folder", "WARN", f"{type(exc).__name__}: {exc}")
    else:
        check("liked_folder", "WARN", f"Не найдена: {liked}")

    if not db_path.is_file():
        check("database", "ERROR", f"Не найдена база: {db_path}")
        result["summary"]["result"] = "ERROR"
        return finish(result, args.report)

    con = None
    try:
        con = connect_readonly(db_path)
        integrity = con.execute("PRAGMA quick_check").fetchone()[0]
        check("sqlite_quick_check", "OK" if integrity == "ok" else "ERROR", integrity)
        tables = {r[0] for r in con.execute("SELECT name FROM sqlite_master WHERE type='table'")}
        required = {"photos", "ratings", "vision_embeddings", "meta"}
        missing = sorted(required - tables)
        if missing:
            check("schema", "ERROR", f"Отсутствуют таблицы: {missing}")
            result["summary"]["result"] = "ERROR"
            return finish(result, args.report)
        counts = {
            table: con.execute(f'SELECT COUNT(*) FROM "{table}"').fetchone()[0]
            for table in ("photos", "ratings", "vision_embeddings")
        }
        result["summary"]["database_counts"] = counts
        check("database_counts", "OK", counts)

        collision = con.execute(
            "SELECT COUNT(*), COALESCE(SUM(n),0) FROM ("
            "SELECT COUNT(*) AS n FROM photos GROUP BY size,mtime HAVING COUNT(*)>1)"
        ).fetchone()
        result["summary"]["legacy_fingerprint_collisions"] = {
            "groups": collision[0], "photo_rows_in_groups": collision[1]}
        check("legacy_fingerprint_collisions", "WARN" if collision[0] else "OK",
              f"groups={collision[0]}; affected_photo_rows={collision[1]} "
              "(same size + second-level mtime can collide)")

        rated_paths = con.execute(
            "SELECT COUNT(DISTINCT path) FROM ratings "
            "WHERE path IS NOT NULL AND origin IN ('manual','import')"
        ).fetchone()[0]
        photos = con.execute(
            "SELECT COUNT(*), SUM(CASE WHEN feats IS NOT NULL AND ver=? THEN 1 ELSE 0 END), "
            "SUM(CASE WHEN err IS NOT NULL THEN 1 ELSE 0 END) FROM photos",
            (app.FEATURE_VERSION,)).fetchone()
        result["summary"]["photo_feature_rows"] = {
            "total": photos[0], "usable_current_features": photos[1] or 0,
            "recorded_decode_errors": photos[2] or 0}
        check("photo_feature_cache", "OK" if photos[1] else "WARN",
              result["summary"]["photo_feature_rows"])

        rating_rows = con.execute(
            "SELECT score,origin FROM ratings WHERE ver=?",
            (app.FEATURE_VERSION,)).fetchall()
        labels = Counter()
        origins = Counter()
        for score, origin in rating_rows:
            origins[str(origin)] += 1
            if score >= app.LIKE_LINE:
                labels["positive"] += 1
            elif score <= app.STRONG_MINUS:
                labels["negative"] += 1
            else:
                labels["middle"] += 1
        result["summary"]["rating_labels"] = dict(labels)
        result["summary"]["rating_origins"] = dict(origins)
        check("rating_balance", "OK" if labels["positive"] and labels["negative"] else "WARN",
              f"positive={labels['positive']}, negative={labels['negative']}, middle={labels['middle']}")

        model_id = app.VisionEngine.MODEL_ID
        embed = con.execute(
            "SELECT COUNT(*), SUM(CASE WHEN length(embedding)=2048 THEN 1 ELSE 0 END), "
            "SUM(CASE WHEN model_id=? THEN 1 ELSE 0 END) FROM vision_embeddings",
            (model_id,)).fetchone()
        joined = con.execute(
            "SELECT COUNT(*), SUM(CASE WHEN r.score>=? THEN 1 ELSE 0 END), "
            "SUM(CASE WHEN r.score<=? THEN 1 ELSE 0 END) "
            "FROM vision_embeddings v JOIN ratings r ON r.path=v.path "
            "WHERE v.model_id=? AND r.origin IN ('manual','import') AND r.ver=?",
            (app.LIKE_LINE, app.STRONG_MINUS, model_id, app.FEATURE_VERSION)).fetchone()
        result["summary"]["embedding_rows"] = {
            "total": embed[0], "valid_512d_blobs": embed[1] or 0,
            "current_model": embed[2] or 0,
            "rated_image_paths": rated_paths,
            "rated_images_with_current_model": joined[0],
            "estimated_rated_images_missing_embedding": max(0, rated_paths - joined[0]),
            "positive_rated_embeddings": joined[1] or 0,
            "negative_rated_embeddings": joined[2] or 0}
        bad_blobs = embed[0] - (embed[1] or 0)
        check("embedding_blob_integrity", "OK" if bad_blobs == 0 else "WARN",
              f"valid={embed[1] or 0}; invalid_size={bad_blobs}")
        check("vision_training_balance",
              "OK" if (joined[1] or 0) >= 12 and (joined[2] or 0) >= 12 else "WARN",
              f"current-model labels: positive={joined[1] or 0}, negative={joined[2] or 0}")

        readonly = ReadOnlyStore(con)
        try:
            started = time.perf_counter()
            dry_model = app.train(readonly, quick=True, verbose=False, save=False)
            elapsed = time.perf_counter() - started
            if dry_model:
                result["summary"]["classic_training_dry_run"] = {
                    "status": "OK", "seconds": round(elapsed, 3),
                    "metrics": dry_model.d["metrics"]}
                check("classic_training_dry_run", "OK",
                      f"Обучение без сохранения: {elapsed:.2f} сек; "
                      f"samples={dry_model.d['metrics']['n']}")
            else:
                result["summary"]["classic_training_dry_run"] = {"status": "NOT_READY"}
                check("classic_training_dry_run", "WARN",
                      "Недостаточно разнообразных оценок для обучения.")
        except Exception as exc:
            check("classic_training_dry_run", "ERROR", f"{type(exc).__name__}: {exc}")

        try:
            profile = app.vision_profile(readonly, model_id)
            if profile:
                result["summary"]["vision_profile_dry_run"] = {
                    "mode": profile.get("mode"),
                    "positive": profile.get("positive"),
                    "negative": profile.get("negative"),
                    "metrics": profile.get("metrics")}
                enabled = profile.get("enabled", True)
                check("vision_profile_dry_run", "OK" if enabled else "WARN",
                      f"mode={profile.get('mode')}; enabled={enabled}; "
                      f"positives={profile.get('positive')}; "
                      f"negatives={profile.get('negative')}; metrics={profile.get('metrics')}; "
                      "weak visual profiles are excluded from photo ranking")
            else:
                result["summary"]["vision_profile_dry_run"] = {"status": "NOT_READY"}
                check("vision_profile_dry_run", "WARN",
                      "Недостаточно валидных эмбеддингов и/или обоих классов.")
        except Exception as exc:
            check("vision_profile_dry_run", "ERROR", f"{type(exc).__name__}: {exc}")

    except Exception as exc:
        check("database_read", "ERROR", f"{type(exc).__name__}: {exc}")
    finally:
        if con is not None:
            con.close()

    if model_path:
        try:
            if not model_path.is_file():
                raise FileNotFoundError(model_path)
            app = load_app_module()
            engine = app.VisionEngine(model_path)
            sample_paths = [Path(item[0]) for item in liked_files[:max(1, args.sample)]]
            if not sample_paths:
                sample_paths = [Path(row[0]) for row in conless_photo_sample(db_path, max(1, args.sample))]
            timings = []
            for path in sample_paths:
                started = time.perf_counter()
                vector = engine.encode(path)
                timings.append(time.perf_counter() - started)
                if len(vector) != 2048:
                    raise ValueError(f"Неверный размер эмбеддинга: {len(vector)}")
            avg = sum(timings) / len(timings) if timings else 0.0
            pending = result["summary"].get("embedding_rows", {}).get(
                "estimated_rated_images_missing_embedding", 0)
            result["summary"]["onnx_inference"] = {
                "providers": engine.providers, "samples": len(timings),
                "seconds_each": [round(x, 3) for x in timings],
                "average_seconds": round(avg, 3),
                "estimated_pending_rated_seconds": round(avg * pending, 1),
                "estimated_pending_rated_images": pending}
            check("onnx_inference", "OK" if timings else "WARN",
                  f"providers={engine.providers}; samples={len(timings)}; "
                  f"avg={avg:.3f}s/image; rated backlog≈{pending}; "
                  f"estimate≈{avg*pending/60:.1f}min")
        except Exception as exc:
            check("onnx_inference", "ERROR", f"{type(exc).__name__}: {exc}")
    else:
        check("onnx_inference", "SKIP", "Путь --model не передан.")

    errors = sum(c["status"] == "ERROR" for c in result["checks"])
    warnings = sum(c["status"] == "WARN" for c in result["checks"])
    result["summary"]["errors"] = errors
    result["summary"]["warnings"] = warnings
    result["summary"]["result"] = "ERROR" if errors else ("WARN" if warnings else "OK")
    return finish(result, args.report)


def conless_photo_sample(db_path: Path, limit: int):
    con = connect_readonly(db_path)
    try:
        return con.execute(
            "SELECT path FROM photos WHERE feats IS NOT NULL AND err IS NULL LIMIT ?",
            (limit,)).fetchall()
    finally:
        con.close()


def finish(result, report_path: str) -> int:
    for item in result["checks"]:
        print(f'[{item["status"]}] {item["check"]}: {item["detail"]}')
    summary = result["summary"]
    print(f'\nИТОГ: {summary.get("result", "ERROR")} | '
          f'ошибок: {summary.get("errors", 0)} | '
          f'предупреждений: {summary.get("warnings", 0)}')
    payload = json.dumps(result, ensure_ascii=False, indent=2, default=str)
    if report_path:
        target = Path(report_path).expanduser()
        target.write_text(payload + "\n", encoding="utf-8")
        print(f"Отчёт: {target}")
    else:
        print("\n--- JSON ---\n" + payload)
    return 1 if summary.get("errors", 0) or summary.get("result") == "ERROR" else 0


if __name__ == "__main__":
    raise SystemExit(main())
