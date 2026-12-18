#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Регрессионные проверки Curator AI Pro. Без доступа к пользовательским фото."""
from __future__ import annotations

import importlib.util
import math
import tempfile
import unittest
from array import array
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
APP_FILE = ROOT / "curator_ai_pro_v4 (1).py"
SPEC = importlib.util.spec_from_file_location("curator_app_under_test", APP_FILE)
APP = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(APP)


class CoreRegressionTests(unittest.TestCase):
    def test_source_compiles(self):
        source = APP_FILE.read_text(encoding="utf-8")
        compile(source, str(APP_FILE), "exec")

    def test_path_aware_file_keys_separate_same_size_and_mtime(self):
        first = APP.file_key(123, 456, "/gallery/a.jpg")
        second = APP.file_key(123, 456, "/gallery/b.jpg")
        self.assertNotEqual(first, second)
        self.assertEqual(APP.legacy_file_key(123, 456), "123:456")

    def test_legacy_rating_collision_does_not_hide_another_photo(self):
        from types import SimpleNamespace
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "gallery"
            root.mkdir()
            first, second = root / "first.jpg", root / "second.jpg"
            first.write_bytes(b"same-size")
            second.write_bytes(b"same-size")
            liked = root / "Liked"
            liked.mkdir()
            rated_copy = liked / first.name
            rated_copy.write_bytes(b"same-size")
            import os
            for path in (first, second, rated_copy):
                os.utime(path, (1000, 1000))
            size, mtime = first.stat().st_size, int(first.stat().st_mtime)
            store = APP.Store(Path(tmp) / "test.db")
            blob = APP.pack([0.0] * len(APP.NAMES))
            other_blob = APP.pack([0.1] * len(APP.NAMES))
            with store.db:
                store.db.execute(
                    "INSERT INTO photos VALUES(?,?,?,?,?,?,?,?,?)",
                    (str(first), size, mtime, APP.FEATURE_VERSION,
                     blob, "0000000000000000", 100, 100, None))
                store.db.execute(
                    "INSERT INTO photos VALUES(?,?,?,?,?,?,?,?,?)",
                    (str(second), size, mtime, APP.FEATURE_VERSION,
                     other_blob, "0000000000000000", 100, 100, None))
                store.db.execute(
                    "INSERT INTO ratings VALUES(?,?,?,?,?,?,?,?,?,?)",
                    (APP.legacy_file_key(size, mtime),
                     "0000000000000000", str(rated_copy), 9.0, blob,
                     1, 1.0, None, "manual", APP.FEATURE_VERSION))
            app = SimpleNamespace(store=store, source=root, focus="")
            remaining = list(APP.candidates(app))
            self.assertEqual([item["path"] for item in remaining], [str(second)])
            store.db.close()

    def test_feature_pack_round_trip(self):
        values = [0.0, 0.25, 1.0, -2.0, 8.5]
        self.assertEqual(APP.unpack(APP.pack(values)), values)

    def test_score_is_clamped(self):
        self.assertEqual(APP.clamp(-100), 0.0)
        self.assertEqual(APP.clamp(100), 10.0)
        self.assertEqual(APP.clamp(6.25), 6.25)

    def test_original_source_selection_logic_is_preserved(self):
        source = APP_FILE.read_text(encoding="utf-8")
        self.assertIn('args.source or self.store.get("source")', source)
        self.assertIn('default_source = (safe_source if safe_source.is_dir() else', source)
        self.assertNotIn('Path.home() / "CuratorSafePhotos"', source)

    def test_app_creates_public_liked_and_disliked_folders(self):
        from types import SimpleNamespace
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "gallery"
            root.mkdir()
            home = Path(tmp) / "work"
            args = SimpleNamespace(
                db=str(Path(tmp) / "curator.db"), home=str(home),
                source=str(root), workers=2, move=False,
                liked_from=None, vision_model=None)
            app = APP.App(args)
            self.assertTrue((root / "Liked").is_dir())
            self.assertTrue((root / "Disliked").is_dir())
            self.assertEqual(app.public_liked, root / "Liked")
            app.store.db.close()

    def test_app_reuses_existing_lowercase_liked_folder(self):
        from types import SimpleNamespace
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "gallery"
            (root / "liked").mkdir(parents=True)
            home = Path(tmp) / "work"
            args = SimpleNamespace(
                db=str(Path(tmp) / "curator.db"), home=str(home),
                source=str(root), workers=2, move=False,
                liked_from=None, vision_model=None)
            app = APP.App(args)
            self.assertEqual(app.public_liked, root / "liked")
            self.assertTrue((root / "Disliked").is_dir())
            app.store.db.close()

    def test_panel_image_preview_has_visible_error_fallback(self):
        source = APP_FILE.read_text(encoding="utf-8")
        self.assertIn("Не удалось показать фото", source)
        self.assertIn("Превью не удалось:", source)
        self.assertIn('route == "/img"', source)

    def test_mobileclip_fallback_points_to_installed_model(self):
        source = APP_FILE.read_text(encoding="utf-8")
        self.assertIn('Path.home() / "curator_models" / "mobileclip_s2" / "vision_model_int8.onnx"', source)
        self.assertIn(APP.VisionEngine.EXPECTED_SHA256, source)

    def test_visual_cache_has_its_own_version_stamp(self):
        source = APP_FILE.read_text(encoding="utf-8")
        self.assertIn('"vision_stamp": vision_stamp', source)
        self.assertIn('cache.get("vision_stamp", 0) == vision_stamp', source)
        self.assertIn("if not from_cache:", source)

    def test_score_cache_stamp_tracks_candidate_visual_embeddings(self):
        source = APP_FILE.read_text(encoding="utf-8")
        start = source.index("vision_stamp = app.store.db.execute(")
        end = source.index("same =", start)
        query = source[start:end]
        self.assertIn("FROM vision_embeddings WHERE model_id=?", query)
        self.assertIn("SELECT MAX(ts) AS ts FROM ratings", query)

    def test_mobileclip_encode_uses_bounded_256_square_input(self):
        import numpy as np

        class FakeSession:
            def __init__(self):
                self.shape = None

            def run(self, _outputs, inputs):
                pixels = inputs["pixel_values"]
                self.shape = pixels.shape
                return [np.ones((1, 512), dtype=np.float32)]

        with tempfile.TemporaryDirectory() as tmp:
            image_path = Path(tmp) / "wide.jpg"
            APP.Image.new("RGB", (1600, 900), "blue").save(image_path, quality=90)
            engine = APP.VisionEngine.__new__(APP.VisionEngine)
            engine.np = np
            engine.input_name = "pixel_values"
            engine.output_name = "image_embeds"
            engine.session = FakeSession()
            embedding = engine.encode(image_path)
            self.assertEqual(engine.session.shape, (1, 3, 256, 256))
            self.assertEqual(len(embedding), 512 * 4)
            vector = np.frombuffer(embedding, dtype=np.float32)
            self.assertAlmostEqual(float(np.linalg.norm(vector)), 1.0, places=5)

    def test_mobileclip_embeddings_are_validated(self):
        source = APP_FILE.read_text(encoding="utf-8")
        self.assertIn("vec.size != 512", source)
        self.assertIn("not np.isfinite(vec).all()", source)

    def test_visual_index_is_limited_to_rated_photos(self):
        source = APP_FILE.read_text(encoding="utf-8")
        start = source.index("def vision_index(app")
        end = source.index("def _fit_vision_linear", start)
        indexer = source[start:end]
        self.assertIn("SELECT DISTINCT path FROM ratings", indexer)
        self.assertIn("origin IN ('import','manual')", indexer)
        self.assertNotIn("FROM photos WHERE path LIKE", indexer)

    def test_selected_folder_vision_index_is_scoped(self):
        source = APP_FILE.read_text(encoding="utf-8")
        start = source.index("def vision_index(app, folder=None):")
        end = source.index("def _fit_vision_linear", start)
        indexer = source[start:end]
        self.assertIn("candidate.resolve().relative_to(folder_root)", indexer)
        self.assertIn("vision_index(app, folder=selected)", source)
        self.assertIn("if plan is None and not liked.is_dir()", source)

    def test_best_photo_threshold_change_discards_old_queue(self):
        source = APP_FILE.read_text(encoding="utf-8")
        start = source.index("def reply(self, mode, msg=\"\", min_score=None):")
        end = source.index("def scan_folders(self):", start)
        reply = source[start:end]
        self.assertIn("if next_min != self.min_score:", reply)
        self.assertIn("self.queue = []", reply)

    def test_panel_clicks_are_queued_not_dropped_while_busy(self):
        source = APP_FILE.read_text(encoding="utf-8")
        start = source.index("let mode='teach'")
        end = source.index("</script>", start)
        panel_js = source[start:end]
        self.assertIn("requestQueue=Promise.resolve()", panel_js)
        self.assertIn("const task=requestQueue.then(run,run)", panel_js)
        self.assertNotIn("if(busy)return", panel_js)
        self.assertNotIn("if(!busy)", panel_js)

    def test_panel_buttons_have_plain_language_help(self):
        source = APP_FILE.read_text(encoding="utf-8")
        self.assertIn("Plain-language help icons on every action button", source)
        self.assertIn("Эталон лайков", source)
        self.assertIn("Визуальный индекс", source)
        self.assertIn("Крайние оценки сильнее влияют", source)

    def test_panel_has_persistent_range_threshold(self):
        source = APP_FILE.read_text(encoding="utf-8")
        self.assertIn('id="min_score" type="range" min="0" max="10"', source)
        self.assertIn("min_score_value", source)
        self.assertIn('self.min_score', source)
        self.assertIn('"panel_min_score"', source)

    def test_panel_starts_incremental_recursive_scan(self):
        source = APP_FILE.read_text(encoding="utf-8")
        self.assertIn('panel.start("scan")', source)
        self.assertIn('if act == "scan":', source)
        self.assertIn("Cached photos are skipped", source)


    def test_panel_folder_picker_numbers_and_photo_counts(self):
        from types import SimpleNamespace
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "gallery"
            (source / "Liked" / "nested").mkdir(parents=True)
            (source / "liked").mkdir()
            (source / "Disliked").mkdir()
            (source / "Unpleasure").mkdir()
            (source / ".hidden").mkdir()
            (source / "review").mkdir()
            (source / "Liked" / "one.jpg").write_bytes(b"x")
            (source / "Liked" / "nested" / "two.png").write_bytes(b"x")
            (source / "liked" / "three.jpg").write_bytes(b"x")
            (source / "Disliked" / "bad.jpg").write_bytes(b"x")
            (source / "Unpleasure" / "bad.webp").write_bytes(b"x")
            (source / ".hidden" / "ignored.jpg").write_bytes(b"x")
            store = APP.Store(Path(tmp) / "test.db")
            app = SimpleNamespace(store=store, source=source, focus="")
            panel = APP.Panel(app, SimpleNamespace())
            self.assertEqual(panel.folder_rows, [
                ("Disliked", 1), ("liked", 1), ("Liked", 2), ("Liked/nested", 1), ("Unpleasure", 1)])
            self.assertEqual(panel.folders(), ["Disliked", "liked", "Liked", "Liked/nested", "Unpleasure"])
            store.db.close()


    def test_transfer_never_moves_or_deletes_source(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "original.jpg"
            destination = root / "liked"
            destination.mkdir()
            source.write_bytes(b"original-photo-bytes")
            copied = APP.transfer(source, destination)
            self.assertTrue(source.is_file())
            self.assertEqual(source.read_bytes(), b"original-photo-bytes")
            self.assertTrue(copied.is_file())
            self.assertEqual(copied.read_bytes(), source.read_bytes())

    def test_apply_rating_copies_public_label_and_undo_preserves_original(self):
        from types import SimpleNamespace
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "gallery"
            liked, disliked = root / "Liked", root / "Disliked"
            liked.mkdir(parents=True)
            disliked.mkdir()
            store = APP.Store(Path(tmp) / "test.db")
            app = SimpleNamespace(store=store, liked=Path(tmp) / "private-liked",
                                  disliked=Path(tmp) / "private-disliked",
                                  public_liked=liked, public_disliked=disliked)
            app.liked.mkdir()
            app.disliked.mkdir()
            for score, folder in ((9.0, liked), (1.0, disliked)):
                source = root / f"source-{int(score)}.jpg"
                source.write_bytes(f"original-{score}".encode())
                stat = source.stat()
                key = APP.file_key(stat.st_size, int(stat.st_mtime), str(source))
                item = {"path": str(source), "key": key, "blob": APP.pack(
                    [0.0] * len(APP.NAMES)), "dhash": int(score * 100),
                    "score": 5.0, "w": 10, "h": 10}
                record = APP.apply_rating(app, item, score, 1, None)
                row = store.db.execute(
                    "SELECT path,score,origin FROM ratings WHERE fkey=?", (key,)
                ).fetchone()
                self.assertIsNotNone(row)
                self.assertEqual(row[1:], (score, "manual"))
                target = Path(row[0])
                self.assertEqual(target.parent, folder)
                self.assertEqual(target.read_bytes(), source.read_bytes())
                self.assertTrue(source.is_file())
                APP.undo(app, record)
                self.assertFalse(target.exists())
                self.assertTrue(source.is_file())
                self.assertEqual(source.read_bytes(), f"original-{score}".encode())
                self.assertIsNone(store.db.execute(
                    "SELECT 1 FROM ratings WHERE fkey=?", (key,)).fetchone())
            store.db.close()

    def test_scan_never_deletes_stale_photo_rows(self):
        source = APP_FILE.read_text(encoding="utf-8")
        start = source.index("def scan(app):")
        end = source.index("# ───────────────────────────── 6. Модель", start)
        scanner = source[start:end]
        self.assertIn("Never delete stale index rows during a scan", scanner)
        self.assertIn("записи сохранены", scanner)
        self.assertNotIn("DELETE FROM photos", scanner)

    def test_move_flag_is_compatibility_only(self):
        source = APP_FILE.read_text(encoding="utf-8")
        self.assertIn("self.move = False", source)
        start = source.index("def apply_rating(")
        end = source.index("def undo(", start)
        handler = source[start:end]
        self.assertIn("transfer_once(path, folder)", handler)   # только копия, без дублей
        self.assertNotIn("app.move", handler)


class VisionProfileTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.store = APP.Store(Path(self.tmp.name) / "test.db")

    def tearDown(self):
        self.store.db.close()
        self.tmp.cleanup()

    def add_rating_embedding(self, index, score, origin="manual"):
        import random
        vec = [0.0] * 512
        if score >= APP.LIKE_LINE:
            vec[0] = 1.0
        else:
            vec[1] = 1.0
        # Tiny deterministic variation avoids identical training examples.
        vec[2 + (index % 20)] = 0.02
        blob = array("f", vec).tobytes()
        path = f"/safe-test/photo_{index}.jpg"
        hsh = random.Random(1000 + index).getrandbits(64)
        with self.store.db:
            self.store.db.execute(
                "INSERT INTO vision_embeddings VALUES(?,?,?,?,?,?)",
                (path, 123, 456, blob, APP.VisionEngine.MODEL_ID, float(index)))
            self.store.db.execute(
                "INSERT INTO ratings VALUES(?,?,?,?,?,?,?,?,?,?)",
                (f"key-{index}", f"{hsh:016x}", path, score,
                 APP.pack([0.0] * len(APP.NAMES)), 1, float(index),
                 None, origin, APP.FEATURE_VERSION))

    def test_data_diagnosis_counts_conflicting_near_duplicates(self):
        from types import SimpleNamespace
        shared = f"{12345:016x}"
        with self.store.db:
            for i, score in enumerate((9.0, 1.0)):       # одно фото, две противоположные оценки
                self.store.db.execute(
                    "INSERT INTO ratings VALUES(?,?,?,?,?,?,?,?,?,?)",
                    (f"c{i}", shared, f"/safe-test/dup_{i}.jpg", score,
                     APP.pack([0.0] * len(APP.NAMES)), 1, float(i), None, "manual", APP.FEATURE_VERSION))
            self.store.db.execute(
                "INSERT INTO ratings VALUES(?,?,?,?,?,?,?,?,?,?)",
                ("far", f"{(1 << 63) + 99:016x}", "/safe-test/far.jpg", 9.0,
                 APP.pack([0.0] * len(APP.NAMES)), 1, 3.0, None, "manual", APP.FEATURE_VERSION))
        report = APP.data_diagnosis(SimpleNamespace(store=self.store))
        self.assertIn("одинаковых фото с разными оценками 1", report)
        self.assertEqual(self.store.get("diag_report")["text"], report)
        self.assertIn("Визуальных признаков для проверки пока мало", report)

    def test_data_diagnosis_finds_the_feature_that_separates_likes(self):
        from types import SimpleNamespace
        import random
        rnd = random.Random(7)
        with self.store.db:
            for i in range(120):
                like = i % 2 == 0
                feats = [rnd.random() for _ in APP.NAMES]
                feats[APP.IDX_SHARP] = 0.7 + 0.3 * rnd.random() if like else 0.3 * rnd.random()
                self.store.db.execute(
                    "INSERT INTO ratings VALUES(?,?,?,?,?,?,?,?,?,?)",
                    (f"f{i}", f"{rnd.getrandbits(64):016x}", f"/safe-test/f{i}.jpg", 9.0 if like else 1.0,
                     APP.pack(feats), 1, float(i), None, "manual", APP.FEATURE_VERSION))
        report = APP.data_diagnosis(SimpleNamespace(store=self.store))
        self.assertIn("Что отличает ваши лайки", report)
        first = report.split("Что отличает ваши лайки")[1].splitlines()[1]
        self.assertIn("резкость: у лайков выше", first)

    def test_data_diagnosis_reports_visual_health(self):
        from types import SimpleNamespace
        for i in range(240):
            self.add_rating_embedding(i, 9.0 if i % 2 == 0 else 1.0)
        report = APP.data_diagnosis(SimpleNamespace(store=self.store))
        self.assertIn("Ближайший сосед по виду имеет ту же оценку", report)
        self.assertIn("средняя схожесть случайных фото", report)
        self.assertIn("только ваши оценки", report)

    def test_dedicated_liked_search_isolated_from_legacy_ratings(self):
        source = APP_FILE.read_text(encoding="utf-8")
        start = source.index("def liked_only_search(")
        end = source.index("def candidates(", start)
        search = source[start:end]
        self.assertIn('store.put("liked_only_folder"', search)
        self.assertIn('liked_only_extra_likes', search)
        self.assertIn('vision_embeddings', search)
        self.assertNotIn("FROM ratings", search)
        self.assertNotIn("disliked_hashes", search)
        self.assertIn('id="liked_search"', source)
        self.assertIn('id="dislike_btn"', source)
        self.assertIn('Дизлайк (учить)', source)
        self.assertIn('mode == "liked"', source)
        self.assertIn('Старые дизлайки и оценки не использовались', search)

    def test_liked_search_feedback_creates_real_supervised_labels(self):
        source = APP_FILE.read_text(encoding="utf-8")
        start = source.index('        if data["mode"] == "liked":')
        end = source.index('        if data["score"] == "skip":\n            with self.app.store.db:', start)
        handler = source[start:end]
        self.assertIn('record = apply_rating(self.app, item, score, self.session, self.model)', handler)
        self.assertIn('self.history.append((("liked_labeled", record, path), 1))', handler)
        self.assertIn('seen.add(path)', handler)
        self.assertIn('self.app.store.put("liked_search_scores", {})', handler)
        undo_start = source.index('elif isinstance(record, tuple) and record and record[0] == "liked_labeled":')
        undo_end = source.index('        else:', undo_start)
        liked_undo = source[undo_start:undo_end]
        self.assertIn('undo(self.app, applied_record)', liked_undo)
        self.assertIn('seen.discard(path)', liked_undo)
        self.assertIn('getattr(app, "public_liked", app.liked)', source)
        self.assertIn('getattr(app, "public_disliked", app.disliked)', source)
        self.assertIn('Liked: {liked_count} · Disliked: {disliked_count}', source)

    def test_liked_only_folder_builds_positive_reference_profile(self):
        for i in range(24):
            self.add_rating_embedding(i, 9.0, "import")
        profile = APP.vision_profile(self.store, APP.VisionEngine.MODEL_ID)
        self.assertIsNotNone(profile)
        self.assertEqual(profile["mode"], "positive_prototype")
        self.assertEqual(profile["positive"], 24)
        self.assertEqual(profile["negative"], 0)
        self.assertTrue(profile["enabled"])
        self.assertEqual(profile["profile_version"], 3)
        positive = array("f", [1.0, 0.0] + [0.0] * 510).tobytes()
        orthogonal = array("f", [0.0, 1.0] + [0.0] * 510).tobytes()
        self.assertGreater(APP.vision_affinity(positive, profile),
                           APP.vision_affinity(orthogonal, profile))

    def test_imported_folder_labels_are_usable_with_reduced_weight(self):
        for i in range(10):
            self.add_rating_embedding(i, 9.0 if i % 2 == 0 else 1.0)
        for i in range(10, 40):
            self.add_rating_embedding(i, 9.0 if i % 2 == 0 else 1.0, "import")
        profile = APP.vision_profile(self.store, APP.VisionEngine.MODEL_ID)
        self.assertIsNotNone(profile)
        self.assertEqual(profile["positive"], 20)
        self.assertEqual(profile["negative"], 20)

    def test_weak_visual_ranker_is_marked_disabled(self):
        from unittest.mock import patch
        for i in range(30):
            self.add_rating_embedding(i, 9.0 if i % 2 == 0 else 1.0)
        weak = {"accuracy": 0.51, "balanced_accuracy": 0.52,
                "pairwise": 0.51, "n_test": 10,
                "positive_test": 5, "negative_test": 5}
        with patch.object(APP, "_vision_metrics", return_value=weak):
            profile = APP.vision_profile(self.store, APP.VisionEngine.MODEL_ID)
        self.assertIsNotNone(profile)
        self.assertFalse(profile["enabled"])
        source = APP_FILE.read_text(encoding="utf-8")
        self.assertIn('if profile and not profile.get("enabled", True):', source)

    def test_visual_ranker_trains_and_reports_grouped_holdout(self):
        for i in range(30):
            self.add_rating_embedding(i, 9.0 if i % 2 == 0 else 1.0)
        profile = APP.vision_profile(self.store, APP.VisionEngine.MODEL_ID)
        self.assertIsNotNone(profile)
        self.assertEqual(profile["positive"], 15)
        self.assertEqual(profile["negative"], 15)
        self.assertTrue(profile["enabled"])
        metrics = profile["metrics"]
        self.assertGreaterEqual(metrics["n_test"], 4)
        self.assertIn("balanced_accuracy", metrics)
        self.assertIn("pairwise", metrics)
        self.assertGreater(metrics["pairwise"], 0.9)
        positive = array("f", [1.0, 0.0] + [0.0] * 510).tobytes()
        negative = array("f", [0.0, 1.0] + [0.0] * 510).tobytes()
        self.assertGreater(APP.vision_affinity(positive, profile),
                           APP.vision_affinity(negative, profile))
        # The trained profile is cached and reused until feedback or an embedding changes.
        self.assertEqual(profile, APP.vision_profile(self.store, APP.VisionEngine.MODEL_ID))
        with self.store.db:
            self.store.db.execute(
                "UPDATE vision_embeddings SET ts=999 WHERE path=?",
                ("/safe-test/photo_0.jpg",))
        refreshed = APP.vision_profile(self.store, APP.VisionEngine.MODEL_ID)
        self.assertGreater(refreshed["stamp"], profile["stamp"])


    def test_liked_only_search_accepts_path_string_candidate_resolution(self):
        from types import SimpleNamespace
        from unittest.mock import patch
        import os
        import numpy as np

        class FakeEngine:
            MODEL_ID = APP.VisionEngine.MODEL_ID
            def encode(self, _path):
                vector = np.zeros(512, dtype=np.float32)
                vector[0] = 1.0
                return vector.tobytes()

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "gallery"
            liked = root / "Liked"
            liked.mkdir(parents=True)
            candidate = root / "candidate.jpg"
            candidate.write_bytes(b"candidate")
            liked_files = []
            for index in range(12):
                path = liked / f"like_{index}.jpg"
                path.write_bytes(b"liked")
                liked_files.append((str(path), path.stat().st_size,
                                    int(path.stat().st_mtime)))
            store = APP.Store(Path(tmp) / "test.db")
            stat = candidate.stat()
            with store.db:
                store.db.execute(
                    "INSERT INTO photos VALUES(?,?,?,?,?,?,?,?,?)",
                    (str(candidate), stat.st_size, int(stat.st_mtime),
                     APP.FEATURE_VERSION, APP.pack([0.0] * len(APP.NAMES)),
                     "0000000000000000", 10, 10, None))
            app = SimpleNamespace(source=root, store=store, vision=None,
                                  vision_model=None)
            candidate_row = (str(candidate), stat.st_size,
                             int(stat.st_mtime))
            all_files = liked_files + [candidate_row]
            with patch.object(APP, "get_vision", return_value=FakeEngine()), patch.object(APP, "walk", return_value=liked_files):
                result = APP.liked_only_search(app, liked, batch_size=10)
            self.assertIn("Профиль построен только по 12 лайкам", result)
            self.assertIn(str(candidate), store.get("liked_search_scores"))
            store.db.close()


class SafeTrainingBackupTests(unittest.TestCase):
    def test_backup_uses_consistent_sqlite_snapshot(self):
        import importlib.util
        import sqlite3
        spec = importlib.util.spec_from_file_location(
            "neiro_safe_train_under_test", ROOT / "tools" / "neiro_safe_train.py")
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        with tempfile.TemporaryDirectory() as tmp:
            db_path = Path(tmp) / "curator.db"
            db = sqlite3.connect(db_path)
            db.execute("CREATE TABLE photos(path TEXT PRIMARY KEY)")
            db.execute("CREATE TABLE ratings(fkey TEXT PRIMARY KEY)")
            db.execute("INSERT INTO photos VALUES('original.jpg')")
            db.execute("INSERT INTO ratings VALUES('rating-1')")
            db.commit()
            backup = module.backup_database(db_path)
            db.execute("INSERT INTO photos VALUES('after-backup.jpg')")
            db.commit()
            db.close()
            snapshot = sqlite3.connect(backup)
            self.assertEqual(snapshot.execute("PRAGMA quick_check").fetchone()[0], "ok")
            self.assertEqual(snapshot.execute("SELECT COUNT(*) FROM photos").fetchone()[0], 1)
            self.assertEqual(snapshot.execute("SELECT COUNT(*) FROM ratings").fetchone()[0], 1)
            snapshot.close()

    def test_safe_training_script_compiles(self):
        path = ROOT / "tools" / "neiro_safe_train.py"
        compile(path.read_text(encoding="utf-8"), str(path), "exec")

    def test_import_uses_public_liked_and_disliked_folders(self):
        source = APP_FILE.read_text(encoding="utf-8")
        self.assertIn('getattr(app, "public_liked", app.liked)', source)
        self.assertIn('getattr(app, "public_disliked", app.disliked)', source)
        self.assertIn('((liked, 9.0), (disliked, 1.0))', source)

    def test_safe_training_imports_labels_before_fitting(self):
        source = (ROOT / "tools" / "neiro_safe_train.py").read_text(encoding="utf-8")
        self.assertLess(source.index("app_module.import_folders(app)"),
                        source.index("app_module.train(app.store, quick=False"))

class ReadOnlyPreflightTests(unittest.TestCase):
    def test_preflight_script_compiles(self):
        path = ROOT / "tools" / "neiro_preflight.py"
        compile(path.read_text(encoding="utf-8"), str(path), "exec")

    def test_preflight_store_discards_cache_writes(self):
        import importlib.util
        spec = importlib.util.spec_from_file_location(
            "neiro_preflight_under_test", ROOT / "tools" / "neiro_preflight.py")
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        with tempfile.TemporaryDirectory() as tmp:
            import sqlite3
            db = sqlite3.connect(Path(tmp) / "readonly.db")
            db.execute("CREATE TABLE meta(k TEXT PRIMARY KEY, v TEXT)")
            db.execute("INSERT INTO meta VALUES('existing', '123')")
            db.commit()
            store = module.ReadOnlyStore(db)
            self.assertEqual(store.get("existing"), 123)
            store.put("new_cache", {"should": "not persist"})
            self.assertIsNone(db.execute(
                "SELECT v FROM meta WHERE k='new_cache'").fetchone())
            db.close()

    def test_preflight_uses_sqlite_read_only_uri(self):
        import importlib.util
        import sqlite3
        spec = importlib.util.spec_from_file_location(
            "neiro_preflight_under_test_ro", ROOT / "tools" / "neiro_preflight.py")
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "readonly.db"
            writable = sqlite3.connect(path)
            writable.execute("CREATE TABLE sample(value INTEGER)")
            writable.commit()
            writable.close()
            readonly = module.connect_readonly(path)
            with self.assertRaises(sqlite3.OperationalError):
                readonly.execute("INSERT INTO sample VALUES(1)")
            readonly.close()


if __name__ == "__main__":
    unittest.main(verbosity=2)
