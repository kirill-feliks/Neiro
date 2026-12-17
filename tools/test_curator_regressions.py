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

    def test_mobileclip_fallback_points_to_installed_model(self):
        source = APP_FILE.read_text(encoding="utf-8")
        self.assertIn('Path.home() / "curator_models" / "mobileclip_s2" / "vision_model_int8.onnx"', source)
        self.assertIn(APP.VisionEngine.EXPECTED_SHA256, source)

    def test_visual_cache_has_its_own_version_stamp(self):
        source = APP_FILE.read_text(encoding="utf-8")
        self.assertIn('"vision_stamp": vision_stamp', source)
        self.assertIn('cache.get("vision_stamp", 0) == vision_stamp', source)
        self.assertIn("if not from_cache:", source)

    def test_mobileclip_embeddings_are_validated(self):
        source = APP_FILE.read_text(encoding="utf-8")
        self.assertIn("vec.size != 512", source)
        self.assertIn("not np.isfinite(vec).all()", source)


class VisionProfileTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.store = APP.Store(Path(self.tmp.name) / "test.db")

    def tearDown(self):
        self.store.db.close()
        self.tmp.cleanup()

    def add_rating_embedding(self, index, score):
        vec = [0.0] * 512
        vec[0 if score >= APP.LIKE_LINE else 1] = 1.0
        path = f"/safe-test/photo_{index}.jpg"
        blob = array("f", vec).tobytes()
        with self.store.db:
            self.store.db.execute(
                "INSERT INTO vision_embeddings VALUES(?,?,?,?,?,?)",
                (path, 123, 456, blob, APP.VisionEngine.MODEL_ID, float(index)))
            self.store.db.execute(
                "INSERT INTO ratings VALUES(?,?,?,?,?,?,?,?,?,?)",
                (f"key-{index}", f"{index:016x}", path, score, APP.pack([0.0] * len(APP.NAMES)),
                 1, float(index), None, "manual", APP.FEATURE_VERSION))

    def test_profile_waits_for_three_likes_and_dislikes(self):
        try:
            import numpy  # noqa: F401
        except ImportError:
            self.skipTest("NumPy недоступен")
        for i in range(2):
            self.add_rating_embedding(i, 9.0)
        for i in range(2, 5):
            self.add_rating_embedding(i, 1.0)
        self.assertIsNone(APP.vision_profile(self.store, APP.VisionEngine.MODEL_ID))

    def test_profile_builds_after_balanced_manual_feedback(self):
        try:
            import numpy  # noqa: F401
        except ImportError:
            self.skipTest("NumPy недоступен")
        for i in range(3):
            self.add_rating_embedding(i, 9.0)
        for i in range(3, 6):
            self.add_rating_embedding(i, 1.0)
        profile = APP.vision_profile(self.store, APP.VisionEngine.MODEL_ID)
        self.assertIsNotNone(profile)
        positive, negative = profile
        self.assertAlmostEqual(float(positive[0]), 1.0, places=5)
        self.assertAlmostEqual(float(negative[1]), 1.0, places=5)


if __name__ == "__main__":
    unittest.main(verbosity=2)
