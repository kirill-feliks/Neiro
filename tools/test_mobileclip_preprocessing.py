#!/usr/bin/env python3
"""Validate MobileCLIP-S2 preprocessing and embeddings using generated safe fixtures only.

No gallery access. Generates simple synthetic RGB images in memory.
"""
from __future__ import annotations

import hashlib
from pathlib import Path

import numpy as np
import onnxruntime as ort
from PIL import Image, ImageDraw

MODEL = Path.home() / "curator_models/mobileclip_s2/vision_model_int8.onnx"
IMAGE_SIZE = 256


def preprocess(image: Image.Image) -> np.ndarray:
    # Explicit, reproducible preprocessing: RGB, resize shortest side,
    # center crop 256x256, float32 [0,1]. No mean/std normalization.
    image = image.convert("RGB")
    w, h = image.size
    scale = IMAGE_SIZE / min(w, h)
    nw, nh = round(w * scale), round(h * scale)
    image = image.resize((nw, nh), Image.Resampling.BICUBIC)
    left = (nw - IMAGE_SIZE) // 2
    top = (nh - IMAGE_SIZE) // 2
    image = image.crop((left, top, left + IMAGE_SIZE, top + IMAGE_SIZE))
    arr = np.asarray(image, dtype=np.float32) / 255.0
    return np.transpose(arr, (2, 0, 1))[None, ...]


def fixture(kind: str) -> Image.Image:
    im = Image.new("RGB", (320, 280), (235, 235, 235))
    d = ImageDraw.Draw(im)
    if kind == "red_shapes":
        d.rectangle((20, 20, 150, 250), fill=(220, 30, 30))
        d.ellipse((165, 45, 290, 170), fill=(30, 50, 220))
    elif kind == "green_stripes":
        for y in range(0, 280, 28):
            d.rectangle((0, y, 320, y + 13), fill=(20, 170, 70))
    else:
        d.ellipse((55, 35, 260, 245), fill=(235, 190, 20))
        d.rectangle((0, 130, 320, 155), fill=(40, 40, 40))
    return im


def main() -> int:
    if not MODEL.is_file():
        print(f"ERROR: model not found: {MODEL}")
        return 2
    print("Using generated synthetic fixtures only; no personal images are read.")
    sess = ort.InferenceSession(str(MODEL), providers=ort.get_available_providers())
    inp = sess.get_inputs()[0]
    out = sess.get_outputs()[0]
    print(f"Input: {inp.name} {inp.shape} {inp.type}")
    print(f"Output: {out.name} {out.shape} {out.type}")

    vectors = []
    for kind in ("red_shapes", "green_stripes", "yellow_circle"):
        x = preprocess(fixture(kind))
        y = np.asarray(sess.run([out.name], {inp.name: x})[0], dtype=np.float32)
        if y.shape != (1, 512) or not np.isfinite(y).all():
            print(f"FAIL: unexpected output for {kind}: shape={y.shape}")
            return 3
        v = y[0]
        norm = float(np.linalg.norm(v))
        if not np.isfinite(norm) or norm <= 1e-8:
            print(f"FAIL: invalid embedding norm for {kind}: {norm}")
            return 4
        # L2-normalize embeddings for cosine similarity downstream.
        v = v / norm
        vectors.append(v)
        print(f"{kind}: embedding=512, norm_before={norm:.5f}, sha256={hashlib.sha256(v.tobytes()).hexdigest()[:16]}")

    print("\nCosine similarities (synthetic fixtures; smoke test, not semantic benchmark):")
    for i in range(len(vectors)):
        for j in range(i + 1, len(vectors)):
            sim = float(np.dot(vectors[i], vectors[j]))
            print(f"  fixture_{i} vs fixture_{j}: {sim:.5f}")

    print("\nPASS: preprocessing pipeline executed and produced finite 512D embeddings.")
    print("WARNING: preprocessing was implemented from the published config; validate against the exact model card before production use.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
