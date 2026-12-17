#!/usr/bin/env python3
"""Inspect and smoke-test the local MobileCLIP ONNX model using synthetic input only."""
from __future__ import annotations

import sys
from pathlib import Path

MODEL = Path.home() / "curator_models/mobileclip_s2/vision_model_int8.onnx"


def main() -> int:
    if not MODEL.is_file():
        print(f"ERROR: model not found: {MODEL}")
        return 2
    try:
        import numpy as np
        import onnxruntime as ort
    except Exception as exc:
        print(f"ERROR: dependency import failed: {type(exc).__name__}: {exc}")
        return 3

    print(f"Model: {MODEL}")
    print(f"Size: {MODEL.stat().st_size:,} bytes")
    print(f"ONNX Runtime: {ort.__version__}")
    print(f"Available providers: {ort.get_available_providers()}")

    try:
        session = ort.InferenceSession(str(MODEL), providers=ort.get_available_providers())
    except Exception as exc:
        print(f"ERROR: ONNX session creation failed: {type(exc).__name__}: {exc}")
        return 4

    print("\nInputs:")
    for item in session.get_inputs():
        print(f"  name={item.name!r}, shape={item.shape}, type={item.type}")
    print("\nOutputs:")
    for item in session.get_outputs():
        print(f"  name={item.name!r}, shape={item.shape}, type={item.type}")

    inputs = session.get_inputs()
    if len(inputs) != 1:
        print("\nSTOP: expected one input; automatic smoke test will not guess input mapping.")
        return 5

    meta = inputs[0]
    if meta.type != "tensor(float)":
        print(f"\nSTOP: input type is {meta.type}; safe dummy test supports float input only.")
        return 6

    shape = []
    for axis, dim in enumerate(meta.shape):
        if isinstance(dim, int) and dim > 0:
            shape.append(dim)
        elif axis == 0:
            shape.append(1)
        elif axis == 1:
            shape.append(3)
        elif axis in (2, 3):
            shape.append(256)
        else:
            print(f"\nSTOP: cannot safely infer dynamic input dimension {axis}: {dim!r}")
            return 7

    if len(shape) != 4 or shape[0] != 1 or shape[1] != 3:
        print(f"\nSTOP: unexpected input layout {shape}; no guesswork.")
        return 8

    # Synthetic zero tensor only; no user photos are read.
    dummy = np.zeros(shape, dtype=np.float32)
    try:
        values = session.run(None, {meta.name: dummy})
    except Exception as exc:
        print(f"\nERROR: synthetic inference failed: {type(exc).__name__}: {exc}")
        return 9

    print("\nSynthetic inference: PASS")
    for spec, value in zip(session.get_outputs(), values):
        arr = np.asarray(value)
        print(f"  {spec.name}: shape={arr.shape}, dtype={arr.dtype}, finite={bool(np.isfinite(arr).all())}")
        if arr.size:
            print(f"    min={float(np.nanmin(arr)):.6g}, max={float(np.nanmax(arr)):.6g}")

    print("\nNOTE: This confirms ONNX loading and synthetic inference only.")
    print("Image preprocessing and semantic embedding quality still require separate validation.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
