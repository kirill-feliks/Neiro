# Neiro: first Android diagnostic run

This is a **read-only** check. It does not scan the full gallery, write to the
Curator database, or modify/move/delete photos.

From Termux, in the repository directory:

```bash
git fetch origin
git switch feature/curator-ai-autopilot
git pull --ff-only origin feature/curator-ai-autopilot
python -m py_compile "curator_ai_pro_v4 (1).py" tools/diagnose_neiro.py
python tools/diagnose_neiro.py \
  --source /storage/emulated/0/JuicyVault \
  --liked Liked \
  --db "$HOME/.curator/curator.db" \
  --model /storage/emulated/0/JuicyVault/models/vision_model.onnx \
  --report "$HOME/neiro-diagnostics.json"
```

Then share the contents of `$HOME/neiro-diagnostics.json` (or paste the
terminal output). The report includes paths, counts, dependency/runtime
details, and a short image-decode sample. It does not include image contents.

## What the result means

- `OK`: the checked component passed.
- `WARN`: a sampled image could not be decoded or a non-fatal issue occurred.
- `ERROR`: a required path, database check, or requested runtime check failed.

The ONNX Runtime Android platform warning is not itself proof of inference
failure. The diagnostic separately checks whether an ONNX session can be
created and reports its inputs/outputs.

Do not run a new full-gallery scan as part of this diagnostic.
