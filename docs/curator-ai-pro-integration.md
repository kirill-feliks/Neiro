# Curator AI Pro — integration notes

## What changed in this branch

- Kept the original source-folder selection and the existing project paths intact.
- Added automatic discovery of the already-installed MobileCLIP-S2 model at
  `~/curator_models/mobileclip_s2/vision_model_int8.onnx`, while retaining
  `--vision-model` and the project's existing `home/models/vision_model.onnx`
  as higher-priority choices.
- Added SHA-256 verification for the exact INT8 model that was installed and
  smoke-tested on the Android device.
- Selects NNAPI, XNNPACK, and CPU providers in that order when available.
- Validates the ONNX input contract and 512-dimensional finite output.
- Added a panel action to build/resume the visual embedding index.
- The visual preference profile activates only after at least three manually
  rated likes and three manually rated dislikes have matching embeddings.
- Fixed score-cache invalidation when the visual preference profile changes.
- Fixed repeated CLIP blending: a cached final score is no longer blended again
  every time the panel or report requests it.
- Added regression tests that use temporary SQLite data and synthetic vectors;
  they never open or scan the user's photo collection.

## Important limits

MobileCLIP-S2 is an image encoder, not a beauty detector and not a trained
personal preference model by itself. Curator's personal ratings remain the
source of preference labels. The visual profile is a lightweight similarity
signal; the existing Ridge/MLP/kNN model remains part of the ensemble.

The current preprocessing matches the published Xenova MobileCLIP-S2
processor settings: RGB, resize shortest edge to 256, center crop 256x256,
rescale to [0,1], no mean/std normalization. This is documented by the model
repository's preprocessor configuration:
https://huggingface.co/Xenova/mobileclip_s2/blob/main/preprocessor_config.json

The previous on-device test verified that the model loads and returns finite
512D embeddings on synthetic input. It did not measure ranking quality on
real photos. The regression tests here also do not certify photo-ranking
quality. That requires a held-out set of the user's own manual ratings.

## Safe validation

Run from the repository folder:

```bash
python -m py_compile "curator_ai_pro_v4 (1).py"
python tools/test_curator_regressions.py
```

No photo scan, photo move, or photo deletion is performed by these tests.

## Android flow after validation

1. Run the app using its existing source path and database settings.
2. Run the normal scan only if new photos need indexing.
3. Rate a balanced set of photos manually (both likes and dislikes).
4. Use **Build visual index** in the local panel. It is resumable and reads only
   paths already indexed in the app database under the selected source.
5. Train and compare held-out ranking metrics. Do not treat predicted likes as
   confirmed labels; only manual ratings are ground truth.
