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
- A regularized 512D logistic preference head is trained on MobileCLIP embeddings
  using manual ratings and imported Liked/Disliked folder labels. Imported labels
  receive a lower training weight (0.65) than direct manual feedback.
- The visual head waits for at least 12 positive and 12 negative labeled photos,
  and requires a grouped held-out fold with both classes before activation.
- Visual indexing is deliberately scoped to paths already present in the ratings
  table (imported folders and manually rated photos). It no longer sweeps the
  full 22k-photo source folder by default.
- The browser panel includes a minimum predicted-score filter (7/10, 8/10,
  9/10, or 10/10) for the Best Photos mode.
- Opening the panel no longer automatically launches a full-gallery score pass.
- It reports held-out accuracy, balanced accuracy, and pairwise ranking accuracy;
  if a valid split cannot be formed, the visual head stays disabled.
- Fixed score-cache invalidation when the visual preference profile changes.
- Fixed repeated CLIP blending: a cached final score is no longer blended again
  every time the panel or report requests it.
- Added regression tests that use temporary SQLite data and synthetic vectors;
  they never open or scan the user's photo collection.

## Important limits

MobileCLIP-S2 is an image encoder, not a beauty detector and not a trained
personal preference model by itself. Curator's manual ratings are the labels for
the visual preference head. That head is a small regularized linear classifier,
not a fine-tuned encoder. The existing Ridge/MLP/kNN model remains part of the
ensemble. Its validation metrics are separate from the visual head's metrics.

The current preprocessing matches the published Xenova MobileCLIP-S2
processor settings: RGB, resize shortest edge to 256, center crop 256x256,
rescale to [0,1], no mean/std normalization. This is documented by the model
repository's preprocessor configuration:
https://huggingface.co/Xenova/mobileclip_s2/blob/main/preprocessor_config.json

The previous on-device test verified that the model loads and returns finite
512D embeddings on synthetic input. It did not measure ranking quality on
real photos. The regression tests here use synthetic vectors and do not certify
real-photo ranking quality. The app's visual-head metrics are computed on a
grouped held-out subset of manual labels, but real-world quality still depends
on having enough varied, representative ratings. Metrics are not an IQ score
or a beauty score.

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
4. Import the user's **Liked** folder as positive labels and **Disliked** (or
   **Unpleasure**) as negative labels using the panel's folder selector.
5. Use **Build visual index**. It processes only imported or manually rated
   paths, is resumable, and does not traverse the whole gallery.
6. Train and compare held-out ranking metrics. With only Liked photos, the
   visual preference head cannot learn a positive-vs-negative boundary; add a
   representative negative folder or manual dislikes before expecting personal
   visual ranking to activate. Do not treat predicted likes as
   confirmed labels; only manual ratings are ground truth.


## Dedicated positive-only liked search

The panel has a separate **Search by my Likes** mode. It takes the selected
folder as the only positive reference set and builds a MobileCLIP prototype
from those images plus any additional images explicitly liked in this mode.
It does not read the legacy ratings table, imported dislikes, or the legacy
Ridge/MLP/kNN model.

The mode ranks candidates from the existing photo index by cosine similarity
to the positive prototype. Previously cached candidate embeddings are scored
immediately; up to 300 new candidate images are encoded per batch. If a batch
contains no results above the selected threshold, the mode pauses and waits
for the user to request another batch instead of silently processing the
entire gallery. When the current batch's qualifying results have been reviewed,
the next batch can continue automatically.

A low rating or skip in this mode is only marked as seen; it is not saved as a
negative training label. A positive rating is added to the positive reference
set. The displayed value is a similarity-based retrieval score, not a
calibrated probability that the user will like the photo. This mode leaves the
legacy model and its historical ratings unchanged.


## Android folder and preview recovery

On panel startup, the app reuses an existing direct child folder named
`Liked` (case-insensitive) or creates `<source>/Liked`. It does the same
for `Disliked`. These are public folders in the gallery root so they can be
opened from Android's file manager. The normal gallery scan excludes both
label folders, so their contents are not treated as unlabelled candidates.
The panel folder picker includes these folders and preselects the Liked folder.

The panel image endpoint now reports decode failures to Termux and the browser
shows an explicit preview error instead of leaving a blank image area. It does
not alter or rewrite the original image file.
