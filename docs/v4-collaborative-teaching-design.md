# Curator AI Pro v4 — collaborative teaching design

## Goal
Turn Curator into a transparent, user-supervised photo preference learner. The user remains the source of truth for labels; model predictions are suggestions, never ground truth.

## Scope and safety
- The user explicitly selects one dedicated folder containing ordinary, non-sexual photos (for example landscapes, animals, objects, and ordinary family photos).
- Scan only files whose resolved paths remain inside that selected root. Do not traverse parent/sibling directories or follow symlinks outside the root.
- Do not automatically classify or learn from unrelated device folders.
- Do not infer sensitive traits or attempt to identify people.
- Never bulk-label an entire folder as liked/disliked without a clear, separate confirmation; prefer per-image review.

## User workflows
1. **Scan selected folder**: index supported image files, create thumbnails and embeddings, report skipped/corrupt files.
2. **Teacher review**: show one image at a time with predicted score (0–10), predicted class (like/neutral/dislike), confidence/uncertainty, and the user's own controls.
3. **Correct prediction**: actions agree, like, dislike, score 0..10, and skip. Store both the prediction snapshot and the user's final label with timestamps and model version.
4. **Predicted likes**: filter to likely likes, likely dislikes, uncertain images, and user-corrected images. A predicted like is not represented as a confirmed preference until the user approves it.
5. **Folder-scoped training**: train/evaluate only on labels from the selected safe root unless the user explicitly chooses another dedicated safe root.
6. **Undo and audit**: undo the last label change; keep an audit trail of prior and corrected labels.
7. **Model evaluation**: use a group-aware held-out split to prevent near-duplicate leakage. Report MAE for score prediction, precision/recall/F1 for like-vs-dislike, calibration/coverage, and baseline comparison. Never call a heuristic metric IQ.

## Model architecture
- Keep handcrafted quality/composition features as an optional baseline, not as a substitute for visual semantics.
- Add a validated MobileCLIP image encoder. Inspect ONNX input/output names, dimensions, dtypes, preprocessing, output normalization, and model hash before enabling it.
- Cache embeddings by content SHA-256 + encoder/preprocessing version.
- Train a lightweight personal head on top of embeddings (regularized logistic/ordinal or regression model); compare with the current ridge/MLP/kNN ensemble using held-out data.
- Combine outputs only when validation shows a measurable improvement. Surface uncertainty and allow abstention.
- Similar-image lookup uses normalized embeddings/cosine similarity; duplicate grouping remains separate from preference prediction.

## Data integrity and reliability
- Use content hashes for stable image identity; size/mtime may be used only as a fast cache hint.
- Version feature extraction, preprocessing, encoder weights, and model artifacts.
- Use SQLite transactions and a single-writer strategy or explicit locking for background jobs.
- Never overwrite the current good model until the candidate passes evaluation; retain rollback metadata.
- Add tests for path containment, symlink escape, duplicate files, corrupt images, empty folders, model input shape, cache invalidation, training leakage, and undo.

## Implementation sequence
1. Audit existing source and dependencies; establish tests and baseline.
2. Fix safe folder isolation, file identity, and SQLite concurrency.
3. Validate the exact ONNX model and create a reproducible embedding smoke test on synthetic/ordinary safe fixture images.
4. Add teacher UI, prediction history, corrections, undo, and predicted-like filters.
5. Add personal learning head, group-aware evaluation, uncertainty, and rollback.
6. Benchmark memory, throughput, and responsiveness on the target Android/Termux environment.

## Acceptance criteria
- No scan can escape the explicitly selected root.
- The UI always distinguishes model prediction from user-confirmed label.
- A correction is persisted and affects the next training run.
- Predicted-like filtering can be reviewed and corrected.
- Evaluation is performed on held-out groups and compared with a simple baseline.
- Vision mode cannot report ready unless the exact model passes input/output and embedding tests.
- Existing main remains unchanged until the feature branch is reviewed and tested.