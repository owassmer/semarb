# Reader evidence and training boundaries

`reading::governance::Reader` is a Burn module. `Reader::load` initializes the
parameters from the published checkpoint. `Processor::raw_ids` has no task
prefix, padding or truncation; `Reader::states` returns token states on the
same device and autodiff graph. It consumes one window of 1 to `MAX_LEN` tokens.
The caller must retain every window, its source version and offsets. The encoder
is not the world model. A dense state is not an executable settlement relation.

The corpus supplies its own grounded propositions and their evidence. An absent
annotation supplies no negative label. Evidence that only distinguishes a set
of compatible readings does not select one of them. Repeated uses of an
observation or shared choice do not create additional independent outcomes.

For prospective evaluation, commit to population selection, exposure exclusions,
training cut, weights and scoring rule before publication. Record document bytes,
digests, first usable cuts and predictions as they arrive. Open outcomes only
after prediction, retaining corrections, missing observations and refusals.
Source fixtures used to check implementation invariants are not a benchmark.

## What existing callers consume

- `governing::Public` follows the source closure. `refresh_with` invalidates
  dependent projections on changed or withdrawn evidence. The numerical
  comparison cross-check uses only the local productions in
  `src/rules/ordinal.jsonl`. Each has a publisher object hash, a text-layer
  hash, a JSON path where applicable and half-open UTF-8 offsets given as
  `[start, quote]`. `cells` describes the inferred comparison below, at and
  above the threshold, not what a venue paid. `reference/verify_orders.py`
  reopens the original objects and checks the quoted bytes. These productions
  are not an encoder vocabulary or independent training or evaluation records.
- The combination, revision, governing and formula compilers consume their own
  attested terms, timing and alignment data. The combination evaluator uses
  `exact::circuit`, selected-side settlement fractions and shared leg identities.
  An outcome on one leg is not a separate draw for every parent. A printed
  payout does not establish legal applicability, delivery or usable cash.
- `formula::synthesis::Solutions` searches for grounded piecewise-affine
  programs consistent with complete joint trials. A missing award in a complete
  trial means inactivity; a zero award is active. An incomplete observation is
  not a trial. Candidates must replay the evidence exactly and respect the
  scope, asset and clocks of independent provisions. `rank_questions` asks
  where surviving programs disagree. A generated history is not an answer.
  Synthesis does not select a learned whole-program class or narrow hard support.
- `universe.py`, `revisions.py`, `cohorts.py` and `replay.py` are historical
  archive I/O for `zstar pretrain`, not the reader's training pipeline.

## Checks

From `rust/`:

```sh
cargo test --release --locked -p reading
cargo test --release --locked -p reading --no-default-features
cargo test --release --locked -p desk --test governing_graph --test reader_projection
python reading/reference/verify_orders.py ../data/xvenue/settle_full ../data/reading/evidence
```

`reference/drive.py` checks the tokenizer, hidden states, span and attachment
heads against the published implementation. The caller supplies a JSON array of
span labels for that parity check; the manifest records its order. These are
numerical correspondence checks only.

For a public combination archive, use new output paths and the original
publisher objects. The grader compares amount, issuer clock and archived
availability separately. The retrospective result is not prospective evidence.

```sh
python reading/training/combination_evidence.py "$RAW"
python reading/training/combinations.py "$RAW" "$PANEL"
cargo run --release --locked -p reading --no-default-features --example combination_replay -- "$PANEL/training.jsonl" "$PANEL" "$RESULT"
python reading/training/verify_combinations.py "$PANEL" "$RESULT" "$SCORE"
```
