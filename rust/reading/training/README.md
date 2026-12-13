# System One Training Corpus & Open-Vocabulary Trainer

`reading::governance::Reader` is a trainable Burn module initialized from the verified
GLiNER2.5 checkpoint (`config.json`, `tokenizer.json`, `model.safetensors`). It is
never frozen during System One training.

## Universal Corpus (Schema 2)

The universal, self-expanding semantic corpus is generated natively in Rust by
`rust/reading/training/corpus/` (owned by `montuno`) from real public tapes and
content-addressed governing archives, with:

- lossless content-addressed `bodies.jsonl`,
- whole-address `occurrences.jsonl` (`body[start..end] == quote`),
- observed-equality `rendered_value_equals` kept strictly apart from semantic attachment,
- versioned canonical partition `choices.jsonl` carrying explicit calibrated abstention (`none`),
- strict causal cuts (`usable_from.seq < cut`), and
- `families.{sources, parents, construction}` metadata for zero-leakage prospective splits.

The legacy Python corpus-mining and panel-scraping scripts (`cohorts.py`, `replay.py`,
`revisions.py`, `universe.py`, `combination_evidence.py`, `combinations.py`,
`verify_combinations.py`) have been retired and deleted. The remaining static seed
JSONL tables (`authority.jsonl`, `formula.jsonl`, `indicators.jsonl`, etc.) remain
only while existing `combination`/`governing` tests transition onto trained
`reading::semantic::model::SemanticGraph` checkpoints, after which they will be
deleted completely.

## Training & Prospective Evaluation

`reading::semantic::{shard, graph, execution, model, train}` and `train_semantic` run
natively on CPU (`--device flex`) or CUDA GPU (`--features cuda --device cuda:0`):

```bash
cargo run --release --features cuda -p reading --bin train_semantic -- \
  train \
  --shard /data/corpus/operating_20261213T0105Z \
  --reader /data/checkpoint \
  --epochs 3 \
  --batch-choices 4 \
  --backbone-lr 0.00002 \
  --head-lr 0.0002 \
  --holdout-bps 2000 \
  --device cuda:0 \
  --checkpoint /data/system-one/run1.pack \
  --report /data/system-one/run1.json
```
