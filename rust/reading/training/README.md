# System One Training Corpus & Open-Vocabulary Trainer

`reading::governance::Reader` is a trainable Burn module initialized from the verified
GLiNER2.5 checkpoint (`config.json`, `tokenizer.json`, `model.safetensors`). It is
never frozen during System One training.

## Universal Corpus (Schema 4)

The universal, self-expanding multi-tape semantic corpus is generated natively in Rust by
`rust/reading/training/corpus/` (owned by `montuno`) from real public tapes and
content-addressed governing archives, with:

- lossless content-addressed `bodies.jsonl` and served governing `documents.jsonl`,
- whole-address `occurrences.jsonl` (`body[start..end] == quote`),
- observed-equality `rendered_value_equals` kept strictly apart from semantic attachment,
- versioned canonical partition `choices.jsonl` carrying explicit calibrated abstention (`none`),
- determination `cases.jsonl` (with `supersedes` latest-causal resolution) and same-source
  declaration amendment `revisions.jsonl` keyed strictly by `(subject, stated_by)`,
- strict multi-tape causal cuts (`usable_from.cut_ns < cut_ns` over `manifest.tapes`), and
- `families.{sources, parents, construction}` metadata for zero-leakage prospective splits.

All legacy Python corpus-mining/panel-scraping scripts and all 11 static seed JSONL/JSON
tables (`authority.jsonl`, `formula.jsonl`, `indicators.jsonl`, `combination-*.jsonl`,
`comparables.json`, `contingencies.jsonl`, `extent.jsonl`, `observations.jsonl`,
`revisions.jsonl`) have been permanently retired and deleted.

## Training & Prospective Evaluation

`reading::semantic::{shard, graph, execution, intervention, model, train}` and `train_semantic`
run natively on CPU (`--device flex`) or CUDA GPU (`--features cuda --device cuda:0`):

```bash
cargo run --release --features cuda -p reading --bin train_semantic -- \
  train \
  --shard /data/corpus/operating_20261213T0105Z \
  --reader /data/checkpoint \
  --epochs 3 \
  --batch-choices 4 \
  --backbone-lr 0.00002 \
  --head-lr 0.0002 \
  --weight-decay 0.01 \
  --holdout-bps 2000 \
  --seed split-v1 \
  --device cuda:0 \
  --checkpoint /data/system-one/run1.pack \
  --report /data/system-one/run1.json
```
