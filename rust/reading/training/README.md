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

## Reading, census and evaluation

The reader trains in the one step that trains everything (`ACCEPTANCE.md` E1): Z*'s joint step
takes System One's supervision beside its own. No trainer here updates weights.

System One's fold, `reading::semantic::live::SystemOne`, reads every listing from its declaration
and governing text as the tape delivers it, compiles each construction's programs from the
determinations the tape records, and states the relation in the credal hypergraph once per
receipt. `desk/examples/system_one_census` folds a whole recorded tape through it and holds every
joint factor to the tape's own determinations:

```bash
cargo run --release -p desk --example system_one_census -- /data/tapes/ashburn_20261211T203628Z
```

`system_one` reads a corpus shard: `census` (every construction's programs, every listing read,
every factor held to its claims' determinations; no model), `read` (the same with the reader's
weights), and `eval` (the reader's scores on the prospective window and held-out families):

```bash
cargo run --release -p reading --bin system_one -- census --shard /data/corpus/operating_20261213T0105Z
```
