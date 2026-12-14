# System One Training Corpus & Open-Vocabulary Trainer

`reading::governance::Reader` is a trainable Burn module initialized from the verified
GLiNER2.5 checkpoint (`config.json`, `tokenizer.json`, `model.safetensors`). It is
never frozen during System One training.

## The corpus

System One's corpus is the tapes themselves: every public declaration, determination,
finalization and served governing source a tape records, read through the one fold
(`intake::bus`) as its steps, live from capture's ring and, for archived tapes, from each
tape's ops store (`intake::ops`). Nothing is copied into a second format. Sibling alignment
over declared families, as a function of their members alone, is `reading::semantic::family`.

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

The reader trains in Z*'s one step and nowhere else (`ACCEPTANCE.md` E1). The fold teaches a
lesson at every settlement (`SystemOne::take_lessons`): `zstar-state` folds System One on each
transition and queues every lesson as a `Target::Reading`, which `Trainer::fit_joint` scores
through the world's own reader and compositional heads. Lessons settled after the training cut
are scored prospectively in the run's report (`lesson_nll`).
