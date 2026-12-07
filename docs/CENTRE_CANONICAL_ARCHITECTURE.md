# The Centre: Canonical Realization, 100× Ambition, and Kernel-Native Architecture (`semarb-zstar-v5`)

> **Status:** Durable architectural ground truth for `foxtrot` (Owner of The Centre: `rust/dataset`, `rust/reading`, `rust/latent`, `model/`, plus `rust/desk` `dataset` CLI), recorded directly from 100% verbatim session correspondence, [`AGENTS.md`](../AGENTS.md), [`docs/NORTH_STAR_AND_REALITY.md`](NORTH_STAR_AND_REALITY.md), [`2026-12-07-lcf-kernel-spec.md`](local/audits/code-review/2026-12-07-lcf-kernel-spec.md), and [`lean/S1/`](../lean/S1/) / [`lean/SemArb/`](../lean/SemArb/).
>
> **Core Directive:** Zero backward compatibility with legacy `ExactRat`, duplicate `ClockDomain`/`TimePrecision`, stringly-typed `SubjectId`, pre-kernel `AssertionContent`, `v1`/`v2`/`v3`/`v4` bundles, pure-gauge softmax key biases, $O(N)$ dense scans, or cosine-similarity proxies. Remove every constraining presupposition at the root and realize the thing itself.

---

## 1. Overarching Ambition & Global Meta-Philosophy

### The 100× Unreasonable Ambition
SemArb compounds one reconciled real bankroll **at least 100×, repeatably, across all markets**: every legally reachable contract, venue, asset class, and authoritative primary source, including the ones that list tomorrow. The sole score is reconciled after-fee realized cash growth across the whole bankroll, including incomplete-trade losses, deduplicated executable depth, and capital recovery time.

Markets price contingent claims one at a time on their surface. SemArb represents meaning, liquidity, funding, catastrophic-tail mechanics, multi-leg incidence, and dynamics in one coupled canonical latent state $Z^*$ and trades the difference between what meaning implies and what markets charge—from minute one of every new listing, combo, amendment, or breaking primary source.

### One Meta-Law Across Every Layer: Canonical Realization
Every layer—Lean 4.36 proofs, `#![no_std]` `exact`, `#![forbid(unsafe_code)]` Rust Centre crates, Apple Silicon Metal GPU MLX weights, ontology, capture, and engineering posture—realizes one mathematical object: the **terminal behavioral quotient**
$$Z^* = \mathcal{W} / {\sim_{\mathcal{Q},\mathcal{T}}}$$
machine-verified in [`lean/S1/CanonicalRealization.lean`](../lean/S1/CanonicalRealization.lean), [`lean/S1/EffectMECE.lean`](../lean/S1/EffectMECE.lean), and [`lean/S1/WorldConservativity.lean`](../lean/S1/WorldConservativity.lean):

1. **Full sufficiency, zero gauge:** Retain every distinction that changes an admissible funded decision or cash outcome along any continuation, and collapse everything else—including opaque name bijections, `$`/`¢`/`10^{-6}` unit rescalings (Gate §6.4), physical tape ordinals, barred-record existence, source admission ordering, bridged clock offsets, and dead softmax key-bias gauge.
2. **Functorial equivariance:** Advancing the state under every transition of the world agrees with re-encoding the updated world (`assimilate(step) == step(assimilate)`).
3. **Orthogonal factorization:** Separate independent mechanisms onto orthogonal coordinates (`ownPart_finest`, `logs_are_finest` in `Selection.lean`)—matching all 7 `exact::history::Written` mechanisms exhaustively with zero wildcards and zero lossy many-to-one adapters.
4. **Positive MECE, zero arbitrary thresholds, zero catch-alls:** Every judgment asserts strictly what evidence positively establishes so it survives world extensions. Absent fields assert nothing (`Opt<bool>` `preliminary`, `resulting_balance: Opt<Q>`). `dataset` never forges `AssertionForce` or premature finality; force and `usable_from_cut` enter strictly via `ViewAttribution`, and `Fold` tracks `revises: Opt<Scoped>` chains explicitly. **Zero arbitrary thresholds, zero magic constants, zero surface-string proxies, zero `as` casts, zero `unwrap_or*`, zero saturating arithmetic.**
5. **LCF structural sealing everywhere (Option 1 — Strictest LCF, zero edits to `rust/exact`):** Authority, transforms, permitted assertions, pre-determination live forecasts, exact answers, enclosures, framing conservativity, and provenance atoms are **type-impossible to forge**.
6. **Honest evidence grades:** Always state separately what is proved in Lean, what is verified in Rust/Python tests, what is measured on real data, what is simulated, and what remains open (`$0` realized strategy cash attained so far; live orders and spend-incurring API calls stay strictly off until Owen authorizes).

---

## 2. Presuppositions Permanently Retired (`semarb-zstar-v5`, 109 Gauge-Free Tensors)

| Retired Precedent (`v1`–`v4`) | Why It Constrained 100× Ambition | Kernel-Native Canonical Replacement (`semarb-zstar-v5`, 109 Tensors) |
|---|---|---|
| **Duplicate `ExactRat` (`i128/u128`), `TimePrecision`, `SubjectId`, & 14 legacy `AssertionContent` variants** | Duplicated kernel arithmetic with an `i128` overflow cliff, could not express native 5Hz (`200ms`) precision, broke Gate §6.4 name/unit equivariance, and collapsed `Rail`/`InterestStep`/`Refusal`/`Halt`/`Bust`/`Liquidate`/`Amend`/`Terminate`/`Entitlement` many-to-one. | **Deleted completely** (`rust/dataset/src/rat.rs` purged). Arbitrary-precision Lean-proved `exact::num::{Q, PosQ, Int, Mag, PosMag}`, `exact::instant::{Precision, UtcInstant}`, opaque `EntityKey`/`OpaqueScopedKey`, unmodified `AssertionPayload::World(Box<exact::history::Occurrence>)` + `ProtocolObservation` + `DeskReaderRecord`, arbitrary-precision `S1RPLY02`, explicit `ViewAttribution` + `revises` chains, and one single named neural float boundary (`exact_q_to_f32`). |
| **Coarse `v4` 6-encoder grouping & legacy `gain=0.02` `read.prob.w`** | Could not represent RFQ `InterestStep` streams, `ExerciseEntry` catastrophic-tail mechanics, `RailEntry`, `AccountEntitlement`, or `AgreementSpec.legs`; `gain=0.02` attenuated `read.prob` backprop into `src.*`/`init.leg_*` by 50×. | **8 mechanism-orthogonal lossless typed encoders (`-> R^{d_z}`)** matching `&exact::history::Written` exhaustively (zero wildcards!): `enc.venue_book` (7), `enc.venue_flow` (8), `enc.power` (16), `enc.publisher` (10 via exact `unit.quantity(&value)` + 5-dim renaming-invariant `Shape`), `enc.keeper_rail` (16), `enc.corpus_parties` (8), `enc.exact_core` (5), `enc.prov` (10 FiLM); standard Xavier init on `read.prob.w`. |
| **Pure-gauge softmax key biases (`src.wk.b`, `xent.wk.b`, `read.sem.wk.b`) & unbounded `read.sem` label keys** | Additive key bias before softmax cancels identically ($\operatorname{softmax}_i(q^\top(k_i+b_k)) \equiv \operatorname{softmax}_i(q^\top k_i)$); unbounded `read.sem` keys exploded unobserved-class norms (`28.4×`). | **109 strictly identifiable canonical tensors** (`112 → 109`, `linear_no_bias`, **`109/109` live non-zero analytical gradients**!) and **unit-hypersphere candidate label keys** ($\hat{k} = k / \sqrt{\|k\|^2 + \varepsilon}$ in `read.sem`, lifting unseen OOS 3-class accuracy to `100%`). |
| **Additive `[z_leg, sign]` leg concatenation** | On any balanced long-short combo (`+1*A - 1*B`, verticals, calendars, cross-venue arbs), additive sign sums to zero to first order, hiding spread direction. | **Signed algebraic leg incidence (`init.leg_proj`, `init.leg_q`, `init.w1`):** passes `[sign * log2(1 + ratio) * z_leg, sign, log1p(ratio)]` into `init.leg_proj`, giving exact first-order antisymmetry (`+A - B` vs `-A + B`), leg-order permutation invariance, and zero-print minute-one combo pricing (`0.999 / 0.003` OOS!). |
| **In-RAM uncompressed JSONL training & no `desk dataset` CLI** | Uncompressed multi-million-frame exports exhaust disk/RAM (`data/slice/tape/`, `data/records/`). | Framed streaming **`.jsonl.zst`** (`ZstdBatchWriter` + `zstandard` stream reader, `> 4×–11×` compression), bounded-memory **`iter_timeline_windows` / `train_epoch_streaming` / `rollout_universe_streaming`**, and **`desk dataset export-permitted`** & **`desk dataset verify-bundle`** (`rust/desk/src/dataset_commands.rs`). |

**All proven `v4` mathematical breakthroughs remain 100% intact:** $O(M \cdot d_z)$ exact `i128` ($2^{30}$) learned-sharpness `InducedUniverseBank` ($B = 16\ln 2$, `4.29B : 1` selectivity, zero-drift `float64`/additive Python carry, `N = 10,000` non-dilution `> 90%`), exact $O(N \cdot M)$ Chapman-Kolmogorov 2-hop learned-attention `discover` (zero cosine proxy), `mx.compile`-fused Metal GPU step + batched GPU ingress across all 8 encoders, strictly proper nonnegative Laplace/Gaussian CRPS + exact unit Inverse-Gamma(1, 1) MAP weighting, `log1p` capital velocity, GROW Radon-Nikodym `escrow_e_value`, observation-verified `LikelihoodKlBallCertificate` + exact Pinsker TV radius on `exact::num::Q`, and pure I/O-free DBSP `CorpusClosureBridge`.

---

## 3. Footprint & Next Horizon

### Owned by `foxtrot` (`centre/reading-and-latent`, cleanly rebased onto `origin/main @ 7de7130`)
- `rust/dataset/` — Kernel-native causal `Fold` (`exact::num::Q`, `exact::instant::Precision`, opaque `EntityKey`, unmodified `exact::history::Occurrence`, `ViewAttribution`, explicit `revises` tracking, streaming `ZstdBatchWriter`, 3-claim scoring + KL/Pinsker + KR trajectory transport).
- `rust/reading/` — 100% I/O-free rulebook & provenance engine on `exact::num::Q`, opaque `EntityKey`, `S1RPLY02`, `Dataset`-sealed `FramingConservativity` & `ProvenanceAtom`, cyclic DBSP closure, and constructive tail bounds.
- `rust/latent/` — Pure `#![forbid(unsafe_code)]`, zero-`as` runtime $Z^*$ engine for 109-tensor `semarb-zstar-v5`: exhaustive 8-mechanism encoders, Gate §6.4 renaming/unit equivariance, signed algebraic leg incidence, unit-hypersphere `read.sem`, `InducedUniverseBank`, Chapman-Kolmogorov `discover`, FiLM CEGIS `RecurrentReasoner`, `CorpusClosureBridge`, and Gate Step 10.
- `model/` — Apple Silicon Metal GPU (`mlx`) streaming `.jsonl.zst` co-trainer, `mx.compile`-fused step kernel, `< 1e-4` Rust parity exporter (`model/artifacts/first_real_bundle/`), and 8 behavioral/counterfactual/Gate-§6.4/tail/leg-incidence/streaming tests.
- `rust/desk/src/dataset_commands.rs` (+ `main.rs`, `lib.rs`, `tests/dataset_cli.rs`) — `desk dataset export-permitted` & `desk dataset verify-bundle`.

### Next Horizon (Wave 3 Assembly — Waits on `delta` + `juliett` + Owen Spend Authorization)
- Snap `delta`'s `#![no_std]` `exact::establish` + `exact::view` evaluator straight into `export_permitted_with_evaluator` (~15 lines, zero schema change) and train `semarb-zstar-v5` over real multi-venue `.tape` streams (`data/live_tape/`, `data/records/`).
- Enable stateless workers executing `rust/reading`'s `RecordedModelRequest`s against `bison-1` / Gemma 4 31B into taped `S1RPLY02` `SystemOneReply`s feeding `enc.corpus_parties` + `CorpusClosureBridge` (strictly when Owen authorizes spend).

---

## 4. Non-Negotiable Operational & Safety Invariants
- `#![forbid(unsafe_code)]`, zero `as` casts, zero `unwrap_or*`, zero saturating arithmetic, zero wildcard enum arms on `exact::history::Written` / internal enums, zero edits to `rust/exact/` (Option 1 — Strictest LCF).
- Build/test with `CARGO_INCREMENTAL=0 --release --locked --offline` using an isolated ephemeral `CARGO_TARGET_DIR` cleaned on exit; clippy with `--no-deps -D warnings`; `cargo fmt` strictly on touched crates only (never `cargo fmt --all`).
- Never open `semarb/live/record_tape.py`; never log/commit `BASETEN_API_KEY`; never edit `docs/NORTH_STAR_AND_REALITY.md` on this branch; live orders, transfers, and spend-incurring API calls stay strictly off without Owen's explicit current-turn authorization (`$0` attained realized cash).
