# The Centre: Canonical Realization, 100× Ambition, and Target Architecture (`semarb-zstar-v4`)

> **Status:** Durable architectural ground truth for `foxtrot` (Owner of The Centre: `rust/dataset`, `rust/reading`, `rust/latent`, `model/`), recorded directly from 100% verbatim session correspondence, [`AGENTS.md`](../AGENTS.md), [`docs/NORTH_STAR_AND_REALITY.md`](NORTH_STAR_AND_REALITY.md), and [`lean/S1/`](../lean/S1/) / [`lean/SemArb/`](../lean/SemArb/).
>
> **Core Directive:** Zero backward compatibility with legacy `v1`/`v2`/`v3` feature tables, $O(N)$ dense scans, cosine-similarity proxies, or unscaled loss heuristics. Never treat the current architecture as precedent to preserve—remove the presupposition at the root and build the thing itself.

---

## 1. Overarching Ambition & Global Meta-Philosophy

### The 100× Unreasonable Ambition
SemArb compounds one reconciled real bankroll **at least 100×, repeatably, across all markets**: every legally reachable contract, venue, asset class, and authoritative primary source, including the ones that list tomorrow. The sole score is reconciled after-fee realized cash growth across the whole bankroll, including incomplete-trade losses, deduplicated executable depth, and capital recovery time.

Markets price contingent claims one at a time on their surface. SemArb represents meaning, liquidity, funding, and dynamics in one coupled canonical latent state $Z^*$ and trades the difference between what meaning implies and what markets charge—from minute one of every new listing, amendment, or breaking primary source.

### One Meta-Law Across Every Layer: Canonical Realization
Every layer—Lean proofs, `#![forbid(unsafe_code)]` Rust, Apple Silicon MLX weights, ontology, capture, and engineering posture—realizes one mathematical object: the **terminal behavioral quotient**
$$Z^* = \mathcal{W} / {\sim_{\mathcal{Q},\mathcal{T}}}$$
machine-verified in [`lean/S1/CanonicalRealization.lean`](../lean/S1/CanonicalRealization.lean), [`lean/S1/EffectMECE.lean`](../lean/S1/EffectMECE.lean), and [`lean/S1/WorldConservativity.lean`](../lean/S1/WorldConservativity.lean):

1. **Full sufficiency, zero gauge:** Retain every distinction that changes an admissible funded decision or cash outcome along any continuation, and collapse everything else (physical tape ordinals, barred-record existence, source admission ordering, bridged clock offsets).
2. **Functorial equivariance:** Advancing the state under every transition of the world agrees with re-encoding the updated world (`assimilate(step) == step(assimilate)`).
3. **Orthogonal factorization:** Separate independent mechanisms onto orthogonal coordinates (`ownPart_finest`, `logs_are_finest` in `Selection.lean`)—never overloading one channel or vector across unrelated semantics.
4. **Positive MECE, zero arbitrary thresholds, zero catch-alls:** Every judgment asserts strictly what evidence positively establishes so it survives world extensions. Absent fields assert nothing (`is_preliminary: Option<bool>`). Missing premises name concrete acquisition/decoding jobs. **Zero arbitrary thresholds, zero magic constants, zero hardcoded venue formulas, zero surface-string proxies, zero `as` casts, zero `unwrap_or*`, zero saturating arithmetic.**
5. **LCF structural sealing everywhere:** Authority, transforms, permitted assertions, pre-determination live forecasts, exact answers, enclosures, framing conservativity, and provenance atoms are **type-impossible to forge**—each has a single authenticated constructor bound to `Dataset` or deterministic recomputation.
6. **Remove the presupposition, zero backward compatibility:** When an earlier prototype (`v1`/`v2` `d_obs = 32` feature tables, binary-only `last_price_hint`, passive one-way SSM updates, fixed-count stubs) constrains the mathematics, delete it completely and replace it with the canonical mechanism.
7. **Honest evidence grades:** Always state separately what is proved in Lean, what is verified in Rust/Python tests, what is measured on real data, what is simulated, and what remains open (`$0` realized strategy cash attained so far; live `$20` dispatch remains off until authorized).

---

## 2. Presuppositions Permanently Retired (Zero Backward Compatibility)

| Retired Precedent (`v1`/`v2`/`v3`) | Why It Arbitrarily Constrained 100× Ambition | Canonical Replacement (`semarb-zstar-v4`, 99 Tensors) |
|---|---|---|
| **Fixed 32-float overloaded feature table (`d_obs = 32`) & level-only price encoding** | Collided 21 event families onto shared slots, dropped behind-touch L2 ladders and decoded `S1RPLY01` grids, and buried basis-point shocks (`$90,000 → $90,135`) inside `asinh(90000)`. | **Six orthogonal lossless typed ingress encoders** (`enc.book` `[d_z, 6]`, `enc.s1`, `enc.cash`, `enc.exec`, `enc.ref` `[d_z, 10]`, `enc.prov`) with scale-invariant signed price innovation (`asinh(price - anchor)`) and relative return channels (`asinh(dv / |prev|)`) preserving micro-shocks across `$0.50` to `$90,000+`. |
| **Passive SSM updates, $O(N)$ dense cross-entity scans & cosine-similarity `discover`** | Dense $O(N)$ attention stalls at `180,000+` live markets and $O(N^2)$ `discover` hits 32 billion pairs; cosine similarity is an unlearned proxy; fixed `sqrt(d_h)` QK-norm dilutes as $1/(1+N/16.9)$ at scale. | **$O(M \cdot d_z)$ constant-time exact `i128` (`2^30`) Induced Universe Memory (`InducedUniverseBank`, `xent.induce`, `xent.ind_wk`, `xent.ind_wv`)** with learned per-slot/per-head sharpness (`B = 16 ln 2` symmetric dyadic half-mantissa bound → `4.29B : 1` dynamic selectivity), exact self-exclusion & `SourceWithdrawal`, live bidirectional `xent` at step & read time, and **exact $O(N \cdot M)$ Chapman-Kolmogorov 2-hop learned-attention `discover`** ($A(q \to e) = \sum_m \beta_m(q)\alpha_{m \to e}$, zero cosine proxy). |
| **Binary-only `last_price_hint`, stubbed readouts & unscaled raw `$/hr` velocity** | Dropped continuous prices, hashed multi-class labels, cloned single scalars for multi-leg vectors, returned epoch `0` on `"latent"`, and produced `~31,000` raw `$/hr` squared-error explosions on short-duration fills. | **Whole polymorphic readouts over contextualized $\tilde{z}_s(t)$:** continuous `last_quoted_mid` in $\mathbb{R}$, open-vocabulary semantic bilinear scoring (`read.sem`), learned positive time horizon (`read.time`), FiLM permutation-equivariant `RecurrentReasoner` (`reas.film`, `reas.prop`) supervised on constitutive **`AssertionContent::ExactCoreVerdict`** counterexamples and multi-leg `outcome_cash_vec`, `log1p`-scaled positive capital velocity (`exp_m1(softplus(val.cont[1]))`), and attention-pooled multi-subject `move_value`. |
| **Serial Python ingress, Kendall-Gal `s_k → −∞` singularities, negative NLL shutoffs & hardcoded `null` statistical certificates** | Single-event Python loops stall on million-frame tapes; Kendall-Gal diverges on zero/masked/algebraic-invariant tasks; unbounded negative Laplace/Gaussian NLLs break nonnegative weighting; `escrow_e_value`/`kl_certificate` were left `None`. | **Batched Metal GPU windowed ingress** (`_precompute_window_ingress`, `< 1e-5` parity) + streaming T-BPTT; strictly nonnegative proper **Laplace CRPS (`read.cash`)** and **Gaussian CRPS (`dyn.*`)** under **exact unit Inverse-Gamma(1,1) Bayesian MAP `TaskUncertaintyWeights`** (`0.5 * exp(-s_k) * (L_k + 1) + 0.5 * s_k - 0.5`); unique **GROW-optimal Radon-Nikodym `escrow_e_value`** + observation-verified **`LikelihoodKlBallCertificate`** checked inside Rust `WeightBundle::load_and_verify` (honestly `None` on heterogeneous cohorts). |
| **Disconnected `reading` closure & unsealed `ProvenanceAtom` / `1e-6` temporal floor** | Rulebook amendments and `SourceWithdrawal`s did not propagate through DBSP closure straight into `LatentState` invalidation sets; caller-supplied `ProvenanceAtom::new` bypassed `Dataset`. | Pure I/O-free **`CorpusClosureBridge`** (`rust/latent/src/bridge.rs`) linking `reading::closure::DbspClosureIndex`, `OmittedInfluenceCertificate`, and taped `SystemOneReply` directly to `LatentEngine`/`LatentState`; **`Dataset`-sealed `ProvenanceAtom::verified_on`**; exact nanosecond `ExactRat` `instant_behavioral_distance`. |

---

## 3. Active Centre Initiatives (Disjoint Footprint, Zero Wait on Teammates)

### Footprint Owned Exclusively by `foxtrot`
- `rust/dataset/` — One causal fold, multi-hop bridged clocks, LCF-sealed assertions & constitutive logs, zero-threshold cut populations, 3-claim scoring & Kantorovich-Rubinstein trajectory transport, and canonical lossless JSONL exporter.
- `rust/reading/` — 100% I/O-free rulebook & provenance engine: unbounded lossless UTF-8 block spans, cyclic DBSP pull/push closure, pure `RecordedModelRequest` data + taped `SystemOneReply` decoding, `Dataset`-sealed `FramingConservativity` and `ProvenanceAtom`, constructive atom-union tail bounds.
- `rust/latent/` — Pure `#![forbid(unsafe_code)]`, zero-`as` runtime $Z^*$ engine realizing all 6 pillars of `Realization/Latent.lean`, canonical 99-tensor `WeightBundle` (`semarb-zstar-v4`), signed-innovation orthogonal typed ingress encoders, $O(M \cdot d_z)$ exact `i128` learned-sharpness `InducedUniverseBank`, exact $O(N \cdot M)$ Chapman-Kolmogorov 2-hop learned-attention `discover`, whole polymorphic readouts (`log1p` capital velocity), permutation-equivariant FiLM CEGIS `RecurrentReasoner`, attention-pooled multi-subject `move_value`, pure I/O-free DBSP `CorpusClosureBridge`, exact rational `state_distance_with_bridges`, and engine-executed Gate Step 10.
- `model/` — Apple Silicon Metal GPU (`mlx`) batched co-trainer & exact rational calibration suite consuming strictly Rust `PermittedTransitionBatch` JSONL: lossless variable-length BGE Metal Flash-SDPA (scaling to `bison-1` / Gemma 4 31B cached blocks via `d_sem`), batched windowed GPU ingress (`< 1e-5` parity), streaming T-BPTT, strictly proper nonnegative CRPS + unit Inverse-Gamma(1, 1) MAP multi-task weighting, taped `ExactCoreVerdict` & multi-leg `outcome_cash_vec` supervision, exact GROW `escrow_e_value` + observation-verified `LikelihoodKlBallCertificate`, real behavioral & counterfactual causal ablation tests, and verified `WeightBundle` export.
- Thin compatibility updates only where `rust/desk` consumes `dataset`/`latent` APIs (zero collision with `delta`'s `#![no_std]` kernel or `juliett`'s capture workers).

### Next Horizon After Wave 3 Integration (Requires `delta` + `juliett` + Owen Live Spend Authorization)
- Plug `delta`'s `#![no_std]` `exact` `Establishes` evaluator into `dataset::Fold` and run `desk dataset export-permitted` over the full multi-venue `data/records/` + 4-venue `desk record` capture (Kalshi, PMUS, Coinbase Spot/CDE, IBKR ForecastEx/CME/OPRA/rates + external primary sources) to train the first real multi-venue `semarb-zstar-v4` bundle.
- Activate stateless protocol workers executing `rust/reading`'s `RecordedModelRequest`s against `bison-1` / Gemma 4 31B into taped `SystemOneReply` assertions feeding `enc.s1`, `S_t`, and `CorpusClosureBridge`, and record live pre-determination `RecordedForecastIssuance`s on tape to earn verified `TrajectoryLawTransportCertificate`s before live capital deployment.

---

## 4. Non-Negotiable Operational & Safety Invariants
- `#![forbid(unsafe_code)]`, zero `as` casts, zero `unwrap_or*`, zero saturating arithmetic, zero wildcard `_ =>` arms on internal enums across all Centre Rust crates.
- Always build/test with `CARGO_INCREMENTAL=0 PATH="$HOME/.cargo/bin:$PATH" CARGO_TARGET_DIR=/Users/owenwassmer/dev/semarb/rust/target` and `--release` (monitoring `/` free disk above the `600 MB` recorder floor); never run `cargo fmt --all` (format only edited crates/files).
- Never open `semarb/live/record_tape.py`; never log or commit `BASETEN_API_KEY`; live orders, transfers, spend-incurring API calls, and balance changes stay strictly off without Owen's explicit current-turn authorization.
