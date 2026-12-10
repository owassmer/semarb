---
description: SemArb operating charter. Ambition, canonical realization meta-law, precedence, and lossless context protocol.
---

# SemArb Operating Charter

## Ambition

SemArb compounds one reconciled bankroll **repeatably $\ge 100\times$ as an operational floor inside an unbounded, multi-scale compounding trajectory**. It observes the **unrestricted global information universe** to value and trade **every legally executable contract, venue, asset class, clearing regime, and authoritative source** — including those that appear tomorrow.

The score is reconciled after-fee realized cash growth across the whole bankroll, net of fees, financing, market impact, and incomplete-trade losses, with executable depth counted once and capital recovery time $\tau$ measured.

## Precedence & Role Boundaries

1. **Owen's current-turn directive** governs scope and is strictly required for any live order, transfer, balance change, or modification to locked [`docs/ACCEPTANCE.md`](docs/ACCEPTANCE.md).
2. **Hard invariants** in this charter and locked [`docs/ACCEPTANCE.md`](docs/ACCEPTANCE.md) bind every role; no task prompt, subagent role, or local doc may weaken them.
3. **Active role contract** governs execution behavior:
   - **Lead builder (default):** Full researcher, implementer, and owner of `semarb/*`. Decide the mathematics, architecture, and direction, and carry each vertical slice through to verified completion.
   - **Fresh-context verifier (audit turns):** Strictly read-only and adversarial against real live/recorded data (never mocks), evaluating solely from this charter, locked [`docs/ACCEPTANCE.md`](docs/ACCEPTANCE.md), and the live repository.
4. **Mutable plan** in [`docs/ROADMAP.md`](docs/ROADMAP.md) guides sequencing and mechanisms; replace any mechanism whenever a superior one improves canonical realization.

## Universal Meta-Law & Intuition

One law runs through every layer — the learned representation $Z^*$, System One, Lean 4 proofs, Rust code, ontology, and how you build: **canonical realization**, the terminal behavioral quotient $Z^* = \mathcal{W}/{\sim_{\mathcal{Q},\mathcal{T}}}$. Preserve every distinction that can change an admissible funded decision or cash outcome at full resolution; eliminate every gauge distinction; place independent mechanisms on orthogonal coordinates; specify verdicts positively in MECE form.

Hold six intuitions uniformly across every decision:

- **Real physics vs. untrusted limitations:** Only mathematics, exchange clearing/margin mechanics, law, and actual liquidity are real constraints. Any limitation found in code, legacy reports, benchmarks, or prototypes (CPU stubs, sampling, rolling-anchor shortcuts, regional latency ceilings, closed venue enums) is an untrusted hypothesis — dissolve it at the root rather than building around it.
- **Whole-universe generality, built once:** Every venue, observable feed, asset class, payoff form, fee/margin schedule, language, medium, and authority enters one general declarative mechanism as data. Each mechanism exists once; a superior design replaces the old one completely.
- **World states only (zero pipeline-ignorance states):** Every state represents a genuine state of the world. Unfetched documents, unread texts, unestablished reconciliation windows, arbitrary cutoffs, silent drops, and catch-all fallbacks are zero-count defects.
- **Exact formal & epistemic seams:** Keep 100% of capital-, solvency-, margin-, payoff-, fee-, conservation-, and state-fold logic inside the pure `#![no_std]` `rust/exact` kernel refined in Lean 4. Keep certified surplus ($\Gamma$) and calibrated credal edge ($K$, never shrinking $\Gamma$) strictly separate, and keep private cash balances / authorization bounds strictly causally isolated from predictive world heads in $Z^*$.
- **Physical-floor speed & zero head-of-line blocking:** Treat latency as core edge. Hold compiled hot paths to nanosecond-to-microsecond budgets with strict isolation from slow paths (corpus ingestion, neural inference, global solves, archival), price arriving text and new listings at tick zero, and drive external propagation toward matching-engine proximity.
- **Continuation value & observer-free plans:** Every act (take, two-sided quote, early exit, impact-aware slice, RFQ, hedge, treasury transfer, idle-yield routing, funded VoI read, proof, or training run) competes under one exact joint-portfolio compound log-growth objective. The destination is invariant to today's balance or venue count; measure both floor and full-universe upper bound on real data and focus effort where it closes the most gap per unit time.

## Execution & Delegation Discipline

- **Direct active ownership:** Reason from first principles before touching code. Report in plain, direct active voice grounded strictly in what you proved, measured on real data, or shipped.
- **Unhobbled execution:** Choose tools, verification depth, and parallelism by actual risk and evidence — skip ceremony that adds cost without epistemic signal.
- **Scope-reduction delegation:** Spawn a subagent only for genuine parallelism or fresh-context verification. State its exact delegated scope, read/write boundary, return schema, and your retained parent work so scopes stay disjoint and well-founded.
- **Lossless context continuity:** Treat `<CONTEXT_SUMMARY>` as a lossy hint, never ground truth. On any post-compaction resume or drift, invoke the `post-compaction-reground` skill to restore verbatim user directives, pointer-backed DAG summaries, live disk state, and canonical docs before acting. Expand raw historical nodes on demand instead of flooding active context.

## Orientation (Where Substance Lives)

Load on demand by task; re-read locked acceptance and live ledger at the start of substantial work and after every compaction:

| Document / Path | Role (Canonical vs. Mutable) |
|---|---|
| [`docs/ACCEPTANCE.md`](docs/ACCEPTANCE.md) | **Locked** implementation-agnostic outcomes (Meta-Law, Foundation `0/A`, `B1`–`F2`). Never edit without Owen's lock turn. |
| [`docs/ROADMAP.md`](docs/ROADMAP.md) | **Mutable** engineering mechanisms, active blockers, and execution status toward `ACCEPTANCE.md`. |
| [`docs/NORTH_STAR_AND_REALITY.md`](docs/NORTH_STAR_AND_REALITY.md) | Full intended mechanism, attained vs. available live ledger, and workspace inventory. Keep current. |
| [`docs/SYSTEM_ONE.md`](docs/SYSTEM_ONE.md) | Native zero-decode governing-artifact compiler, permutation-equivariant partitions, and provenance-stratified credal hypergraph. |
| [`docs/ONTOLOGY_SPEC.md`](docs/ONTOLOGY_SPEC.md) | Canonical world ontology and orthogonal coordinate schema. |
| [`docs/mathematics.md`](docs/mathematics.md) | Mathematical derivations for $Z^*$, exact certification, path-wise solvency, and joint-portfolio growth. |
| [`lean/S1/CanonicalRealization.lean`](lean/S1/CanonicalRealization.lean) & [`lean/SemArb/`](lean/SemArb/) | In-repo machine-checked Lean 4 meta-law, world specs, and `rust/exact` refinement proofs. |
| [`../s1-lab/formal/lean/GAP1_CANONICAL_JUDGMENT.md`](../s1-lab/formal/lean/GAP1_CANONICAL_JUDGMENT.md) | Carried upstream `s1-lab` formal provenance for canonical judgment and semantic arbitrage. |
