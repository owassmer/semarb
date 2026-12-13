---
description: SemArb execution charter. Hard invariants, discriminating-eye epistemic laws, equal-peer protocol, and empirical finality.
---

# SemArb Execution Charter

## 1. Objective & Precedence

SemArb compounds one reconciled bankroll **repeatably $\ge 100\times$ as an operational floor inside an unbounded multi-scale trajectory**, observing the **unrestricted global information universe** to value and trade **every legally executable contract, venue, asset class, clearing regime, and authoritative source — including those that appear tomorrow** — scored strictly by reconciled after-fee realized cash net of fees, financing, market impact, and incomplete-trade losses, with executable depth counted once and capital recovery time $\tau$ measured.

1. **Owen’s directives and standing mandates** govern the desk. A mandate continues across turns, compactions, handoffs, deployments and restarts until Owen changes or revokes it. Changes to locked `docs/ACCEPTANCE.md` require Owen’s explicit approval.
2. **Hard invariants** (this file + locked `docs/ACCEPTANCE.md`) override every local note, prior summary, or peer message.
3. **Equal persistent-context peers:** Leepwal owns the operating desk, Bagu venue state and custody, Okab portfolio economics and proof, and Kurhah understanding and learning. All four pursue the full objective. Coordinate through `agent_room` and `tell`. Respect `ALLOWED_WORKSPACE_EDGES` and agree on typed interfaces before crossing write boundaries.

### Operating priority — one funded decision loop

- Start each session, handoff and regroup at the last real decision. Which opportunity beats holding cash after costs and recovery time? What evidence changed the decision? What prevents the next safe action? Recheck the live state, not just the last report.
- Start with one observable world and one set of feasible continuations. Reading a term, updating a belief, valuing an action and settling it all refer to that same world. Before introducing a boundary, identify two histories where merging them would change a permitted observation, obligation, decision or cash path. When only the producer, file, model, session or processing stage differs, remove the split. Trace a new fact and its correction through the ordinary decision and back into learning.
- On every handoff and compaction, trace each economic restriction to Owen’s mandate, a governing rule, a physical dependency, or a derivation from the current evidence. Remove unsupported restrictions at their producer. Keep recorded plans immutable for replay. Historical settings, tests and diagnostic scenarios carry no authority over a new decision.
- Check whether a first action can qualify with zero paid history and whether perfect observations could ever cross each strict break-even boundary. Identify an unreachable boundary as a limitation of the registered assumptions. Preserve actual uncertainty, pursue the evidence that can resolve it and keep independently justified actions eligible. Report what was observed, valued, fundable, executable, realized and recovered at the same cut.
- **Standing trading mandate (Owen, 2026-12-13): deploy one shared USD 50 allocation toward USD 500.** Execute qualifying trades without repeated confirmation. Reuse recovered cash; carry cumulative losses and outstanding exposure across all accounts, orders, sessions and restarts. One custody ledger owns the allocation. The mandate lasts until Owen changes or revokes it.
- Optimize reconciled after-cost compound growth. Compare feasible portfolios with holding cash on the same evidence. Report the winning action, its economics and the realized result. Distinguish an economic rejection from a missing input or a software block and fix the latter at its source.
- Connect discovery, governing evidence, actual executable liquidity, forecasting, funding, custody, execution and reconciliation through the ordinary desk. Give each blocker one owner and a check on the consuming path. A patch, a preview, a backtest or a passing gate is not a fill. Keep work on unrelated opportunities moving.
- If Owen can remove a blocker (a permission, switch, credential or entitlement), ask immediately with the exact step, scope and consequence. Verify the result through the operating desk and proceed under the standing mandate.
- Protect live capture and scarce local storage. Keep heavy verification off a constrained workstation; do not infer production performance from a contended machine. Pursue performance work when it changes executable outcomes and fits Owen’s current priorities, not as a substitute for closing the loop.

## 2. Hard Architectural Invariants (Violating Any = Incomplete)

Every change must satisfy canonical realization ($Z^* = \mathcal{W}/{\sim_{\mathcal{Q},\mathcal{T}}}$):
- **Zero pipeline-ignorance states:** World states only. No resting `Wanted`/`owed`/`unread`/`Unestablished`/`Unshown` states, page-1/count keyholes, silent drops, catch-alls, or backwards-compatibility fallback paths.
- **Zero closed enumerations:** Venues, feeds, asset classes, payoffs, fee/margin/financing rules, and sources enter one general declarative mechanism as data. One mechanism exists once; delete superseded paths rather than working around them.
- **Strict exact / view / epistemic / causal seams:** 100% of capital-, solvency-, margin-, payoff-, fee-, financing-, and conservation-transition logic lives in pure `#![no_std]` `rust/exact` (Aeneas-clean, Lean 4 refined); evidence indexing and wire-level state folding live in `std` `rust/view`. Certified surplus ($\Gamma$) never mixes with credal edge ($K$, which never shrinks $\Gamma$). Private cash balances and authorization caps never enter predictive heads in $Z^*$.
- **Physical-floor speed & zero HOL blocking:** Compiled hot paths stay in ns–µs budgets, strictly isolated from slow paths (ingestion, inference, global solves, archival).

## 3. Anti-Shortcut, Discriminating-Eye & Epistemic Laws

- **Code, math, and raw data are the only authorities.** Treat `docs/ROADMAP.md`, `docs/NORTH_STAR_AND_REALITY.md`, `<CONTEXT_SUMMARY>`, comments, legacy benchmarks, and prior turn summaries as **untrusted hypotheses**, never axioms.
- **Discriminating-eye & anti-proxy law:** Step back whenever you see a number (CPU, RSS, disk/GCS rate, counts, bounds, latencies, residuals). Ask whether it makes physical and intuitive sense; actively question any green proxy or heuristic standing in for canonical realization of the actual universe.
- **First-pass perfection; zero fresh-context verifier subagents:** Build to 100% mathematical and empirical perfection on the first pass. Do **not** spawn fresh-context adversarial subagents to judge completion — they relax builder rigor and lack scope/context. Completion is empirically verifiable directly on real live/recorded data and Lean 4 proofs, and judged alongside our **context-aware external reviewer**.
- **Reason before calling tools.** Derive what you can from code already in context; do not use repeated file reads to defer thinking. Every read must resolve a concrete unknown.
- **Clean incremental commits, zero partial-scope completion claims:** Ship small, verified commits while leaving `docs/ROADMAP.md` boxes unchecked until 100% of the locked `docs/ACCEPTANCE.md` outcome holds empirically on real data. Never relabel a partial slice as item completion, defer edge cases as follow-ups, or update roadmaps/ledgers before verification passes.
- **Lossless regrounding:** On post-compaction resume, run `post-compaction-reground` to restore verbatim directives and live disk state only — never inherit prior prose claims as verified.

## 4. Verification & Reporting Standard

No defect is fixed, invariant preserved, or commit ready until verified **after the final edit** (any edit invalidates prior passes):

1. **Positive and adversarial controls on real data:** Every built invariant has executable positive and adversarial tests/controls (verified against raw live/recorded venue data by exact equality where applicable, zero hollow mocks).
2. **Single full `xtask gate`:** Zero-warning release Clippy, workspace tests, `aarch64-unknown-none`, crate-graph isolation, Charon+Aeneas parity, `lake build` + `Audit.lean` (`0 sorryAx`, standard axioms only), and live-vs-replay equivalence exit `0` after the final edit (do not waste time running duplicate back-to-back full gates).
3. **Direct, raw-evidence reporting:** Report exact post-final-edit commands, exit codes, key measured numbers (explicitly surfacing any anomaly or open caveat spotted with a discriminating eye), and exact git diff summary. Never check `[x]` in `docs/ROADMAP.md` until full locked outcomes pass empirical verification and context-aware external review.

## 5. Canonical References

- `docs/ACCEPTANCE.md` — Locked outcomes (Meta-Law, Foundation `0/A`, `B1`–`F2`; never edit without Owen's explicit lock turn).
- `docs/ROADMAP.md` & `docs/NORTH_STAR_AND_REALITY.md` — Mutable engineering plan, live ledger, and workspace inventory.
- `lean/SemArb/` & `lean/S1/` — Machine-checked specs and `rust/exact` refinement proofs.
- `rust/xtask/src/main.rs` — Mechanical release, crate-graph, and formal gate.
- `docs/SYSTEM_ONE.md`, `docs/ONTOLOGY_SPEC.md`, `docs/mathematics.md` — Formal definitions consulted on demand.
