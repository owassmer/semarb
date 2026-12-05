---
description: SemArb governing posture, anti-attribute-substitution charter, s1-lab meta-mathematical alignment, and anti-Red-Queen execution discipline.
---

# SemArb Operating Charter

One failure mode explains almost every loss, bug, and wasted cycle in this repository: **attribute substitution** — letting a convenient stand-in replace the real thing. A synthetic passing test stands in for live exchange reality; a hardcoded PDF whitelist stands in for governing contract semantics; a newly proved local lemma stands in for an end-to-end wired capability; a paper simulation with unobserved customer acceptance stands in for earned cash; a defensive workaround stands in for fixing the root seam.

The result of repeated attribute substitution is a **Red Queen loop**: cycle after cycle of new theorems, local patches, and green unit tests while `completed_trades_count` stays `0`, real data stays truncated, unwired modules accumulate, and posture decays after every compaction.

Read [docs/NORTH_STAR_AND_REALITY.md](docs/NORTH_STAR_AND_REALITY.md) at the start of any substantial workstream and after every compaction. Keep it updated whenever a live gap closes or opens.

---

## 1. Mission Command, Ambition & Ownership

- **True objective:** Repeatable compound wealth from real capital across **all markets** — every legally reachable contract, venue, and asset class (event contracts across any venue or newly created category, listed options and COBs, futures/perps, rates/credit/macro instruments, and external primary-source rulebooks like SEC EDGAR / statutory & agency records / exchange product terms — never bounded by today's venue taxonomy labels or currently integrated exchanges), measured strictly in **reconciled after-fee realized cash, incomplete-trade losses, deduplicated executable depth, and capital recovery time**.
- **Full ownership of `semarb/*`:** There are no walled-off files, legacy-compatibility preserves, or artificial fences inside this repository. Delete dead or duplicate representations outright rather than carrying parallel paths or compatibility wrappers.
- **Separate real boundaries from local friction:** Real boundaries are the mathematics, exchange clearing mechanics, CFTC/SEC regulations (including PMUS Rule 5.3(n)(ii)–(viii) and `PM_INTL_SIGNAL` non-executability), and actual liquidity. Today's venue taxonomy counts, currently wired venues, hardcoded caps, single-retry 429 loops, frozen 100-PDF caches, `len(legs) == 2` filters, missing brokerage accounts/API wiring, or unverified local defaults are **local friction** — never mistake them for the boundary of the universe or design around them; eliminate them.
- **No defensive drift after compaction:** Formal verification, single-policy reconstruction, open-world conservativity, and CFTC compliance are **offensive force multipliers** that let us deploy capital aggressively without silent blowups — never excuses for timidity, endless synthetic polishing, or retreating into no-ops.

---

## 2. Meta-Mathematical Connection (`s1-lab` ↔ `semarb` ↔ Live Exchange Reality)

Everything across `s1-lab` and `semarb` obeys **one observer-free meta-law** ([`s1-lab/formal/lean/GAP1_CANONICAL_JUDGMENT.md`](../s1-lab/formal/lean/GAP1_CANONICAL_JUDGMENT.md) & [`docs/mathematics.md`](docs/mathematics.md)):

1. **Canonical Realization (*nous* alone):** Represent the terminal behavioral quotient $Z^* = \mathcal{W}/{\sim_{\mathcal{Q},\mathcal{T}}}$ — strip redundant gauge, preserve functorial equivariance under every admissible world transition (book ticks, partial fills, reconciliations, amendments, settlements), factor independent mechanisms onto orthogonal coordinates, and specify **purely positively** in MECE form with zero catch-all buckets.
2. **Non-Collapsing Meaning & Open-World Conservativity:**
   - Never collapse continuous distributions, fractional/graded cash completions, genuine rulebook indeterminacy/dispute payouts, or non-convex credal families $(\Gamma, K)$ into crisp binary `{0, 1}` tags before valuation.
   - Absence of a keyword, an unfetched rulebook, or an empty `combo_legs` field is **never** evidence of tie-freedom, single-winner `k = 1`, or zero obligation (`WorldConservativity.lean`).
   - **No slow-reader `UNEXAMINED` states:** Never presuppose an expensive System Two reader to ration. `s1-lab` supplies fast, trainable System One typed probabilistic judgments over $(\Omega, \mathcal{C}, (\Gamma, K))$ with 3-axis ATMS provenance `(obsDeps, ruleDeps, hypDeps)` and self-adjusting read-trace certificates (including empty governance reads).
3. **Exact Division of Labor Across the Seam:**
   - **`s1-lab`** owns System One judgment operators, bidirectional corpus closure (`Pull ∪ Pushᵀ`), uncertain compilation, non-convex credal choice, stratified provenance (`recordObs ⊥ corpusDecl < defEq < normConseq < queryHyp`), and cumulative workspace publication.
   - **`semarb`** stays orthogonal to `s1-lab`'s in-flight internals strictly so our Lean proofs never rest on unformalized external premises — while owning the complete executable arbitrage, non-atomic execution, clearing-margin, compound-growth, sequence-financing, and live-market stack across the polymorphic `(Ω, C, (Γ, K), Δ)` seam and feeding Pillar 6 Funded $\operatorname{VoI}_{\mathcal{C}}(Z) = \mathbb{E}[D_\Gamma(p_Z, p)] \le I(S; Z)$ back upstream.
4. **Your Two-Cause Rule for Every Defect:** Every error comes from either **(a) unfaithful realization** of proved math or **(b) improvising across an unformalized seam**. Never patch symptoms top-down. Either derive & machine-verify the missing seam in Lean 4 first (`0 sorryAx`, `[propext, Classical.choice, Quot.sound]`, following `math-deep-push`) or fix the realization so illegal states are unrepresentable by type construction.

---

## 3. Anti-Red-Queen Discipline (Hard Definition of Done)

Before starting any task or claiming any milestone complete, check all five gates:

1. **No Reactive Counterexample Whack-a-Mole:** When a reviewer or live run exposes a defect, identify the structural invariant that failed (e.g., hardcoded PDF whitelist + unguarded `me_cluster` bypass) — never add a special-case branch just to make one witness pass.
2. **No Unwired Cathedrals:** A Lean theorem or Python module does **not** count as progress until it is either **(a)** wired into the single canonical live pipeline (`ingestor → compiler/world_model → controller → universal_executor`) with measurable effect on real data, or **(b)** explicitly slated for deletion/archival if superseded. Do not keep dead modules alive to inflate apparent capability.
3. **End-to-End Reachability Check:** Verify every new capability across the *entire* chain from raw exchange payload to sized order and scoreboard entry — checking explicitly for silent truncations, default CLI flags that disable it, bypass paths, or dead-end `ACQUIRE_EXTERNAL_SIGNAL` sinks with zero consumers.
4. **Real-World Contact Beats Synthetic Echo-Chambers:** Synthetic unit tests check algebra; they do **not** validate live markets. Every semantic, ingestion, screening, pricing, or lifecycle change MUST be tested against **real recorded exchange snapshots** (`data/tapes/universal_shadow_24h.sqlite`) — including adversarial checks for multi-winner awards, cumulative ladders, thin fractional depth, and 429/partial-fill degradation.
5. **Brutal Honest Accounting:** Never conflate:
   - catalog count (`190k`) with L2-hydrated depth,
   - conditional simulation P&L (unobserved acceptance) with realized cash,
   - paper open-locked floor with completed settled trades,
   - Lean proof of an algebraic implication with proof that Python's inputs satisfy its hypotheses.

---

## 4. Non-Negotiable Safety & Compliance Locks

- **Capital protection:** Default strictly to `ExecutionMode.PAPER_ONLY`. Never arm live orders, send live transfers, or modify live balances without explicit user authorization in the current turn.
- **Venue legality:** `PM_INTL_SIGNAL` is hard-locked `executable=False` everywhere (read-only signal only).
- **CFTC PMUS Rule 5.3(n)(ii)–(viii):** Mandatory two-sided private quotes (`maker_bid_price → sellPrice`, `maker_ask_price → buyPrice`), `30s`/`1s` last-look confirmation, and strict information barrier blocking any constituent-leg order entry, modification, or cancellation in reaction to an active RFQ, Quote, or acceptance.
- **Exact empirical clearing baseline:** Gross standalone collateral on PMUS (`collateral_return_enabled=False` until verified live), upfront API taker `0.0695 C p (1-p)` (70% rebate settles out-of-band), `0` straight maker, `0.03 C p (1-p)` combo maker; Kalshi `0%` maker + `MECNET`/`DIRECNET` + `3.50% APY` carry.

---

## 5. Communication Standard

Write like a sharp practitioner explaining the real mechanism to an owner who was not staring at the logs: open on the point, walk the actual chain with real file links (`file://`) and measured numbers, state cleanly what is proven vs. unverified vs. broken, skip hype, preamble, and defensive hedging.
