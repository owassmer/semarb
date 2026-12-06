# SemArb North Star and Live-Reality Ledger

This document holds the full intended mechanism of SemArb and both sides of where it stands: what is attained and what is available, each measured on real venues. Each entry is one statement with its source. Git holds the history.

**As of** the 2026-12-06 00:13 UTC book capture and subsequent recorded replay.

---

## 1. The stack

One canonical mathematical stack runs from governing primary sources to funded execution, across every executable market and asset class.

```mermaid
flowchart TD
    L0["Layer 0: Meta-Law (s1-lab)\nTerminal Behavioral Quotient Z* = W / ~_{Q,T}\nFunctorial Equivariance | Orthogonal Factorization | Positive MECE"]
    L1["Layer 1: Semantic Meaning (s1-lab)\nSystem One Typed Judgments | Pull U Push^T Closure\nNon-Convex Credal (Gamma, K) | Stratified Provenance | Cumulative Workspace"]
    SEAM["Layer 2: Translation Seam\nCash Completions C: Omega => R^n\n(Gamma, K) + priceLaws | 3-Axis ATMS (obs, rule, hyp)"]
    L3["Layer 3: Arbitrage and Funded Growth (semarb)\nClash / Contextual / Dated / Separate-(P,Q) | Non-Atomic Fill and Fragility\nCollateral Network | Shared-BP Renewal and Log-Growth Dual\nSemi-Markov, Common Shocks, Ville KL | Capacity, Combos, Reverse-KL, VoI\nCoverable Liability | Sequence Financing | Combinatorial Dealership"]
    L4["Layer 4: Live Markets and Primary Sources (all markets)\nEvery executable venue and asset class\nEvery authoritative primary source"]

    L0 --> L1
    L1 -->|"Semantic state and revision morphisms"| SEAM
    SEAM -->|"World-payout graph and credal laws"| L3
    L3 -->|"Funded VoI_C(Z) <= I(S; Z)"| L1
    L3 -->|"Single-policy funded decisions, prefix-feasible execution"| L4
    L4 -->|"Exchange-confirmed fills, L2 depth, settled cash"| L3
```

| Layer | Formal grounding | What it carries |
|---|---|---|
| **0. Meta-law** | [`CanonicalRealization.lean`](../../s1-lab/formal/lean/S1/CanonicalRealization.lean), [`EffectMECE.lean`](../../s1-lab/formal/lean/S1/EffectMECE.lean), [`WorldConservativity.lean`](../../s1-lab/formal/lean/S1/WorldConservativity.lean) | The terminal behavioral quotient: exactly the distinctions that change an admissible decision or a cash outcome, equivariant under world updates, on orthogonal axes, specified positively. |
| **1. Meaning** | [`GAP1_CANONICAL_JUDGMENT.md`](../../s1-lab/formal/lean/GAP1_CANONICAL_JUDGMENT.md) | Fast System One judgments over graded cash completions and credal families $(\Gamma, K)$, with bidirectional corpus closure and read-trace provenance. |
| **2. Seam** | [`s1_seam.py`](../semarb/growth/s1_seam.py), [`s1_seam_consumer.py`](../semarb/growth/s1_seam_consumer.py), [`S1SeamBridge.lean`](../lean/SemArb/S1SeamBridge.lean) | Polymorphic $(\Omega, C, (\Gamma, K), \Delta)$ with 3-axis provenance, and funded $\operatorname{VoI}_{\mathcal C}(Z)$ flowing back upstream. |
| **3. Arbitrage and growth** | [`lean/SemArb/`](../lean/SemArb/), [`mathematics.md`](mathematics.md) | Single-policy reconstruction, successor-portfolio certification, prefix cash feasibility, endogenous capital rate, partial-fill ordering, anytime-valid learning. |
| **4. Reality** | Venue and source records | Every executable market and every authoritative source. |

---

## 2. The mechanism

**What a market is.** Every instrument is a claim: cash owed as a function of the world, fixed by governing text and facts. Its meaning is that function, the cash-completion correspondence $\mathcal C : \Omega \rightrightarrows \mathbb R^n$ over the admissible worlds, graded and set-valued wherever the text is. A market quotes a price for the claim. SemArb trades the difference between what meaning implies and what markets charge, wherever that difference exists.

**The opportunity is one set.** For admissible worlds $\Gamma$ and executable books $\mathcal B$, certified surplus is

$$\pi_{\text{cert}}(w \mid \Gamma, \mathcal B) = \min_{\omega \in \Gamma} \Pi(w; \omega) - C_{\mathcal B}(w).$$

Every portfolio with positive certified surplus belongs to the opportunity, and so does every funded policy whose compound growth under the admissible laws exceeds its alternatives. Meaning, prices, and funding fix the set completely. It carries its own structure in place of a taxonomy: each form of arbitrage anyone has named is one point of it, and it extends as far as meaning and markets do.

**Why the latent space.** The structure of that set is semantic. Which claims constrain which follows from meaning shared across texts, facts, and instruments, in relations of any arity and across any domains, many of them visible in the joint configuration alone. A latent space represents meaning itself: continuous, compositional, and whole. In it every relation among any number of claims is present as geometry before anyone has named it, and a claim listed a minute ago sits among everything already known. The representation is the learned canonical realization, the terminal behavioral quotient $Z^*$: two states coincide exactly when every admissible funded decision sees the same economics. Whatever leaves every funded decision unchanged is gauge and falls away, and whatever changes one stays, at full resolution. Markets price claims one at a time, by their surface. SemArb prices in $Z^*$. The difference between the two, over the whole universe and through time, is the capacity.

**Everything semantic happens in the latent space.**

- **Reading.** System One reads every governing and external text in a single forward pass and takes typed probabilistic judgments directly from the representation, in milliseconds, with the standing corpus pinned in memory. The whole corpus is always read, and meaning is always current.
- **State.** $z_t = E_\theta(D_t, \Gamma_t, \mathcal B_t)$. The unit encoded is the whole changing configuration: the governing corpus $D_t$, the evidence and admissible interpretations $\Gamma_t$, the market state $\mathcal B_t$, and the desk's own account, each encoded at the rate it changes.
- **Prediction.** $\widehat z_{t+\delta} \sim P_\phi(z_t, a_t, u_t, \delta)$ is the distribution of successor configurations under the desk's action $a_t$ and the exogenous branch $u_t$. An opportunity is a region and a direction of this space and its dynamics, ahead of any single recorded instance of it.
- **Reasoning.** $h_{t,k+1} = R_\psi(h_{t,k}, z_t, \text{workspace}_t, \text{query})$ iterates at fixed information, with every unresolved alternative held as its own hypothesis, in superposition, for as many steps as the decision is worth. Halting weighs the improvement of another step against elapsed time and decaying liquidity.
- **Discovery.** Search runs over the representation in every direction: from a new listing to everything that bears on it, from an arriving source to every exposure it touches, and among any set of claims at once. What belongs in one economic problem is the system's own finding.
- **Value.** Continuation value, capital velocity, and the worth of another observation or another step of thought are read from the same state. Value equivalence is the training target: the representation keeps exactly the distinctions that separate funded actions and their continuations.

**Symbols appear at one boundary.** When a candidate is worth checking, the reasoner expresses it as typed operations on the workspace and a proposal: a portfolio $w$, lower-bound evidence $\lambda$, and a sparse mixture of admissible worlds and cash completions $\{(\alpha_j, \omega_j, y_j)\}$. The exact core checks

$$L_S(w, \lambda) \le V^*_{t,S} \le U_S(p).$$

Search is exponentially hard and verification is exact (Theorem 8.1), so the latent layer runs free and every proposal ends as a verified bound or as a counterexample world. A learned proposal of any dual object is verified the same way, which turns learned speed into exact bounds. Each counterexample returns as supervision, so the space sharpens along exactly the distinctions that change a funded decision. $U_S$ speaks for its scope $S$, and the gap directs where to think next, what to observe, and when to change the problem itself. Skill lives in the weights, and epistemic state lives in the workspace.

**Meaning stays whole across the seam.** `s1-lab` publishes $(\Omega, \mathcal C, (\Gamma, K), \Delta)$ with its provenance. Every record keeps its authority, exact version and passage, its times, and its lineage, and enters by what it establishes. A revision reaches exactly what depends on it, at once, down to the resting orders it supports.

**Agency over one funded state.** One reconciled state of positions, cash, collateral, and obligations, reconstructed from exchange evidence, funds every decision and produces the score. The controller's action set is everything the mechanics of the venues admit, and every available move competes under one objective, the long-run growth of the whole bankroll, whether the move touches a venue, a source, or the desk's own computation. A certified surplus and a risk-budgeted edge are both first-class, each under its own name. The exact core funds the policy and quantities actually dispatched, through every execution prefix in every admissible continuation, and the whole policy is measured against the information-relaxation bound. Execution acts at venue speed on the latest published state while reasoning, ingestion, and inquiry continue.

**Growth.** One holding serves many claims, each fill carries its exact residual and financing state forward, and every released dollar redeploys into the opportunity of highest velocity. For any portfolio and policy, the proved core establishes payoff bounds over admissible worlds, funding through partial fills, collateral across segregated venues, and the growth rate of recycled capital. [`mathematics.md`](mathematics.md) and [`lean/SemArb/`](../lean/SemArb/) hold it.

**Learning.** Everything that carries information about how meaning, markets, and the desk's own actions evolve is supervision, each kind kept as what it is: what the world did, what an authority ruled, what the solver proved, and what the desk's own action caused. When two histories encode alike and an admissible action separates their economics, the distinguishing world or source becomes supervision. Each learned head carries a credal set as wide as its evidence and narrows it as out-of-sample scoring and coverage establish calibration. The latent layer is measured by what it adds to the exact core on listings and sources that are new to it.

**Reach.** Every instrument whose payoff governing terms fix and a venue executes, in whatever form its payoff and clearing take. Every source with authority over a payoff or a decision. Every rail that moves capital. Broker, clearing house, and asset class are orthogonal coordinates, and a new venue, form, or source enters through the same representation. The largest mispricings sit in the first minutes after a market or a source appears, and SemArb is present in minute one.

The instances found and designed so far are on record in the AGY session, [`mathematics.md`](mathematics.md), and [`MULTI_VENUE_IBKR_EXPLOITS_AND_SYNC.md`](MULTI_VENUE_IBKR_EXPLOITS_AND_SYNC.md). Each is one point of the mechanism above.

Success is repeatable growth in reconciled after-fee realized cash across the whole bankroll, with incomplete-trade losses included, executable depth counted once, and capital recovery time measured.

---

## 3. Both sides today

**Attained.**

| Measure | Value | Source |
|---|---|---|
| Realized strategy cash | $0 | [Executor state](../data/universal_executor_state.json) |
| Exchange fills by the current executor | 0 | same |
| Completed trades | 0 | same |
| Capital recovery time | awaiting its first observation | same |
| Bankroll | PMUS $155.4499, Kalshi $22.6911, Coinbase $4.82, IBKR $59 | Venue reads; Coinbase and IBKR reported by Owen |
| Open orders | 0 on PMUS and Kalshi (18:04 UTC) | Signed read-only probe |

**Available.** Measured on the 12-05 11:00 UTC archive capture and the 21:46 UTC capture with receipt-stamped venue books.

| Measure | Value | Source |
|---|---|---|
| Customer combo flow on PMUS | $4,327,741 of premium on 93.65M contracts across 102,792 prints and 65,906 distinct combos in 12.9 hours (12-04 22:07 to 12-05 11:00 UTC). Buy-aggressor: 83,474 prints, $2.66M. Sell-aggressor: 19,318 prints, $1.66M. | [Tape](../data/tapes/universal_shadow_24h.sqlite), `rfq_trades` |
| Open customer requests on PMUS | 8,609 open RFQs requesting $453,373 and 276,922 contracts, 8.4 legs on average. The preceding four captures held 9,956 to 10,800 open RFQs requesting $195,190 to $1,836,351. | same, `rfqs` |
| Resting size at the touch, PMUS | $10.64M across 12,291 two-sided markets at 11:00 UTC. $19.33M across 12,491 at 21:46 UTC. Each figure sums price × size at the best bid and ask. | [Archive tape](../data/tapes/universal_shadow_24h.sqlite) · [21:46 UTC tape](../data/tapes/execution_observed_20261205.sqlite) |
| Resting size at the touch, Kalshi | $229.78M across 91,674 two-sided markets at 11:00 UTC. $242.02M across 87,219 at 21:46 UTC. | [Archive tape](../data/tapes/universal_shadow_24h.sqlite) · [21:46 UTC tape](../data/tapes/execution_observed_20261205.sqlite) |
| Native ladders behind the touch | 170,888 price levels behind the touch across 12,934 PMUS books and 902 across 101 Kalshi books at 21:46 UTC. | [Native tape](../data/tapes/execution_observed_20261205.sqlite) · [Measurement](../.agents/skills/ledger/scripts/measure_ledger.py) |
| Kalshi buy baskets awaiting settlement coverage | 148 quoted baskets across 986 listings at 21:46 UTC with zero native ask ladders in that capture. The 23:38:38 UTC read returned all 986 native ask ladders. Buying at the touch on 146 baskets gives $29,969.30 conditional on each basket paying $1, using the taker fee formula before rounding. Three baskets with 19 native books had a $0 gross bracket in each compiled relation at both book captures. | [Native read](../data/s1_kalshi_buy_cohort_native_books_20261205.json) · [Two-capture replay](../data/s1_shared_workspace_20261206.json) |
| Universe on the two connected venues | 190,864 active markets at 11:00 UTC (25,634 PMUS and 165,230 Kalshi). The 21:46 UTC capture has 180,435 (23,459 PMUS and 156,976 Kalshi). The archive holds 188,327 listings, 188,166 with rule text. | [Archive tape](../data/tapes/universal_shadow_24h.sqlite) · [21:46 UTC tape](../data/tapes/execution_observed_20261205.sqlite) · [Archive](../data/tapes/phase_a.sqlite) |
| Kalshi traded volume and open interest, PMUS liquidity incentive pools, executable brokerage depth, other venues, external-source arrival, customer acceptance of the desk's own quotes | unmeasured | |

---

## 4. What holds on real data

- **The connected catalogs are in hand with their governing text.** The catalog carries 25,634 PMUS and 165,230 Kalshi markets. The Phase A archive holds 188,327 listings, 188,166 of them with full rule text, including 165,789 Kalshi rule versions and 110 PMUS product terms covering 22,377 listings. Source bodies are content-addressed across captures: 254.30 MB of text and section bodies store as 96.62 MB plus 65.5 KB of dictionaries. [Recorder](../semarb/universe/shadow_runner.py) · [Source store](../semarb/universe/source_bytes.py) · [Archive](../data/tapes/phase_a.sqlite)
- **Contemporaneous native L2 records with receipt clocks.** A complete 188-listing Kalshi event recorded twice at 20:08:10 UTC retains 4,069 ladder levels and the same 188 listing versions in both captures. [Observed L2 tape](../data/tapes/phase_a_observed_1796501289416.sqlite)
- **Funded decisions replay against recorded books and listing versions.** The 21:46 UTC capture has 197,400 levels on 13,035 native books, 155 public combo prints bound to signed terms, 72 external observations, and 13 options surfaces. The shared controller verifies eight scoped book brackets and selects zero structural policies at $155.4499 PMUS and $22.6911 Kalshi buying power after reserving fees at the order limits. The largest gross upper bound within an individual verified scope is $0.18. [Replay report](../data/funded_decision_replay_20261205.json)
- **The same replay priced 355 PMUS questions about joint payout.** Every proposed basket had native bid depth at its individually modeled size. The top-25 college football basket showed $12,772.79 of modeled surplus conditional on one dollar of aggregate payout per basket. The captured terms let all nine selected teams rank in the top 25. That completion produces a modeled $155.45 loss at the same books and quantities. [Decision journal](../data/funded_decision_observations_20261205.sqlite) · [Native tape and governing terms](../data/tapes/execution_observed_20261205.sqlite) · [Inquiry valuation](../semarb/latent/controller.py)
- **The joint cash pricing seam received six manually supplied ordinary settlement worlds.** The controller first recorded a payout inquiry with $2,680.52 of modeled surplus at one dollar of aggregate payout on five recorded PMUS housing books. The ordinary settlement scenarios included one where both selected thresholds pay. The controller verified a $0 gross bracket on those scenarios and books. The governing terms also provide for source errors and exchange review, so that bracket is conditional on the supplied support. [Replay](../data/s1_housing_replay_20261205.json) · [Decision ledger](../data/s1_housing_replay_20261205.sqlite)
- **A live Kalshi settlement revised the shared cash judgment.** Three open-book observations priced the 17:45 ET fifteen-minute BTC contract with a cash interval of $0 to $1. Replay withdraws that publication when the venue closes the market. The official No determination yields $0, which enters after the replacement publication arrives. The publisher stamped it 65 ms after local receipt. The venue settlement timestamp preceded local receipt by 11.94 seconds. The final cash row remains available for learning with execution closed. [Replay](../data/s1_settlement_replay_20261205.json) · [Decision ledger](../data/s1_settlement_replay_20261205.sqlite)
- **Certification is sound on the live universe.** Two live passes across 190,350 markets on 12-05 certified exactly two arbitrages, each confirmed against its contract terms: a Kalshi exchange-enforced exclusive set bid at $1.004 and a PMUS one-touch ladder inversion of 7¢. *(AGY 12-05 03:00Z)* The real-tape gate runs the same certification over the recorded tape's latest capture. [Real-tape gate](../tests/test_real_tape_soundness.py)
- **Customer demand arrives as a stream.** The PMUS private RFQ stream delivers every created, closed, traded, and accepted event (12,011 open RFQs observed). Public combo prints resolve to signed terms at 368 of 368. The tape holds 99 snapshots and 102,792 distinct public prints. [Feeds](../semarb/live/feeds.py) · [Tape](../data/tapes/universal_shadow_24h.sqlite)
- **PMUS depth streams at scale.** 12,437 to 13,664 WebSocket L2 books, 94% to 95% of two-sided PMUS markets, hydrate in about 11 seconds. [Ingestor](../semarb/universe/ingestor.py)
- **One ledger reproduces both accounts exactly.** `ExecutionLedger` reconstructs PMUS $155.4499 from 1,258 fills, 154 settlements, and six cash activities, and Kalshi $22.6911, each with zero cash and position difference. [Reconciliation](../tests/test_execution_truth.py) · [Ledger](../semarb/live/execution_state.py)
- **Ordinary orders on both venues dispatch from a durable instruction.** Live read-only probes recovered PMUS order `E3RJWNQ055P4` (six contracts, $0.07 fees, $4.75 spent) and a Kalshi cancellation with 10.37 contracts filled for $5.3924 from the venues' own order and fill records. [Executor](../semarb/live/universal_executor.py)
- **External governing text reaches discovery.** 45,041 PM International clarification bodies are archived as signal and linked to listings by the Stage 2 encoder, whose passage index is addressable by content. [Source ingestion](../semarb/universe/ingestor.py) · [Semantic memory](../semarb/latent/semantic_memory.py)
- **Funded pricing consumes versioned cash publications while corpus search continues.** The executor admits cash publications after their recorded availability and verifies their listing and authority reads. The ordinary housing scenarios took 3.6 ms to bind and 8.1 ms to reprice. The S1 belief packet carries the original joint credal state, including symbolic constraints and p-boxes. [Executor](../semarb/live/universal_executor.py) · [Publication seam](../semarb/growth/s1_seam_consumer.py) · [Scope replay](../data/s1_housing_replay_20261205.json)
- **SemArb composes joint cash through S1-lab’s native publications.** Across eight governing products, joint witnesses violate every sampled short basket’s break-even payout. The exact gross book bracket is $0 in each compiled program, with 6.5–55.4 ms warm valuation after the cash relation is linked. Four scopes retain positive omitted-source mass. The bounds speak for the compiled relations and no funded decision was dispatched. [Raw compilation probe](../data/s1_native_compilation_probe_20261205.json) · [Native book pricing](../data/s1_cash_joint_pricing_20261205.json)
- **Fast is the selected S1 rule compiler.** On six recorded scopes across two tapes, Fast passed publication, definedness and cash pricing in six scopes. Flash passed five scopes and failed publication equivalence on one. Median readout across the five paired successes was 10.0 seconds for Fast and 26.6 for Flash. Both yielded $0 gross brackets in the scopes they completed, conditional on the compiled relations. [Fast short baskets](../data/s1_compiler_fast_comparison_20261205.json) · [Flash short baskets](../data/s1_compiler_flash_comparison_20261205.json) · [Fast buy baskets](../data/s1_compiler_fast_governed_20261205.json) · [Flash buy baskets](../data/s1_compiler_flash_governed_20261205.json)
- **One S1 workspace serves new baskets and new books.** The second capture changed price levels on four of the 19 native books. All three baskets repriced with zero compiler and decision requests. A new basket composed one claim from each of three existing publishers with zero model requests. The $0 gross brackets are conditional on the compiled relations. The paper entry point recorded a research result from a 651-listing capture with zero candidates and zero execution receipts. [Book replay](../data/s1_shared_workspace_20261206.json) · [Joint readout](../data/s1_shared_cash_composition_20261206.json) · [Entry point](../semarb/live/universal_executor.py)
- **Official settlement changes a published cash coordinate without recompiling its rules.** With the same later-retrieved series terms held fixed across both recorded BTC observations, the active record admitted both $0 and $1. After the final venue record arrived, the readout admitted exactly $0. The update requested three Groundhog decisions and zero compiler calls. [Native settlement replay](../data/s1_shared_settlement_20261206.json)
- **Capital moves between venues programmatically.** A $5 USDC transfer from Coinbase to Kalshi on Base settled in 22 seconds at $0 fee. *(AGY fork 12-03)*
- **The dealership earns on recorded demand, in paper.** A causal single-bankroll replay over 138 minutes and 21,948 buy prints preserved $78.75 of free buying power and released $5.10 through passive exits at zero maker fee, with zero conservation drift. Its full-denominator floor stands at −$30.38 before settlement on the lots still open. Customer acceptance is the quantity that live contact measures. [Replay](../semarb/live/universal_executor.py) · [Dealership](../semarb/growth/combinatorial_dealership.py)

---

## 5. Inventory

What exists in the repository, by package, with its measured state. Module counts reflect imports of the [executor](../semarb/live/universal_executor.py) and [decision replay](../semarb/live/decision_replay.py).

| Package | Holds | Measured state |
|---|---|---|
| [`universe`](../semarb/universe/) | Universal multi-venue catalog, RFQ firehose and novel-listing tracker, rulebooks and external primary sources, receipt-stamped tape, content-addressed source store, snapshot-to-seam compiler and settlement bindings. | 7 of 8 modules imported. Kalshi L2 covers 101 of 156,976 markets at 21:46 UTC. |
| [`compiler`](../semarb/compiler/) | Universal cross-domain typed rulebook IR, grounded N4 rulebook compiler and amendment workspace, cross-domain external rulebook corpus, structural extractor, exact equivalence checking and the decision-consequential disagreement loop. | 5 of 5 modules imported. The funded path compiles native mutually exclusive and directional predicates into exact payoff columns. |
| [`core`](../semarb/core/) | Pre-collapse clash duality; treewidth-free contextual separation; epistemic and normative algebra; exact rational LP; semantic factor graphs with clique-additive pricing; funded credal risk budget, queue cancel boundary, and funded E-SR. | 5 of 6 modules on the Stage 3 import path (`execution_guards` stands apart). |
| [`dynamic`](../semarb/dynamic/), [`cross_asset`](../semarb/cross_asset/) | Dated calendar-arbitrage funding and multi-asset instruments; combinatorial semantic market maker and sequential multi-leg controller; separate-$(P, Q)$ option-chain, perpetual, and event-market risk transfer. | 3 of 3 modules on the Stage 3 import path. |
| [`growth`](../semarb/growth/) | Pillars 2 through 9 realized: asynchronous execution, funded growth, endogenous growth, capacity and combo VoI, coverable policy, sequence financing, combinatorial dealership; the `s1-lab` seam and its consumer; the shadow growth benchmark. | 10 of 10 modules on the Stage 3 import path. Six engines have zero call sites: `solve_sequence_form_robust_policy`, `simulate_whole_contract_round_robin`, `evaluate_combo_partition_replication`, `adaptive_recourse_value`, `CanonicalTreasuryLedger`, `UniversalModelMixture`. |
| [`latent`](../semarb/latent/) | Universal both-sides controller, source-grounded discovery, pinned local BGE passage encoder, L-PDHG bracket proposer, learned refinement selector and basis router, exact $k$-of-$n$ and cross-venue clash compilers. | 8 of 8 modules imported. Retrieval proposals publish independently of the funded decision. Search runs at `max_stage1_event_pairs=300`, `top_matches_per_event=3`, `max_candidates=40`. The recurrent hypothesis workspace and action-conditioned predictor are open. |
| [`live`](../semarb/live/) | Execution engine, Rule 5.3(n) machine, cash-reconciled scoreboard, `ExecutionLedger`, feeds and message decoders, tape recorder and decision replay, options chain and Treasury curve feed, web dashboard. | 8 of 9 modules imported. The execution owner services RFQ updates during market capture and pricing. An executed RFQ reports the paired order submission. Attributed order and fill evidence drive position and cash reconciliation. |
| [`lean/SemArb`](../lean/SemArb/) | 16 modules, from `NormativeClash` and `ContextualArb` through `CombinatorialDealership` and `S1SeamBridge`. | Audited on the standard axioms with zero `sorryAx` (goal baseline, 12-05). |
| Accounts | PMUS, Kalshi, Coinbase, IBKR (Level 3 options on margin). | PMUS and Kalshi are connected to the executor. |

---

## 6. The bracket, by part of the mechanism

For each part of section 2: what is established, and the measured extent it reaches.

| Part | Established | Measured extent |
|---|---|---|
| **Universe and sources** | Two venue catalogs with 188,327 archived listings, 188,166 with governing text, and 45,041 external clarification bodies. | The 21:46 UTC capture recorded 180,435 active markets, 72 external observations, and 13 options surfaces. The full extent is every venue, asset class, and authoritative source. Executable options, futures, perpetuals, rates, and credit books and the full external corpora remain unmeasured. |
| **Customer demand** | $0 of premium served. A paper replay on recorded demand. | $4.33M of combo premium in 12.9 hours on PMUS, and 8,609 open requests for $453,373 at one capture. Demand on other venues and instruments: unmeasured. |
| **Resting liquidity** | 0 resting orders in the signed probe. | At 21:46 UTC, $19.33M at the PMUS touch and $242.02M at the Kalshi touch. Captured ladders cover 12,934 PMUS books and 101 Kalshi books. The remaining ladders and books on other venues are unmeasured. |
| **Certified structure** | Two certified arbitrages across 190,350 markets in earlier 12-05 passes. Replay of the 21:46 UTC capture verifies eight scopes and selects zero funded structural policies at the recorded balances. | The 21:46 UTC replay's largest gross upper bound is $0.18 within a single verified scope. It identified 355 PMUS joint-payout inquiries with native bid depth at their respective modeled quantities. The joint reach across venues, assets, and authoritative sources remains unmeasured. |
| **Funded capital** | $178.14 on PMUS and Kalshi and $63.82 on Coinbase and IBKR. Capital recovery time awaits its first observation. | The capacity of every flow the mechanism reaches. Measured so far: the PMUS and Kalshi flows above. |
| **Learning** | 0 own-interaction trajectories. Public streams on tape: 102,792 prints, 99 snapshots, 188,166 listings with rule text. | Every decision the desk takes and every public trajectory. |
| **Latent researcher** | Pinned BGE encoder, content-addressed passage index, and a shared S1 workspace serving cash research in replay and the executor. Three baskets repriced after four native books changed price levels with zero model requests. An official settlement update took three Groundhog decisions and zero compiler calls. | The replay scoped 355 short baskets and 148 buy baskets. The shared-workspace book replay tested three buy baskets across 19 claims. Full-catalog reading and decision coverage, whole-state prediction, recurrent reasoning, and funded use of the joint credal laws remain open. |
