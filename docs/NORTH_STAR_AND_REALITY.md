# SemArb North Star and Live-Reality Ledger

This document holds the full intended mechanism of SemArb and both sides of where it stands: what is attained and what is available, each measured on real venues. Each entry is one statement with its source. Git holds the history.

**As of** the working tree on `afc036b`, 2026-12-05. Mechanism statements cite the AGY session `bd0b52d6` and its forks by UTC time, the restatement adopted on 12-05, and the goal set on 12-05.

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

SemArb is one category-agnostic, multi-asset semantic arbitrage and funded compound-growth engine: a value-equivalent, action-conditioned Credal-JEPA with recurrent latent reasoning, bidirectional external-signal discovery, joint primal–dual certification, and funded economic agency. It turns small real capital into repeatable compound wealth on one continuing, cash-reconciled bankroll, at least 100×, across every legally reachable market, venue, asset class, and newly listed instrument. A genuinely novel market enters through its meaning and economics alone. One funded portfolio competes across many worthwhile fills, each fill carries forward its exact post-action residual and financing state, and every released dollar redeploys at once into the next highest-velocity opportunity. *(AGY 12-05 03:00Z, 12-04 08:42Z; adopted restatement)*

The governing quantity is certified surplus over the admissible worlds $\Gamma$ compiled from governing sources and facts, at the executable books $\mathcal B$:

$$\pi_{\text{cert}}(w \mid \Gamma, \mathcal B) = \min_{\omega \in \Gamma} \Pi(w; \omega) - C_{\mathcal B}(w).$$

The system compiles to trade. *(AGY 12-03 03:45Z)*

### Asymmetric verification duality

Searching across natural-language corpora, high-treewidth factor graphs, continuous stochastic dynamics, and multi-venue markets is exponentially hard. Verifying a proposed dual certificate, world witness, martingale, or predictable bet in the formal core is exact. So the latent layer is unconstrained and maximally creative in continuous representation space, and each proposal becomes a verified bound or a concrete counterexample world that repairs the graph and supervises the proposer (Theorem 8.1). Every verified step raises certified surplus. Skill lives in the weights, and epistemic state lives in the workspace. *(AGY 12-03 04:45Z, 04:51Z)*

### The universe

Every executable instrument and every authoritative external primary-source signal flows into one canonical typed world and contract graph, so a brand-new unforeseen market is linked, priced, and traded in minute one of its listing, where the largest mispricings are. *(AGY 12-04 08:42Z)*

- **Markets.** Event contracts on every venue and in every category, with the live combo and RFQ flow and their governing terms; listed options and complex order books; futures and perpetuals; rates, credit, and macro instruments. Pairing event and rulebook contracts with deep traditional liquidity (equity digital and call spreads, Fed Funds, SOFR, and CPI futures, FX barriers, CDS and sovereign spreads) carries capacity 100× to 1,000× beyond a single prediction venue. *(AGY 12-03 06:59Z, 07:12Z)*
- **Sources.** Exchange and clearinghouse rulebooks and product certifications, SEC EDGAR filings, government and agency release schemas, legislative, regulatory, and court dockets, the resolution oracles that contracts cite, ISDA definitions and determinations, indentures and merger agreements, and statutory text. These corpora supply transferable constructions: overrides, cure periods, revision windows, quantitative triggers, and dispute fallbacks. *(AGY 12-03 06:16Z, 12-04 08:42Z; adopted restatement)*
- **Rails.** Brokers, clearing DCMs, and asset classes compose orthogonally (`BrokerRail × ClearingDCM × AssetClass`), with capital moving between venues on programmatic rails. [`MULTI_VENUE_IBKR_EXPLOITS_AND_SYNC.md`](MULTI_VENUE_IBKR_EXPLOITS_AND_SYNC.md) holds the six multi-venue exploits and the synchronization blueprint across PMUS, Kalshi, IBKR (ForecastEx, CME event contracts, XSP and OPRA complex orders), and the Coinbase USDC bus. Instruments, payoffs, orders, collateral, and sources are represented natively across binary, scalar, option, future, perpetual, and multi-currency forms, each under its own margin and clearing law. *(AGY forks 12-03, 12-04; goal 12-05)*

### The latent researcher

- **Structural discovery.** The latent layer continuously embeds and searches all live rulebooks, filings, amendments, contracts, perpetuals, and option chains, and finds the structure pairwise comparison misses: cyclic factor graphs with global contextual negativity, cross-venue normative-clash wedges, and cross-asset basis-spanning hedges. *(AGY 12-03 04:45Z)*
- **Credal-JEPA.** The encoder $z_t = E_\theta(D_t, \Gamma_t, \mathcal B_t)$ represents the governing corpus, the factual evidence and admissible interpretations, and the cross-market state of books, ladders, quotes, prints, queues, flows, and volatility surfaces. The action-conditioned predictor $\widehat z_{t+\delta} = P_\phi(z_t, a_t, \delta)$ anticipates how that configuration evolves when the desk acts, investigates, or waits. The representation preserves shared dependencies, competing interpretations, fractional cash outcomes, and non-convex families of laws wherever they change an available decision. It reads every clause, definition, exhibit, amendment, and adjudication in full, addressed by version, and it carries the account's own positions, cash, collateral, pending instructions, and obligations at market speed. Each unresolved interpretation, exception chain, and factor region stays a distinct hypothesis through to exact verification, and the predictor yields the set and distribution of successor states. Its prediction error surfaces cross-market structural breaks, and its continuation estimates price capital velocity and turn inquiry scheduling into optimal stopping. *(AGY 12-03 04:51Z, 12-05 05:13Z; adopted restatement; goal 12-05)*
- **Recurrent latent reasoning.** $h_{t,k+1} = R_\psi(h_{t,k}, z_t, \text{workspace}_t, \text{query})$ reasons at fixed information across many documents at once, holding a superposition over candidate bindings, exceptions ($\oplus_{\text{norm}}$), and override chains ($\triangleright$), and projects to symbols at the verification boundary. The halting decision weighs the economic improvement of another step against elapsed time and liquidity decay. Execution acts at venue speed on the latest published judgment while reasoning, ingestion, and inquiry continue, and a revision that changes a certificate reaches every resting order that depends on it at once. Counterexamples, structural inconsistencies, witness failures, and realized replay P&L are exact reward for a self-play discovery loop. *(AGY 12-03 04:51Z; adopted restatement; goal 12-05)*
- **Zero-trust amortized duals.** Learned proposals for separator messages, binding worlds and cut pools, and Rogers / Haugh–Kogan martingales each yield an exact, independently verified bound, including a two-sided American option envelope, with 10× to 100× wall-clock gains. *(AGY 12-03 04:45Z, 04:51Z)*
- **System One.** A single-pass, zero-decode open-weight extractor with clause and proviso, pointer-span with qualifier and dimension, normative and amendment, and continuation-forecast heads reads new material against pinned corpus KV-vaults in tens of milliseconds, trained on an exact hard-negative factory built from the compiler. `s1-lab` publishes these judgments as $(\Omega, \mathcal C, (\Gamma, K), \Delta)$, carrying graded and fractional cash completions, non-convex credal families, random sets and p-boxes, and read-trace provenance, and a source revision invalidates exactly the dependent sub-graphs. *(AGY 12-03 04:51Z, 12-04 08:42Z)*
- **External evidence in three roles.** It teaches transferable interpretation before a market exists. Its arrival reveals a new trade. And the desk seeks it when the funded value of the answer exceeds its cost and latency, with $0 \le \operatorname{VoI}_{\mathcal C}(Z) = \mathbb E_Z[D_\Gamma(p_Z, p)] \le I(S; Z)$. Discovery runs in both directions: from a new listing outward to its governing authority, related facts, hedges, and venues, and from a new filing, ruling, measurement, or market move inward to exposures across arbitrarily many sources and instruments. Every record keeps its source authority, its exact version and passage, its publication, receipt, and effective times, and its revision lineage, and a pricing law $Q$, a physical law $P$, and an authoritative determination of cash owed each stay under their own name. Each probe is a controlled refinement of the trading filtration, priced against order-book decay. *(AGY 12-03 04:45Z, 06:16Z; adopted restatement)*

### Certification and funded growth

- **Both sides of every decision.** For a scope $S$ the model proposes a portfolio $w$, lower-bound evidence $\lambda$, and a sparse mixture of admissible worlds and cash completions, and the exact core checks $L_S(w, \lambda) \le V^*_{t,S} \le U_S(p)$. The lower bound makes a concrete action available. The upper bound and the gap measure what remains within that scope. The reasoner learns when to change the problem: merge regions, expose a cycle, split on a shared variable, add an instrument, retrieve a source. *(AGY 12-03 05:37Z, 12-04 08:42Z; adopted restatement)*
- **Compiled semantic payoff discovery.** Contracts compile into typed programs. The latent model proposes relationships across any contracts, and the compiler with the exact rational solver returns a counterexample world or certifies the cheapest executable replicating portfolio at live depth, together with the payoff after every partial-fill leg subset. *(AGY 12-03 20:05Z)*
- **Combinatorial semantic market making.** The desk quotes two-sided across entire correlated graphs at once. Exact cross-contract shadow prices move every related quote on each fill, and passive fills assemble synthetic arbitrages that earn the spread. Customer claims are served from inventory the desk already holds, and the residual after each sale covers the next. *(AGY 12-03 06:59Z, 12-05 03:32Z)*
- **Economic agency over one funded state.** The learned controller chooses and initiates the authorized action with the strongest supported contribution to compound wealth: taking or supplying liquidity, originating and quoting claims, hedging, resizing, cancelling, unwinding, redeploying capital, seeking evidence, computing further, or waiting. Each owned lot is valued across holding, passive reduction, crossing, hedge completion, and waiting. The exact core funds the same policy and quantities the executor dispatches, through every execution prefix in every admissible joint continuation, and the whole policy is benchmarked against the Brown–Smith–Sun information-relaxation bound. Actions are generated from what each venue natively supports: a native combo or RFQ where the venue offers one, and a synthetic multi-leg with fill-coupled financing elsewhere. A certified arbitrage ($\underline{\pi}_t > 0$) and a risk-budgeted action whose worst-case loss fits the funded credal risk budget are both first-class, each under its own name. Positions, cash, and obligations are reconstructed from exchange evidence, and that one state funds the next decision and produces the score. *(AGY 12-03 06:59Z, 20:05Z; adopted restatement; goal 12-05)*
- **Capital velocity.** A multi-horizon collateral and maturity-ladder allocator prices tied-up cash, nets collateral across venues, and unwinds early when a mispricing reverts. Shared-collateral passive quoting across the whole universe collapses idle waiting time by 10× to 90×. Sizing is exact reverse-KL robust allocation, and every channel runs under an anytime-valid action-conditional e-process. *(AGY 12-03 06:59Z, 12-04 08:42Z)*
- **The proved core.** Clash duality and contextual separation; dated filtration and separate-$(P, Q)$ risk transfer; non-atomic fill-coupled execution; the collateral network; funded and endogenous growth; capacity, combos, and funded VoI; coverable sub-basket policy; sequence financing; and combinatorial dealership. [`mathematics.md`](mathematics.md) and [`lean/SemArb/`](../lean/SemArb/) hold them. *(AGY 12-04 01:13Z through 12-05 03:32Z)*

### Learning and the score

Four sources of supervision feed one model: public trajectories of external facts and markets; authoritative source-to-program pairs, amendments, and adjudications; exact witnesses, disagreements, and primal–dual gaps; and the desk's own timestamped inquiries, orders, quotes, fills, settlements, and cash movements, with the books it saw and the alternatives it weighed. Self-supervised prediction of successor states learns structure from the unlabeled streams. The formal core is the exact critic, and the replay harness trains stopping, sizing, and betting on earned repeatable dollars. The governing target is value equivalence under future decisions: the model preserves the distinctions needed to compare funded actions and their continuation values as sources, markets, fills, and inventory change. When two histories encode alike and an admissible action separates their economics, the distinguishing source or world becomes supervision. Each learned head carries a credal set as wide as its evidence and narrows it as out-of-sample proper scoring and coverage establish calibration on its own stream. *(AGY 12-03 04:51Z, 20:05Z; adopted restatement; goal 12-05)*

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

**Available.** Measured on the recorded tape, capture `usnap_1796468426808_1882a582` (12-05 11:00 UTC) and its public-print window.

| Measure | Value | Source |
|---|---|---|
| Customer combo flow on PMUS | $4,327,741 of premium on 93.65M contracts across 102,792 prints and 65,906 distinct combos in 12.9 hours (12-04 22:07 to 12-05 11:00 UTC). Buy-aggressor: 83,474 prints, $2.66M. Sell-aggressor: 19,318 prints, $1.66M. | [Tape](../data/tapes/universal_shadow_24h.sqlite), `rfq_trades` |
| Open customer requests on PMUS | 8,609 open RFQs requesting $453,373 and 276,922 contracts, 8.4 legs on average. The preceding four captures held 9,956 to 10,800 open RFQs requesting $195,190 to $1,836,351. | same, `rfqs` |
| Resting size at the touch, PMUS | $10.64M (best bid and best ask, price × size) across 12,291 two-sided markets. | same, `markets` |
| Resting size at the touch, Kalshi | $229.78M across 91,674 two-sided markets. | same, `markets` |
| Universe on the two connected venues | 190,350 live markets; 188,327 archived listings, 188,166 of them with rule text. | [Archive](../data/tapes/phase_a.sqlite) |
| Depth behind the touch on Kalshi; Kalshi traded volume and open interest; PMUS liquidity incentive pools; listed options, futures, perpetuals, rates, and credit; other venues; external-source arrival; customer acceptance of the desk's own quotes | unmeasured | |

---

## 4. What holds on real data

- **The connected catalogs are in hand with their governing text.** The catalog carries 25,634 PMUS and 165,230 Kalshi markets. The Phase A archive holds 188,327 listings, 188,166 of them with full rule text, including 165,789 Kalshi rule versions and 110 PMUS product terms covering 22,377 listings. Source bodies are content-addressed across captures: 254.30 MB of text and section bodies store as 96.62 MB plus 65.5 KB of dictionaries. [Recorder](../semarb/universe/shadow_runner.py) · [Source store](../semarb/universe/source_bytes.py) · [Archive](../data/tapes/phase_a.sqlite)
- **Contemporaneous native L2 records with receipt clocks.** A complete 188-listing Kalshi event recorded twice at 20:08:10 UTC retains 4,069 ladder levels and the same 188 listing versions in both captures. [Observed L2 tape](../data/tapes/phase_a_observed_1796501289416.sqlite)
- **Certification is sound on the live universe.** Two live passes across 190,350 markets on 12-05 certified exactly two arbitrages, each confirmed against its contract terms: a Kalshi exchange-enforced exclusive set bid at $1.004 and a PMUS one-touch ladder inversion of 7¢. *(AGY 12-05 03:00Z)* The real-tape gate runs the same certification over the recorded tape's latest capture. [Real-tape gate](../tests/test_real_tape_soundness.py)
- **Customer demand arrives as a stream.** The PMUS private RFQ stream delivers every created, closed, traded, and accepted event (12,011 open RFQs observed). Public combo prints resolve to signed terms at 368 of 368. The tape holds 99 snapshots and 102,792 distinct public prints. [Feeds](../semarb/live/feeds.py) · [Tape](../data/tapes/universal_shadow_24h.sqlite)
- **PMUS depth streams at scale.** 12,437 to 13,664 WebSocket L2 books, 94% to 95% of two-sided PMUS markets, hydrate in about 11 seconds. [Ingestor](../semarb/universe/ingestor.py)
- **One ledger reproduces both accounts exactly.** `ExecutionLedger` reconstructs PMUS $155.4499 from 1,258 fills, 154 settlements, and six cash activities, and Kalshi $22.6911, each with zero cash and position difference. [Reconciliation](../tests/test_execution_truth.py) · [Ledger](../semarb/live/execution_state.py)
- **Ordinary orders on both venues dispatch from a durable instruction.** Live read-only probes recovered PMUS order `E3RJWNQ055P4` (six contracts, $0.07 fees, $4.75 spent) and a Kalshi cancellation with 10.37 contracts filled for $5.3924 from the venues' own order and fill records. [Executor](../semarb/live/universal_executor.py)
- **External governing text reaches discovery.** 45,041 PM International clarification bodies are archived as signal and linked to listings by the Stage 2 encoder, whose passage index is addressable by content. [Source ingestion](../semarb/universe/ingestor.py) · [Semantic memory](../semarb/latent/semantic_memory.py)
- **Capital moves between venues programmatically.** A $5 USDC transfer from Coinbase to Kalshi on Base settled in 22 seconds at $0 fee. *(AGY fork 12-03)*
- **The dealership earns on recorded demand, in paper.** A causal single-bankroll replay over 138 minutes and 21,948 buy prints preserved $78.75 of free buying power and released $5.10 through passive exits at zero maker fee, with zero conservation drift. Its full-denominator floor stands at −$30.38 before settlement on the lots still open. Customer acceptance is the quantity that live contact measures. [Replay](../semarb/live/universal_executor.py) · [Dealership](../semarb/growth/combinatorial_dealership.py)

---

## 5. Inventory

What exists in the repository, by package, with its measured state. Import-path figures are the static import closure of the Stage 3 entry point, [`universal_executor.py`](../semarb/live/universal_executor.py).

| Package | Holds | Measured state |
|---|---|---|
| [`universe`](../semarb/universe/) | Universal multi-venue catalog, RFQ firehose and novel-listing tracker; official rulebook and external primary-source ingestors; shadow tape recorder; content-addressed source store; snapshot-to-seam compiler; settlement bindings; catalog backfill. | 7 of 8 modules on the Stage 3 import path (`backfill` is its own entry point). Kalshi L2 covers 53 of 165,230 markets in the latest capture. |
| [`compiler`](../semarb/compiler/) | Universal cross-domain typed rulebook IR; grounded N4 rulebook compiler and amendment workspace; cross-domain external rulebook corpus; structural extractor; exact equivalence checking and the decision-consequential disagreement loop. | 0 of 5 modules on the Stage 3 import path. |
| [`core`](../semarb/core/) | Pre-collapse clash duality; treewidth-free contextual separation; epistemic and normative algebra; exact rational LP; semantic factor graphs with clique-additive pricing; funded credal risk budget, queue cancel boundary, and funded E-SR. | 5 of 6 modules on the Stage 3 import path (`execution_guards` stands apart). |
| [`dynamic`](../semarb/dynamic/), [`cross_asset`](../semarb/cross_asset/) | Dated calendar-arbitrage funding and multi-asset instruments; combinatorial semantic market maker and sequential multi-leg controller; separate-$(P, Q)$ option-chain, perpetual, and event-market risk transfer. | 3 of 3 modules on the Stage 3 import path. |
| [`growth`](../semarb/growth/) | Pillars 2 through 9 realized: asynchronous execution, funded growth, endogenous growth, capacity and combo VoI, coverable policy, sequence financing, combinatorial dealership; the `s1-lab` seam and its consumer; the shadow growth benchmark. | 10 of 10 modules on the Stage 3 import path. Six engines have zero call sites: `solve_sequence_form_robust_policy`, `simulate_whole_contract_round_robin`, `evaluate_combo_partition_replication`, `adaptive_recourse_value`, `CanonicalTreasuryLedger`, `UniversalModelMixture`. |
| [`latent`](../semarb/latent/) | Universal both-sides controller; source-grounded market, rulebook, and external-signal discovery; pinned local BGE passage encoder; L-PDHG bracket proposer; learned structural-refinement selector; learned basis-region router; exact $k$-of-$n$ and cross-venue clash compilers. | 8 of 8 modules on the Stage 3 import path. Discovery runs at `max_stage1_event_pairs=300`, `top_matches_per_event=3`, `max_candidates=40`. The controller's real-tape path prices published single-venue scopes. The recurrent hypothesis workspace and the action-conditioned predictor are open. |
| [`live`](../semarb/live/) | Stage 3 execution engine, Rule 5.3(n) machine, and cash-reconciled scoreboard; `ExecutionLedger`; multi-venue REST and WebSocket feeds; venue message decoders; credential signers; tape recorder and replayer; options chain and Treasury curve feed; web dashboard. | 7 of 8 modules on the Stage 3 import path (`webapp` is its own entry point). RFQ quotes enter through `poll_active_rfq_quotes` in the cycle loop. Portfolio state lives in `ExecutionLedger` and in the executor's `owned_inventory` and `free_bp_by_venue`. |
| [`lean/SemArb`](../lean/SemArb/) | 16 modules, from `NormativeClash` and `ContextualArb` through `CombinatorialDealership` and `S1SeamBridge`. | Audited on the standard axioms with zero `sorryAx` (goal baseline, 12-05). |
| Accounts | PMUS, Kalshi, Coinbase, IBKR (Level 3 options on margin). | PMUS and Kalshi are connected to the executor. |

---

## 6. The bracket, by part of the mechanism

For each part of section 2: what is established, and the measured extent it reaches.

| Part | Established | Measured extent |
|---|---|---|
| **Universe and sources** | Two venue catalogs with 188,327 listings, 188,166 of them with governing text. PMUS ladders on 94% to 95% of two-sided markets. Kalshi ladders on 53 of 165,230 markets. 45,041 external clarification bodies. | Every venue, asset class, and source. Measured so far: 190,350 markets on two venues. Options, futures, perpetuals, rates, credit, and the external corpora: unmeasured. |
| **Customer demand** | $0 of premium served. A paper replay on recorded demand. | $4.33M of combo premium in 12.9 hours on PMUS, and 8,609 open requests for $453,373 at one capture. Demand on other venues and instruments: unmeasured. |
| **Resting liquidity** | 0 resting orders. | $10.64M at the touch on PMUS and $229.78M at the touch on Kalshi. Depth behind the touch and other venues: unmeasured. |
| **Certified structure** | Two certified arbitrages across 190,350 markets in the 12-05 live passes, on single-venue scopes. | Cross-venue, cross-asset, and source-originated scopes: unmeasured. |
| **Funded capital** | $178.14 on PMUS and Kalshi and $63.82 on Coinbase and IBKR. Capital recovery time awaits its first observation. | The flows above, recycled at the measured recovery time. |
| **Learning** | 0 own-interaction trajectories. Public streams on tape: 102,792 prints, 99 snapshots, 188,166 listings with rule text. | Every decision the desk takes and every public trajectory. |
| **Latent researcher** | Pinned BGE passage encoder with a content-addressed passage index. Bracket proposer, refinement selector, and basis router on the import path. | The mechanism of section 2: Credal-JEPA, recurrent latent reasoning, amortized duals, and System One. |
