# Exact semantic arbitrage core

This package prices portfolios over compiled factual worlds and venue settlement intervals, produces exact trade certificates against finite order books, and evaluates funded execution policies. The economic standard for this core is repeatable net executable profit after computation, execution losses, missed profitable fills and capital costs. The supplied components and benchmarks do not yet constitute a calibrated live trading objective.

Inputs are finite admissible-world tables, payoff intervals, and fee-adjusted book levels. The exact optimizer returns a position, a complete fill plan, actual acquisition cash flow, a global payoff bound, and a matching dual price certificate. The relaxation path returns a certified lower bound after a limited number of refinement steps, without waiting for a global solve.

## Installation and verification

Use Python 3.11 or newer. The recorded verification environment uses Python 3.12 and the versions in `requirements-dev.txt`.

```sh
python -m pip install -r requirements-dev.txt
python -m pip install -e .
semarb-prepare-encoder
python -m pytest -q
```

The encoder preparation command installs the pinned BGE ONNX weights and tokenizer under `data/models/bge-small-en-v1.5` and verifies both SHA-256 digests. Set `SEMARB_SEMANTIC_MODEL_DIR` to use an existing copy. Encoding and replay use local files.

The Lean project is pinned to Lean and Mathlib 4.12.0. From `lean/`, run `lake update`, `lake exe cache get`, and `lake build`. The finite operator fixture can be regenerated from the package root with `python lean/tools/export_tables.py /absolute/path/to/lean`, writing its successful output to `tests/fixtures/lean_tables.json`.

The [validation report](reports/validation.md) records the actual build results, zero-`sorryAx` Lean axiom audit, test results and benchmark observations.

## Replay System One publications

Pass `--s1-publications` to the universal executor with a JSON file containing a `joint_scopes` array. `S1SnapshotReads.bind_scope` builds each entry from the upstream `CredalState`, its read trace, and the cash coordinates of the venue-qualified listings. The publisher replaces the file atomically and records its publication time separately from the input cutoff.

```sh
python -m semarb.live.universal_executor \
  --replay-tape recorded.sqlite --s1-publications publications.json \
  --replay-pmus-cash 155.4499 --replay-kalshi-cash 22.6911 --replay-ledger decisions.sqlite
```

The replay validates each publication against the listing and source versions available at the decision time. A verified joint cash judgment supersedes the conditional payout inquiry for the claims it covers. The decision ledger records the joint worlds, exact payoff rows, book receipts, and primal and dual witnesses in `scope_supervision`. `recorded_bracket_instance` restores the inputs for the learned bracket proposer.

## Core operations

| Module | Operation | Contract |
| --- | --- | --- |
| `epistemic` | `family`, `intersect_observations`, `observation_contains`, `observation_witness` | Typed, exact observation algebra with an actual witness for each supported nonempty domain |
| `epistemic` | `RelationalFacts`, `decide` | Exact relational feasibility with reusable connected components |
| `factor_graph` | `SemanticFactorGraph` | Immutable factual world model and graph-owned pricing state |
| `factor_graph` | `lower_bound`, `branch_and_bound_lower_bound`, `merge_cliques`, `propose_merges` | Pairwise local-polytope duals, incumbent-safe B&B, and world-preserving higher-order clique merging |
| `exact_lp` | `StandardFormLP`, `IncrementalRationalLP`, `solve`, `check_solution` | Canonical rational models with lazy exact basis inversion; exact optimality, infeasibility and unboundedness certificates |
| `contextual_sep` | `separate`, `PersistentContextualSession`, `verify_certificate` | Contextual separation with structural row reduction ($RA = 0$), cached certified basis regions ($B^{-1} b' \ge 0$), and explicit numeraire |
| `clash_duality` | `solve_clash`, `verify_certificate` | Exact finite-book optimum with canonical one-sided fills and globally valid support |
| `clash_duality` | `bound_portfolio`, `build_dual_upper_certificate`, `bracket_portfolio`, `classify_action` | Simultaneous certified `[L, U]` primal-dual brackets, 0-oracle no-arb pruning, and Tier-1 / Tier-2 funded admissibility |
| `execution_guards` | `FundedCredalRiskBudget` | Exact quote feasibility, funded sizing and recovery after a deficit |
| `execution_guards` | `PhysicalQueueKernel`, `QueueCancelPolicy`, `exact_bss_stopping_tree` | Exact finite-step FIFO stopping and Brown–Smith–Sun information-relaxation dual bounds |
| `execution_guards` | `FundedESR`, `DualESRMonitor`, `MixtureESRMonitor`, `FundedTicketLedger` | Funded evidence streams, shrunk likelihood-ratio mixtures, and opening-time escrow |
| `latent.proposer` | `RecurrentBracketProposer` | Value-trained L-PDHG primal–dual bracket proposer (`L ↑, U ↓`, zero teacher labels) emitting verified rational `PrimalDualBracket`s |
| `latent.refiner` | `LearnedRefinementSelector` | Pairwise-ranked neural selector predicting higher-order clique merges by bound gain per millisecond |
| `latent.router` | `LearnedBasisRouter` | Online prototype router ranking cached basis regions ahead of exact FLINT verification |
| `compiler.ir` | `FactVar`, `AtomPred`, `ClauseExpr`, `RuleSection`, `AmendmentPatch`, `ContractProgram` | Universal typed cross-domain rulebook IR grounded in exact `N4`, `Fraction`, `CalendarDate`, and `Timestamp` |
| `compiler.compile` | `RulebookCompiler`, `GovernanceWorkspace` | Grounded `N4` → `SemanticFactorGraph` → `ClashMarket` compiler with content-hashed incremental amendment invalidation |
| `compiler.disagreement` | `check_program_equivalence`, `analyze_interpretation_disagreement`, `screen_candidate_beam` | Exact world-by-world equivalence checking, cross-evaluation phantom-profit detection, and credible-set `SourceInquiryTicket` gating |
| `compiler.parser` | `CrossDomainRuleExtractor`, `build_cross_domain_corpus`, `build_novel_unforeseen_markets` | Multi-domain invariant structural extractor transferring zero-shot from external rulebooks (ISDA, SEC/M&A, Exchange, Statutory) onto novel unseen markets |
| `dynamic.dated_filtration` | `DatedClashMarket`, `solve_dated_clash`, `FactCollapseFiltration`, `solve_dynamic_filtration` | Exact multi-date 100%-collateral calendar funding (`R_{t->H}(ω)`), signed Perp/atomic OPRA COB legs, non-executable venue enforcement (`PM_INTL_SIGNAL`), and `F`-adapted dynamic filtration arbitrage with Martingale duals |
| `dynamic.combinatorial_mm` | `CombinatorialMarketMaker`, `SequentialLegger`, `CapitalVelocityAllocator` | Cross-contract shadow-price passive quoting under simultaneous-fill equity floors + E-SR pullback, fragility-ordered sequential legging with emergency unwind, and exact early-unwind capital-recycling LP |
| `bridge.venue_discovery` | `read_order_symmetric`, `audit_seven_way_pair`, `inspect_scenario_ledger_catalog` | 3-venue 7-way order-symmetric discovery bridge (`KALSHI`/`PMUS`/`PM_INTL_SIGNAL`) closing residual `KNEE` wording traps and dispute-clause asymmetries |
| `bridge.live_catalog_scanner` | `scan_live_catalog` | Strict read-only (`?mode=ro`) 3-venue open-event catalog scanner discovering Range-vs-Above ladders, staggered-deadline calendar ladders, US-executable `KALSHI` × `PMUS` pairs, and `executable=False` `PM_INTL_SIGNAL` pairs |
| `cross_asset.separate_pq` | `mean_es_exact`, `model_free_option_es_bound`, `forward_centered_binomial_put`, `adapted_snell_american_put`, `solve_separated_pq_hedge`, `pqd_continuous_mark_es_gain` | Separate-`(P, Q)` exact rational Mean–ES, nonparametric put-strip ES bounds, floor-free binomial & adapted dated American Snell pricing, finite-depth conjugate saddle-point hedges, and exact `O(n_M log n_X)` PQD continuous-mark floors |
| `live.auth` | `load_credentials`, `PolymarketUSSigner`, `KalshiSigner`, `CoinbaseCDPSigner`, `ExecutionMode` | Zero-leak credential loader & cryptographic signers (PMUS Ed25519, Kalshi Ed25519/RSA-PSS, Coinbase CDP EdDSA/ES256 JWT) with hard `PAPER_ONLY` interlock |
| `live.feeds` | `PolymarketUSFeed`, `KalshiFeed`, `CoinbaseFeed`, `PolymarketIntlSignalFeed` | Strictly read-only multi-venue REST & WebSocket connectors: PMUS WS batch L2 snapshots, Kalshi batch books + `cfbenchmarks_value_5hz` real-time settlement index, Coinbase CFM US perps, and hard-locked `executable=False` PM Intl CLOB/clarifications |
| `live.tape` | `LiveTapeRecorder`, `LiveTapeReplayer`, `ThreeClockGuard` | Deterministic append-only SQLite WAL live tape in exact `Fraction` encoding plus 3-clock staleness & cross-leg skew kill switch |
| `live.engines` | `certify_numeric_partition_cluster`, `FinalMinuteSettlementFilter`, `certify_live_calendar_ladder` | Exact tick-discrete `Range`+`Above`+`Kalshi` cross-venue partition certification, 60s CF Benchmarks settlement-average fact-collapse filtration, and live `DatedClashMarket` calendar funding |
| `live.paper_broker` | `PaperTradingBroker`, `GraduationGateReport`, `semarb.live.runner` | Adversarial latency-delayed taker verifier with partial-fill emergency unwinds, FIFO-queue passive MM simulator, hard `PM_INTL_SIGNAL` execution block, and Gate 1–4 readiness scorecard |
| `live.perp_hedger` | `LiveDigitalSurface`, `CoinbaseCFMPerpHedger`, `terms_fair_prob_and_delta` | Live 5Hz EWMA volatility & analytical digital-option delta surface plus US-regulated Coinbase CFM nano perp hedger (`BIP-20DEC30-CDE`, `ETP-20DEC30-CDE`) with exposure floor & pin-gamma anti-churn guards |
| `live.settlement` | `compute_cfbenchmarks_60s_settlement_avg`, `reconcile_expiry_settlement` | Automated post-expiry reconciler settling paper positions against official CF Benchmarks 60s averages and PMUS/Kalshi settlement endpoints |
| `live.streaming_daemon` | `run_streaming_paper_daemon` (`python -m semarb.live.streaming_daemon`) | Continuous multi-WebSocket paper daemon unifying Kalshi (`5Hz BRTI` + books + trades), PMUS (`MARKET_DATA` + `TRADE`), and Coinbase (`BTC-USD` + CFM perps) with live 60s fact-collapse filtration, `MixtureESRMonitor` pullback, and automated settlement |
| `live.options_feed` | `CrossAssetMarketDataFeed`, `LiveOptionChainESReport` | Live read-only FRED Treasury yields (`DGS3MO`) + Massive US OPRA put-strip snapshots (`IBIT`, `SPY`) feeding Wave 3B's exact rational `model_free_option_es_bound` |
| `live.supervisor` | `PersistentPaperLedger`, `run_paper_supervisor`, `scripts/{start,stop,status}_paper_supervisor.sh` | Autonomous multi-expiry rollover paper supervisor (`PAPER_ONLY`), persistent SQLite Gate 2 ledger (`data/paper_ledger.sqlite`), and live Markdown/JSON readiness scorecard (`reports/live_paper_scorecard.{md,json}`) |
| `live.executors` | `UnifiedExecutionRouter`, `LiveRiskController`, `LiveOrderRequest` | Triple-interlocked order routers for Polymarket US (`/v1/orders`), Kalshi V2 (`/trade-api/v2/portfolio/events/orders`), and Coinbase CDP (`/api/v3/brokerage/orders` + live `/preview`), enforcing hard reserve floors, exact NO-collateral accounting, and unconditional `PM_INTL_SIGNAL` blocks |
| `live.lead_lag_bridge` | `PMIntlLeadLagBridge`, `LeadLagDivergence`, `ClarificationAlert` | Strictly read-only (`executable=False`) Polymarket International CLOB lead-lag divergence scanner and live Gamma `/market-clarifications` hash alert monitor |
| `live.unified_engine` | `fast_dual_upper_prune`, `evaluate_unified_opportunities`, `run_unified_continuous_loop` | 10-initiative unified multi-alpha orchestrator combining 0-oracle dual-upper pruning (`< 0.25 ms`), exact FLINT `ClashMarket` arbs, `5m`/`15m`/`1h` 5Hz CF Benchmarks snipes, `PM_INTL` lead-lag, zero-fee maker MM, OPRA tail scaling, and Capital-Velocity ranking |

## Behavior and interfaces

### Exact models and persistent optimization

Every `StandardFormLP` constructor produces immutable `Fraction` coefficients, right-hand sides and costs. Repeated sparse entries are combined, dimensions and row indices are checked, and zeros are removed. A float input denotes its exact binary value. Decimal strings and `Decimal` values specify decimal quantities exactly. Submitted certificate values must already be plain `Fraction` values.

An incremental master keeps one HiGHS instance through both phases and one exact FLINT inverse. Appending a column preserves indices and phase state. Compatible primal, dual and Farkas certificates can survive the append; improving columns are solved from the retained state. Exact pivots update the inverse. Numerical equilibration changes units only for the floating proposal; certificate arithmetic always uses the original rational problem.

### World ownership and fills

Public solving and verification operations no longer accept `oracle=`. They obtain pricing state from the market's immutable graph, and independent verification constructs fresh state. A factual restriction selects rows once and uses that same selection for the graph and its payoff tables.

`OrderBookLadder.evaluate_fills` computes the position and cash paid by a submitted fill plan. `cost(position)` computes the minimum acquisition cost. Certificate verification checks both their agreement and the claimed optimum. Global world membership is enforced inside payoff evaluation. Caratheodory reduction remains an output compression operation; a valid larger support is accepted by the verifier.

### Pricing with limited work

`SemanticFactorGraph.lower_bound` reparameterizes clique costs by separator messages without mutating the graph. Every completed update is an exact feasible relaxation dual carrying its continuation cursor (`PricingBound.cursor`), which callers pass explicitly via `warm_start=` to continue refining across short work budgets. `max_updates` limits refinement work. `time_limit_seconds` is checked between atomic updates and is not a hard real-time guarantee for arbitrarily large rational inputs. Exact global pricing compiles an integer-scaled sparse min-sum variable-elimination plan with automatic Z3 fallback on high-treewidth instances.

`bound_portfolio` additionally requires a valid `feasible_world`, which can be retained from compilation or prior exact pricing. This prevents a contradiction in the factual model from becoming a vacuous profit certificate. Positive certified surplus establishes a profitable fill plan under the stated model. A nonpositive bound can be inconclusive. Pairwise relaxations can retain a gap on cyclic graphs, and global pricing can remain expensive as treewidth grows.

### Temporal and relational semantics

Calendar dates use exact discrete ordinals. Timestamps use exact rational seconds on separate naive and timezone-aware domains. Python temporal values normalize at ingestion. A timestamp can lie between representable Python datetimes; conversion back refuses rounding. Atomic values retain their type domains, and unbounded intervals preserve their declared ordered domain.

Relational constraints remain numerical. Their connected components are keyed by their actual constraints, and immutable revisions share unchanged exact witness computations.

### Execution

Quotes use exact affine price and size bounds. The default policy sizes at the touch subject to funding and adversarial-price constraints. `fixed_size=True` computes an admissible price for the requested size. No universal economic dominance is asserted for either policy.

`PhysicalQueueKernel` takes an explicit `physical_depth_cap`, per-lot cancellation rate, market-order rate, replenishment rate, depth-dependent sweep rates and fixed uniformization rate. The physical capacity is a model assumption. `QueueCancelPolicy.cache_depth` controls eager computation only; valid uncached states are solved under the same process. The policy horizon counts discrete transitions, not elapsed seconds. The old `MonotoneQueueKernel` name remains an alias with the corrected physical parameters; the old independent ahead/behind rates are not retained.

Semantic resolutions split one funded stake between upward and downward streams. Book updates do not multiply semantic evidence, and voided resolutions preserve wealth and funded stake. The detector is an optional execution input: its economic contribution includes profitable fills lost to cancellation.

## Benchmarks

`benchmark_exact_lp.py` compares complete append/solve workloads with rebuilding, including exact verification. `benchmarks/graph_pricing.py` increases grid width and treewidth while retaining an independently derived exact answer. `benchmarks/streaming_quotes.py` benchmarks `PersistentContextualSession` basis-region reuse on 3×3 and 5×5 odd-torus quote streams, frustrated odd-cycle clique merging, and 0-oracle dual-upper pruning. `benchmarks/queue_policy.py` evaluates persistent multi-order hidden-regime FIFO stopping with frozen dev→eval splits, generic mixture likelihood-ratio E-SR, exact Bayesian POMDP comparator, and Brown–Smith–Sun information-relaxation upper bounds. `benchmarks/latent_proposer.py` evaluates Wave 2B's value-trained `RecurrentBracketProposer`, `LearnedRefinementSelector`, and `LearnedBasisRouter` on strictly held-out markets, graphs, and alternating multi-cone quote streams. `benchmarks/rulebook_transfer.py` evaluates Wave 2C's 5-seed zero-shot transfer from external non-prediction-market rulebooks onto completely unseen novel markets, active credible-set phantom-profit filtering, leave-one-domain-out invariance, and `GovernanceWorkspace` incremental amendment invalidation. `benchmarks/wave3a_engine.py` evaluates Wave 3A's dated calendar-arbitrage funding, `F`-adapted dynamic filtration vs. static buy-and-hold, 3-venue 7-way discovery bridge (`KALSHI`/`PMUS`/`PM_INTL_SIGNAL`), combinatorial passive MM, fragility-ordered sequential legging, and early-unwind capital-velocity recycling. `benchmarks/wave3b_cross_asset.py` evaluates Wave 3B's nonparametric model-free option-chain ES bounds, separated-`(P, Q)` vs. naive diagonal finite-depth hedge sizing, floor-free forward-centered binomial & adapted dated American Snell pricing, exact `O(n_M log n_X)` PQD continuous-mark Jensen lift, and read-only live 45k-event 3-venue catalog scanning. `python -m semarb.live.runner` runs a live authenticated multi-venue read-only burn-in and latency-penalized paper-trading session across Kalshi (books + 5Hz CF Benchmarks), Polymarket US (WS batch L2 ladders), Coinbase CDP (spot + US CFM perps), and Polymarket Intl (`executable=False`), recording a replayable SQLite tape and emitting `reports/wave4a_live_burnin.json`. `python -m semarb.live.streaming_daemon --until-expiry` runs the continuous multi-WebSocket daemon across full hourly `BRTI` settlement windows, emitting `reports/wave4b_live_stream.json`. `scripts/start_paper_supervisor.sh` launches the autonomous multi-expiry rollover paper supervisor (`semarb.live.supervisor`), continuously updating `reports/live_paper_scorecard.md` and `data/paper_ledger.sqlite` (check via `scripts/status_paper_supervisor.sh`, stop via `scripts/stop_paper_supervisor.sh`). `python -m semarb.live.unified_engine` runs the Wave 5 10-initiative unified scanner (strictly dry-run by default; requires explicit `--live --confirm-live-capital --profile <conservative|aggressive|moonshot_10x> --hours 8` to arm live orders), and `benchmarks/wave5_8h_projection.py` evaluates 20,000-path 8-hour compounding distributions across risk profiles.

Recorded results are in `reports/`. They are measurements of the supplied computational and execution models. Live profitability still depends on economically correct rulebook compilation, timely market data, available liquidity, realized execution costs, and capital deployment; those inputs are not established by a solver benchmark.
