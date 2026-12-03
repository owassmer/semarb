# Exact semantic arbitrage core

This package prices portfolios over compiled factual worlds and venue settlement intervals, produces exact trade certificates against finite order books, and evaluates funded execution policies. The economic standard for this core is repeatable net executable profit after computation, execution losses, missed profitable fills and capital costs. The supplied components and benchmarks do not yet constitute a calibrated live trading objective.

Inputs are finite admissible-world tables, payoff intervals, and fee-adjusted book levels. The exact optimizer returns a position, a complete fill plan, actual acquisition cash flow, a global payoff bound, and a matching dual price certificate. The relaxation path returns a certified lower bound after a limited number of refinement steps, without waiting for a global solve.

## Installation and verification

Use Python 3.11 or newer. The recorded verification environment uses Python 3.12 and the versions in `requirements-dev.txt`.

```sh
python -m pip install -r requirements-dev.txt
python -m pip install -e .
python -m pytest -q
```

The Lean project is pinned to Lean and Mathlib 4.12.0. From `lean/`, run `lake update`, `lake exe cache get`, and `lake build`. The finite operator fixture can be regenerated from the package root with `python lean/tools/export_tables.py /absolute/path/to/lean`, writing its successful output to `tests/fixtures/lean_tables.json`.

The [validation report](reports/validation.md) records the actual build results, zero-`sorryAx` Lean axiom audit, test results and benchmark observations.

## Core operations

| Module | Operation | Contract |
| --- | --- | --- |
| `epistemic` | `family`, `intersect_observations`, `observation_contains`, `observation_witness` | Typed, exact observation algebra with an actual witness for each supported nonempty domain |
| `epistemic` | `RelationalFacts`, `decide` | Exact relational feasibility with reusable connected components |
| `factor_graph` | `SemanticFactorGraph` | Immutable factual world model and graph-owned pricing state |
| `factor_graph` | `lower_bound`, `branch_and_bound_lower_bound`, `verify_pricing_bound`, `verify_branch_bound` | Exact feasible dual of the pairwise local-polytope relaxation and incumbent-safe branch-and-bound |
| `exact_lp` | `StandardFormLP`, `IncrementalRationalLP`, `solve`, `check_solution` | Canonical rational models with lazy exact basis inversion; exact optimality, infeasibility and unboundedness certificates |
| `contextual_sep` | `separate`, `verify_certificate` | Contextual separation with structural row reduction ($RA = 0$), explicit numeraire, and total signed mass one |
| `clash_duality` | `solve_clash`, `verify_certificate` | Exact finite-book optimum with canonical one-sided fills and globally valid support |
| `clash_duality` | `bound_portfolio`, `verify_portfolio_bound` | Executable portfolio with canonical fills certified by a relaxation dual and a global feasibility witness |
| `execution_guards` | `FundedCredalRiskBudget` | Exact quote feasibility, funded sizing and recovery after a deficit |
| `execution_guards` | `PhysicalQueueKernel`, `QueueCancelPolicy` | Exact finite-step stopping under an explicit physical FIFO model |
| `execution_guards` | `FundedESR`, `DualESRMonitor`, `FundedTicketLedger` | Funded evidence streams with separate clocks, wealth-preserving boundary routing, and opening-time escrow |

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

`benchmark_exact_lp.py` compares complete append/solve workloads with rebuilding, including exact verification. `benchmarks/graph_pricing.py` increases grid width and treewidth while retaining an independently derived exact answer. Its fixed per-run deadline records timeouts explicitly. `benchmarks/queue_policy.py` fixes its model and alarm configuration before generating shared paths, and reports loss avoidance and foregone fill profits separately.

Recorded results are in `reports/`. They are measurements of the supplied computational and execution models. Live profitability still depends on economically correct rulebook compilation, timely market data, available liquidity, realized execution costs, and capital deployment; those inputs are not established by a solver benchmark.
