# SemArb Proposer Architecture (`rust/proposer`)

This document records the canonical architecture of `rust/proposer`, the untrusted economic search and exact witness-construction engine sitting between the authenticated world view (`exact::view`) + learned canonical realization ($Z^*$, `rust/latent`) and the `#![no_std]` LCF verifier (`exact::certificate`), realizing **all 9.2 proved mathematical pillars** in [`docs/mathematics.md`](mathematics.md) plus all 22 newly proved theorems in [`lean/SemArb/World/Statement.lean`](../lean/SemArb/World/Statement.lean) and [`lean/SemArb/World/Query.lean`](../lean/SemArb/World/Query.lean).

## 1. Governing First Principles

1. **One opportunity set, one compound-growth continuation objective, all five moves.** Static arbitrage, combinatorial dealership & RFQ packaging, passive inventory quoting, liquidity incentive capture, continuous piecewise-affine option/scalar/vertical static replication, self-financing originating-event tranche recycling, cross-pool synthetic & physical treasury rebalancing, and funded `bison-1` / primary-source inquiry are not separate bots. Every candidate across all five `Intent` classes (`Order`, `Cancel`, `Transfer`, `Exercise`, `DeskWork`) competes under one observer-free compound bankroll log-growth objective over segregated pools.
2. **Propose-outside / verify-inside (LCF split).** `rust/proposer` runs in `std` and is **never trusted with money or soundness**. Every emitted witness carries **100% exact `exact::num::Q` and `exact::amount::ScalarExpr` certificates** (zero floats, zero tolerances, zero fallbacks, zero regex, zero closed venue or instrument taxonomies, zero `#[allow(`, zero `.expect(`, zero `unsafe`) that `#![no_std]` `exact::certificate::check` verifies in $O(\text{witness})$ exact rational arithmetic — returning `Established(Checked)`, `Refuted(counterexample ω*)`, or `Rejected`. Every `Refuted(ω*)` drives the proposer's closed CEGIS refinement loop and returns as supervision for $Z^*$.
3. **Both sides of every decision (`[L, U]`).** Every scope proposal produces both an executable lower bound $L$ (canonical one-sided fill plan + exact `exact::amount::ScalarExpr` / non-convex ticket fees + worst-case world) and an independently verified admissible dual upper bound $U$ (`shadow_prices` strictly verified against `sum_w alpha_w Y[w] + sum_r eta_r S[r]`). Positive $L$ licenses execution; $U \le 0$ proves the scope dead in microseconds; gap $U - L > 0$ drives structural refinement or funded inquiry.
4. **Universal closed payoff algebra (zero closed instrument enums).** Every single-underlying claim over $S \in \mathbb{Q}_{\ge 0}$ — calls, puts, verticals, boxes, collars, butterflies, Kalshi scalar linear bands, binaries, digital ranges, capped futures, and **any linear combination thereof** — lives in ONE closed algebraic type `PiecewiseAffinePayoff` with exact $O(\text{knots})$ global infimum verification over ALL uncountably many $S \in \mathbb{Q}_{\ge 0}$.
5. **Exact integer arithmetic all the way down.** Built solely on Lean-proved `exact::num::{Mag, PosMag, Int, PosQ, Q}` and `exact::amount::ScalarExpr` with zero external C-FFI (`highspy`/`flint`/`z3`), zero floating point (including exact arbitrary-precision `mag_isqrt_ceil`, zero-float outward Pinsker `2 d^2 >= rho`, and provably sound exact rational `q_ln_bracket(u)` for $\ln(u)$), and `0` counts across every `denied`, `respelled`, and `by hand` literal check in `.agents/tools/rust_spellings.py`.

## 2. Eight Orthogonal Canonical Modules (Realizing Pillars 1–9.2 + Layer-2 Semantic Bridge + `Statement`/`Query`)

```
rust/proposer/
  Cargo.toml              # depends ONLY on `exact` (strict workspace lints)
  src/
    lib.rs                # Unified exports across all 9.2 pillars + Layer-2 semantic bridge
    qmath.rs              # Total exact::num::Q helpers, wide Mag isqrt_ceil, outward Pinsker (2d^2 >= rho),
                          # exact q_pow_u64, and provably sound zero-float rational q_ln_bracket(u)
    simplex.rs            # Shared Exact Rational LP Engine: RA=0 structural reduction (0-pivot Farkas rays),
                          # Phase-I/II Bland simplex, persistent B^{-1} 0-pivot basis reuse, independent verifier
    bracket.rs            # Pillar 1 + Wave 3A/3B: L2 books with exact::amount::ScalarExpr fees & non-convex
                          # flat_ticket_fee, Tier-1 [L, U] brackets with verified dual shadow prices, CEGIS loop,
                          # dated calendar reinvestment arbitrage, and model-free separate-(P,Q) put-strip ES bound
    replication.rs        # Pillars 1, 7, 9, 9.2: Factor-Graph Min-Sum VE, monotone coordinate-ascent separator
                          # optimizer, world-preserving merge_cliques, ONE universal PiecewiseAffinePayoff algebra,
                          # Top-k/CVaR variable-quantity L2 sub-basket superhedging LP, Joint Acquisition-Packaging-
                          # Collateral Dealership LP (endogenous mu*, lambda*, 3-cycle packing), Order-Polytope
                          # Bernstein-Handelman Positivstellensatz cuts (r^r s^s / (r+s)^{r+s}), Online Dual Mirror
                          # Descent, and Non-Convex RandomSet/PBox Choquet short-basket valuation
    semantic.rs           # Layer-2 Semantic-to-Payoff-Graph Bridge (`PublicationSeam.lean`, `CompilerSoundness.lean`):
                          # compiles structured governing-text & primary-source constraints (`AtMostOne`, `AtLeastOne`,
                          # `CardinalityBounds`, `Implies`, `Equivalent`, `Disjoint`, `ExactSum`, `MonotoneLadder`,
                          # `LinearInequality`, monotone `VoidOrDiscretionAdmitted`) and 3-valued `bison-1`/System One
                          # readings `(p_holds, p_violated, p_not_settled)` into fail-closed exact world sets `Gamma_cert`
                          # (`law_never_shrinks_admitted`), large-n `FactorGraph`s, Tier-1 brackets, Tier-2 credal KR
                          # certificates (zero binary collapse, hard worst-case solvency guard), and funded `VoI_C(Z)`
                          # pre-read inquiry filters pruning dead scopes at $0 API cost
    execution.rs          # Pillars 2, 3, 4, 6, 8, 9.2 + Query.lean §6: Galois-monotone FillInterval O(|I|) joint
                          # cash+inventory worst-case P&L, O(n) exact_proper_subset_min, global n!-optimal fragility
                          # ordering + adaptive recourse, clearing portfolio margin (mutually_exclusive, directional_ladder),
                          # self-financing tranche-chunked recycling, originating-event capacity fixed point C* & whole-
                          # contract round-robin tranche planner ($10 -> $1,000 in 1,003 tranches), canonical 4-account
                          # TreasuryState conservation & anti-Martingale guard, Phase-2 confirmed-release prefix gate,
                          # CFTC-safe disjoint RFQ/passive-exit partition, and all 12 Query.lean segregated-pool Funded checks
    credal.rs             # Wave 1/2A + Pillar 5 + Statement.lean §6: DiscreteLaw, floored GROW e-values, shrunk LR
                          # e-values, Markov/Ville alarm, full-denominator right-censoring Brier bracket, outward Pinsker
                          # + KR credal trajectory transport (Tier2CredalCertificate), opening-time escrowed
                          # FundedTicketLedger (ESREscrowState), exact Brown-Smith-Sun Information-Relaxation dual
                          # upper bound (0-gap exact at V*), Universal Causal Mixture telescoping, and Whittle inventory
                          # next-action quoting with deterministic E-SR toxicity cancel priority
    growth.rs             # Pillars 2, 3, 4, 5, 6, 8: Exact Dinkelbach optimal quote-set fixed point rho*,
                          # Marshall-Olkin common-shock shared-BP renewal & simultaneous-sweep offset maker,
                          # Endogenous Multi-Venue Semi-Markov log-growth LP (rho*, h*(s)) + Davis-Norman transfer
                          # wedge (4.5x two-office teleportation), Unified Non-Atomic Fill-Coupled + Signed Collateral
                          # Strong Minimax LP (static + Cov(phi,Y) - signed shadow carry, cash-releasing exits),
                          # Exact Rational Concave-Log Credal Kelly Hypograph LP (refutes linear-EV over-betting),
                          # joint aggregate-funded multi-pool allocation, counterfactual shadow prices, anti-Martingale
                          # Treasury transfer proposals, and funded Value-of-Information (VoI_C(Z)) DeskWork proposals
  tests/
    controls.rs           # Paired positive execution-completeness & negative wrong-system controls mirroring
                          # Pillars 1–9.2, Statement.lean §6, and Query.lean §6 1-for-1
```

## 3. Verification Standard

Every module ships with independent deterministic verification checks mirroring what `#![no_std]` `exact::certificate` enforces, tested in `tests/controls.rs` by paired positive completeness tests and negative wrong-system controls:
- **Zero-float exactness:** multi-limb `mag_isqrt_ceil`, outward Pinsker `2 d^2 >= rho`, exact rational `q_ln_bracket` (`ln(2)`, `ln(1/2) = -ln(2)`, `ln(9/8)`), exact `exact::amount::ScalarExpr` quadratic rounded fee (`$0.88`), non-convex `$2.00` ticket fee suppressing `$0.18` gross spread;
- **Soundness against forgery:** forged `dual.shadow_prices` rejected, vacuous `Gamma = empty` rejected, unconditioned credal transport rejected, cross-pool subsidy rejected, naive net-hedged async reserves rejected, hedge-breaking cancels rejected, unconfirmed Phase-2 prefix release rejected, overlapping RFQ/passive-exit inventory rejected, unverified Martingale transfers rejected, over-claimed VoI (`> U - L`) rejected;
- **Clauses over claims, ladders & funded VoI (`suite_7`; every case constructed, no reading from a record and no book from a tape):** an 8-leg non-exhaustive basket, carrying the exhaustiveness and void figures of one recorded `bison-1` reply rounded by hand over made-up books, is rejected on BOTH Tier-1 and Tier-2; a made-up 16-leg `MonotoneLadder` collapses to exactly 17 worlds (`O(k^2)`) and a 15-clique `FactorGraph` (monotone pricing gives no bound, while a `+$0.09` inversion is certified identically via LP & `min_sum_ve`); probabilistic cross-venue equivalence obeys `law_never_shrinks_admitted` (Tier-1 = `0`, Tier-2 credal KR enforces hard worst-case solvency + adversarial `p_not_settled` routing); monotone void/discretion widening kills phantom partition arb; unconstrained `n = 20` fails closed on `max_worlds` without truncating `Gamma`; funded pre-read VoI prunes dead scopes at `$0` API cost;
- **Exact Lean structural exploits reproduced bit-for-bit in Rust:** `whole_contract_100x_exact_1003_tranches` (`$10 -> $1,000` in exact `1,003` tranches), `exploit_endogenous_two_office_teleportation` (`4.5x` lift `1% -> 4.5%/step`, `+5.5%` endogenous bias potential, Davis–Norman wedge), `exploit_boolean_3cycle_packing_beats_all_singles_and_pairs` (`+$0.20`), `order_polytope_handelman_exact_sharp_bound` (`1/4`, `4/27`, `27/256`), `counterexample_linear_ev_vs_kelly_log_growth` (`f = 1/2` over `f = 1`), `unified_nonAtomic_collateral_strong_duality` (`Cov(phi, Y)` + cash-releasing exit unlocking `+$13` from `$0` cash), `jointCashInventory_min_exact` (`-$14.90`), `proper_subset_partial_fill_exact` (`-60c` on 7-way), `exact_bss_stopping_upper_bound` (exact 0-gap at `V*`), and `dinkelbach_optimal_quote_set_exact`.
