# Wealth tests, settlement envelopes and conditional-law certificates

This mathematical package establishes the conditions under which transaction-cost wealth,
graded threshold settlements and a calibrated physical path law can support exact decisions.
It contains complete analytical proofs, three Lean modules for finite certificate implications,
and a rational reference checker for mixed binary/graded settlement subhedges.

The distinction throughout is between the governing cash-flow worlds, the physical law over
those worlds, and the executable native act. A probability calculation does not remove a
governing world, free a reserved dollar or identify an otherwise unlinked fill.

## Results and complete proofs

| Mathematical result | Established statement | Complete proof |
| --- | --- | --- |
| Transaction-cost wealth test | An observed nonnegative liquidation mark dominated by physical-null shadow wealth is an e-process when initial capital and external flows obey the stated inequalities. The observed mark need not be a supermartingale. | [Wealth tests and fee reserves](mathematics/transaction_cost_eprocesses.md) |
| Conservative transfers | Acquisition-value initialization, lower-mark deposit scaling and upper-mark withdrawal scaling preserve the normalized supermartingale, with separate withdrawal solvency and positive denominators. | [Wealth tests and fee reserves](mathematics/transaction_cost_eprocesses.md) |
| Binary threshold bounds | Integer inclusion-exclusion replication and sorted sharp marginal bounds, including attaining dependence structures. | [Threshold settlement](mathematics/threshold_settlement.md) |
| Graded and floored upper envelope | The binary sharp upper envelope remains exact for graded top-k products and a final floor by a reciprocal-integer quantum. | [Threshold settlement](mathematics/threshold_settlement.md) |
| Mixed graded/binary lower oracle | Complete nonnegative-slope affine certificates using rational integer powers, signs, zero strata and the unit-payout endpoint. Boundary mean coordinates must first be eliminated for moment-value duality. | [Threshold settlement](mathematics/threshold_settlement.md) |
| Symmetric lower envelope | Exact fixed-total minima and their convexification give the sharp diagonal unrounded lower expectation. For three legs and two retained factors, the half-valued mean gives 2/9. | [Threshold settlement](mathematics/threshold_settlement.md) |
| Soft-box entropic fitting | Exact finite KL dual including the interval support function; a rational reference law and logarithm enclosures suffice for a checked lower certificate. | [Robust factor laws](mathematics/robust_factor_laws.md) |
| Distributionally robust utility | Universal inner inequalities imply transport lower certificates; actual feasible transport plans imply upper certificates. Positive-radius strong duality and zero-radius boundary cases are treated separately. | [Robust factor laws](mathematics/robust_factor_laws.md) |
| Transition-law transfer | One simultaneous coverage event for the relevant physical path laws transfers to every measurable source-bound payoff map. L1 composition, KL composition, digital discontinuities and anti-concentration have distinct premises. | [Robust factor laws](mathematics/robust_factor_laws.md) |
| Common inference engine | Semiring elimination is exact with the required factorization and decomposition. Truncated count polynomials retain a separate normalizer; width and coefficient costs remain explicit. | [Semiring inference](mathematics/semiring_inference.md) |
| RFQ and queue inference | Exact labels are constant on public-observation fibres. Source-defined execution indicators can identify a subset; timing correlations and aggregate queues generally leave several compatible histories. | [RFQ inference and payoffs](mathematics/rfq_inference_and_payoffs.md) |
| Inventory valuation and legal differences | Log marginal prices use one positive inventory-weighted density; reserves are subadditive; pathwise payoff dominance creates an executable nonnegative trade only after complete costs and native funding are covered. | [RFQ inference and payoffs](mathematics/rfq_inference_and_payoffs.md) |

## Mechanized scope

`lean/SemArb/CpsWealth.lean` proves finite optional stopping and Ville bounds for a dominated
process; whole-act cost and liquidation/acquisition inequalities; conditional market and maker
steps; conservative transfer normalization; fee-prefix funding implications; and several exact
counterexamples. Its diffusion lemmas prove the drift inequalities. The stochastic-calculus
extension is an analytical proof in the corresponding note.

`lean/SemArb/ThresholdCombo.lean` proves the general integer hit-count identity, polynomial
updates and low-degree equivalence under multiplication and addition, the nonnegative
integer-power certificate, finite-product McCormick inequality, the three-variable tangent
family and finite-law envelopes. The full extremal-coupling, ordered-log-simplex and moment
duality arguments are proved analytically in the settlement note.

`lean/SemArb/FactorCertificates.lean` proves normalization/support, the scalar box Fenchel
inequality, relative-entropy nonnegativity, the full rational-reference soft-box lower
certificate, transport lower bounds, arbitrary finite-horizon L1 composition including initial
error, and deterministic payout contraction. It does not infer that a fitted model contains
the true physical law.

These modules are imported by `lean/SemArb.lean`; the ordinary full gate audits every local
declaration and filesystem module. The analytical proofs are not described as fully mechanized
by these modules.

The rational reference checker is deliberately separate from production admission:

```sh
python3 tests/mathematics/check_threshold_certificate.py
```

It checks the complete mixed-box affine conditions with exact fractions. Positive controls,
known-invalid intercepts with actual violating payouts, the even-power sign failure and the
omitted-zero-stratum failure accompany independent payoff evaluations. Finite test counts
do not establish a universal inequality; the oracle proof does.

## Certificate interfaces

Every economic use must bind the source-defined payoff and exceptional branches, native
coordinate dictionary, evidence cut, physical-law identity, actual numeraire and execution
prefix. The producer may use numerical optimization; the checked result must retain those
bindings and the following witnesses:

- A wealth test carries the physical null, conditional price/execution model, conservative
  marks, initial capitalization and separately identified external transfers.
- A threshold subhedge carries the binary/graded partition, retained-factor count, actual
  final settlement quantum, sorted rational slopes and intercept. Its checker includes signs,
  every active stratum and the unit-payout endpoint. Exceptional settlement branches need
  their own coverage.
- A KL fitting bound carries rational multipliers and a positive reference law, with
  logarithm intervals proving every lower inequality. A feasible candidate gives its upper
  bound.
- A transport bound carries a nonnegative multiplier and universal source-world inner
  bounds. An upper witness is an actual feasible transport, not an unattained boundary
  minimizer. Radius zero is handled by the known reference law where the dual theorem does
  not apply.
- A transition transfer carries one simultaneous confidence event for persistent relevant
  path laws. A new payoff can reuse that event; a new state, action, source coordinate or
  uncovered horizon cannot be assumed covered.
- An inference certificate carries factor scopes, domains, bags, separators and running
  intersection, plus the chosen carrier's semantic and numerical obligations. An approximate
  high-width calculation returns a checked enclosure.

Hard native funding remains a separate universal statement about every admissible prefix.
The exact-only decision returned by `desk::decide_view` remains available independently of an
optional assessed joint law. Neither statistical evidence nor these mathematical identities
supplies a production continuation model by itself.

## Findings that change the proposed universal claims

The proofs give direct counterexamples to bid-inventory normalization, a pricing-measure
wealth test relabeled as physical inference, an arbitrary deterministic whole-wealth
Sharpe deflator, a binary lower hedge applied to graded payouts, unrestricted use of a
floored closed biconjugate at boundary means, a zero-radius digital transport dual,
conditional independence inferred from component marginals, polynomial complexity for
arbitrary-width factor graphs, and exact signed-interval semiring elimination.

They also separate identifiable RFQ status from inferred fill price/size, economic payoff
collapse from usable collateral release, reserve coverage from fee-law conformity, and
calibration on a finite feature basis from coverage of an entire conditional path law.
The cited primary literature supplies established antecedents; no priority claim or universal
latency, information or capital multiplier is asserted.
