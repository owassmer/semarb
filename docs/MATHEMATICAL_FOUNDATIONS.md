# Mathematical foundations for funded portfolio decisions

This corpus supplies mathematical specifications and composable certificates for execution
funding, portfolio payoff bounds, robust log growth, and conditioning. The statements separate
three things that an implementation must connect: the governing economic domain, the mathematical
certificate, and the program that checks it.

The economic objective is joint after-cost compound growth subject to solvency at every execution
prefix. A profitable settlement does not pay an earlier margin call. A numerical optimizer's
answer does not certify its own feasibility. A finite collection of payoff observations does not
establish the support of every admissible world. The theorems below make those connections explicit.

## Entry points

| Decision or obligation | Module | Main results |
|---|---|---|
| Fee rounding across an entire order | [FeeAccumulator.lean](../lean/SemArb/World/FeeAccumulator.lean) | `run_accumulator_invariant`, `run_debit_le`, `run_prefix_debit_le`, `run_debit_le_grid_free` |
| Price improvement with heterogeneous binary fee rates | [BinaryFeeBounds.lean](../lean/SemArb/World/BinaryFeeBounds.lean) | `buy_outlay_plus_raw_fee_sum_le`, `sell_outlay_plus_raw_fee_sum_le` |
| Stateful reserves, margin and segregated pools | [ContinuationReserve.lean](../lean/SemArb/World/ContinuationReserve.lean) | `cashPath_funded`, `finiteReserve_le_iff`, `finiteReserve_attained`, `maximal_release` |
| Currency valuation, collateral factors and transfers | [NumeraireBounds.lean](../lean/SemArb/World/NumeraireBounds.lean) | `coupled_support_bounds`, `portfolio_bounds_rescale`, `portfolio_collateral_lower_bound`, `transfer_value_change`, `settlement_replaces_escrow` |
| Partial fills, ticket fees and joint payoff coverage | [PayoffCertificates.lean](../lean/SemArb/World/PayoffCertificates.lean) | `partialFillInfimum_isGLB`, `integer_lot_minimum_isLeast`, `sequential_fill_isGLB`, `world_payoff_lower_bound` |
| Discontinuous piecewise affine payouts | [PiecewisePayoff.lean](../lean/SemArb/World/PiecewisePayoff.lean) | Segment, tail and finite-union infimum certificates |
| Rational LP and integer objective certificates | [LinearCertificates.lean](../lean/SemArb/World/LinearCertificates.lean) | `weak_duality`, `zero_gap_optimal`, `farkas_infeasible_kernel`, `improving_ray_unbounded`, `lattice_gap_optimal` |
| Conditioning calibrated uncertainty | [CredalConditioning.lean](../lean/SemArb/World/CredalConditioning.lean) | `event_support_of_radius`, `conditioned_tv_le`, `conditioned_ball_bound` |
| Certified nonlinear growth and information value | [LogGrowthBounds.lean](../lean/SemArb/World/LogGrowthBounds.lean) | `logSeries_encloses`, `log_enclosure_arbitrary_precision`, `jointLogTangent_affine_identity`, `robust_information_policy_improves` |
| Joint portfolio certificates in the canonical world model | [PortfolioCertificates.lean](../lean/SemArb/World/PortfolioCertificates.lean) | `generated_payoff_certifies_floor`, `credal_lp_log_lower`, `robust_lp_log_upper`, `credal_portfolio_epsilon_certificate` |
| Real probability laws checked with rational certificates | [RealGrowthCertificates.lean](../lean/SemArb/World/RealGrowthCertificates.lean) | Mixed-field duality and real-law robust growth certificates |
| A fully instantiated nonlinear certificate | [PortfolioCertificateControl.lean](../lean/SemArb/World/PortfolioCertificateControl.lean) | Exact lower and upper bounds; `epsilon_optimal` for every feasible quantity |
| Shared execution capacity and redundant quote representations | [LiquidityRepresentation.lean](../lean/SemArb/World/LiquidityRepresentation.lean) | `one_resource_one_capacity`, `cash_aggregate_of_unit_conversion`, `representatives_preserve_prefix_solvency`, `attainable_objective_iff`, `objective_bounds_iff` |

The executable refinement chains are documented in
[ECONOMIC_CERTIFICATES.md](ECONOMIC_CERTIFICATES.md). They connect actual extracted Rust
entry points to source-bound conservation, exact rational log intervals, a two-LP nonlinear
portfolio bracket, and a cash-derived, time-normalized policy bracket. The policy chain
includes every-prefix funding, posting and term identity, fixed-law information consistency,
and the initial/final bias terms in the finite-horizon result. Its production source and
scope compilation obligations remain explicit.

The existing theorem library remains part of the foundation. In particular,
`AsynchronousExecution`, `CollateralNetwork`, `FundedGrowth`, `EndogenousGrowth`,
`CapacityComboVoI`, `SequenceFinancing`, and `CombinatorialDealership` contain the strong-duality,
execution-policy, collateral-network, renewal-growth, semi-Markov, and sequential-learning results.
The new certificates supply concrete mathematical interfaces for using those results.

## 1. Funding every execution prefix

Let `s` retain all facts relevant to subsequent cash and maintenance requirements. A transition
`s → t` posts a signed debit `d(s,t,p)` in each segregated pool `p`. A negative debit is a credit.
The state may include outstanding orders, fees already posted, accumulator residuals, variation
margin, transfers in escrow, and fills received after an order's terminal notification.

A continuation reserve satisfies

\[
R(s,p)\ge0,\qquad R(s,p)\ge d(s,t,p)+R(t,p)
\]

for every possible transition. Telescoping gives, for every finite execution prefix,

\[
\sum_{k<t}d(s_k,s_{k+1},p)+R(s_t,p)\le R(s_0,p).
\]

If initial cash covers `R(s₀,p)`, cash after each prefix covers the remaining reserve and stays
nonnegative. This theorem has no finite-state or finite-horizon restriction. It requires complete
transition coverage: every actual keeper posting and permitted desk action must be represented.

For a declared finite successor list and horizon, the exact least reserve is

\[
R_0(s,p)=0,\qquad
R_{n+1}(s,p)=\max\left(0,\max_{s\to t}\{d(s,t,p)+R_n(t,p)\}\right).
\]

`finiteReserve_le_iff` proves necessity and sufficiency against every prefix of at most `n`
transitions. `finiteReserve_attained` constructs a prefix attaining the reserve for each pool.
If initial cash is smaller, `finiteReserve_insufficient` supplies an insolvent prefix. Different
pools may attain their maxima on different paths; their obligations remain componentwise.

State-dependent maintenance requirements enter through the same reserve calculation. For
maintenance `m(s,p)≥0`, transform each debit to `d+m(next,p)−m(now,p)` and add current maintenance
to the resulting reserve. The path correspondence is proved in both directions. The exact
required initial cash satisfies

\[
M_0(s,p)=m(s,p),\qquad
M_{n+1}(s,p)=\max\left(m(s,p),\max_{s\to t}\{d(s,t,p)+M_n(t,p)\}\right).
\]

`finiteMaintenanceReserve_le_iff` and `finiteMaintenanceReserve_attained` establish least
sufficiency and adverse-path attainment. A zero-cash floor is the special case `m=0`. Positive
cash alone does not establish maintenance: the corpus includes a no-debit transition raising
required margin from 2 to 7, which leaves cash of 3 positive and under-margined.

The distinctions are economically material. A credit of 7 followed by a debit of 10 requires
initial cash of 3. Reversing their order requires 10. A terminal notification followed by a fill
debit of 5 still requires 5 until that posting is accounted for. Neither conclusion can be
derived from terminal net cash alone.

Reserve release is determined by the remaining continuations. The release theorem establishes
how much may leave a pool while every remaining execution prefix stays funded. It does not infer
release permission from a protocol status name.

### Currency valuation and collateral

An FX rate is valuation-currency units per unit of the stated currency. A positive holding uses
the lower rate for its lower valuation; a liability uses the upper rate. Summing those signed
bounds is valid on any coupled rate support. Calling the result the exact minimum additionally
requires that the selected endpoint vector belong to the joint support. Positive numeraire
rescaling preserves value order, solvency inequalities, and value-to-capital ratios.

For a declared linear collateral schedule, the collateral factor is the credited fraction
`1 − haircut`. It discounts positive assets; liabilities remain payable in full. The proof does
not infer a clearinghouse's offsets from the asset values. Each pool's actual maintenance law
still enters the reserve calculation above.

For a transfer of source amount `q` at conversion rate `c`, with valuation rates `rₛ,r_d`, the
exact change in marked value is

\[
q(c r_d-r_s)-f_s r_s-f_d r_d.
\]

At `rₛ=c r_d`, principal is conserved and fees remain explicit. Before the destination credit,
principal is retained once in transit escrow. Settlement replaces that escrow with the credit;
retaining both overstates wealth. Converted total wealth does not fund an empty source pool.

## 2. Order-level fees and price improvement

For fee quantum `τ`, balance quantum `β`, reference principal debits `dᵢ`, actual revenues `vᵢ`,
and raw fees `fᵢ`, the accumulator result requires

\[
f_i\ge0,\quad v_i\ge-d_i,\quad d_i\in\beta\mathbb Z.
\]

Actual revenue need not lie on the balance grid. With the shared order accumulator initialized
at zero, every prefix obeys

\[
D_k\le\sum_{i\le k}d_i+
\left\lceil\sum_{i\le k}\lceil f_i\rceil_\tau\right\rceil_\beta,
\]

and hence

\[
D_k\le\sum_{i\le k}(d_i+f_i)+k\tau+\beta.
\]

The proof carries the invariant that accumulator residual minus cumulative principal improvement
is less than `β`. The grid-free theorem provides the corresponding conservative alternative
when reference principal is not aligned. Both use the actual signed posting recurrence.

For binary payout `F>0`, the raw quadratic fee is

\[
f(q,p,\theta)=\theta q\,\frac{p(F-p)}{F}.
\]

When `0≤θᵢ≤θ≤1`, principal plus fee is bounded at the order's limit under improved execution
prices. The result holds for arbitrary finite fill histories and differing rates on each fill.
The monotonic quantity is combined outlay plus fee; the fee alone need not decrease as price
improves.

These statements are inputs to `Realization/Funding.lean`. Fee schedule definedness, order-domain
admission, and the extracted evaluator's arithmetic-resource conditions remain separate proof
obligations. An uncovered tier is not a zero fee.

## 3. Partial fills, fixed tickets and attainable losses

For complete-fill profit `r`, a nonnegative ticket fee `t`, and a fill fraction `α`, define

\[
f(\alpha)=\alpha r-\mathbf1_{\{\alpha>0\}}t.
\]

Over continuous fractions `0≤α≤1`,

\[
\inf f=\min(0,r)-t.
\]

This is an infimum, and it need not be attained. When `r>0` and `t>0`, increasingly small positive
fills approach `−t`, while the zero fill pays no ticket. Checking only the two endpoints misses
this behavior. A strict threshold breach still has an attainable counterexample, which follows
from the greatest-lower-bound property.

For an order of `N>0` equal executable lots, the actual minimum is instead

\[
\min_{k=0,\dots,N}f(k/N)
=\min\left(0,\min(r/N,r)-t\right).
\]

Zero lots, one lot, or all lots attains it. With `r=1`, `t=0.10`, and five lots, the continuous
infimum is `−0.10`, while the attainable lot minimum is zero. The continuous bound remains safe;
it is not the exact discrete requirement.

The sequential-prefix theorem adds the completed legs' actual profit and fees to the active
leg's partial-fill infimum, then takes the infimum across admissible active legs and worlds.
Completed legs pay their tickets once. The no-fill prefix is included in the zero clamp used
by the checker formulas.

For several payoff components, the sum of componentwise lower bounds is valid on any joint
support. Equality needs joint attainability or independently selectable near-minimizers. Product
support supplies that condition. Distinct coordinate names do not: on `x,y≥0`, `x+y=1`, the two
separate infima are zero while the joint sum is always one. This is a support condition, with no
probabilistic-independence assumption.

Piecewise affine payouts retain actual knot values separately from their one-sided limits.
Open-segment endpoints may supply unattained infima, and tail slope checks must use the declared
underlying domain. On the full line, a nonzero affine slope is unbounded below in one direction.
The piecewise results compose these domains without treating a discontinuity's value as its limit.

## 4. Certifying the entire payoff support

Suppose every admissible payoff vector has a representation

\[
y=\sum_v\lambda_v y_v+\sum_r\eta_r d_r,
\quad\lambda_v\ge0,\quad\sum_v\lambda_v=1,\quad\eta_r\ge0.
\]

For signed inventory `w`, the finite checks

\[
w^\top y_v\ge L\quad\text{for every vertex},\qquad
w^\top d_r\ge0\quad\text{for every recession ray}
\]

prove `wᵀy≥L` throughout that support. Negative inventory and cross-claim coupling remain in the
same inner product. A negative portfolio recession slope produces arbitrarily negative payout.

`generated_payoff_certifies_floor` instantiates this result on the canonical
`admittedByAt(view,asOf,constraints)` history set and constructs `CertifiedFloorAt` after subtracting
the actual certified acquisition cost. It requires an inhabited admitted set and an explicit
coverage proof. It does not promote a sampled list of payoffs into the world's support.

## 5. Exact LP and integer certificates

For

\[
\min c^\top x\quad\text{subject to }Ax=b,\quad x\ge0,
\]

a dual vector satisfying `Aᵀy≤c` proves `bᵀy≤cᵀx` for every feasible `x`. A feasible candidate
with matching objective is optimal. A nonzero gap bounds that candidate's objective loss.
These claims do not require a solver optimality flag or strong-duality assumption.

The runtime Farkas convention is

\[
A^\top y\ge0,\qquad b^\top y<0.
\]

`farkas_infeasible_kernel` proves infeasibility in exactly this convention. The module also proves
the equivalent negated convention. An unboundedness certificate consists of a feasible point
and nonnegative null direction `d` with `Ad=0`, `cᵀd<0`; the theorem constructs a feasible point
below every proposed objective target.

Adding a newly discovered column preserves an old feasible primal by zero padding. It preserves
an old dual exactly when the new reduced-cost inequality holds. A Farkas witness can fail on the
new column even when every old inequality remains valid. Those are the conditions for reusing
certificates during column generation.

For an integer optimization problem whose admissible objectives lie on `qℤ`, a feasible admissible
candidate and valid dual with strict gap less than `q>0` prove exact optimality. Candidate
feasibility is part of the theorem. The lattice test alone is not an integer optimizer.

## 6. Exact certificates for nonlinear joint log growth

For rational `x>0`, let

\[
z=\frac{x-1}{x+1},\qquad
C_n(x)=2\sum_{j=0}^{n-1}\frac{z^{2j+1}}{2j+1},\qquad
R_n(x)=\frac{2|z|^{2n+1}}{1-z^2}.
\]

The kernel-checked enclosure is

\[
C_n(x)-R_n(x)\le\log x\le C_n(x)+R_n(x).
\]

Every endpoint is rational. `Rₙ→0`, so every positive rational tolerance is attained at a finite
order. When `1≤x≤2`, increasing the order contracts the radius by at least a factor of nine.
The range-reduction theorem handles `x=2ᵏy`, including negative integer `k` and the corresponding
endpoint reversal.

Portfolio wealth enters after costs:

\[
X_\omega=\frac{B+\operatorname{PnL}_\omega-\operatorname{cost}_\omega}{B}>0.
\]

For a whole joint law `p` and continuation value `h` in log-wealth units, the objective is

\[
U_p(X)=\sum_\omega p_\omega\bigl(\log X_\omega+h_\omega\bigr).
\]

The rational intervals lift term by term to this objective, preserving all dependence. Their
width is exactly twice the probability-weighted sum of the log radii. Positive mean dollar
return does not imply positive growth: equal probabilities on wealth factors `2` and `1/4` have
mean `9/8` and negative expected log growth, as checked in the corpus.

The tangent inequality

\[
\log X\le\log R+\frac{X-R}{R}
\]

provides an upper certificate. When wealth is affine in portfolio quantities, its exact rational
tangent coefficients are derived by `jointLogTangent_affine_identity`. An LP dual bounds that
linear tangent over the entire declared feasible set. The nonlinear objective remains the
objective being certified.

`credal_portfolio_epsilon_certificate` joins two independent LP certificates:

1. A probability-domain LP covers every law in the declared credal family. Its dual lower-bounds
   the candidate's log utility using the rational log lower endpoints.
2. A portfolio-domain LP bounds the tangent objective under an adverse mixture of whole laws
   belonging to that family.

The resulting lower/upper gap certifies the candidate's growth guarantee within `ε` of every
competing feasible guarantee. The family may be infinite or nonconvex. An adverse mixture need
not belong to a nonconvex family: every guaranteed value is below the expectation under any
mixture of its members. This use of linear expectations does not alter the structural world set
or merge competing contract interpretations.

The real-probability module lifts rational certificates to arbitrary real feasible probability
vectors. Its projected-domain theorem permits slack, transport and other auxiliary LP coordinates
without treating them as additional outcomes. Every law in the real credal family must have a
feasible lift whose specified projection gives its probabilities. Exact arithmetic in the
verifier is not a rationality assumption on the world's probabilities.

The complete real-family bracket uses rational adverse laws with proved membership in that
family. It does not assert that every possible family contains rational witnesses. Any outcome
projection and outer probability or portfolio domain must cover the economic problem to which
the certificate is applied.

The finite-projection objective includes supplied continuation values. The existing
`FundedGrowth` and `EndogenousGrowth` theorems provide the dynamic and time-normalized policy
mathematics; connecting an executable policy to that model remains a separate realization
obligation.

The fully instantiated control has joint probabilities `(1/2,1/2)`, wealth factors
`(1+q,1−q/2)`, and feasible quantity `0≤q≤1`. At `q=1/2`, order-eight rational log intervals and
the portfolio dual give

\[
0.058891517826742299\ldots\le U(1/2),\qquad
U(q)\le0.058891517829481742\ldots\quad\text{for every feasible }q.
\]

The exact rational gap is less than `3×10⁻¹²`. `PortfolioCertificateControl.epsilon_optimal`
proves the all-quantity conclusion. The independent checker also exercises nonstationary tangent
references with both signs of the dual objective.

## 7. Conditioning and information decisions

Let an anchor law `q` give observed event `A` at least mass `m`, and let `TV(p,q)≤d`. Then

\[
p(A)\ge m-d.
\]

Thus `d<m` makes conditioning defined for every law in the prior ball. The sharp finite-law
inequality is

\[
\operatorname{TV}(p(\cdot\mid A),q(\cdot\mid A))
\le\frac{\operatorname{TV}(p,q)}{\max(p(A),q(A))}
\le\frac d m.
\]

The theorem proves both denominators separately and derives the anchor-floor bound. Retaining
the prior radius after conditioning can exclude valid posterior laws. Checking only positive
anchor mass also fails: another law in the ball can assign the event zero mass.

The implementation must state whether its anchors and radius describe prior or posterior laws.
If they are prior laws, event-support checks do not turn unconditional expectations into
conditional expectations. With `q=(7/8,1/8)`, payout `(1,−1)`, event equal to the second outcome,
and zero radius, unconditional expected payoff is `3/4`; conditional payoff is `−1`.
Normalize the anchors and transport uncertainty, or establish that the submitted objects already
describe the posterior. Hard solvency remains a separate check over the full structural support.

A funded information policy is evaluated by its after-cost wealth and continuation under the
same joint law as its baseline. The rational lower bound for the policy must exceed the relevant
baseline upper bound to certify improvement. Uniform paired-law improvement implies robust
improvement.

The opportunity gap supplies a screening ceiling on the value of further information. It does
not establish a lower benefit for a particular inquiry. Paying for an uninformative read that
changes no decision reduces log growth; this is proved directly.

## 8. Roadmap coverage and refinement interfaces

| Roadmap boundary | Mathematical foundation | Evidence or refinement still required |
|---|---|---|
| Foundation / F1 arithmetic | Existing `Realization/Numbers*`; exact rational statements here | Extracted operations satisfy their abstraction and resource predicates |
| B2 cash and custody | Existing `World/Query` cash residual and coverage results; continuation reserves, signed FX valuation and transfer conservation | Each actual posting appears once, keeper history is complete, delayed postings remain represented |
| B3 clocks and scarce resources | Existing `World/Act`, `EndogenousGrowth` and `CapacityComboVoI` | Measured clock bounds, actual rate-limit laws, timing and queue evidence |
| C1 fees and funding | Fee accumulator, binary price improvement, continuation and maintenance reserves | Positive admission, schedule definedness, evaluator and posting refinements |
| C1 payoff and execution certificates | Partial-fill, piecewise-affine, generator/ray and exact LP theorems | Governing support coverage, executable lot domains, exact witness-to-loop correspondence |
| C2 portfolio optimization | Existing joint-growth strong dualities plus rational log, two-LP and real-law certificates | Exact mapping of actual policies, costs, impact and funding constraints into the certified feasible domain |
| C2 information and continuation | Paired information-policy comparisons; existing semi-Markov and VoI theory | Calibrated policy-conditioned joint laws and actual after-cost policy outcomes |
| C3 custody and execution | All-prefix solvency, reserve release and segregated-pool results | Wire/custody state transitions, crash recovery and authoritative venue evidence |
| D1–D4 semantics and governing evidence | Existing `S1` realization, provenance, governance, corpus closure and composition results; payoff coverage bridge | Compiler's factual and governing coverage, source acquisition and settlement correspondence |
| E1–E3 prediction and calibration | Existing `S1` causal isolation and proper scoring; `EndogenousGrowth` sequential evidence; conditioning and real-law certificates | Prospective issuance, calibrated law coverage, measured out-of-support behavior and performance |
| F2 physical scaling | Existing collateral, renewal, semi-Markov and capacity theorems | Actual liquidity, impact, physical latency, authorized capital and reconciled outcomes |

The mathematical statements do not discharge measured outcomes such as latency, settlement
reproduction, or calibration. Conversely, repeated successful replays do not prove an unrestricted
mathematical claim. Each connection has its own explicit obligation.

For incremental semantic maintenance, the existing governance-read and corpus-closure results
should be used directly. An eager update cannot cost only `O(|ΔD|)` when a single changed rule
changes `N` materialized answers; an output-sensitive bound must include the affected work.

## 9. Verification and use

From a configured `lean/` checkout:

```sh
lake build FoundationsAudit
lake env python3 ../tests/mathematics/verify_audit_controls.py
```

From the repository root:

```sh
python tests/mathematics/verify_foundations.py
```

The foundation audit checks every theorem, definition and opaque declaration in the loaded local
dependency graph, rejects custom axioms and `sorryAx`, and requires every foundation module.
The full repository `Audit.lean` continues to enforce complete filesystem inclusion and audit
the extracted kernel. `FoundationsAudit.lean` provides a smaller independently runnable entry
point for the mathematical corpus, including its existing dynamic-growth and semantic foundations.
Its dedicated Lake target builds that dependency graph and audits it without elaborating the
Rust extraction; the full default gate retains the extraction and filesystem checks.
The audit-control runner compiles temporary custom axioms, admitted theorems, definitions and
opaques, and a compiler-backed proof, then requires the audit to reject each. It also checks that
an absent expected module is rejected. These intentionally invalid declarations never enter the
repository's theorem corpus.

The independent Python checks use exact fractions for finite semantic enumerations and a
separate high-precision logarithm for numerical cross-checks. Known false neighboring claims
are included as negative controls. They check that the formal statements describe the intended
economics; the Lean proofs establish the unrestricted statements under their declared hypotheses.

Verification results, source hashes and the exact checked scope are recorded in
[`reports/mathematical_foundations_verification.json`](../reports/mathematical_foundations_verification.json).

The log-series result uses the pinned Mathlib theorem `Real.sum_range_sub_log_div_le` in
[`Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean).
The remaining proofs derive the stated finite algebra, order bounds and path invariants directly
from the definitions and their imported mathematical lemmas.
