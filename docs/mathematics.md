# Mathematical contracts

## Exact LP certificates

For the standard-form problem

\[
\min\{c^\top x:Ax=b,\ x\ge0\},
\]

an optimality certificate supplies primal feasibility, dual feasibility
\(A^\top y\le c\), and equality \(c^\top x=b^\top y\). An infeasibility
certificate supplies \(A^\top y\le0\) and \(b^\top y>0\). An unboundedness
certificate supplies a feasible \(x\) and a nonnegative direction \(d\)
with \(Ad=0\) and \(c^\top d<0\). Each claim follows directly by taking
the corresponding inner products. Both the problem data and the submitted
certificate are exact rational values during verification.

Appending a nonnegative variable preserves an existing feasible solution by
padding it with zero. An optimal dual remains feasible exactly when its new
reduced cost is nonnegative. A Farkas vector remains valid exactly when its
new column inequality holds. A feasible improving ray remains valid by zero
padding. These are the reasons retained certificates can avoid reoptimization.

## Complete fills and global payoff support

For instrument \(i\), let \(x^+_{ik}\) and \(x^-_{il}\) be the quantities
filled at its ask and bid levels. The resulting position and acquisition cost
are

\[
w_i=\sum_k x^+_{ik}-\sum_l x^-_{il},\qquad
K=\sum_{i,k}a_{ik}x^+_{ik}-\sum_{i,l}b_{il}x^-_{il}.
\]

Every fill must lie within the submitted book level's capacity. The minimum
book cost \(C(w)\) is an optimization over fill plans; it cannot be substituted
for the cash paid by an arbitrary plan. Under common settlement \(y\), buying
and selling the same instrument at the same settlement price yields identical
net payoff \((B - S)y\), so opposing fills do not change settlement algebra;
however, canonical one-sided fill plans prohibit simultaneous positive ask and
bid quantities on the same book to eliminate unnecessary gross turnover. The
optimum certificate checks \(K=C(w)\), canonical one-sided fills, independently
recomputes the global payoff bound and verifies equality with the dual value.

Every world used for payoff evaluation or a supporting measure must satisfy
all clique constraints. Local validity in the instrument's own clique does
not establish global admissibility.

If there are \(n\) instruments, Caratheodory's theorem permits a dual price
in the payoff hull to be represented using at most \(n+1\) realized payoff
points. This is an existence and compression result. Feasibility and matching
objective values establish validity regardless of whether a supplied support
has already been compressed.

## The numeraire

The contextual master uses

\[
N_b(\nu)=\inf\{\mathbf1^\top\mu^-:
P(\mu^+-\mu^-)=\nu,
\mathbf1^\top(\mu^+-\mu^-)=1,
\mu^\pm\ge0\}.
\]

Its dual is

\[
\sup\{-u^\top\nu-u_0:
0\le(P^\top u)(\omega)+u_0\le1\quad\forall\omega\in\Omega\}.
\]

The scalar \(u_0\) is a bond that costs and pays one. A normalized clique
makes the mass row redundant. The bond can be absorbed into the coefficients
of that same normalized clique, preserving both payoff and price. Redundancy
preserves the optimization value; it does not require a solver to choose an
identical basis or witness.

Any quoted clique whose total differs from one contradicts the mass row.
This gives a zero-payoff complete-set Farkas portfolio with negative cost.
Equal clique totals alone do not establish a global nonnegative extension.

Every admissible world column \(A_\omega\) also satisfies structural linear
identities \(R A_\omega = 0\) independent of which columns are generated:
clique normalization sums equal the mass row, and overlapping cliques agree on
shared-variable marginals. If \(R b \ne 0\), the violated row of \(R\) yields
a zero-payoff Farkas ray in zero LP solves (once factual feasibility
\(\Omega \ne \emptyset\) is confirmed). If \(R b = 0\), solving over a full
row-rank subset of rows and zero-padding the dual preserves the exact primal
set, dual feasible set, and certificate validity.

Over the nonempty finite factual world set,
\(N_b(\nu)=0\) exactly when \(\nu\) is the marginalization of a probability
measure. General strong duality in `EReal` (covering both finite optima and
infeasible instances) is formally proved with zero `sorryAx` in
`lean/SemArb/ContextualArb.lean` (`theorem_9_2_strong_duality_ereal`), and
general Fenchel clash superhedging strong duality is formally proved with zero
`sorryAx` in `lean/SemArb/NormativeClash.lean`
(`theorem_10_5_clash_superhedging_duality`).

## Certified relaxation bounds

For a clique-additive objective \(\sum_k\psi_k(\omega_{C_k})\), give each
overlapping clique pair a rational separator message. Add that message to
one clique and subtract it from the other. The two contributions cancel in
every global world. If \(\widetilde\psi_k\) are the reparameterized costs,

\[
L=\sum_k\min_{x\in\Omega_k}\widetilde\psi_k(x)
\le\min_{\omega\in\Omega}\sum_k\psi_k(\omega_{C_k}).
\]

Thus every finite message vector is a feasible dual certificate. Verification
reconstructs the messages and clique minima directly. It does not need a
solver status or a purported optimal world.

For one separator assignment let \(l_a,r_a\) be its two current
min-marginals. Where both sides admit the assignment, transferring
\((r_a-l_a)/2\) equalizes them. Put
\(h=\tfrac12\min_a(l_a+r_a)\) over common assignments. Where only one
side admits an assignment, transfer enough to bring that side's min-marginal
to \(h\). The new sum of the two clique minima is
\(\min_a(l_a+r_a)\), which is at least their previous sum. This proves
monotonicity of each completed coordinate update, including unequal local
supports. If the common support is empty, the two cliques already prove
factual contradiction.

A retained continuation state (`PricingBound`, passed explicitly via
`warm_start`) ensures repeated short refinement calls eventually visit every
separator without mutating `SemanticFactorGraph`. A finite work budget always
leaves a valid bound. Soundness of local separator-message reparameterization
is formally proved in `lean/SemArb/ContextualArb.lean`
(`pricing_bound_reparam_exact`, `pricing_bound_sound`). When branch-and-bound
splits variables under a finite node budget, the certified global lower bound
is \(L = \min(U, \min_{b \in \mathcal{O}} L_b)\), combining the best valid
incumbent value \(U\) across pruned/exact leaves with the minimum open-leaf
relaxation bound. For bounded-treewidth graphs, exact pricing compiles a sparse
integer-scaled min-sum variable-elimination plan with an exact rational check
and automatic fallback to Z3 when intermediate tables exceed the budget.

## Quote admissibility and recovery

Reserved equity is a concave piecewise-affine function of inventory. At a
fixed positive size, the funding constraint is affine in quote price and can
be solved directly; at a fixed price, at most one inventory-sign breakpoint
is needed to determine the admissible size range. Tick rounding is applied
once in the conservative direction.

These inequalities determine the feasible quote set. The execution policy
chooses within it. Touch priority is a policy choice whose profitability
depends on fill dynamics and opportunity cost, not a consequence of funding
feasibility alone.

After a band shock, a fully funded resulting state remains admissible. While
the reserve remains depleted, an admitted recovery fill must leave reserved
equity at least at its pre-fill value and actual equity at least at the
smaller of its pre-fill value and the original floor. Inventory direction is
not a substitute for these financial inequalities. Band updates report new
or worsening actual deficits; improving updates remain usable during recovery.

## FIFO stopping

A physical queue state is \(Q\) lots ahead, one resting lot of our own, and
\(L-Q-1\) lots behind. Independent per-lot cancellation determines the two
cancellation rates. A fixed uniformization rate must dominate total event
intensity throughout the explicitly capacity-limited model. Replenishment
is blocked at that physical capacity, independent of memoization coverage.

The stopping value satisfies
\(V_t=\max(0,\mathbb E[\text{hold payoff at }t])\), with cancellation and
unfilled expiry valued at zero. The physical coupling establishes stochastic
monotonicity in queue quality, so the retaining region at fixed depth has a
queue-position boundary. Exact Bellman recursion determines the policy and
counts profitable fills forfeited by cancellation.

With \(H\) discrete transitions remaining, an ordinary fill needs \(Q\)
queue advances and a subsequent fill transition. If each transition advances
the queue by at most one lot, \(Q\ge H\) makes ordinary fill unreachable.
Nonpositive informed-fill payoffs then give value zero. This boundary is
about transition count; it is not a statement about a fixed wall-clock
deadline for a continuous-time process.

## Funded evidence streams

With predictable nonnegative stake \(w_n\), a settled update is
\(R_n=(R_{n-1}+w_n)E_n\) and \(S_n=S_{n-1}+w_n\). A voided update changes
neither. Under the common-filtration conditional e-factor/refund condition,
\(R-S\) is a supermartingale. Sums of such processes remain supermartingales;
independence between streams is unnecessary.

Splitting one semantic stake equally between the two directional detectors
preserves total funded semantic stake. At degenerate credal boundaries
(\(p_{\mathrm{hi}} = 1\) or \(p_{\mathrm{lo}} = 0\)), new stake is routed
strictly to active directions while leaving inactive-direction wealth
untouched. For overlapping asynchronous tickets, `FundedTicketLedger` reserves
\(r_k\) from available settled wealth and commits fresh funding \(w_k\) at
ticket opening (\(c_k = r_k + w_k\)), separates gross funding \(G\) from
completed stake \(S\), retains \(G\) upon refund (returning only \(r_k\) to
available wealth), and triggers alarms strictly on available settled wealth
(formalized in `lean/SemArb/ExecutionGuards.lean`, `ESREscrowState`). Updating
the aggregate alarm after both directions settle avoids an artificial
intermediate decision. Separate book and semantic clocks prevent one stream's
updates from multiplying the other's accumulated evidence. Cash conservation
alone does not establish a uniform post-change detection-delay bound or a
positive economic contribution from using the detector as an execution gate.

## Wave 2A primal–dual brackets, basis reuse, and information-relaxation bounds

- **Primal–dual brackets & Tier-1/Tier-2 admissibility (`clash_duality.py`):**
  Any globally admissible world-box mixture \(p=\sum_j\alpha_j y_j\in P_N\)
  yields an exact rational upper bound \(U(p)=C_t^*(p)\ge V_t^*\) checked in
  zero global oracle calls (`DualUpperCertificate`), proved in
  `lean/SemArb/NormativeClash.lean` (`primal_dual_bracket_sound`). Paired with
  an executable `PortfolioBound` lower bound \(L\), the bracket \([L, U]\)
  supports immediate execution, provable pruning (`U <= prune_threshold`), and
  gap-guided refinement. `classify_action` separates Tier-1 certified arbitrage
  (\(\underline{\pi}_t(w) > 0\)) from Tier-2 risk-budgeted statistical actions
  whose worst-case drawdown fits inside `FundedCredalRiskBudget`.
- **Certified basis-region reuse & clique merging (`contextual_sep.py`, `factor_graph.py`):**
  On a fixed graph \((A, c)\), any globally optimal reduced basis \(B\) retains
  a fixed dual \(y=B^{-\top}c_B\) feasible over all worlds. Under a new
  structurally consistent quote vector \(b'\), checking \(x_B'=B^{-1}b'_{\mathrm{red}}\ge0\)
  certifies optimality in zero oracle calls and zero LP solves
  (`PersistentContextualSession`). When cyclic local-polytope gaps survive
  pairwise message passing, `merge_cliques` and `propose_merges` join frustrated
  clique regions into exact world-preserving higher-order factors ranked by
  bound gain per second.
- **Mixture likelihood-ratio E-SR & Brown–Smith–Sun duality (`execution_guards.py`):**
  Shrunk likelihood-ratio e-values \((1-\eta)+\eta\,p_1/p_0\) have null
  expectation \(\le 1\) (`lean/SemArb/ExecutionGuards.lean`,
  `likelihood_ratio_evalue_valid`) and combine additively across a finite
  alternative bank in `MixtureESRMonitor`. For finite-horizon stopping, exact
  conditional-expectation martingale penalties generate valid Brown–Smith–Sun
  information-relaxation upper bounds (`info_relaxation_weak_duality`,
  `exact_bss_stopping_tree`, `bss_stopping_path_bound`) achieving exact
  pathwise zero-variance equality when evaluated at \(V^*\).

## Wave 2C universal rulebook compilation, amendment monotonicity, and active disagreement

- **Universal Rulebook IR and grounded `N4` compilation (`semarb/compiler/ir.py`, `compile.py`):**
  Governing rules from any domain (prediction markets, ISDA credit definitions,
  SEC/M&A covenants, exchange settlement manuals, statutory/CFR amendments)
  compile to finite `FactVar` schemas (booleans, enums, exact rational/date
  ordered buckets), `ClauseExpr` trees over `op_norm`, `override`, `guard`, and
  acyclic cross-section references, and exact `ClashMarket` payoff intervals
  \(I_i(\omega)=\phi_i(\rho_i(R_i(\omega)))\). Content-hashed transitive
  dependency closures enable `GovernanceWorkspace` to recompile only the minimal
  invalidated contract set upon any `AmendmentPatch`.
- **Formal invariance and widening monotonicity (`lean/SemArb/CompilerSoundness.lean`):**
  1. `equivalent_programs_equal_arb`: world-by-world payoff-equivalent programs
     induce identical credal polytopes \(P_N\) and identical primal/dual
     arbitrage values in `EReal`.
  2. `payoff_widening_monotone`: widening world payoff boxes
     (\(I_1(\omega)\subseteq I_2(\omega)\)) enlarges \(P_N\) and monotonically
     decreases both primal and dual arbitrage values.
  3. `world_widening_monotone`: embedding a restricted world set
     \(\Omega_1\hookrightarrow\Omega_2\) (retracting an over-restrictive factual
     assumption) enlarges \(P_N\) and monotonically decreases both primal and
     dual arbitrage values.
  4. `cross_eval_phantom_profit_bound`: a single distinguishing witness world
     \(\omega^*\) under true specification \(\text{specs}_2\) upper-bounds
     every valid surplus certificate for portfolio \(w\); whenever
     \(\underline{\Pi}_{\text{specs}_2}(w;\omega^*)-C(w)<0\), no positive
     riskless profit certificate exists under \(\text{specs}_2\).
- **Active decision-consequential disagreement (`semarb/compiler/disagreement.py`):**
  Given competing candidate models \((P_1,\Omega_1)\) and \((P_2,\Omega_2)\),
  exact cross-certification computes \(\underline{\pi}_{P_2}(w_1^*)\) and
  \(\underline{\pi}_{P_1}(w_2^*)\), isolating exact phantom-loss exposure
  \(\max(0,-\underline{\pi}_{P_2}(w_1^*))\) and surplus erosion. `screen_candidate_beam`
  screens every plausible rival in the extractor's posterior credible set and
  emits prioritized `SourceInquiryTicket`s strictly when exact economic impact
  exceeds `materiality_threshold`, skipping provably immaterial ambiguities.

## Wave 3A dated calendar funding, dynamic filtration arbitrage, and execution control

- **Dated calendar-arbitrage funding (`semarb/dynamic/dated_filtration.py`):**
  Under 100% zero-yield collateral on nested events \(E_1 \Rightarrow E_2\)
  settling at \(T_1 < T_2\) with state-contingent reinvestment \(R_{12}(\omega) > 0\),
  early NO collateral \(c_{\mathrm{NO1}} = 1 - b_1\) and late YES \(c_{\mathrm{YES2}} = a_2\)
  satisfy terminal payoff \(n R_{12}(\omega)\mathbf{1}_{E_1^c} + y\mathbf{1}_{E_2} \ge 1\)
  at \(y = 1, n = 1/\inf_{\omega: E_2(\omega)=0} R_{12}(\omega)\), certifying
  positive funded NPV whenever \(c_{\mathrm{NO1}}/\inf_{E_2=0} R_{12} + c_{\mathrm{YES2}} < d_{02}\)
  (formalized in `lean/SemArb/DynamicFiltration.lean`, `dated_calendar_funded_npv_sound`).
  Signed perpetual swaps (with periodic funding accrual) and atomic multi-leg
  OPRA Complex Order Books (COBs) enter the same exact rational LP, while
  non-executable signal venues (`PM_INTL_SIGNAL`) are hard-restricted to
  \(w_i \equiv 0\) (`executable_subset_monotone`).
- **Dynamic fact-collapse filtration arbitrage (`FactCollapseFiltration`):**
  Lifting static portfolios to \(\mathcal{F}\)-adapted strategies
  \(\theta = (\theta_0, \{\theta_t(A)\}_{A \in \mathcal{F}_t})\) over a finite
  refining filtration yields exact zero-gap duality against a Consistent Credal
  Martingale System \((Q^*, \{p^*_A\})\) whose conditional conjugate sum
  \(\sum_A Q^*(A) C_A^*(p^*_A)\) equals optimal dynamic surplus
  (`dynamic_filtration_weak_duality`, `dynamic_dominates_static`), unlocking
  adapted dynamic Dutch books and cross-instrument equalizers even when every
  static time slice is individually arbitrage-free.
- **3-venue 7-way bridge & execution control (`venue_discovery.py`, `combinatorial_mm.py`):**
  Pools order-symmetric 7-way entailment distributions geometrically and screens
  every rival relation carrying \(\ge 5\%\) mass plus venue dispute-clause
  asymmetries before certifying fills; couples discovered clusters to exact
  cross-contract shadow quoting (`CombinatorialMarketMaker`), fragility-ordered
  partial-fill legging with emergency unwind (`SequentialLegger`), and exact
  early-unwind capital-velocity recycling (`CapitalVelocityAllocator`).

## Wave 3B separate-\((P, Q)\) cross-asset risk transfer, option-chain bounds, and PQD floors

- **Model-free option-chain Expected Shortfall bound (`semarb/cross_asset/separate_pq.py`):**
  Under any physical law \(P\) and option-pricing law \(Q\) satisfying a
  Radon–Nikodym ceiling \(\|dP/dQ\|_\infty \le \bar{\Lambda}\) and tail level
  \(\beta = 1 - \alpha \in (0, 1]\), every dual-feasible tail allocation
  \(r \in \mathcal{R}_\beta(P)\) satisfies
  \[
  \sum_\omega r(\omega)(S_0 - S_T(\omega))
  \le (S_0 - K) + \frac{\bar{\Lambda}}{\beta}\sum_\omega Q(\omega)(K - S_T(\omega))_+
  \]
  for every strike \(K\), yielding the exact rational nonparametric put-strip
  upper bound `model_free_option_es_bound` (formalized in
  `lean/SemArb/CrossAssetRisk.lean`, `model_free_option_es_bound`) with zero
  Black–Scholes or jump-law assumptions.
- **Separated-measure \((P, Q)\) saddle-point hedge sizing & finite-depth conjugate duality:**
  Maximizing worst-case Mean–ES improvement
  \(\max_{h}\min_{(P,Q)\in\mathcal{P}\times\mathcal{Q}}
  [\rho_\eta(\ell_0(Q);P) - \rho_\eta(\ell_0(Q)+C(h)-Hh;P)]\)
  over finite-depth order books \(C(h)\) via exact rational Rockafellar–Uryasev
  LP (`solve_separated_pq_hedge`) pairs primal fills with an independent
  finite-depth conjugate dual upper certificate
  \(\sum_m \alpha_m(\rho_m - u_m^\top\ell_{0,m}) + C^*(\sum_m \alpha_m H^\top u_m)\)
  attaining exact zero duality gap (`finite_depth_conjugate_hedge_upper`) and
  eliminating the sizing/value overstatement of naive diagonal \(Q = P\)
  optimization.
- **Floor-free binomial calibration, adapted dated American Snell, and survival odds:**
  `forward_centered_binomial_put` eliminates CRR artificial volatility floors
  using direct-`exp` nodes (\(-K\,\mathrm{expm1}(\cdot)\)) and coherent
  continuous-American zero-volatility clamping. Before an event revelation time
  \(t_{\mathrm{rev}} > 0\), `adapted_snell_american_put` enforces
  nonanticipative exercise
  \(\max(e_0, \sum_\omega Q(\omega)V_1(\omega)) \le \sum_\omega Q(\omega)\max(e_0, V_1(\omega))\)
  (`adapted_snell_le_clairvoyant`), removing clairvoyant per-world averaging
  bias; `survival_deadline_odds` computes exact hitting-time survival updates
  \(Q(\text{event}\mid\tau > t) = q(1-F(t))/(1-qF(t))\).
- **PQD hinge submodularity & exact \(O(n_M \log n_X)\) continuous-mark integration:**
  Because the tail-excess kernel \(f(x, y) = (x + c - hy - t)_+\) is submodular
  for every \(h \ge 0\) (`pqd_submodular_step_inequality`), conditional
  independence \(X \perp H \mid W\) supplies the sharp conservative lower bound
  over all Positively Quadrant Dependent escalation couplings. Evaluating
  `pqd_continuous_mark_es_gain` via sorted-prefix product-profile integration
  eliminates finite-permutation concavity bias and isolates the Jensen ES lift
  from marking/unwinding continuous pre-settlement contracts \(V_H \in [0, 1]\)
  relative to noisy binary expiry settlement.
