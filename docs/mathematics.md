# Mathematical contracts

## The canonical realization \(Z^*\)

The state every funded decision is read from has a definition and theorems of its own. They are
machine-checked in [`S1/CanonicalRealization.lean`](../../s1-lab/formal/lean/S1/CanonicalRealization.lean)
(with [`Proportionality.lean`](../../s1-lab/formal/lean/S1/Proportionality.lean) and
[`WorldConservativity.lean`](../../s1-lab/formal/lean/S1/WorldConservativity.lean) for the last two
rows below), and the ledger of all of them is
[`GAP1_CANONICAL_JUDGMENT.md`](../../s1-lab/formal/lean/GAP1_CANONICAL_JUDGMENT.md).

**Definitions.** A world-system is a set of worlds \(W\), updates \(U\) with
\(\mathrm{step}:W\times U\to W\), and queries \(I\) with \(\mathrm{obs}:I\times W\to Y\). Two worlds are
behaviorally congruent when every query agrees after every sequence of updates:

\[
w_1\sim w_2\iff\forall\,\vec u\in U^*,\ \forall i\in I:\quad
\mathrm{obs}_i(\mathrm{step}^*(w_1,\vec u))=\mathrm{obs}_i(\mathrm{step}^*(w_2,\vec u)).
\]

A realization is a state space \(Z\) with three maps, \(\mathrm{encode}:W\twoheadrightarrow Z\),
\(\mathrm{step}_Z:Z\times U\to Z\), and \(\mathrm{read}_Z:I\times Z\to Y\), that is

- **equivariant:** \(\mathrm{encode}(\mathrm{step}(w,u))=\mathrm{step}_Z(\mathrm{encode}(w),u)\), and
- **faithful:** \(\mathrm{read}_Z(i,\mathrm{encode}(w))=\mathrm{obs}_i(w)\).

\(Z^*=W/{\sim}\) with the induced maps is the canonical realization.

| Result | Statement | Declaration |
|---|---|---|
| Terminality | Every realization maps onto \(Z^*\) by a structure-preserving surjection, and that map is unique. Any two terminal realizations are uniquely isomorphic, so \(Z^*\) is the same object from every encoding. | `canonicalTerminal`, `terminalUniqueIso` |
| Equivariance is a separate requirement | An encoding can answer every query on the present world exactly and still admit no transition map: a state that drops what an update will reveal fails on that update. | `nonEquivariantFailsOnUpdate` |
| Sufficiency for every decision at once | If \(Q=K\circ P\), every decision rule on \(Q\) is matched in Bayes risk on \(P\) under every prior and every loss. With a recovery channel the two are equivalent. A strict coarsening of an informative channel raises minimum risk. | `blackwellGarblingDominance`, `syntheticSufficiencyBlackwellEquiv`, `strictCoarseningLosesBlackwell` |
| Extra distinctions cost | A predictor that varies on a fiber of the minimal sufficient quotient with positive mass has strictly higher Brier risk than its fiber average, and a state finer than the quotient carries strictly more entropy. | `raoBlackwellStrictGaugePenalty`, `shannonChainRuleGauge` |
| Independent mechanisms on orthogonal coordinates | Total correlation is zero exactly for a product law. Off-diagonal Fisher coupling strictly inflates the variance bound of each coordinate. A local intervention in oblique coordinates moves every coordinate. | `watanabeTotalCorrelationNonneg`, `fisherSchurComplementStrict`, `obliqueCoordinatesSpreadLocalUpdate` |
| Overlapping continuous states compress further | For two causal states embedded with overlap \(c\in(0,1)\), the entropy of the mixed state is strictly below \(\log 2\), the cost of keeping them sharp. | `quantumCompressionAdvantage` |
| Errors compose additively | Stochastic maps within \(\varepsilon_1\) and \(\varepsilon_2\) of their targets compose within \(\varepsilon_1+\varepsilon_2\) in row \(L_1\) distance, and exact maps compose exactly. | `markovL1Contraction`, `compositionalAbstractionErrorBound` |
| Sources stay addressable | Every encoder that compresses a table of \(N\) binary facts into fewer than \(2^N\) states before the query is known, with every decoder, answers some table and query wrongly. Factoring along the query index answers each one exactly with \(N\) states. | `singlePassCommunicationLowerBound`, `factoredZeroHopExactComposition` |
| Reads leave the state as it was | An instrument that leaves the state undisturbed preserves every readout taken after it. Two disturbing instruments can fail to commute, so the answer to one question then depends on which other was asked first. | `nonDisturbing_preserves_readout`, `disturbingInstrumentsFailToCommute` |

**The instance SemArb realizes.** \(W\) is everything a cash outcome can depend on: the governing and
external corpus \(D_t\), the evidence and admissible interpretations \(\Gamma_t\), the books
\(\mathcal B_t\), and the desk's account. \(U\) is every arrival, revision, and withdrawal of a source,
every book event, fill, and clock tick, and every action of the desk. \(I\) is every query the exact
core of the sections below can pose: the payoff of a portfolio in an admissible world, the funding of
a policy through an execution prefix, the value of a continuation.

**Realization contract for the learned state \(z_t=E_\theta(D_t,\Gamma_t,\mathcal B_t)\).** The theorems
hold exactly of \(Z^*\). A learned state is a realization to the degree it meets the two defining
equations on recorded data, and both are measurable:

1. **Equivariance on the tape.** For a recorded update \(u\) (a listing version, a source revision, a
   settlement, a book event), the state advanced by \(u\) agrees with the state encoded from the
   updated world. The archive's version bindings and receipt clocks supply the pairs.
2. **Faithfulness against the exact core and the authorities.** A read from the state agrees with the
   core's verified answer on the same scope, and with the venue's settlement once it arrives.
3. **Value equivalence as the training target.** Two histories share a state exactly when no admissible
   action or continuation separates their economics. Each world or source that separates two nearby
   states is supervision (Blackwell sufficiency names what must be kept; the gauge penalty names what
   is dropped).
4. **Each coordinate in its own form.** Sources form a set, so the corpus state is the same under every
   order of arrival. Books, flows, fills, and clocks are ordered streams carried by filters. The
   coordinates meet by fusion.
5. **Sources addressable behind their states; reads fork.** The exact bytes of every source stay
   reachable from its state, and a read leaves the state as it found it.

The distance of the present system from each item is in section 6 of
[`NORTH_STAR_AND_REALITY.md`](NORTH_STAR_AND_REALITY.md).

## The ontology's cut

[`ONTOLOGY_SPEC.md`](ONTOLOGY_SPEC.md) defines the world-system the theorems above are applied to, and
selects among faithful ontologies by one rule: the finest cut in which each part is moved by one
mechanism. [`lean/SemArb/Ontology.lean`](../lean/SemArb/Ontology.lean) states the rule and proves that
it selects one cut.

**Definitions.** Let \(\mathrm{mech}:U\to M\) attribute each update to the mechanism that makes it. Two
worlds are joined for \(m\) when moves of the other mechanisms connect them. The part \(m\) moves is the
quotient of \(W\) by that relation, and a reading \(f:W\to X\) has \(m\) as its only writer when every
update of another mechanism leaves \(f\) as it was. The mechanisms are independent when their parts
together determine the world.

| Result | Statement | Declaration |
|---|---|---|
| Finest | Every reading with \(m\) as its only writer factors through \(m\)'s part, by exactly one map. | `ownPart_finest` |
| Unique | A reading with that property identifies exactly the worlds \(m\)'s part identifies. | `finest_part_unique` |
| Existence | A jointly injective family of single-writer readings exists only for independent mechanisms. | `independent_of_faithful_cut` |
| One move, one part | For independent mechanisms, a move that changes the world changes the part of its own mechanism and that part alone. | `move_changes_exactly_own_part` |
| Coarser is worse | The pair of two active mechanisms' parts has two writers. One bit that two mechanisms flip admits zero faithful single-writer cuts. | `merged_parts_have_two_writers`, `two_writers_of_one_fact_not_independent` |
| The tape | For a world held as a tape with one log per mechanism, each log is single-writer, the logs are jointly injective, and every reading one mechanism alone moves is a function of its log. | `tape_cut_is_best`, `schema_cut_is_best` |

The module also declares the schema (primitive types, relations, defined types, derived role names,
amount expressions, occurrences, statements), its invariants, and one separation theorem for each
alternative the specification turned down; section 12 of the specification lists them. The
attribution \(\mathrm{mech}\) is given to these theorems by the world: each occurrence exercises one
term or moves one quantity.

**Bindings.** [`OntologyBindings.lean`](../lean/SemArb/OntologyBindings.lean) names the form of rule a
pillar's theorem assumes as a property of the world's own rule, and restates the theorem on it:
`LinearAdmission` for `unified_nonAtomic_collateral_strong_duality`, `SettlementFamilyMaintenance` for
`mutually_exclusive_margin_exact`, `PrefillAdmission` for `tranche_chunked_recycling_breakthrough`,
`OriginatingEventRule` for `capacityMap_unique_fixed_point_and_upper_bound`, and `Constraint.holdsFor`
for `s1_derivation_stratum_and_trace_sound`. The theorem then speaks for a pool exactly when the
keeper's rule is shown to have that form.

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

## Pillar 2: Asynchronous multi-leg execution and non-atomic fill-coupled duality

All Pillar 2 theorems are formally verified with zero `sorryAx` in
`lean/SemArb/AsynchronousExecution.lean`.

- **Galois-monotone execution truth and exact joint cash–inventory dual-outcome risk:**
  Each pending order \(i\) carries a canonical zero-gauge fill interval
  \(f_i \in [\underline{f}_i, \overline{f}_i] \subseteq [0, q_i^{\text{sub}}]\).
  Under confirmed inventory \(q_0\), current mark \(m\), and settlement vector \(y\),
  carrying cash and inventory inside the same scenario yields exact per-world
  worst-case mark-to-settlement P&L
  \[
  \min_{f \in \prod_i [\underline{f}_i, \overline{f}_i]}
  \left(\sum_j q_{0,j}(y_j - m_j) + \sum_i f_i \sigma_i (y_{c(i)} - p_i)\right)
  = \sum_j q_{0,j}(y_j - m_j)
  + \sum_i \min\!\big(\underline{f}_i \sigma_i (y_{c(i)} - p_i),\;
                      \overline{f}_i \sigma_i (y_{c(i)} - p_i)\big),
  \]
  evaluated in \(O(|I|)\) and attained at the corner `worstFillVector`
  (`jointCashInventory_min_exact`). Any nested exchange refinement
  \([\underline{f}'_i, \overline{f}'_i] \subseteq [\underline{f}_i, \overline{f}_i]\)
  monotonically raises worst-case P&L (`execution_refinement_monotone`), and
  a reducing sell \(\delta \ge 0\) preserves nonnegative inventory across every
  feasible realization iff \(\delta \le q_{\min}\) (`safe_to_unwind_long_iff`).
  Separating position mark loss from pending order notional via \(\max\)
  strictly understates risk (`counterexample_naive_max_understates_loss`:
  `-$14.90` true worst-case loss vs. `$10.00` naive bound).

- **Exact \(O(n)\) arbitrary-size partial-fill worst-case theorems (zero \(2^n\) cutoffs):**
  1. For any \(n \in \mathbb{N}\) and any convex order-book cost curves \(C_i\)
     with \(C_i(0) = 0\), worst-case continuous partial-fill P&L over the full
     hypercube \(\alpha \in [0, 1]^n\) is attained at binary corners
     \(\alpha^* \in \{0, 1\}^n\) and equals \(\sum_{i=1}^n \min(0, \text{pay}_i - C_i(1))\)
     (`continuous_partial_fill_min_at_corners`).
  2. Over all \(2^n - 2\) nonempty proper subsets \(\emptyset \ne S \subset [n]\)
     for arbitrary \(n \ge 2\), the exact minimum \(\min_S \sum_{i \in S} r_i\)
     equals `exactProperSubsetMin` in \(O(n)\) time: sum all negative legs when
     both signs appear; drop \(\arg\max r_i\) when all legs are negative; select
     \(\min r_i\) when all legs are nonnegative (`proper_subset_partial_fill_exact`;
     `counterexample_seven_leg_partial_fill` gives exact `-60¢` on a 7-way partition).

- **Global \(n!\)-permutation optimality of the Execution Fragility Index:**
  For any \(n\)-leg sequential execution schedule with fill probabilities \(p_i \ge 0\)
  and per-leg unwind costs \(u_i\), swapping adjacent legs \((a, b)\) changes
  total expected unwind cost by exactly
  \(P_{\text{pre}}\big(p_b(1 - p_a)u_b - p_a(1 - p_b)u_a\big)\)
  (`adjacent_swap_fragility_exact`), placing guaranteed-fill legs (\(p = 1, u > 0\))
  strictly last (`certain_leg_strictly_last`). Any schedule sorted in ascending
  division-free fragility preorder
  \(p_a(1 - p_b)u_a \le p_b(1 - p_a)u_b\)
  (`fragilityLe`, equivalently ascending \((p_i / (1 - p_i)) u_i\)) attains the
  global minimum expected unwind cost across all \(n!\) permutations
  (`seqExpectedUnwindCost_global_perm_optimal`).

- **Adaptive recourse convexity, sequential dominance, and Non-Atomic Fill-Coupled FTAP:**
  Post-Leg-1 optimal recourse \(\max(1 - c_1 - a'_2, p'_1 - c_1)\) decomposes
  identically as \((p'_1 - c_1) + \max(0, 1 - p'_1 - a'_2)\), embedding a free
  cross-venue spread call option that strictly dominates blind completion or blind
  holding by Jensen's inequality (`adaptive_recourse_option_identity`,
  `adaptive_recourse_jensen_dominance`); under zero decay, sequential firing
  dominates simultaneous firing by the exact eliminated Leg-2-only loss
  `p_2only * loss₂` (`sequential_dominates_simultaneous_zero_decay`).
  Over any convex family \(\mathcal{P}_{\text{exec}}\) of joint `(world, payout, fill)`
  laws and any finite list of order-book levels `FillCoupledLevel`, constructive
  strong minimax duality (`nonAtomicFillDual`) proves that guaranteed worst-case
  profit \(v\) is achievable by one submission plan \(u \in [0, 1]^L\) iff
  \(\forall P \in \mathcal{P}_{\text{exec}},\, \sum_l \max(0, \mathbb{E}_P[\pi_l]) \ge v\).
  Per-unit expected profit decomposes canonically as
  \[
  \mathbb{E}_P[\phi_l \sigma_l (Y_l - p_l)]
  = \sigma_l \Big(\mathbb{E}_P[\phi_l]\big(\mathbb{E}_P[Y_l] - p_l\big)
                  + \operatorname{Cov}_P(\phi_l, Y_l)\Big)
  \]
  (`fill_tilted_covariance_decomposition`), establishing both directions of the
  Non-Atomic FTAP: toxic adverse-selection covariance destroys a `14¢` static
  arbitrage (`counterexample_adverse_selection_kills_static_arb`), while
  favorable fill-selection covariance turns a `-2¢` static edge into `+14¢`
  fill-coupled profit (`exploit_favorable_fill_tilt_creates_arb_without_static_arb`).

## Pillar 3: Segregated collateral networks, unified strong duality, and treasury conservation

All Pillar 3 and unified Pillar 2+3 theorems are formally verified with zero
`sorryAx` in `lean/SemArb/CollateralNetwork.lean`.

- **Unified Non-Atomic Fill-Coupled + Segregated Collateral Strong Minimax Duality:**
  Equipping every executable order-book level, inventory swap, early unwind, or
  bridge with an arbitrary signed collateral consumption vector `lockup : V → ℝ`
  across finite venue-time nodes \(V\) (`CollateralFillLevel`, positive for opens
  and negative for collateral-releasing unwinds/settlements/bridges), over any
  nonempty convex family \(\mathcal{P}_{\text{exec}}\) and segregated budgets
  \(B : V \to \mathbb{R}\), exact zero-gap strong minimax duality
  (`unified_nonAtomic_collateral_strong_duality`) proves:
  \[
  \Big(\forall P \in \mathcal{P}_{\text{exec}},\;\forall \lambda \ge 0,\;
    v \le \sum_{w \in V} \lambda_w B_w
      + \sum_{l=1}^L \max\!\Big(0,\; \mathbb{E}_P[\pi_l] - \sum_{w \in V} \lambda_w m_{l,w}\Big)\Big)
  \]
  holds **if and only if** there exists \(u \in [0, 1]^L\) satisfying both
  \(\sum_l m_{l,w} u_l \le B_w\) for every venue-time node \(w \in V\) and
  \(\sum_l u_l \mathbb{E}_P[\pi_l] \ge v\) for every law \(P \in \mathcal{P}_{\text{exec}}\).
  Its reduced-profit kernel decomposes canonically across all three pillars
  (`unified_shadow_fill_tilt_master_decomposition`):
  \[
  \tilde{\pi}_l(P, \lambda)
  = \underbrace{d_l \sigma_l \mathbb{E}_P[\phi_l](\mathbb{E}_P[Y_l] - p_l)}_{\text{Pillar 1 static edge}}
  + \underbrace{d_l \sigma_l \operatorname{Cov}_P(\phi_l, Y_l)}_{\text{Pillar 2 fill-tilt covariance}}
  - \underbrace{\sum_{w \in V} \lambda_w m_{l,w}}_{\text{Pillar 3 shadow carry / teleportation}}.
  \]
  Specialized to segregated venue budgets, this recovers dual venue decomposition
  (`segregated_collateral_weak_duality`) and the exact scarce-venue KKT ranking
  criterion \(\text{edge} / a_K > \lambda_K\) (`scarce_venue_kkt_ratio`).

- **Time-expanded synthetic teleportation, inventory release, early unwind, and bridge dominance:**
  Over venue-time shadow multipliers \(\lambda_{v,t}\), shadow-weighted cross-venue
  pair value decomposes identically into static spread plus synthetic migration
  value minus lockup carry cost (`time_expanded_shadow_identity`), yielding three
  structural exploits and two exact thresholds:
  1. *Negative-static-spread synthetic treasury teleportation:* a `-1¢` static
     spread earns `+$0.004` shadow wealth by migrating expected cash into scarce
     venue \(K\) (`exploit_negative_static_spread_synthetic_teleportation`).
  2. *Inventory-release cross-venue swap:* closing locked collateral \(M_{\text{rel}}\)
     on scarce venue \(K\) and reopening on abundant venue \(P\) strictly raises
     shadow wealth iff \(\text{swapCost} < \lambda_K M_{\text{rel}}\)
     (`exploit_inventory_swap_collateral_release`).
  3. *Early-unwind capital-velocity compression:* unwinding a guaranteed `$1`
     expiry payoff at bid \(b\) beats holding to \(T\) iff
     \(1 - b < (\lambda_{v,0} - \lambda_{v,T}) / (1 + \lambda_{v,0})\)
     (`early_unwind_compression_iff`).
  4. *Physical vs. synthetic bridge dominance & generalized flow no-circulation:*
     physical transfers with proportional fee \(\kappa\), fixed fee \(F\), and
     latency \(\tau\) clear shadow profitability iff
     \(F/x < (\pi_{\text{dst},t+\tau}/\pi_{\text{src},t})(1 - \kappa) - 1\)
     (`physical_bridge_shadow_profitable_iff`), and are dominated by zero-latency
     synthetic swaps whenever direct spread cost is below bridge latency cost
     plus fees (`synthetic_vs_physical_bridge_dominance`). Consistent positive
     potentials \(\pi(u) > 0\) with \(\pi(\text{dst}_r) g_r \le \pi(\text{src}_r)\)
     preclude any self-financing capital-multiplying cycle \(\prod g_r > 1\)
     (`no_positive_gain_cycle_of_potentials`).

- **Canonical 4-account treasury conservation and provenance-matched anti-Martingale safety:**
  Representing multi-venue treasury state (`TreasuryState`) via four orthogonal
  accounts — settled free `cash`, keyed in-transit `escrow`, marked-to-credal
  `invEquity`, and provenance-matched `migAvail` — yields exact balance-sheet
  conservation across every rail transition: initiating a fresh transfer leaves
  destination settled cash unchanged and changes `totalCredalEquity` by exactly
  `-fee` (`treasury_initiate_conservation`), settling or refunding credits the
  exact escrowed principal with zero equity leakage (`treasury_settle_conservation`,
  `treasury_refund_conservation`), duplicate retries on the same key are strictly
  idempotent (`treasury_initiate_idempotent`), and gating refills on
  `0 ≤ amt ≤ migAvail src dst` plus `totalCredalEquity S - fee ≥ equityFloor`
  structurally eliminates Martingale loss funding (`provenance_gated_martingale_drain_impossible`),
  whereas balance-difference gates approve `$25` loss-funding refills under zero
  true migration (`counterexample_balance_diff_gate_funds_loss`).

### Theorem-to-realization contract (Pillars 2 & 3)

Downstream Python implementations must satisfy the following exact structural
contracts (checked against the corresponding Lean theorems before live deployment):
1. **Pending-order risk (`jointCashInventory_min_exact`):** store explicit
   `FillInterval(lo, hi)` per pending order and evaluate joint cash+inventory
   settlement P&L per world rather than taking `max(position_mark, notional)`.
2. **Partial-fill gating (`proper_subset_partial_fill_exact`, `continuous_partial_fill_min_at_corners`):**
   evaluate worst-case partial-fill loss in exact \(O(n)\) via
   `exactProperSubsetMin` for all \(n \ge 2\) with zero cardinality cutoffs.
3. **Sequential execution ordering (`seqExpectedUnwindCost_global_perm_optimal`):**
   sort legs by the division-free comparator `p_a * (1 - p_b) * u_a <= p_b * (1 - p_a) * u_b`
   and compute post-fill recourse via `max(1 - c_1 - a_2', p_1' - c_1)`.
4. **Unified execution + collateral pricing (`unified_nonAtomic_collateral_strong_duality`):**
   score every order-book level, inventory swap, early unwind, and physical bridge
   by its exact three-term reduced profit
   `depth * sign * (E[phi] * (E[Y] - price) + Cov(phi, Y)) - sum_w lam_w * lockup_w`,
   tracking venue-time shadow multipliers \(\lambda_{v,t} \ge 0\) from the dual LP.
5. **Treasury ledger (`treasury_initiate_conservation`, `provenance_gated_martingale_drain_impossible`):**
   maintain orthogonal `cash`, keyed `escrow`, `invEquity`, and provenance-matched
   `migAvail` accounts; never credit destination cash on transfer initiation, never
   settle by balance-delta sweep, and never increment `migAvail` from unrelated
   venue gains.

## Pillar 4: Repeatable funded growth, portfolio-margin recycling, log-growth duality, and causal sequence-form execution

All Pillar 4 theorems are formally verified with zero `sorryAx` in
`lean/SemArb/FundedGrowth.lean`.

- **Shared-collateral competing-fill renewal and exact Dinkelbach optimal quote set:**
  When shared buying power backs resting orders across a subset \(A\) of competing
  opportunities with fill intensities \(\alpha_j \ge 0\), expected cycle log-wealth
  gains \(g_j = \mathbb{E}[\log(1 + R_j)]\), and mean capital occupation durations
  \(\tau_j \ge 0\), the long-run renewal log-growth rate is
  \[
  \rho(A) = \frac{\sum_{j \in A} \alpha_j g_j}{1 + \sum_{j \in A} \alpha_j \tau_j}.
  \]
  Adding \(j \notin A\) (\(\alpha_j > 0\)) strictly raises \(\rho(A)\) iff
  \(g_j > \rho(A)\tau_j\) (`renewal_growth_rate_add_iff`). For \(n\) comparable
  opportunities, \(\rho_n / \rho_1 = n(1 + \alpha\tau)/(1 + n\alpha\tau)\)
  (`breadth_multiplier_exact`; checked for \(n = 100\) in `checked_breadth_multiplier_table`:
  `91×`, `50.5×`, `10×`, `200/101×`), hitting the occupation ceiling \(g/\tau\) when
  \(\tau > 0\) but scaling unboundedly as \(n\alpha g\) when execution-time margin
  release drives \(\tau \to 0\). Globally across all \(2^m\) subsets, there exists a
  unique nonnegative fixed point \(\rho^* = \sum_j \alpha_j [g_j - \rho^*\tau_j]_+\)
  upper-bounding every subset \(A\) and attained exactly on the endogenous threshold
  set \(A^* = \{j : g_j > \rho^*\tau_j\}\) (`dinkelbach_optimal_quote_set_exact`).

- **Clearing portfolio-margin geometry, self-financing tranche recycling, and continuation scarcity:**
  Over a clearing-recognized settlement family \(\mathcal{Y}_v\), settlement-liability
  margin \(M_{\mathcal{Y}}(q) = \max_{y \in \mathcal{Y}}[-q^\top y]_+\) is positively
  homogeneous and subadditive (`portfolioMargin_smul`, `portfolioMargin_subadditive`),
  vanishing identically whenever \(\forall y \in \mathcal{Y},\, q^\top y \ge 0\)
  (`zero_margin_of_nonneg_clearing_payoff`). Exact clearing formulas follow for
  mutually exclusive shorts \(M_{\mathrm{excl}}(-n) = \max_i n_i\)
  (`mutually_exclusive_margin_exact`) and directional threshold ladders
  \(M_{\mathrm{dir}}(q) = \max_{j=0,\dots,n}[-\sum_{i < j} q_i]_+\)
  (`directional_ladder_margin_exact`).
  - *Self-financing tranche-chunked margin recycling (`tranche_chunked_recycling_breakthrough`,
    `checked_tranche_recycling_witness`):* on a recognized zero-post-margin directional
    offset (`buy lower @ a`, `sell higher @ b`, `0 < a < b < 1`, standalone pre-fill
    peak funding \(c_{\text{peak}} = a + (1 - b)\)), any single-shot order with
    \(B_0 < Q c_{\text{peak}}\) fails pre-fill buying-power checks, whereas executing
    sequential tranches \(\Delta q_k = B_{k-1} / c_{\text{peak}}\) passes every
    pre-fill check, restores \(M_{\mathrm{dir}} = 0\) after each tranche, and compounds
    free buying power geometrically inside the same book as
    \(B_K = B_0(1 + (b - a)/(a + 1 - b))^K\) (`$10` clears a 10-lot tranche on
    `45¢/50¢` that failed at `$95` single-shot and exits at `$10.50` with `$0` margin).
  - *Endogenous continuation scarcity:* a fully allocated cross-venue binary arbitrage
    earns certain profit \(q(1 - a - b) > 0\) yet leaves next-cycle capacity
    \(\min(B'_A/a, B'_B/b) = 0\) in every outcome (`self_exhausting_cross_venue_arb`).
    Under scale-invariant log continuation \(V(B) = \log W + h(B/W)\), transitions
    split cleanly as \(\log(W'/W) + h(x') - h(x)\) (`scale_invariant_log_transition`),
    and concavity of \(V\) along any transfer ray makes marginal transfer gain
    monotonically non-increasing (`concave_transfer_marginal_monotone`), defining an
    interior no-trade transfer wedge.

- **Unconditional attainable-wealth log-growth strong duality and collateral plug-in:**
  Via the finite-dimensional Hahn–Banach minimax theorem (`minimax_dual_prob_exists`),
  for any nonempty compact convex attainable-wealth set \(\mathcal{C} \subset (0,\infty)^S\)
  and nonempty compact convex law family \(\mathcal{P} \subseteq \Delta(S)\), there
  exists an attained saddle pair \((X^*, P^*) \in \mathcal{C} \times \mathcal{P}\) and
  inverse-wealth dual distribution \(R^*(s) = P^*(s)/(a X^*(s))\) certifying exact
  zero-gap strong duality (`attainable_wealth_log_growth_strong_duality`,
  `log_growth_saddle_exact_duality`):
  \[
  \max_{X \in \mathcal{C}} \min_{P \in \mathcal{P}} \mathbb{E}_P[\log X]
  = \log h_{\mathcal{C}}(R^*) + D_{\mathrm{KL}}(P^* \| R^*)
  = \inf_{R \in \Delta(S)} \left\{\log h_{\mathcal{C}}(R) + \inf_{P \in \mathcal{P}} D_{\mathrm{KL}}(P \| R)\right\}.
  \]
  Plugging Pillar 2+3's finite-depth collateral support dual
  \(H(R, \kappa) = \kappa^\top B + \sum_\ell [\mathbb{E}_R[\Pi_\ell] - \kappa^\top m_\ell]_+\)
  directly into \(h_{\mathcal{C}}(R)\) yields both the normalized KL-log bound
  \(\log(1 + H(R,\kappa)/W_0) + D_{\mathrm{KL}}(P \| R)\) and the jointly convex
  unnormalized exponential-cone dual
  \(\sum_s z_s + D_{\mathrm{KL}}(P \| z) - 1 + \lambda^\top B + \sum_\ell [\sum_s z_s (\Pi_\ell(s)/W_0) - \lambda^\top m_\ell]_+\)
  (`collateral_log_growth_dual_plug_in`, `unnormalized_exp_cone_eq_kl_dual`), correcting
  expected-dollar over-betting (`counterexample_linear_ev_vs_kelly_log_growth`:
  full size beats half size in expected dollars `$125 > $112.50` yet yields `0` log-growth
  vs. `(1/2) log(9/8) > 0`).

- **Causal sequence-form robust policy strong duality, martingale fill-covariance, and hitting bounds:**
  Over any finite persistent joint-model family \(\Theta\) and sequence-form polytope
  \(X = \{x \in [0, 1]^d : E x = e\}\), strong minimax + LP-potential duality
  (`sequence_form_strong_duality`, proved directly via `nonAtomic_depthDual`) establishes
  that a causal policy guaranteeing \(\ge v\) under every persistent model \(\theta \in \Theta\)
  exists iff
  \(\forall \mu \in \Delta(\Theta),\, \forall y \in \mathbb{R}^m,\, v \le e^\top y + \sum_i [(\sum_\theta \mu_\theta g_\theta)_i - (E^\top y)_i]_+\),
  with every dual-feasible pair \(E^\top y \ge \sum_\theta \mu_\theta g_\theta\)
  certifying \(v \le e^\top y\) (`sequence_form_lp_dual_certificate`).
  Conditional on \(\mathcal{F}_{t-1}\) with post-fill martingale value
  \(M_t = \mathbb{E}[Y \mid \mathcal{F}_t]\), executed profit obeys the exact causal
  fill-covariance identity
  \(\mathbb{E}[D_t(Y - p_t)\mid\mathcal{F}_{t-1}] = \mathbb{E}[D_t\mid\mathcal{F}_{t-1}](M_{t-1}-p_t) + \operatorname{Cov}(D_t, M_t\mid\mathcal{F}_{t-1})\)
  (`causal_martingale_fill_covariance`). Persistent model ambiguity monotonically
  dominates stagewise-rectangular ambiguity (`persistent_model_dominates_rectangular`)
  and preserves the information value of your own fill (`counterexample_rectangular_kills_causal_arb`:
  `+20¢` guaranteed persistent causal arb scored at `-40¢` under naive rectangular DP).
  Under any zero-edge law \(\mathbb{E}_Q[W_T] \le W_0\), hitting target multiple \(M > 0\)
  satisfies \(\Pr_Q(W_T \ge M W_0) \le 1 / M\) (`zero_edge_hitting_prob_bound`).

### Theorem-to-realization contract (Pillar 4)

1. **Two-level canonical optimization hierarchy:** solve the finite sequence-form
   causal policy LP (`sequence_form_strong_duality`) at the *cluster/trade-episode*
   level to extract persistent-model log gain \(g_j\), mean occupation \(\tau_j\),
   and cash-return locations; feed \((g_j, \tau_j, \alpha_j)\) into the global
   Dinkelbach scalar root solver (`dinkelbach_optimal_quote_set_exact`) and
   unnormalized exponential-cone log-growth solver (`collateral_log_growth_dual_plug_in`).
2. **Exact clearing margin & tranche chunking (`mutually_exclusive_margin_exact`,
   `directional_ladder_margin_exact`, `tranche_chunked_recycling_breakthrough`):**
   enforce venue-accurate pre-fill standalone buying-power checks (excluding prospective
   relief) while decomposing deep recognized-offset books into self-financing tranches
   sized by \(\Delta q_k = \lfloor B_{k-1} / c_{\text{peak}} \rfloor\).
3. **Shared buying-power burst guard:** when backing resting orders across multiple
   instruments on PMUS via shared buying power, admit orthogonal semantic clusters
   (`s1-lab`) and cap correlated simultaneous-shock exposure against auto-cancel race
   latency; treat unsolicited auto-cancels as first-class transitions in `FillInterval`.
4. **Log-growth sizing & explicit hitting-probability tracking:** size every position
   via the inverse-wealth-tilted marginal condition \(\sum_s (P^*_s / W^*_u(s)) \Pi_\ell(s) - \lambda^{*\top} m_\ell\)
   rather than linear expected dollars, account for dated taker-rebate receipts at
   arrival time, and evaluate \(\Pr(\tau_{100} \le T)\) separately from expected log
   growth under real finite book depth.

## Pillar 5: Endogenous multi-venue semi-Markov growth, correlated-shock shared buying power, and anytime-valid online fill-tilt learning

All Pillar 5 theorems are formally verified with zero `sorryAx` in
`lean/SemArb/EndogenousGrowth.lean`.

- **Endogenous multi-venue Semi-Markov log-growth strong LP duality and Davis–Norman transfer wedge:**
  Over any finite funding-state space \(\mathcal{S}\) (e.g. discretized venue-balance
  allocations \(x = B/W \in \Delta(V)\) plus pending rebate/escrow states) and finite
  action space \(\mathcal{A}\) with expected log gain \(g(s,a)\), duration
  \(\tau(s,a) \ge \tau_{\min} > 0\), and transition law \(P(s' \mid s,a)\), stationary
  capital-occupancy measures \(\mu(s,a) \ge 0\) satisfying flow balance
  \(\sum_a \mu(s',a) = \sum_{s,a}\mu(s,a)P(s'\mid s,a)\) and unit wall-clock time
  \(\sum_{s,a}\mu(s,a)\tau(s,a) = 1\) satisfy exact zero-gap, zero-penalty strong LP
  duality against Bellman bias potentials \((\rho, h)\) (`semi_markov_log_growth_strong_duality`,
  `semi_markov_weak_duality`, `semi_markov_complementary_slackness`):
  \[
  \max_{\mu \text{ stationary}} \sum_{s,a} \mu(s,a)\,g(s,a)
  = \inf\Big\{\rho : \exists h : \mathcal{S} \to \mathbb{R},\;
      \forall s,a,\; g(s,a) + \sum_{s'} P(s'\mid s,a)h(s') - h(s) \le \rho\,\tau(s,a)\Big\}.
  \]
  At optimality, every active action achieves Bellman equality and a physical transfer
  \(s \to s'\) with fee \(f\) and latency \(\tau_{\text{tr}}\) remains strictly inside
  the **Davis–Norman no-trade wedge** iff
  \(h^*(s') - h^*(s) < \log(1 + f) + \rho^*\tau_{\text{tr}}\)
  (`endogenous_transfer_wedge_iff`). In the canonical 3-state 2-office model
  (`bal`, `officeA`, `officeB`), physical bridging achieves `1%/step`, whereas adding a
  `-1%` negative-static-spread synthetic teleportation (`τ = 1`) lifts optimal growth
  **4.5× to `4.5%/step`** with derived endogenous bias spread
  \(h^*(\text{bal}) - h^*(\text{officeA}) = +5.5\%\)
  (`exploit_endogenous_two_office_teleportation`).

- **Marshall–Olkin common-shock shared buying power and combinatorial offset-making exploit:**
  Under idiosyncratic Poisson arrival rates \(\alpha_j\) plus common-shock arrival
  rates \(\beta_k\) with multi-instrument footprints \(S_k\) (`marshallOlkinRenewalRate`):
  1. *Orthogonal semantic cluster equivalence (`orthogonal_clusters_zero_shock_collision`):*
     whenever every common shock hits at most one quoted instrument
     (\(\forall k,\, |A \cap S_k| \le 1\)), `marshallOlkinRenewalRate` reduces
     identically to Pillar 4's independent `renewalGrowthRate` with shifted
     intensities \(\alpha_{\text{eff},j} = \alpha_j + \sum_{k : j \in S_k} \beta_k\)
     — zero simultaneous-sweep collision tax.
  2. *Correlated toxic shock hazard (`counterexample_correlated_shock_destroys_naive_breadth`):*
     when correlated instruments share a toxic common shock, naive independent
     shared-BP quoting predicts positive growth while true Marshall–Olkin growth
     turns strictly negative (`-1.5% < 0 < +1%` single-leg).
  3. *Simultaneous-sweep combinatorial offset-making exploit (`exploit_simultaneous_sweep_offset_maker`):*
     resting opposing maker quotes inside a PMUS-recognized zero-post-margin
     directional offset (`M_dir(+1,-1) = 0`, `T_joint = 0`, maker rebate + spread
     \(G_{\text{joint}} > 0\)) turns a simultaneous shock (`β > 0`) into a strict
     growth booster (`+β G_joint / D`), earning strictly positive compounding growth
     even at zero standalone single-leg edge (`g_L = g_H = 0`).

- **Anytime-valid Ville maximal inequality, universal portfolio log-growth regret, and empirical KL confidence sequences:**
  On any finite-horizon nonnegative supermartingale `FiltrationTree`, discrete Ville's
  maximal inequality proves \(\Pr(\exists s \le T,\, M_s \ge \lambda) \le M_0 / \lambda\)
  for every \(\lambda > 0\) (`ville_maximal_inequality`), and every adapted stopping
  policy satisfies \(\mathbb{E}[M_\tau] \le M_0\) (`optional_stopping_supermartingale_bound`).
  Running causal wealth-weighted rebalancing
  \(w_{t,\theta} = \pi_\theta W_{t-1}(\theta) / W_{t-1}^{\text{univ}}\) over a bank
  of candidate joint `(world, fill)` models \(\theta \in \Theta\) telescopes identically
  to \(W_T^{\text{univ}} = \sum_\theta \pi_\theta W_T(\theta)\)
  (`universal_wealth_causal_telescoping`) and guarantees non-asymptotic,
  zero-stationarity log-growth regret
  \(\log W_T^{\text{univ}} \ge \log W_T(\theta^*) - \log(1/\pi_{\theta^*})\)
  (`universal_mixture_log_growth_regret`).
  Because empirical log-likelihood ratio equals exact relative entropy
  \(\sum_{r=1}^T \log(\hat{P}_T(\text{obs}_r) / P(\text{obs}_r)) = T \cdot D_{\mathrm{KL}}(\hat{P}_T \| P)\)
  (`empirical_log_likelihood_ratio_eq_kl`), every law \(P\) surviving an anytime-valid
  e-process gate \(E_T(P) < 1/\alpha\) with universal predictor log-regret \(\le R_T\)
  lies inside the shrinking empirical KL ball
  \[
  D_{\mathrm{KL}}(\hat{P}_T \| P) \le \frac{\log(1/\alpha) + R_T}{T}
  \]
  (`eprocess_implies_empirical_kl_ball`), transferring directly into Pillar 4's
  log-growth duality (`safe_empirical_log_growth_lower_bound`).

### Theorem-to-realization contract (Pillar 5)

1. **Endogenous shadow pricing (`semi_markov_log_growth_strong_duality`,
   `endogenous_transfer_wedge_iff`):** replace exogenous venue shadow prices \(\lambda_v\)
   with dual potentials \(h^*(s)\) solved by the finite Semi-Markov funding-state LP
   (covering venue balance mix, synthetic teleportation swaps, physical bridges, and
   dated taker rebates), triggering physical transfers strictly outside the Davis–Norman
   wedge \(h^*(s') - h^*(s) \ge \log(1 + f) + \rho^*\tau_{\text{tr}}\).
2. **Shock-aware shared-BP quoting (`orthogonal_clusters_zero_shock_collision`,
   `exploit_simultaneous_sweep_offset_maker`):** quote across semantically orthogonal
   clusters (`s1-lab`) to preserve full shared-BP breadth without correlated-sweep
   overshoot, and explicitly deploy opposing maker ladders on PMUS-recognized
   directional/mutually-exclusive offset classes to harvest zero-margin simultaneous sweeps.
3. **Anytime-valid empirical fill-tilt learning (`ville_maximal_inequality`,
   `universal_mixture_log_growth_regret`, `eprocess_implies_empirical_kl_ball`):**
   update the credal joint `(world, fill, post-fill value)` set \(\mathcal{P}_t(\alpha)\)
   online via e-process KL balls around observed execution streams so adverse-selection
   regime shifts throttle size automatically while persistent favorable maker fill-tilt
   is unlocked with \(\ge 1 - \alpha\) time-uniform validity.

---

## Pillar 6 — Finite-Capacity Originating-Event Funding, Native Combo Fractional-Cube Replication, Exact Reverse-KL Compound Growth, and Funded Value of Information (`s1-lab` Seam)

**Lean 4 module:** `lean/SemArb/CapacityComboVoI.lean` (23 exported theorems, zero `sorryAx`, audited strictly on `[propext, Classical.choice, Quot.sound]`; `whole_contract_100x_exact_1003_tranches` depends on zero axioms).  
**Python realization:** `semarb/growth/capacity_combo_voi.py` and `semarb/growth/seam.py`.

### Verified theorems & structural exploits

- **Exact multi-event finite-capacity funding under Polymarket US originating-event rules (`b_e = C - r_e q_e`):**
  Polymarket US's published `directional-collateral-return` documentation allows returned directional collateral to fund *other* clearing events while prohibiting re-use to enlarge the *originating* event (and excludes prospective relief pre-fill). Encoding event-specific eligibility directly into the funding state across distinct clearing events \(e = 1, \dots, n\) with total cash \(C = B_0 + \sum_e G_e(q_e)\) and eligibility \(b_e = C - r_e q_e\):
  1. *Exact tranche invariants (`tranche_update_invariants`):* completing tranche \(\delta\) in event \(e\) requires peak funding \(c_e = r_e \delta - \Delta G_e \le b_e\), consumes originating-event eligibility \(b'_e = b_e - c_e \ge 0\), and replenishes every *other* event \(f \ne e\) by earned cash profit \(b'_f = b_f + \Delta G_e\).
  2. *Unique concave fixed point & global upper bound (`fundedState_cash_le_capacityMap`, `capacityMap_unique_fixed_point_and_upper_bound`, `limit_funded_state_attains_fixed_point`):* the maximum reachable cash is the unique positive fixed point
     \[
     C^* = B_0 + \sum_e G_e\!\left(\min\!\left(D_e, \frac{C^*}{r_e}\right)\right),
     \]
     which upper-bounds every reachable funded state and is attained whenever every event is depth-exhausted or eligibility-bound.
  3. *Full-depth reachability & minimum seed capital (`full_depth_reachability_iff`):* with total available profit \(\Pi = \sum_e G_e(D_e)\), full depth is reachable iff \(B_0 + \Pi \ge \max_e r_e D_e\), yielding exact minimum seed \(B_{\min} = [\max_e r_e D_e - \Pi]_+\).
  4. *Breadth threshold multiplier (`linear_breadth_threshold_multiplier`):* for constant net edges \(G_e(q) = \epsilon_e q\) before depth binds, \(\eta = \sum_e \epsilon_e / r_e < 1\) yields \(C^* / B_0 = 1 / (1 - \eta)\); once \(\eta \ge 1\), finite book depth becomes the sole bottleneck.
  5. *Exact finite whole-contract 100× construction (`whole_contract_100x_no_deadlock`, `whole_contract_100x_exact_1003_tranches`):* starting from `B_0 = $10` across `20` distinct events of depth `990`, net profit `$0.05/unit`, returned collateral `$1.00/unit`, and peak funding `$0.95/unit`, the invariant \(\sum_{e=1}^{20} b_e = \$200\) guarantees zero whole-contract deadlock, and exact round-robin integer execution collects all `19,800` units and reaches exactly `$1,000` in `1,003` completed tranches.

- **Native combo replication, exact partial-fill residuals, and multilinear fractional-cube coverage:**
  1. *Fractional-settlement partition identities (`binary_combo_partition_identity`, `k_leg_combo_partition_identity`):* \(AB + A(1 - B) = A\) and \(\sum_{v \in \{0,1\}^k} A w_v(B) = A\) hold identically on the continuum fractional settlement cube \(A, B_i \in [0, 1]\) with zero independence assumption.
  2. *Partial-fill nonnegative residual & deterministic floor (`partial_fill_exact_residual_nonneg`, `completion_price_floor_locks_profit`, `fully_collateralized_partition_funding`):* under arbitrary partial child sales \(0 \le u_v \le Q\), remaining payoff \(QA - \sum_v u_v C_v = A \sum_v (Q - u_v) w_v(B) \ge 0\); completion price floor \(Q p_0 - \text{fees}(p_0) \ge d + \delta\) locks profit \(\ge \delta\); and fully collateralized partition funding obeys \(K = Q m - \Pi\).
  3. *Multilinear fractional-cube coverage (`multilinear_fractional_cube_coverage_iff`, `non_distinct_literal_counterexample`, `overlapping_combo_coverage_failure`):* overlapping distinct-literal combo liabilities \(\sum_j q_j A \phi_j(B)\) are covered by parent inventory \(Q A\) across the entire continuum cube \(B \in [0, 1]^k\) **if and only if** \(\sum_{j : v \text{ satisfies } j} q_j \le Q\) at every Boolean vertex \(v \in \{0, 1\}^k\), while non-distinct literals like \(B(1 - B)\) (`1/4` at `B = 1/2`) and non-disjoint overlaps like `AB + AC` (`2 > 1` at `B = C = 1`) are formally caught.

- **Exact reverse-KL robust expected log-growth (`L_ε`) and action-conditional e-process:**
  1. *Exact scalar strong duality (`reverse_kl_robust_log_growth_weak_duality`, `reverse_kl_robust_log_growth_attainment`):* replacing the looser arithmetic-wealth log bound with exact compound growth over the reverse-KL ball \(D_{\mathrm{KL}}(\hat p \| p) \le \epsilon\) gives
     \[
     L_\epsilon(X) = \inf_{D_{\mathrm{KL}}(\hat p \| p) \le \epsilon} \sum_s p_s \ell_s
     = \sup_{\nu \ge -m} \left[\exp\!\left(-\epsilon + \sum_{\hat p_s > 0} \hat p_s \log(\ell_s + \nu)\right) - \nu\right],
     \]
     explicitly routing any residual boundary probability onto unobserved worst-case states \(s_{\min}\) (`ℓ(s_min) = m`) so zero-count catastrophic losses can never be ignored.
  2. *Fractional sizing turnaround (`reverse_kl_sizing_beats_full_size_example`):* on `X = (1.02, 0.10)` with `ε = 0.01`, full size has positive worst-case arithmetic mean (`> 1`) yet strictly negative expected log-growth (`< 0`), whereas fractional sizing (`f = 0.6`, optimal `f* ≈ 0.60255`) attains strictly positive robust expected log-growth (`> 0`).
  3. *Action-conditional e-process (`action_conditional_eprocess_step`):* conditioning sequential likelihood-ratio supermartingales on the actual quoting action \(a_t\) taken preserves Pillar 5's Ville anytime-valid error control under adaptive policies without fabricating evidence about untried quotes.

- **Exact funded Value of Information (`VoI_C`) and canonical `s1-lab` seam alignment:**
  1. *Log-optimal numeraire & Bregman regret (`log_optimal_numeraire_inequality`, `funded_bregman_regret_le_kl`):* on any convex set \(\mathcal{C}\) of strictly positive wealth multipliers, \(\mathbb{E}_q[X / X_q] \le 1\) and \(0 \le D_\Gamma(p, q) = \Gamma(p) - \mathbb{E}_p[\log X_q] \le D_{\mathrm{KL}}(p \| q)\).
  2. *Funded Value of Information (`funded_voi_equals_expected_bregman_le_mi`):* for any semantic distinction \(Z\),
     \[
     0 \le \operatorname{VoI}_{\mathcal{C}}(Z) = \mathbb{E}_Z[\Gamma(p_Z)] - \Gamma(p) = \mathbb{E}_Z[D_\Gamma(p_Z, p)] \le I(S; Z),
     \]
     with \(\operatorname{VoI}_{\mathcal{C}}(Z) = 0\) iff the prior log-optimal funded portfolio stays optimal under every positive-probability posterior. This pairs directly with `s1-lab/formal/lean/S1/ObservableInterface.lean` (`characteristicGraphColoringIff`, `klChainRiskDecomposition`), `CredalPrices.lean` (`priceLaws`), `CredalComposition.lean` (non-convex credal families `Θ`), `Settlement.lean` (`pricingDistinguishesSameTag`), and `WorkspaceDynamics.lean` (3-axis ATMS provenance `(obsDeps, ruleDeps, hypDeps)`).

---

## Pillar 7 — Subset Coverable-Liability RFQ Pricing, Variable-Quantity Top-$k$ / CVaR L2 Sub-Basket Superhedging, and Single-Policy Reconstruction

**Lean 4 module:** `lean/SemArb/CoverableSubBasketPolicy.lean` (28 exported theorems, zero `sorryAx`, zero warnings, audited strictly on `[propext, Classical.choice, Quot.sound]`).  
**Python & Stage 3 realization:** `semarb/growth/coverable_policy.py`, `semarb/latent/controller.py`, and `semarb/live/universal_executor.py`.

### Verified theorems & structural exploits

- **General Subset Coverable-Liability & Nonnegative Residual (`subset_coverable_liability_bound`, `single_leg_covers_combo_nonneg_residual`, `covered_rfq_first_sale_floor`, `residual_secondary_monetization_adds_surplus`):**
  1. For any combo contract over constituent legs \(I\) with fractional settlement values \(X_i \in [0, 1]\) and any subset \(S \subseteq I\) (including any single leg \(S = \{i\}\) or owned sub-combo),
     \[
     C = \prod_{i \in I} X_i \;\le\; \prod_{i \in S} X_i = X_S \quad\Longrightarrow\quad X_S - C \ge 0
     \]
     across the entire continuum cube \([0, 1]^I\) with zero correlation assumptions.
  2. Selling \(Q\) combos at ask \(p_c\) covered by pre-existing owned inventory \(X_S\) at cost \(c_S\) guarantees an unconditional first-sale settlement floor \(Q(p_c - c_S - f_c)\) plus nonnegative residual \(Q(X_S - C) \ge 0\) (whose secondary monetization adds strictly non-negative incremental surplus). Enforced in Stage 3 under CFTC PMUS Rule 5.3(n)(ii)–(viii) (`Rule53nComplianceGuard`).

- **Exact Variable-Quantity Top-$k$ / CVaR L2 Sub-Basket Superhedging LP Duality (`topk_cvar_weak_duality`, `topk_cvar_strong_duality_exact`, `subbasket_roc_dominates_equal_size_witness`):**
  1. Over the fractional \(k\)-of-\(n\) settlement polytope \(\Omega_k = \{y \in [0, 1]^n : \sum_{i=1}^n y_i \le k\}\), the maximum settlement liability of any nonnegative short-quantity vector \(q \in \mathbb{R}_{\ge 0}^n\) equals the exact polynomial-size CVaR / top-\(k\) dual LP:
     \[
     \max_{y \in [0,1]^n,\;\sum_i y_i \le k} \sum_{i=1}^n q_i y_i \;=\; \min_{t \ge 0,\; u_i \ge 0,\; q_i \le t + u_i} \left(k t + \sum_{i=1}^n u_i\right).
     \]
  2. Consequently, walking multi-tier fractional L2 bid ladders at each market's true `min_trade_qty` (`0.01` via PMUS `/v2/orders`) solves \(\max_{q \ge 0} \sum_i B_i(q_i) - \max_{y \in \Omega_k} \sum_i q_i y_i\) as a single polynomial-size LP—automatically finding smaller sub-baskets with strictly higher return on scarce capital (witnessed by `subbasket_roc_dominates_equal_size_witness`: `7`-leg `13.2%` ROC vs `20`-leg `4.8%` ROC).

- **Single-Policy Reconstruction, Price-Driven Break-Even Disagreement & Lot-State Continuation (`linear_vs_log_growth_policy_mismatch_witness`, `single_policy_floor_le_expected_pnl`, `single_policy_log_growth_le_log_expected_wealth`, `price_driven_breakeven_disagreement_iff`, `rulebook_dominance_guarantees_floor`, `lot_continuation_value_dominates_hold`):**
  1. *Policy-mismatch impossibility & invariants:* Proves linear-EV maximization (`f = 1`) strictly diverges from log-growth maximization (`f = 1/2`), making attaching one solver's expected profit to another solver's orders a mathematical error; enforces `settlement_floor(q) <= E_P[PnL(q)]` and `E_P[log(W_0 + PnL(q))] <= log(W_0 + E_P[PnL(q)])` strictly on one concrete reconstructed policy `q` (`FundedPolicy`).
  2. *Price-driven break-even disagreement:* For a cross-contract spread earning net entry credit \(d\) with payoff \(\Pi = d + Y_b - Y_s\),
     \[
     \mathbb{E}_p[d + Y_b - Y_s] > 0 \;\Longleftrightarrow\; \mathbb{E}_p[(Y_s - Y_b)_+] - \mathbb{E}_p[(Y_b - Y_s)_+] < d,
     \]
     and whenever governing rules establish \(Y_s \le Y_b\) across \(\Omega\), \(d\) is an unconditional settlement floor.
  3. *Lot-state continuation dominance & pooled portfolio residual cover:* Evaluating the full continuation set \(A \ni a_{\text{hold}}\) (`hold`, `passive_exit`, `cross_exit`, `cover_customer_rfq`) dominates passive hold-to-settlement; `uncovered_parent_exit_creates_negative_settlement_floor`, `unresolved_combo_fail_closed_preserves_coverage`, `residual_sale_marginal_floor_and_continuation`, `binding_budget_topk_cvar_zero_slack`, `pooled_portfolio_residual_floor_exact`, `synthetic_parent_cover_equivalence`, `complementary_combo_pair_covers_third_claim`, `deleting_permitted_world_fabricates_settlement_floor`, `single_commitment_lot_split_invariance`, `interval_dominant_residual_reservation`, and `quotient_cache_world_extension_unsound` establish canonical economic-quotient invariance, exact binding-budget $O(M \log M)$ top-$k$ bisection, and actionable interval-dominant residual quoting.

---

## Pillar 8 — Dynamic Sequence Valuation, Exact Signed Financing Transitions, Coupled Allocation, Generalized Entailment Cover, Post-Action Successor Certification & Prefix-Feasible Delivery

**Lean 4 module:** `lean/SemArb/SequenceFinancing.lean` (25 exported theorems across Parts 1–7, zero `sorryAx`, zero warnings, audited strictly on `[propext, Classical.choice, Quot.sound]`).  
**Python & Stage 2/3 realization:** `semarb/growth/sequence_financing.py`, `semarb/growth/coverable_policy.py`, `semarb/latent/world_model.py`, `semarb/latent/controller.py`, and `semarb/live/universal_executor.py`.

### Verified theorems & structural exploits

- **Exact Signed Financing-Transition Algebra (`gross_rfq_sale_consumes_free_bp`, `short_combo_buyback_releases_collateral`, `terminal_equivalence_not_dynamic_equivalence`):**
  1. Under gross clearing (`collateral_return_enabled = false`), selling \(-q\) of a covered combo at price \(p\) with fee \(f\) **consumes** \(q(1 - p) + f\) of free buying power until settlement (`ΔFreeBP_0 < 0`), whereas buying back an open short combo at ask \(a\) releases \(q - (q a + f)\) of locked collateral at \(t = 0\).
  2. Two histories with identical terminal payoffs can have strictly different intermediate free buying power (`terminal_equivalence_not_dynamic_equivalence`), requiring dynamic financing-state equivalence rather than terminal payoff equivalence alone.

- **Time-Weighted Whittle Sequence Indices & Interval Dominance (`whittle_sequence_index_iff`, `early_exit_dominates_hold_iff_reinvestment`, `interval_sequence_dominance_and_voi_bound`):**
  1. Given endogenous renewal rate \(\rho \in [\underline{\rho}, \overline{\rho}]\) per dollar-hour (derived strictly from venue carry, live competing binding candidates, and empirical scoreboard turnover — zero `0.05 * util_ratio` heuristic), an action with base surplus \(\Pi\), continuation interval \([\underline{\Delta V}, \overline{\Delta V}]\), locked dollar-hours \(\Delta B \cdot \tau\), and early released dollar-hours \(R_{\text{cash}} \cdot \tau_{\text{saved}}\) strictly improves the funded sequence whenever
     \[
     \underline{W} = \Pi + \underline{\Delta V} - \overline{\rho}\,\Delta B\,\tau + \underline{\rho}\,R_{\text{cash}}\,\tau_{\text{saved}} > 0,
     \]
     and early exit strictly beats holding to settlement iff \(\rho R_{\text{cash}} \tau_{\text{saved}} > \Pi_{\text{hold}} - \Pi_{\text{exit}}\).

- **Cross-Candidate Coupled Sequence Allocation & Cash-Releasing Unlocks (`coupled_sequence_allocation_weak_duality`, `cash_releasing_exit_unlocks_coupled_gain`):**
  1. Competing entries, RFQs, lot exits, and short buybacks solve one coupled LP/MILP \(\max_{u \in [0, 1]^n} \sum_i W_i u_i\) subject to \(\sum_{i \in v} c_i u_i \le B_v\) (where cash-releasing exits carry \(c_i < 0\), dynamically expanding spendable venue cash!) and shared inventory constraints \(A u \le Q\), with certified Lagrangian dual upper bound verified per cycle.
  2. A cash-releasing exit with standalone \(\Pi_{\text{exit}} < \Pi_{\text{hold}}\) unlocks a cash-constrained entry whenever \((\Pi_{\text{entry}} + \Pi_{\text{exit}} - \Pi_{\text{hold}}) > 0\); Stage 3 executes selected cash-releasing exits in Phase 1 before coupled cash-consuming entries in Phase 2.

- **Generalized Governing-Evidence Entailment Cover, Arbitrary-$k$ Cardinality Bounds & Fractional-Settlement Soundness (`entailment_transitivity_additive_shortfall`, `entailment_contrapositive_complement`, `entailment_lifts_to_combo_product`, `unverified_semantic_proposal_cannot_certify_floor`, `fractional_entailment_quadratic_deficit_witness`, `mccormick_amgm_fractional_cover_sound`):**
  1. Governing-evidence relations \(\psi(\omega) \le \phi(\omega) + \delta\) (monotone strike/deadline ladders, contrapositive complements, and general arbitrary-$k$ linear payout-sum bounds \(\sum_{m \in E} y_m \le K_{\max}\)) compose transitively with additive shortfall \(\delta_1 + \delta_2\) and lift directly to arbitrary multi-leg combos, while unlicensed latent proposals (`licensed_by_governing_evidence = false`) are strictly barred from certifying floors.
  2. Under \(0 \le B \le A \le 1\), the product \(B(1 - A)\) vanishes at all three Boolean corners \((0,0), (1,0), (1,1)\) yet attains \(1/4\) at \((1/2, 1/2)\), proving Boolean corner pruning is unsound whenever a term couples \(\ge 2\) variables in a constraint cluster. Fast corner evaluation runs strictly when every term has \(\le 1\) variable per totally unimodular constraint cluster; otherwise a Certified Continuous McCormick + AM-GM LP certifies exact fractional lower bounds (`0.75` on \(+1 C - 1 B(1 - A)\)) across all of \([0, 1]^V \cap \Omega_E\).

- **Sequence Value of Information (`funded_voi_sequence_nonneg_and_regret_ceiling`):**
  Every information action (`ACQUIRE_EXTERNAL_SIGNAL`, residual range tightening, tie verification, $Q \to P$ bridge, and unlicensed entailment proposals) is ranked by exact regret ceiling per resolution hour and bounded above by mutual information `0 <= funded_voi_nats <= funded_voi_mi_nats`.

- **Post-Action Successor-Portfolio Certification, Attainable Incremental Delivery & Prefix Cash Feasibility (`post_action_global_residual_iff_safe_tranche`, `successor_residual_incremental_delivery_pricing`, `prefix_cash_feasibility_under_partial_release`):**
  1. *Global post-action fractional soundness & $k$-way coexistence (`post_action_global_residual_iff_safe_tranche`):* Under $0 \le B \le A \le 1$, conditioning only on $H = A(1 - B) = 1$ reports $R = A - BD = 1$, yet at admissible fractional world $(1/2, 1/2, 1)$, $R - q H = -q / 4 < 0$ for every $q > 0$. Global post-action verification $\forall \omega \in [0, 1]^V \cap \Omega_E,\; R(\omega) - q H(\omega) \ge U_{\text{unres}}$ is downward-closed in $q$, certifying exact 1D bisection `(q_cert, q_hi)` over `[0, q_hi]` AND exact $k$-way joint action cutting-plane verification across all simultaneously selected RFQs and lot exits (distinguishing `free_exitable_qty = 0` from complementary residual capacity `> 0`).
  2. *Attainable successor-residual incremental delivery pricing (`successor_residual_incremental_delivery_pricing`):* Delivering claim $H$ from $R$ at net price $p_{1,\text{net}}$ (lockup cost $\kappa_1$) leaving residual $R' = R - H$ with evidenced value lower bound $\underline{V}(R')$ strictly improves sequence value iff $p_{1,\text{net}} + \underline{V}(R') - \kappa_1 > V(R)$ (unlocking attainable Customer-1 asks below sunk parent cost $c_R$, strictly tagged `EMPIRICAL_CALIBRATED` with explicit `max_standalone_drawdown_usd` — never disguised as `SETTLEMENT_FLOOR_CERTIFIED`), locks a positive completed-pair floor iff $p_{1,\text{net}} + p_{2,\text{net}} > c_R$, and yields exact break-even second-customer acceptance probability $\alpha > (V_{\text{alt}} - (p_{1,\text{net}} - \kappa_1 + V_{\text{fb}})) / (p_{2,\text{net}} - V_{\text{fb}})$.
  3. *Prefix cash feasibility under partial release or missed exit (`prefix_cash_feasibility_under_partial_release`):* Even when aggregate planned cash $C_2 \le B_0 + R_{\text{target}}$ looks feasible, executing Phase 2 unconditionally when confirmed Phase-1 release satisfies $R_{\text{actual}} < C_2 - B_0$ drives spendable cash strictly negative; gating Phase 2 strictly on confirmed release $C_2 \le B_0 + R_{\text{actual}}$ preserves nonneg spendable cash at every execution prefix.

- **Passive `0%`-Maker Acquisition, Multi-Wave Pair Surplus, Shared-BP Auto-Cancel & Full-Denominator Conservation (`passive_maker_strictly_dominates_taker_cover_acquisition`, `disjoint_multiwave_pair_surplus_certifies_parent_acquisition`, `shared_bp_fill_auto_cancel_preserves_bankroll_solvency`, `full_denominator_bankroll_conservation_invariant`):**
  1. Passive `0%`-maker straight-leg acquisition strictly dominates upfront API taker acquisition by `(a - b) + f_taker > 0` per unit across both cost basis and gross buying power.
  2. Two disjoint complementary customer claims `(p_1, f_1)` and `(p_2, f_2)` whose sum exceeds parent acquisition cost `c` certify parent acquisition even when neither single claim alone clears `c`, and PMUS shared-BP auto-cancellation after any passive fill preserves bankroll solvency and exact full-denominator conservation `free_bp + locked_bp == B_0 + realized_pnl` across ALL acquired lots (paired + unpaired).

---

## Pillar 9 — Canonical Combinatorial Dealership, Order-Polytope Bernstein–Handelman Positivstellensatz, Online Dual Mirror Descent & Optimal Adverse-Selection RFQ Quoting

**Lean 4 module:** `lean/SemArb/CombinatorialDealership.lean` (14 exported theorems, zero `sorryAx`, zero warnings, audited strictly on `[propext, Classical.choice, Quot.sound]`).  
**Python & Stage 2/3 realization:** `semarb/growth/combinatorial_dealership.py`, `semarb/growth/coverable_policy.py`, `semarb/latent/controller.py`, and `semarb/live/universal_executor.py`.

### Verified theorems & structural exploits

- **Joint Acquisition–Packaging–Collateral Strong Minimax Duality (`dealership_joint_acquisition_packaging_strong_duality`, `dealership_reservation_ask_and_penny_collateral_tax`, `exploit_boolean_3cycle_packing_beats_all_singles_and_pairs`, `exploit_cardinality_k2_superadditive_packing`):**
  1. Lifting `DealershipRes Ω := Option Ω` directly into Pillar 3's `unified_nonAtomic_collateral_strong_duality` proves unconditional zero-gap strong duality over arbitrary parent acquisitions $y \in [0, \bar{y}]^M$ and arbitrary $k$-leg customer claims $x \in [0, q]^N$ subject to world-by-world coverage $\sum_j x_j H_j(\omega) \le R_0(\omega) + \sum_i y_i P_i(\omega)$ and gross collateral $\sum_i c_i y_i + \sum_j \beta_j x_j \le B_0$:
     - Endogenous customer **state-price measure** $\mu^* : \Omega \to \mathbb{R}_{\ge 0}$ and **capital shadow price** $\lambda^* \ge 0$;
     - Parent acquisition threshold $\sum_\omega \mu^*(\omega) P_i(\omega) > (1 + \lambda^*) c_i$ (eliminating single-combo `cv > cov_cost` blindness!);
     - Exact gross-collateral reservation ask $p_j > \frac{\sum_\omega \mu^*(\omega) H_j(\omega) + \lambda^* + (1 + \lambda^*) f_j}{1 + \lambda^*}$ automatically taxing penny combos when $\lambda^* > 0$.
  2. *Two super-additive packing exploits:* Pure Boolean fractional-cube **3-cycle** $H_1 = A(1 - x_1)x_2,\; H_2 = A(1 - x_2)x_3,\; H_3 = A(1 - x_3)x_1$ satisfies $H_1 + H_2 + H_3 \le A$ across all of $[0, 1]^4$ (exact decomposition $1 - \sum = x_1 x_2 x_3 + (1 - x_1)(1 - x_2)(1 - x_3) \ge 0$): every singleton loses `-$0.40` and every pair loses `-$0.10`, while packing all 3 onto 1 unit of $A$ locks **`+$0.20`**. Under Top-2 cardinality ($x_1 + x_2 + x_3 \le 2$), every singleton loses `-$0.20` and every pair loses `-$0.40`, while all 3 on `2 A` lock **`+$0.10`**.

- **Real Algebraic Geometry — Order-Polytope Bernstein–Handelman Positivstellensatz (`order_polytope_handelman_exact_sharp_bound`, `order_polytope_weighted_power_bound`, `counterexample_handelman_strictly_beats_mccormick`):**
  For any $r, s \ge 1$ and any entailed poset chain $0 \le u_1, \dots, u_r \le t \le v_1, \dots, v_s \le 1$,
  \[
  \Big(\prod_{i=1}^r u_i\Big)\Big(\prod_{j=1}^s (1 - v_j)\Big) \;\le\; t^r (1 - t)^s \;\le\; \frac{r^r s^s}{(r + s)^{r + s}},
  \]
  attained sharply at $t^* = r / (r + s)$ (`1/4` = **2×** sharper than McCormick LP `1/2` at `(1,1)`, `4/27` = **3.38×** sharper at `(2,1)`, `27/256` = **4.74×** sharper at `(3,1)`), wired directly into `_solve_component_max_deficit` (`coverable_policy.py`) via transitive entailment reachability + cardinality AM–GM cuts.

- **Online Dual Mirror Descent ("Best of Many Worlds" — `projected_dual_mirror_descent_step_bound`, `online_dual_subgradient_exact`, `online_dealership_dual_mirror_descent_regret`, `online_dual_mirror_descent_sqrt_T_bound`):**
  Lifting Balseiro–Lu–Mirrokni (2023/2025) to combinatorial state-price + collateral space (`θ_{t+1} = max(0, θ_t - η (ρ - x_t a_t))`) proves exact non-asymptotic regret $\sum_{t < T} (D_t(\theta_t) - D_t(\theta)) \le \frac{\|\theta_0 - \theta\|^2}{2\eta} + \frac{\eta}{2}\sum_{t < T}\|g_t\|^2$ for ANY adversarial or stochastic arrival stream, yielding exact $R G \sqrt{T}$ sublinear regret at $\eta^* = R / (G \sqrt{T})$.

- **Optimal Two-Sided RFQ Quoting Under Adverse Selection & 3-Axis Compounding Dominance (`optimal_rfq_markup_inverse_hazard_global`, `internalization_vs_externalization_threshold_iff`, `reusable_shared_bp_multiwave_compounding_dominance`):**
  1. For log-concave acceptance intensity $\Lambda(\delta) = A e^{-k\delta}$ and adverse-selection/price-reading cost $\zeta \ge 0$, markup $\delta^* = 1/k + \zeta$ globally maximizes expected RFQ surplus $\Lambda(\delta)(\delta - \zeta)$ with exact surplus $(A/k) e^{-(1 + k\zeta)}$.
  2. Internalizing inventory via RFQ flow dominates immediate externalization iff $S_{\text{rfq}} + (V_{\text{inv}} - V_{\text{ext}}) > \rho \tau_{\text{wait}} B_{\text{rel}}$, and strictly improving any axis of `(shared-BP breadth n ≥ 1) × (0%-maker + multi-wave log-gain g_P9 ≥ g_1) × (faster collateral release τ_P9 ≤ τ_1)` strictly raises long-run compounding rate $\rho_{\text{P9}} > \rho_1$.

### Checkable Realization Contract (Pillar 9)
1. **Zero-gap LP certificate:** Every call to `solve_joint_dealership_packing_lp` independently evaluates the Theorem 9.1 dual expression at HiGHS's `(μ*, λ*)` and verifies `duality_gap_usd <= 1e-5`.
2. **Exact quotient soundness:** `_select_active_splitting_vars` collapses monotone single-polarity non-parent legs to their claim-maximizing active value with zero loss of exactness and conservatively bounds any dropped overflow variables.
3. **Factored order-polytope cut soundness:** `compute_obligation_handelman_cuts` enforces disjoint factor sets `(U(t), ¬V(t))` over transitive entailment reachability and emits BOTH constant bounds `z_o <= B_H` AND factored linear cuts `z_o <= B_H * val(l')` for every co-factor `l' ∉ used_factors` (preserving homogeneity in parent variables and recovering exact `23/27` capacity on `+1 C - 1 (C ∧ U1 ∧ U2 ∧ ¬V1)` under `U1, U2 <= T <= V1`), strictly sound on `[0, 1]^V ∩ Ω_E`.
4. **Canonical full-denominator conservation & lot-split invariance:** `RestingPassiveOrder` fill transitions + PMUS shared-BP auto-cancel cascade + scale-invariant Theorem 9.3 online dual tracking live strictly inside `UniversalExecutionEngine` (zero parallel replay simulators), maintaining `free_bp + locked_bp == B_0 + realized_pnl` identically across all paired and unpaired lots and exact lot-split-invariant partial-lot encumbered residual basis (`u_enc = max(0, q_enc * c - S_prev) / q_enc`).

---

## Pillar 9.2 — `s1-lab` Seam Bridge & CFTC-Safe Disjoint Passive-Exit / Redeployment Conservation

**Lean 4 module:** `lean/SemArb/PublicationSeam.lean` (`5` exported theorems, zero `sorryAx`, zero warnings; `s1_derivation_stratum_and_trace_sound` uses zero axioms, remaining 4 strictly on `[propext, Classical.choice, Quot.sound]`).  
**Python & Stage 2/3 realization:** `semarb/growth/publications.py`, `semarb/latent/controller.py`, `semarb/growth/coverable_policy.py`, and `semarb/live/universal_executor.py`.

### Verified theorems & invariants

1. **Stratum Non-Interference, Self-Adjusting `ReadTrace` & Cryptographic Scope (`s1_derivation_stratum_and_trace_sound` — zero axioms):**
   - Proves a published `s1-lab` derivation is admissible ONLY when `stratum ≠ queryHyp`, EVERY active listing's SHA-256 fingerprint & governing PDF SHA-256 hash matches, AND EVERY recorded `ReadTrace` entry (explicitly including empty governance reads `("gov", (domain,)) -> EMPTY_GOVERNANCE_REPLY_DIGEST`) remains unchanged; any single mutation invalidates reuse unconditionally.
2. **Pro-Rata Tie Split Unit Payout Cap (`prorata_tie_preserves_unit_payout_cap`):**
   - Proves that whenever governing product terms (e.g. verbatim PMUS `EWC.pdf` / single-winner `TAC.pdf` clauses) divide a `$1` pool pro-rata (`$1/m`) across $m \ge 1$ tied winners, $\sum_{i \in E} y_i \le 1$ and $\sum_{i \in E} q_i y_i \le Q_{\max}$ hold identically without inflating tie buffers — strictly separating pro-rata unit pools from full-dollar multi-winner nominations (`k = 5..10`).
3. **Non-Convex `RandomSet` / `PBox` Credal Settlement Short-Basket Valuation (`credal_pbox_settlement_short_basket_floor`):**
   - Proves two exact pre-collapse laws over any `s1-lab` `RandomSet` / `PBox` `{(F_j, m_j)}`:
     - Unconditional worst-case structural floor is governed strictly by the global supremum cap $K_{\sup} = \sup_j \sup F_j$: $P_{\text{net}} - \sum_i q_i y_i \ge P_{\text{net}} - K_{\sup} q_{\max}$ (certifying `losslessDisagreementCollapse` while making premature `[1, 5] → 1` collapse impossible);
     - Exact Choquet lower expected surplus is $P_{\text{net}} - (\sum_j m_j \sup F_j) q_{\max}$.
4. **CFTC-Safe Disjoint RFQ vs. Passive-Exit Partition (`disjoint_rfq_exit_partition_preserves_coverage`):**
   - Proves that partitioning owned inventory $Q$ into disjoint RFQ cover $Q_{\text{rfq}}$ and resting `0%`-maker passive exit $Q_{\text{exit}}$ satisfying $Q_{\text{rfq}} + Q_{\text{exit}} \le Q$ preserves nonneg post-exit residual $(Q - Q_{\text{exit}}) P(\omega) - Q_{\text{rfq}} H(\omega) \ge 0$ across ALL worlds even if the resting passive exit fills concurrently — guaranteeing zero double-encumbrance AND strict CFTC PMUS Rule 5.3(n)(vii) compliance without ever canceling or modifying straight orders in reaction to an RFQ.
5. **Passive Exit BP-Release Conservation & Redeployment Dominance (`passive_exit_redeployment_dominates_unpaired_hold`):**
   - Proves exact bankroll conservation across every passive `0%`-maker exit: $(\text{free\_bp} + q p_{\text{exit}}) + (\text{locked\_bp} - q c) = B_0 + (\text{pnl} + q (p_{\text{exit}} - c))$, and exact redeployment dominance over unpaired idle holding iff $q (p_{\text{exit}} - c) + \lambda q p_{\text{exit}} > S_{\text{wait}}$.
6. **Layer 0 Exact Monotone-Gauge Quotient (`_solve_component_max_deficit` in `coverable_policy.py`):**
   - Eliminates unconstrained single-polarity variables (`v ∉ constrained_vars` entering `f(x) = ∑ q_o z_o - ∑ q_p w_p` affinely with constant derivative sign) to exact `0`/`1` fixed points prior to bitmask/MILP evaluation — zero approximation over both `{0, 1}^V` and `[0, 1]^V ∩ Ω_E`, accelerating 26-snapshot / `21,948`-print live-tape replay `13.1×` (`342.86s → 26.22s`).





