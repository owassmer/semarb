# Exact conservation and growth certificates

The executable boundary has three connected parts: source-bound account conservation,
static joint-portfolio growth, and time-normalized policy growth. The policy derives its
cash rewards through the same posting-term and prefix-funding functions used by account
conservation, and both growth certificates use the same exact rational logarithm.
Proposal code constructs witnesses; `exact` decides whether those witnesses establish
the submitted claim.

These are certificates for declared economic models. A successful check does not establish
that a scope compiler included every governing world, that a collector delivered every
posting, or that a predictive law is calibrated. The interfaces preserve those obligations
instead of treating numerical equality as evidence for them. The full acceptance outcomes
remain in [ACCEPTANCE.md](ACCEPTANCE.md).

## Executable and formal interfaces

| Boundary | Rust entry points | Lean entry points |
|---|---|---|
| Account statements and term applications | `conservation::{check_explained, compare_amounts, sum_postings, check_posting_uniqueness}` | `Realization.Conservation.{compare_amounts_spec, sum_postings_spec}`, `Realization.ConservationAdmission.check_posting_uniqueness_spec`; `check_explained`, their composition, has no refinement theorem yet |
| Causal posting amounts and continuation funding | `conservation::{check_posting_term, check_cash_path, check_continuation_transition, releasable_after_reconciliation}` | `Realization.Conservation.{check_posting_term_spec, check_cash_path_spec, check_continuation_transition_spec, releasable_after_reconciliation_spec}` |
| Source-applied cumulative order fees | `conservation::check_cumulative_fee_posting` | `OrderFeeConservation.{check_cumulative_fee_posting_spec, check_cumulative_fee_posting_established}` |
| Exact logarithm | `logarithm::log_interval` | `Realization.Logarithm.{log_interval_spec, log_interval_sound, log_interval_positive}` |
| LP feasibility | `certificate::{check_lp_primal, check_lp_dual}` | `Realization.LinearKernel.{check_lp_primal_spec, check_lp_dual_spec}` |
| Static nonlinear growth | `growth_certificate::check_growth` | `Realization.GrowthCertificate.check_growth_sound` |
| Policy cash and moments | `policy_certificate::derive_policy_moments` | `Realization.PolicyCertificate.derive_policy_moments_spec` |
| Complete policy admission and growth consequence | `policy_certificate::check_policy_certificate` | `Realization.PolicyCertificate.{check_policy_certificate_spec, check_policy_certificate_sound, check_policy_certificate_growth_sound}` |

The realization proofs refer to the functions in generated `Exact.Funs`, not hand-written
copies of their algorithms. Their premises state input representation, dimensions, and
finite machine storage bounds. They do not assume that a proposed LP dual is feasible,
that supplied cash amounts match the term, or that the returned growth inequality holds.
The arithmetic and admission proofs also include positive controls: appropriate valid
inputs are admitted, so a checker that always rejects cannot satisfy those specifications.

`SemArb.lean` imports the complete chains. The default `Audit` target checks every local
Lean file and every theorem, definition, and opaque declaration for custom or nonstandard
axioms. `FoundationsAudit` separately checks the mathematical corpus without loading the
Rust extraction.

## General venue model and concrete realization

The venue-neutral vocabulary already exists in `World.Schema`, `World.History`, and
`World.Evidence`: protocol states and steps, atomic packages, permitted sides, account
entitlements, keeper attestations, conversions, sequence coverage, pagination, and
request-scoped streams. These declarations distinguish the economic and evidential facts
that a concrete implementation must preserve. They do not themselves execute a protocol.

`Realization.Desk.DeskFold` is a refinement contract. Its `abs_correct` and `faithful`
fields require proofs about the concrete state, fold, abstraction map, and queries. The
proved `equivariant` identity is the equality between appending one record and taking one
more fold step. It neither forbids a branch on venue identity nor proves that an existing
Rust fold implements the world ontology. No concrete instance for the current
`capture`/`codec`/`intake`/`view` pipeline is supplied by this contribution.

The generic ingestion refactor should implement the existing distinctions directly:

| Mechanism | Facts the realization must preserve |
|---|---|
| Session decoding | Publisher-scoped identities, protocol and connection lifetime, request/subscription ownership, exact values, and the affected stream on reset or completion. Local numeric handles remain inside concrete state. |
| Discovery and coverage | The publisher's pagination or stream-completion rule, every reachable resource, and the evidence cut covered. A completed recent-history query does not establish account inception. |
| Protocol execution | Declared state transitions, permissions, atomicity, expiry, funding and cash effects. A generic transport loop does not establish these economic rules. |
| Books and conversions | Actual shared execution capacity, permitted routes, quantity grids, fees and every funding prefix. Complementary terminal payoffs alone do not identify shared orders. |
| Canonical fold | The same recorded evidence produces the same economic state and answers in live processing and replay; renaming scoped identities preserves corresponding answers. These are distinct obligations. |

Declarative source manifests can drive generation of specialized transport and decoding
code. The economic core should consume the resulting world facts rather than publisher
names. This does not require reintroducing a runtime JSON-schema interpreter or treating
all protocols as stateless messages. Shared-liquidity capacity, cash and funding checks
belong in `exact`; `View` can retain source evidence and indexes. A generic but unrefined
economic deduplication routine in `View` would leave F1's capital-bearing logic gap open.

`World.LiquidityRepresentation` supplies the missing shared-resource result. A quote maps
to a source-identified execution resource and a positive number of resource units. For quote
quantities \(x_q\), resource use is

\[
u_r=\sum_{q:\rho(q)=r}a_qx_q,\qquad u_r\le d_r.
\]

Every alternative that consumes that resource uses the same capacity row. Its route may
still have different fees, funding or timing and remain a separate decision variable.
Removing the alternatives altogether requires more: every native account/asset/prefix cash
coordinate must agree under the unit conversion, and the selected representation must
preserve permissions, executable lot increments and joint execution restrictions. Under
those premises, `cash_aggregate_of_unit_conversion`,
`representatives_preserve_prefix_solvency`, `attainable_objective_iff`, and
`objective_bounds_iff` prove cash conservation, funding preservation, and preservation of
attainable cash-vector objective values and their bounds.

The module also proves the relevant negative controls. Complementary claims can have
independent execution resources, so identifying them deletes a feasible trade. A resource
displayed twice still has one capacity. And replacing one-unit lots with a two-unit
representative can delete an executable quantity despite equal price and resource identity.
Route-dependent latency and other observations outside the cash vector require their own
preservation result before an objective depending on them can be transported. These results
do not supply the missing evidence-to-`VenueEntry` or Rust book-fold refinement.

### Integration with the generic acquisition refactor

The verified certificate component is commit `a351726`, based on `5ffedcd`. The branch
also integrates the generic session and acquisition changes in `d334821`; its `exact`
sources and Lean proofs are unchanged from the verified component. The integration
keeps one canonical native-position attestation for conservation and snapshot queries,
preserves missing valuation currency, distinguishes realized from unrealized PnL, and
keeps private position snapshots out of predictive subjects.

The independent review of `d334821` found three open `SharedBookMirror` defects. A NO
ask becomes a YES bid that the buy-only desk discards, deleting an allowed BUY NO route.
A mirror term or listing tag arriving after a snapshot leaves the old raw book active.
A source-listing halt fails to retire a book whose key was replaced by its mirror.
These are concrete failures of route and observation preservation, not conclusions
drawn merely from an absent proof. The upstream behavior remains unchanged in this
integration; the complete traces and source examination are in the
[independent review](../reports/economic_certificate_review.md).

The repair must preserve native contract, order direction, fees, collateral path and
observation identity while identifying shared resource use separately. Rule activation,
amendment and lifecycle invalidation must update the representations at the same evidence
cut. A canonical display key alone does not enforce a shared action-capacity constraint
or justify removing an executable alternative.

## Conservation, sources, and custody

An account reconciles from its trading inception (ACCEPTANCE B2). Custody of an origin begins
at the first word naming it; the account opens at the venue's first total-cash statement after
custody that places every posting; every later statement must equal the opening plus every
posting since (`check_explained`). A statement the postings do not explain leaves the account
pending, never refuted, and nothing before the opening is a condition.

Each posting names its causing occurrence and governing term. The kernel evaluates the
term's `ScalarExpr` on the occurrence inputs and compares the result with the keeper's
posted amount. The input environment is checked for precisely the inputs used by that
expression; missing inputs cannot become zero. Repeated occurrence/term identities are
rejected within the accounting coordinate. Both signs of a nonzero residual are refused.

Cash coverage also records the cut at which acquisition completed. A newly observed posting
after that cut invalidates the coverage even if later postings net to zero. Backfill between
the keeper attestation and coverage completion is allowed, and identical posting redelivery
does not move the canonical posting's first receipt cut. Each completed acquisition has a
stable identity scoped to the account and asset. Its immutable payload and first receipt cut
remain in the ledger; an exact replay cannot refresh coverage or replace a newer completion.
Conflicting reuse of that identity refuses admission. A distinct completed acquisition must
establish the expanded history before risk-increasing admission resumes.

Cash and native instrument quantities occupy separate coordinates. Native IBKR positions
do not acquire a fabricated currency, and private position and account facts stay out of
predictive world heads. A complete position inventory binds each constituent attestation
by its tape cut; a stale attestation with the same numerical quantity is insufficient.

Governing bodies live in `SourceLineage.revisions`, the same issuer revision history used
by acquisition. `RetainedSourceDocument` computes SHA-256 over the retained body. Historical
posting terms resolve their exact source version, independently of the current revision
head. A digest without its body does not establish retained governing evidence. Digest
agreement proves byte identity; the compiler still establishes which published term
applies to the occurrence.

Historical cumulative order fees carry their complete native execution prefix.
`check_cumulative_fee_posting` requires unique occurrences, positive fills, exact native
cumulative quantities and commissions, and the target occurrence and term identity.
It evaluates the published rule through the existing cumulative fee evaluator and
compares the target signed charge with the last computed fee. Earlier actual charges
are checked separately; matching the target does not establish whole-order agreement.
The extracted-checker refinement also proves computed-fee nonnegativity, quantization
and the cumulative cap, with an input-derived bound on the returned numeric limbs.

`View::order_fee_application` reconstructs that application from native records and
retained governing sources. `check_amount()` compares the arithmetic under the stated
conditions; `check()` additionally requires their applicability, and account funding
uses `check()`. A system-generated order flag does not by itself establish entry
through an API when the published schedule distinguishes entry channels.

Prospective order valuation uses that same published cumulative-cap fold. Empirical
per-price accumulation metadata does not replace the rule. The retained two-fill
control contains two five-contract fills at 0.61: the published formula charges 0.08
per fill, while the native receipt charges 0.08 then 0.09. That one-cent difference
remains an arithmetic refutation conditional on the historical order's entry channel.

Settlement discharge likewise binds the actual payment application to the native
claim rights, governing term and chronology. Signed cash, including a zero-cash
closure, remains distinct from the quantity of the claim being discharged. Opposing
claim rights cannot be collapsed to a scalar position before their cash entitlements
are established.

For a continuation with reserve before the transition \(R\), signed debit \(d\), and
remaining reserve \(R'\), the kernel requires

\[
R' \ge 0, \qquad d+R'\le R.
\]

The releasable slack is exactly \(R-d-R'\), and release also requires reconciled posting
closure. A terminal order status alone cannot release reserves. View and the custody
order boundary consume these verdicts; risk-increasing orders are refused when account
evidence is incomplete, while the existing cancellation path remains available.

The permanent/rolling tape split and torn-tail recovery are upstream mechanisms inherited
from `c558d59`; issuer revision acquisition is inherited from `5ffedcd`. This contribution
connects their retained evidence to the stricter accounting admission boundary. Production
collectors still have to emit the complete causal and position-inventory facts. The retained
fixtures here do not establish a live reconciliation on all four venues.

## Static joint-portfolio growth

For rational nonnegative portfolio coordinates \(x\) satisfying \(Ax=b\), the kernel
recomputes each outcome's after-cost wealth ratio

\[
W_i(x)=\frac{c_i-f_i+\sum_j (r_{ij}-k_{ij})x_j}{B}.
\]

Here \(B>0\) is the declared bankroll, \(c\) is existing cash value, \(f\) is fixed cost,
\(r\) is cash flow, and \(k\) is cost per position unit. Candidate wealth must be strictly
positive in every supplied structural outcome, including outcomes assigned zero probability
by every supplied law. The continuation value \(v_i\), when present, is fixed input to this
static objective.

The credal domain contains real probability vectors of the form \(p=Pz\), where
\(z\ge0\) and \(Cz=d\). Projection coordinates can include auxiliaries; they are not
misidentified as additional outcomes. Membership also requires nonnegative normalized
projected probabilities.

The lower certificate uses rational logarithm endpoints and an LP dual over the lifted
probability domain. It proves

\[
L\le\sum_i p_i(\log W_i(x)+v_i)\qquad\text{for every }p\in K.
\]

The upper certificate checks actual adverse laws from the same domain, their probability
mixture, tangent log bounds at positive reference wealth, and a second LP dual over feasible
portfolios. For every feasible rational portfolio with positive wealth in every supplied
outcome, its robust guarantee cannot exceed \(U\). The returned values satisfy
\(L\le U\), `gap = U - L`, and the requested maximum gap.

`log_interval` uses dyadic range reduction and a rational series with a proved remainder.
No floating-point logarithm enters the certificate. The proposer reuses this function and
returns the kernel's own bracket in `CredalKellyAllocation`; it does not relabel its search
objective as a verified optimum.

This interface certifies the declared affine cash/cost model. Rounded ticket fees, dynamic
tiers, integer lots, nonconvex execution choices, and unbounded payoff domains need a faithful
representation and their corresponding support/fee certificates. Supplying an affine
benchmark charge does not establish a venue's fee schedule. Static support coverage is a
compiler obligation, not a Boolean flag accepted by the checker.

### Normalized settlement circuits

`exact::circuit::check` consumes observations, their units, the sort of every slot,
shallow `ScalarExpr<usize>` instructions and ordered guarded outputs. Only unit-scale
ratios enter the normalized interface. Predicates take 0 or 1, scalar observations
and active awards lie in [0,1], and intermediate counts and differences need not.
Every operand must name a prior slot, including the unused arms of a choice.
Missing observations propagate through dependent steps, but a zero divisor selects
only its declared alternative. A successful absent output means its guard was false;
an unobserved active output or guard instead rejects the request. The caller must
request the eligibility and clause guards independently of the payment slots.

`SemArb.Realization.Circuit.check_spec` proves that, for a validated program with
in-bounds references and sufficient machine capacity, each successful projection
agrees in order and value with every rational completion of the observed inputs
and the graph equations. This neither chooses a legal interpretation nor licenses
an issuer, a complementary payment, release time, funding or execution.

### Issued joint laws at the economic cut

The production entry point accepts an optional assessment and always returns the
independent exact-only result in the same field:

```rust
pub fn decide_view(
    view: &View,
    corpus: &Corpus,
    assessment: Option<&decide::ShadowAssessment>,
    config: &DecideConfig,
) -> DecisionSummary;

// DecisionSummary
pub economic: Option<EconomicDecision>;
pub shadow: Option<Result<EconomicDecision, String>>;
```

`decide::ShadowAssessment::from_journal` reconstructs the issued law and its prior
calibration sequence through `Journal::at_economic_cut_with_reading`. The assessment
retains its checked desk privately. The caller uses `assessment.view()` at its recorded
time; a different view or time produces a shadow error while the exact-only branch still
runs. The issued manifest digest, tape identity, exclusive evidence cut, issue sequence,
protocol and surviving hypothesis identities remain attached to the result.

The independently checked native coordinates bind each claim, currency, payout range and
public source version. Public inline clauses are pinned to the actual declaring record,
not to the listing's aggregate record list. Private balances, positions, fee tiers and
loss authorizations do not construct this predictive domain. Finite forecast rows are
integration coordinates for the conditional law; they do not declare the complete hard
support. Interior payouts retain their exact amounts.

For calibration, `exact::certificate::check_grow_step` checks a nonnegative predictable
factor against every vertex of the declared conditional law. An issue stakes a fraction
\(1-f\) of the *available* evidence, not of prior unsettled stakes. Only a completed
grade before the exclusive cut releases the return. Both shadow receipts identify each
survivor's available `wealth`, outstanding principal `pending_stake` and count of
completed positive stakes `settled_stakes`. None is spendable trading capital.

Under the conditional null, available evidence plus the conditional value of outstanding
returns is a nonnegative supermartingale: at commitment the expected return is at most
the stake, and settlement transfers that return into available evidence. Available
evidence alone is a lower bound, so its crossing of \(1/\alpha\) is also subject to
Ville's anytime bound. The journal verifies prospective issuance, the complete recorded
prefix, observation order and the exact multipliers.
The population premise remains that the declared family contains the data-generating
conditional law; replay and arithmetic do not supply that premise.

The economic lowerer consumes the union of surviving **joint** laws. For one static
expectation, minimizing over that union is equivalent to minimizing over its convex hull.
Each surviving lifted domain receives a separate nonnegative mixture weight, and its
entire joint projection is retained. There is no reconstruction from marginal
probabilities. This convexification is confined to the static expectation and is not
used as a persistent transition model.

The original native funding, fee, depth, reserve and payout-support constraints remain
in the sparse portfolio problem. Its original worst-wealth row has probability zero
under every conditional law but still must have strictly positive wealth. For the
current bounded affine claim representation, the endpoint inequalities cover the entire
native payout interval. Covered factor payoffs on each additional probability row are
recomputed through `exact::conservation::{claim_value, funded_binary_claim}`; uncovered
factors retain their original support bound.

`proposer::sparse_portfolio::propose_joint_portfolio` searches with exact tangent cuts and
returns an independently checked bracket. A master-dual mixture retains both its joint
law and its law-weighted tangent slopes. The positive reference
\(\bar p_i / \sum_j \alpha_j p_{ji}/r_{ji}\) preserves that mixed gradient; finite
logarithm intervals and the resulting full-domain upper bound are checked again.
Rational search-point projection changes the
points evaluated, never the constraints or the certificate domain. Native lot rounding,
side netting, fee evaluation and book sweeping then produce the executable candidate.
`recertify_joint_portfolio` checks that candidate again through
`exact::sparse::check_sparse_growth`, retaining the adverse-law mixture used for the
upper bound. Pool funding and shared depth are checked separately through the same
native mechanisms used by the exact-only branch. The reported post-grid gap includes
the loss from those execution transformations.

Each native currency receives the same joint law, marginalized by its actual cash
payoffs. Shared capacity used by an earlier currency remains reserved in later
subproblems. Their brackets remain conditional native-currency brackets; summing them
does not establish whole-bankroll growth in a common numeraire.

The read-only CLI evaluates an actual issued record at its original economic cut:

```sh
desk decide TAPE --shadow-issue SEQ --shadow-output assessed.json
```

The paired artifact contains the unchanged canonical exact result and the separately
identified shadow result or error. `--persist-economic` retains the existing exact-only
record schema. A paired artifact is not an exact decision record. The shadow commits
the shared compiled source identity and retains its own complete numerical problem,
avoiding a second copy of the account and source graph.

Continuous read-only observation and cold verification use a separate directory:

~~~sh
desk shadow TAPE --shadow-output DIRECTORY
desk verify-shadow TAPE --shadow-output DIRECTORY
~~~

The ordinary tail decision remains exact-only. The follower and the independent
journal commit the contiguous sequence of canonical envelopes through the last
forecast, including intermediate non-forecast records. Within each batch the
observer visits distinct issues by exclusive evidence cut, checking the economic
cursor against the issuer replay's prefix digest at each cut. Calibration uses only
receipts and grades available at that particular issue, even when the journal has
advanced further. A later batch citing an older cut requires a fresh prefix, never
a substitution of the current view. A standalone check also reopens the tape.
This avoids replaying genesis per issue on advancing cuts; the journal still keeps
forecast histories and rebuilds the model cursor on model changes. It writes
one synced file per tape identity and physical issue sequence. A calibration refusal
(e.g. no prior settled stake) is recorded separately from a paired valuation. A
retransmission creates no additional pair. A restart compares existing bytes rather
than replacing them. Verification requires every expected file, compares every byte
including the end of the file, and refuses a run with zero successful pairs. These
are replayable conditional studies, not production approvals. They require the
original journal prefix and immutable model and source blobs to remain readable.

The assessment supplies a settlement law. Continuing-policy valuation additionally
needs source-bound action-conditional execution, funding and release paths, elapsed
times, information states and their persistent joint laws. These remain the inputs to
`PolicyModel`; a terminal payout distribution cannot supply them by implication.

The producer-to-consumer correspondence is
\((\text{information state},\text{complete native act},\text{structural outcome})\)
to its settlement row, cash paths, elapsed time and successor state. A persistent
calibration hypothesis permits its conditional convex weights to change between
issuances; it does not identify one fixed transition kernel for every future action.
The policy must select between complete baskets according to its common action
probabilities. Executing the union of all positive-probability action names has a
different cash path. The conditional studies below do not supply the production
transition law, and the source-binding admission requirement remains in force.

### Static separation and execution forecasts

From the Rust workspace, run

~~~sh
cargo run --release --locked --offline -p desk --example issue_frontier -- TAPE DIRECTORY
~~~

The example verifies the existing paired artifacts and reads each authenticated
assessment. For each joint law domain, it maximizes the common distance inside
all observed bid and ask constraints, expressed as a fraction of each claim's full
payout. Every displayed level enters the extremum for its claim and side. A single
lift must simultaneously price all claims. The kernel checks the LP primal, dual,
objective and projected probability law. A strictly positive distance rules out
strictly positive robust expected log growth for nonzero fixed baskets taken from
flat inventory at those prices with nonnegative charges and positive final wealth:
expectation is linear in the law, and log growth is bounded above by relative
cash gain. A convex combination suffices for this static upper bound. A negative
distance alone does not certify an executable opportunity. This argument says
nothing about an inventory hedge, a subsidy, a maker fill or an exit.

A plan committed before issue may also specify joint paths conditional on each
settlement row, with fill quantities, prices, roles and times per leg. The response
keeps the hypothesis and vertex index across baskets. Gross terminal sensitivity
can be computed from those paths even when the forecast is right-censored; no
recovery clock or credit is inferred from the censoring horizon. Settlement-law
survival does not validate the conditional execution distribution, and no plan
can be attached retrospectively to an old forecast.

### Joint reservation at an evidence cut

A reservation book compiles baskets against a borrowed view and its recorded
clock. It reconstructs the original native order sweep, checks exact wire decoding,
and indexes the remaining cash, route, underlying resource and applicable loss
limits separately. A nonblocking critical section stages the remaining commitments
and publishes all debits together, only after the last check succeeds. There is no
release on a request, refusal, or dropped receipt. The caller must share the same
book across competing requests. A shadow reservation returns only exposure and
payload digests; it does not change the tape or a balance. The wire consumer no
longer trusts a caller-editable decision flag. It additionally requires production
identity, keeper conservation, operator authority and an independently reconstructed
admitted growth selection. This local reservation is not a durable custody WAL,
a clock check immediately before transmission, a release acknowledgement, or a
source of production eligibility.

## Time-normalized policies

`PolicyModel` supplies states, segregated pools, actions, structural outcomes, elapsed
times, and complete joint transition laws. A law is chosen once for the trajectory. The
candidate cannot select a different favorable law at each state or action. Its randomized
decision probabilities are shared across laws and must agree across states in the same
information class.

Every outcome contains native cash postings and maintenance requirements at every prefix.
The kernel verifies the posting terms and path funding, derives terminal wealth, checks
the declared successor state, and constructs log-gain intervals. It then computes expected
gain, elapsed time, and successor probabilities from those checked outcomes. There is no
caller-supplied expected reward that can bypass the cash path. Probability-zero outcomes
still undergo funding and successor checks.

The same occurrence/term uniqueness check used for account conservation applies within each
pool path. A term identity denotes one expression, input arity, and input-scaling law throughout
the model. An occurrence identity denotes one input vector throughout a joint outcome,
including across pools. Alternative outcomes may assign different inputs to the same
hypothetical occurrence; they cannot both happen on one realized path. These consistency
checks precede moment calculation and are part of the extracted-code refinement.

Two coordinate systems state the financial scaling law explicitly:

- `CapitalNormalized` represents states up to one common positive capital scale. Posting
  expressions must satisfy checked positive homogeneity under their declared input
  transformations. Fixed cash fees and rounding to a fixed quantum cannot masquerade as
  proportional costs. The source compiler binds those transformations and maintenance
  scaling to the governing economics.
- `NativeBalances` keeps actual native balances. It accepts nonhomogeneous posting terms,
  but closing balances must equal the successor balances exactly. A finite native-balance
  model cannot turn a one-time increase into a fictitious recurrent growth cycle.

The witness contains one common policy, stationary occupancies, per-law lower bias
potentials, a selected-law upper bias potential, and a rate bracket. The kernel verifies
nonnegativity, probability normalization, information consistency, stationarity, unit-time
normalization, policy/occupancy compatibility, all-state lower Bellman inequalities, and
the selected law's all-action upper Bellman inequalities.

Writing \(r\) for expected cash-derived log gain, \(t\) for expected elapsed time, and
\(h\) for the bias, the lower inequality is

\[
r_\pi(s)+\mathbb E_\pi h(S')-h(s)\ge L\,t_\pi(s).
\]

It holds in every state under every declared law. The upper inequality reverses the sign
and holds for every action under the selected persistent law. Telescoping gives, for any
initial distribution and finite horizon, bounds on expected cumulative log gain per
expected elapsed time with the explicit initial/final bias correction. The upper theorem
also covers time-varying competing policies. A favorable recurrent class is insufficient
to prove an initial-state guarantee.

An asymptotic rate claim requires the bias correction divided by elapsed time to vanish.
The theorem does not silently replace a finite-horizon result with that stronger claim.
Calibration of the law family and correspondence of structural outcomes to actual venue
continuations remain evidence obligations of the production model.

`proposer::growth::solve_certified_policy` constructs the witness and calls the exact
checker before returning `CertifiedPolicySolution`. It evaluates seeds from every
whole law and improves the common policy by observable information class. The LP
maximizes the worst Bellman improvement over hidden states and laws, with a
conservative time normalization. Every resulting candidate is evaluated again
with its actual conditional duration. The reported upper witness retains any
remaining gap; this is not a global convergence claim for the search.

### One decision through native cash release

A finite set of actual balances cannot generate a positive recurrent log rate by
returning to the same wealth. For one decision, `economic::release` instead binds
ordered paths to the issue's cash pools, original book and fee terms, retaining
held claims and hold as a real alternative. The compiler prices separate keeper
allocations under the same joint law. Against each pool it reserves every
leg's worst debit before using any proceeds. An explicit disposal must fit
original inventory on both payoff endpoints. It credits sale proceeds and
retires those units, rather than paying their terminal value again. Reservations
can be conservative. A conditional rate for one native cash unit is not a
whole-bankroll rate across other currencies or approval of the issuer's support.
Unsupported account allocations, including mixed-role executions for which no
common accumulator is defined, must not be treated as zero-fee routes.

A path may end with unknown receipt time or with unknown final executions.
These are different games. For fixed terminal gains, unchanged future costs
and independent right-censoring rays, elapsed is a **lower endpoint** on the
marked paths. Let A be the endpoint game's value, B the value on the face
using no positive-mass censored path under any law. The worst-completion
value is max(B, min(0, A)), omitting B for the empty face. Any positive
weight on such a path permits some law's duration to grow arbitrarily, so a
positive floor is impossible for that mixture. Negative returns are worst at
the shortest time. See World.ReleaseGame.time_ray and recovery_feasible.
The solver checks both LP witnesses and retains every structural cash path,
including zero-mass ones. An unresolved fill count is not a fixed payoff;
such an action remains in the receipt, outside both bounds.

Programs choose a whole basket against hold, not the union of actions with
nonzero probability. The command cursor branches only on earlier observations
(including actual execution amount, price and liquidity role). An unrecognized
history requires repricing. A wire commitment is a round-trip-checked digest,
not a license to transmit or an attestation of fill or release.

For action probabilities x and each law h, divide the expected log gain by the
expected elapsed time **after** mixing both with x. The release solver bisects
on the sign of the maximin expected excess (gain minus trial rate times elapsed
time). The kernel derives the native path moments and checks two feasibility
witnesses: at L the same x has nonnegative lower excess for every h, and at U
one distribution over h has nonpositive upper excess for every action. The latter
implies that for each competitor at least one original h caps its rate at U;
the mixture need not itself be an admissible law. `World.ReleaseGame.bracket`
proves that implication assuming the bound rows, moment enclosures and positive
durations. The proof does not establish the correspondence of the issued model
to real queues, legal settlement rules, release times, or executable routing.

### Recorded capital cycles

`desk execution TAPE` independently replays decisions at their own evidence
cuts. A linked WAL binds a decision, ordered basket, deadline, private keeper
allocation and encoded instructions. A transport receipt additionally binds
the run and intent sequence. It measures local write/response intervals,
not venue arrival. Missing acknowledgements are not negative executions.
Clock watermarks are prefix maxima within a run, never across restarts.

The private ledger closes a settled group only with matching native orders,
terminal counts, the original limits, one application per posting, covered
position discharge and spendable cash. A group sharing a net payment books it
once. Positive cash does not enlarge a loss cap: the group replaces its own
provisional charges with max(0, −sum(signed cash)). A corrected count reopens
the reserve without erasing the first release. A later balance by itself
neither extends historical coverage nor resets that clock. This mechanism
cannot assign an unlinked historical lot to a new strategy. It does not
certify future fee adjustments, unobserved holds or an unrelated account.

Only the public action and observation projection enters the empirical
continuation measure. It includes incomplete baskets and right-censored
intervals; repeated snapshots cannot duplicate an intervention. Empirical
identification bounds do not by themselves calibrate the next policy.

## Verification and acceptance status

The earlier certificate-study receipt and independent review are kept in
`reports/economic_certificate_verification.json` and `reports/economic_certificate_review.md`.
They distinguish mathematical controls, retained exchange replays, complete gate results,
and unavailable private evidence at their recorded revisions. The timings below describe
that study, not the later joint-law search or the complete production decision path.

The exact static control has a returned gap below \(3\times10^{-12}\). The measured release
run checked each scope 1,000 times:

| Scope | Thread CPU median / observed p99.9 | Wall time median / observed p99.9 |
|---|---|---|
| `PortfolioCertificateControl` | 1.724 ms / 5.194 ms | 1.724 ms / 5.195 ms |
| Retained PMUS book, all 14 offer levels | 18.255 ms / 41.781 ms | 18.275 ms / 43.659 ms |

The retained-book problem has two outcomes, 15 constraints and 29 portfolio coordinates.
Its declared affine fee is $0.0001 per contract and its candidate gap is about 0.02042.
Those figures measure certificate checking on those scopes; they do not establish optimal
live capacity, venue fee fidelity, or microsecond performance.

The contribution advances B2, C1, C2, and F1 without marking any of those complete. Remaining
acceptance work includes full live source/account coverage, complete production scope and
policy compilation, nonaffine execution economics at the static boundary, measured law
calibration, full real-tape private replays, and the required latency. No live order or
transfer is needed to verify the mathematical contribution.
