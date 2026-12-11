# Exact conservation and growth certificates

The executable boundary has three connected parts: source-bound account conservation,
static joint-portfolio growth, and time-normalized policy growth. The policy derives its
cash rewards through the same posting-term and prefix-funding functions used by account
conservation, and both growth certificates use the same exact rational logarithm.
Proposal code constructs witnesses; `exact` decides whether those witnesses establish
the submitted claim.

These are certificates for declared economic models. A successful check does not establish
that a scope compiler included every governing world, that a collector reached account
inception, or that a predictive law is calibrated. The interfaces preserve those obligations
instead of treating numerical equality as evidence for them. The full acceptance outcomes
remain in [ACCEPTANCE.md](ACCEPTANCE.md).

## Executable and formal interfaces

| Boundary | Rust entry points | Lean entry points |
|---|---|---|
| Account history and attestation | `conservation::{check_inception_coverage, check_attestation_binding, check_posting_uniqueness, check_conservation}` | `Realization.ConservationAdmission.{check_inception_coverage_spec, check_attestation_binding_spec, check_posting_uniqueness_spec, check_conservation_spec, check_conservation_zero_residual}` |
| Causal posting amounts and continuation funding | `conservation::{check_posting_term, check_cash_path, check_continuation_transition, releasable_after_reconciliation}` | `Realization.Conservation.{check_posting_term_spec, check_cash_path_spec, check_continuation_transition_spec, releasable_after_reconciliation_spec}` |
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

An account coordinate reconciles from zero only after a nonempty inventory of required
history streams has source-supported inception coverage. Coverage must name the keeper
attestation cut that it covers. An endpoint reaching the end of its recent-history window
does not prove that the account began there.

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
collectors still have to emit the complete causal, inception, and position-inventory facts.
The retained fixtures here do not establish full live inception tie-out on all four venues.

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
checker before returning `CertifiedPolicySolution`. The current desk scope assembler is
not yet a production emitter of this full policy model; connecting actual queue, latency,
recovery-time, and governing-support evidence is the next integration boundary.

## Verification and acceptance status

The machine-readable verification receipt and independent review are kept in
`reports/economic_certificate_verification.json` and `reports/economic_certificate_review.md`.
They distinguish mathematical controls, retained exchange replays, complete gate results,
and unavailable private evidence. They are the source for current test counts and timings.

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
