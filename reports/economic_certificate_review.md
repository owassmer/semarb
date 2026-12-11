The contribution adds real refinement work for the three new checkers, but it does not yet establish an operating economic path from recorded evidence to an admitted, time-normalized portfolio decision. The conservation gate is connected to custody; the evidence that would satisfy it is not. The policy and static growth certificates have the opposite problem: their mathematical admission paths are substantial, but neither is connected to the desk’s decision path.

Two additional admission defects were present in the implementation I examined: policy paths could count the same occurrence and term twice, and cash conservation could reuse completed history coverage after new offsetting postings arrived. Those findings were sent to the implementation owners. Repairs were in progress when this review was returned; I have not treated an added test or an announced repair as verification of the repair.

## Findings

### High — The new account admission requirement has no production evidence producer, so ordinary decoded accounts cannot pass it

`View::check_account_conservation` in `rust/view/src/state.rs` requires inception coverage pinned to the keeper attestation, a term and occurrence for every cash posting, retained governing source bytes, and account-wide position inventory and coverage. `View::check_funded` now requires that verdict, and the non-cancel custody path in `rust/capture/src/orders.rs`, around line 1004, independently applies the same gate.

That is a useful failure boundary. But no production constructor of `AccountFact::InceptionCoverage`, `AccountFact::Occurrence`, `AccountFact::PostingTerm`, `AccountFact::PostingCause`, or `AccountFact::OrderPostingClosure` exists in the inspected codec, capture, intake, desk, or proposer code. The constructors are in `rust/view/tests/conservation.rs`, whose header correctly describes its inputs as constructed evidence states.

The new PMUS decoder emits position changes and attestations, and IBKR emits position attestations, but neither emits the complete position inventory, inception coverage, occurrence, and term evidence required by `check_account_positions`.

`Fold::take` in `rust/intake/src/fold.rs` still turns `FRAME_KIND_HISTORY_COMPLETE` into the legacy `Event::HistoryWindow`. It does not establish the new source-supported coverage and posting obligations. A legacy `CashCheck::Reconciled` consequently cannot authorize funding.

The economic consequence is concrete: replaying the real account records does not reach the new positive admission path, and risk-increasing sends are refused. This is not a reason to relax the gate. It is a missing connection between acquisition, the account fold, and admission. B2’s full-history reconstruction and C1’s usable funding admission remain incomplete.

### High — A policy path can count one credited occurrence twice

At examination, `checked_path_postings` in `rust/exact/src/policy_certificate.rs`, around line 447, checked scaling and evaluated each `PolicyPosting` independently, then appended every accepted amount. It did not apply the occurrence-and-term uniqueness rule implemented by `check_posting_uniqueness` in `rust/exact/src/conservation.rs`.

A complete counterexample is a one-state, one-action, deterministic, capital-normalized policy with opening cash 1, elapsed time 1, and the same posting appearing twice in one pool path. Let the posting reference occurrence 7, inputs `[1/10]`, term 11, expression `Input(0)`, and capital scaling. Each individual application checks. The cash path closes at `6/5`, and a policy witness using the logarithm enclosure of `6/5`, policy weight 1, occupancy 1, and zero bias satisfies the remaining checks. The economic occurrence entitled the account to `1/10` once.

The refinement does not catch this because its economics is defined from the list that the executable function accumulates. It proves the arithmetic of that list; uniqueness was absent from both the path admission and its economic premise.

The gate belongs within each pool path. Reusing a term across distinct occurrences is legitimate, and repeating a hypothetical occurrence across mutually exclusive outcomes is not the same as charging it twice on one realized path.

There is a related identity obligation to examine while repairing this: policy entries each embed their own `Occurrence` and `PostingTerm`. Separate entries can reuse an occurrence ID with different input vectors, or a term ID with different expressions. The canonical account fold rejects such conflicts through its occurrence and term maps; the inspected policy path had no equivalent consistency check. Checking pair uniqueness alone would not establish that those embedded objects represent one consistent occurrence and term inventory.

A new duplicate-posting control was being added during the review. I did not execute it or verify the completed Rust/extraction/proof change.

### Medium — Completed cash-history coverage can remain admissible after new offsetting postings arrive

`AccountLedger::check_inception_cash` checks that the coverage’s attestation cut equals the current keeper attestation cut and compares the sum of current postings with that attestation. `apply_account_fact` stores the attestation cut from `AccountFact::InceptionCoverage`, but at examination it did not receive or retain the receipt cut at which coverage was completed.

Consequently, new postings after completed coverage can escape freshness rejection if their net amount is zero. Start with a covered and reconciled history, then record two new unique postings, `+0.01` and `−0.01`, with otherwise valid posting evidence and no renewed coverage. The old sum still equals the old attestation, so the arithmetic equality does not expose that the supposedly complete history changed.

The needed comparison is against *coverage completion*, not against the receipt time of the balance attestation. A balance may legitimately be recorded before its historical backfill. Identical posting redelivery also must remain idempotent; it is a new posting, not a repeated copy, that changes the known history.

This defect is currently behind the missing evidence producer identified above, but it is an admission problem at the interface that producer will use. A repair was being made concurrently; I did not verify the resulting implementation.

### High — Neither growth certificate determines the desk’s real decisions

`solve_certified_policy` in `rust/proposer/src/growth.rs`, around line 447, has test callers but no caller in the desk or custody path. The static checker is reached from `solve_credal_kelly_log_growth_lp` through `certify_credal_kelly_candidate`, but that allocator likewise does not drive `rust/desk/src/decide.rs`.

The desk still constructs `CandidateMove` with `config.default_recovery_secs`; the default is 3,600 seconds in `decide.rs`, around line 349, and that value is used around line 1003. Its final ordering calls `rank_candidates_by_growth_rate`, which compares `net_gain / recovery_seconds`. That is not the joint expected log-wealth objective certified by the new policy kernel.

There is also no production scope compiler constructing the policy model from recorded executions, governing terms, fee and margin rules, causal information classes, measured recovery times, and coupled predictive laws. `PolicyPosting::term_input_scaling` and the normalized maintenance law explicitly depend on that missing compilation obligation. Retaining a source document establishes its bytes; it does not establish that an arbitrary supplied expression or scaling declaration is the applicable interpretation of those bytes.

The static producer similarly constructs its declared problem with bankroll 1, zero fixed costs, zero unit costs, zero continuation, and caller-supplied strategy returns. That is a valid interface for certifying the resulting declared return problem, but it does not independently establish the returns’ correspondence to executable orders and route fees.

C2’s actual decision-engine outcome therefore does not hold. The missing connection is not an optimization nicety: it determines whether the claimed economics is the economics of an executable action.

### Medium — The new proofs refine the kernel entry points, but the capital-bearing account admission fold remains outside that refinement

The new direct connections are substantive:

- `SemArb.Realization.ConservationAdmission.check_conservation_zero_residual` begins with the extracted conservation checker and obtains zero residual for its supplied posting history and coverage.
- `SemArb.Realization.GrowthCertificate.check_growth_sound` in `GrowthAdmission.lean` begins with extracted `check_growth`, composes the affine cash calculation, log enclosures, primal and dual checks, and adverse-law evidence, and obtains bounds on the declared finite problem.
- `SemArb.Realization.PolicyCertificate.check_policy_certificate_growth_sound` begins with extracted `check_policy_certificate`, composes the actual economic moment calculation and numerical admission, and obtains all-initial-state, bias-corrected bounds on expected log gain divided by expected elapsed time.

Their stated representation, shape, and machine-capacity assumptions are not disguised assumptions that the desired economic inequalities already hold. That distinction matters.

But `apply_account_fact`, `apply_position_fact`, `check_account_positions`, `check_account_conservation`, source retention selection, and `refresh_account_reserves` remain imperative logic in `rust/view/src/state.rs`. These functions choose which facts enter the exact checker, decide whether coverage belongs to the current state, enforce occurrence identity, and determine when reserves can be reduced or removed. They are capital- and state-bearing decisions. They are not extracted with `rust/exact`, and the inspected new Lean proofs do not refine that account fold.

F1’s complete closure cannot be inferred from the new checker proofs or from auditing their axioms. The additions make progress at the arithmetic and finite-model boundary; the shell-to-kernel evidence boundary remains a separate unresolved obligation.

## What the recorded data does establish

I independently recomputed the following from retained files using exact rational arithmetic, without a network action or Cargo/Lean build.

| Recorded evidence | Result established by that examination | Limit of the result |
|---|---|---|
| `tests/fixtures/exchange_truth/pmus_activities.json.gz` and `pmus_account_balances.json` | 2,676 deduplicated postings sum to `1554499/10000`, exactly `$155.4499`, with zero residual against the retained balance. All 1,258 execution principals agree with signed quantity multiplied by the appropriate long or short price. | The fee amounts and other keeper cash amounts are recorded inputs. This does not derive every charge from its published term or prove archive completeness from inception. |
| The same PMUS activities and `pmus_portfolio_positions.json` | The 1,258 fills and 154 resolutions leave all 228 observed instrument coordinates at exactly zero, agreeing with the retained empty position inventory. | This is a reconstruction of the retained activity set, not successful admission through the new production evidence path. |
| `kalshi_fills.json.gz` and `kalshi_order_canceled_partial.json` | The two relevant fills are 10 and 0.37 contracts at 0.52 with zero recorded fees: `10.37 × 0.52 = 5.3924`, agreeing with the keeper’s `$5.392400` fill cost. | This does not establish the full Kalshi account from zero opening. The account replay test explicitly supplies a `$100.31` witnessed opening. |
| `rows/evidence/fixtures/coinbase/account/usd_order_settlement.json` | The 21 completed USD transactions minus the two recorded quote-sized commissions sum exactly to `16029/100000`, or `$0.16029`, matching the retained USD account balance. | This establishes the retained USD arithmetic, not every Coinbase account, asset, inception boundary, or published fee term. |
| `rows/evidence/fixtures/polymarket-us/catalog/rest_market_book.json` | The static growth benchmark uses all 14 recorded offer levels. | `retained_book_scope` explicitly adds a benchmark charge of `$0.0001` per contract. It is not a verification of the venue’s actual rounded fees, a calibrated forecast, or an executed growth result. |

The PMUS execution-principal and position tests in `rust/exact/tests/conservation.rs` target useful real-data arithmetic and contain explicit altered-amount controls. The positive account-admission tests in `rust/view/tests/conservation.rs` are constructed controls. The policy tests in `rust/exact/tests/policy_certificate.rs` and `rust/proposer/tests/policy_certificate.rs` are also constructed models; none establishes a time-normalized policy outcome on recorded economic transitions.

The IBKR account test in `rust/intake/tests/accounts.rs` explicitly expects `CashCheck::Unestablished` while checking the separate `$59` balance fields. That is an honest statement of what its evidence supports, and it is short of B2.

## Outcome assessment

B2 does not hold as the stated end-to-end outcome. Several retained cash and position arithmetic identities hold exactly, but the new source-supported inception and posting evidence is not produced by the running acquisition/fold path.

C1 has meaningful new conditional kernel mechanisms and direct extracted-code refinements. The static checker keeps zero-probability outcome rows in hard solvency checks, and the policy checker derives rewards from checked posting paths and checks one common information-consistent policy across its declared whole laws. That does not settle complete admission across the recorded world, and the duplicate-posting defect required repair.

C2 does not hold through this contribution: the desk does not consume either new growth certificate, and its recovery time and ordering remain the existing fixed-horizon linear mechanism.

F1 remains incomplete because the evidence selection, state fold, and reserve-release interface are not covered by the new exact-kernel refinement.

I did not run the coordinated builds, extraction parity check, axiom audit, latency benchmark, or complete replay suite, so this review makes no claim that the Foundation gate passed. The policy theorem’s own limitation is appropriate: it establishes a result for the declared finite model with finite-horizon bias correction. It does not by itself prove governing-source correspondence, an asymptotic realized growth rate, or repeatable bankroll compounding.

---

## Final independent re-review after repairs

The original review above is unchanged. The following final addendum is reproduced with repository-relative file links. Executed compiler and test receipts are recorded separately in [economic_certificate_verification.json](economic_certificate_verification.json).

The policy duplicate and identity defects are resolved, and the cash freshness repair now closes both the late-posting case and the old-completion replay case. I found no remaining concrete counterexample in those reviewed admission paths. This final addendum replaces my earlier conditional conclusion about repeated coverage receipts.

## Policy duplicate applications and inconsistent identities — high severity, resolved

The repaired `checked_path_postings` in [policy_certificate.rs](../rust/exact/src/policy_certificate.rs) builds keys from the actual `TermPosting` references and checks uniqueness before evaluating or accumulating amounts. Within one pool path, the same `(occurrence_id, term_id)` cannot contribute twice.

That blocks the original inflation mechanism. You cannot duplicate a credit and then rescue admission by supplying a successor balance and logarithmic witness consistent with the inflated wealth. The duplicate is rejected before that wealth is calculated. Nor can you evade the key check by changing the posting’s references while leaving its embedded occurrence or term unchanged: `check_posting_term` requires those identities to agree.

The public derivation also enforces the required identity scopes:

- A term ID has one expression, input arity and input-scaling vector throughout the model.
- An occurrence ID has one input vector throughout a joint outcome, including its different pools.
- Different terms can apply to the same occurrence, preserving the distinction between principal and fee.
- Mutually exclusive outcomes can instantiate the same occurrence template differently.

`derive_policy_moments` runs `check_policy_identities` before deriving action gains. Its scans include probability-zero structural outcomes. `check_policy_certificate` calls that derivation and propagates rejection. I found no successful public certificate path that bypasses these gates.

The controls in [policy_certificate.rs tests](../rust/exact/tests/policy_certificate.rs) test the economic mechanism rather than an incidental inconsistency. The duplicate-credit control recomputes the witness for the inflated wealth and still expects duplicate rejection. Separate positive controls preserve principal/fee distinctions and alternative outcomes; negative controls cover conflicting term definitions and conflicting occurrence inputs across pools.

## Cash freshness and completion replay — medium severity, resolved

The first repair correctly distinguished the keeper balance’s receipt from completion of the history traversal. Historical postings can arrive after the balance and before completion. Distinct postings arriving afterward invalidate that completion, even when a new credit and debit sum to zero.

The second repair now gives completion itself an immutable identity. [AccountFact::InceptionCoverage](../rust/view/src/event.rs) carries `completion_id`, scoped by the existing `(origin, account, asset)` ledger key. The documented identity survives acquisition retries and restart; receipt time does not generate a new completion identity.

In [state.rs](../rust/view/src/state.rs), each `InceptionCompletion` retains its required streams, observed coverage, keeper attestation cut and first receipt cut. There is one stored record per completion and an active-completion reference.

`apply_account_fact` now makes three materially different transitions:

- An unseen completion ID stores its payload and first receipt cut, then becomes active.
- An identical receipt of a retained ID changes nothing. It neither refreshes the receipt cut nor replaces a newer active completion.
- Reusing an ID with different required coverage, observed coverage or attestation cut records an account conflict without overwriting the original evidence.

`check_inception_cash` reads the active immutable record, checks its keeper-attestation binding and rejects any canonical posting first received after that completion. It also refuses explicit account conflicts. The existing posting fold preserves a posting’s first receipt on identical re-delivery, so ordinary posting retries remain idempotent.

The former replay counterexample is now blocked at each relevant step. Completion 2 first arrives at cut 4. New offsetting postings arrive at cuts 6 and 7, so conservation refuses. Replaying completion 2 at cut 8 leaves its first receipt at 4, and conservation continues to refuse. A distinct completion 3 at cut 9 can establish the later coverage. Replaying completion 2 again at cut 10 leaves completion 3 active.

The current controls in [conservation.rs tests](../rust/view/tests/conservation.rs) assert that sequence directly. Additional controls change each immutable payload component, verify that the original evidence survives, and expect `AccountConflict` plus funding refusal. The scope control checks that identical completion numbers in different origins, accounts or assets do not collide.

The refusal is connected to economic admission. `check_account_conservation` consumes `check_inception_cash`; `check_funded` refuses when account conservation fails; and `refresh_account_reserves` returns before releasing capacity when conservation fails. The repaired evidence is therefore used by the funding and reserve paths, rather than merely retained for inspection.

I found no remaining counterexample to the reviewed completion-replay behavior. Establishing that a newly identified acquisition really traversed the required source history remains a separate source-correspondence obligation. That limitation no longer substitutes for idempotent treatment of evidence already received.

## Lean composition retains the policy repairs

The checked-in extraction contains both gates in the same order as Rust: uniqueness before posting accumulation, and identity consistency before action-gain derivation.

The proof source connects those checks to the public result:

- [PolicyEconomics.lean](../lean/SemArb/Realization/PolicyEconomics.lean) derives `PathPostingsUnique` from the extracted key construction and uniqueness checker. Its public path specification supplies the internal amount helper’s uniqueness premise from that actual check. `FundedPath` retains the property.
- [PolicyIdentity.lean](../lean/SemArb/Realization/PolicyIdentity.lean) follows the extracted scans, using the equality results in `StructuralEquality.lean`. Its domain assumptions concern representable collection sizes; identity consistency is a result, not an assumed premise.
- [PolicyMomentRows.lean](../lean/SemArb/Realization/PolicyMomentRows.lean) composes the identity check and retains `PolicyIdentities model` in `DerivedPolicyFacts`.
- [PolicyCertificate.lean](../lean/SemArb/Realization/PolicyCertificate.lean) carries those derived facts into the public economic certificate and growth theorem.

This establishes a substantive proof connection in the reviewed source. The theorem remains about the declared finite model, with its stated time normalization and bias corrections. The completion-identity change is an imperative View repair; this review does not claim a new Lean refinement of that fold.

## Execution and remaining scope

I inspected the current Rust event, state and test changes; traced funding and reserve callers; reviewed the policy controls, extraction and proof composition; and ran read-only searches and whitespace-error checks. I did not modify files, execute tests, run Cargo or Lean builds, perform the aggregate axiom audit, access the network or take live actions. Test behavior described above is what the inspected controls assert and the reviewed implementation supports, not an independent execution receipt.

These constructed controls establish neither full venue history nor production admission on recorded accounts. No real venue history or production policy was newly admitted during this re-review.

The original findings about production inception evidence, governing-source compilation, desk policy selection and refinement of the account-state fold remain outside this closure. The concrete duplicate, identity and replay defects are repaired; those broader connections still require their own evidence.
