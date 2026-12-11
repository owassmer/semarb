# Economic admission and recorded decisions

The economic path consumes the canonical `View`, assembles native accounts, claims, execution
routes, governing terms and source identities, proposes an allocation, and submits the resulting
witnesses to `exact`. Custody reconstructs funding and displayed-liquidity use from the outgoing
wire body and the current recorded state. A persisted economic decision is derived evidence;
recording it grants no execution authority.

The implementation extends the certificate interfaces in [ECONOMIC_CERTIFICATES.md](ECONOMIC_CERTIFICATES.md).
The acceptance outcomes remain those in [ACCEPTANCE.md](ACCEPTANCE.md).

## Conservation evidence

An account's arithmetic residual and its admission verdict are different outputs. The residual
compares recorded postings with the keeper balance. Admission also requires the evidence that
establishes the applicable opening boundary, coverage, each posting's cause, its governing law,
and the complete position inventory. Repeating an old traversal or receiving its final page
does not establish new coverage of a later balance.

The production interfaces are:

| Evidence | Producer and consumer |
|---|---|
| Exact occurrence inputs, native occurrence and posting IDs, effective time | Native codec produces `PostingInputs`; `codec::accounting` binds the original raw frame and compiles the applicable declaration. |
| Published posting law | `VenueTermRule::PostingFormula`, with retained content digest and literal citation anchors; `View::posting_declaration_matches` rechecks applicability and ambiguity at admission. |
| Keeper cash attestation | Original balance frame and its cut, retained as `AccountFact::AttestationSource`. The charged amount is not substituted for the occurrence inputs used to derive it. |
| Complete history traversal | `capture` records the actual request scope before sending. `intake::history` verifies the unfiltered declarative cursor chain and binds its completed acquisition to the keeper attestation. |
| Complete native position inventory | Separately identified inventory response and cut. An omitted previously held instrument is assigned zero only when a complete, source-supported inventory establishes that absence. |
| Remaining acquisition | `View::account_conservation_obligations` retains native posting, asset, source and inventory identities for the acquisition that can discharge each obligation. |

The cursor traversal implementation checks the declared endpoint, actual request target, page
size, first page, cursor continuity, repeated cursors, terminal condition and immutable
acquisition identity. Other acquisition protocols must supply equivalent recorded coverage;
they do not acquire inception semantics from a cursor implementation or an EOF diagnostic.

The current native posting producers include PMUS execution principal and signed execution
quantity, PMUS resolution quantity changes, and Kalshi execution quantities. They do not turn
a keeper's historical fee, transfer or settlement cash amount into its own independent cause.
Those postings require their actual governing formula and occurrence inputs.

PMUS position resolutions retain their own occurrence identity. The published resolution
payload has no dedicated resolution ID, and all 154 retained resolutions have an empty
associated `tradeId`. The decoder uses the exact nonempty market slug, valid native update
time and optional nonempty associated trade ID as an unambiguous tuple. Repeated delivery is
idempotent; changed quantity under an existing posting identity is a conflict. Neither an
empty trade ID nor a newly invented ID can turn a repeated credit into a distinct occurrence.

## Shared executable liquidity

`View::liquidity_inventory` is the common source of capacity and native execution alternatives.
`NativeRouteKey` retains origin, listing, side and exact price. `SharedResourceKey` identifies
the underlying capacity. `BookObservation` retains the authoritative listing, stream, epoch,
cut and sequence. The complete snapshot-and-delta record ancestry is retained with the book.

A source-cited inverse-book matching law can map two native execution alternatives onto one
capacity. Its named publisher document must have retained original bytes with the cited digest;
an absent body, unrelated source identity, conflicting revision or superseding source refuses
that binding. Complementary payoffs alone cannot establish that law. The canonical observation
supplies the resource quantity; a differently timed alias callback neither adds capacity nor
replaces the authoritative observation. Native fee, permission, collateral and payout
semantics remain separate. Lifecycle retirement and maintenance are checked for both the
native listing and the authoritative listing.

`exact::liquidity::check_shared_liquidity` checks the aggregate of outstanding reservations and
proposed uses, at both route and shared-resource level. `check_inventory_uses` selects the
referenced resource subproblem before calling that checker; every reserved or proposed use
remains present, with the full parent capacity. Missing and duplicate referenced identities
remain failures. The projection changes computation cost, not the capacity inequality.

Custody's `admit_wire_liquidity` independently decodes the actual wire body, resolves current
native routes and existing reservations, and reconstructs displayed consumption. Its durable
`RecordedLiquidityReservation` stores complete native and canonical names, exact rational
quantities, observation identity and mirror-term identity. Numeric local route indices are
not durable identities. Exact fractions use sign and base-2^64 limbs, without decimal rounding.

The normal `OrderIntent` fold restores these reservations across restart. Conflicting repeated
identities retain a conflict. A pre-send refusal or an unambiguous rejection can establish that
no execution occurred. Accepted or wire-uncertain exposure cannot be released merely because
a cash reserve disappeared or a later book arrived; source-causal execution and book evidence
must establish the resource closure. The current binding reports absent closure evidence
explicitly. That lifecycle requirement remains a production acquisition obligation.

Cancellation evidence is retained separately in `AccountFact::OrderCancellation`: native
order identity, optional client identity, canceled remaining quantity, matching-engine time
and the original response bytes. Canceled remaining quantity is neither initial order size
nor final cumulative fills. Earlier stated fills remain a lower bound with their receipt cut.
The retained demo responses establish cancellation occurrences but lack complete operation,
amendment and execution lineage. They retain `FinalExecutionCountAndQuantityLineage` and
`CompletePostingClosure` obligations; the recorded transport success does not complete the
native release lifecycle. A source-supported complete posting statement remains the release
extension point, followed separately by causal closure of consumed book capacity.

## Portfolio bounds and their domain

The production `decide_view` uses `economic::compile_view` and `economic::decide_input`. The
former independent scope scanner is exposed as `inspect_scopes` for existing diagnostic
controls and is not the production allocation path.

The native continuous program stores sparse coefficients and all declared constraint rows and
columns. The exact simplex proposer returns primal and dual witnesses. The sparse exact
checker computes every coordinate of both matrix products, including rows and columns with
no stored coefficients; a search procedure cannot omit an adverse column from the dual audit.
It shares the rational log enclosures and nonlinear certificate primitives with the existing
dense certificate. A dense matrix exists in Lean only as the mathematical interpretation used
to prove the sparse computation equivalent.

The actual Aeneas-extracted implementations are covered by
`Liquidity.check_shared_liquidity_establishes_world_capacity`, `Sparse.check_sparse_lp_sound`
and `Sparse.check_sparse_growth_sound`. The nonlinear theorem retains the general projected
real credal family; the native compiler's chosen domain is stated separately below. These
proofs establish the supplied numerical problem. They do not establish the natural-language
interpretation of a cited rulebook or a faithful instance of the entire imperative `DeskFold`.

Current source-compiled static valuation uses the full probability simplex over complete
native payout intervals. In that domain, worst expected log wealth reduces to log of worst
wealth. A rounded executable allocation supplies the lower witness; the continuous native
fee and funding relaxation supplies the upper witness. These are bounds for the stated
completed-fill problem. They do not assert an empirical fill law, a capital recovery time,
or a time-normalized continuing return.

The current native producer resolves declared binary payout intervals. Other payoff forms
retain an explicit requirement for complete native payoff, margin and tail support. The
general numerical certificate accepts the supplied cash-flow model; it does not supply the
missing compiler for those contracts.

Every bracket names its precise payoff, probability and execution domain. Uncompiled joint
settlement relations can change that optimization problem, so its upper bound is not a ceiling
on the opportunities recoverable by completing semantic compilation. The static proposer
reports its actual certified gap; it does not claim that gap meets a tolerance fixed
before solving.

Different native currencies retain separate valuation domains unless source-supported FX
and numeraire correspondence establishes an aggregate domain. The output identifies the
remaining whole-bankroll numeraire requirement. Existing holdings remain part of the problem
even without a current book, and an unestablished position or collateral basis is an explicit
valuation obligation. A signed position must not silently stand in for both an algebraic short
and a prepaid complementary claim.

Native denomination is an explicit contract coordinate. PMUS `Money.currency`, Kalshi's
published US-dollar `FixedPointDollars` notional, IBKR's contract currency and Coinbase's quote
currency are preserved by their wire adapters. A balance-precision declaration does not supply
an absent denomination. Competing currencies fail explicitly.

Recorded account attestations also need authenticated account/session and clearing identity,
including their capital environment, before they establish a real bankroll. The supplied tape
does not contain that environment coordinate. The current output exposes the missing source
correspondence and cannot admit an aggregate as real capital by guessing from a balance size,
an account-name prefix or a connection port.

Published policy models are checked through the continuing-policy certificate with their
complete cash, duration, maintenance, successor-state and persistent-law inputs. A model that
passes an abstract certificate still needs source-supported correspondence to the actual
selected acts and execution process before native economic admission. In particular, neither
demo round-trip timing nor a static portfolio bracket creates a measured fill probability.

## Permanent decisions and exact-cut replay

`Record::EconomicDecision` records an exclusive evidence cut: a decision at cut `c` uses
records `[0, c)`. The record can immediately follow that prefix at sequence `c` or arrive later.
Its payload includes the exact static and policy witnesses, native-domain scope, selected
orders, resource use, funding, shadow prices and identified obligations. SHA-256 commits the
complete canonical input identity; replay reconstructs that identity from original evidence.

New production records use storage schema 2: a 40-byte reference containing the full outcome's
SHA-256 digest and exact `u64` byte length. The complete canonical JSON is persisted in the
same immutable blob archive before the header is eligible for a permanent ledger receipt.
Schema-1 inline records remain readable. The 64 MiB tape and IPC frame bounds do not truncate
the decision, its witnesses, or its acquisition obligations. The separate decision endpoint
receives the compact reference, verifies the complete archived stream and matching cut, and
synchronizes the body and its directory ancestry before committing the header and dependencies.

Cold replay reads the complete outcome through a buffered, digest-checking reader and compares
every byte with a fresh production result. The final digest/length check covers the actual bytes
consumed, in addition to the initial archive check. The real PMUS control rejects a numerically
forged outcome even when its replacement blob has a valid digest.

The exported identity interns complete contract names, book observations, record ancestry and
mirror rules. Explicitly labelled row tables retain every resource binding, native route,
capacity and price level. Rational vectors and matrices retain their full dimensions and
encode nonzero coordinates with exact numerator/denominator strings; omitted coordinates are
explicitly zero. These are lossless encodings of the numerical problem supplied to the kernel,
not a smaller candidate universe. Production output streams the identity instead of cloning
the complete graph into another JSON object.

Production desk and custody readers start with an empty fold. Capture records the declaration
JSON and original content-addressed governing artifacts before starting dependent feeds, with
the archive's issuer, URL and retrieval metadata preserved verbatim. The reader imports no
checkout-local rules or documents at an artificial sequence zero. Historical posting laws can
still resolve their exact named older source revision; a newer document does not erase the
bytes needed to reproduce an older posting.

Governing HTTP captures use compact permanent headers and a SHA-256 blob archive. The fold
verifies both content digest and declared length and retains the original bytes at the header's
recorded cut. It also reads older inline `body_b64` captures with the same byte verification;
the sealed `779d81d` tape contains 40 such publisher captures. A missing or corrupt newer body
leaves that revision observed, emits an error and cannot reactivate an older revision.
`body_stored` alone provides no source authority. Local archive paths likewise do not enter
mirror authority or the canonical economic identity.

Both custody and desk readers use the configured blob archive. `--blob-dir PATH` selects a
separately restored archive, including for `verify-economic`; otherwise readers use
`TAPE/blobs`. `--archive PATH` restores rolling segments separately. Replaying a compact
header requires its matching blob, whether the segments are local or restored.

`capture` exposes a separate mode-0600 `decisions` Unix socket in read-only operation. This
endpoint durably records the output and pins referenced evidence before acknowledging it.
It has no order-dispatch capability. The order endpoint retains its separate authorization
and admission path.

With the collector running, one valuation can be recorded with:

```sh
desk decide TAPE --economic-output DECISION.json --persist-economic
```

Continuous read-only valuation uses:

```sh
desk shadow TAPE --persist-economic
```

Derived decision records do not trigger another valuation by themselves. The global solve
and its durable-record queue remain outside the order-admission queue.

A fresh reader can verify every recorded decision with:

```sh
desk verify-economic TAPE --archive ARCHIVE_DIRECTORY
```

Verification folds the exact original prefix, requires zero decode errors, rebuilds the
native problem, runs the production proposer and exact checker, and compares the complete
canonical result. It rejects changed source commitments, witnesses, claims, schemas and cuts.
It also rejects missing prefix records. A tape with no decisions is reported as having no
decisions to verify, rather than passing an empty comparison.

Both decision commands, permanent-record preparation and replay use the same canonical
streaming encoder. Replay compares every expected byte with the retained payload, rejecting
changed, truncated or trailing bytes without retaining two full outcome object trees. The
input commitment covers the complete source identity, including the full currency problems
referenced by the individual currency results.

The offline whole-tape control copies a sealed tape, appends a newly acquired source bundle,
records a production decision at the resulting later cut, and then verifies it through a fresh
reader. It never rewrites the original tape or backdates the added evidence:

```sh
cargo run --release -p desk --example economic_replay -- \
  SEALED_TAPE NEW_COPY_DIRECTORY ../rows/sources
```

`--archive` currently names a local directory of archived rolling segments. If an external
archiver uploads those segments and deletes the local copies, a retrieval layer must restore
them into that directory before replay; `TapeReader` then verifies their retained SHA-256
identities. An object count or upload checksum is not itself a successful replay from that
archive. Permanent account/custody history remains in `ledger_*`.

## Integration with the live collector

The branch includes the SBE subaccount preservation change and the narrow TWS depth ancestry
repair. Subsequent collector work should use these implementations when adding transport
closure, lifecycle and rotation handling, rather than duplicating them.

Historical archive and statement ingestion should emit the same native occurrence, governing
law, attestation, coverage and inventory evidence described above. A standalone calculation
that explains a balance is useful independent evidence; the integration is complete when the
normal fold produces that result and the custody conservation verdict establishes it at the
same cut, including after restart.

The actual verification receipts and remaining outcome limits belong in
[economic_integration_verification.json](../reports/economic_integration_verification.json)
and the live-reality ledger. No acceptance outcome follows merely from adding these interfaces.
