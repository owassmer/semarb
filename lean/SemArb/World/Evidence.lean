import SemArb.World.History
import S1.WorkspaceProvenance

/-!
# Evidence: tape records, `Establishes` rows, derived force, coverage, and `View`

The desk holds evidence (a prefix of the tape), not the world directly. This module specifies:

1. **The tape (`rust/tape/src/record.rs`):** `Seq`, `Stamp`, `Cut`, `RunId`, `StreamId`, `Run`,
   `Identity`, `Opened`, `Carried`, `Frame`, `Why`, `What` (all 7 record kinds), `Record`, the
   `Live` fold, `LawfulTape`, and the canonical record-chain cut digest fold (`cutFold`).
2. **Derived force (`Force`):** whether an assertion is `constitutive` or `reportive` is NEVER
   stored on an `Establishes` row. It is derived from the record's origin and the attribution of
   the assertion's target mechanism (`forceOf`): a statement is constitutive iff its origin writes
   that mechanism's log, and reportive otherwise.
3. **The `Establishes` row contract:** versioned, source-linked (non-empty `Passage` list),
   stating the source's own match condition (`MatchClause`), coverage protocol (`CoverageProtocol`),
   registry-scoped entity keys (`EntityKeyBinding`), clock- and precision-typed instants
   (`InstantBinding`), positive field readings (`FieldBinding` with `FieldPresence`: absent fields
   emit zero assertion unless a cited source passage licenses an empty collection), revision rule,
   and named open premises.
4. **Coverage (`CoverageProtocol`, `CoverageStatement`):** whether a protocol can establish
   whole-range absence (`canEstablishWhole`) is derived from the protocol itself, so sampled keep
   classes (`1-in-N`) and unsequenced best-effort streams can never close a range.
5. **Views, compatibility, and establishment (`View`, `Compatible`, `Γ`, `Established`):**
   - availability separates receipt from usability (`recordSeq < cut.next ∧ availableAt ≤ cut.next`);
   - two disagreeing usable constitutive assertions from one writer on one `(m, k)` create a
     `HasConflict` finding naming a read-back and force neither value;
   - `Established view q a` requires **inhabitation** (`∃ h, Compatible view h`) AND agreement
     across every compatible history (`∀ h, Compatible view h → q h = a`);
   - `established_of_trace` connects `Selection.Law` traces directly to `Established`;
   - `eventual_account` proves arrival-order invariance of compatible histories once all assertions
     are usable.
6. **Six wrong-system witnesses:** formal proofs rejecting (1) state-guard regularity dropping
   `CLOSED` settlements, (2) absent wire field read as `false`, (3) daily mark read as settlement,
   (4) sampled keep class read as whole, (5) identity read from a key's prefix, and (6) relayed
   report treated as constitutive.
-/

namespace SemArb
namespace World

/-! ## 1. Tape records (1:1 specification of `rust/tape/src/record.rs`) -/

/-- A record's place in the tape's one order: the number of records before it. -/
abbrev Seq := Nat

/-- One moment on a writing host, on its wall and monotonic clocks (nanoseconds). -/
structure Stamp where
  wallNs : Nat
  monotonicNs : Nat
  deriving DecidableEq, Repr

/-- A prefix of the tape: every record before `next`, named by its chain `digest`. -/
structure Cut where
  next : Seq
  digest : Digest
  deriving DecidableEq

/-- The cut before any record. Its digest is 32 zero bytes. -/
def Cut.empty : Cut := ⟨0, Digest.zero⟩

/-- The name of a writer on a tape: the sequence number of its `began` record. -/
structure RunId where
  seq : Seq
  deriving DecidableEq, Repr

/-- The name of a stream on a tape: the sequence number of its `opened` record. -/
structure StreamId where
  seq : Seq
  deriving DecidableEq, Repr

/-- How a writer's records came to the tape, and what is known of it. -/
inductive Identity where
  | atReceipt (host : String) (boot : String) (binary : Digest)
  | imported (format : String)
  deriving DecidableEq

/-- A writer of records: one process, from its start to its stop. -/
structure Run where
  process : Nat
  monotonicClock : String
  identity : Identity
  deriving DecidableEq

/-- How a stream's bytes are carried, as its writer states it. -/
inductive Carried where
  | connection (transport : String) (endpoint : String)
  | unstated
  deriving DecidableEq, Repr

/-- A stream opened by a writer to read one origin in one grammar (`channel`). -/
structure Opened where
  run : RunId
  origin : String
  channel : String
  carried : Carried
  deriving DecidableEq

/-- One unit of a stream, as its transport or file format framed it. -/
structure Frame where
  kind : UInt8
  bytes : List UInt8
  deriving DecidableEq

/-- Why reading of a stream ended. -/
inductive Why where
  | desk
  | origin
  | failed (reason : String)
  deriving DecidableEq, Repr

/-- The seven kinds of tape record. -/
inductive What where
  | began (run : Run)
  | stopped (run : RunId) (byRun : RunId)
  | opened (stream : Opened)
  | received (stream : StreamId) (frame : Frame)
  | sent (stream : StreamId) (frame : Frame)
  | ended (stream : StreamId) (why : Why)
  | stated (run : RunId) (channel : String) (bytes : List UInt8)
  deriving DecidableEq

/-- Canonical tag byte of each `What` variant, matching `rust/tape`. -/
def What.tag : What → UInt8
  | .began _ => 1
  | .stopped _ _ => 2
  | .opened _ => 3
  | .received _ _ => 4
  | .sent _ _ => 5
  | .ended _ _ => 6
  | .stated _ _ _ => 7

/-- One record on the tape. -/
structure Record where
  seq : Seq
  atStamp : Stamp
  what : What
  deriving DecidableEq

/-- Writers live and streams open at a place on the tape. -/
structure Live where
  runs : List (RunId × Run)
  streams : List (StreamId × Opened)
  deriving DecidableEq

def Live.empty : Live := ⟨[], []⟩

def Live.hasRun (l : Live) (r : RunId) : Bool :=
  l.runs.any (fun p => decide (p.1 = r))

def Live.hasStream (l : Live) (s : StreamId) : Bool :=
  l.streams.any (fun p => decide (p.1 = s))

/-- Whether `what` may stand next given the live writers and open streams. -/
def Live.admits (l : Live) : What → Bool
  | .began _ => true
  | .stopped run byRun => l.hasRun run && l.hasRun byRun
  | .opened o => l.hasRun o.run
  | .received s _ => l.hasStream s
  | .sent s _ => l.hasStream s
  | .ended s _ => l.hasStream s
  | .stated r _ _ => l.hasRun r

/-- Advance `Live` by one record at `seq`. -/
def Live.step (l : Live) (seq : Seq) (w : What) : Option Live :=
  if !l.admits w then none
  else match w with
    | .began run => some ⟨(⟨seq⟩, run) :: l.runs, l.streams⟩
    | .stopped run _ =>
      some ⟨l.runs.filter (fun p => decide (p.1 ≠ run)),
            l.streams.filter (fun p => decide (p.2.run ≠ run))⟩
    | .opened o => some ⟨l.runs, (⟨seq⟩, o) :: l.streams⟩
    | .ended s _ => some ⟨l.runs, l.streams.filter (fun p => decide (p.1 ≠ s))⟩
    | .received _ _ | .sent _ _ | .stated _ _ _ => some l

/-- A tape prefix is lawful when sequence numbers are `0, 1, ..., n-1` and every record is
admitted by the `Live` state folded from its predecessors. -/
def LawfulTapeFrom : Seq → Live → List Record → Prop
  | _, _, [] => True
  | expected, live, r :: rs =>
    r.seq = expected ∧
    ∃ live', live.step r.seq r.what = some live' ∧ LawfulTapeFrom (expected + 1) live' rs

def LawfulTape (records : List Record) : Prop :=
  LawfulTapeFrom 0 Live.empty records

/-- Abstract chain-hash step matching `Cut::after`: hashes prior digest, tag byte, stamp, and
serialized record fields. -/
abbrev CutHash := Digest → UInt8 → Stamp → List UInt8 → Digest

/-- Advance a cut by one record using chain hash `hash` and field serializer `encodeFields`. -/
def Cut.after (hash : CutHash) (encodeFields : What → List UInt8)
    (c : Cut) (atStamp : Stamp) (w : What) : Cut :=
  ⟨c.next + 1, hash c.digest w.tag atStamp (encodeFields w)⟩

/-- Canonical cut digest fold over a prefix of records: depends on the records alone, never on
segment boundaries, compression, or storage layout. -/
def cutFold (hash : CutHash) (encodeFields : What → List UInt8) (records : List Record) : Cut :=
  records.foldl (fun c r => c.after hash encodeFields r.atStamp r.what) Cut.empty

/-! ## 2. Derived force (never stored on a row) -/

/-- Epistemic force of a statement on a primary stratum. -/
inductive Force where
  /-- Stating it makes it so: the record's origin writes the target mechanism's log. -/
  | constitutive
  /-- It describes what another mechanism wrote. -/
  | reportive
  deriving DecidableEq, Repr

/-- **Force is derived, never stored.** A statement by `origin` about mechanism `m` is
constitutive iff `origin` is attributed as the writer of `m`'s log, and reportive otherwise. -/
def forceOf (attr : WriterAttribution) (origin : Name .party) (m : Mechanism) : Force :=
  if origin = attr.writerOf m then .constitutive else .reportive

theorem forceOf_eq_constitutive_iff (attr : WriterAttribution) (origin : Name .party)
    (m : Mechanism) :
    forceOf attr origin m = .constitutive ↔ origin = attr.writerOf m := by
  unfold forceOf
  by_cases h : origin = attr.writerOf m
  · simp [h]
  · simp [h]

theorem forceOf_eq_reportive_iff (attr : WriterAttribution) (origin : Name .party)
    (m : Mechanism) :
    forceOf attr origin m = .reportive ↔ origin ≠ attr.writerOf m := by
  unfold forceOf
  by_cases h : origin = attr.writerOf m
  · simp [h]
  · simp [h]

/-! ## 3. The `Establishes` row contract -/

/-- Wire encodings supported by channel codecs. -/
inductive WireEncoding where
  | json
  | sbe
  | twsText
  | twsProto
  | binary (format : String)
  deriving DecidableEq, Repr

/-- Scalar wire value used in source-licensed discriminators and closed allowed-value sets. -/
inductive WireValue where
  | str (s : String)
  | int (n : Int)
  | bool (b : Bool)
  | rat (q : ℚ)
  deriving DecidableEq

/-- Path of structured field keys inside a codec-decoded frame (no regular expressions). -/
abbrev WirePath := List String

/-- Source-licensed message discriminator. Every branch corresponds to a condition stated in the
source's own documentation, never an empirical regularity. -/
inductive MatchClause where
  | always
  | fieldEquals (path : WirePath) (expected : WireValue)
  | fieldPresent (path : WirePath)
  | fieldAbsent (path : WirePath)
  | headerEquals (headerKey : String) (expected : WireValue)
  | and (left right : MatchClause)
  | or (left right : MatchClause)
  deriving DecidableEq

/-- How completeness of a stream or query response is evidenced by its protocol. -/
inductive CoverageProtocol where
  /-- Per-subscription monotonic sequence (e.g., `(sid, seq)`). -/
  | perSubscriptionSeq (subKeyPath : WirePath) (seqPath : WirePath)
  /-- Per-connection monotonic sequence (e.g., `sequence_num`). -/
  | perConnectionSeq (seqPath : WirePath)
  /-- Full state snapshot stamped at the venue's own clock. -/
  | snapshotAtClock (clockPath : WirePath)
  /-- Paged request read to a decoded terminal page. -/
  | pagedToDecodedEnd (cursorPath : WirePath)
  /-- Multiplexed request-scoped stream; closes only when `endMarker` is declared and received
  without a reset. -/
  | requestScopedStream (reqIdPath : WirePath) (endMarker : Option MatchClause)
  /-- Single request-response exchange (HTTP or synchronous RPC). -/
  | requestResponse
  /-- Authoritative daily or periodic snapshot file. -/
  | snapshotFile
  /-- Recorder keep-1-in-N sampled class: NEVER establishes whole-range absence. -/
  | sampledKeepClass (ruleName : String)
  /-- Unsequenced best-effort stream: NEVER establishes whole-range absence. -/
  | unsequencedBestEffort
  deriving DecidableEq

/-- **Derived whole-range capability.** Sampled keep classes, unsequenced best-effort streams,
and request streams lacking an end marker can NEVER establish whole-range absence. -/
def CoverageProtocol.canEstablishWhole : CoverageProtocol → Bool
  | .perSubscriptionSeq _ _ => true
  | .perConnectionSeq _ => true
  | .snapshotAtClock _ => true
  | .pagedToDecodedEnd _ => true
  | .requestScopedStream _ (some _) => true
  | .requestScopedStream _ none => false
  | .requestResponse => true
  | .snapshotFile => true
  | .sampledKeepClass _ => false
  | .unsequencedBestEffort => false

/-- Scoped entity identifier extracted from a wire frame under an explicit `registry`. -/
structure EntityKeyBinding where
  role : String
  kind : Kind
  registry : String
  path : WirePath
  optional : Bool
  deriving DecidableEq

/-- Source instant extracted from a wire frame, carrying its explicit clock, scale, and reporting
precision. -/
structure InstantBinding where
  role : String
  path : WirePath
  clock : Name .clock
  scale : ClockScale
  precision : TimePrecision
  optional : Bool
  deriving DecidableEq

/-- Positive absent-field semantics for a wire field:
- `required`: missing field fails to establish the dependent assertion and opens a defect job;
- `optionalNoDefault`: missing field emits ZERO assertion (never coerced to `false` or `0`);
- `absentMeansEmptyCollection`: missing array means empty ONLY when backed by an explicit source
  `passage` stating that convention (e.g., an omitted empty orderbook side). -/
inductive FieldPresence where
  | required
  | optionalNoDefault
  | absentMeansEmptyCollection (licensingPassage : Passage)
  deriving DecidableEq

/-- One decoded coordinate of a wire frame. Empty `allowedValues` means an open domain; non-empty
`allowedValues` closes the domain so any unlisted wire value opens a codec job instead of falling
into a catch-all bucket. -/
structure FieldBinding where
  role : String
  path : WirePath
  unit : Option UnitSpec
  allowedValues : List WireValue
  presence : FieldPresence
  deriving DecidableEq

/-- How later frames revise earlier assertions under the writer's protocol. -/
inductive RevisionRule where
  | appendOnly
  | revisesByKey (priorKeyPath : WirePath)
  | latestBySourceClock (clock : Name .clock)
  | latestBySequence
  deriving DecidableEq

/-- A premise that this channel's frame leaves open, naming the row that establishes it. -/
structure OpenPremise where
  premise : String
  establishingRow : ScopedName
  deriving DecidableEq, Repr

/-- Which target mechanism family and ontology assertion shape a row emits from its extracted
keys, instants, and fields. Force is NEVER stated here; it is derived at evaluation time from
`row.origin` and the resolved target `Mechanism` via `forceOf`. -/
inductive OutputTarget where
  | publisherReport (publisher : Name .party) (quantityKeyRole : String)
  | powerExercise (agreementKeyRole : String) (provision : ProvisionId)
  | venueEntry (listingKeyRole : String)
  | railTransfer (rail : Name .agreement)
  | keeperPosting (accountKeyRole : String)
  | keeperAttestation (accountKeyRole : String) (projection : String)
  | keeperEntitlement (accountKeyRole : String)
  | issuerVersion (source : Name .source)
  | partiesEvent (agreementKeyRole : String)
  | coverageCheckpoint (mechanismKeyRole : String)
  | transportNotice
  deriving DecidableEq

/-- One positive output assertion licensed by an `Establishes` row: its target mechanism/shape,
an intra-message `guard` (so one wire frame carrying optional sub-payloads can emit multiple
independent assertions without fabricating defaults), and which extracted fields and instants feed
it. -/
structure OutputSpec where
  target : OutputTarget
  guard : MatchClause
  scopeSummary : String
  fieldRoles : List String
  instantRoles : List String
  deriving DecidableEq

/-- **The `Establishes` row contract.** One versioned, source-linked row specifies how a decoded
message on `channels` from `origin` maps to typed assertions, coverage, and open premises.
- `outputs_nonempty`: every row establishes at least one typed output assertion;
- `passages_nonempty`: no unsourced row can be constructed;
- `force` is intentionally absent: it is derived per target mechanism via `forceOf`. -/
structure Establishes where
  rowId : ScopedName
  version : Nat
  origin : Name .party
  channels : List String
  encoding : WireEncoding
  matchCond : MatchClause
  stratum : S1.ProvenanceStratum
  coverageProtocol : CoverageProtocol
  entityKeys : List EntityKeyBinding
  instants : List InstantBinding
  fields : List FieldBinding
  outputs : List OutputSpec
  outputs_nonempty : outputs ≠ []
  revisionRule : RevisionRule
  openPremises : List OpenPremise
  passages : List Passage
  passages_nonempty : passages ≠ []
  reader : Name .party
  lineageClasses : List String

/-! ## 4. Evaluated assertions, coverage statements, open jobs, and `View` -/

/-- A valid-time interval over UTC instants; `none` leaves an endpoint unbounded. -/
structure TimeWindow where
  fromUtc : Option (Instant .utc)
  throughUtc : Option (Instant .utc)
  deriving DecidableEq

/-- Unbounded valid-time window. -/
def TimeWindow.all : TimeWindow := ⟨none, none⟩

/-- Whether an optional entry timestamp overlaps `w` (used for existence checks, NEVER for
whole-range exclusion). -/
def TimeWindow.contains (w : TimeWindow) (t : Option (Instant .utc)) : Prop :=
  (match w.fromUtc with
   | none => True
   | some lo => ∃ inst, t = some inst ∧ Instant.possiblyBeforeOrAt lo inst) ∧
  (match w.throughUtc with
   | none => True
   | some hi => ∃ inst, t = some inst ∧ Instant.possiblyBeforeOrAt inst hi)

/-- Strict whole-bucket inclusion used by whole-range coverage exclusion: EVERY admissible real
instant in `t`'s precision bucket `[inst.ticksNs, inst.ticksNs + inst.precision.stepNs)` must lie
inside `w`. Coarse buckets straddling either boundary fail `certainlyContains` and stay open. -/
def TimeWindow.certainlyContains (w : TimeWindow) (t : Option (Instant .utc)) : Prop :=
  (match w.fromUtc with
   | none => True
   | some lo => ∃ inst, t = some inst ∧ Instant.bucketStartsAtOrAfter lo inst) ∧
  (match w.throughUtc with
   | none => True
   | some hi => ∃ inst, t = some inst ∧ Instant.bucketEndsAtOrBefore inst hi)

/-- Typed projection of entries within `MechanismEntry m` covered by a `CoverageStatement`.
Prevents a coverage statement on one projection (e.g., public trades) from falsely closing an
unrelated projection on the same mechanism (e.g., private fills or resting L2 books). -/
structure ProjectionSpec (m : Mechanism) where
  name : String
  matchesEntry : MechanismEntry m → Bool

/-- Full-mechanism projection matching every entry of `m`. -/
def ProjectionSpec.all (m : Mechanism) (name : String) : ProjectionSpec m :=
  ⟨name, fun _ => true⟩

/-- Structured, protocol-typed checkpoint evidence establishing why a `CoverageStatement` is whole
(replacing an unverified boolean flag and opaque string). Every checkpoint carries its own tape cut
`checkpointCut`, which must be usable (`≤ view.cut.next`) for wholeness to activate. -/
inductive CheckpointEvidence where
  /-- Contiguous wire sequence `[firstSeq, lastSeq]` with `frames = lastSeq - firstSeq + 1`,
  `breaks = 0`, and `unsequenced = 0` (preventing duplicate+drop cancellation and unsequenced gaps). -/
  | contiguousSequence
      (stream : StreamId) (firstSeq lastSeq frames breaks unsequenced : Nat)
      (checkpointCut : Cut)
  /-- Paginated read that traversed `pages > 0` pages to a decoded end marker (`endMarkerPresent`). -/
  | pagedToEnd
      (requestKey : ScopedName) (pages : Nat) (endMarkerPresent : Bool)
      (checkpointCut : Cut)
  /-- Full state snapshot stamped at an exchange clock/version. -/
  | exchangeSnapshot
      (snapshotClock : String) (checkpointCut : Cut)
  /-- Request-scoped stream closed by its declared end marker without transport reset. -/
  | scopedEndMarker
      (requestKey : ScopedName) (endMarkerObserved : Bool) (resetObserved : Bool)
      (checkpointCut : Cut)
  /-- Completed request-response exchange (HTTP / synchronous RPC) or authoritative snapshot file. -/
  | completedExchange
      (exchangeKey : ScopedName) (checkpointCut : Cut)
  /-- Partial/sampled/unsequenced observation: carries its stats, NEVER licenses wholeness. -/
  | partialOnly (detail : String) (checkpointCut : Cut)
  deriving DecidableEq

/-- A coverage statement established on the tape: names the mechanism, typed entry projection,
key scope, valid-time window, protocol, and structured usable checkpoint evidence. -/
structure CoverageStatement where
  mechanism : Mechanism
  projection : ProjectionSpec mechanism
  subjectScope : EntryKey → Bool
  validWindow : TimeWindow
  protocol : CoverageProtocol
  checkpoint : CheckpointEvidence

/-- Whether `cov` certainly covers key `k` for whole-range exclusion: `k` lies inside `subjectScope`
AND its entire precision bucket lies inside `validWindow` (`certainlyContains`). -/
def CoverageStatement.coversKey (cov : CoverageStatement) (k : EntryKey) : Prop :=
  cov.subjectScope k = true ∧ cov.validWindow.certainlyContains k.atUtc

/-- A named defect or acquisition job opened when a record cannot be read in full, a wire enum
value falls outside `allowedValues`, or a required premise is absent. Keeps coverage open over
`scope` while independently licensed facts from the same record are still published. -/
structure OpenJob where
  scope : Mechanism
  premise : String
  owner : String
  deriving DecidableEq

/-- What one evaluated record licenses into the desk's view. -/
inductive Assertion where
  /-- An occurrence written to a mechanism's log. -/
  | occurrence (occ : WorldOccurrence) (validAt : Option (Instant .utc))
  /-- A keeper's direct attestation of a named account state projection under writer key `key`
  (carrying its valid instant `key.atUtc`). -/
  | stateAttestation (account : Name .agreement) (key : EntryKey) (entry : KeeperEntry)
  /-- A completeness/checkpoint coverage statement. -/
  | coverage (stmt : CoverageStatement)
  /-- An atomic joint bundle of occurrences across mechanisms. -/
  | jointBundle (occs : List WorldOccurrence) (validAt : Option (Instant .utc))
  /-- Transport/session notice (e.g., depth reset, data quality grade, HTTP 404 absence). -/
  | transportNotice (stream : StreamId) (code : String) (detail : String)
  /-- A named open job keeping coverage open over its scope without discarding readable facts. -/
  | openJob (job : OpenJob)

/-- An assertion stamped with its tape record sequence, origin, row provenance, stratum,
availability cut, and transitive lineage classes. Force is NOT stored here; it is computed from
`origin` and the target mechanism. -/
structure StampedAssertion where
  assertion : Assertion
  recordSeq : Seq
  origin : Name .party
  rowId : ScopedName
  stratum : S1.ProvenanceStratum
  /-- The tape cut (`Cut.next`) at or after which this assertion becomes usable to decisions.
  Separates receipt (`recordSeq < cut.next`) from availability (`availableAt ≤ cut.next`). -/
  availableAt : Seq
  lineage : List String

/-- The desk's epistemic view at an authenticated tape cut `cut`.
`tapePrefix` holds the ordered tape records up to `cut`, and `prefixCut` maps each prefix ordinal
`n ≤ cut.next` to its cryptographic `Cut` (with `prefixCut 0 = some Cut.empty` and
`prefixCut cut.next = some cut`), preventing foreign-digest checkpoints at the same ordinal. -/
structure View where
  cut : Cut
  tapePrefix : List Record
  prefixCut : Nat → Option Cut
  attr : WriterAttribution
  assertions : List StampedAssertion

/-- Canonical `prefixCut` table derived from `cutFold` over `records`. -/
def prefixCutOf (hash : CutHash) (encodeFields : What → List UInt8)
    (records : List Record) (n : Nat) : Option Cut :=
  if n ≤ records.length then some (cutFold hash encodeFields (records.take n)) else none

/-- Whether `ck` is an authenticated prefix cut of `view` (matching exact cryptographic digest,
not ordinal alone). -/
def View.authenticatedCut (view : View) (ck : Cut) : Prop :=
  view.prefixCut 0 = some Cut.empty ∧
  view.prefixCut view.cut.next = some view.cut ∧
  ck.next ≤ view.cut.next ∧
  view.prefixCut ck.next = some ck

/-- Whether stream `sid` was actually opened in `view.tapePrefix` strictly before ordinal `n`. -/
def View.streamOpenedBefore (view : View) (sid : StreamId) (n : Nat) : Prop :=
  ∃ r ∈ view.tapePrefix, r.seq < n ∧ ∃ op, r.what = .opened op ∧ sid = ⟨r.seq⟩

/-- Whether `ev` genuinely licenses whole-range coverage under `proto` against the authenticated
tape prefix and cut chain of `view`. Notice:
- Every checkpoint cut `ck` must be an authenticated prefix cut of `view` (`view.authenticatedCut ck`),
  rejecting foreign digests even at the same ordinal;
- Sequenced stream checkpoints additionally require `view.streamOpenedBefore sid ck.next`,
  rejecting absent/fabricated stream IDs;
- `sampledKeepClass`, `unsequencedBestEffort`, `requestScopedStream _ none`, and any sequence with
  `breaks ≠ 0 ∨ unsequenced ≠ 0 ∨ last - first + 1 ≠ frames` unconditionally evaluate to `False`. -/
def CheckpointEvidence.licensesWhole (proto : CoverageProtocol) (ev : CheckpointEvidence)
    (view : View) : Prop :=
  match proto, ev with
  | .perSubscriptionSeq _ _, .contiguousSequence sid first last frames breaks unseq ck =>
    first ≤ last ∧ last - first + 1 = frames ∧ breaks = 0 ∧ unseq = 0 ∧
    view.authenticatedCut ck ∧ view.streamOpenedBefore sid ck.next
  | .perConnectionSeq _, .contiguousSequence sid first last frames breaks unseq ck =>
    first ≤ last ∧ last - first + 1 = frames ∧ breaks = 0 ∧ unseq = 0 ∧
    view.authenticatedCut ck ∧ view.streamOpenedBefore sid ck.next
  | .snapshotAtClock _, .exchangeSnapshot clock ck =>
    clock ≠ "" ∧ view.authenticatedCut ck
  | .pagedToDecodedEnd _, .pagedToEnd _ pages endOk ck =>
    0 < pages ∧ endOk = true ∧ view.authenticatedCut ck
  | .requestScopedStream _ (some _), .scopedEndMarker _ endOk resetObs ck =>
    endOk = true ∧ resetObs = false ∧ view.authenticatedCut ck
  | .requestResponse, .completedExchange _ ck =>
    view.authenticatedCut ck
  | .snapshotFile, .completedExchange _ ck =>
    view.authenticatedCut ck
  | _, _ => False

theorem CheckpointEvidence.licensesWhole_implies_canEstablishWhole
    (proto : CoverageProtocol) (ev : CheckpointEvidence) (view : View)
    (h : ev.licensesWhole proto view) :
    proto.canEstablishWhole = true := by
  cases proto with
  | perSubscriptionSeq _ _ => rfl
  | perConnectionSeq _ => rfl
  | snapshotAtClock _ => rfl
  | pagedToDecodedEnd _ => rfl
  | requestScopedStream _ em =>
    cases em with
    | some _ => rfl
    | none => cases ev <;> exact False.elim h
  | requestResponse => rfl
  | snapshotFile => rfl
  | sampledKeepClass _ => cases ev <;> exact False.elim h
  | unsequencedBestEffort => cases ev <;> exact False.elim h

/-- An assertion in `view` is usable at `view.cut` iff its record lies before `view.cut.next` AND
its availability cut has been reached. -/
def View.usable (view : View) (sa : StampedAssertion) : Prop :=
  sa ∈ view.assertions ∧ sa.recordSeq < view.cut.next ∧ sa.availableAt ≤ view.cut.next

/-- Public eligibility (Goguen–Meseguer non-interference): question-local `.queryHyp` assertions
NEVER enter global `Compatible` histories. -/
def View.publicUsable (view : View) (sa : StampedAssertion) : Prop :=
  view.usable sa ∧ sa.stratum ≠ .queryHyp

/-- Whether a publicly usable constitutive assertion in `view` asserts `(k, e)` in mechanism `m`'s
log (directly, via a joint bundle, or via a keeper `stateAttestation`). -/
def View.assertsConstitutive (view : View) (m : Mechanism) (k : EntryKey)
    (e : MechanismEntry m) : Prop :=
  ∃ sa, view.publicUsable sa ∧ forceOf view.attr sa.origin m = .constitutive ∧
    ((∃ t, sa.assertion = .occurrence ⟨m, (k, e)⟩ t) ∨
     (∃ occs t, sa.assertion = .jointBundle occs t ∧ ⟨m, (k, e)⟩ ∈ occs) ∨
     (∃ acc ke, sa.assertion = .stateAttestation acc k ke ∧
       (⟨m, (k, e)⟩ : WorldOccurrence) = ⟨.keeper acc, (k, ke)⟩))

/-- Two publicly usable constitutive assertions in `view` disagree on key `k` of mechanism `m`.
When this holds, neither value is forced into compatible histories and a read-back from the writer
is required. -/
def View.hasConflict (view : View) (m : Mechanism) (k : EntryKey) : Prop :=
  ∃ e₁ e₂ : MechanismEntry m,
    view.assertsConstitutive m k e₁ ∧ view.assertsConstitutive m k e₂ ∧ e₁ ≠ e₂

/-- Competing admissible values attested by the keeper of `account` at valid instant `atUtc`
(preserving every issued log entry even when distinct keys carry distinct values). -/
def History.admissibleAccountState
    (h : History) (account : Name .agreement) (atUtc : Option (Instant .utc))
    (projection : Name .quantity) (asset : Name .asset) (valuationBasis : Name .quantity)
    (unit : UnitSpec) (prospectiveAct : Option ScopedName) (val : ℚ) : Prop :=
  ∃ k, k.atUtc = atUtc ∧
    (k, KeeperEntry.attestation projection asset valuationBasis val unit prospectiveAct) ∈
      h (.keeper account)

/-- The keeper's uncontested attested state functional on `h`: at valid instant `atUtc`, the keeper
of `account` attests `val` and NO entry in `h (.keeper account)` at `atUtc` attests a conflicting
value for the same functional. -/
def History.attestsAccountState
    (h : History) (account : Name .agreement) (atUtc : Option (Instant .utc))
    (projection : Name .quantity) (asset : Name .asset) (valuationBasis : Name .quantity)
    (unit : UnitSpec) (prospectiveAct : Option ScopedName) (val : ℚ) : Prop :=
  h.admissibleAccountState account atUtc projection asset valuationBasis unit prospectiveAct val ∧
  (∀ k' val', k'.atUtc = atUtc →
    (k', KeeperEntry.attestation projection asset valuationBasis val' unit prospectiveAct) ∈
      h (.keeper account) →
    val' = val)

/-- Resolved keeper account state under a licensed `RevisionRule`:
- `appendOnly`: requires uncontested uniqueness (`attestsAccountState`);
- `latestBySequence`: resolves to the maximal-`seq` (`some n`) attestation at `atUtc`
  (provided no tie at that maximal `n` disagrees);
- `latestBySourceClock` / `revisesByKey`: preserves each key's competing admissible value
  (`admissibleAccountState`). -/
def History.resolvedAccountState
    (h : History) (account : Name .agreement) (atUtc : Option (Instant .utc))
    (projection : Name .quantity) (asset : Name .asset) (valuationBasis : Name .quantity)
    (unit : UnitSpec) (prospectiveAct : Option ScopedName) (rule : RevisionRule) (val : ℚ) : Prop :=
  match rule with
  | .appendOnly =>
    h.attestsAccountState account atUtc projection asset valuationBasis unit prospectiveAct val
  | .latestBySequence =>
    ∃ k n, k.atUtc = atUtc ∧ k.seq = some n ∧
      (k, KeeperEntry.attestation projection asset valuationBasis val unit prospectiveAct) ∈
        h (.keeper account) ∧
      (∀ k' n' val', k'.atUtc = atUtc → k'.seq = some n' →
        (k', KeeperEntry.attestation projection asset valuationBasis val' unit prospectiveAct) ∈
          h (.keeper account) →
        n' ≤ n ∧ (n' = n → val' = val))
  | .latestBySourceClock _ | .revisesByKey _ =>
    h.admissibleAccountState account atUtc projection asset valuationBasis unit prospectiveAct val

/-- Canonical role name for the account keeper in `PartiesEntry.roleAssigned`. -/
def keeperRoleName : Name .role := ⟨⟨"schema", "keeper"⟩⟩

/-- Writer attribution grounding against active agreement role assignments in `h`: whenever `h`'s
constituting parties uniquely assign `p` to `keeperRoleName` for `account`, `attr.writerOf
(.keeper account)` must equal `p` (preventing arbitrary writer maps from flipping force against
the active agreement terms). -/
def AttributionGrounded (attr : WriterAttribution) (h : History) : Prop :=
  ∀ account p,
    (∃ k t, (k, PartiesEntry.roleAssigned keeperRoleName p t) ∈ h (.parties account)) →
    (∀ k' p' t', (k', PartiesEntry.roleAssigned keeperRoleName p' t') ∈ h (.parties account) →
      p' = p) →
    attr.writerOf (.keeper account) = p

/-- A publicly usable constitutive `stateAttestation` in `view` attests `val` for the named account
state functional at `atUtc`. -/
def View.assertsAccountState (view : View) (account : Name .agreement)
    (atUtc : Option (Instant .utc)) (projection : Name .quantity) (asset : Name .asset)
    (valuationBasis : Name .quantity) (unit : UnitSpec)
    (prospectiveAct : Option ScopedName) (val : ℚ) : Prop :=
  ∃ sa key, view.publicUsable sa ∧
    forceOf view.attr sa.origin (.keeper account) = .constitutive ∧
    sa.assertion = .stateAttestation account key
      (.attestation projection asset valuationBasis val unit prospectiveAct) ∧
    key.atUtc = atUtc

/-- Two publicly usable constitutive keeper attestations disagree on the value of the same account
state functional at the same valid instant, leaving resolution open across competing values until
a licensed revision or read-back settles it. -/
def View.hasStateConflict (view : View) (account : Name .agreement)
    (atUtc : Option (Instant .utc)) (projection : Name .quantity) (asset : Name .asset)
    (valuationBasis : Name .quantity) (unit : UnitSpec)
    (prospectiveAct : Option ScopedName) : Prop :=
  ∃ v₁ v₂,
    view.assertsAccountState account atUtc projection asset valuationBasis unit prospectiveAct v₁ ∧
    view.assertsAccountState account atUtc projection asset valuationBasis unit prospectiveAct v₂ ∧
    v₁ ≠ v₂

/-- An open job in `view` touches mechanism `m`, keeping whole-range closure open on `m`. -/
def View.hasOpenJobOn (view : View) (m : Mechanism) : Prop :=
  ∃ sa job, view.publicUsable sa ∧ sa.assertion = .openJob job ∧ job.scope = m

/-- A complete history `h` is compatible with `view` iff:
1. `h` is a `LawfulHistory` and `AttributionGrounded view.attr h` holds;
2. every non-conflicting publicly usable constitutive occurrence, joint bundle member, or keeper
   `stateAttestation` lies in `h` (preserving all issued reports, including distinct-key competing
   attestations);
3. every uncontested publicly usable constitutive keeper `stateAttestation` constrains the named
   account state functional `h.attestsAccountState` at its attested valid instant (while contested
   distinct-key attestations leave competing admissible resolutions open in `h.admissibleAccountState`
   or resolvable under `h.resolvedAccountState`);
4. for every publicly usable constitutive `CoverageStatement` whose authenticated checkpoint
   licenses wholeness under its protocol against `view` (`cov.checkpoint.licensesWhole cov.protocol
   view`), with no open job on `cov.mechanism` and no key conflict in its certainly-covered key
   scope/window, every entry `(k, e) ∈ h cov.mechanism` inside `cov.coversKey k` AND matching
   `cov.projection.matchesEntry e` was constitutively observed in `view`.

Notice: `.queryHyp` assertions never enter `Compatible`, and reportive assertions (such as a
relayed vendor feed) never force the target mechanism's log on their own. -/
def Compatible (view : View) (h : History) : Prop :=
  LawfulHistory h ∧
  AttributionGrounded view.attr h ∧
  (∀ m k e,
    view.assertsConstitutive m k e →
    ¬ view.hasConflict m k →
    (k, e) ∈ h m) ∧
  (∀ account atUtc proj asset basis unit act val,
    view.assertsAccountState account atUtc proj asset basis unit act val →
    ¬ view.hasStateConflict account atUtc proj asset basis unit act →
    h.attestsAccountState account atUtc proj asset basis unit act val) ∧
  (∀ sa cov,
    view.publicUsable sa →
    sa.assertion = .coverage cov →
    forceOf view.attr sa.origin cov.mechanism = .constitutive →
    cov.checkpoint.licensesWhole cov.protocol view →
    ¬ view.hasOpenJobOn cov.mechanism →
    (∀ k, cov.coversKey k → ¬ view.hasConflict cov.mechanism k) →
    ∀ k e, (k, e) ∈ h cov.mechanism →
      cov.coversKey k →
      cov.projection.matchesEntry e = true →
      view.assertsConstitutive cov.mechanism k e)

/-- The set of complete histories compatible with `view`. -/
def Γ (view : View) : Set History :=
  { h : History | Compatible view h }

/-- **Established.** A query `q` has established answer `a` at `view` iff `Γ view` is inhabited
and every compatible history answers `q` with `a`. Inhabitation prevents an empty `Γ` from
vacuously certifying every answer. -/
def Established (view : View) {A : Type} (q : History → A) (a : A) : Prop :=
  (∃ h, Compatible view h) ∧ ∀ h, Compatible view h → q h = a

/-! ## 5. Core evidence theorems -/

/-- **Trace soundness on views (`established_of_trace`).** If `Γ view` is inhabited by `h₀` and
every history compatible with `view` replies identically to every read recorded in `law`'s trace
on `h₀`, then `law`'s answer is `Established` at `view`. -/
theorem established_of_trace {A : Type}
    (law : Law (Read Mechanism (fun _ => EntryKey)) (Read.Reply MechanismEntry) A)
    (view : View) (h₀ : History) (h₀_compat : Compatible view h₀)
    (replies_fixed : ∀ h, Compatible view h →
      ∀ x ∈ (law.run (reply h₀)).2, reply h x.1 = x.2) :
    Established view (fun h => (law.run (reply h)).1) (law.run (reply h₀)).1 := by
  refine ⟨⟨h₀, h₀_compat⟩, fun h hh => ?_⟩
  have hrun := answer_of_trace law (reply h₀) (reply h) (replies_fixed h hh)
  exact congrArg Prod.fst hrun

/-- **Eventual account (`eventual_account`).** Two views sharing the same writer attribution,
the exact same set of usable assertions, and the exact same checkpoint wholeness status on publicly
usable coverage statements — regardless of the order in which records arrived on the tape — admit
the exact same set of compatible histories and establish the exact same answers to every query. -/
theorem eventual_account (v₁ v₂ : View)
    (hattr : v₁.attr = v₂.attr)
    (husable : ∀ sa, v₁.usable sa ↔ v₂.usable sa)
    (hck : ∀ sa cov, v₁.publicUsable sa → sa.assertion = .coverage cov →
      (cov.checkpoint.licensesWhole cov.protocol v₁ ↔
       cov.checkpoint.licensesWhole cov.protocol v₂)) :
    (∀ h, Compatible v₁ h ↔ Compatible v₂ h) ∧
    (∀ {A : Type} (q : History → A) (a : A), Established v₁ q a ↔ Established v₂ q a) := by
  have hpub : ∀ sa, v₁.publicUsable sa ↔ v₂.publicUsable sa := fun sa =>
    ⟨fun ⟨hu, hq⟩ => ⟨(husable sa).mp hu, hq⟩, fun ⟨hu, hq⟩ => ⟨(husable sa).mpr hu, hq⟩⟩
  have hassert : ∀ m k e, v₁.assertsConstitutive m k e ↔ v₂.assertsConstitutive m k e := by
    intro m k e
    unfold View.assertsConstitutive
    constructor
    · rintro ⟨sa, hu, hf, hmem⟩
      exact ⟨sa, (hpub sa).mp hu, hattr ▸ hf, hmem⟩
    · rintro ⟨sa, hu, hf, hmem⟩
      exact ⟨sa, (hpub sa).mpr hu, hattr.symm ▸ hf, hmem⟩
  have hconf : ∀ m k, v₁.hasConflict m k ↔ v₂.hasConflict m k := by
    intro m k
    unfold View.hasConflict
    constructor
    · rintro ⟨e₁, e₂, h1, h2, hne⟩
      exact ⟨e₁, e₂, (hassert m k e₁).mp h1, (hassert m k e₂).mp h2, hne⟩
    · rintro ⟨e₁, e₂, h1, h2, hne⟩
      exact ⟨e₁, e₂, (hassert m k e₁).mpr h1, (hassert m k e₂).mpr h2, hne⟩
  have hstate : ∀ acc t p a b u act val,
      v₁.assertsAccountState acc t p a b u act val ↔ v₂.assertsAccountState acc t p a b u act val := by
    intro acc t p a b u act val
    unfold View.assertsAccountState
    constructor
    · rintro ⟨sa, k, hu, hf, ha, ht⟩
      exact ⟨sa, k, (hpub sa).mp hu, hattr ▸ hf, ha, ht⟩
    · rintro ⟨sa, k, hu, hf, ha, ht⟩
      exact ⟨sa, k, (hpub sa).mpr hu, hattr.symm ▸ hf, ha, ht⟩
  have hsconf : ∀ acc t p a b u act,
      v₁.hasStateConflict acc t p a b u act ↔ v₂.hasStateConflict acc t p a b u act := by
    intro acc t p a b u act
    unfold View.hasStateConflict
    constructor
    · rintro ⟨x₁, x₂, h1, h2, hne⟩
      exact ⟨x₁, x₂, (hstate acc t p a b u act x₁).mp h1, (hstate acc t p a b u act x₂).mp h2, hne⟩
    · rintro ⟨x₁, x₂, h1, h2, hne⟩
      exact ⟨x₁, x₂, (hstate acc t p a b u act x₁).mpr h1, (hstate acc t p a b u act x₂).mpr h2, hne⟩
  have hjob : ∀ m, v₁.hasOpenJobOn m ↔ v₂.hasOpenJobOn m := by
    intro m
    unfold View.hasOpenJobOn
    constructor
    · rintro ⟨sa, job, hu, ha, hs⟩
      exact ⟨sa, job, (hpub sa).mp hu, ha, hs⟩
    · rintro ⟨sa, job, hu, ha, hs⟩
      exact ⟨sa, job, (hpub sa).mpr hu, ha, hs⟩
  have hcompat : ∀ h, Compatible v₁ h ↔ Compatible v₂ h := by
    intro h
    unfold Compatible
    constructor
    · rintro ⟨hlaw, hgr, hocc, hatt, hcov⟩
      refine ⟨hlaw, hattr ▸ hgr, ?_, ?_, ?_⟩
      · intro m k e ha hnc
        exact hocc m k e ((hassert m k e).mpr ha) (fun hc => hnc ((hconf m k).mp hc))
      · intro acc t p a b u act val ha hnc
        exact hatt acc t p a b u act val ((hstate acc t p a b u act val).mpr ha)
          (fun hc => hnc ((hsconf acc t p a b u act).mp hc))
      · intro sa cov hu ha hf hlic hnoj hnoc k e hmem hr hproj
        have hu1 : v₁.publicUsable sa := (hpub sa).mpr hu
        have hlic1 : cov.checkpoint.licensesWhole cov.protocol v₁ :=
          (hck sa cov hu1 ha).mpr hlic
        have h1 := hcov sa cov hu1 ha (hattr.symm ▸ hf) hlic1
          (fun hj => hnoj ((hjob cov.mechanism).mp hj))
          (fun k' hr' hc => hnoc k' hr' ((hconf cov.mechanism k').mp hc))
          k e hmem hr hproj
        exact (hassert cov.mechanism k e).mp h1
    · rintro ⟨hlaw, hgr, hocc, hatt, hcov⟩
      refine ⟨hlaw, hattr.symm ▸ hgr, ?_, ?_, ?_⟩
      · intro m k e ha hnc
        exact hocc m k e ((hassert m k e).mp ha) (fun hc => hnc ((hconf m k).mpr hc))
      · intro acc t p a b u act val ha hnc
        exact hatt acc t p a b u act val ((hstate acc t p a b u act val).mp ha)
          (fun hc => hnc ((hsconf acc t p a b u act).mpr hc))
      · intro sa cov hu ha hf hlic hnoj hnoc k e hmem hr hproj
        have hlic2 : cov.checkpoint.licensesWhole cov.protocol v₂ :=
          (hck sa cov hu ha).mp hlic
        have h2 := hcov sa cov ((hpub sa).mp hu) ha (hattr ▸ hf) hlic2
          (fun hj => hnoj ((hjob cov.mechanism).mpr hj))
          (fun k' hr' hc => hnoc k' hr' ((hconf cov.mechanism k').mpr hc))
          k e hmem hr hproj
        exact (hassert cov.mechanism k e).mpr h2
  refine ⟨hcompat, ?_⟩
  intro A q a
  unfold Established
  constructor
  · rintro ⟨⟨h₀, hh₀⟩, hall⟩
    exact ⟨⟨h₀, (hcompat h₀).mp hh₀⟩, fun h hh => hall h ((hcompat h).mpr hh)⟩
  · rintro ⟨⟨h₀, hh₀⟩, hall⟩
    exact ⟨⟨h₀, (hcompat h₀).mpr hh₀⟩, fun h hh => hall h ((hcompat h).mp hh)⟩

/-! ## 6. Wrong-system witnesses

Each theorem exhibits a concrete failure of one rejected evidence shortcut against the contract
above, including the six core witnesses and the hardening witnesses on cut authentication,
whole-bucket window containment, query-hypothesis isolation, multi-key keeper state, and sourced
writer grounding.
-/

section WrongSystemWitnesses

/-- Evaluation of a `MatchClause` against a simple decoded frame (fields + headers). -/
def MatchClause.eval (field : WirePath → Option WireValue) (header : String → Option WireValue) :
    MatchClause → Bool
  | .always => true
  | .fieldEquals p v => field p == some v
  | .fieldPresent p => (field p).isSome
  | .fieldAbsent p => (field p).isNone
  | .headerEquals k v => header k == some v
  | .and l r => l.eval field header && r.eval field header
  | .or l r => l.eval field header || r.eval field header

/-- **Witness 1 (Regularity admitted as source condition).** A state guard requiring
`state ∈ {EXPIRED, TERMINATED}` rejects a `CLOSED` frame carrying the source's own resolution
discriminator `method = EVENT_TIER_1`, dropping valid settlements. -/
theorem witness1_state_guard_drops_closed_settlement :
    let sourceCond := MatchClause.fieldEquals ["method"] (.str "EVENT_TIER_1")
    let stateGuard := MatchClause.and sourceCond
      (MatchClause.or
        (MatchClause.fieldEquals ["state"] (.str "EXPIRED"))
        (MatchClause.fieldEquals ["state"] (.str "TERMINATED")))
    let closedFrame : WirePath → Option WireValue := fun p =>
      if p = ["method"] then some (.str "EVENT_TIER_1")
      else if p = ["state"] then some (.str "CLOSED")
      else none
    sourceCond.eval closedFrame (fun _ => none) = true ∧
    stateGuard.eval closedFrame (fun _ => none) = false := by
  decide

/-- Helper: whether `(k, e)` appears in mechanism `m`'s log of `h`. -/
private def hasEntry (h : History) (m : Mechanism) (k : EntryKey)
    (e : MechanismEntry m) : Bool :=
  decide ((k, e) ∈ h m)

private theorem mem_of_hasEntry {h : History} {m : Mechanism} {k : EntryKey}
    {e : MechanismEntry m} (he : hasEntry h m k e = true) : (k, e) ∈ h m :=
  of_decide_eq_true he

private def witnessPrefixCut (c : Cut) (n : Nat) : Option Cut :=
  if n = 0 then some Cut.empty
  else if n = c.next then some c
  else none

private theorem history_apply_other (h : History) (o : WorldOccurrence) (m : Mechanism)
    (hne : m ≠ o.1) : History.apply h o m = h m :=
  Function.update_of_ne hne _ _

private theorem mem_history_apply (h : History) (o : WorldOccurrence) (m : Mechanism)
    (x : EntryKey × MechanismEntry m) :
    x ∈ History.apply h o m ↔ x ∈ h m ∨ (⟨m, x⟩ : WorldOccurrence) = o :=
  mem_happen (K := fun _ : Mechanism => EntryKey) (E := MechanismEntry) h o m x

private theorem lawful_empty : LawfulHistory History.empty := by
  refine ⟨written_empty, ?_, ?_, ?_⟩
  · intro m k e e' h _
    exact absurd h (Finset.notMem_empty _)
  · intro a
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ h _; exact absurd h (Finset.notMem_empty _)
    · intro _ _ _ _ h; exact absurd h (Finset.notMem_empty _)
    · intro _ _ h; exact absurd h (Finset.notMem_empty _)
  · intro s _ _ _ h
    exact absurd h (Finset.notMem_empty _)

private theorem grounded_empty (attr : WriterAttribution) :
    AttributionGrounded attr History.empty := by
  intro _ _ ⟨_, _, hmem⟩ _
  exact absurd hmem (Finset.notMem_empty _)

private theorem lawful_single_nonnormative (o : WorldOccurrence)
    (hnp : ∀ a, o.1 ≠ .parties a) (hni : ∀ s, o.1 ≠ .issuer s) :
    LawfulHistory (History.apply History.empty o) := by
  refine ⟨written_happen written_empty o, ?_, ?_, ?_⟩
  · intro m k' e₁ e₂ h1 h2
    have h1' := (mem_history_apply History.empty o m (k', e₁)).mp h1
    have h2' := (mem_history_apply History.empty o m (k', e₂)).mp h2
    rcases h1' with hm1 | heq1
    · exact absurd hm1 (Finset.notMem_empty _)
    · rcases h2' with hm2 | heq2
      · exact absurd hm2 (Finset.notMem_empty _)
      · have heq := heq1.trans heq2.symm
        cases heq
        rfl
  · intro ag
    have hempty : History.apply History.empty o (.parties ag) = ∅ :=
      history_apply_other History.empty o (.parties ag) (fun h => hnp ag h.symm)
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ h _
      rw [hempty] at h; exact absurd h (Finset.notMem_empty _)
    · intro _ _ _ _ h
      rw [hempty] at h; exact absurd h (Finset.notMem_empty _)
    · intro _ _ h
      rw [hempty] at h; exact absurd h (Finset.notMem_empty _)
  · intro s _ _ _ h
    have hempty : History.apply History.empty o (.issuer s) = ∅ :=
      history_apply_other History.empty o (.issuer s) (fun h => hni s h.symm)
    rw [hempty] at h; exact absurd h (Finset.notMem_empty _)

private theorem grounded_single_nonnormative (attr : WriterAttribution) (o : WorldOccurrence)
    (hnp : ∀ a, o.1 ≠ .parties a) :
    AttributionGrounded attr (History.apply History.empty o) := by
  intro ag _ ⟨_, _, hmem⟩ _
  have hempty : History.apply History.empty o (.parties ag) = ∅ :=
    history_apply_other History.empty o (.parties ag) (fun h => hnp ag h.symm)
  rw [hempty] at hmem
  exact absurd hmem (Finset.notMem_empty _)

private theorem grounded_double_nonnormative (attr : WriterAttribution) (o₁ o₂ : WorldOccurrence)
    (hnp₁ : ∀ a, o₁.1 ≠ .parties a) (hnp₂ : ∀ a, o₂.1 ≠ .parties a) :
    AttributionGrounded attr (History.apply (History.apply History.empty o₁) o₂) := by
  intro ag _ ⟨_, _, hmem⟩ _
  have he1 : History.apply (History.apply History.empty o₁) o₂ (.parties ag) =
      History.apply History.empty o₁ (.parties ag) :=
    history_apply_other _ o₂ (.parties ag) (fun h => hnp₂ ag h.symm)
  have he2 : History.apply History.empty o₁ (.parties ag) = ∅ :=
    history_apply_other History.empty o₁ (.parties ag) (fun h => hnp₁ ag h.symm)
  rw [he1.trans he2] at hmem
  exact absurd hmem (Finset.notMem_empty _)

/-- **Witness 2 (Absent wire field read as `false`).** When a frame carries no
`settlementPreliminaryFlag` assertion (empty view on that coordinate), two lawful histories — one
preliminary (`some true`) and one final (`some false`) — are both compatible, so finality is NOT
established. Coercing absence to `false` fabricates finality. -/
theorem witness2_absent_field_does_not_establish_finality
    (attr : WriterAttribution) (a : Name .agreement) (prov : ProvisionId)
    (k : EntryKey) (unit : UnitSpec) :
    let v : View := ⟨Cut.empty, [], witnessPrefixCut Cut.empty, attr, []⟩
    let ePrelim : ExerciseEntry := .fix 1 unit (some .nominal) (some true) none none
    let eFinal  : ExerciseEntry := .fix 1 unit (some .nominal) (some false) none none
    let hPrelim := History.apply History.empty ⟨.power a prov, (k, ePrelim)⟩
    let hFinal  := History.apply History.empty ⟨.power a prov, (k, eFinal)⟩
    Compatible v hPrelim ∧ Compatible v hFinal ∧
    ¬ Established v (fun h => hasEntry h (.power a prov) k eFinal) true := by
  intro v ePrelim eFinal hPrelim hFinal
  have hp : Compatible v hPrelim := by
    refine ⟨lawful_single_nonnormative _ (fun _ h => by cases h) (fun _ h => by cases h),
      grounded_single_nonnormative attr _ (fun _ h => by cases h),
      ?_, ?_, ?_⟩
    · intro _ _ _ ⟨_, ⟨⟨hmem, _, _⟩, _⟩, _, _⟩ _; simp [v] at hmem
    · intro _ _ _ _ _ _ _ _ ⟨_, _, ⟨⟨hmem, _, _⟩, _⟩, _, _, _⟩ _; simp [v] at hmem
    · intro _ _ ⟨⟨hmem, _, _⟩, _⟩; simp [v] at hmem
  have hf : Compatible v hFinal := by
    refine ⟨lawful_single_nonnormative _ (fun _ h => by cases h) (fun _ h => by cases h),
      grounded_single_nonnormative attr _ (fun _ h => by cases h),
      ?_, ?_, ?_⟩
    · intro _ _ _ ⟨_, ⟨⟨hmem, _, _⟩, _⟩, _, _⟩ _; simp [v] at hmem
    · intro _ _ _ _ _ _ _ _ ⟨_, _, ⟨⟨hmem, _, _⟩, _⟩, _, _, _⟩ _; simp [v] at hmem
    · intro _ _ ⟨⟨hmem, _, _⟩, _⟩; simp [v] at hmem
  refine ⟨hp, hf, ?_⟩
  intro ⟨_, hall⟩
  have h1 := hall hPrelim hp
  have hnot : (k, eFinal) ∉ hPrelim (.power a prov) := by
    intro hmem
    have hmem' := (mem_history_apply History.empty ⟨.power a prov, (k, ePrelim)⟩
      (.power a prov) (k, eFinal)).mp hmem
    rcases hmem' with hempty | heq
    · exact absurd hempty (Finset.notMem_empty _)
    · have hpair : (k, eFinal) = (k, ePrelim) := eq_of_heq (Sigma.mk.inj heq).2
      have hval : eFinal = ePrelim := congrArg Prod.snd hpair
      dsimp only [eFinal, ePrelim] at hval
      cases hval
  exact hnot (mem_of_hasEntry h1)

/-- **Witness 3 (Daily mark read as settlement).** Observing a venue daily mark/book entry on
`Mechanism.venue a` leaves the determination log `Mechanism.power a prov` open to both `0` and
`1` payouts in compatible histories, so a daily mark never establishes settlement. -/
theorem witness3_daily_mark_does_not_establish_settlement
    (attr : WriterAttribution) (a : Name .agreement) (prov : ProvisionId)
    (kMark kFix : EntryKey) (proto : Name .protocol) (unit : UnitSpec) :
    let markEntry : VenueEntry := .bookSnapshot proto [⟨4 / 10, 100⟩] []
    let markOcc : WorldOccurrence := ⟨.venue a, (kMark, markEntry)⟩
    let sa : StampedAssertion :=
      ⟨.occurrence markOcc none, 0, attr.writerOf (.venue a), ⟨"r", "mark"⟩, .recordObs, 1, []⟩
    let v : View := ⟨⟨1, Digest.zero⟩, [], witnessPrefixCut ⟨1, Digest.zero⟩, attr, [sa]⟩
    let eZero : ExerciseEntry := .fix 0 unit (some .nominal) (some false) none none
    let eOne  : ExerciseEntry := .fix 1 unit (some .nominal) (some false) none none
    let hZero := History.apply (History.apply History.empty markOcc) ⟨.power a prov, (kFix, eZero)⟩
    let hOne  := History.apply (History.apply History.empty markOcc) ⟨.power a prov, (kFix, eOne)⟩
    Compatible v hZero ∧ Compatible v hOne ∧
    ¬ Established v (fun h => hasEntry h (.power a prov) kFix eOne) true := by
  intro markEntry markOcc sa v eZero eOne hZero hOne
  have hLaw : ∀ (e : ExerciseEntry),
      LawfulHistory (History.apply (History.apply History.empty markOcc) ⟨.power a prov, (kFix, e)⟩) := by
    intro e
    let hMark := History.apply History.empty markOcc
    let oFix : WorldOccurrence := ⟨.power a prov, (kFix, e)⟩
    refine ⟨written_happen (written_happen written_empty markOcc) oFix, ?_, ?_, ?_⟩
    · intro m k' e₁ e₂ h1 h2
      have h1' := (mem_history_apply hMark oFix m (k', e₁)).mp h1
      have h2' := (mem_history_apply hMark oFix m (k', e₂)).mp h2
      have unwrap : ∀ (ex : MechanismEntry m),
          (k', ex) ∈ hMark m ∨ (⟨m, (k', ex)⟩ : WorldOccurrence) = oFix →
          (⟨m, (k', ex)⟩ : WorldOccurrence) = markOcc ∨ (⟨m, (k', ex)⟩ : WorldOccurrence) = oFix := by
        intro ex hx
        rcases hx with hm | hf
        · rcases (mem_history_apply History.empty markOcc m (k', ex)).mp hm with he | hmk
          · exact absurd he (Finset.notMem_empty _)
          · exact Or.inl hmk
        · exact Or.inr hf
      rcases unwrap e₁ h1' with h1m | h1f <;> rcases unwrap e₂ h2' with h2m | h2f
      · have heq := h1m.trans h2m.symm; cases heq; rfl
      · have hm1 : m = .venue a := congrArg Sigma.fst h1m
        have hm2 : m = .power a prov := congrArg Sigma.fst h2f
        rw [hm1] at hm2; cases hm2
      · have hm1 : m = .power a prov := congrArg Sigma.fst h1f
        have hm2 : m = .venue a := congrArg Sigma.fst h2m
        rw [hm1] at hm2; cases hm2
      · have heq := h1f.trans h2f.symm; cases heq; rfl
    · intro ag
      have he1 : History.apply hMark oFix (.parties ag) = hMark (.parties ag) :=
        history_apply_other hMark oFix (.parties ag) (by intro h; cases h)
      have he2 : hMark (.parties ag) = ∅ :=
        history_apply_other History.empty markOcc (.parties ag) (by intro h; cases h)
      have hempty : History.apply hMark oFix (.parties ag) = ∅ := he1.trans he2
      refine ⟨?_, ?_, ?_⟩
      · intro _ _ _ _ _ _ h _; rw [hempty] at h; exact absurd h (Finset.notMem_empty _)
      · intro _ _ _ _ h; rw [hempty] at h; exact absurd h (Finset.notMem_empty _)
      · intro _ _ h; rw [hempty] at h; exact absurd h (Finset.notMem_empty _)
    · intro s _ _ _ h
      have he1 : History.apply hMark oFix (.issuer s) = hMark (.issuer s) :=
        history_apply_other hMark oFix (.issuer s) (by intro h; cases h)
      have he2 : hMark (.issuer s) = ∅ :=
        history_apply_other History.empty markOcc (.issuer s) (by intro h; cases h)
      rw [he1.trans he2] at h; exact absurd h (Finset.notMem_empty _)
  have hCompat : ∀ (e : ExerciseEntry),
      Compatible v (History.apply (History.apply History.empty markOcc) ⟨.power a prov, (kFix, e)⟩) := by
    intro e
    refine ⟨hLaw e,
      grounded_double_nonnormative attr markOcc ⟨.power a prov, (kFix, e)⟩
        (fun _ h => by cases h) (fun _ h => by cases h),
      ?_, ?_, ?_⟩
    · intro m k' e' ⟨sa', ⟨⟨hmem, _, _⟩, _⟩, _, hcase⟩ _
      simp only [v, List.mem_singleton] at hmem
      subst hmem
      rcases hcase with ⟨t, heq⟩ | ⟨occs, t, heq, _⟩ | ⟨acc, ke, heq, _⟩
      · have hocc : (⟨m, (k', e')⟩ : WorldOccurrence) = ⟨.venue a, (kMark, markEntry)⟩ := by
          injection heq with hocc; exact hocc.symm
        cases hocc
        have hm1 : (kMark, markEntry) ∈ History.apply History.empty markOcc (.venue a) :=
          (mem_history_apply History.empty markOcc (.venue a) (kMark, markEntry)).mpr (Or.inr rfl)
        exact (mem_history_apply (History.apply History.empty markOcc)
          ⟨.power a prov, (kFix, e)⟩ (.venue a) (kMark, markEntry)).mpr (Or.inl hm1)
      · cases heq
      · cases heq
    · intro _ _ _ _ _ _ _ _ ⟨sa', _, ⟨⟨hmem, _, _⟩, _⟩, _, ha, _⟩ _
      simp only [v, List.mem_singleton] at hmem
      subst hmem
      cases ha
    · intro sa' cov ⟨⟨hmem, _, _⟩, _⟩ ha
      simp only [v, List.mem_singleton] at hmem
      subst hmem
      cases ha
  have hz := hCompat eZero
  have ho := hCompat eOne
  refine ⟨hz, ho, ?_⟩
  intro ⟨_, hall⟩
  have h1 := hall hZero hz
  have hnot : (kFix, eOne) ∉ hZero (.power a prov) := by
    intro hmem
    have hmem' := (mem_history_apply (History.apply History.empty markOcc)
      ⟨.power a prov, (kFix, eZero)⟩ (.power a prov) (kFix, eOne)).mp hmem
    rcases hmem' with hm | heq
    · have hempty : History.apply History.empty markOcc (.power a prov) = ∅ :=
        history_apply_other History.empty markOcc (.power a prov) (by intro h; cases h)
      rw [hempty] at hm; exact absurd hm (Finset.notMem_empty _)
    · have hpair : (kFix, eOne) = (kFix, eZero) := eq_of_heq (Sigma.mk.inj heq).2
      have hval : eOne = eZero := congrArg Prod.snd hpair
      dsimp only [eOne, eZero] at hval
      cases hval
  exact hnot (mem_of_hasEntry h1)

/-- **Witness 4 (Sampled channel read as whole).** A `sampledKeepClass` coverage statement has
`canEstablishWhole = false` and `licensesWhole = False`: even with zero observed entries, a lawful
history containing an unobserved entry remains compatible, so absence is NOT established. -/
theorem witness4_sampled_channel_does_not_establish_absence
    (attr : WriterAttribution) (a : Name .agreement) (prov : ProvisionId)
    (k : EntryKey) (e : ExerciseEntry) :
    let cov : CoverageStatement :=
      ⟨.power a prov, ProjectionSpec.all (.power a prov) "determination", fun _ => true,
        TimeWindow.all, .sampledKeepClass "keep-1-in-20",
        .partialOnly "keep-1-in-20" ⟨1, Digest.zero⟩⟩
    let sa : StampedAssertion :=
      ⟨.coverage cov, 0, attr.writerOf (.power a prov), ⟨"r", "cov"⟩, .recordObs, 1, []⟩
    let v : View := ⟨⟨1, Digest.zero⟩, [], witnessPrefixCut ⟨1, Digest.zero⟩, attr, [sa]⟩
    let hNonEmpty := History.apply History.empty ⟨.power a prov, (k, e)⟩
    cov.protocol.canEstablishWhole = false ∧
    Compatible v History.empty ∧
    Compatible v hNonEmpty ∧
    ¬ Established v (fun h => decide (h (.power a prov) = ∅)) true := by
  intro cov sa v hNonEmpty
  have hcan : cov.protocol.canEstablishWhole = false := rfl
  have hCompatOf : ∀ h, LawfulHistory h → AttributionGrounded attr h → Compatible v h := by
    intro h hlaw hgr
    refine ⟨hlaw, hgr, ?_, ?_, ?_⟩
    · intro _ _ _ ⟨sa', ⟨⟨hmem, _, _⟩, _⟩, _, hcase⟩ _
      simp only [v, List.mem_singleton] at hmem
      subst hmem
      rcases hcase with ⟨_, heq⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩ <;> cases heq
    · intro _ _ _ _ _ _ _ _ ⟨sa', _, ⟨⟨hmem, _, _⟩, _⟩, _, ha, _⟩ _
      simp only [v, List.mem_singleton] at hmem
      subst hmem
      cases ha
    · intro sa' cov' ⟨⟨hmem, _, _⟩, _⟩ ha _ hlic
      simp only [v, List.mem_singleton] at hmem
      subst hmem
      cases ha
      exact False.elim hlic
  have hempty := hCompatOf History.empty lawful_empty (grounded_empty attr)
  have hne := hCompatOf hNonEmpty
    (lawful_single_nonnormative _ (fun _ h => by cases h) (fun _ h => by cases h))
    (grounded_single_nonnormative attr _ (fun _ h => by cases h))
  refine ⟨hcan, hempty, hne, ?_⟩
  intro ⟨_, hall⟩
  have h1 := hall hNonEmpty hne
  have hmem : (k, e) ∈ hNonEmpty (.power a prov) :=
    (mem_history_apply History.empty ⟨.power a prov, (k, e)⟩ (.power a prov) (k, e)).mpr (Or.inr rfl)
  have hneEmpty : hNonEmpty (.power a prov) ≠ ∅ := by
    intro heq
    rw [heq] at hmem
    exact Finset.notMem_empty _ hmem
  simp [hneEmpty] at h1

/-- **Witness 5 (Identity read from a key's prefix).** Two distinct writer-scoped names can share
the same prefix of `code` (or the same `code` under different registries); any map that keeps only
a fixed prefix of `code` (or discards `registry`) merges distinct identities. -/
theorem witness5_prefix_map_merges_distinct_identities (n : Nat) :
    let prefixOf : ScopedName → List Char := fun s => s.code.toList.take n
    let a : ScopedName := ⟨"kalshi_market_ticker", String.ofList (List.replicate n 'A' ++ ['1'])⟩
    let b : ScopedName := ⟨"kalshi_market_ticker", String.ofList (List.replicate n 'A' ++ ['2'])⟩
    a ≠ b ∧ prefixOf a = prefixOf b := by
  intro prefixOf a b
  constructor
  · intro heq
    have hcode : a.code = b.code := congrArg ScopedName.code heq
    have h := congrArg String.toList hcode
    simp [a, b] at h
  · simp [prefixOf, a, b]

/-- **Witness 6 (Relayed report taken as constitutive).** When `relay ≠ publisher` (such as an
exchange relaying a third-party benchmark index), `forceOf` is `reportive`, NOT `constitutive`.
A view containing only the relayed report leaves the publisher's own log open to distinct values,
so the publisher's report is NOT constitutively established. -/
theorem witness6_relayed_report_is_reportive
    (attr : WriterAttribution) (relay publisher : Name .party) (qty : Name .quantity)
    (hdiff : relay ≠ publisher) (k : EntryKey) (unit : UnitSpec) :
    let m := Mechanism.publisher publisher qty
    let eRelay : ReportEntry := ⟨100, unit, none⟩
    let eActual : ReportEntry := ⟨101, unit, none⟩
    let sa : StampedAssertion :=
      ⟨.occurrence ⟨m, (k, eRelay)⟩ none, 0, relay, ⟨"r", "relay"⟩, .recordObs, 1, []⟩
    let v : View := ⟨⟨1, Digest.zero⟩, [], witnessPrefixCut ⟨1, Digest.zero⟩, attr, [sa]⟩
    let hSame := History.apply History.empty ⟨m, (k, eRelay)⟩
    let hDiff := History.apply History.empty ⟨m, (k, eActual)⟩
    forceOf attr relay m = .reportive ∧
    Compatible v hSame ∧ Compatible v hDiff ∧
    ¬ Established v (fun h => hasEntry h m k eRelay) true := by
  intro m eRelay eActual sa v hSame hDiff
  have hwriter : attr.writerOf m = publisher := attr.publisher_writer publisher qty
  have hrep : forceOf attr relay m = .reportive :=
    (forceOf_eq_reportive_iff attr relay m).mpr (hwriter ▸ hdiff)
  have hCompatOf : ∀ (e : ReportEntry), Compatible v (History.apply History.empty ⟨m, (k, e)⟩) := by
    intro e
    refine ⟨lawful_single_nonnormative ⟨m, (k, e)⟩ (fun _ h => by cases h) (fun _ h => by cases h),
      grounded_single_nonnormative attr ⟨m, (k, e)⟩ (fun _ h => by cases h),
      ?_, ?_, ?_⟩
    · intro m' k' e' ⟨sa', ⟨⟨hmem, _, _⟩, _⟩, hf, hcase⟩ _
      simp only [v, List.mem_singleton] at hmem
      subst hmem
      rcases hcase with ⟨_, heq⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩
      · have hocc : (⟨m', (k', e')⟩ : WorldOccurrence) = ⟨m, (k, eRelay)⟩ := by
          injection heq with hocc; exact hocc.symm
        have hm' : m' = m := congrArg Sigma.fst hocc
        subst hm'
        rw [hrep] at hf
        cases hf
      · cases heq
      · cases heq
    · intro _ _ _ _ _ _ _ _ ⟨sa', _, ⟨⟨hmem, _, _⟩, _⟩, _, ha, _⟩ _
      simp only [v, List.mem_singleton] at hmem
      subst hmem
      cases ha
    · intro sa' cov ⟨⟨hmem, _, _⟩, _⟩ ha
      simp only [v, List.mem_singleton] at hmem
      subst hmem
      cases ha
  have hs := hCompatOf eRelay
  have hd := hCompatOf eActual
  refine ⟨hrep, hs, hd, ?_⟩
  intro ⟨_, hall⟩
  have h1 := hall hDiff hd
  have hnot : (k, eRelay) ∉ hDiff m := by
    intro hmem
    have hmem' := (mem_history_apply History.empty ⟨m, (k, eActual)⟩ m (k, eRelay)).mp hmem
    rcases hmem' with hempty | heq
    · exact absurd hempty (Finset.notMem_empty _)
    · have hpair : (k, eRelay) = (k, eActual) := eq_of_heq (Sigma.mk.inj heq).2
      have hval : eRelay = eActual := congrArg Prod.snd hpair
      dsimp only [eRelay, eActual] at hval
      have : (100 : ℚ) = 101 := congrArg ReportEntry.value hval
      norm_num at this
  exact hnot (mem_of_hasEntry h1)

/-- **Receipt does not establish availability on `View`.** A record received at sequence `8` with
availability cut `20` is NOT usable at cut `10` (even though `8 < 10`) and becomes usable at
cut `20`. -/
theorem view_receipt_does_not_establish_availability
    (attr : WriterAttribution) (o : WorldOccurrence) :
    let sa : StampedAssertion :=
      ⟨.occurrence o none, 8, attr.writerOf o.1, ⟨"r", "rel"⟩, .recordObs, 20, []⟩
    let v10 : View := ⟨⟨10, Digest.zero⟩, [], witnessPrefixCut ⟨10, Digest.zero⟩, attr, [sa]⟩
    let v20 : View := ⟨⟨20, Digest.zero⟩, [], witnessPrefixCut ⟨20, Digest.zero⟩, attr, [sa]⟩
    sa.recordSeq < v10.cut.next ∧ ¬ v10.usable sa ∧ v20.usable sa := by
  intro sa v10 v20
  refine ⟨by show (8 : Nat) < 10; decide, ?_, ?_⟩
  · intro ⟨_, _, havail⟩
    change (20 : Nat) ≤ 10 at havail
    omega
  · exact ⟨by simp [v20], by show (8 : Nat) < 20; decide, by show (20 : Nat) ≤ 20; decide⟩

/-- **Complete coverage still leaves conflicting assertions on `(m, k)` open.** When two usable
constitutive assertions disagree on `(m, k)` (`e₁ ≠ e₂`), `v.hasConflict m k` holds even beside
a licensed whole-range `CoverageStatement`, leaving both single-entry histories compatible and
establishing neither entry. -/
theorem view_conflict_under_whole_coverage_leaves_resolution_open
    (attr : WriterAttribution) (a : Name .agreement) (prov : ProvisionId)
    (k : EntryKey) (unit : UnitSpec) :
    let m := Mechanism.power a prov
    let e₁ : ExerciseEntry := .fix 0 unit (some .nominal) (some false) none none
    let e₂ : ExerciseEntry := .fix 1 unit (some .nominal) (some false) none none
    let w := attr.writerOf m
    let sa₁ : StampedAssertion := ⟨.occurrence ⟨m, (k, e₁)⟩ none, 0, w, ⟨"r", "1"⟩, .recordObs, 1, []⟩
    let sa₂ : StampedAssertion := ⟨.occurrence ⟨m, (k, e₂)⟩ none, 1, w, ⟨"r", "2"⟩, .recordObs, 2, []⟩
    let cov : CoverageStatement :=
      ⟨m, ProjectionSpec.all m "determination", fun _ => true, TimeWindow.all,
        .requestResponse, .completedExchange ⟨"req", "1"⟩ ⟨3, Digest.zero⟩⟩
    let saCov : StampedAssertion := ⟨.coverage cov, 2, w, ⟨"r", "cov"⟩, .recordObs, 3, []⟩
    let v : View := ⟨⟨3, Digest.zero⟩, [], witnessPrefixCut ⟨3, Digest.zero⟩, attr, [sa₁, sa₂, saCov]⟩
    let h₁ := History.apply History.empty ⟨m, (k, e₁)⟩
    let h₂ := History.apply History.empty ⟨m, (k, e₂)⟩
    v.hasConflict m k ∧ Compatible v h₁ ∧ Compatible v h₂ ∧
    ¬ Established v (fun h => hasEntry h m k e₁) true := by
  intro m e₁ e₂ w sa₁ sa₂ cov saCov v h₁ h₂
  have hf : forceOf attr w m = .constitutive := (forceOf_eq_constitutive_iff attr w m).mpr rfl
  have hne : e₁ ≠ e₂ := by
    intro heq
    have : (0 : ℚ) = 1 := by
      dsimp only [e₁, e₂] at heq
      cases heq
    norm_num at this
  have ha₁ : v.assertsConstitutive m k e₁ :=
    ⟨sa₁, ⟨⟨by simp [v], by show (0 : Nat) < 3; decide, by show (1 : Nat) ≤ 3; decide⟩, by intro h; cases h⟩,
      hf, Or.inl ⟨none, rfl⟩⟩
  have ha₂ : v.assertsConstitutive m k e₂ :=
    ⟨sa₂, ⟨⟨by simp [v], by show (1 : Nat) < 3; decide, by show (2 : Nat) ≤ 3; decide⟩, by intro h; cases h⟩,
      hf, Or.inl ⟨none, rfl⟩⟩
  have hconf : v.hasConflict m k := ⟨e₁, e₂, ha₁, ha₂, hne⟩
  have hCompatOf : ∀ (e : ExerciseEntry), Compatible v (History.apply History.empty ⟨m, (k, e)⟩) := by
    intro e
    refine ⟨lawful_single_nonnormative ⟨m, (k, e)⟩ (fun _ h => by cases h) (fun _ h => by cases h),
      grounded_single_nonnormative attr ⟨m, (k, e)⟩ (fun _ h => by cases h),
      ?_, ?_, ?_⟩
    · intro m' k' e' ⟨sa', ⟨⟨hmem, _, _⟩, _⟩, _, hcase⟩ hnc
      simp only [v, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · rcases hcase with ⟨_, heq⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩
        · have hocc : (⟨m', (k', e')⟩ : WorldOccurrence) = ⟨m, (k, e₁)⟩ := by
            injection heq with hocc; exact hocc.symm
          have hm' : m' = m := congrArg Sigma.fst hocc
          subst hm'
          have hk' : k' = k := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj hocc).2)
          subst hk'
          exact absurd hconf hnc
        · cases heq
        · cases heq
      · rcases hcase with ⟨_, heq⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩
        · have hocc : (⟨m', (k', e')⟩ : WorldOccurrence) = ⟨m, (k, e₂)⟩ := by
            injection heq with hocc; exact hocc.symm
          have hm' : m' = m := congrArg Sigma.fst hocc
          subst hm'
          have hk' : k' = k := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj hocc).2)
          subst hk'
          exact absurd hconf hnc
        · cases heq
        · cases heq
      · rcases hcase with ⟨_, heq⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩ <;> cases heq
    · intro _ _ _ _ _ _ _ _ ⟨sa', _, ⟨⟨hmem, _, _⟩, _⟩, _, ha, _⟩ _
      simp only [v, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;> cases ha
    · intro sa' cov' ⟨⟨hmem, _, _⟩, _⟩ ha _ _ _ hnoc
      simp only [v, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · cases ha
      · cases ha
      · cases ha
        exact absurd hconf (hnoc k ⟨rfl, ⟨trivial, trivial⟩⟩)
  have hc₁ := hCompatOf e₁
  have hc₂ := hCompatOf e₂
  refine ⟨hconf, hc₁, hc₂, ?_⟩
  intro ⟨_, hall⟩
  have hres := hall h₂ hc₂
  have hnot : (k, e₁) ∉ h₂ m := by
    intro hmem
    have hmem' := (mem_history_apply History.empty ⟨m, (k, e₂)⟩ m (k, e₁)).mp hmem
    rcases hmem' with hempty | heq
    · exact absurd hempty (Finset.notMem_empty _)
    · have hpair : (k, e₁) = (k, e₂) := eq_of_heq (Sigma.mk.inj heq).2
      exact hne (congrArg Prod.snd hpair)
  exact hnot (mem_of_hasEntry hres)

/-- **Keeper `stateAttestation` constrains compatible histories.** A usable constitutive
`stateAttestation` for `(account, key, .attestation proj asset basis 100 none)` excludes both
`History.empty` and any history attesting a conflicting balance (`50`) at `key.atUtc`, while
admitting the matching history and establishing `h.attestsAccountState ... 100`. -/
theorem constitutive_stateAttestation_excludes_disagreeing_history
    (attr : WriterAttribution) (account : Name .agreement) (asset : Name .asset)
    (unit : UnitSpec) (k : EntryKey) :
    let proj : Name .quantity := ⟨⟨"keeper", "available_funds"⟩⟩
    let basis : Name .quantity := ⟨⟨"keeper", "cash"⟩⟩
    let e100 : KeeperEntry := .attestation proj asset basis 100 unit none
    let e50  : KeeperEntry := .attestation proj asset basis 50 unit none
    let sa : StampedAssertion :=
      ⟨.stateAttestation account k e100, 0, attr.writerOf (.keeper account),
        ⟨"r", "bal"⟩, .recordObs, 1, []⟩
    let v : View := ⟨⟨1, Digest.zero⟩, [], witnessPrefixCut ⟨1, Digest.zero⟩, attr, [sa]⟩
    let h100 := History.apply History.empty ⟨.keeper account, (k, e100)⟩
    let h50  := History.apply History.empty ⟨.keeper account, (k, e50)⟩
    Compatible v h100 ∧
    ¬ Compatible v History.empty ∧
    ¬ Compatible v h50 ∧
    ∀ h, Compatible v h → h.attestsAccountState account k.atUtc proj asset basis unit none 100 := by
  intro proj basis e100 e50 sa v h100 h50
  have hf : forceOf attr (attr.writerOf (.keeper account)) (.keeper account) = .constitutive :=
    (forceOf_eq_constitutive_iff attr _ _).mpr rfl
  have hsa : v.assertsAccountState account k.atUtc proj asset basis unit none 100 :=
    ⟨sa, k, ⟨⟨by simp [v], by show (0 : Nat) < 1; decide, by show (1 : Nat) ≤ 1; decide⟩, by intro h; cases h⟩,
      hf, rfl, rfl⟩
  have hnoStateConf : ¬ v.hasStateConflict account k.atUtc proj asset basis unit none := by
    rintro ⟨v₁, v₂, ⟨sa₁, k₁, ⟨⟨hm1, _, _⟩, _⟩, _, ha1, _⟩, ⟨sa₂, k₂, ⟨⟨hm2, _, _⟩, _⟩, _, ha2, _⟩, hne⟩
    simp only [v, List.mem_singleton] at hm1 hm2
    subst hm1; subst hm2
    have hv1 : v₁ = 100 := by
      injection ha1 with _ _ he1
      dsimp only [e100] at he1
      injection he1 with _ _ _ hval1 _ _
      exact hval1.symm
    have hv2 : v₂ = 100 := by
      injection ha2 with _ _ he2
      dsimp only [e100] at he2
      injection he2 with _ _ _ hval2 _ _
      exact hval2.symm
    exact hne (hv1.trans hv2.symm)
  have hAll : ∀ h, Compatible v h →
      h.attestsAccountState account k.atUtc proj asset basis unit none 100 :=
    fun h hc => hc.2.2.2.1 account k.atUtc proj asset basis unit none 100 hsa hnoStateConf
  have hc100 : Compatible v h100 := by
    refine ⟨lawful_single_nonnormative ⟨.keeper account, (k, e100)⟩
      (fun _ h => by cases h) (fun _ h => by cases h),
      grounded_single_nonnormative attr ⟨.keeper account, (k, e100)⟩ (fun _ h => by cases h),
      ?_, ?_, ?_⟩
    · intro m k' e' ⟨sa', ⟨⟨hmem, _, _⟩, _⟩, _, hcase⟩ _
      simp only [v, List.mem_singleton] at hmem
      subst hmem
      rcases hcase with ⟨_, heq⟩ | ⟨_, _, heq, _⟩ | ⟨acc, ke, heq, hocc⟩
      · cases heq
      · cases heq
      · injection heq with hacc hk' hke
        subst hacc; subst hk'; subst hke
        cases hocc
        exact (mem_history_apply History.empty ⟨.keeper account, (k, e100)⟩
          (.keeper account) (k, e100)).mpr (Or.inr rfl)
    · intro acc t p a b u act val ⟨sa', k', ⟨⟨hmem, _, _⟩, _⟩, _, ha, ht⟩ _
      simp only [v, List.mem_singleton] at hmem
      subst hmem
      injection ha with hacc hk' he
      subst hacc; subst hk'; subst ht
      dsimp only [e100] at he
      injection he with hp ha' hb hval hu hact
      subst hp; subst ha'; subst hb; subst hval; subst hu; subst hact
      refine ⟨⟨k, rfl, (mem_history_apply History.empty ⟨.keeper account, (k, e100)⟩
        (.keeper account) (k, e100)).mpr (Or.inr rfl)⟩, ?_⟩
      intro k'' val' _ hmem'
      rcases (mem_history_apply History.empty ⟨.keeper account, (k, e100)⟩
        (.keeper account) _).mp hmem' with hempty | heq
      · exact absurd hempty (Finset.notMem_empty _)
      · have hpair := eq_of_heq (Sigma.mk.inj heq).2
        have hke : KeeperEntry.attestation proj asset basis val' unit none = e100 :=
          congrArg Prod.snd hpair
        dsimp only [e100] at hke
        injection hke
    · intro sa' cov ⟨⟨hmem, _, _⟩, _⟩ ha
      simp only [v, List.mem_singleton] at hmem
      subst hmem
      cases ha
  refine ⟨hc100, ?_, ?_, hAll⟩
  · intro hcEmpty
    obtain ⟨⟨k', _, hmem⟩, _⟩ := hAll History.empty hcEmpty
    exact Finset.notMem_empty _ hmem
  · intro hc50
    obtain ⟨_, huniq⟩ := hAll h50 hc50
    have hmem50 : (k, e50) ∈ h50 (.keeper account) :=
      (mem_history_apply History.empty ⟨.keeper account, (k, e50)⟩ (.keeper account) (k, e50)).mpr
        (Or.inr rfl)
    have hEq : (50 : ℚ) = 100 := huniq k 50 rfl hmem50
    norm_num at hEq

/-- **Projection-scoped coverage leaves unrelated projections open.** Whole-range coverage on the
`"trades"` projection of a venue listing (with an authenticated checkpoint cut and an opened stream
on the tape prefix) leaves unobserved `VenueEntry.fill` entries on the same listing compatible,
never falsely closing fills from trade-feed coverage. -/
theorem projection_coverage_leaves_other_projection_open
    (attr : WriterAttribution) (listing : Name .agreement)
    (k : EntryKey) (fillEntry : VenueEntry)
    (hIsFill : match fillEntry with | .fill .. => true | _ => false) :
    let m := Mechanism.venue listing
    let tradesOnly : ProjectionSpec m :=
      ⟨"trades", fun e => match e with | .trade .. => true | _ => false⟩
    let openedRec : Record :=
      ⟨0, ⟨0, 0⟩, .opened ⟨⟨0⟩, "venue", "trades", .unstated⟩⟩
    let ck : Cut := ⟨1, Digest.zero⟩
    let cov : CoverageStatement :=
      ⟨m, tradesOnly, fun _ => true, TimeWindow.all,
        .perSubscriptionSeq ["sid"] ["seq"],
        .contiguousSequence ⟨0⟩ 1 10 10 0 0 ck⟩
    let sa : StampedAssertion :=
      ⟨.coverage cov, 0, attr.writerOf m, ⟨"r", "trades-cov"⟩, .recordObs, 1, []⟩
    let v : View := ⟨ck, [openedRec], witnessPrefixCut ck, attr, [sa]⟩
    let hWithFill := History.apply History.empty ⟨m, (k, fillEntry)⟩
    cov.checkpoint.licensesWhole cov.protocol v ∧
    Compatible v hWithFill := by
  intro m tradesOnly openedRec ck cov sa v hWithFill
  have hAuth : v.authenticatedCut ck := by
    refine ⟨?_, ?_, le_refl _, ?_⟩
    · simp [v, witnessPrefixCut]
    · simp [v, witnessPrefixCut, ck]
    · simp [v, witnessPrefixCut, ck]
  have hOpened : v.streamOpenedBefore ⟨0⟩ ck.next :=
    ⟨openedRec, by simp [v], by show (0 : Nat) < 1; decide,
      ⟨⟨⟨0⟩, "venue", "trades", .unstated⟩, rfl, rfl⟩⟩
  refine ⟨⟨by decide, by decide, rfl, rfl, hAuth, hOpened⟩, ?_⟩
  refine ⟨lawful_single_nonnormative ⟨m, (k, fillEntry)⟩
    (fun _ h => by cases h) (fun _ h => by cases h),
    grounded_single_nonnormative attr ⟨m, (k, fillEntry)⟩ (fun _ h => by cases h),
    ?_, ?_, ?_⟩
  · intro _ _ _ ⟨sa', ⟨⟨hmem, _, _⟩, _⟩, _, hcase⟩ _
    simp only [v, List.mem_singleton] at hmem
    subst hmem
    rcases hcase with ⟨_, heq⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩ <;> cases heq
  · intro _ _ _ _ _ _ _ _ ⟨sa', _, ⟨⟨hmem, _, _⟩, _⟩, _, ha, _⟩ _
    simp only [v, List.mem_singleton] at hmem
    subst hmem
    cases ha
  · intro sa' cov' ⟨⟨hmem, _, _⟩, _⟩ ha _ _ _ _ k' e' hmem' _ hproj
    simp only [v, List.mem_singleton] at hmem
    subst hmem
    cases ha
    rcases (mem_history_apply History.empty ⟨m, (k, fillEntry)⟩ m (k', e')).mp hmem' with hempty | heq
    · exact absurd hempty (Finset.notMem_empty _)
    · have hpair := eq_of_heq (Sigma.mk.inj heq).2
      have he : e' = fillEntry := congrArg Prod.snd hpair
      rw [he] at hproj
      cases fillEntry <;> simp [tradesOnly] at hIsFill hproj

/-- **Sequence breaks forbid whole coverage even when frame count equals span.** A sequenced stream
with `breaks = 1` (e.g. one dropped frame paired with one duplicate frame so `last - first + 1 =
frames`) fails `CheckpointEvidence.licensesWhole`, leaving unobserved entries compatible. -/
theorem sequence_breaks_do_not_license_whole_coverage
    (attr : WriterAttribution) (listing : Name .agreement)
    (k : EntryKey) (e : VenueEntry) :
    let m := Mechanism.venue listing
    let cov : CoverageStatement :=
      ⟨m, ProjectionSpec.all m "all", fun _ => true, TimeWindow.all,
        .perSubscriptionSeq ["sid"] ["seq"],
        .contiguousSequence ⟨1⟩ 1 10 10 1 0 ⟨1, Digest.zero⟩⟩
    let sa : StampedAssertion :=
      ⟨.coverage cov, 0, attr.writerOf m, ⟨"r", "broken-seq"⟩, .recordObs, 1, []⟩
    let v : View := ⟨⟨1, Digest.zero⟩, [], witnessPrefixCut ⟨1, Digest.zero⟩, attr, [sa]⟩
    let hUnseen := History.apply History.empty ⟨m, (k, e)⟩
    ¬ cov.checkpoint.licensesWhole cov.protocol v ∧
    Compatible v hUnseen := by
  intro m cov sa v hUnseen
  have hNotLic : ¬ cov.checkpoint.licensesWhole cov.protocol v := by
    rintro ⟨_, _, hbr, _, _, _⟩
    exact Nat.succ_ne_zero 0 hbr
  refine ⟨hNotLic, ?_⟩
  refine ⟨lawful_single_nonnormative ⟨m, (k, e)⟩
    (fun _ h => by cases h) (fun _ h => by cases h),
    grounded_single_nonnormative attr ⟨m, (k, e)⟩ (fun _ h => by cases h),
    ?_, ?_, ?_⟩
  · intro _ _ _ ⟨sa', ⟨⟨hmem, _, _⟩, _⟩, _, hcase⟩ _
    simp only [v, List.mem_singleton] at hmem
    subst hmem
    rcases hcase with ⟨_, heq⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩ <;> cases heq
  · intro _ _ _ _ _ _ _ _ ⟨sa', _, ⟨⟨hmem, _, _⟩, _⟩, _, ha, _⟩ _
    simp only [v, List.mem_singleton] at hmem
    subst hmem
    cases ha
  · intro sa' cov' ⟨⟨hmem, _, _⟩, _⟩ ha _ hlic
    simp only [v, List.mem_singleton] at hmem
    subst hmem
    cases ha
    exact absurd hlic hNotLic

/-- **Foreign checkpoint digest and absent stream cannot license whole coverage.** Even at the
exact same ordinal (`1`), a checkpoint with a foreign digest (`digest ≠ Digest.zero`) fails
`view.authenticatedCut`, and an absent stream (`StreamId := ⟨999⟩`) fails `view.streamOpenedBefore`,
so neither can close a mechanism log empty. -/
theorem foreign_checkpoint_does_not_license_whole
    (attr : WriterAttribution) (listing : Name .agreement) (digest : Digest)
    (hforeign : digest ≠ Digest.zero) (k : EntryKey) (e : VenueEntry) :
    let m := Mechanism.venue listing
    let foreignCk : Cut := ⟨1, digest⟩
    let openedRec : Record :=
      ⟨0, ⟨0, 0⟩, .opened ⟨⟨0⟩, "venue", "trades", .unstated⟩⟩
    let v : View :=
      ⟨⟨1, Digest.zero⟩, [openedRec], witnessPrefixCut ⟨1, Digest.zero⟩, attr, []⟩
    let covForeignDigest : CoverageStatement :=
      ⟨m, ProjectionSpec.all m "whole", fun _ => true, TimeWindow.all,
        .perSubscriptionSeq ["sid"] ["seq"],
        .contiguousSequence ⟨0⟩ 42 42 1 0 0 foreignCk⟩
    let covAbsentStream : CoverageStatement :=
      ⟨m, ProjectionSpec.all m "whole", fun _ => true, TimeWindow.all,
        .perSubscriptionSeq ["sid"] ["seq"],
        .contiguousSequence ⟨999⟩ 42 42 1 0 0 ⟨1, Digest.zero⟩⟩
    let saForeign : StampedAssertion :=
      ⟨.coverage covForeignDigest, 0, attr.writerOf m, ⟨"r", "foreign"⟩, .recordObs, 1, []⟩
    let vForeign : View :=
      ⟨⟨1, Digest.zero⟩, [openedRec], witnessPrefixCut ⟨1, Digest.zero⟩, attr, [saForeign]⟩
    let hUnseen := History.apply History.empty ⟨m, (k, e)⟩
    ¬ covForeignDigest.checkpoint.licensesWhole covForeignDigest.protocol vForeign ∧
    ¬ covAbsentStream.checkpoint.licensesWhole covAbsentStream.protocol v ∧
    Compatible vForeign hUnseen ∧
    ¬ Established vForeign (fun h => h m) ∅ := by
  intro m foreignCk openedRec v covForeignDigest covAbsentStream saForeign vForeign hUnseen
  have hNoForeign : ¬ covForeignDigest.checkpoint.licensesWhole covForeignDigest.protocol vForeign := by
    rintro ⟨_, _, _, _, ⟨_, _, _, hEq⟩, _⟩
    simp only [vForeign, witnessPrefixCut, foreignCk] at hEq
    have hCut : (⟨1, Digest.zero⟩ : Cut) = ⟨1, digest⟩ := Option.some.inj hEq
    exact hforeign (congrArg Cut.digest hCut).symm
  have hNoAbsent : ¬ covAbsentStream.checkpoint.licensesWhole covAbsentStream.protocol v := by
    rintro ⟨_, _, _, _, _, ⟨r, hr, _, _, _, hsid⟩⟩
    simp only [v, List.mem_singleton] at hr
    subst hr
    have hSeq : (999 : Nat) = 0 := congrArg StreamId.seq hsid
    omega
  have hCompat : Compatible vForeign hUnseen := by
    refine ⟨lawful_single_nonnormative ⟨m, (k, e)⟩ (fun _ h => by cases h) (fun _ h => by cases h),
      grounded_single_nonnormative attr ⟨m, (k, e)⟩ (fun _ h => by cases h),
      ?_, ?_, ?_⟩
    · intro _ _ _ ⟨sa', ⟨⟨hmem, _, _⟩, _⟩, _, hcase⟩ _
      simp only [vForeign, List.mem_singleton] at hmem
      subst hmem
      rcases hcase with ⟨_, heq⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩ <;> cases heq
    · intro _ _ _ _ _ _ _ _ ⟨sa', _, ⟨⟨hmem, _, _⟩, _⟩, _, ha, _⟩ _
      simp only [vForeign, List.mem_singleton] at hmem
      subst hmem
      cases ha
    · intro sa' cov' ⟨⟨hmem, _, _⟩, _⟩ ha _ hlic
      simp only [vForeign, List.mem_singleton] at hmem
      subst hmem
      cases ha
      exact absurd hlic hNoForeign
  refine ⟨hNoForeign, hNoAbsent, hCompat, ?_⟩
  intro ⟨_, hall⟩
  have hEmpty : hUnseen m = ∅ := hall hUnseen hCompat
  have hMem : (k, e) ∈ hUnseen m :=
    (mem_history_apply History.empty ⟨m, (k, e)⟩ m (k, e)).mpr (Or.inr rfl)
  rw [hEmpty] at hMem
  exact Finset.notMem_empty _ hMem

/-- **Whole-bucket containment rejects coarse buckets straddling either boundary.** A precision
bucket `[9, 11)` overlaps `[10, ∞)` under `contains`, but fails `certainlyContains` because it
starts before `10`; similarly `[10, 12)` fails `certainlyContains` on `(-∞, 11)`. -/
theorem window_certainlyContains_rejects_straddling_bucket :
    let clock : Name .clock := ⟨⟨"clock", "utc"⟩⟩
    let lower : Instant .utc := ⟨clock, 10, ⟨1, by decide⟩⟩
    let coarseLo : Instant .utc := ⟨clock, 9, ⟨2, by decide⟩⟩
    let coarseHi : Instant .utc := ⟨clock, 10, ⟨2, by decide⟩⟩
    (TimeWindow.mk (some lower) none).contains (some coarseLo) ∧
    ¬ (TimeWindow.mk (some lower) none).certainlyContains (some coarseLo) ∧
    ¬ (TimeWindow.mk none (some lower)).certainlyContains (some coarseHi) := by
  intro clock lower coarseLo coarseHi
  refine ⟨⟨⟨coarseLo, rfl, by change (10 : Int) < 9 + 2; decide⟩, trivial⟩, ?_, ?_⟩
  · rintro ⟨⟨inst, hEq, hStart⟩, _⟩
    injection hEq with hInst
    subst hInst
    change (10 : Int) ≤ 9 at hStart
    omega
  · rintro ⟨_, ⟨inst, hEq, hEnd⟩⟩
    injection hEq with hInst
    subst hInst
    change (10 : Int) + 2 ≤ 10 + 1 at hEnd
    omega

/-- **Query-local hypotheses never enter global `Compatible` histories.** A `.queryHyp` assertion
fails `View.publicUsable`, so `assertsConstitutive` is false, `History.empty` remains compatible,
and the hypothetical entry is never established globally. -/
theorem query_hypothesis_excluded_from_compatible
    (attr : WriterAttribution) (m : Mechanism) (k : EntryKey) (e : MechanismEntry m) :
    let sa : StampedAssertion :=
      ⟨.occurrence ⟨m, (k, e)⟩ none, 0, attr.writerOf m, ⟨"r", "hyp"⟩, .queryHyp, 1, []⟩
    let v : View := ⟨⟨1, Digest.zero⟩, [], witnessPrefixCut ⟨1, Digest.zero⟩, attr, [sa]⟩
    ¬ v.assertsConstitutive m k e ∧
    Compatible v History.empty ∧
    ¬ Established v (fun h => hasEntry h m k e) true := by
  intro sa v
  have hNoPub : ∀ sa', ¬ v.publicUsable sa' := by
    rintro sa' ⟨⟨hmem, _, _⟩, hne⟩
    simp only [v, List.mem_singleton] at hmem
    subst hmem
    exact hne rfl
  have hNoAssert : ¬ v.assertsConstitutive m k e := by
    rintro ⟨sa', hpub, _, _⟩
    exact hNoPub sa' hpub
  have hCompatEmpty : Compatible v History.empty := by
    refine ⟨lawful_empty, grounded_empty attr, ?_, ?_, ?_⟩
    · intro _ _ _ ⟨sa', hpub, _, _⟩ _; exact (hNoPub sa' hpub).elim
    · intro _ _ _ _ _ _ _ _ ⟨sa', _, hpub, _, _, _⟩ _; exact (hNoPub sa' hpub).elim
    · intro sa' _ hpub; exact (hNoPub sa' hpub).elim
  refine ⟨hNoAssert, hCompatEmpty, ?_⟩
  intro ⟨_, hall⟩
  have h1 := hall History.empty hCompatEmpty
  exact Finset.notMem_empty _ (mem_of_hasEntry h1)

/-- **Distinct keeper keys preserve competing admissible states and resolve by `RevisionRule`.**
When a keeper issues two attestations at the same `atUtc` under distinct keys `k₁` (`seq = some 1`,
value `100`) and `k₂` (`seq = some 2`, value `50`), `hasStateConflict` keeps `Γ` inhabited (both
log entries preserved in `hBoth.admissibleAccountState`), while `.latestBySequence` resolves
uniquely to `50`. -/
theorem distinct_keeper_keys_preserve_competing_resolutions
    (attr : WriterAttribution) (account : Name .agreement) (asset : Name .asset)
    (unit : UnitSpec) (atUtc : Option (Instant .utc)) :
    let proj : Name .quantity := ⟨⟨"keeper", "available_funds"⟩⟩
    let basis : Name .quantity := ⟨⟨"keeper", "cash"⟩⟩
    let k₁ : EntryKey := ⟨⟨"keeper", "b1"⟩, atUtc, some 1⟩
    let k₂ : EntryKey := ⟨⟨"keeper", "b2"⟩, atUtc, some 2⟩
    let e₁ : KeeperEntry := .attestation proj asset basis 100 unit none
    let e₂ : KeeperEntry := .attestation proj asset basis 50 unit none
    let w := attr.writerOf (.keeper account)
    let sa₁ : StampedAssertion := ⟨.stateAttestation account k₁ e₁, 0, w, ⟨"r", "b1"⟩, .recordObs, 1, []⟩
    let sa₂ : StampedAssertion := ⟨.stateAttestation account k₂ e₂, 1, w, ⟨"r", "b2"⟩, .recordObs, 2, []⟩
    let v : View := ⟨⟨2, Digest.zero⟩, [], witnessPrefixCut ⟨2, Digest.zero⟩, attr, [sa₁, sa₂]⟩
    let hBoth := History.apply (History.apply History.empty ⟨.keeper account, (k₁, e₁)⟩)
      ⟨.keeper account, (k₂, e₂)⟩
    v.hasStateConflict account atUtc proj asset basis unit none ∧
    Compatible v hBoth ∧
    hBoth.admissibleAccountState account atUtc proj asset basis unit none 100 ∧
    hBoth.admissibleAccountState account atUtc proj asset basis unit none 50 ∧
    hBoth.resolvedAccountState account atUtc proj asset basis unit none .latestBySequence 50 ∧
    ¬ hBoth.resolvedAccountState account atUtc proj asset basis unit none .latestBySequence 100 := by
  intro proj basis k₁ k₂ e₁ e₂ w sa₁ sa₂ v hBoth
  have hf : forceOf attr w (.keeper account) = .constitutive :=
    (forceOf_eq_constitutive_iff attr w (.keeper account)).mpr rfl
  have hsa₁ : v.assertsAccountState account atUtc proj asset basis unit none 100 :=
    ⟨sa₁, k₁, ⟨⟨by simp [v], by show (0 : Nat) < 2; decide, by show (1 : Nat) ≤ 2; decide⟩, by intro h; cases h⟩,
      hf, rfl, rfl⟩
  have hsa₂ : v.assertsAccountState account atUtc proj asset basis unit none 50 :=
    ⟨sa₂, k₂, ⟨⟨by simp [v], by show (1 : Nat) < 2; decide, by show (2 : Nat) ≤ 2; decide⟩, by intro h; cases h⟩,
      hf, rfl, rfl⟩
  have hStateConf : v.hasStateConflict account atUtc proj asset basis unit none :=
    ⟨100, 50, hsa₁, hsa₂, by norm_num⟩
  have hkNe : k₁ ≠ k₂ := by
    intro hEq
    have : (some 1 : Option Nat) = some 2 := congrArg EntryKey.seq hEq
    injection this with h12
    omega
  have hMem1 : (k₁, e₁) ∈ hBoth (.keeper account) := by
    have hm1 : (k₁, e₁) ∈ History.apply History.empty ⟨.keeper account, (k₁, e₁)⟩ (.keeper account) :=
      (mem_history_apply History.empty _ (.keeper account) (k₁, e₁)).mpr (Or.inr rfl)
    exact (mem_history_apply _ _ (.keeper account) (k₁, e₁)).mpr (Or.inl hm1)
  have hMem2 : (k₂, e₂) ∈ hBoth (.keeper account) :=
    (mem_history_apply _ _ (.keeper account) (k₂, e₂)).mpr (Or.inr rfl)
  have hUnwrap : ∀ {m : Mechanism} {k' : EntryKey} {ex : MechanismEntry m},
      (k', ex) ∈ hBoth m →
      (⟨m, (k', ex)⟩ : WorldOccurrence) = ⟨.keeper account, (k₁, e₁)⟩ ∨
      (⟨m, (k', ex)⟩ : WorldOccurrence) = ⟨.keeper account, (k₂, e₂)⟩ := by
    intro m k' ex hmem
    rcases (mem_history_apply _ _ m (k', ex)).mp hmem with hprev | h2
    · rcases (mem_history_apply History.empty _ m (k', ex)).mp hprev with hemp | h1
      · exact absurd hemp (Finset.notMem_empty _)
      · exact Or.inl h1
    · exact Or.inr h2
  have hLaw : LawfulHistory hBoth := by
    refine ⟨written_happen (written_happen written_empty _) _, ?_, ?_, ?_⟩
    · intro m k' ex₁ ex₂ h1 h2
      rcases hUnwrap h1 with h1a | h1b <;> rcases hUnwrap h2 with h2a | h2b
      · have heq := h1a.trans h2a.symm; cases heq; rfl
      · have hm : m = .keeper account := congrArg Sigma.fst h1a
        subst hm
        have hk1 : k' = k₁ := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h1a).2)
        have hk2 : k' = k₂ := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h2b).2)
        exact absurd (hk1.symm.trans hk2) hkNe
      · have hm : m = .keeper account := congrArg Sigma.fst h1b
        subst hm
        have hk1 : k' = k₂ := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h1b).2)
        have hk2 : k' = k₁ := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h2a).2)
        exact absurd (hk2.symm.trans hk1) hkNe
      · have heq := h1b.trans h2b.symm; cases heq; rfl
    · intro ag
      have he1 : hBoth (.parties ag) =
          History.apply History.empty ⟨.keeper account, (k₁, e₁)⟩ (.parties ag) :=
        history_apply_other _ _ (.parties ag) (by intro h; cases h)
      have he2 : History.apply History.empty ⟨.keeper account, (k₁, e₁)⟩ (.parties ag) = ∅ :=
        history_apply_other History.empty _ (.parties ag) (by intro h; cases h)
      have hempty : hBoth (.parties ag) = ∅ := he1.trans he2
      refine ⟨?_, ?_, ?_⟩
      · intro _ _ _ _ _ _ h _; rw [hempty] at h; exact absurd h (Finset.notMem_empty _)
      · intro _ _ _ _ h; rw [hempty] at h; exact absurd h (Finset.notMem_empty _)
      · intro _ _ h; rw [hempty] at h; exact absurd h (Finset.notMem_empty _)
    · intro s _ _ _ h
      have he1 : hBoth (.issuer s) =
          History.apply History.empty ⟨.keeper account, (k₁, e₁)⟩ (.issuer s) :=
        history_apply_other _ _ (.issuer s) (by intro h; cases h)
      have he2 : History.apply History.empty ⟨.keeper account, (k₁, e₁)⟩ (.issuer s) = ∅ :=
        history_apply_other History.empty _ (.issuer s) (by intro h; cases h)
      rw [he1.trans he2] at h; exact absurd h (Finset.notMem_empty _)
  have hCompat : Compatible v hBoth := by
    refine ⟨hLaw,
      grounded_double_nonnormative attr _ _ (fun _ h => by cases h) (fun _ h => by cases h),
      ?_, ?_, ?_⟩
    · intro m k' e' ⟨sa', ⟨⟨hmem, _, _⟩, _⟩, _, hcase⟩ _
      simp only [v, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · rcases hcase with ⟨_, heq⟩ | ⟨_, _, heq, _⟩ | ⟨acc, ke, heq, hocc⟩
        · cases heq
        · cases heq
        · injection heq with hacc hk' hke
          subst hacc; subst hk'; subst hke
          cases hocc
          exact hMem1
      · rcases hcase with ⟨_, heq⟩ | ⟨_, _, heq, _⟩ | ⟨acc, ke, heq, hocc⟩
        · cases heq
        · cases heq
        · injection heq with hacc hk' hke
          subst hacc; subst hk'; subst hke
          cases hocc
          exact hMem2
    · intro acc t p a b u act val ⟨sa', k', ⟨⟨hmem, _, _⟩, _⟩, _, ha, ht⟩ hnc
      simp only [v, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · injection ha with hacc hk' he
        subst hacc; subst hk'; subst ht
        dsimp only [e₁] at he
        injection he with hp ha' hb _ hu hact
        subst hp; subst ha'; subst hb; subst hu; subst hact
        exact absurd hStateConf hnc
      · injection ha with hacc hk' he
        subst hacc; subst hk'; subst ht
        dsimp only [e₂] at he
        injection he with hp ha' hb _ hu hact
        subst hp; subst ha'; subst hb; subst hu; subst hact
        exact absurd hStateConf hnc
    · intro sa' cov ⟨⟨hmem, _, _⟩, _⟩ ha
      simp only [v, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> cases ha
  have hRes50 :
      hBoth.resolvedAccountState account atUtc proj asset basis unit none .latestBySequence 50 := by
    refine ⟨k₂, 2, rfl, rfl, hMem2, ?_⟩
    intro k' n' val' _ hseq' hmem'
    rcases hUnwrap hmem' with h1 | h2
    · have hpair := eq_of_heq (Sigma.mk.inj h1).2
      have hk : k' = k₁ := congrArg Prod.fst hpair
      subst hk
      change (some 1 : Option Nat) = some n' at hseq'
      injection hseq' with hn1
      subst hn1
      refine ⟨by decide, fun h12 => by omega⟩
    · have hpair := eq_of_heq (Sigma.mk.inj h2).2
      have hk : k' = k₂ := congrArg Prod.fst hpair
      have he : KeeperEntry.attestation proj asset basis val' unit none = e₂ :=
        congrArg Prod.snd hpair
      subst hk
      change (some 2 : Option Nat) = some n' at hseq'
      injection hseq' with hn2
      subst hn2
      refine ⟨le_refl _, fun _ => ?_⟩
      dsimp only [e₂] at he
      injection he
  have hNotRes100 :
      ¬ hBoth.resolvedAccountState account atUtc proj asset basis unit none .latestBySequence 100 := by
    rintro ⟨k', n', _, hseq', hmem', hmax⟩
    rcases hUnwrap hmem' with h1 | h2
    · have hk : k' = k₁ := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h1).2)
      subst hk
      change (some 1 : Option Nat) = some n' at hseq'
      injection hseq' with hn1
      subst hn1
      have hle := (hmax k₂ 2 50 rfl rfl hMem2).1
      omega
    · have he : KeeperEntry.attestation proj asset basis 100 unit none = e₂ :=
        congrArg Prod.snd (eq_of_heq (Sigma.mk.inj h2).2)
      dsimp only [e₂] at he
      injection he with _ _ _ hval _ _
      norm_num at hval
  exact ⟨hStateConf, hCompat, ⟨k₁, rfl, hMem1⟩, ⟨k₂, rfl, hMem2⟩, hRes50, hNotRes100⟩

/-- **Sourced keeper role assignment rejects ungrounded writer attribution.** When `h` uniquely
assigns `realKeeper` to `keeperRoleName` on `.parties account`, any `View` attributing
`.keeper account` to a different party `bogusKeeper ≠ realKeeper` fails `AttributionGrounded`
and is incompatible with `h`. -/
theorem ungrounded_writer_attribution_excluded_by_sourced_role
    (attr : WriterAttribution) (account : Name .agreement)
    (realKeeper : Name .party) (kRole : EntryKey) (t : Instant .utc)
    (hMismatch : attr.writerOf (.keeper account) ≠ realKeeper)
    (v : View) (hvAttr : v.attr = attr) :
    let h := History.apply History.empty
      ⟨.parties account, (kRole, PartiesEntry.roleAssigned keeperRoleName realKeeper t)⟩
    ¬ AttributionGrounded attr h ∧ ¬ Compatible v h := by
  intro h
  have hMem : (kRole, PartiesEntry.roleAssigned keeperRoleName realKeeper t) ∈ h (.parties account) :=
    (mem_history_apply History.empty _ (.parties account) _).mpr (Or.inr rfl)
  have hNotGrounded : ¬ AttributionGrounded attr h := by
    intro hgr
    have hEq := hgr account realKeeper ⟨kRole, t, hMem⟩ (by
      intro k' p' t' hm'
      rcases (mem_history_apply History.empty _ (.parties account) _).mp hm' with hemp | heq
      · exact absurd hemp (Finset.notMem_empty _)
      · have hpair := eq_of_heq (Sigma.mk.inj heq).2
        have hpe : PartiesEntry.roleAssigned keeperRoleName p' t' =
            PartiesEntry.roleAssigned keeperRoleName realKeeper t := congrArg Prod.snd hpair
        injection hpe)
    exact hMismatch hEq
  refine ⟨hNotGrounded, ?_⟩
  intro hc
  exact hNotGrounded (hvAttr ▸ hc.2.1)

end WrongSystemWitnesses

end World
end SemArb
