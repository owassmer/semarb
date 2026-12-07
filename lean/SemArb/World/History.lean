import SemArb.World.Selection
import SemArb.World.Schema

/-!
# History: the mechanisms, what each writes, and the world's logs

A `History` is an instance of `Logs` from `Selection.lean`: one finite set of `(EntryKey, entry)`
pairs for each independent `Mechanism`.

Design conditions held by construction:
- **Writer-scoped keys (`EntryKey`):** insertion order on the desk's tape is never part of a
  history. `happen_idem`, `happen_comm`, `logs_independent`, `logs_are_finest`, and
  `revision_is_local` all instantiate immediately on `History`.
- **Single generator:** what is stated in the world (sources, provisions, protocols, parties,
  assets, clocks, margin groups, agreements, role assignments) enters through the `issuer` and
  `parties` mechanisms, not a separate un-stepped table.
- **No venue-plumbing proxies:** venue fills carry the venue's own account, route, and liquidity
  role (`Name .role`, never `maker : Bool`); refusals are explicit venue entries; rail transfers
  live in the `rail` log so every keeper posting has one cause; determinations keep result labels
  independent of graded payout values.
- **Every way the desk learns is recorded:** read completion, verification outcome (established,
  refuted with witness, or submission rejected), and account tie-out closure live on `reader`.
- **Lawfulness is a predicate on logs, not a filter on what can be stored:** `LawfulHistory` states
  the conditions a lawful world satisfies (`OneEntryToAKey`, `Written`, agreement lifecycle,
  source withdrawal discipline); evidence departing from them is still held and flagged.
-/

namespace SemArb
namespace World

/-! ## 1. Mechanisms and writer-scoped entry keys -/

/-- The independent mechanisms of the world, each writing its own log. -/
inductive Mechanism where
  /-- A publisher reporting values of a quantity. -/
  | publisher (party : Name .party) (quantity : Name .quantity)
  /-- The holder of a power exercising `provision` on `agreement`. -/
  | power (agreement : Name .agreement) (provision : ProvisionId)
  /-- A venue writing order-book, trade, fill, interest, refusal, and listing-term entries for
  `listing`. -/
  | venue (listing : Name .agreement)
  /-- A settlement or transfer rail writing transfer lifecycle steps for `railAgreement`. -/
  | rail (railAgreement : Name .agreement)
  /-- An account keeper writing postings, state attestations, and entitlement statements for
  `account`. -/
  | keeper (account : Name .agreement)
  /-- An issuer publishing or withdrawing versions of `source`. -/
  | issuer (source : Name .source)
  /-- The constituting parties of `agreement` opening it, assigning roles, or ending it. -/
  | parties (agreement : Name .agreement)
  /-- The desk dispatching trade/transfer intents and its own informational/compute work acts. -/
  | desk
  /-- The desk's receipt boundary recording record arrivals and channel coverage statements. -/
  | arrival
  /-- The desk's reading, verification, and reconciliation processes. -/
  | reader
  deriving DecidableEq

/-- The key under which a writer files an entry: its own scoped identifier, plus its stated UTC
instant and sequence number when the writer states them. Arrival order on the desk's tape is
never part of `EntryKey`. -/
structure EntryKey where
  id : ScopedName
  atUtc : Option (Instant .utc)
  seq : Option Nat
  deriving DecidableEq

/-! ## 2. Per-mechanism entry types -/

/-- Side of an order-book level or trade aggressor. -/
inductive Side where
  | buy
  | sell
  deriving DecidableEq, Repr

/-- One price level in a resting order book. -/
structure BookLevel where
  price : ℚ
  qty : ℚ
  deriving DecidableEq

/-- Per-leg delivery recorded on a trade or fill. -/
structure LegDelivery where
  instrument : Name .asset
  signedQty : ℚ
  price : Option ℚ
  deriving DecidableEq

/-- What a publisher writes about a quantity. -/
structure ReportEntry where
  value : ℚ
  unit : UnitSpec
  revises : Option ScopedName
  deriving DecidableEq

/-- Basis on which a `fix` power was exercised. -/
inductive FixBasis where
  | nominal
  | fallback
  | review
  deriving DecidableEq, Repr

/-- What the holder of a power writes when exercising it. -/
inductive ExerciseEntry where
  /-- Fixing a claim's payout. `resultLabel` (e.g., `"yes"`, `"no"`, `"scalar"`) is kept
  independent of graded `value` (e.g., `0` or `1` under a scalar label). `preliminary` is `some`
  only when the source positively states preliminary/final status. -/
  | fix
      (value : ℚ)
      (unit : UnitSpec)
      (basis : FixBasis)
      (preliminary : Option Bool)
      (revises : Option ScopedName)
      (resultLabel : Option String)
  /-- Converting or extinguishing holdings (e.g., complementary-pair offset, option exercise or
  assignment). -/
  | convert
      (account : Name .agreement)
      (units : ℚ)
      (deliveredLegs : List LegDelivery)
      (cashAsset : Name .asset)
      (cashPaid : ℚ)
  /-- Halting (`halted = true`) or resuming (`halted = false`) trading on this agreement. -/
  | halt (halted : Bool)
  /-- Busting a previously matched trade. -/
  | bust (tradeId : ScopedName) (reason : String)
  /-- Liquidating positions in a margin group upon maintenance breach. -/
  | liquidate
      (account : Name .agreement)
      (marginGroup : Name .marginGroup)
      (closedLegs : List LegDelivery)
      (proceedsAsset : Name .asset)
      (proceeds : ℚ)
  /-- Amending parameters or legs of the agreement. -/
  | amend (updatedParams : List (Name .quantity × ParamValue)) (updatedLegs : List Leg)
  /-- Terminating the agreement early. -/
  | terminate (effectiveAt : Instant .utc)
  deriving DecidableEq

/-- What a venue writes for a listing. -/
inductive VenueEntry where
  /-- Complete resting L2 book snapshot under `protocol`. -/
  | bookSnapshot (protocol : Name .protocol) (bids : List BookLevel) (asks : List BookLevel)
  /-- Incremental L2 level update (`newQty = 0` removes the level). -/
  | bookDelta (protocol : Name .protocol) (side : Side) (price : ℚ) (newQty : ℚ)
  /-- Public trade print matched under `protocol`. -/
  | trade
      (protocol : Name .protocol)
      (tradeId : ScopedName)
      (aggressorSide : Side)
      (price : ℚ)
      (qty : ℚ)
      (legs : List LegDelivery)
  /-- Allocation of a trade to an interest and account, with the venue's own liquidity role and
  per-leg delivery. -/
  | fill
      (interest : Name .interest)
      (account : Name .agreement)
      (route : Route)
      (liquidityRole : Name .role)
      (tradeId : ScopedName)
      (price : ℚ)
      (qty : ℚ)
      (deliveredLegs : List LegDelivery)
      (spawnedInterest : Option (Name .interest))
  /-- Lifecycle step of an interest (order, RFQ, quote, acceptance, cancel, expiry), carrying any
  venue-stated deadline and any interest opened under another protocol. -/
  | interestStep
      (interest : Name .interest)
      (protocol : Name .protocol)
      (step : Name .step)
      (account : Option (Name .agreement))
      (fields : List (Name .quantity × ℚ))
      (deadline : Option (Instant .utc))
      (causingAct : Option ScopedName)
      (spawnedInterest : Option (Name .interest))
  /-- Venue refusal of an act dispatched by a participant. -/
  | refusal (causingAct : ScopedName) (code : String) (reason : String)
  /-- Venue publication or update of listing terms, dynamic parameters (such as strike fixed at
  window open), combo legs (from keyed REST catalog reads), and trading state. -/
  | listingTerms
      (params : List (Name .quantity × ParamValue))
      (legs : List Leg)
      (tradingState : Option (Name .state))
  deriving DecidableEq

/-- What a transfer rail writes. -/
structure RailEntry where
  transferKey : ScopedName
  fromAccount : Name .agreement
  toAccount : Name .agreement
  asset : Name .asset
  amount : ℚ
  step : Name .step
  causingAct : Option ScopedName
  deriving DecidableEq

/-- What an account keeper writes. -/
inductive KeeperEntry where
  /-- A balance or encumbrance posting performing `term` on `cause`. -/
  | posting
      (term : ProvisionId)
      (cause : ScopedName)
      (asset : Name .asset)
      (target : PostingTarget)
      (amount : ℚ)
      (resultingBalance : Option ℚ)
  /-- Direct attestation of a named state projection (such as live balance, available funds, or a
  prospective `whatIf` margin transition for `prospectiveAct`), carrying its exact unit. -/
  | attestation
      (projection : Name .quantity)
      (asset : Name .asset)
      (valuationBasis : Name .quantity)
      (value : ℚ)
      (unit : UnitSpec)
      (prospectiveAct : Option ScopedName)
  /-- Keeper statement of an account entitlement (netting mode, fee tier, balance precision,
  margin regime, rate allowance). -/
  | entitlement (value : AccountEntitlement)
  deriving DecidableEq

/-- What a source issuer writes: issuing a version (either bare version issuance from a venue
message or with reader-loaded structured definitions), or withdrawing a version. -/
inductive IssuerEntry where
  | versionIssued
      (version : SourceVersion)
      (effectiveAt : Instant .utc)
  | issued
      (version : SourceVersion)
      (effectiveAt : Instant .utc)
      (provisions : List Provision)
      (protocols : List ProtocolSpec)
      (parties : List PartySpec)
      (assets : List AssetSpec)
      (clocks : List ClockSpec)
      (marginGroups : List MarginGroupSpec)
  | withdrawn (version : SourceVersion) (effectiveAt : Instant .utc)
  deriving DecidableEq

/-- What the constituting parties of an agreement write. -/
inductive PartiesEntry where
  | begun (spec : AgreementSpec) (effectiveAt : Instant .utc)
  | roleAssigned (role : Name .role) (party : Name .party) (effectiveAt : Instant .utc)
  | ended (effectiveAt : Instant .utc)
  deriving DecidableEq

/-- Kinds of own informational, acquisition, computation, or training work the desk undertakes,
each with an explicit cost so it competes under one bankroll objective. -/
inductive DeskWorkKind where
  | fetch
  | inquire
  | acquireSource
  | compute
  | train
  deriving DecidableEq, Repr

/-- What the desk writes when dispatching actions or undertaking its own work, carrying the
authorizing mandate and exact worst-loss charge so usage and cumulative loss are derived purely
from folded instruction entries (`2026-12-07-view-statement.md` §8 & §10.6). -/
inductive DeskEntry where
  | intentDispatched
      (actionKey : ScopedName)
      (route : Route)
      (protocol : Name .protocol)
      (step : Name .step)
      (fields : List (Name .quantity × ℚ))
      (mandate : Name .agreement)
      (worstLossCharge : ℚ)
      (cutDigest : Digest)
  | transferDispatched
      (actionKey : ScopedName)
      (rail : Name .agreement)
      (fromAccount : Name .agreement)
      (toAccount : Name .agreement)
      (asset : Name .asset)
      (amount : ℚ)
      (mandate : Name .agreement)
      (worstLossCharge : ℚ)
      (cutDigest : Digest)
  | workAct
      (actionKey : ScopedName)
      (kind : DeskWorkKind)
      (costAsset : Name .asset)
      (costAmount : ℚ)
      (mandate : Name .agreement)
      (worstLossCharge : ℚ)
      (cutDigest : Digest)
  deriving DecidableEq

/-- What the desk's receipt boundary records. -/
inductive ArrivalEntry where
  | recordArrived (recordSeq : Nat) (recordDigest : Digest) (origin : Name .party) (channel : String)
  | coverageStated
      (origin : Name .party)
      (channel : String)
      (scope : String)
      (checkpoint : String)
      (complete : Bool)
  deriving DecidableEq

/-- The three distinct outcomes the exact checker can return on a proposal:
- `established`: the claim is proved, with its certificate digest;
- `refuted`: the claim is false, with an admissible counterexample witness digest;
- `submissionRejected`: this submission failed to check, establishing nothing about the claim. -/
inductive VerificationOutcome where
  | established (certificateDigest : Digest)
  | refuted (witnessDigest : Digest)
  | submissionRejected (reason : String)
  deriving DecidableEq

/-- What the desk's reading, verification, and reconciliation processes write, including all three
ways the desk learns (SPEC §5). -/
inductive ReaderEntry where
  | rowLoaded (rowId : ScopedName) (passage : Passage) (reader : Name .party)
  | judgmentPublished
      (judgmentId : ScopedName)
      (questionDigest : Digest)
      (answerDigest : Digest)
      (determiningInputs : List Digest)
      (availabilityCut : Digest)
      (sourceClasses : List String)
  | proposalPublished (proposalId : ScopedName) (scopeDigest : Digest) (availabilityCut : Digest)
  /-- Learning occurrence 1: a read completed against exact passages. -/
  | readCompleted
      (readId : ScopedName)
      (questionDigest : Digest)
      (passages : List Passage)
      (availabilityCut : Digest)
  /-- Learning occurrence 2: a proof, counterexample refutation, or submission rejection returned. -/
  | verificationReturned
      (proposalId : ScopedName)
      (outcome : VerificationOutcome)
      (availabilityCut : Digest)
  /-- Learning occurrence 3: an account tie-out closed with its observed residual. -/
  | tieOutClosed
      (account : Name .agreement)
      (fromCut : Digest)
      (toCut : Digest)
      (residual : ℚ)
      (checkedPostings : Nat)
  deriving DecidableEq

/-- The entry type written to each mechanism's log. -/
def MechanismEntry : Mechanism → Type
  | .publisher _ _ => ReportEntry
  | .power _ _ => ExerciseEntry
  | .venue _ => VenueEntry
  | .rail _ => RailEntry
  | .keeper _ => KeeperEntry
  | .issuer _ => IssuerEntry
  | .parties _ => PartiesEntry
  | .desk => DeskEntry
  | .arrival => ArrivalEntry
  | .reader => ReaderEntry

instance instDecidableEqMechanismEntry : ∀ m, DecidableEq (MechanismEntry m)
  | .publisher _ _ => inferInstanceAs (DecidableEq ReportEntry)
  | .power _ _ => inferInstanceAs (DecidableEq ExerciseEntry)
  | .venue _ => inferInstanceAs (DecidableEq VenueEntry)
  | .rail _ => inferInstanceAs (DecidableEq RailEntry)
  | .keeper _ => inferInstanceAs (DecidableEq KeeperEntry)
  | .issuer _ => inferInstanceAs (DecidableEq IssuerEntry)
  | .parties _ => inferInstanceAs (DecidableEq PartiesEntry)
  | .desk => inferInstanceAs (DecidableEq DeskEntry)
  | .arrival => inferInstanceAs (DecidableEq ArrivalEntry)
  | .reader => inferInstanceAs (DecidableEq ReaderEntry)

/-! ## 3. History, occurrences, and lawful-history conditions -/

/-- The world's history: one finite log per independent mechanism. -/
abbrev History := Logs (fun _ : Mechanism => EntryKey) MechanismEntry

/-- One occurrence in the world: one mechanism writing one entry under its writer's key. -/
abbrev WorldOccurrence := Occurrence (fun _ : Mechanism => EntryKey) MechanismEntry

/-- The empty history before any occurrence. -/
def History.empty : History := fun _ => ∅

/-- Appending one occurrence to a history. -/
def History.apply (h : History) (o : WorldOccurrence) : History :=
  happen (K := fun _ : Mechanism => EntryKey) (E := MechanismEntry) h o

/-- A history's logs are the finest cut of the world-system (direct instance of `Selection.lean`). -/
theorem history_logs_are_finest (m : Mechanism) :
    OnlyMovedBy History.apply Sigma.fst m (fun h : History => h m) ∧
    (∀ h h' : History, (∀ j, h j = h' j) → h = h') ∧
    (∀ {X : Type*} (f : History → X),
      OnlyMovedBy History.apply Sigma.fst m f →
      ∃ g : Finset (EntryKey × MechanismEntry m) → X, ∀ h, Written h → g (h m) = f h) :=
  logs_are_finest (K := fun _ : Mechanism => EntryKey) (E := MechanismEntry) m

/-- Two occurrences in either order produce the same history. -/
theorem history_apply_comm (h : History) (o₁ o₂ : WorldOccurrence) :
    History.apply (History.apply h o₁) o₂ = History.apply (History.apply h o₂) o₁ :=
  happen_comm (K := fun _ : Mechanism => EntryKey) (E := MechanismEntry) h o₁ o₂

/-- An occurrence arriving twice leaves the history unchanged. -/
theorem history_apply_idem (h : History) (o : WorldOccurrence) :
    History.apply (History.apply h o) o = History.apply h o :=
  happen_idem (K := fun _ : Mechanism => EntryKey) (E := MechanismEntry) h o

/-- Agreement lifecycle discipline: at most one `begun` per agreement, no `roleAssigned` or
`ended` strictly before `begun`, and no `roleAssigned` strictly after `ended`. -/
def AgreementLifecycleLawful (h : History) : Prop :=
  ∀ a : Name .agreement,
    (∀ k₁ k₂ s₁ s₂ t₁ t₂,
      (k₁, PartiesEntry.begun s₁ t₁) ∈ h (.parties a) →
      (k₂, PartiesEntry.begun s₂ t₂) ∈ h (.parties a) →
      k₁ = k₂ ∧ s₁ = s₂ ∧ t₁ = t₂) ∧
    (∀ k role party tRole,
      (k, PartiesEntry.roleAssigned role party tRole) ∈ h (.parties a) →
      ∃ kB spec tB, (kB, PartiesEntry.begun spec tB) ∈ h (.parties a) ∧
        ¬ Instant.strictlyBefore tRole tB) ∧
    (∀ kE tE,
      (kE, PartiesEntry.ended tE) ∈ h (.parties a) →
      (∃ kB spec tB, (kB, PartiesEntry.begun spec tB) ∈ h (.parties a) ∧
        ¬ Instant.strictlyBefore tE tB) ∧
      (∀ kR role party tR,
        (kR, PartiesEntry.roleAssigned role party tR) ∈ h (.parties a) →
        ¬ Instant.strictlyBefore tE tR))

/-- Source withdrawal discipline: every withdrawn version was issued by that source's issuer, and
not withdrawn strictly before its effective issue instant. -/
def SourceLineageLawful (h : History) : Prop :=
  ∀ s : Name .source, ∀ kW ver tW,
    (kW, IssuerEntry.withdrawn ver tW) ∈ h (.issuer s) →
    ∃ kI tI,
      ((kI, IssuerEntry.versionIssued ver tI) ∈ h (.issuer s) ∨
       ∃ provs prots ps as cs mgs,
        (kI, IssuerEntry.issued ver tI provs prots ps as cs mgs) ∈ h (.issuer s)) ∧
      ¬ Instant.strictlyBefore tW tI

/-- Conditions satisfied by a lawful history. Evidence that departs from them is still retained
in the desk's view, where the departure is a finding. -/
def LawfulHistory (h : History) : Prop :=
  Written h ∧
  OneEntryToAKey h ∧
  AgreementLifecycleLawful h ∧
  SourceLineageLawful h

/-! ## 4. Derived writer attribution -/

/-- Attribution of each mechanism's log to the party whose own statement writes it. For
`publisher`, `desk`, `arrival`, and `reader`, the writer is fixed directly; for `power`, `venue`,
`rail`, `keeper`, `issuer`, and `parties`, it is read from the active terms and issuer records
of the history. -/
structure WriterAttribution where
  deskParty : Name .party
  writerOf : Mechanism → Name .party
  publisher_writer : ∀ p q, writerOf (.publisher p q) = p
  desk_writer : writerOf .desk = deskParty
  arrival_writer : writerOf .arrival = deskParty
  reader_writer : writerOf .reader = deskParty

end World
end SemArb
