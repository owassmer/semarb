import SemArb.World.Amount

/-!
# Schema: what persists, what terms say, and what protocols admit

This module declares the domain vocabulary of the world-system the desk lives in. Nothing here
names a venue, an asset class, or a wire format; each enters as rows of these types.

Design conditions held by construction:
- **Held whole:** every relation that belongs to a thing is a field of its constructor (`Quantum`,
  `ByteSpan`, `TimePrecision`, `Leg`, `Provision`, `ProtocolSpec`, `Conduct`). `Option` appears
  only where the world itself may lack the item (an opening step has no state it leaves; a power
  may have no review path; a rail may have no upper transfer cap).
- **Writer-scoped identity:** every `Name k` carries `(registry, code)`. No identity is parsed
  from a key's prefix.
- **Scale-typed clocks with precision:** `Instant scale` prevents comparing unrelated clocks (such
  as host monotonic time against UTC) and carries the reporting precision so coarse timestamps
  (whole seconds) and fine timestamps (milliseconds, nanoseconds) cannot be falsely ordered.
- **Every Hohfeld relation and conduct is active:** `duty`, `permission`, `power`, and `immunity`
  each govern distinct laws; `halt`, `bust`, `liquidate`, `amend`, and `terminate` act on the
  agreement their provision applies to without storing a second agreement name.
- **Contract meaning is first-class:** `Conduct.fix` carries its trigger, nominal value rule,
  discretion band, and review path, covering ordinary determinations and fallback/emergency
  clauses alike.
-/

namespace SemArb
namespace World

/-! ## 1. Content digests, writer-scoped names, and source passages -/

/-- A 32-byte SHA-256 content digest, matching `rust/tape::Digest`. -/
structure Digest where
  bytes : List UInt8
  len_eq : bytes.length = 32

instance : DecidableEq Digest := fun a b =>
  decidable_of_iff (a.bytes = b.bytes)
    ⟨fun h => by cases a; cases b; cases h; rfl, congrArg Digest.bytes⟩

/-- The all-zero 32-byte digest (used as the empty cut digest). -/
def Digest.zero : Digest :=
  ⟨List.replicate 32 0, List.length_replicate⟩

/-- The kinds of thing named in the ontology. -/
inductive Kind where
  | party
  | source
  | agreement
  | role
  | asset
  | clock
  | protocol
  | state
  | step
  | interest
  | occurrence
  | quantity
  | marginGroup
  | registry
  deriving DecidableEq, Repr

/-- An identifier issued within a named registry. Identity is never derived from prefixes of
`code`. -/
structure ScopedName where
  registry : String
  code : String
  deriving DecidableEq, Repr

/-- A typed name of kind `k`, in its writer's scoped identity. -/
structure Name (k : Kind) where
  id : ScopedName
  deriving DecidableEq, Repr

/-- A specific version of a source, identified by the SHA-256 of its exact bytes. -/
structure SourceVersion where
  source : Name .source
  digest : Digest
  deriving DecidableEq

/-- A half-open byte span `[start, stop)` within a source version. -/
structure ByteSpan where
  start : Nat
  stop : Nat
  valid : start ≤ stop

instance : DecidableEq ByteSpan := fun a b =>
  decidable_of_iff (a.start = b.start ∧ a.stop = b.stop)
    ⟨fun ⟨h1, h2⟩ => by cases a; cases b; cases h1; cases h2; rfl,
     fun h => by cases h; exact ⟨rfl, rfl⟩⟩

/-- An addressable passage of a source version. -/
structure Passage where
  version : SourceVersion
  span : ByteSpan
  deriving DecidableEq

/-- A provision's persistent identity across revisions of its source: the source and the issuer's
own locator (such as `"Rule 5.3(n)(vii)"` or `"Fee Schedule §2"`). -/
structure ProvisionId where
  source : Name .source
  locator : String
  deriving DecidableEq, Repr

/-! ## 2. Clocks, scale-typed instants, and dimensioned units -/

/-- The scale of a clock. Instants on different scales cannot be compared directly; the offset
between a clock and world time is a `Name .quantity` subject to constraints. -/
inductive ClockScale where
  | utc
  | tai
  | monotonic (host : String) (boot : String) (clockName : String)
  deriving DecidableEq, Repr

/-- Positive reporting precision of an instant in nanoseconds (e.g., `1_000_000_000` for whole
seconds, `1_000_000` for milliseconds, `1` for nanoseconds). -/
structure TimePrecision where
  stepNs : Nat
  pos : 0 < stepNs

instance : DecidableEq TimePrecision := fun a b =>
  decidable_of_iff (a.stepNs = b.stepNs)
    ⟨fun h => by cases a; cases b; cases h; rfl, congrArg TimePrecision.stepNs⟩

/-- A clock declared by a source or host. -/
structure ClockSpec where
  clock : Name .clock
  scale : ClockScale
  precision : TimePrecision
  deriving DecidableEq

/-- An instant reported on a clock of scale `scale`, covering the half-open interval
`[ticksNs, ticksNs + precision.stepNs)` at its reporting precision. -/
structure Instant (scale : ClockScale) where
  clock : Name .clock
  ticksNs : Int
  precision : TimePrecision
  deriving DecidableEq

/-- `a` is strictly before `b` on the same scale, accounting for `a`'s reporting precision: even
the latest point in `a`'s precision bucket precedes `b`'s bucket start. -/
def Instant.strictlyBefore {s : ClockScale} (a b : Instant s) : Prop :=
  a.ticksNs + (a.precision.stepNs : Int) ≤ b.ticksNs

/-- `a` is no later than `b` on the same scale, at their reporting precision. -/
def Instant.possiblyBeforeOrAt {s : ClockScale} (a b : Instant s) : Prop :=
  a.ticksNs < b.ticksNs + (b.precision.stepNs : Int)

/-- Every real instant in `x`'s precision bucket `[x.ticksNs, x.ticksNs + x.precision.stepNs)`
lies at or after the lower window boundary `lo.ticksNs` (preventing a coarse bucket starting
before `lo.ticksNs` from being treated as covered by `[lo, ...)`). -/
def Instant.bucketStartsAtOrAfter {s : ClockScale} (lo x : Instant s) : Prop :=
  lo.ticksNs ≤ x.ticksNs

/-- Every real instant in `x`'s precision bucket lies within the upper window boundary
`hi.ticksNs + hi.precision.stepNs` (preventing a coarse bucket extending past `hi` from being
treated as covered by `(..., hi]`). -/
def Instant.bucketEndsAtOrBefore {s : ClockScale} (x hi : Instant s) : Prop :=
  x.ticksNs + (x.precision.stepNs : Int) ≤ hi.ticksNs + (hi.precision.stepNs : Int)

/-- Base physical or financial dimension of a numeric field or quantity (`evidence-statement`
Departure 13: `BaseDimension.contracts` is retired because every listing is an instrument asset
`AssetKind.instrument`, so its quantity is an amount of its own asset). -/
inductive BaseDimension where
  | asset (a : Name .asset)
  | timeNs
  | ratio
  | probability
  | count
  deriving DecidableEq

/-- Unit specification for a numeric quantity: `numerator / denominator` scaled by `scale`. -/
structure UnitSpec where
  numerator : BaseDimension
  denominator : Option BaseDimension
  scale : Quantum
  deriving DecidableEq

/-! ## 3. Parties, assets, legs, agreements, and routes -/

/-- Whether a party is a legal person (answers at law, can exercise discretion and review) or a
deterministic mechanism whose behavior a governing source fixes. -/
inductive PartyKind where
  | legalPerson
  | mechanism (governingSource : Name .source)
  deriving DecidableEq

/-- A party declared in the schema. -/
structure PartySpec where
  party : Name .party
  kind : PartyKind
  deriving DecidableEq

/-- What kind of thing an asset balance counts. -/
inductive AssetKind where
  | currency
  | token (issuer : Name .party)
  /-- A transferable agreement whose opposite holdings offset within one instrument. -/
  | instrument (agreement : Name .agreement)
  deriving DecidableEq

/-- An asset declared in the schema. -/
structure AssetSpec where
  asset : Name .asset
  kind : AssetKind
  unit : UnitSpec
  deriving DecidableEq

/-- One leg of a combination or multi-leg package, with a non-zero signed ratio. -/
structure Leg where
  instrument : Name .asset
  ratio : ℚ
  ratio_ne_zero : ratio ≠ 0

instance : DecidableEq Leg := fun a b =>
  decidable_of_iff (a.instrument = b.instrument ∧ a.ratio = b.ratio)
    ⟨fun ⟨h1, h2⟩ => by cases a; cases b; cases h1; cases h2; rfl,
     fun h => by cases h; exact ⟨rfl, rfl⟩⟩

/-- Typed agreement parameters read by provisions standing over that agreement. -/
inductive ParamValue where
  | scalar (value : ℚ)
  | utcInstant (value : Instant .utc)
  | asset (a : Name .asset)
  | quantity (q : Name .quantity)
  | legs (items : List Leg)
  | inline (source : Name .source) (text : List UInt8)
  deriving DecidableEq

/-- Static specification of an agreement: its constituting source, scalar/typed parameters, and
ordered legs (empty for single-instrument agreements; non-empty for combinations and atomic
packages). -/
structure AgreementSpec where
  agreement : Name .agreement
  constitutingSource : Name .source
  params : List (Name .quantity × ParamValue)
  legs : List Leg
  deriving DecidableEq

/-- A group of instruments that a keeper's margin or collateral rule treats jointly, as stated by
the keeper's source. -/
structure MarginGroupSpec where
  group : Name .marginGroup
  keeper : Name .party
  passage : Passage
  members : List (Name .asset)
  deriving DecidableEq

/-- An ordered path of agreements from an account to a listing and back through clearing. -/
structure Route where
  account : Name .agreement
  agreements : List (Name .agreement)
  listing : Name .agreement
  deriving DecidableEq

/-! ## 4. Hohfeld relations, causes, inputs, protocols, and conducts -/

/-- Hohfeld's four fundamental legal positions. Every constructor is read by a distinct law:
- `duty`: owed conduct (`Cash` dues, conduct & `refrain` rules, maintenance duties);
- `permission`: license to act (`maySend` / `stepAllowed`);
- `power`: ability to change legal relations (`fix`, `convert`, `halt`, `bust`, `liquidate`,
  `amend`, `terminate`, `accept`);
- `immunity`: protection from alteration (settlement finality against `fix`/`bust`, segregation
  against `liquidate`). -/
inductive LegalRelation where
  | duty
  | permission
  | power
  | immunity
  deriving DecidableEq, Repr

/-- A positive duration in nanoseconds. -/
structure PosDuration where
  ns : Nat
  pos : 0 < ns

instance : DecidableEq PosDuration := fun a b =>
  decidable_of_iff (a.ns = b.ns)
    ⟨fun h => by cases a; cases b; cases h; rfl, congrArg PosDuration.ns⟩

/-- What occurrence triggers a payment term. Liquidity role is a role of the venue's source (e.g.,
taker, maker, requester, quoter), never a Boolean flag. -/
inductive Cause where
  | fill (liquidityRole : Name .role)
  | orderStep (protocol : Name .protocol) (step : Name .step)
  | transferStep (step : Name .step)
  | clockPeriod (clock : Name .clock) (period : PosDuration)
  | exercise (provision : ProvisionId)
  deriving DecidableEq

/-- Scope over which a carried state slot accumulates (such as a per-order fee rounding
accumulator or a monthly volume tier). -/
inductive SlotScope where
  | perOrder
  | perOrderPriceLevel
  | perAccountPeriod (clock : Name .clock) (period : PosDuration)
  | perAccountLifetime
  | perMarginGroup (group : Name .marginGroup)
  deriving DecidableEq

/-- A carried numeric slot maintained across occurrences in its scope. -/
structure CarriedSlot where
  slotId : Nat
  scope : SlotScope
  initialValue : ℚ
  deriving DecidableEq

/-- When a term's parameters or account entitlements are resolved: as of the triggering cause, or
fixed as of the opening of the interest or event. -/
inductive ValuationRule where
  | asOfCause
  | asOfInterestOpening
  deriving DecidableEq, Repr

/-- Which report or aggregation over reports of a quantity a rule reads. -/
inductive ReportSelection where
  | firstRelease
  | latestAtCause (clock : Name .clock)
  | windowAverage (clock : Name .clock) (window : PosDuration)
  | latestAtClose (clock : Name .clock)
  deriving DecidableEq

/-- Whether a posting changes free balance or a purpose-scoped encumbrance. -/
inductive PostingTarget where
  | balance
  | encumbrance (purpose : ProvisionId)
  deriving DecidableEq

/-- Cause-level numeric inputs available to an amount expression. Every input is evaluated in the
unit stated by its provision. -/
inductive PayInput where
  | fillPrice
  | fillQty
  | fillNotional
  | fillMultiplier
  | stepField (fieldName : Name .quantity)
  | param (paramName : Name .quantity)
  | slot (slotId : Nat)
  | passOneNet
  | accountBalance (asset : Name .asset)
  | accountEncumbrance (asset : Name .asset) (purpose : ProvisionId)
  | groupExposure (group : Name .marginGroup)
  | determinedValue (provision : ProvisionId)
  | priorDeterminedValue (provision : ProvisionId)
  | reportedValue (quantity : Name .quantity) (selection : ReportSelection)
  | periodDurationNs
  deriving DecidableEq

/-- Per-leg numeric inputs available only inside `Expr.overLegs`. -/
inductive LegInput where
  | legRatio
  | legPrice
  | legQty
  | legDetermined
  deriving DecidableEq, Repr

/-- Amount expression typed over schema inputs and per-leg inputs. -/
abbrev AmountExpr := Expr PayInput LegInput

/-- Whether a field of a protocol step is stated by the sender or derived by the venue from other
stated fields (e.g., contract count derived from cash outlay). -/
inductive FieldOrigin where
  | stated
  | derived
  deriving DecidableEq, Repr

/-- Specification of one field carried by a protocol step. -/
structure FieldSpec where
  name : String
  unit : UnitSpec
  origin : FieldOrigin
  required : Bool
  deriving DecidableEq

/-- Matching priority rule of a protocol. -/
inductive PriorityRule where
  | priceTime
  | proRata
  | rfqSelection
  | auctionClearing
  deriving DecidableEq, Repr

/-- Execution atomicity rule of a protocol. -/
inductive AtomicityRule where
  | perLeg
  | allOrNothingPackage
  | fillOrKill
  | immediateOrCancel
  deriving DecidableEq, Repr

/-- How a protocol state's exit deadline is determined. -/
inductive DeadlineRule where
  | none
  | venueStated
  | fixedDuration (duration : PosDuration)
  deriving DecidableEq

/-- One lifecycle state of a protocol, with its terminal flag and exit deadline rule. -/
structure ProtocolState where
  state : Name .state
  terminal : Bool
  deadline : DeadlineRule
  deriving DecidableEq

/-- What a step asks of its origin. `informs`: information alone, which binds the desk to nothing
at the origin and moves no cash there, whatever the origin keeps to answer it (an HTTP request by
a safe method, RFC 9110 §9.2.1; a subscription's commands, whose subscription lasts as long as its
stream). `acts`: a change of state at the origin (an order placed or cancelled, a transfer). -/
inductive StepEffect where
  | informs
  | acts
  deriving DecidableEq, Repr

/-- One transition step of a protocol. `fromState = none` denotes an opening step; `spawns` names
an interest opened under another protocol when this step executes (such as an RFQ acceptance
opening a venue-created order); `effect` is what the step asks of its origin. -/
structure ProtocolStep where
  step : Name .step
  fromState : Option (Name .state)
  toState : Name .state
  senderRole : Name .role
  fields : List FieldSpec
  validity : AmountExpr
  spawns : Option (Name .protocol × Name .step)
  effect : StepEffect
  deriving DecidableEq

/-- Full specification of a protocol, fixed by a source passage: the lifecycle of one kind of
interest at an origin (an order, an RFQ, a subscription), named by the origin and the interest's
kind; or an origin's request and reply, one per origin, for the requests that open no interest,
whose one state, answered, is terminal. A protocol is not a document: one origin may state one
protocol's steps across many. -/
structure ProtocolSpec where
  protocol : Name .protocol
  passage : Passage
  states : List ProtocolState
  steps : List ProtocolStep
  priority : PriorityRule
  atomicity : AtomicityRule
  deriving DecidableEq

/-- What a `trade` conduct admits trading: a single asset or an ordered multi-leg package. -/
inductive TradeSubject where
  | single (asset : Name .asset)
  | package (legs : List Leg)
  deriving DecidableEq

/-- Which sides a listing admits under its rules (e.g., buyers-only venues admit `buyOnly`). -/
inductive AdmissibleSides where
  | buyOnly
  | sellOnly
  | both
  deriving DecidableEq, Repr

/-- Netting mode of an account or subaccount under its keeper's statement. -/
inductive NettingMode where
  | gross
  | eventNetting
  | subaccountNetting
  deriving DecidableEq, Repr

/-- Account-level entitlements established as terms of the account agreement from the keeper's own
statement of them. -/
inductive AccountEntitlement where
  | netting (mode : NettingMode) (fixedAt : ValuationRule)
  | feeTier (tier : String)
  | balancePrecision (asset : Name .asset) (quantum : Quantum)
  | marginRegime (regime : String)
  | rateAllowance (window : PosDuration) (maxRequests : Nat)
  deriving DecidableEq

/-- Condition under which a `refrain` duty applies. A purposive condition governs what the act's
decision may depend on, including through stored and learned state, and requires the factoring
proof over permitted projections. -/
inductive RefrainCondition where
  | unconditional
  | whileState (state : Name .state)
  | purposiveIndependentOf (coveredSourceClasses : List String) (releaseCondition : String)
  deriving DecidableEq

/-- What triggers a `fix` power: ordinary expiration/barrier determination, or a fallback clause
(source error, outcome review, or emergency action). -/
inductive FixTrigger where
  | scheduledExpiration (clock : Name .clock)
  | barrierOrEarlyEvent (quantity : Name .quantity)
  | sourceErrorOrDisruption (quantity : Name .quantity)
  | outcomeReview (targetProvision : ProvisionId)
  | emergencyAction
  deriving DecidableEq

/-- The conduct governed by a legal term. Every constructor is read by a law; powers that act on
their own agreement (`halt`, `bust`, `amend`, `terminate`) do not store a second agreement name. -/
inductive Conduct where
  /-- Payment or encumbrance triggered by `cause`, evaluated at `valuation` in pass `pass` (0 for
  primary flows, 1 for post-net rounding adjustments), with carried slots. -/
  | pay
      (cause : Cause)
      (asset : Name .asset)
      (target : PostingTarget)
      (amount : AmountExpr)
      (slots : List CarriedSlot)
      (valuation : ValuationRule)
      (pass : Nat)
  /-- Keeping balances in `asset` on an account. -/
  | keep (asset : Name .asset)
  /-- Trading an asset or multi-leg package under a protocol with explicit price and quantity units
  (fixing what `tick`, `qtyIncrement`, and `minQty` are measured in — `evidence-statement`
  Departure 13), tick, increment, minimum, and admissible sides. -/
  | trade
      (subject : TradeSubject)
      (protocol : Name .protocol)
      (priceUnit : UnitSpec)
      (quantityUnit : UnitSpec)
      (tick : Quantum)
      (qtyIncrement : Quantum)
      (minQty : Quantum)
      (admissibleSides : AdmissibleSides)
  /-- Keeper's pre-trade admission rule on a protocol step and margin group; admitted when
  `shortfall ≤ 0`. -/
  | accept
      (protocol : Name .protocol)
      (step : Name .step)
      (marginGroup : Name .marginGroup)
      (shortfall : AmountExpr)
  /-- Keeper's ongoing maintenance requirement over a margin group. -/
  | hold (marginGroup : Name .marginGroup) (requirement : AmountExpr)
  /-- Moving or converting an asset across a rail. -/
  | move (asset : Name .asset) (targetAsset : Name .asset)
      (minAmount : Quantum) (maxAmount : Option Quantum)
  /-- A duty to refrain from covered acts under `condition`, subject to express permissions. -/
  | refrain
      (coveredActs : List (Name .protocol × Name .step))
      (expressPermissions : List ProvisionId)
      (condition : RefrainCondition)
  /-- An account entitlement stated by the keeper on its account agreement. -/
  | entitle (entitlement : AccountEntitlement)
  /-- Publishing a report of a quantity in a declared unit on a clock. -/
  | report (quantity : Name .quantity) (unit : UnitSpec) (clock : Name .clock)
  /-- Fixing a claim's payout value under `trigger`, with nominal `valueRule`, admissible
  discretion band `[discretionLo, discretionHi]`, and optional `reviewPath`. -/
  | fix
      (trigger : FixTrigger)
      (valueRule : AmountExpr)
      (discretionLo : AmountExpr)
      (discretionHi : AmountExpr)
      (reviewPath : Option ProvisionId)
  /-- Converting or extinguishing holdings (e.g., complementary-pair offset, option exercise or
  assignment). -/
  | convert
      (inputs : List Leg)
      (outputs : List Leg)
      (cashPerUnit : AmountExpr)
      (cashAsset : Name .asset)
  /-- Halting or resuming trading on this agreement. -/
  | halt
  /-- Busting a matched trade on this agreement, optionally within a stated review window. -/
  | bust (windowNs : Option Nat)
  /-- Liquidating positions in a margin group upon maintenance breach. -/
  | liquidate (marginGroup : Name .marginGroup)
  /-- Amending parameters or provisions of this agreement. -/
  | amend
  /-- Terminating this agreement early. -/
  | terminate
  deriving DecidableEq

/-- The legal content of a provision: Hohfeld relation, bound role, holder role, and conduct. -/
structure Content where
  relation : LegalRelation
  boundRole : Name .role
  holderRole : Name .role
  conduct : Conduct
  deriving DecidableEq

/-- A versioned provision stated at an exact passage of a source version. -/
structure Provision where
  id : ProvisionId
  passage : Passage
  content : Content
  deriving DecidableEq

/-- A term: a provision applied to an agreement under its constituting source. -/
structure Term where
  agreement : Name .agreement
  provision : Provision
  deriving DecidableEq

end World
end SemArb
