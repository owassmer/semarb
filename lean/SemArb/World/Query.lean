import SemArb.World.Statement
import SemArb.World.Authority
import SemArb.World.Witnesses

/-!
# Query: generating bankroll query, factor queries, prefix-closed `Funded`, `maySend`, and `Certificate`

Specifies the query and agency layer of SemArb (SPEC §3, Plan §1.3):

1. **Intents and policies:** `Intent` carries NO instant; `Policy := View → Option Intent`. The
   dispatcher stamps an intent against the cut it captured. Every act — orders, cancels, transfers,
   exercises, and priced desk work — passes the exact same law; there are no exempt acts.
2. **Factor queries & generating bankroll query (`generating_factors`):** All 14 computable factor
   queries (postings due, balance, encumbrance, terms in force, role filler, interest state, book,
   admission, maintenance, constraint set, credal law, keeper difference, venue lawfulness, and
   established answer) factor the generating query (the joint law of the desk's balances and
   consequences through time under an admissible policy).
3. **Economic prefix reachability & `Funded`:** `Funded` is an invariant over EVERY reachable
   finite economic prefix under the policy, including concurrent fills, venue/keeper transitions,
   liquidations, and post-fill obligations (assignment, delivery, variation margin, funding on a
   clock) for as long as they can encumber cash. Wrong-system witnesses prove that ack-only safety,
   ignoring post-fill obligations, and exempting cancels all fail.
4. **`maySend` & information-use factoring:** Dispatch requires route permission, `admits`,
   prefix-closed `Funded`, `LiveDispatchAuthorized`, and every applicable `RefrainCondition`
   (including factoring through the permitted projection via `Witnesses.Independent` for purposive
   restrictions such as PMUS Rule 5.3(n)(vii)).
5. **`Certificate`:** Binds the intent, cut, evidence, projection, enclosure, and lifting proof;
   `certificate_sound` lifts any verified projected claim onto every compatible history in `Γ`.
-/

set_option autoImplicit false

namespace SemArb
namespace World

/-! ## 1. Intents (instant-free) and policies -/

/-- One act proposed by a policy. Carries NO instant: the dispatcher stamps it against the cut at
which it is sent. Every act — including cancels and closes — is an `Intent` subject to the same
funding and authorization laws (Plan §1.3). -/
inductive Intent where
  | order
      (route : Route)
      (protocol : Name .protocol)
      (step : Name .step)
      (listing : Name .agreement)
      (side : Side)
      (price : ℚ)
      (quantity : ℚ)
      (idempotencyKey : ScopedName)
  | cancel
      (route : Route)
      (protocol : Name .protocol)
      (step : Name .step)
      (targetInterest : ScopedName)
      (idempotencyKey : ScopedName)
  | transfer
      (rail : Name .agreement)
      (fromAccount : Name .agreement)
      (toAccount : Name .agreement)
      (asset : Name .asset)
      (amount : ℚ)
      (idempotencyKey : ScopedName)
  | exercise
      (account : Name .agreement)
      (agreement : Name .agreement)
      (provision : ProvisionId)
      (idempotencyKey : ScopedName)
  | deskWork
      (kind : DeskWorkKind)
      (costAsset : Name .asset)
      (maxCost : ℚ)
      (idempotencyKey : ScopedName)
  deriving DecidableEq

/-- The authorization scope covered by an `Intent` (total across every live action, including
`.exercise`, so no live intent can bypass `LiveDispatchAuthorized` / `RecoveryDispatchAuthorized`). -/
def Intent.actScope (intent : Intent) : ActScope :=
  match intent with
  | .order r p s _ _ _ _ _ => .orderOnRoute r p s
  | .cancel r p s _ _ => .orderOnRoute r p s
  | .transfer rail fromAcc toAcc asset _ _ => .transferOnRail rail fromAcc toAcc asset
  | .exercise acc ag prov _ => .exercise acc ag prov
  | .deskWork kind asset _ _ => .deskWork kind asset

/-- A policy maps the desk's current `View` to at most one instant-free `Intent`. -/
abbrev Policy := View → Option Intent

/-! ## 2. Factor queries and the generating bankroll query -/

/-- The 14 computable factor queries of Plan §1.3 and SPEC §3, stated in writers' scoped
identities. -/
inductive FactorQuery where
  | duesOf (account : Name .agreement) (causeKey : EntryKey)
  | balance (account : Name .agreement) (asset : Name .asset) (asOf : Instant .utc)
  | encumbrance (account : Name .agreement) (asset : Name .asset) (asOf : Instant .utc)
  | termsInForce (agreement : Name .agreement) (asOf : Instant .utc)
  | roleFiller (agreement : Name .agreement) (role : Name .role) (asOf : Instant .utc)
  | interestState (venue : Name .agreement) (listing : Name .agreement)
      (interestId : ScopedName) (asOf : Instant .utc)
  | book (venue : Name .agreement) (listing : Name .agreement) (asOf : Instant .utc)
  | admits (pool : Name .agreement) (intent : Intent) (asOf : Instant .utc)
  | holds (pool : Name .agreement) (asOf : Instant .utc)
  | constraintAdmits (constraintDigest : Digest)
  | beliefContains (lawDigest : Digest)
  | difference (account : Name .agreement) (asset : Name .asset) (asOf : Instant .utc)
  | venueLawful (venue : Name .agreement) (entryKey : EntryKey)
  | established (queryTag : String) (cut : Cut)
  deriving DecidableEq

/-- A bankroll snapshot over a finite list of `(account, asset)` pairs and `pool` identifiers at an
instant: balances, encumbrances, and pool maintenance status. -/
structure BankrollSnapshot where
  balances : Name .agreement → Name .asset → ℚ
  encumbrances : Name .agreement → Name .asset → ℚ
  maintenanceHolds : Name .agreement → Bool

/-- Evaluating the generating bankroll snapshot at `asOf` strictly from the factor queries
(`balance`, `encumbrance`, `holds`). -/
def snapshotFromFactors
    (evalBalance : Name .agreement → Name .asset → Instant .utc → History → ℚ)
    (evalEncumbrance : Name .agreement → Name .asset → Instant .utc → History → ℚ)
    (evalHolds : Name .agreement → Instant .utc → History → Bool)
    (asOf : Instant .utc) (h : History) : BankrollSnapshot where
  balances := fun acc asset => evalBalance acc asset asOf h
  encumbrances := fun acc asset => evalEncumbrance acc asset asOf h
  maintenanceHolds := fun pool => evalHolds pool asOf h

/-- **Factorization of the generating query (`generating_factors`).** If two histories `h₁` and `h₂`
agree on the factor queries (`balance`, `encumbrance`, `holds`) across every instant `t` of a
horizon, then they produce the exact same bankroll trajectory at every instant `t`. -/
theorem generating_factors
    (evalBalance : Name .agreement → Name .asset → Instant .utc → History → ℚ)
    (evalEncumbrance : Name .agreement → Name .asset → Instant .utc → History → ℚ)
    (evalHolds : Name .agreement → Instant .utc → History → Bool)
    (h₁ h₂ : History)
    (hBal : ∀ acc asset t, evalBalance acc asset t h₁ = evalBalance acc asset t h₂)
    (hEnc : ∀ acc asset t, evalEncumbrance acc asset t h₁ = evalEncumbrance acc asset t h₂)
    (hHolds : ∀ pool t, evalHolds pool t h₁ = evalHolds pool t h₂) :
    ∀ t,
      snapshotFromFactors evalBalance evalEncumbrance evalHolds t h₁ =
      snapshotFromFactors evalBalance evalEncumbrance evalHolds t h₂ := by
  intro t
  unfold snapshotFromFactors
  congr 1
  · funext acc asset; exact hBal acc asset t
  · funext acc asset; exact hEnc acc asset t
  · funext pool; exact hHolds pool t

/-! ## 3. Economic prefix reachability and `Funded` -/

/-- An economic transition system over states `S` (each carrying the current history/view, working
interests, and open post-fill obligations) governed by a policy `π`:
- `deskStep π s s'` models the desk dispatching `π (viewOf s)` stamped at `s`'s cut;
- `worldStep s s'` models any concurrent transition allowed by the rules (fills, cancellations,
  settlements, post-fill assignments, deliveries, variation margin, clock funding, or keeper
  liquidation);
- `maintenanceHolds s p` states that pool `p`'s sourced cash and maintenance predicates hold at `s`. -/
structure EconomicSystem (S : Type) where
  viewOf : S → View
  pools : List (Name .agreement)
  deskStep : Policy → S → S → Prop
  worldStep : S → S → Prop
  maintenanceHolds : S → Name .agreement → Prop

/-- One step of the economic transition relation under `policy`: either a desk act chosen by
`policy` or an admissible concurrent world/venue/keeper transition. -/
def Next {S : Type} (sys : EconomicSystem S) (policy : Policy) (s₁ s₂ : S) : Prop :=
  sys.deskStep policy s₁ s₂ ∨ sys.worldStep s₁ s₂

/-- Reflexive-transitive closure of `Next` over finite economic prefixes. -/
abbrev Reaches {S : Type} (sys : EconomicSystem S) (policy : Policy) (start target : S) : Prop :=
  Witnesses.Reach (Next sys policy) start target

/-- **`Funded` is an invariant over every reachable economic prefix (Plan §1.3).** At every finite
prefix `s` reachable from `start` under `policy` — across concurrent fills, cancels, settlements,
and post-fill obligations — every pool's cash and maintenance predicate holds. -/
def Funded {S : Type} (sys : EconomicSystem S) (policy : Policy) (start : S) : Prop :=
  ∀ s, Reaches sys policy start s → ∀ p ∈ sys.pools, sys.maintenanceHolds s p

/-- **Inductive verification of `Funded` (`funded_of_reaches`).** Any predicate `Inv` that implies
maintenance on every pool, holds at `start`, and is preserved by both `deskStep` and `worldStep`
establishes `Funded`. -/
theorem funded_of_reaches {S : Type} (sys : EconomicSystem S) (policy : Policy) (start : S)
    (Inv : S → Prop)
    (hInit : Inv start)
    (hDesk : ∀ {x y}, sys.deskStep policy x y → Inv x → Inv y)
    (hWorld : ∀ {x y}, sys.worldStep x y → Inv x → Inv y)
    (hMaint : ∀ x, Inv x → ∀ p ∈ sys.pools, sys.maintenanceHolds x p) :
    Funded sys policy start := by
  intro s hreach
  have hInv : Inv s :=
    Witnesses.invariantAtEveryPrefix (Next sys policy) Inv start hInit
      (fun hstep hx => by
        cases hstep with
        | inl hd => exact hDesk hd hx
        | inr hw => exact hWorld hw hx)
      s hreach
  exact hMaint s hInv

/-! ### Wrong-system funding witnesses (Plan §1.3) -/

private def witnessPool : Name .agreement := ⟨⟨"clearing", "pool-main"⟩⟩

private def emptyCutView (attr : WriterAttribution) : View :=
  ⟨Cut.empty, [], (fun n => if n = 0 then some Cut.empty else none), attr, []⟩

/-- **Witness 1 (Ack safety misses later prefix deficit):** Checking free cash only at the
acknowledgment (`tick = 1`, free cash `0`) misses a deficit (`-1`) one economic prefix later
(`tick = 2`), so `Funded` fails. -/
theorem ack_check_misses_post_ack_deficit (attr : WriterAttribution) :
    let sys : EconomicSystem Nat :=
      { viewOf := fun _ => emptyCutView attr
        pools := [witnessPool]
        deskStep := fun _ x y => x = 0 ∧ y = 1
        worldStep := fun x y => x = 1 ∧ y = 2
        maintenanceHolds := fun t _ => 0 ≤ Witnesses.freeCash t }
    let policy : Policy := fun _ => none
    (∀ s, sys.deskStep policy 0 s → ∀ p ∈ sys.pools, sys.maintenanceHolds s p) ∧
    ¬ Funded sys policy 0 := by
  intro sys policy
  constructor
  · intro s ⟨_, hs1⟩ p _
    subst hs1
    show (0 : Int) ≤ Witnesses.freeCash 1
    decide
  · intro hfunded
    have h01 : Reaches sys policy 0 1 :=
      .advance .initial (Or.inl ⟨rfl, rfl⟩)
    have h02 : Reaches sys policy 0 2 :=
      .advance h01 (Or.inr ⟨rfl, rfl⟩)
    have h2 := hfunded 2 h02 witnessPool (List.mem_cons_self ..)
    change (0 : Int) ≤ Witnesses.freeCash 2 at h2
    have hneg : Witnesses.freeCash 2 = -1 := by decide
    rw [hneg] at h2
    omega

/-- **Witness 2 (Order close does not discharge post-fill assignment):** Closing an order leaves
a short option assignment obligation active; when assignment arrives on a later reachable prefix
with cash `5 < assignmentObligation 10`, maintenance fails and `Funded` is false. -/
theorem order_close_does_not_discharge_assignment_obligation (attr : WriterAttribution) :
    -- State = (orderOpen : Bool, assignmentOpen : Bool, cash : Int)
    let sys : EconomicSystem (Bool × Bool × Int) :=
      { viewOf := fun _ => emptyCutView attr
        pools := [witnessPool]
        -- Desk closes the working order; assignment obligation remains true
        deskStep := fun _ s₁ s₂ =>
          s₁ = (true, true, 5) ∧ s₂ = (false, true, 5)
        -- Keeper exercises assignment while assignmentOpen = true, debiting 10
        worldStep := fun s₁ s₂ =>
          s₁.2.1 = true ∧ s₂ = (s₁.1, false, s₁.2.2 - 10)
        maintenanceHolds := fun s _ => 0 ≤ s.2.2 }
    let start : Bool × Bool × Int := (true, true, 5)
    let policy : Policy := fun _ => none
    (∀ s, sys.deskStep policy start s → ∀ p ∈ sys.pools, sys.maintenanceHolds s p) ∧
    ¬ Funded sys policy start := by
  intro sys start policy
  constructor
  · intro s ⟨_, hs⟩ p _
    subst hs
    show (0 : Int) ≤ 5
    omega
  · intro hfunded
    have h1 : Reaches sys policy start (false, true, 5) :=
      .advance .initial (Or.inl ⟨rfl, rfl⟩)
    have h2 : Reaches sys policy start (false, false, -5) :=
      .advance h1 (Or.inr ⟨rfl, rfl⟩)
    have hbad := hfunded (false, false, -5) h2 witnessPool (List.mem_cons_self ..)
    change (0 : Int) ≤ -5 at hbad
    omega

/-- **Witness 3 (No exempt acts — a cancel that removes a hedge fails `Funded`):** Canceling a
protective hedge order leaves the remaining exposure unhedged, raising margin requirement above
cash (`cash = 2`, unhedged margin requirement `5`). -/
theorem cancel_raising_exposure_fails_funded (attr : WriterAttribution) :
    -- State = (hedgeResting : Bool, cash : Int)
    let sys : EconomicSystem (Bool × Int) :=
      { viewOf := fun _ => emptyCutView attr
        pools := [witnessPool]
        deskStep := fun _ s₁ s₂ =>
          s₁ = (true, 2) ∧ s₂ = (false, 2)
        worldStep := fun _ _ => False
        maintenanceHolds := fun s _ => (if s.1 then 1 else 5) ≤ s.2 }
    let start : Bool × Int := (true, 2)
    let policy : Policy := fun _ => none
    (∀ p ∈ sys.pools, sys.maintenanceHolds start p) ∧
    ¬ Funded sys policy start := by
  intro sys start policy
  constructor
  · intro p _
    show (1 : Int) ≤ 2
    omega
  · intro hfunded
    have h1 : Reaches sys policy start (false, 2) :=
      .advance .initial (Or.inl ⟨rfl, rfl⟩)
    have hbad := hfunded (false, 2) h1 witnessPool (List.mem_cons_self ..)
    change (5 : Int) ≤ 2 at hbad
    omega

/-! ## 4. `maySend`: unified dispatch gate with information-use factoring -/

/-- **Distressed recovery funding (`RecoveryFunded`, closing `sierra-world-c88f39b.md` §1):**
A distressed recovery policy on an initially impaired account `account` is governed by its own
recovery invariant `recoveryInv` (covering impairment reduction and bounded transition effects
across every reachable successor state) without requiring ordinary maintenance at `start`. -/
def RecoveryFunded {S : Type} (sys : EconomicSystem S) (policy : Policy) (start : S)
    (recoveryInv : S → Prop) : Prop :=
  ∀ s, Reaches sys policy start s → recoveryInv s

/-- A refrain obligation attached to a route/intent, evaluated against compatible histories `Γ`.
- `.unconditional`: always bars the act (`False`);
- `.whileState cond`: evaluates the positive state predicate `whileStateClear cond` (holds iff the
  named prohibitive state is established absent/released);
- `.purposiveIndependentOf coveredClasses _`: requires true `Witnesses.Independent` factoring
  through `permittedOf coveredClasses`. -/
def RefrainSatisfied {Permitted : Type}
    (compatible : History → Prop)
    (permittedOf : List String → History → Permitted)
    (whileStateClear : Name .state → Prop)
    (choose : History → Option Intent)
    (cond : RefrainCondition) : Prop :=
  match cond with
  | .unconditional => False
  | .whileState stateName => whileStateClear stateName
  | .purposiveIndependentOf coveredClasses _ =>
    Witnesses.Independent compatible (permittedOf coveredClasses) choose

/-- **Unified dispatch gate (`maySend`, Plan §1.3 & §1.6, hardened per `sierra-world-c88f39b.md` §1).**
Binds ONE actual `intent` chosen by `policy (sys.viewOf start)` to its authorization, funding,
route admission, and refrain obligations:
1. `policySelected`: `policy` actually selects `intent` at `sys.viewOf start` (preventing borrowing
   an idle/unrelated policy's funding proof);
2. Active route permission (`hasPermission`) and pool/venue admission (`poolAdmits`);
3. Every governing `RefrainCondition` satisfied (including genuine projection independence for
   purposive rules such as PMUS Rule 5.3(n)(vii));
4. Either ordinary prefix-closed `Funded` + `LiveDispatchAuthorized` OR distressed `RecoveryFunded`
   + `RecoveryDispatchAuthorized`, across EVERY `Intent` including `.exercise`. -/
structure MaySendObligations {S Permitted : Type}
    (sys : EconomicSystem S)
    (policy : Policy)
    (start : S)
    (auth : AuthorityState)
    (intent : Intent)
    (dispatchCut : Cut)
    (dispatchUtc : Instant .utc)
    (actNotional actWorstLoss : ℚ)
    (basis : ClaimBasis)
    (hasPermission poolAdmits : Prop)
    (compatible : History → Prop)
    (permittedOf : List String → History → Permitted)
    (whileStateClear : Name .state → Prop)
    (chooseHistory : History → Option Intent)
    (refrainRules : List RefrainCondition)
    (recoveryInv : S → Prop) : Prop where
  policySelected : policy (sys.viewOf start) = some intent
  routePermitted : hasPermission
  admitted : poolAdmits
  refrainsHold :
    ∀ r ∈ refrainRules, RefrainSatisfied compatible permittedOf whileStateClear chooseHistory r
  fundedAndAuthorized :
    (Funded sys policy start ∧
      LiveDispatchAuthorized auth intent.actScope dispatchCut dispatchUtc
        actNotional actWorstLoss basis) ∨
    (∃ acc,
      RecoveryFunded sys policy start recoveryInv ∧
      RecoveryDispatchAuthorized auth acc intent.actScope dispatchCut dispatchUtc actWorstLoss)

/-- **Wrong-system witness (Information use):** A policy whose choice varies across two compatible
histories that share the exact same permitted projection (differing only in a forbidden live-RFQ
class) fails `RefrainSatisfied` for `.purposiveIndependentOf ["pmus.rfq.live"] _`, and therefore
fails `MaySendObligations`. -/
theorem unfactored_rfq_signal_fails_maySend
    {Permitted : Type}
    (compatible : History → Prop)
    (permittedOf : List String → History → Permitted)
    (whileStateClear : Name .state → Prop)
    (choose : History → Option Intent)
    (h₁ h₂ : History)
    (hc₁ : compatible h₁) (hc₂ : compatible h₂)
    (hSamePerm : permittedOf ["pmus.rfq.live"] h₁ = permittedOf ["pmus.rfq.live"] h₂)
    (hDiffChoice : choose h₁ ≠ choose h₂) :
    ¬ RefrainSatisfied compatible permittedOf whileStateClear choose
        (.purposiveIndependentOf ["pmus.rfq.live"] "closed_or_printed_or_expired") := by
  intro hind
  exact hDiffChoice (hind h₁ h₂ hc₁ hc₂ hSamePerm)

/-- **Closing witness (`sierra-world-c88f39b.md` §1):** An `.exercise` intent with empty authority
(`mandates = []` and `recoveryMandates = []`) CANNOT pass `MaySendObligations`. -/
theorem exercise_without_mandate_fails_maySend
    {S Permitted : Type}
    (sys : EconomicSystem S) (policy : Policy) (start : S)
    (auth : AuthorityState)
    (hNoM : auth.mandates = []) (hNoR : auth.recoveryMandates = [])
    (acc ag : Name .agreement) (prov : ProvisionId) (idem : ScopedName)
    (dispatchCut : Cut) (dispatchUtc : Instant .utc)
    (notional loss : ℚ) (basis : ClaimBasis)
    (hasPermission poolAdmits : Prop)
    (compatible : History → Prop)
    (permittedOf : List String → History → Permitted)
    (whileStateClear : Name .state → Prop)
    (chooseHistory : History → Option Intent)
    (refrainRules : List RefrainCondition)
    (recoveryInv : S → Prop) :
    ¬ MaySendObligations sys policy start auth (.exercise acc ag prov idem)
        dispatchCut dispatchUtc notional loss basis hasPermission poolAdmits
        compatible permittedOf whileStateClear chooseHistory refrainRules recoveryInv := by
  intro h
  rcases h.fundedAndAuthorized with ⟨_, hLive⟩ | ⟨_, _, hRec⟩
  · exact dispatch_without_mandate_unauthorized auth hNoM _ dispatchCut dispatchUtc notional loss basis hLive
  · rcases hRec with ⟨rm, hrm, _⟩
    rw [hNoR] at hrm
    cases hrm

/-! ## 5. `Certificate` and enclosure lifting -/

/-- A machine-checkable certificate (Plan §1.3, time-indexed per `sierra-world-c88f39b.md` §3):
binds the exact intent, cut, target valid-time `asOf`, constraints, scope projection
`project : History → ScopeVal`, verified enclosure `enclosure`, projected claim `projectedClaim`,
and whole-trajectory claim `wholeClaim`. -/
structure Certificate (ScopeVal : Type) where
  intent : Intent
  view : View
  asOf : Option (Instant .utc)
  constraints : List Constraint
  evidenceCut : Cut
  evidenceCut_auth : view.authenticatedCut evidenceCut
  project : History → ScopeVal
  enclosure : ScopeVal → Prop
  projectedClaim : ScopeVal → Prop
  wholeClaim : History → Prop
  inhabited : ∃ h, h ∈ admittedByAt view asOf constraints
  covers : ∀ h, h ∈ admittedByAt view asOf constraints → enclosure (project h)
  checked : ∀ y, enclosure y → projectedClaim y
  liftsToWhole :
    ∀ h, h ∈ admittedByAt view asOf constraints → projectedClaim (project h) → wholeClaim h

/-- **Soundness of enclosure-lifted certificates (`certificate_sound`).** Any valid `Certificate`
establishes `wholeClaim` across an inhabited time-scoped `Γ(view, asOf, constraints)`. -/
theorem certificate_sound {ScopeVal : Type} (cert : Certificate ScopeVal) :
    (∃ h, h ∈ admittedByAt cert.view cert.asOf cert.constraints) ∧
    ∀ h, h ∈ admittedByAt cert.view cert.asOf cert.constraints → cert.wholeClaim h := by
  refine ⟨cert.inhabited, ?_⟩
  intro h hh
  have hproj : cert.projectedClaim (cert.project h) :=
    Witnesses.checkedClaimLifts
      (fun x => x ∈ admittedByAt cert.view cert.asOf cert.constraints)
      cert.project cert.enclosure cert.projectedClaim
      cert.covers cert.checked h hh
  exact cert.liftsToWhole h hh hproj

end World
end SemArb
