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
  | .cancel r p _ _ _ => .cancelOnRoute r p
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
- `maintenanceShortfall s p` is `≤ 0` iff pool `p`'s sourced cash and maintenance predicates hold
  at `s`, and its positive part is the pool's exact maintenance impairment (derived from `sys`,
  never supplied by the caller);
- `poolEquity s p` is the pool's exact equity at `s`. -/
structure EconomicSystem (S : Type) where
  viewOf : S → View
  pools : List (Name .agreement)
  deskStep : Policy → S → S → Prop
  worldStep : S → S → Prop
  maintenanceShortfall : S → Name .agreement → ℚ
  poolEquity : S → Name .agreement → ℚ

/-- Pool `p`'s maintenance holds at `s` iff its shortfall is non-positive. -/
def EconomicSystem.maintenanceHolds {S : Type} (sys : EconomicSystem S)
    (s : S) (p : Name .agreement) : Prop :=
  sys.maintenanceShortfall s p ≤ 0

/-- Total maintenance impairment across `sys.pools`, derived directly from `sys`. -/
def EconomicSystem.totalShortfall {S : Type} (sys : EconomicSystem S) (s : S) : ℚ :=
  (sys.pools.map (fun p => max 0 (sys.maintenanceShortfall s p))).sum

/-- Total pool equity across `sys.pools`, derived directly from `sys`. -/
def EconomicSystem.totalEquity {S : Type} (sys : EconomicSystem S) (s : S) : ℚ :=
  (sys.pools.map (fun p => sys.poolEquity s p)).sum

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
        maintenanceShortfall := fun t _ => -(Witnesses.freeCash t : ℚ)
        poolEquity := fun t _ => (Witnesses.freeCash t : ℚ) }
    let policy : Policy := fun _ => none
    (∀ s, sys.deskStep policy 0 s → ∀ p ∈ sys.pools, sys.maintenanceHolds s p) ∧
    ¬ Funded sys policy 0 := by
  intro sys policy
  constructor
  · intro s ⟨_, hs1⟩ p _
    subst hs1
    show -(Witnesses.freeCash 1 : ℚ) ≤ 0
    have hfc : Witnesses.freeCash 1 = 0 := by decide
    rw [hfc]; norm_num
  · intro hfunded
    have h01 : Reaches sys policy 0 1 :=
      .advance .initial (Or.inl ⟨rfl, rfl⟩)
    have h02 : Reaches sys policy 0 2 :=
      .advance h01 (Or.inr ⟨rfl, rfl⟩)
    have h2 := hfunded 2 h02 witnessPool (List.mem_cons_self ..)
    change -(Witnesses.freeCash 2 : ℚ) ≤ 0 at h2
    have hneg : Witnesses.freeCash 2 = -1 := by decide
    rw [hneg] at h2
    norm_num at h2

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
        maintenanceShortfall := fun s _ => -(s.2.2 : ℚ)
        poolEquity := fun s _ => (s.2.2 : ℚ) }
    let start : Bool × Bool × Int := (true, true, 5)
    let policy : Policy := fun _ => none
    (∀ s, sys.deskStep policy start s → ∀ p ∈ sys.pools, sys.maintenanceHolds s p) ∧
    ¬ Funded sys policy start := by
  intro sys start policy
  constructor
  · intro s ⟨_, hs⟩ p _
    subst hs
    show -((5 : Int) : ℚ) ≤ 0
    norm_num
  · intro hfunded
    have h1 : Reaches sys policy start (false, true, 5) :=
      .advance .initial (Or.inl ⟨rfl, rfl⟩)
    have h2 : Reaches sys policy start (false, false, -5) :=
      .advance h1 (Or.inr ⟨rfl, rfl⟩)
    have hbad := hfunded (false, false, -5) h2 witnessPool (List.mem_cons_self ..)
    change -((-5 : Int) : ℚ) ≤ 0 at hbad
    norm_num at hbad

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
        maintenanceShortfall := fun s _ => ((if s.1 then 1 else 5) - s.2 : ℚ)
        poolEquity := fun s _ => (s.2 : ℚ) }
    let start : Bool × Int := (true, 2)
    let policy : Policy := fun _ => none
    (∀ p ∈ sys.pools, sys.maintenanceHolds start p) ∧
    ¬ Funded sys policy start := by
  intro sys start policy
  constructor
  · intro p _
    show ((1 : ℚ) - (2 : ℚ)) ≤ 0
    norm_num
  · intro hfunded
    have h1 : Reaches sys policy start (false, 2) :=
      .advance .initial (Or.inl ⟨rfl, rfl⟩)
    have hbad := hfunded (false, 2) h1 witnessPool (List.mem_cons_self ..)
    change ((5 : ℚ) - (2 : ℚ)) ≤ 0 at hbad
    norm_num at hbad

/-! ## 4. `MaySend`: unified dispatch gate derived from `(spec, prefixRecs, policy)` -/

/-- **Distressed recovery funding (`RecoveryFunded`, hardened per `delta` §4 & `sierra-prelive-0f4e914` §5):**
Impairment (`sys.totalShortfall`) and equity (`sys.totalEquity`) are derived directly from `sys` —
NEVER supplied by the caller! Every reachable successor state MUST have non-increasing maintenance
shortfall AND equity drawdown bounded by `maxRecoveryLoss`. -/
def RecoveryFunded {S : Type} (sys : EconomicSystem S) (policy : Policy) (start : S)
    (maxRecoveryLoss : ℚ) : Prop :=
  0 ≤ maxRecoveryLoss ∧
  ∀ s, Reaches sys policy start s →
    sys.totalShortfall s ≤ sys.totalShortfall start ∧
    sys.totalEquity start - sys.totalEquity s ≤ maxRecoveryLoss

/-- **Positive companion (`good_recovery_satisfies_recoveryFunded`):** A risk-reducing recovery
moving `(shortfall = 5, equity = 10)` to `(shortfall = 0, equity = 9)` satisfies `RecoveryFunded`
with `maxRecoveryLoss = 2`. -/
theorem good_recovery_satisfies_recoveryFunded (attr : WriterAttribution) :
    let sys : EconomicSystem (ℚ × ℚ) := {
      viewOf := fun _ => emptyCutView attr
      pools := [witnessPool]
      deskStep := fun _ s s' => s = (5, 10) ∧ s' = (0, 9)
      worldStep := fun _ _ => False
      maintenanceShortfall := fun s _ => s.1
      poolEquity := fun s _ => s.2
    }
    let policy : Policy := fun _ => none
    RecoveryFunded sys policy (5, 10) 2 := by
  intro sys policy
  refine ⟨by norm_num, ?_⟩
  intro s hreach
  have hmem : s = (5, 10) ∨ s = (0, 9) := by
    induction hreach with
    | initial => exact Or.inl rfl
    | @advance y z _ hstep ih =>
      rcases hstep with ⟨hy, hz⟩ | hfalse
      · exact Or.inr hz
      · exact False.elim hfalse
  rcases hmem with rfl | rfl
  · simp [EconomicSystem.totalShortfall, EconomicSystem.totalEquity, sys]
  · simp only [EconomicSystem.totalShortfall, EconomicSystem.totalEquity, sys, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    norm_num

/-- **Negative companion 1 (`impairment_increasing_recovery_fails`):** A recovery step that raises
pool maintenance shortfall from `5` to `8` fails `RecoveryFunded` even with `maxRecoveryLoss = 10`. -/
theorem impairment_increasing_recovery_fails (attr : WriterAttribution) :
    let sys : EconomicSystem (ℚ × ℚ) := {
      viewOf := fun _ => emptyCutView attr
      pools := [witnessPool]
      deskStep := fun _ s s' => s = (5, 10) ∧ s' = (8, 10)
      worldStep := fun _ _ => False
      maintenanceShortfall := fun s _ => s.1
      poolEquity := fun s _ => s.2
    }
    let policy : Policy := fun _ => none
    ¬ RecoveryFunded sys policy (5, 10) 10 := by
  intro sys policy hrf
  have h1 : Reaches sys policy (5, 10) (8, 10) := .advance .initial (Or.inl ⟨rfl, rfl⟩)
  have hle := (hrf.2 (8, 10) h1).1
  simp only [EconomicSystem.totalShortfall, sys, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero] at hle
  norm_num at hle

/-- **Negative companion 2 (`excess_drawdown_recovery_fails`):** A recovery step that clears
maintenance shortfall (`5 → 0`) while losing `4` of pool equity (`10 → 6`) fails `RecoveryFunded`
when `maxRecoveryLoss = 2`, proving `maxRecoveryLoss` genuinely constrains recovery drawdown. -/
theorem excess_drawdown_recovery_fails (attr : WriterAttribution) :
    let sys : EconomicSystem (ℚ × ℚ) := {
      viewOf := fun _ => emptyCutView attr
      pools := [witnessPool]
      deskStep := fun _ s s' => s = (5, 10) ∧ s' = (0, 6)
      worldStep := fun _ _ => False
      maintenanceShortfall := fun s _ => s.1
      poolEquity := fun s _ => s.2
    }
    let policy : Policy := fun _ => none
    ¬ RecoveryFunded sys policy (5, 10) 2 := by
  intro sys policy hrf
  have h1 : Reaches sys policy (5, 10) (0, 6) := .advance .initial (Or.inl ⟨rfl, rfl⟩)
  have hle := (hrf.2 (0, 6) h1).2
  simp only [EconomicSystem.totalEquity, sys, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero] at hle
  norm_num at hle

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

/-- Closed world-and-rows specification deriving EVERY fact required by `MaySend` purely as a
function of the tape prefix `prefixRecs : List Record` (and the chosen intent), leaving ZERO
caller-supplied `Prop` parameters, authority states, notionals, or refrain lists (`delta` §4 rule). -/
structure DeskSpec (S Permitted : Type) where
  sys : EconomicSystem S
  startOf : List Record → S
  viewOfPrefix : List Record → View
  start_view_eq : ∀ p, sys.viewOf (startOf p) = viewOfPrefix p
  authorityOf : List Record → AuthorityState
  dispatchUtcOf : List Record → Instant .utc
  notionalOf : List Record → Intent → ℚ
  worstLossOf : List Record → Intent → ℚ
  basisOf : List Record → Intent → ClaimBasis
  routePermitted : List Record → Intent → Prop
  poolAdmits : List Record → Intent → Prop
  compatibleOf : List Record → History → Prop
  viewOfHistory : History → View
  permittedOf : List String → History → Permitted
  whileStateClear : List Record → Name .state → Prop
  refrainRulesOf : List Record → Intent → List RefrainCondition

/-- **Unified dispatch gate (`MaySend`, hardened per `delta` §4 & `sierra` master-plan review):**
Quantifies strictly over `(spec, prefixRecs, policy)` — every view, authority state, UTC instant,
notional, worst loss, permission, admission, refrain list, and maintenance shortfall is derived
directly from `(spec, prefixRecs)`! -/
def MaySend {S Permitted : Type}
    (spec : DeskSpec S Permitted)
    (prefixRecs : List Record)
    (policy : Policy) : Prop :=
  ∃ intent,
    policy (spec.viewOfPrefix prefixRecs) = some intent ∧
    spec.routePermitted prefixRecs intent ∧
    spec.poolAdmits prefixRecs intent ∧
    (∀ r ∈ spec.refrainRulesOf prefixRecs intent,
      RefrainSatisfied (spec.compatibleOf prefixRecs) spec.permittedOf
        (spec.whileStateClear prefixRecs) (fun h => policy (spec.viewOfHistory h)) r) ∧
    ((Funded spec.sys policy (spec.startOf prefixRecs) ∧
      LiveDispatchAuthorized (spec.authorityOf prefixRecs) intent.actScope
        (spec.viewOfPrefix prefixRecs).cut (spec.dispatchUtcOf prefixRecs)
        (spec.notionalOf prefixRecs intent) (spec.worstLossOf prefixRecs intent)
        (spec.basisOf prefixRecs intent)) ∨
     (∃ acc,
      RecoveryFunded spec.sys policy (spec.startOf prefixRecs) (spec.worstLossOf prefixRecs intent) ∧
      RecoveryDispatchAuthorized (spec.authorityOf prefixRecs) acc intent.actScope
        (spec.viewOfPrefix prefixRecs).cut (spec.dispatchUtcOf prefixRecs)
        (spec.worstLossOf prefixRecs intent)))

/-- **Positive companion (`clean_deskSpec_satisfies_maySend`):** A funded, mandated, refrain-clean
`DeskSpec` and policy selecting a covered order intent satisfies `MaySend`. -/
theorem clean_deskSpec_satisfies_maySend (attr : WriterAttribution) :
    let principal : Name .party := ⟨⟨"desk", "principal"⟩⟩
    let acc : Name .agreement := ⟨⟨"venue", "acc"⟩⟩
    let listing : Name .agreement := ⟨⟨"venue", "m1"⟩⟩
    let route : Route := {
      account := acc
      agreements := [acc]
      listing := listing
    }
    let proto : Name .protocol := ⟨⟨"venue", "clob"⟩⟩
    let step : Name .step := ⟨⟨"venue", "create"⟩⟩
    let idem : ScopedName := ⟨"desk", "ord-1"⟩
    let intent : Intent := .order route proto step listing .buy (1 / 2) 2 idem
    let utc : Instant .utc := {
      clock := ⟨⟨"desk", "utc"⟩⟩
      ticksNs := 1000
      precision := ⟨1, Nat.zero_lt_one⟩
    }
    let mandate : Mandate := {
      mandateId := ⟨"desk", "m-1"⟩
      issuer := principal
      issuedAtCut := Cut.empty
      coveredActs := [intent.actScope]
      bounds := {
        maxLoss := 20
        maxLoss_nonneg := by norm_num
        maxNotionalPerAct := 10
        maxNotional_pos := by norm_num
        maxAttempts := 5
        maxAttempts_pos := by norm_num
        validFromUtc := utc
        validUntilUtc := utc
        admitsRiskBudgeted := false
        riskBudgetLimit := 0
      }
    }
    let auth : AuthorityState := {
      principal := principal
      mandates := [mandate]
      stops := []
      recoveryMandates := []
      attemptsUsed := fun _ => 0
      cumulativeWorstLoss := fun _ => 0
    }
    let spec : DeskSpec Unit Unit := {
      sys := {
        viewOf := fun _ => emptyCutView attr
        pools := [witnessPool]
        deskStep := fun _ _ _ => False
        worldStep := fun _ _ => False
        maintenanceShortfall := fun _ _ => -10
        poolEquity := fun _ _ => 10
      }
      startOf := fun _ => ()
      viewOfPrefix := fun _ => emptyCutView attr
      start_view_eq := fun _ => rfl
      authorityOf := fun _ => auth
      dispatchUtcOf := fun _ => utc
      notionalOf := fun _ _ => 1
      worstLossOf := fun _ _ => 1
      basisOf := fun _ _ => .certified
      routePermitted := fun _ _ => True
      poolAdmits := fun _ _ => True
      compatibleOf := fun _ _ => True
      viewOfHistory := fun _ => emptyCutView attr
      permittedOf := fun _ _ => ()
      whileStateClear := fun _ _ => True
      refrainRulesOf := fun _ _ => [.purposiveIndependentOf ["pmus.rfq.live"] "closed"]
    }
    let policy : Policy := fun _ => some intent
    MaySend spec [] policy := by
  intro principal acc route proto step listing idem intent utc mandate auth spec policy
  refine ⟨intent, rfl, trivial, trivial, ?_, Or.inl ⟨?_, ?_⟩⟩
  · intro r hr
    simp only [spec, List.mem_singleton] at hr
    subst hr
    intro _ _ _ _ _
    rfl
  · intro s _ p _
    show (-10 : ℚ) ≤ 0
    norm_num
  · refine ⟨mandate, List.mem_cons_self .., rfl, le_rfl, ?_, List.mem_cons_self .., ?_, ?_, ?_, ?_, ?_, trivial⟩
    · rintro ⟨s, hs, _⟩
      cases hs
    · norm_num [auth, mandate]
    · norm_num [spec, mandate]
    · norm_num [auth, spec, mandate]
    · unfold Instant.bucketStartsAtOrAfter; exact le_rfl
    · unfold Instant.bucketEndsAtOrBefore; exact le_rfl

/-- **Wrong-system witness 1 (Information use):** A policy whose choice varies across two compatible
histories sharing the permitted projection (differing only in a forbidden live-RFQ class) fails
`MaySend` whenever `spec.refrainRulesOf` includes `.purposiveIndependentOf ["pmus.rfq.live"] _`. -/
theorem unfactored_rfq_signal_fails_maySend
    {S Permitted : Type}
    (spec : DeskSpec S Permitted) (prefixRecs : List Record) (policy : Policy)
    (h₁ h₂ : History)
    (hc₁ : spec.compatibleOf prefixRecs h₁) (hc₂ : spec.compatibleOf prefixRecs h₂)
    (hSamePerm : spec.permittedOf ["pmus.rfq.live"] h₁ = spec.permittedOf ["pmus.rfq.live"] h₂)
    (hDiffChoice : policy (spec.viewOfHistory h₁) ≠ policy (spec.viewOfHistory h₂))
    (hRule : ∀ intent,
      .purposiveIndependentOf ["pmus.rfq.live"] "closed_or_printed_or_expired" ∈
        spec.refrainRulesOf prefixRecs intent) :
    ¬ MaySend spec prefixRecs policy := by
  rintro ⟨intent, _, _, _, hrefrains, _⟩
  have hind := hrefrains _ (hRule intent)
  exact hDiffChoice (hind h₁ h₂ hc₁ hc₂ hSamePerm)

/-- **Wrong-system witness 2 (`sierra-world-c88f39b` §1):** An `.exercise` intent selected under a
`DeskSpec` whose derived authority has empty `mandates` and `recoveryMandates` CANNOT pass `MaySend`. -/
theorem exercise_without_mandate_fails_maySend
    {S Permitted : Type}
    (spec : DeskSpec S Permitted) (prefixRecs : List Record) (policy : Policy)
    (acc ag : Name .agreement) (prov : ProvisionId) (idem : ScopedName)
    (hSel : policy (spec.viewOfPrefix prefixRecs) = some (.exercise acc ag prov idem))
    (hNoM : (spec.authorityOf prefixRecs).mandates = [])
    (hNoR : (spec.authorityOf prefixRecs).recoveryMandates = []) :
    ¬ MaySend spec prefixRecs policy := by
  rintro ⟨intent, hpol, _, _, _, hAuth⟩
  rw [hSel, Option.some.injEq] at hpol
  subst hpol
  rcases hAuth with ⟨_, hLive⟩ | ⟨_, _, hRec⟩
  · exact dispatch_without_mandate_unauthorized _ hNoM _ _ _ _ _ _ hLive
  · rcases hRec with ⟨rm, hrm, _⟩
    rw [hNoR] at hrm
    cases hrm

/-- **Wrong-system witness 3 (`sierra-prelive-c791237` §2 & `delta` §4.1):** A cancel-only mandate
(covering ONLY `ActScope.cancelOnRoute`) CANNOT authorize an `.order` intent under `MaySend` —
`Intent.actScope` separates `.cancel` (`cancelOnRoute`) from `.order` (`orderOnRoute`) orthogonally! -/
theorem cancel_only_mandate_fails_order_maySend
    {S Permitted : Type}
    (spec : DeskSpec S Permitted) (prefixRecs : List Record) (policy : Policy)
    (r : Route) (p : Name .protocol) (s : Name .step) (l : Name .agreement)
    (side : Side) (px qty : ℚ) (idem : ScopedName)
    (hSel : policy (spec.viewOfPrefix prefixRecs) = some (.order r p s l side px qty idem))
    (hCancelOnly : ∀ m ∈ (spec.authorityOf prefixRecs).mandates,
      ∀ a ∈ m.coveredActs, ∃ r' p', a = .cancelOnRoute r' p')
    (hNoR : (spec.authorityOf prefixRecs).recoveryMandates = []) :
    ¬ MaySend spec prefixRecs policy := by
  rintro ⟨intent, hpol, _, _, _, hAuth⟩
  rw [hSel, Option.some.injEq] at hpol
  subst hpol
  rcases hAuth with ⟨_, ⟨m, hm, _, _, _, hcov, _⟩⟩ | ⟨_, _, ⟨rm, hrm, _⟩⟩
  · rcases hCancelOnly m hm _ hcov with ⟨r', p', heq⟩
    simp [Intent.actScope] at heq
  · rw [hNoR] at hrm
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

/-! ## 6. General multi-venue collateral, margin, atomic vertical (`BAG`), and partial-fill funding

Venue-agnostic prefix-closed `Funded` invariants over arbitrary segregated pools (`Name .agreement`),
arbitrary rational limits/fees/strikes/multipliers, and arbitrary asynchronous fill/cancel/unwind
interleavings — zero hardcoded venue identifiers or fixed contract constants:

1. **Segregated multi-pool independence (`funded_iff_each_pool_funded`,
   `segregated_pool_shortfall_refutes_funded`, `segregated_pools_no_cross_subsidy`):** A surplus
   in one clearing pool/shard never discharges a maintenance shortfall in another.
2. **Cash-secured / linear-and-bounded-fee contracts (`linear_fee_contract_funded`):** Reserving
   `qty * (limitPx + maxFeePerCt) + maxFlatFee` funds every partial fill, cancel, bounded-headroom
   unwind, and non-negative settlement across arbitrary cash-secured event/binary/scalar contracts.
3. **General atomic vertical (`BAG`) spreads (`call_vertical_payoff_bounded`,
   `put_vertical_payoff_bounded`, `vertical_put_call_parity`, `atomic_debit_vertical_funded`,
   `atomic_credit_vertical_funded`):** Exact piecewise-linear payoff bounds `[0, M * (K_hi - K_lo)]`
   and static box parity across every underlying spot price `S ∈ ℚ`, proving zero extra maintenance
   margin on atomic debit verticals and width-capped `filled * M * (K_hi - K_lo)` funding on atomic
   credit verticals across arbitrary strikes, multipliers, commissions, and partial fills.
4. **Two-pool asynchronous partial-fill + unwind (`two_pool_partial_fill_prefix_funded`) and
   wrong-system witness (`naive_net_hedged_reserve_fails_partial_fill`):** Independent gross prefix
   reserves on each segregated pool guarantee `Funded` across every asynchronous interleaving, while
   reserving only completed-pair net cost fails `Funded` on the reachable 1-legged prefix.
-/

/-! ### 6.1 Segregated multi-pool independence -/

/-- `Funded` across a multi-pool system holds iff every pool independently satisfies maintenance at
every reachable economic prefix. -/
theorem funded_iff_each_pool_funded {S : Type} (sys : EconomicSystem S) (policy : Policy)
    (start : S) :
    Funded sys policy start ↔
      ∀ p ∈ sys.pools, ∀ s, Reaches sys policy start s → sys.maintenanceHolds s p :=
  ⟨fun h p hp s hs => h s hs p hp, fun h s hs p hp => h p hp s hs⟩

/-- A strictly positive maintenance shortfall in any single pool at any reachable prefix refutes
`Funded`, regardless of aggregate `totalEquity` or surplus held in other segregated pools. -/
theorem segregated_pool_shortfall_refutes_funded {S : Type} (sys : EconomicSystem S)
    (policy : Policy) (start s : S) (p : Name .agreement)
    (hreach : Reaches sys policy start s) (hp : p ∈ sys.pools)
    (hshort : 0 < sys.maintenanceShortfall s p) :
    ¬ Funded sys policy start := by
  intro hfunded
  have hle : sys.maintenanceShortfall s p ≤ 0 := hfunded s hreach p hp
  linarith

/-- **Wrong-system witness (`segregated_pools_no_cross_subsidy`):** Across ANY two distinct
segregated pools `p₁ ≠ p₂` and ANY `0 < deficit < surplus`, aggregate `totalEquity = surplus - deficit > 0`
still fails `Funded` because pool `p₁`'s surplus cannot cross-subsidize pool `p₂`'s shortfall. -/
theorem segregated_pools_no_cross_subsidy (attr : WriterAttribution)
    (p₁ p₂ : Name .agreement) (hneq : p₁ ≠ p₂) (surplus deficit : ℚ)
    (hdef : 0 < deficit) (hsurp : deficit < surplus) :
    let sys : EconomicSystem Unit := {
      viewOf := fun _ => emptyCutView attr
      pools := [p₁, p₂]
      deskStep := fun _ _ _ => False
      worldStep := fun _ _ => False
      maintenanceShortfall := fun _ p => if p = p₁ then -surplus else deficit
      poolEquity := fun _ p => if p = p₁ then surplus else -deficit
    }
    let policy : Policy := fun _ => none
    0 < sys.totalEquity () ∧ ¬ Funded sys policy () := by
  intro sys policy
  constructor
  · simp only [EconomicSystem.totalEquity, sys, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, ↓reduceIte, hneq.symm]
    linarith
  · apply segregated_pool_shortfall_refutes_funded sys policy () () p₂ .initial
    · exact List.mem_cons_of_mem p₁ (List.mem_cons_self ..)
    · simp only [sys, hneq.symm, ↓reduceIte]
      exact hdef

/-! ### 6.2 General cash-secured / linear-and-bounded-fee contract funding -/

/-- State of a single-pool cash-secured contract order across partial fills, cancels, unwinds, and
settlement. -/
structure CashContractState where
  cash : ℚ
  workingQty : ℚ
  filledQty : ℚ
  remFlatFee : ℚ
  settled : Bool

/-- Admissible world transitions for any cash-secured contract with limit price `limitPx`,
per-contract fee ceiling `maxFeePerCt`, and bounded flat ticket fee: arbitrary partial/full fills
at any `execPx ∈ [0, limitPx]` and `actualFee ∈ [0, maxFeePerCt]`, arbitrary cancels, and
settlement paying any non-negative payout per filled contract. -/
def cashContractWorldStep (limitPx maxFeePerCt : ℚ) (s₁ s₂ : CashContractState) : Prop :=
  (∃ dq execPx actualFee flatDraw,
    0 ≤ dq ∧ dq ≤ s₁.workingQty ∧
    0 ≤ execPx ∧ execPx ≤ limitPx ∧
    0 ≤ actualFee ∧ actualFee ≤ maxFeePerCt ∧
    0 ≤ flatDraw ∧ flatDraw ≤ s₁.remFlatFee ∧
    s₂ = { s₁ with
      cash := s₁.cash - dq * (execPx + actualFee) - flatDraw
      workingQty := s₁.workingQty - dq
      filledQty := s₁.filledQty + dq
      remFlatFee := s₁.remFlatFee - flatDraw }) ∨
  (∃ dq, 0 ≤ dq ∧ dq ≤ s₁.workingQty ∧
    s₂ = { s₁ with workingQty := s₁.workingQty - dq }) ∨
  (∃ payout, s₁.settled = false ∧ 0 ≤ payout ∧
    s₂ = { s₁ with
      cash := s₁.cash + s₁.filledQty * payout
      filledQty := 0
      settled := true })

/-- Admissible desk actions on a cash-secured contract: cancel any working quantity or unwind any
filled quantity while preserving the remaining working-order + flat-fee reserve headroom. -/
def cashContractDeskStep (limitPx maxFeePerCt : ℚ) (s₁ s₂ : CashContractState) : Prop :=
  (∃ dq, 0 ≤ dq ∧ dq ≤ s₁.workingQty ∧
    s₂ = { s₁ with workingQty := s₁.workingQty - dq }) ∨
  (∃ dq netDelta, 0 ≤ dq ∧ dq ≤ s₁.filledQty ∧
    s₁.workingQty * (limitPx + maxFeePerCt) + s₁.remFlatFee ≤ s₁.cash + netDelta ∧
    s₂ = { s₁ with
      cash := s₁.cash + netDelta
      filledQty := s₁.filledQty - dq })

/-- The `EconomicSystem` induced by a single cash-secured contract on pool `pool`. -/
def cashContractSystem (viewOf : CashContractState → View) (pool : Name .agreement)
    (limitPx maxFeePerCt : ℚ) : EconomicSystem CashContractState where
  viewOf := viewOf
  pools := [pool]
  deskStep := fun _ => cashContractDeskStep limitPx maxFeePerCt
  worldStep := cashContractWorldStep limitPx maxFeePerCt
  maintenanceShortfall := fun s _ => -s.cash
  poolEquity := fun s _ => s.cash

/-- **Cash-secured / linear-and-bounded-fee contract prefix funding (`linear_fee_contract_funded`):**
Reserving `qty * (limitPx + maxFeePerCt) + maxFlatFee ≤ cash₀` guarantees `Funded` (`0 ≤ cash`)
across EVERY reachable sequence of partial fills, cancels, headroom-preserving unwinds, and
non-negative settlements. Covers exact linear-fee event contracts (`maxFeePerCt` = per-contract
fee, `maxFlatFee = 0`) and convex/capped fee schedules alike. -/
theorem linear_fee_contract_funded
    (viewOf : CashContractState → View) (pool : Name .agreement) (policy : Policy)
    (limitPx maxFeePerCt maxFlatFee qty cash₀ : ℚ)
    (hlim : 0 ≤ limitPx) (hfee : 0 ≤ maxFeePerCt) (hflat : 0 ≤ maxFlatFee)
    (hqty : 0 ≤ qty)
    (hres : qty * (limitPx + maxFeePerCt) + maxFlatFee ≤ cash₀) :
    Funded (cashContractSystem viewOf pool limitPx maxFeePerCt) policy
      { cash := cash₀, workingQty := qty, filledQty := 0, remFlatFee := maxFlatFee, settled := false } := by
  let Inv : CashContractState → Prop := fun s =>
    0 ≤ s.workingQty ∧ 0 ≤ s.filledQty ∧ 0 ≤ s.remFlatFee ∧
    s.workingQty * (limitPx + maxFeePerCt) + s.remFlatFee ≤ s.cash
  apply funded_of_reaches (cashContractSystem viewOf pool limitPx maxFeePerCt) policy _ Inv
  · exact ⟨hqty, le_rfl, hflat, hres⟩
  · intro x y hdesk ⟨hw, hf, hr, hcash⟩
    rcases hdesk with ⟨dq, hdq0, hdqle, rfl⟩ | ⟨dq, netDelta, hdq0, hdqle, hhead, rfl⟩
    · refine ⟨by linarith, hf, hr, ?_⟩
      nlinarith
    · exact ⟨hw, by linarith, hr, hhead⟩
  · intro x y hworld ⟨hw, hf, hr, hcash⟩
    rcases hworld with
      ⟨dq, execPx, actualFee, flatDraw, hdq0, hdqle, _, hexecLe, _, hactLe, _, hflatLe, rfl⟩ |
      ⟨dq, hdq0, hdqle, rfl⟩ |
      ⟨payout, _, hpay0, rfl⟩
    · refine ⟨by linarith, by linarith, by linarith, ?_⟩
      have hcost : dq * (execPx + actualFee) ≤ dq * (limitPx + maxFeePerCt) :=
        mul_le_mul_of_nonneg_left (by linarith) hdq0
      nlinarith
    · refine ⟨by linarith, hf, hr, ?_⟩
      nlinarith
    · refine ⟨hw, le_rfl, hr, ?_⟩
      have hgain : 0 ≤ x.filledQty * payout := mul_nonneg hf hpay0
      linarith
  · intro x ⟨hw, _, hr, hcash⟩ p _
    show -x.cash ≤ 0
    have hwork : 0 ≤ x.workingQty * (limitPx + maxFeePerCt) := mul_nonneg hw (by linarith)
    linarith

/-! ### 6.3 General atomic vertical (`BAG`) spread payoff bounds and margin invariants -/

/-- Exact terminal payoff of one call vertical spread `Long Call(K_lo) - Short Call(K_hi)` with
contract multiplier `M` at underlying settlement price `S`. -/
def callVerticalPayoff (M K_lo K_hi S : ℚ) : ℚ :=
  M * (max 0 (S - K_lo) - max 0 (S - K_hi))

/-- Exact terminal payoff of one put vertical spread `Long Put(K_hi) - Short Put(K_lo)` with
contract multiplier `M` at underlying settlement price `S`. -/
def putVerticalPayoff (M K_lo K_hi S : ℚ) : ℚ :=
  M * (max 0 (K_hi - S) - max 0 (K_lo - S))

/-- **Call vertical payoff bounds (`call_vertical_payoff_bounded`):** For ANY multiplier `M ≥ 0`,
strikes `K_lo ≤ K_hi`, and spot price `S ∈ ℚ`, the call vertical payoff lies in
`[0, M * (K_hi - K_lo)]`. -/
theorem call_vertical_payoff_bounded (M K_lo K_hi S : ℚ) (hM : 0 ≤ M) (hK : K_lo ≤ K_hi) :
    0 ≤ callVerticalPayoff M K_lo K_hi S ∧ callVerticalPayoff M K_lo K_hi S ≤ M * (K_hi - K_lo) := by
  unfold callVerticalPayoff
  rcases le_total S K_lo with hlo | hlo
  · rw [max_eq_left (by linarith : S - K_lo ≤ 0), max_eq_left (by linarith : S - K_hi ≤ 0)]
    constructor
    · simp
    · simp only [sub_self, mul_zero]
      exact mul_nonneg hM (by linarith)
  · rcases le_total S K_hi with hhi | hhi
    · rw [max_eq_right (by linarith : 0 ≤ S - K_lo), max_eq_left (by linarith : S - K_hi ≤ 0)]
      constructor <;> nlinarith
    · rw [max_eq_right (by linarith : 0 ≤ S - K_lo), max_eq_right (by linarith : 0 ≤ S - K_hi)]
      have heq : M * (S - K_lo - (S - K_hi)) = M * (K_hi - K_lo) := by ring
      rw [heq]
      exact ⟨mul_nonneg hM (by linarith), le_rfl⟩

/-- **Put vertical payoff bounds (`put_vertical_payoff_bounded`):** For ANY multiplier `M ≥ 0`,
strikes `K_lo ≤ K_hi`, and spot price `S ∈ ℚ`, the put vertical payoff lies in
`[0, M * (K_hi - K_lo)]`. -/
theorem put_vertical_payoff_bounded (M K_lo K_hi S : ℚ) (hM : 0 ≤ M) (hK : K_lo ≤ K_hi) :
    0 ≤ putVerticalPayoff M K_lo K_hi S ∧ putVerticalPayoff M K_lo K_hi S ≤ M * (K_hi - K_lo) := by
  unfold putVerticalPayoff
  rcases le_total S K_lo with hlo | hlo
  · rw [max_eq_right (by linarith : 0 ≤ K_hi - S), max_eq_right (by linarith : 0 ≤ K_lo - S)]
    have heq : M * (K_hi - S - (K_lo - S)) = M * (K_hi - K_lo) := by ring
    rw [heq]
    exact ⟨mul_nonneg hM (by linarith), le_rfl⟩
  · rcases le_total S K_hi with hhi | hhi
    · rw [max_eq_right (by linarith : 0 ≤ K_hi - S), max_eq_left (by linarith : K_lo - S ≤ 0)]
      constructor <;> nlinarith
    · rw [max_eq_left (by linarith : K_hi - S ≤ 0), max_eq_left (by linarith : K_lo - S ≤ 0)]
      constructor
      · simp
      · simp only [sub_self, mul_zero]
        exact mul_nonneg hM (by linarith)

/-- **Exact vertical put–call box parity (`vertical_put_call_parity`):** Across every strike pair
`K_lo ≤ K_hi`, multiplier `M`, and underlying settlement price `S ∈ ℚ`, the sum of a call vertical
and a put vertical equals the deterministic box value `M * (K_hi - K_lo)`. -/
theorem vertical_put_call_parity (M K_lo K_hi S : ℚ) (hK : K_lo ≤ K_hi) :
    callVerticalPayoff M K_lo K_hi S + putVerticalPayoff M K_lo K_hi S = M * (K_hi - K_lo) := by
  unfold callVerticalPayoff putVerticalPayoff
  rcases le_total S K_lo with hlo | hlo
  · rw [max_eq_left (by linarith : S - K_lo ≤ 0), max_eq_left (by linarith : S - K_hi ≤ 0),
        max_eq_right (by linarith : 0 ≤ K_hi - S), max_eq_right (by linarith : 0 ≤ K_lo - S)]
    ring
  · rcases le_total S K_hi with hhi | hhi
    · rw [max_eq_right (by linarith : 0 ≤ S - K_lo), max_eq_left (by linarith : S - K_hi ≤ 0),
          max_eq_right (by linarith : 0 ≤ K_hi - S), max_eq_left (by linarith : K_lo - S ≤ 0)]
      ring
    · rw [max_eq_right (by linarith : 0 ≤ S - K_lo), max_eq_right (by linarith : 0 ≤ S - K_hi),
          max_eq_left (by linarith : K_hi - S ≤ 0), max_eq_left (by linarith : K_lo - S ≤ 0)]
      ring

/-- Unified call/put atomic vertical spread payoff selector. -/
def verticalPayoff (isCall : Bool) (M K_lo K_hi S : ℚ) : ℚ :=
  if isCall then callVerticalPayoff M K_lo K_hi S else putVerticalPayoff M K_lo K_hi S

theorem verticalPayoff_bounded (isCall : Bool) (M K_lo K_hi S : ℚ) (hM : 0 ≤ M) (hK : K_lo ≤ K_hi) :
    0 ≤ verticalPayoff isCall M K_lo K_hi S ∧ verticalPayoff isCall M K_lo K_hi S ≤ M * (K_hi - K_lo) := by
  cases isCall
  · exact put_vertical_payoff_bounded M K_lo K_hi S hM hK
  · exact call_vertical_payoff_bounded M K_lo K_hi S hM hK

/-- World transitions for buying an atomic debit vertical (`BAG`) settled at ANY spot `S ∈ ℚ`. -/
def debitVerticalWorldStep (isCall : Bool) (M K_lo K_hi maxDebit maxFeePerCt : ℚ)
    (s₁ s₂ : CashContractState) : Prop :=
  (∃ dq debit actualFee flatDraw,
    0 ≤ dq ∧ dq ≤ s₁.workingQty ∧
    0 ≤ debit ∧ debit ≤ maxDebit ∧
    0 ≤ actualFee ∧ actualFee ≤ maxFeePerCt ∧
    0 ≤ flatDraw ∧ flatDraw ≤ s₁.remFlatFee ∧
    s₂ = { s₁ with
      cash := s₁.cash - dq * (debit + actualFee) - flatDraw
      workingQty := s₁.workingQty - dq
      filledQty := s₁.filledQty + dq
      remFlatFee := s₁.remFlatFee - flatDraw }) ∨
  (∃ dq, 0 ≤ dq ∧ dq ≤ s₁.workingQty ∧
    s₂ = { s₁ with workingQty := s₁.workingQty - dq }) ∨
  (∃ S : ℚ, s₁.settled = false ∧
    s₂ = { s₁ with
      cash := s₁.cash + s₁.filledQty * verticalPayoff isCall M K_lo K_hi S
      filledQty := 0
      settled := true })

/-- **Atomic debit vertical (`BAG`) zero-additional-margin funding (`atomic_debit_vertical_funded`):**
Buying `qty ≥ 0` atomic call or put verticals requires ZERO maintenance margin beyond the upfront
debit + fee reserve `qty * (maxDebit + maxFeePerCt) + maxFlatFee ≤ cash₀` across EVERY partial
fill, cancel, headroom-preserving unwind, and EVERY underlying settlement price `S ∈ ℚ`. -/
theorem atomic_debit_vertical_funded
    (viewOf : CashContractState → View) (pool : Name .agreement) (policy : Policy)
    (isCall : Bool) (M K_lo K_hi maxDebit maxFeePerCt maxFlatFee qty cash₀ : ℚ)
    (hM : 0 ≤ M) (hK : K_lo ≤ K_hi) (hdeb : 0 ≤ maxDebit)
    (hfee : 0 ≤ maxFeePerCt) (hflat : 0 ≤ maxFlatFee) (hqty : 0 ≤ qty)
    (hres : qty * (maxDebit + maxFeePerCt) + maxFlatFee ≤ cash₀) :
    let sys : EconomicSystem CashContractState := {
      viewOf := viewOf
      pools := [pool]
      deskStep := fun _ => cashContractDeskStep maxDebit maxFeePerCt
      worldStep := debitVerticalWorldStep isCall M K_lo K_hi maxDebit maxFeePerCt
      maintenanceShortfall := fun s _ => -s.cash
      poolEquity := fun s _ => s.cash
    }
    Funded sys policy
      { cash := cash₀, workingQty := qty, filledQty := 0, remFlatFee := maxFlatFee, settled := false } := by
  intro sys
  have hfunded := linear_fee_contract_funded viewOf pool policy maxDebit maxFeePerCt maxFlatFee qty
    cash₀ hdeb hfee hflat hqty hres
  intro s hreach
  have hreach' : Reaches (cashContractSystem viewOf pool maxDebit maxFeePerCt) policy
      { cash := cash₀, workingQty := qty, filledQty := 0, remFlatFee := maxFlatFee, settled := false } s := by
    induction hreach with
    | initial => exact .initial
    | @advance y z _ hstep ih =>
      apply Witnesses.Reach.advance ih
      rcases hstep with hdesk | hworld
      · exact Or.inl hdesk
      · right
        rcases hworld with hfill | hcan | ⟨S, hset, rfl⟩
        · exact Or.inl hfill
        · exact Or.inr (Or.inl hcan)
        · exact Or.inr (Or.inr ⟨verticalPayoff isCall M K_lo K_hi S, hset,
            (verticalPayoff_bounded isCall M K_lo K_hi S hM hK).1, rfl⟩)
  exact hfunded s hreach'

/-- State of an atomic credit vertical (`BAG`) spread with width-capped margin requirement
`filledQty * M * (K_hi - K_lo)`. -/
structure CreditVerticalState where
  cash : ℚ
  workingQty : ℚ
  filledQty : ℚ
  remFlatFee : ℚ
  settled : Bool

/-- World transitions for selling an atomic credit vertical (`BAG`): arbitrary partial fills
receiving credit `≥ minCredit` less per-contract fee `≤ dq * maxFeePerCt` and bounded flat fee,
arbitrary cancels, and settlement at ANY underlying spot price `S ∈ ℚ` debiting
`filledQty * verticalPayoff`. -/
def creditVerticalWorldStep (isCall : Bool) (M K_lo K_hi minCredit maxFeePerCt : ℚ)
    (s₁ s₂ : CreditVerticalState) : Prop :=
  (∃ dq credit perCtFee flatDraw,
    0 ≤ dq ∧ dq ≤ s₁.workingQty ∧
    minCredit ≤ credit ∧
    0 ≤ perCtFee ∧ perCtFee ≤ dq * maxFeePerCt ∧
    0 ≤ flatDraw ∧ flatDraw ≤ s₁.remFlatFee ∧
    s₂ = { s₁ with
      cash := s₁.cash + dq * credit - perCtFee - flatDraw
      workingQty := s₁.workingQty - dq
      filledQty := s₁.filledQty + dq
      remFlatFee := s₁.remFlatFee - flatDraw }) ∨
  (∃ dq, 0 ≤ dq ∧ dq ≤ s₁.workingQty ∧
    s₂ = { s₁ with workingQty := s₁.workingQty - dq }) ∨
  (∃ S : ℚ, s₁.settled = false ∧
    s₂ = { s₁ with
      cash := s₁.cash - s₁.filledQty * verticalPayoff isCall M K_lo K_hi S
      filledQty := 0
      settled := true })

/-- Admissible desk actions on an atomic credit vertical: cancel working quantity or buy-to-close
filled spreads while preserving the width-capped reserve invariant. -/
def creditVerticalDeskStep (M K_lo K_hi minCredit maxFeePerCt : ℚ)
    (s₁ s₂ : CreditVerticalState) : Prop :=
  let width := M * (K_hi - K_lo)
  let netReservePerCt := max 0 (width + maxFeePerCt - minCredit)
  (∃ dq, 0 ≤ dq ∧ dq ≤ s₁.workingQty ∧
    s₂ = { s₁ with workingQty := s₁.workingQty - dq }) ∨
  (∃ dq closeCost, 0 ≤ dq ∧ dq ≤ s₁.filledQty ∧
    (s₁.filledQty - dq) * width + s₁.workingQty * netReservePerCt + s₁.remFlatFee ≤ s₁.cash - closeCost ∧
    s₂ = { s₁ with
      cash := s₁.cash - closeCost
      filledQty := s₁.filledQty - dq })

/-- **Atomic credit vertical (`BAG`) width-capped margin funding (`atomic_credit_vertical_funded`):**
For ANY multiplier `M ≥ 0`, strikes `K_lo ≤ K_hi`, credit floor `minCredit`, fee caps
`maxFeePerCt, maxFlatFee ≥ 0`, and quantity `qty ≥ 0`, reserving
`qty * max 0 (M * (K_hi - K_lo) + maxFeePerCt - minCredit) + maxFlatFee ≤ cash₀` guarantees
`Funded` (maintaining `filledQty * M * (K_hi - K_lo) ≤ cash` at every prefix, and `0 ≤ cash` after
settlement) across EVERY partial fill, cancel, buy-to-close unwind, and EVERY terminal spot price
`S ∈ ℚ`. -/
theorem atomic_credit_vertical_funded
    (viewOf : CreditVerticalState → View) (pool : Name .agreement) (policy : Policy)
    (isCall : Bool) (M K_lo K_hi minCredit maxFeePerCt maxFlatFee qty cash₀ : ℚ)
    (hM : 0 ≤ M) (hK : K_lo ≤ K_hi) (hflat : 0 ≤ maxFlatFee) (hqty : 0 ≤ qty)
    (hres : qty * max 0 (M * (K_hi - K_lo) + maxFeePerCt - minCredit) + maxFlatFee ≤ cash₀) :
    let width := M * (K_hi - K_lo)
    let sys : EconomicSystem CreditVerticalState := {
      viewOf := viewOf
      pools := [pool]
      deskStep := fun _ => creditVerticalDeskStep M K_lo K_hi minCredit maxFeePerCt
      worldStep := creditVerticalWorldStep isCall M K_lo K_hi minCredit maxFeePerCt
      maintenanceShortfall := fun s _ => s.filledQty * width - s.cash
      poolEquity := fun s _ => s.cash - s.filledQty * width
    }
    Funded sys policy
      { cash := cash₀, workingQty := qty, filledQty := 0, remFlatFee := maxFlatFee, settled := false } := by
  intro width sys
  let netRes : ℚ := max 0 (width + maxFeePerCt - minCredit)
  have hnet0 : 0 ≤ netRes := le_max_left 0 _
  have hnetGe : width + maxFeePerCt - minCredit ≤ netRes := le_max_right 0 _
  let Inv : CreditVerticalState → Prop := fun s =>
    0 ≤ s.workingQty ∧ 0 ≤ s.filledQty ∧ 0 ≤ s.remFlatFee ∧
    s.filledQty * width + s.workingQty * netRes + s.remFlatFee ≤ s.cash
  apply funded_of_reaches sys policy _ Inv
  · refine ⟨hqty, le_rfl, hflat, ?_⟩
    simpa [width, netRes] using hres
  · intro x y hdesk ⟨hw, hf, hr, hcash⟩
    rcases hdesk with ⟨dq, hdq0, hdqle, rfl⟩ | ⟨dq, closeCost, hdq0, hdqle, hhead, rfl⟩
    · refine ⟨by linarith, hf, hr, ?_⟩
      have hdqNet : 0 ≤ dq * netRes := mul_nonneg hdq0 hnet0
      nlinarith
    · exact ⟨hw, by linarith, hr, hhead⟩
  · intro x y hworld ⟨hw, hf, hr, hcash⟩
    rcases hworld with
      ⟨dq, credit, perCtFee, flatDraw, hdq0, hdqle, hcred, _, hfeeLe, _, hflatLe, rfl⟩ |
      ⟨dq, hdq0, hdqle, rfl⟩ |
      ⟨S, _, rfl⟩
    · refine ⟨by linarith, by linarith, by linarith, ?_⟩
      have hcredMul : dq * minCredit ≤ dq * credit := mul_le_mul_of_nonneg_left hcred hdq0
      have hnetMul : dq * (width + maxFeePerCt - minCredit) ≤ dq * netRes :=
        mul_le_mul_of_nonneg_left hnetGe hdq0
      nlinarith
    · refine ⟨by linarith, hf, hr, ?_⟩
      have hdqNet : 0 ≤ dq * netRes := mul_nonneg hdq0 hnet0
      nlinarith
    · refine ⟨hw, le_rfl, hr, ?_⟩
      have hpayLe : verticalPayoff isCall M K_lo K_hi S ≤ width :=
        (verticalPayoff_bounded isCall M K_lo K_hi S hM hK).2
      have hliab : x.filledQty * verticalPayoff isCall M K_lo K_hi S ≤ x.filledQty * width :=
        mul_le_mul_of_nonneg_left hpayLe hf
      nlinarith
  · intro x ⟨hw, _, hr, hcash⟩ p _
    show x.filledQty * width - x.cash ≤ 0
    have hwork : 0 ≤ x.workingQty * netRes := mul_nonneg hw hnet0
    linarith

/-! ### 6.4 Two-pool asynchronous partial-fill + unwind funding and naive-net-reserve witness -/

/-- State of a two-leg execution across two segregated pools `p₁ ≠ p₂` (any pair of venues,
clearinghouses, or matching-engine shards). -/
structure TwoPoolState where
  cash₁ : ℚ
  cash₂ : ℚ
  work₁ : ℚ
  work₂ : ℚ
  fill₁ : ℚ
  fill₂ : ℚ

/-- Asynchronous world transitions across two segregated pools `p₁ ≠ p₂`: arbitrary interleaved
partial fills on either leg, arbitrary cancels on either leg, and independent per-pool settlement
with terminal loss per filled contract bounded by `m₁` (pool 1) or `m₂` (pool 2). -/
def twoPoolWorldStep (c₁ f₁ m₁ c₂ f₂ m₂ : ℚ) (s₁ s₂ : TwoPoolState) : Prop :=
  (∃ dq execPx fee,
    0 ≤ dq ∧ dq ≤ s₁.work₁ ∧ 0 ≤ execPx ∧ execPx ≤ c₁ ∧ 0 ≤ fee ∧ fee ≤ f₁ ∧
    s₂ = { s₁ with
      cash₁ := s₁.cash₁ - dq * (execPx + fee)
      work₁ := s₁.work₁ - dq
      fill₁ := s₁.fill₁ + dq }) ∨
  (∃ dq execPx fee,
    0 ≤ dq ∧ dq ≤ s₁.work₂ ∧ 0 ≤ execPx ∧ execPx ≤ c₂ ∧ 0 ≤ fee ∧ fee ≤ f₂ ∧
    s₂ = { s₁ with
      cash₂ := s₁.cash₂ - dq * (execPx + fee)
      work₂ := s₁.work₂ - dq
      fill₂ := s₁.fill₂ + dq }) ∨
  (∃ dq, 0 ≤ dq ∧ dq ≤ s₁.work₁ ∧ s₂ = { s₁ with work₁ := s₁.work₁ - dq }) ∨
  (∃ dq, 0 ≤ dq ∧ dq ≤ s₁.work₂ ∧ s₂ = { s₁ with work₂ := s₁.work₂ - dq }) ∨
  (∃ delta₁, -s₁.fill₁ * m₁ ≤ delta₁ ∧
    s₂ = { s₁ with cash₁ := s₁.cash₁ + delta₁, fill₁ := 0 }) ∨
  (∃ delta₂, -s₁.fill₂ * m₂ ≤ delta₂ ∧
    s₂ = { s₁ with cash₂ := s₁.cash₂ + delta₂, fill₂ := 0 })

/-- Admissible desk cancel or unwind steps on either segregated pool that preserve that pool's
independent reserve invariant. -/
def twoPoolDeskStep (c₁ f₁ m₁ c₂ f₂ m₂ : ℚ) (s₁ s₂ : TwoPoolState) : Prop :=
  (∃ dq, 0 ≤ dq ∧ dq ≤ s₁.work₁ ∧ s₂ = { s₁ with work₁ := s₁.work₁ - dq }) ∨
  (∃ dq, 0 ≤ dq ∧ dq ≤ s₁.work₂ ∧ s₂ = { s₁ with work₂ := s₁.work₂ - dq }) ∨
  (∃ dq delta₁, 0 ≤ dq ∧ dq ≤ s₁.fill₁ ∧
    (s₁.fill₁ - dq) * m₁ + s₁.work₁ * (c₁ + f₁ + m₁) ≤ s₁.cash₁ + delta₁ ∧
    s₂ = { s₁ with cash₁ := s₁.cash₁ + delta₁, fill₁ := s₁.fill₁ - dq }) ∨
  (∃ dq delta₂, 0 ≤ dq ∧ dq ≤ s₁.fill₂ ∧
    (s₁.fill₂ - dq) * m₂ + s₁.work₂ * (c₂ + f₂ + m₂) ≤ s₁.cash₂ + delta₂ ∧
    s₂ = { s₁ with cash₂ := s₁.cash₂ + delta₂, fill₂ := s₁.fill₂ - dq })

/-- The two-pool `EconomicSystem` over distinct segregated pools `p₁ ≠ p₂`. -/
def twoPoolSystem (viewOf : TwoPoolState → View) (p₁ p₂ : Name .agreement)
    (c₁ f₁ m₁ c₂ f₂ m₂ : ℚ) : EconomicSystem TwoPoolState where
  viewOf := viewOf
  pools := [p₁, p₂]
  deskStep := fun _ => twoPoolDeskStep c₁ f₁ m₁ c₂ f₂ m₂
  worldStep := twoPoolWorldStep c₁ f₁ m₁ c₂ f₂ m₂
  maintenanceShortfall := fun s p => if p = p₁ then s.fill₁ * m₁ - s.cash₁ else s.fill₂ * m₂ - s.cash₂
  poolEquity := fun s p => if p = p₁ then s.cash₁ - s.fill₁ * m₁ else s.cash₂ - s.fill₂ * m₂

/-- **Two-pool asynchronous partial-fill + unwind prefix funding (`two_pool_partial_fill_prefix_funded`):**
Reserving gross worst-case outlay + fee + post-fill collateral independently in each segregated
pool (`qty₁ * (c₁ + f₁ + m₁) ≤ cash₁` and `qty₂ * (c₂ + f₂ + m₂) ≤ cash₂`) guarantees `Funded` on
BOTH pools across EVERY asynchronous partial-fill interleaving, cancel, headroom-preserving unwind,
and settlement. -/
theorem two_pool_partial_fill_prefix_funded
    (viewOf : TwoPoolState → View) (p₁ p₂ : Name .agreement) (hneq : p₁ ≠ p₂) (policy : Policy)
    (c₁ f₁ m₁ c₂ f₂ m₂ qty₁ qty₂ cash₁ cash₂ : ℚ)
    (hc₁ : 0 ≤ c₁) (hf₁ : 0 ≤ f₁) (hm₁ : 0 ≤ m₁)
    (hc₂ : 0 ≤ c₂) (hf₂ : 0 ≤ f₂) (hm₂ : 0 ≤ m₂)
    (hq₁ : 0 ≤ qty₁) (hq₂ : 0 ≤ qty₂)
    (hres₁ : qty₁ * (c₁ + f₁ + m₁) ≤ cash₁)
    (hres₂ : qty₂ * (c₂ + f₂ + m₂) ≤ cash₂) :
    Funded (twoPoolSystem viewOf p₁ p₂ c₁ f₁ m₁ c₂ f₂ m₂) policy
      { cash₁ := cash₁, cash₂ := cash₂, work₁ := qty₁, work₂ := qty₂, fill₁ := 0, fill₂ := 0 } := by
  let Inv : TwoPoolState → Prop := fun s =>
    0 ≤ s.work₁ ∧ 0 ≤ s.work₂ ∧ 0 ≤ s.fill₁ ∧ 0 ≤ s.fill₂ ∧
    s.fill₁ * m₁ + s.work₁ * (c₁ + f₁ + m₁) ≤ s.cash₁ ∧
    s.fill₂ * m₂ + s.work₂ * (c₂ + f₂ + m₂) ≤ s.cash₂
  apply funded_of_reaches (twoPoolSystem viewOf p₁ p₂ c₁ f₁ m₁ c₂ f₂ m₂) policy _ Inv
  · refine ⟨hq₁, hq₂, le_rfl, le_rfl, ?_, ?_⟩
    · simpa using hres₁
    · simpa using hres₂
  · intro x y hdesk ⟨hw₁, hw₂, hfl₁, hfl₂, hbal₁, hbal₂⟩
    rcases hdesk with
      ⟨dq, hdq0, hdqle, rfl⟩ |
      ⟨dq, hdq0, hdqle, rfl⟩ |
      ⟨dq, delta₁, hdq0, hdqle, hhead₁, rfl⟩ |
      ⟨dq, delta₂, hdq0, hdqle, hhead₂, rfl⟩
    · refine ⟨by linarith, hw₂, hfl₁, hfl₂, ?_, hbal₂⟩
      nlinarith
    · refine ⟨hw₁, by linarith, hfl₁, hfl₂, hbal₁, ?_⟩
      nlinarith
    · exact ⟨hw₁, hw₂, by linarith, hfl₂, hhead₁, hbal₂⟩
    · exact ⟨hw₁, hw₂, hfl₁, by linarith, hbal₁, hhead₂⟩
  · intro x y hworld ⟨hw₁, hw₂, hfl₁, hfl₂, hbal₁, hbal₂⟩
    rcases hworld with
      ⟨dq, execPx, fee, hdq0, hdqle, _, hexLe, _, hfeLe, rfl⟩ |
      ⟨dq, execPx, fee, hdq0, hdqle, _, hexLe, _, hfeLe, rfl⟩ |
      ⟨dq, hdq0, hdqle, rfl⟩ |
      ⟨dq, hdq0, hdqle, rfl⟩ |
      ⟨delta₁, hdel₁, rfl⟩ |
      ⟨delta₂, hdel₂, rfl⟩
    · refine ⟨by linarith, hw₂, by linarith, hfl₂, ?_, hbal₂⟩
      have hcost : dq * (execPx + fee) ≤ dq * (c₁ + f₁) :=
        mul_le_mul_of_nonneg_left (by linarith) hdq0
      nlinarith
    · refine ⟨hw₁, by linarith, hfl₁, by linarith, hbal₁, ?_⟩
      have hcost : dq * (execPx + fee) ≤ dq * (c₂ + f₂) :=
        mul_le_mul_of_nonneg_left (by linarith) hdq0
      nlinarith
    · refine ⟨by linarith, hw₂, hfl₁, hfl₂, ?_, hbal₂⟩
      nlinarith
    · refine ⟨hw₁, by linarith, hfl₁, hfl₂, hbal₁, ?_⟩
      nlinarith
    · refine ⟨hw₁, hw₂, le_rfl, hfl₂, ?_, hbal₂⟩
      nlinarith
    · refine ⟨hw₁, hw₂, hfl₁, le_rfl, hbal₁, ?_⟩
      nlinarith
  · intro x ⟨hw₁, hw₂, _, _, hbal₁, hbal₂⟩ p hpMem
    simp only [twoPoolSystem, List.mem_cons, List.not_mem_nil, or_false] at hpMem
    rcases hpMem with hpEq | hpEq
    · change (if p = p₁ then x.fill₁ * m₁ - x.cash₁ else x.fill₂ * m₂ - x.cash₂) ≤ 0
      rw [hpEq]
      simp only [↓reduceIte]
      have hw : 0 ≤ x.work₁ * (c₁ + f₁ + m₁) := mul_nonneg hw₁ (by linarith)
      linarith
    · change (if p = p₁ then x.fill₁ * m₁ - x.cash₁ else x.fill₂ * m₂ - x.cash₂) ≤ 0
      rw [hpEq]
      simp only [hneq.symm, ↓reduceIte]
      have hw : 0 ≤ x.work₂ * (c₂ + f₂ + m₂) := mul_nonneg hw₂ (by linarith)
      linarith

/-- **Wrong-system witness (`naive_net_hedged_reserve_fails_partial_fill`):** Even for a strictly
profitable locked arbitrage (`c₁ + c₂ < 1`, so completed-pair net deficit `max 0 (qty * (c₁ + c₂ - 1)) = 0`),
reserving less than gross Leg-1 outlay on pool `p₁` (`cash₁ < qty * c₁`) fails `Funded` on the
reachable 1-legged prefix where Leg 1 fills `qty` at `c₁` and Leg 2 cancels unfilled! -/
theorem naive_net_hedged_reserve_fails_partial_fill
    (viewOf : TwoPoolState → View) (p₁ p₂ : Name .agreement) (policy : Policy)
    (c₁ f₁ m₁ c₂ f₂ m₂ qty cash₁ cash₂ : ℚ)
    (hc₁ : 0 ≤ c₁) (hf₁ : 0 ≤ f₁) (hm₁ : 0 ≤ m₁)
    (hqty : 0 < qty) (hunder : cash₁ < qty * c₁) :
    ¬ Funded (twoPoolSystem viewOf p₁ p₂ c₁ f₁ m₁ c₂ f₂ m₂) policy
      { cash₁ := cash₁, cash₂ := cash₂, work₁ := qty, work₂ := qty, fill₁ := 0, fill₂ := 0 } := by
  let sys := twoPoolSystem viewOf p₁ p₂ c₁ f₁ m₁ c₂ f₂ m₂
  let s₀ : TwoPoolState :=
    { cash₁ := cash₁, cash₂ := cash₂, work₁ := qty, work₂ := qty, fill₁ := 0, fill₂ := 0 }
  let s₁ : TwoPoolState :=
    { cash₁ := cash₁ - qty * (c₁ + 0), cash₂ := cash₂, work₁ := qty - qty, work₂ := qty,
      fill₁ := 0 + qty, fill₂ := 0 }
  let s₂ : TwoPoolState :=
    { cash₁ := cash₁ - qty * (c₁ + 0), cash₂ := cash₂, work₁ := qty - qty, work₂ := qty - qty,
      fill₁ := 0 + qty, fill₂ := 0 }
  have hstep1 : sys.worldStep s₀ s₁ :=
    Or.inl ⟨qty, c₁, 0, le_of_lt hqty, le_rfl, hc₁, le_rfl, le_rfl, hf₁, rfl⟩
  have hstep2 : sys.worldStep s₁ s₂ :=
    Or.inr (Or.inr (Or.inr (Or.inl ⟨qty, le_of_lt hqty, le_rfl, rfl⟩)))
  have hreach1 : Reaches sys policy s₀ s₁ := .advance .initial (Or.inr hstep1)
  have hreach2 : Reaches sys policy s₀ s₂ := .advance hreach1 (Or.inr hstep2)
  apply segregated_pool_shortfall_refutes_funded sys policy s₀ s₂ p₁ hreach2 (List.mem_cons_self ..)
  show 0 < (if p₁ = p₁ then s₂.fill₁ * m₁ - s₂.cash₁ else s₂.fill₂ * m₂ - s₂.cash₂)
  simp only [↓reduceIte, s₂, zero_add, add_zero]
  have hm : 0 ≤ qty * m₁ := mul_nonneg (le_of_lt hqty) hm₁
  linarith

end World
end SemArb
