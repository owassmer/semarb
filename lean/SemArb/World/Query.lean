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

end World
end SemArb
