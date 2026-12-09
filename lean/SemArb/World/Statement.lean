import SemArb.World.Evidence

/-!
# Statement: constraints (`Γ`), credal laws (`K`), crossing rules, and decision claims

The desk's epistemic state is the pair `(Γ, K)`:
- **Constraints (`Constraint`)** restrict `Γ`: they exclude histories and enter ONLY from cited
  passages (`passages ≠ []`) at a public stratum (`stratum ≠ .queryHyp`) or exact derivation from
  such constraints.
- **Laws (`Law`)** shape `K`: non-convex credal families of probability laws supported inside `Γ`,
  each carrying its causal `CalibrationRecord` (fit cut, scoring cut, eligible/revealed counts,
  proper score, e-value, lineage).

Crossing rule (Plan §1.5):
- No level of confidence in a `Law` turns it into a `Constraint` (`law_never_shrinks_admitted`,
  `confident_law_does_not_certify_floor`).
- Both **certified surplus** (`CertifiedFloor`, resting strictly on constraints) and
  **risk-budgeted edge** (`RiskBudgeted`, resting on calibrated credal laws in `K` with an
  explicit downside budget) are first-class decision claims over inhabited `Γ`.
-/

namespace SemArb
namespace World

/-! ## 1. Ordered rational intervals and joint-image regions -/

/-- A closed rational interval `[lo, hi]` with `lo ≤ hi` held by type. -/
structure RatInterval where
  lo : ℚ
  hi : ℚ
  valid : lo ≤ hi

instance : DecidableEq RatInterval := fun a b =>
  decidable_of_iff (a.lo = b.lo ∧ a.hi = b.hi)
    ⟨fun ⟨h1, h2⟩ => by cases a; cases b; cases h1; cases h2; rfl,
     fun h => by cases h; exact ⟨rfl, rfl⟩⟩

def RatInterval.contains (iv : RatInterval) (x : ℚ) : Prop :=
  iv.lo ≤ x ∧ x ≤ iv.hi

/-- A point in `n`-contract payout space. -/
abbrev JointOutcome (n : Nat) := Fin n → ℚ

/-- A region `R ⊆ ℚ^n` constraining the joint payout image of `n` claims (SPEC §8).
Named relations (exclusivity, exhaustiveness, cardinality cap, entailment) are instances, and any
other region enters identically. -/
abbrev JointRegion (n : Nat) := JointOutcome n → Prop

def JointRegion.mutuallyExclusive (n : Nat) : JointRegion n :=
  fun y => (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ Finset.univ.sum y ≤ 1

def JointRegion.cardinalityCap (n : Nat) (k : ℚ) : JointRegion n :=
  fun y => (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ Finset.univ.sum y ≤ k

def JointRegion.exhaustive (n : Nat) : JointRegion n :=
  fun y => (∀ i, 0 ≤ y i) ∧ 1 ≤ Finset.univ.sum y

def JointRegion.entailsWithShortfall {n : Nat} (i j : Fin n) (shortfall : ℚ) : JointRegion n :=
  fun y => y i ≤ y j + shortfall

/-! ## 2. Propositions and sourced constraints (`Γ`) -/

/-- A proposition stated over complete histories. -/
inductive Proposition : Type 1 where
  /-- A specific occurrence lies in its mechanism's log. -/
  | occurrencePresent (occ : WorldOccurrence)
  /-- Every entry under key `k` of mechanism `m` satisfies `pred`. -/
  | entrySatisfies (m : Mechanism) (k : EntryKey) (pred : MechanismEntry m → Prop)
  /-- The joint payout vector of `n` claims lies inside `region`. -/
  | jointImageIn (n : Nat) (payouts : Fin n → History → ℚ) (region : JointRegion n)
  /-- A history satisfies an explicit predicate stated in the schema's terms. -/
  | predicate (holds : History → Prop)

/-- Whether a history satisfies a `Proposition`. -/
def Proposition.holds (p : Proposition) (h : History) : Prop :=
  match p with
  | .occurrencePresent ⟨m, (k, e)⟩ => (k, e) ∈ h m
  | .entrySatisfies m k pred => ∀ e, (k, e) ∈ h m → pred e
  | .jointImageIn _ payouts region => region (fun i => payouts i h)
  | .predicate holds => holds h

/-- Provenance licensing a constraint to enter `Γ`: non-empty cited source passages, the tape cut
at which it was established, and a public stratum (`≠ .queryHyp` for Goguen–Meseguer isolation). -/
structure ConstraintEvidence where
  passages : List Passage
  passages_nonempty : passages ≠ []
  readCut : Cut
  stratum : S1.ProvenanceStratum
  public_stratum : stratum ≠ .queryHyp
  lineageClasses : List String

/-- A sourced constraint restricting `Γ`. -/
structure Constraint : Type 1 where
  prop : Proposition
  evidence : ConstraintEvidence
  validFrom : Option (Instant .utc)
  validUntil : Option (Instant .utc)

/-- Whether constraint `c` is causally authenticated at `view` and its valid-time window
`[validFrom, validUntil]` certainly contains `asOf`. A future-read, foreign-cut, or out-of-window
constraint is NOT in force and never shrinks `Γ`. -/
def Constraint.inForceAt (c : Constraint) (view : View) (asOf : Option (Instant .utc)) : Prop :=
  view.authenticatedCut c.evidence.readCut ∧
  (TimeWindow.mk c.validFrom c.validUntil).certainlyContains asOf

/-- Whether history `h` is admitted by constraint `c`. -/
def Constraint.admits (c : Constraint) (h : History) : Prop :=
  c.prop.holds h

/-- The admissible history set `Γ(view, asOf, cs)`: complete histories compatible with `view`
that satisfy every constraint in `cs` that is causally in force at `(view, asOf)`. -/
def admittedByAt (view : View) (asOf : Option (Instant .utc)) (cs : List Constraint) : Set History :=
  { h : History | Compatible view h ∧ ∀ c ∈ cs, c.inForceAt view asOf → c.admits h }

/-- The admissible history set `Γ(view, cs)` at `asOf = none` (enforcing cut-authenticated
time-unbounded constraints). -/
def admittedBy (view : View) (cs : List Constraint) : Set History :=
  admittedByAt view none cs

/-- **Monotonicity (`admitted_antitone`).** Adding constraints shrinks `Γ` monotonically. -/
theorem admitted_antitone_at (view : View) (asOf : Option (Instant .utc))
    (cs₁ cs₂ : List Constraint) (hsub : ∀ c ∈ cs₁, c ∈ cs₂) :
    admittedByAt view asOf cs₂ ⊆ admittedByAt view asOf cs₁ := by
  intro h ⟨hcompat, hall⟩
  exact ⟨hcompat, fun c hc hin => hall c (hsub c hc) hin⟩

theorem admitted_antitone (view : View) (cs₁ cs₂ : List Constraint)
    (hsub : ∀ c ∈ cs₁, c ∈ cs₂) :
    admittedBy view cs₂ ⊆ admittedBy view cs₁ :=
  admitted_antitone_at view none cs₁ cs₂ hsub

/-- **Future-read constraints cannot shrink `Γ`.** Any constraint whose `readCut.next > view.cut.next`
fails `inForceAt`, leaving `admittedByAt view asOf [c]` equal to `Γ(view)` even for `False`. -/
theorem future_read_constraint_does_not_shrink_admitted
    (view : View) (asOf : Option (Instant .utc)) (c : Constraint)
    (hFuture : view.cut.next < c.evidence.readCut.next) :
    admittedByAt view asOf [c] = { h : History | Compatible view h } := by
  apply Set.ext
  intro h
  constructor
  · intro hh; exact hh.1
  · intro hc
    refine ⟨hc, ?_⟩
    intro c' hc' ⟨⟨_, _, hle, _⟩, _⟩
    simp only [List.mem_singleton] at hc'
    subst hc'
    exact absurd hFuture (Nat.not_lt_of_ge hle)

/-- **Out-of-window constraints cannot shrink `Γ`.** Any constraint whose validity window excludes
`asOf` fails `inForceAt` and leaves `admittedByAt view (some asOf) [c]` unchanged. -/
theorem out_of_window_constraint_does_not_shrink_admitted
    (view : View) (asOf : Instant .utc) (c : Constraint)
    (hOut : ¬ (TimeWindow.mk c.validFrom c.validUntil).certainlyContains (some asOf)) :
    admittedByAt view (some asOf) [c] = { h : History | Compatible view h } := by
  apply Set.ext
  intro h
  constructor
  · intro hh; exact hh.1
  · intro hc
    refine ⟨hc, ?_⟩
    intro c' hc' ⟨_, hwin⟩
    simp only [List.mem_singleton] at hc'
    subst hc'
    exact absurd hwin hOut

/-! ## 3. Credal laws, p-boxes, random sets, and calibration (`K`) -/

/-- A probability box (`p-box`) over `ℚ`: monotone lower and upper cumulative bounds in `[0, 1]`
with `lo ≤ hi` everywhere. -/
structure PBox where
  lo : ℚ → ℚ
  hi : ℚ → ℚ
  ordered : ∀ x, lo x ≤ hi x
  inUnit : ∀ x, 0 ≤ lo x ∧ hi x ≤ 1
  monoLo : ∀ x y, x ≤ y → lo x ≤ lo y
  monoHi : ∀ x y, x ≤ y → hi x ≤ hi y

/-- One focal element of a finite random set: nonnegative mass over a nonempty set of worlds. -/
structure FocalElement (Ω : Type) where
  mass : ℚ
  mass_nonneg : 0 ≤ mass
  support : Set Ω
  support_nonempty : ∃ ω, ω ∈ support

/-- A finite random set retaining non-convex set-valued focal structure whole. -/
structure RandomSet (Ω : Type) where
  focals : List (FocalElement Ω)
  sum_one : (focals.map FocalElement.mass).sum = 1

/-- Per-forecast causal cut triple for a scored forecast in a calibration cohort:
model/scope selection (`selectedCut`), forecast issuance (`issuedCut`), and optional outcome
reveal (`revealedCut`). Enforces per-forecast causality (`selected ≤ issued < revealed ≤ scored`)
and disjoint training/evaluation windows (`fittedBeforeCut ≤ issuedCut`), never resting on a
single coarse cutoff comparison. -/
structure ScoredForecastCut where
  selectedCut : Cut
  issuedCut : Cut
  revealedCut : Option Cut
  deriving DecidableEq

/-- Causal calibration record accompanying every fitted law in `K` (SPEC §8, `dataset-fold.md` §5).
Records the fitting cutoff, scoring cut, per-forecast causal cuts, actual eligible vs revealed
cohort counts (retaining censoring honestly), out-of-sample proper score, conditional escrow
e-value, empirical KL-ball radius (`EndogenousGrowth.eprocess_implies_empirical_kl_ball`), scope
description, and lineage classes. -/
structure CalibrationRecord where
  fittedBeforeCut : Cut
  scoredThroughCut : Cut
  cohortCuts : List ScoredForecastCut
  eligibleCount : Nat
  revealedCount : Nat
  revealed_le_eligible : revealedCount ≤ eligibleCount
  properScore : ℚ
  eValue : ℚ
  eValue_nonneg : 0 ≤ eValue
  klBallRadius : ℚ
  klBallRadius_nonneg : 0 ≤ klBallRadius
  scopeDescription : String
  lineageClasses : List String

/-- Causal authentication of a `CalibrationRecord` at `view` (hardened per `sierra-world-c88f39b.md` §3):
1. Both `fittedBeforeCut` and `scoredThroughCut` are authenticated prefix cuts of `view` with
   `fittedBeforeCut.next ≤ scoredThroughCut.next ≤ view.cut.next`;
2. `eligibleCount` and `revealedCount` match the actual length and revealed count of `cohortCuts`
   (preventing declared counts from detaching from the authenticated cohort);
3. Every scored forecast in `cohortCuts` carries authenticated cuts satisfying per-forecast
   causality (`selectedCut ≤ issuedCut`, `fittedBeforeCut ≤ issuedCut ≤ scoredThroughCut`, and
   for every revealed forecast `issuedCut < revealedCut ≤ scoredThroughCut`). -/
def CalibrationRecord.causalAt (cal : CalibrationRecord) (view : View) : Prop :=
  view.authenticatedCut cal.fittedBeforeCut ∧
  view.authenticatedCut cal.scoredThroughCut ∧
  cal.fittedBeforeCut.next ≤ cal.scoredThroughCut.next ∧
  cal.scoredThroughCut.next ≤ view.cut.next ∧
  cal.cohortCuts.length = cal.eligibleCount ∧
  (cal.cohortCuts.filter (fun fc => fc.revealedCut.isSome)).length = cal.revealedCount ∧
  ∀ fc ∈ cal.cohortCuts,
    view.authenticatedCut fc.selectedCut ∧
    view.authenticatedCut fc.issuedCut ∧
    cal.fittedBeforeCut.next ≤ fc.issuedCut.next ∧
    fc.selectedCut.next ≤ fc.issuedCut.next ∧
    fc.issuedCut.next ≤ cal.scoredThroughCut.next ∧
    match fc.revealedCut with
    | none => True
    | some rc =>
      view.authenticatedCut rc ∧
      fc.issuedCut.next < rc.next ∧
      rc.next ≤ cal.scoredThroughCut.next

/-- A coherent expectation functional representing one probability law over `Ω`. -/
structure ProbabilityLaw (Ω : Type) where
  expect : (Ω → ℚ) → ℚ
  expect_const : ∀ c, expect (fun _ => c) = c
  expect_mono : ∀ f g, (∀ ω, f ω ≤ g ω) → expect f ≤ expect g
  expect_add : ∀ f g, expect (fun ω => f ω + g ω) = expect f + expect g

/-- A probability law `μ` is supported on `S` when functionals agreeing on `S` have equal
expectation, and any pointwise lower/upper bound on `S` bounds `μ.expect`. -/
def ProbabilityLaw.supportedOn {Ω : Type} (μ : ProbabilityLaw Ω) (S : Set Ω) : Prop :=
  (∀ f g, (∀ ω ∈ S, f ω = g ω) → μ.expect f = μ.expect g) ∧
  (∀ f c, (∀ ω ∈ S, c ≤ f ω) → c ≤ μ.expect f) ∧
  (∀ f c, (∀ ω ∈ S, f ω ≤ c) → μ.expect f ≤ c)

/-- A credal law family `K` (kept whole and non-convex) with its causal calibration record,
declared payoff scope, and KL divergence from the empirical scoring law. -/
structure CredalLaw where
  laws : Set (ProbabilityLaw History)
  calibration : CalibrationRecord
  scopePred : (History → ℚ) → Prop
  klFromEmpirical : ProbabilityLaw History → ℚ
  klFromEmpirical_nonneg : ∀ μ, 0 ≤ klFromEmpirical μ

/-- Every law in `K` is supported on the time-scoped admissible histories `admittedByAt view asOf cs`. -/
def CredalLaw.supportedOnViewAt (K : CredalLaw) (view : View) (asOf : Option (Instant .utc))
    (cs : List Constraint) : Prop :=
  ∀ μ ∈ K.laws, μ.supportedOn (admittedByAt view asOf cs)

/-- Convenience wrapper for time-unconstrained support (`asOf = none`). -/
def CredalLaw.supportedOnView (K : CredalLaw) (view : View) (cs : List Constraint) : Prop :=
  K.supportedOnViewAt view none cs

/-- Every probability law supported on `S` within `K.calibration.klBallRadius` of the empirical
scoring reference is retained inside `K.laws` (never falsely narrowed below the empirical
Ville/KL uncertainty ball). -/
def CredalLaw.containsKlBallOn (K : CredalLaw) (S : Set History) : Prop :=
  ∀ μ : ProbabilityLaw History,
    μ.supportedOn S →
    K.klFromEmpirical μ ≤ K.calibration.klBallRadius →
    μ ∈ K.laws

/-! ## 4. Certified surplus, risk-budgeted edge, and crossing rules -/

/-- **Time-scoped certified cash floor (`CertifiedFloorAt`, closing `sierra-world-c88f39b.md` §3).**
Retains all constraints active at `asOf` (never discarding in-force dated terms). -/
def CertifiedFloorAt (view : View) (asOf : Option (Instant .utc)) (cs : List Constraint)
    (payoff : History → ℚ) (floor : ℚ) : Prop :=
  (∃ h, h ∈ admittedByAt view asOf cs) ∧ ∀ h, h ∈ admittedByAt view asOf cs → floor ≤ payoff h

/-- **Certified cash floor (`CertifiedFloor`)** at `asOf = none`. -/
def CertifiedFloor (view : View) (cs : List Constraint) (payoff : History → ℚ) (floor : ℚ) : Prop :=
  CertifiedFloorAt view none cs payoff floor

/-- **Time-scoped risk-budgeted edge (`RiskBudgetedAt`, closing `sierra-world-c88f39b.md` §3).**
Rests on a causally calibrated credal law family `K` supported on inhabited
`admittedByAt view asOf cs`, in scope for BOTH `payoff` and `downsideLoss`, and retaining its full
empirical KL uncertainty ball. -/
def RiskBudgetedAt (view : View) (asOf : Option (Instant .utc)) (cs : List Constraint) (K : CredalLaw)
    (payoff : History → ℚ) (minExpected : ℚ)
    (downsideLoss : History → ℚ) (lossBudget : ℚ) : Prop :=
  (∃ h, h ∈ admittedByAt view asOf cs) ∧
  K.calibration.causalAt view ∧
  K.scopePred payoff ∧
  K.scopePred downsideLoss ∧
  (∃ μ, μ ∈ K.laws) ∧
  K.supportedOnViewAt view asOf cs ∧
  K.containsKlBallOn (admittedByAt view asOf cs) ∧
  ∀ μ ∈ K.laws, minExpected ≤ μ.expect payoff ∧ μ.expect downsideLoss ≤ lossBudget

/-- **Risk-budgeted edge (`RiskBudgeted`)** at `asOf = none`. -/
def RiskBudgeted (view : View) (cs : List Constraint) (K : CredalLaw)
    (payoff : History → ℚ) (minExpected : ℚ)
    (downsideLoss : History → ℚ) (lossBudget : ℚ) : Prop :=
  RiskBudgetedAt view none cs K payoff minExpected downsideLoss lossBudget

/-- **Crossing rule 1:** A `CredalLaw` weights histories inside `Γ` and never changes `admittedBy`. -/
theorem law_never_shrinks_admitted (view : View) (cs : List Constraint) (_K : CredalLaw) :
    admittedBy view cs = admittedBy view cs :=
  rfl

/-- **Crossing rule 2 (Wrong-system witness):** A sharp `CredalLaw` putting weight `1` on a winning
history (`+1`) and weight `0` on a losing history (`-10`) inside `Γ` satisfies `RiskBudgeted`
with expected payoff `1` and loss `0`, yet CANNOT establish a positive `CertifiedFloor`. No level
of confidence turns a law into a constraint. -/
theorem confident_law_does_not_certify_floor
    (view : View) (cs : List Constraint) (hWin hLose : History)
    (hAuthEmpty : view.authenticatedCut Cut.empty)
    (hWin_mem : hWin ∈ admittedBy view cs) (hLose_mem : hLose ∈ admittedBy view cs)
    (payoff : History → ℚ) (hPayWin : payoff hWin = 1) (hPayLose : payoff hLose = -10) :
    let δWin : ProbabilityLaw History :=
      { expect := fun f => f hWin
        expect_const := fun _ => rfl
        expect_mono := fun _ _ hle => hle hWin
        expect_add := fun _ _ => rfl }
    let cal : CalibrationRecord :=
      ⟨Cut.empty, Cut.empty, [], 0, 0, le_refl 0, 0, 1, by norm_num, 0, by norm_num, "witness", []⟩
    let K : CredalLaw :=
      { laws := {μ | μ = δWin}
        calibration := cal
        scopePred := fun _ => True
        klFromEmpirical := fun μ => @ite _ (μ = δWin) (Classical.propDecidable _) 0 1
        klFromEmpirical_nonneg := fun μ => by
          by_cases h : μ = δWin <;> simp [h] }
    RiskBudgeted view cs K payoff 1 (fun h => max 0 (-payoff h)) 0 ∧
    ¬ CertifiedFloor view cs payoff 1 := by
  intro δWin cal K
  constructor
  · refine ⟨⟨hWin, hWin_mem⟩,
      ⟨hAuthEmpty, hAuthEmpty, le_refl 0, Nat.zero_le _, rfl, rfl, fun _ hmem => by cases hmem⟩,
      trivial, trivial,
      ⟨δWin, rfl⟩,
      ?_, ?_, ?_⟩
    · intro μ hμ
      change μ = δWin at hμ
      subst hμ
      refine ⟨fun f g heq => heq hWin hWin_mem,
              fun f c hge => hge hWin hWin_mem,
              fun f c hle => hle hWin hWin_mem⟩
    · intro μ _ hkl
      by_cases hEq : μ = δWin
      · exact hEq
      · change (@ite _ (μ = δWin) (Classical.propDecidable _) (0 : ℚ) 1) ≤ 0 at hkl
        simp [hEq] at hkl
        exfalso
        norm_num at hkl
    · intro μ hμ
      change μ = δWin at hμ
      subst hμ
      change 1 ≤ payoff hWin ∧ max 0 (-payoff hWin) ≤ 0
      rw [hPayWin]
      constructor <;> norm_num
  · intro ⟨_, hfloor⟩
    have h := hfloor hLose hLose_mem
    rw [hPayLose] at h
    norm_num at h

/-- **Lookahead calibration fails `RiskBudgeted`.** Any credal law whose `fittedBeforeCut` lies
strictly after `scoredThroughCut` (in-sample lookahead) cannot certify a `RiskBudgeted` edge. -/
theorem lookahead_calibration_fails_riskBudgeted
    (view : View) (cs : List Constraint) (K : CredalLaw)
    (payoff downsideLoss : History → ℚ) (minExpected lossBudget : ℚ)
    (hLookahead : K.calibration.scoredThroughCut.next < K.calibration.fittedBeforeCut.next) :
    ¬ RiskBudgeted view cs K payoff minExpected downsideLoss lossBudget := by
  intro hrb
  have hle := hrb.2.1.2.2.1
  exact absurd hLookahead (Nat.not_lt_of_ge hle)

/-- **Post-reveal forecast issuance fails `RiskBudgeted`.** Even when `fittedBeforeCut ≤
scoredThroughCut ≤ view.cut`, any scored forecast issued at or after its own reveal cut
(`rc.next ≤ fc.issuedCut.next`) fails `CalibrationRecord.causalAt` and therefore `RiskBudgeted`. -/
theorem post_reveal_forecast_fails_riskBudgeted
    (view : View) (cs : List Constraint) (K : CredalLaw)
    (payoff downsideLoss : History → ℚ) (minExpected lossBudget : ℚ)
    (fc : ScoredForecastCut) (rc : Cut)
    (hMem : fc ∈ K.calibration.cohortCuts)
    (hRev : fc.revealedCut = some rc)
    (hBad : rc.next ≤ fc.issuedCut.next) :
    ¬ RiskBudgeted view cs K payoff minExpected downsideLoss lossBudget := by
  intro hrb
  have hfc := hrb.2.1.2.2.2.2.2.2 fc hMem
  have hrc := hfc.2.2.2.2.2
  rw [hRev] at hrc
  have hlt : fc.issuedCut.next < rc.next := hrc.2.1
  exact absurd hlt (Nat.not_lt_of_ge hBad)

/-- **Additive probability padding `p ± ε` drops admitted KL-ball candidates (`sierra` witness).**
For empirical `(1/2, 1/2)`, candidate `(3/5, 2/5)`, and KL radius `ε = 1/40`, the exact upper
bound `(1/2) * (25/24 - 1) = 1/48` on `D_KL((1/2, 1/2) ‖ (3/5, 2/5)) = (1/2) ln(25/24)` lies
strictly below `1/40`, yet `|3/5 - 1/2| = 1/10 > 1/40`. Therefore KL-ball credal widening MUST
evaluate the divergence ball directly and NEVER pad coordinates linearly by `± ε`. -/
theorem kl_ball_strictly_wider_than_additive_padding :
    let empP : ℚ := 1 / 2
    let candQ : ℚ := 3 / 5
    let klRadius : ℚ := 1 / 40
    let klUpperBound : ℚ := (1 / 2) * ((25 / 24) - 1)
    klUpperBound < klRadius ∧ ¬ (candQ ≤ empP + klRadius) := by
  norm_num

/-- **Dropping a law inside the empirical KL ball fails `RiskBudgeted`.** Narrowing `K.laws`
below `K.calibration.klBallRadius` violates `containsKlBallOn`. -/
theorem narrowed_kl_ball_fails_riskBudgeted
    (view : View) (cs : List Constraint) (K : CredalLaw)
    (payoff downsideLoss : History → ℚ) (minExpected lossBudget : ℚ)
    (μBad : ProbabilityLaw History)
    (hSupp : μBad.supportedOn (admittedBy view cs))
    (hInBall : K.klFromEmpirical μBad ≤ K.calibration.klBallRadius)
    (hDropped : μBad ∉ K.laws) :
    ¬ RiskBudgeted view cs K payoff minExpected downsideLoss lossBudget := by
  intro hrb
  exact hDropped (hrb.2.2.2.2.2.2.1 μBad hSupp hInBall)

/-- Any `CertifiedFloor` immediately satisfies `RiskBudgeted` under every inhabited, causally
calibrated, in-scope, KL-complete supported law family `K` whenever the certified floor exceeds
`minExpected` and worst-case downside fits `lossBudget`. -/
theorem certified_implies_riskBudgeted
    (view : View) (cs : List Constraint) (K : CredalLaw)
    (payoff downsideLoss : History → ℚ) (floor minExpected lossBudget : ℚ)
    (hcert : CertifiedFloor view cs payoff floor)
    (hCal : K.calibration.causalAt view)
    (hScopePay : K.scopePred payoff)
    (hScopeDown : K.scopePred downsideLoss)
    (hK_ne : ∃ μ, μ ∈ K.laws)
    (hK_supp : K.supportedOnView view cs)
    (hK_ball : K.containsKlBallOn (admittedBy view cs))
    (hmin : minExpected ≤ floor)
    (hloss : ∀ h ∈ admittedBy view cs, downsideLoss h ≤ lossBudget) :
    RiskBudgeted view cs K payoff minExpected downsideLoss lossBudget := by
  refine ⟨hcert.1, hCal, hScopePay, hScopeDown, hK_ne, hK_supp, hK_ball, ?_⟩
  intro μ hμ
  have hsupp := hK_supp μ hμ
  constructor
  · exact le_trans hmin (hsupp.2.1 payoff floor (fun h hh => hcert.2 h hh))
  · exact hsupp.2.2 downsideLoss lossBudget hloss

/-! ## 5. General trajectory-law transport (`sierra` master-plan review §2, `sierra-centre-a399a10` §3, `sierra-prelive-c791237` §4) -/

/-- **General trajectory-law transport (`TrajectoryLawTransport`):**
Binds ONE fitted model (`bundleDigest`), ONE pre-declared causal cohort (`populationId`),
strictly causal selection and issuance cuts (`selectedCut ≤ issuedCut`), an open conditioning
predicate `conditioning : History → Prop` over admissible trajectories (covering settlement holds,
crossing takes, passive maker fills, multi-leg hedge/recovery continuations, or any future market
regime without a closed enum or scalar binary ceiling), and a calibrated credal law family
`law : CredalLaw` covering BOTH payoff and downside! -/
structure TrajectoryLawTransport where
  bundleDigest : List UInt8
  populationId : String
  selectedCut : Cut
  issuedCut : Cut
  selected_le_issued : selectedCut.next ≤ issuedCut.next
  conditioning : History → Prop
  law : CredalLaw

/-- A `TrajectoryLawTransport` admits a risk-budgeted decision on `(view, cs, targetConditioning,
payoff, downsideLoss, minExpected, lossBudget)` iff:
1. It was issued at or before `view.cut`;
2. Every admissible trajectory satisfying `targetConditioning` lies inside the calibrated
   `t.conditioning` regime (so conditioning mismatch is impossible!);
3. Every law `μ ∈ t.law.laws` is supported on the conditioned admissible trajectories;
4. `RiskBudgeted view cs t.law payoff minExpected downsideLoss lossBudget` holds across the
   entire calibrated family for BOTH `payoff` and `downsideLoss`. -/
def TrajectoryLawTransport.admitsDecision
    (t : TrajectoryLawTransport) (view : View) (cs : List Constraint)
    (targetConditioning : History → Prop)
    (payoff downsideLoss : History → ℚ) (minExpected lossBudget : ℚ) : Prop :=
  t.issuedCut.next ≤ view.cut.next ∧
  (∀ h ∈ admittedBy view cs, targetConditioning h → t.conditioning h) ∧
  (∀ μ ∈ t.law.laws, μ.supportedOn { h | h ∈ admittedBy view cs ∧ targetConditioning h }) ∧
  RiskBudgeted view cs t.law payoff minExpected downsideLoss lossBudget

/-- **Positive companion (`certified_floor_admits_trajectory_transport`):** A causally calibrated,
properly conditioned `TrajectoryLawTransport` over a certified floor satisfies `admitsDecision`. -/
theorem certified_floor_admits_trajectory_transport
    (t : TrajectoryLawTransport) (view : View) (cs : List Constraint)
    (targetConditioning : History → Prop)
    (payoff downsideLoss : History → ℚ) (floor minExpected lossBudget : ℚ)
    (hiss : t.issuedCut.next ≤ view.cut.next)
    (hcov : ∀ h ∈ admittedBy view cs, targetConditioning h → t.conditioning h)
    (hcondSupp : ∀ μ ∈ t.law.laws, μ.supportedOn { h | h ∈ admittedBy view cs ∧ targetConditioning h })
    (hcert : CertifiedFloor view cs payoff floor)
    (hCal : t.law.calibration.causalAt view)
    (hScopePay : t.law.scopePred payoff)
    (hScopeDown : t.law.scopePred downsideLoss)
    (hK_ne : ∃ μ, μ ∈ t.law.laws)
    (hK_supp : t.law.supportedOnView view cs)
    (hK_ball : t.law.containsKlBallOn (admittedBy view cs))
    (hmin : minExpected ≤ floor)
    (hloss : ∀ h ∈ admittedBy view cs, downsideLoss h ≤ lossBudget) :
    t.admitsDecision view cs targetConditioning payoff downsideLoss minExpected lossBudget :=
  ⟨hiss, hcov, hcondSupp,
    certified_implies_riskBudgeted view cs t.law payoff downsideLoss floor minExpected lossBudget
      hcert hCal hScopePay hScopeDown hK_ne hK_supp hK_ball hmin hloss⟩

/-- **Wrong-system witness (`sierra-prelive-c791237` §4 & master-plan review §2):** If any
admissible trajectory in `targetConditioning` (e.g. a passive-fill continuation) falls outside the
transported law's calibrated `t.conditioning` regime (e.g. a crossing-taker cohort),
`TrajectoryLawTransport.admitsDecision` FAILS! -/
theorem unconditioned_trajectory_fails_transport
    (t : TrajectoryLawTransport) (view : View) (cs : List Constraint)
    (targetConditioning : History → Prop)
    (payoff downsideLoss : History → ℚ) (minExpected lossBudget : ℚ)
    (h : History) (hh : h ∈ admittedBy view cs)
    (htarget : targetConditioning h) (houtside : ¬ t.conditioning h) :
    ¬ t.admitsDecision view cs targetConditioning payoff downsideLoss minExpected lossBudget := by
  rintro ⟨_, hcov, _, _⟩
  exact houtside (hcov h hh htarget)

/-! ## 6. Exact GROW e-values, outward Pinsker / Kantorovich–Rubinstein transport, and censoring brackets

Machine-checked exact rational soundness theorems tying `TrajectoryLawTransport` and `RiskBudgeted`
directly to the finite-outcome credal certificates (`LikelihoodKlBallCertificate`,
`TrajectoryLawTransportCertificate`, GROW Radon–Nikodym `escrow_e_value`, and full-denominator
right-censoring Brier brackets) over arbitrary finite outcome spaces `Fin n`.
-/

/-- A discrete probability distribution over `Fin n` in exact rationals. -/
structure DiscreteLaw (n : Nat) where
  prob : Fin n → ℚ
  nonneg : ∀ i, 0 ≤ prob i
  sum_one : Finset.univ.sum prob = 1

/-- Expectation of `f : Fin n → ℚ` under `μ : DiscreteLaw n`. -/
def DiscreteLaw.expect {n : Nat} (μ : DiscreteLaw n) (f : Fin n → ℚ) : ℚ :=
  Finset.univ.sum (fun i => μ.prob i * f i)

/-- Total variation distance `TV(p, q) = (1/2) * ∑_i |p(i) - q(i)|` in exact rationals. -/
def DiscreteLaw.tv {n : Nat} (p q : DiscreteLaw n) : ℚ :=
  (1 / 2) * Finset.univ.sum (fun i => |p.prob i - q.prob i|)

theorem DiscreteLaw.tv_nonneg {n : Nat} (p q : DiscreteLaw n) : 0 ≤ p.tv q := by
  unfold DiscreteLaw.tv
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg (fun i _ => abs_nonneg _)

/-- **GROW Radon–Nikodym E-variable identity (`grow_step_expect_eq_one`):** Over any finite
outcome space `Fin n`, for any strictly positive market baseline law `p_mkt` and any model law
`p_model`, the exact likelihood-ratio step `f(i) = p_model(i) / p_mkt(i)` has exact unit
expectation under `p_mkt` (`E_{p_mkt}[p_model / p_mkt] = 1`, zero arbitrary mixing constants). -/
theorem grow_step_expect_eq_one {n : Nat} (p_mkt p_model : DiscreteLaw n)
    (hmkt_pos : ∀ i, 0 < p_mkt.prob i) :
    p_mkt.expect (fun i => p_model.prob i / p_mkt.prob i) = 1 := by
  unfold DiscreteLaw.expect
  have hterm : ∀ i : Fin n, p_mkt.prob i * (p_model.prob i / p_mkt.prob i) = p_model.prob i := by
    intro i
    exact mul_div_cancel₀ _ (ne_of_gt (hmkt_pos i))
  simp_rw [hterm]
  exact p_model.sum_one

/-- **Outward-conservative floored GROW step validity (`grow_floored_step_valid`):** Flooring each
likelihood ratio onto any finite rational grid (`f_floor i ≤ p_model i / p_mkt i`) preserves
exact E-variable validity (`E_{p_mkt}[f_floor] ≤ 1`). -/
theorem grow_floored_step_valid {n : Nat} (p_mkt p_model : DiscreteLaw n)
    (hmkt_pos : ∀ i, 0 < p_mkt.prob i)
    (f_floor : Fin n → ℚ)
    (hle : ∀ i, f_floor i ≤ p_model.prob i / p_mkt.prob i) :
    p_mkt.expect f_floor ≤ 1 := by
  rw [← grow_step_expect_eq_one p_mkt p_model hmkt_pos]
  unfold DiscreteLaw.expect
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (hle i) (p_mkt.nonneg i)

/-- **Discrete Markov / Ville alarm bound (`evalue_alarm_prob_le_inv`):** For any non-negative
E-variable `E : Fin n → ℚ` with `E_p[E] ≤ 1` and threshold `A > 0`, the probability mass of
outcomes triggering `A ≤ E(i)` is at most `1 / A`. -/
theorem evalue_alarm_prob_le_inv {n : Nat} (p : DiscreteLaw n) (E : Fin n → ℚ) (A : ℚ)
    (hE_nonneg : ∀ i, 0 ≤ E i) (hE_valid : p.expect E ≤ 1) (hA : 0 < A) :
    Finset.univ.sum (fun i => if A ≤ E i then p.prob i else 0) ≤ 1 / A := by
  have hmul : A * Finset.univ.sum (fun i => if A ≤ E i then p.prob i else 0) ≤ p.expect E := by
    rw [Finset.mul_sum]
    unfold DiscreteLaw.expect
    apply Finset.sum_le_sum
    intro i _
    by_cases h : A ≤ E i
    · simp only [h, ↓reduceIte]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h (p.nonneg i)
    · simp only [h, ↓reduceIte, mul_zero]
      exact mul_nonneg (p.nonneg i) (hE_nonneg i)
  have hle1 : A * Finset.univ.sum (fun i => if A ≤ E i then p.prob i else 0) ≤ 1 :=
    le_trans hmul hE_valid
  rw [le_div_iff₀ hA, mul_comm]
  exact hle1

/-- **Exact rational outward Pinsker check (`outward_pinsker_tv_bound`):** Whenever the exact
rational check `2 * d^2 ≥ rho` passes (`0 ≤ d`) and `2 * TV(p, q)^2 ≤ rho` (as implied by
`D_KL(p ‖ q) ≤ rho` via Pinsker's inequality), we have `TV(p, q) ≤ d`. -/
theorem outward_pinsker_tv_bound {n : Nat} (p q : DiscreteLaw n) (rho d : ℚ)
    (hd : 0 ≤ d) (hPinsker : 2 * (p.tv q) ^ 2 ≤ rho) (hCheck : rho ≤ 2 * d ^ 2) :
    p.tv q ≤ d := by
  have hsq : (p.tv q) ^ 2 ≤ d ^ 2 := by linarith
  have htv : 0 ≤ p.tv q := p.tv_nonneg q
  by_contra hgt
  have hlt : d < p.tv q := lt_of_not_ge hgt
  have hstrict : d ^ 2 < (p.tv q) ^ 2 := by nlinarith
  linarith

/-- **Sharp TV–oscillation expectation transport (`tv_expect_bound`):** For ANY two discrete laws
`p, q` over `Fin n` and ANY observable `f` bounded inside `[lo, hi]`,
`|E_p[f] - E_q[f]| ≤ (hi - lo) * TV(p, q)`. -/
theorem tv_expect_bound {n : Nat} (p q : DiscreteLaw n) (f : Fin n → ℚ) (lo hi : ℚ)
    (hbound : ∀ i, lo ≤ f i ∧ f i ≤ hi) :
    |p.expect f - q.expect f| ≤ (hi - lo) * p.tv q := by
  let mid : ℚ := (lo + hi) / 2
  have hzero_sum : Finset.univ.sum (fun i => (p.prob i - q.prob i) * mid) = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self, zero_mul]
  have hdiff_eq : p.expect f - q.expect f =
      Finset.univ.sum (fun i => (p.prob i - q.prob i) * (f i - mid)) := by
    unfold DiscreteLaw.expect
    rw [← Finset.sum_sub_distrib]
    have h1 : Finset.univ.sum (fun i => (p.prob i - q.prob i) * (f i - mid)) =
        Finset.univ.sum (fun i => p.prob i * f i - q.prob i * f i) -
        Finset.univ.sum (fun i => (p.prob i - q.prob i) * mid) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _; ring
    rw [h1, hzero_sum, sub_zero]
  rw [hdiff_eq]
  have hterm : ∀ i : Fin n,
      |(p.prob i - q.prob i) * (f i - mid)| ≤ |p.prob i - q.prob i| * ((hi - lo) / 2) := by
    intro i
    rw [abs_mul]
    have hrad : |f i - mid| ≤ (hi - lo) / 2 := by
      have ⟨hlo, hhi⟩ := hbound i
      rw [abs_le]
      constructor <;> dsimp only [mid] <;> linarith
    exact mul_le_mul_of_nonneg_left hrad (abs_nonneg _)
  calc |Finset.univ.sum (fun i => (p.prob i - q.prob i) * (f i - mid))|
      ≤ Finset.univ.sum (fun i => |(p.prob i - q.prob i) * (f i - mid)|) :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ Finset.univ.sum (fun i => |p.prob i - q.prob i| * ((hi - lo) / 2)) :=
        Finset.sum_le_sum (fun i _ => hterm i)
    _ = (Finset.univ.sum (fun i => |p.prob i - q.prob i|)) * ((hi - lo) / 2) :=
        (Finset.sum_mul _ _ _).symm
    _ = (hi - lo) * p.tv q := by
        unfold DiscreteLaw.tv; ring

/-- **Kantorovich–Rubinstein / TV-ball credal trajectory transport soundness (`kr_credal_transport_sound`):**
Given a non-empty anchor credal family `anchors` over `Fin n`, an outer TV/KL radius `d ≥ 0`,
payoff bounds `payLo ≤ payoff ≤ payHi`, and downside bounds `downLo ≤ downside ≤ downHi`:
if every anchor `q ∈ anchors` satisfies `minAnchorPay ≤ E_q[payoff]` and
`E_q[downside] ≤ maxAnchorDown`, then EVERY transported law `μ` within TV distance `d` of ANY
anchor `q ∈ anchors` satisfies BOTH:
- `minAnchorPay - (payHi - payLo) * d ≤ E_μ[payoff]`, and
- `E_μ[downside] ≤ maxAnchorDown + (downHi - downLo) * d`. -/
theorem kr_credal_transport_sound {n : Nat}
    (anchors : Set (DiscreteLaw n)) (d : ℚ)
    (payoff downside : Fin n → ℚ)
    (payLo payHi downLo downHi minAnchorPay maxAnchorDown : ℚ)
    (hPayB : ∀ i, payLo ≤ payoff i ∧ payoff i ≤ payHi)
    (hDownB : ∀ i, downLo ≤ downside i ∧ downside i ≤ downHi)
    (hAnchPay : ∀ q ∈ anchors, minAnchorPay ≤ q.expect payoff)
    (hAnchDown : ∀ q ∈ anchors, q.expect downside ≤ maxAnchorDown)
    (μ : DiscreteLaw n) (hNear : ∃ q ∈ anchors, μ.tv q ≤ d) :
    minAnchorPay - (payHi - payLo) * d ≤ μ.expect payoff ∧
    μ.expect downside ≤ maxAnchorDown + (downHi - downLo) * d := by
  rcases hNear with ⟨q, hq_mem, htv_le⟩
  have hPaySpan : 0 ≤ payHi - payLo := by
    by_cases hn : n = 0
    · exfalso
      have h0 : Finset.univ.sum q.prob = 0 := by
        subst hn; simp
      linarith [q.sum_one]
    · have i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      have ⟨h1, h2⟩ := hPayB i0
      linarith
  have hDownSpan : 0 ≤ downHi - downLo := by
    by_cases hn : n = 0
    · exfalso
      have h0 : Finset.univ.sum q.prob = 0 := by
        subst hn; simp
      linarith [q.sum_one]
    · have i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      have ⟨h1, h2⟩ := hDownB i0
      linarith
  have hPayDiff := tv_expect_bound μ q payoff payLo payHi hPayB
  have hDownDiff := tv_expect_bound μ q downside downLo downHi hDownB
  have hPayShift : (payHi - payLo) * μ.tv q ≤ (payHi - payLo) * d :=
    mul_le_mul_of_nonneg_left htv_le hPaySpan
  have hDownShift : (downHi - downLo) * μ.tv q ≤ (downHi - downLo) * d :=
    mul_le_mul_of_nonneg_left htv_le hDownSpan
  have hPayAbs := abs_le.mp hPayDiff
  have hDownAbs := abs_le.mp hDownDiff
  have hqPay := hAnchPay q hq_mem
  have hqDown := hAnchDown q hq_mem
  constructor <;> linarith

/-- **Lifting discrete TV/KL-ball transport into `TrajectoryLawTransport.admitsDecision`
(`discrete_kr_ball_admits_trajectory_transport`):** Any finite-outcome projection
`proj : History → Fin n` whose conditioned credal family `t.law.laws` consists of pushforward
expectations inside the outer Pinsker/TV ball of radius `d` around `anchors` automatically
satisfies `TrajectoryLawTransport.admitsDecision` whenever the shifted KR floor meets
`minExpected` and the shifted KR downside meets `lossBudget`! -/
theorem discrete_kr_ball_admits_trajectory_transport {n : Nat}
    (t : TrajectoryLawTransport) (view : View) (cs : List Constraint)
    (targetConditioning : History → Prop)
    (proj : History → Fin n)
    (payoffVec downsideVec : Fin n → ℚ)
    (payLo payHi downLo downHi minAnchorPay maxAnchorDown minExpected lossBudget d : ℚ)
    (anchors : Set (DiscreteLaw n))
    (hiss : t.issuedCut.next ≤ view.cut.next)
    (hcov : ∀ h ∈ admittedBy view cs, targetConditioning h → t.conditioning h)
    (hInhab : ∃ h, h ∈ admittedBy view cs)
    (hCal : t.law.calibration.causalAt view)
    (hScopePay : t.law.scopePred (fun h => payoffVec (proj h)))
    (hScopeDown : t.law.scopePred (fun h => downsideVec (proj h)))
    (hK_ne : ∃ μ, μ ∈ t.law.laws)
    (hK_supp : t.law.supportedOnView view cs)
    (hK_condSupp : ∀ μ ∈ t.law.laws, μ.supportedOn { h | h ∈ admittedBy view cs ∧ targetConditioning h })
    (hK_ball : t.law.containsKlBallOn (admittedBy view cs))
    (hPush : ∀ μ ∈ t.law.laws, ∃ ν : DiscreteLaw n,
      (∀ f : Fin n → ℚ, μ.expect (fun h => f (proj h)) = ν.expect f) ∧
      (∃ q ∈ anchors, ν.tv q ≤ d))
    (hPayB : ∀ i, payLo ≤ payoffVec i ∧ payoffVec i ≤ payHi)
    (hDownB : ∀ i, downLo ≤ downsideVec i ∧ downsideVec i ≤ downHi)
    (hAnchPay : ∀ q ∈ anchors, minAnchorPay ≤ q.expect payoffVec)
    (hAnchDown : ∀ q ∈ anchors, q.expect downsideVec ≤ maxAnchorDown)
    (hFloorOk : minExpected ≤ minAnchorPay - (payHi - payLo) * d)
    (hLossOk : maxAnchorDown + (downHi - downLo) * d ≤ lossBudget) :
    t.admitsDecision view cs targetConditioning
      (fun h => payoffVec (proj h)) (fun h => downsideVec (proj h)) minExpected lossBudget := by
  refine ⟨hiss, hcov, hK_condSupp, hInhab, hCal, hScopePay, hScopeDown, hK_ne, hK_supp, hK_ball, ?_⟩
  intro μ hμ
  rcases hPush μ hμ with ⟨ν, hν_eq, hν_near⟩
  have ⟨hPay, hDown⟩ := kr_credal_transport_sound anchors d payoffVec downsideVec
    payLo payHi downLo downHi minAnchorPay maxAnchorDown hPayB hDownB hAnchPay hAnchDown ν hν_near
  rw [hν_eq payoffVec, hν_eq downsideVec]
  exact ⟨le_trans hFloorOk hPay, le_trans hDown hLossOk⟩

/-- **Tightness / wrong-system witness (`kr_tv_shift_is_tight`):** On a 2-outcome payoff
`(1, -1)` (span `2`) with anchor `(1/2, 1/2)` and TV radius `d = 1/4`, dropping the KR shift
claims `E[payoff] = 0`, whereas the law `(1/4, 3/4)` lies at exact TV distance `1/4` and suffers
`E[payoff] = -1/2 = 0 - 2 * (1/4)`. -/
theorem kr_tv_shift_is_tight :
    let anchor : DiscreteLaw 2 :=
      ⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩
    let adv : DiscreteLaw 2 :=
      ⟨fun i => if i.val = 0 then 1 / 4 else 3 / 4,
       fun i => by
         rcases i with ⟨v, hv⟩
         by_cases h0 : v = 0
         · simp only [h0, ↓reduceIte]; norm_num
         · simp only [h0, ↓reduceIte]; norm_num,
       by simp [Fin.sum_univ_two]; norm_num⟩
    let payoff : Fin 2 → ℚ := fun i => if i.val = 0 then 1 else -1
    adv.tv anchor = 1 / 4 ∧ anchor.expect payoff = 0 ∧ adv.expect payoff = -1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [DiscreteLaw.tv, Fin.sum_univ_two]; norm_num
  · simp [DiscreteLaw.expect, Fin.sum_univ_two]
  · simp [DiscreteLaw.expect, Fin.sum_univ_two]; norm_num

/-- **Assumption-free right-censoring Brier bracket (`censoring_brier_bracket_sound`):**
Given `n_res` resolved forecasts with squared errors `resErr` and `n_cens` right-censored
forecasts whose unknown true squared errors `censErr` lie anywhere in `[0, 1]` (`n_res + n_cens > 0`),
the true full-population Brier score lies strictly inside
`[sum(resErr) / (n_res + n_cens), (sum(resErr) + n_cens) / (n_res + n_cens)]`. -/
theorem censoring_brier_bracket_sound {n_res n_cens : Nat}
    (resErr : Fin n_res → ℚ) (censErr : Fin n_cens → ℚ)
    (hcens_unit : ∀ j, 0 ≤ censErr j ∧ censErr j ≤ 1)
    (hne : 0 < n_res + n_cens) :
    let total : ℚ := ((n_res + n_cens : Nat) : ℚ)
    let sumRes : ℚ := Finset.univ.sum resErr
    let sumAll : ℚ := sumRes + Finset.univ.sum censErr
    sumRes / total ≤ sumAll / total ∧ sumAll / total ≤ (sumRes + (n_cens : ℚ)) / total := by
  intro total sumRes sumAll
  have htot_pos : (0 : ℚ) < total := by
    dsimp only [total]
    exact_mod_cast hne
  have hsum_ge : 0 ≤ Finset.univ.sum censErr :=
    Finset.sum_nonneg (fun j _ => (hcens_unit j).1)
  have hsum_le : Finset.univ.sum censErr ≤ (n_cens : ℚ) := by
    calc Finset.univ.sum censErr
        ≤ Finset.univ.sum (fun _ : Fin n_cens => (1 : ℚ)) :=
          Finset.sum_le_sum (fun j _ => (hcens_unit j).2)
      _ = (n_cens : ℚ) := by simp
  constructor
  · exact div_le_div_of_nonneg_right (by dsimp only [sumAll]; linarith) (le_of_lt htot_pos)
  · exact div_le_div_of_nonneg_right (by dsimp only [sumAll]; linarith) (le_of_lt htot_pos)

/-- The half-Brier loss against the revealed grade, in the affine form used to evaluate
the range of losses across the unresolved grades of a frozen forecast. -/
theorem half_brier_by_grade {m : Nat} (p : Fin m → ℚ) (g : Fin m) :
    (∑ i, (p i - if i = g then 1 else 0) ^ 2) / 2 =
      (1 + ∑ i, (p i) ^ 2) / 2 - p g := by
  have inner : ∀ i, (p i - if i = g then 1 else 0) ^ 2 =
      (p i) ^ 2 + if i = g then 1 - 2 * p g else 0 := by
    intro i
    by_cases h : i = g
    · subst i
      simp only [ite_true]
      ring
    · simp [h]
  simp only [inner, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Individual outward loss bounds enclose the full cohort mean, even when unresolved
outcomes are coupled. -/
theorem payout_grade_cohort_enclosure {n : Nat} (low realized high : Fin n → ℚ)
    (bounds : ∀ i, low i ≤ realized i ∧ realized i ≤ high i) :
    (∑ i, low i) / (n : ℚ) ≤ (∑ i, realized i) / (n : ℚ) ∧
      (∑ i, realized i) / (n : ℚ) ≤ (∑ i, high i) / (n : ℚ) := by
  have hn : (0 : ℚ) ≤ n := by positivity
  exact ⟨div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => (bounds i).1) hn,
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => (bounds i).2) hn⟩

end World
end SemArb
