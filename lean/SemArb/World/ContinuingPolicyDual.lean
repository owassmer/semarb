import SemArb.World.PolicyCertificate
import SemArb.World.PolicyFinite

/-!
# Continuing-policy primal–dual growth brackets over open action spaces

This module builds the universal continuing-policy bracket over an open feasible action type
`A` and a persistent credal law family `K`, reusing `SemArb.World.PolicyCertificate` and
`SemArb.World.PolicyFinite` without restricting actions to a closed enumeration or to
solver-proposed columns.

**Model scope:** `[Fintype S] [Fintype A] [Fintype O]` covers a *supplied finite model* of
states, actions, and outcomes. History-dependent policies or conditional transition kernels
require the relevant history features to be encoded in the state space `S`.

Five economic invariants are formalized:

1. **Open action space and complete outcome coverage.** Actions are quantified over an
   arbitrary open type `A` (e.g., holding, taking, quoting, canceling, early exit/unwind),
   while execution contingencies such as `noFill` are *outcomes* of an action under the
   transition kernel rather than selectable actions. Bellman upper inequalities hold **per
   action in expectation** across all outcomes (not pointwise per outcome); necessity controls
   prove that dropping `noFill` and renormalizing (both in a reward-only model and in a true
   `Real.log` wealth-ratio realization) or omitting `earlyExit` yields a strictly invalid
   upper bound.

2. **Strict separation of trading capital from calibration evidence.** Every state separates
   segregated `tradingCapital`, settled `availableTestEvidence`, and escrowed
   `pendingTestStake`. Neither calibration coordinate is trading capital, neither can cure a
   capital shortfall, and pending calibration stake cannot be counted as settled evidence.

3. **Economic binding to constitutive outcomes, `Real.log` wealth ratios, and hard `Γ` solvency.**
   `ConstitutiveTrajectory` binds every persistent law `θ ∈ SurvivingUnion` directly to
   `OutcomeStep.toFiniteControl` over a shared constitutive outcome support `Γ(a)`, normalized
   transition rows, nonnegative durations, and realized positive wealth ratios tied to
   `Real.log (wealthFactor)` (or proved rational lower/upper log enclosures). Only strictly
   positive `wealthFactor > 0` on all of `Γ` gives `Real.log (wealthFactor)` genuine economic
   meaning (since Mathlib assigns `Real.log 0 = 0`). An adversarial control proves that a
   zero-probability bankrupt outcome in `Γ` blocks a candidate even when all expected-reward
   Bellman inequalities pass at a strictly positive rate.

4. **Persistent trajectory laws and information measurability.** Membership in the supplied
   whole-law set `K = SurvivingUnion surviving lawOf` is an explicit premise (keeping
   hypothesis identity `h` fixed along each trajectory; it does not claim that arbitrary
   sequences with label `h` obey conditional calibration). `InfoMeasurable` matches
   `exact::policy_certificate`: every indistinguishable state must carry a unique matching
   action for every observable tag (including zero-weight tags, rejecting disjoint menus and
   duplicate tags) with identical probabilities, so the induced tag distribution agrees across
   each information class. One common information-measurable, `Γ`-solvent candidate earns the
   lower bound across all `θ ∈ K`; one admissible adverse whole law `θAdv ∈ K` supplies a
   relaxation upper bound over every competing time-varying `PolicyProbability` policy.

5. **Uniform finite-horizon reportable bracket (`L - B / T` to `U + B / T`).** Using a uniform
   absolute endpoint-bias bound `B` (discharged from uniform pointwise bias bounds via
   normalized `evolveDist`) and a common positive lower bound `T` on cumulative expected
   elapsed time, we derive one finite-horizon bracket independent of competitor and law,
   and then apply `B ≤ ε * T` to recover `L - ε` and `U + ε`.
-/

set_option autoImplicit false

namespace SemArb.World.ContinuingPolicyDual

open scoped BigOperators
open SemArb.World.PolicyCertificate

/-! ## 1. Strict three-coordinate separation: trading capital vs. calibration evidence -/

/-- State separating conserved trading capital from settled and escrowed calibration evidence.
Neither `availableTestEvidence` nor `pendingTestStake` is spendable trading capital. -/
structure SeparatedState (S P : Type*) where
  world : S
  tradingCapital : P → ℚ
  availableTestEvidence : ℚ
  pendingTestStake : ℚ

/-- Trading solvency depends strictly on `tradingCapital`, never on calibration evidence. -/
def CapitalSolvent {S P : Type*} (st : SeparatedState S P) (required : P → ℚ) : Prop :=
  ∀ p, required p ≤ st.tradingCapital p

/-- Calibration evidence isolation: perturbing settled or pending test evidence leaves
trading capital solvency completely invariant. -/
theorem calibration_evidence_invariant_solvency {S P : Type*}
    (st : SeparatedState S P) (required : P → ℚ) (avail' pend' : ℚ) :
    CapitalSolvent { st with availableTestEvidence := avail', pendingTestStake := pend' } required ↔
      CapitalSolvent st required := by
  rfl

/-- Large settled and pending calibration evidence cannot fund a trading capital shortfall,
and pending calibration stake cannot be conflated with settled test evidence (preventing a
false crossing of threshold `2` when settled evidence is `7/4` and pending stake is `1/2`). -/
theorem test_evidence_cannot_fund_or_double_count :
    let st : SeparatedState Unit Unit :=
      { world := (), tradingCapital := fun _ => 0,
        availableTestEvidence := (7 : ℚ) / 4, pendingTestStake := (1 : ℚ) / 2 }
    ¬ CapitalSolvent st (fun _ => 1) ∧
      st.availableTestEvidence < 2 ∧
      (2 : ℚ) ≤ st.availableTestEvidence + st.pendingTestStake := by
  dsimp only [CapitalSolvent]
  refine ⟨?_, by norm_num, by norm_num⟩
  intro h
  have h0 := h ()
  norm_num at h0

/-! ## 2. Outcome-explicit transition models, `Real.log` wealth binding, and hard `Γ` solvency -/

/-- An outcome-explicit step kernel over a supplied finite model `(S, A, O)`.
Outcomes carry execution contingencies (such as `noFill`, partial fill, full fill, or
cancellation) alongside their realized wealth factor, gain, elapsed duration, and successor. -/
structure OutcomeStep (S A O : Type*) [Fintype O] where
  source : A → S
  /-- Constitutive admissible outcome support `Γ(a)` for action `a`. -/
  admissibleOutcome : A → O → Prop
  /-- Outcome probability under a fixed whole law. -/
  prob : A → O → ℝ
  /-- Realized log-wealth gain (bound to `Real.log (wealthFactor)` in economic models). -/
  gain : A → O → ℝ
  /-- Actual elapsed time realized on outcome `o`. -/
  duration : A → O → ℝ
  /-- Successor state reached on outcome `o`. -/
  next : A → O → S
  /-- Realized post-outcome trading wealth ratio (must stay strictly positive on all of `Γ`). -/
  wealthFactor : A → O → ℝ
  prob_nonneg : ∀ a o, 0 ≤ prob a o
  prob_sum : ∀ a, (∑ o : O, prob a o) = 1
  prob_supported : ∀ a o, ¬ admissibleOutcome a o → prob a o = 0

/-- Hard solvency over all constitutively admissible outcomes `Γ(a)`, including any outcome
assigned probability `0` by the learned law. Distinct from any worst-case dollar floor. -/
def GammaSolvent {S A O : Type*} [Fintype O] (K : OutcomeStep S A O) (a : A) : Prop :=
  ∀ o : O, K.admissibleOutcome a o → 0 < K.wealthFactor a o

/-- Exact log-wealth gain binding on every constitutively admissible outcome. -/
def LogGainConsistent {S A O : Type*} [Fintype O] (K : OutcomeStep S A O) : Prop :=
  ∀ a o, K.admissibleOutcome a o → K.gain a o = Real.log (K.wealthFactor a o)

/-- Proved lower/upper enclosures around true `Real.log (wealthFactor)` on every admissible
outcome (connecting directly to rational log enclosures in `LogGrowthBounds`). -/
def LogEnclosureConsistent {S A O : Type*} [Fintype O] (K : OutcomeStep S A O)
    (gainLo gainHi : A → O → ℝ) : Prop :=
  ∀ a o, K.admissibleOutcome a o →
    gainLo a o ≤ Real.log (K.wealthFactor a o) ∧ Real.log (K.wealthFactor a o) ≤ gainHi a o

/-- Nonnegative elapsed durations on every constitutively admissible outcome. -/
def NonnegDurations {S A O : Type*} [Fintype O] (K : OutcomeStep S A O) : Prop :=
  ∀ a o, K.admissibleOutcome a o → 0 ≤ K.duration a o

/-- Compile an outcome-explicit step kernel into `PolicyCertificate.FiniteControl` by
integrating expected reward, expected duration, and successor transition probabilities
across *all* outcomes `o : O` (never dropping `noFill` or renormalizing). -/
def OutcomeStep.toFiniteControl {S A O : Type*} [Fintype S] [Fintype A] [Fintype O]
    [DecidableEq S] (K : OutcomeStep S A O) : FiniteControl S A where
  source := K.source
  transition := fun a s' => ∑ o : O, if K.next a o = s' then K.prob a o else 0
  reward := fun a => ∑ o : O, K.prob a o * K.gain a o
  duration := fun a => ∑ o : O, K.prob a o * K.duration a o

/-- Compile using supplied outcome reward map `r : A → O → ℝ` (e.g. proved log-gain enclosures). -/
def OutcomeStep.expectedOutcome {S A O : Type*} [Fintype O]
    (K : OutcomeStep S A O) (f : A → O → ℝ) (a : A) : ℝ :=
  ∑ o : O, K.prob a o * f a o

theorem OutcomeStep.transition_nonneg {S A O : Type*} [Fintype S] [Fintype A] [Fintype O]
    [DecidableEq S] (K : OutcomeStep S A O) (a : A) (s' : S) :
    0 ≤ K.toFiniteControl.transition a s' := by
  unfold OutcomeStep.toFiniteControl
  apply Finset.sum_nonneg
  intro o _
  split_ifs
  · exact K.prob_nonneg a o
  · exact le_rfl

/-- Compiled transition rows are automatically normalized (`∑ s', transition a s' = 1`). -/
theorem OutcomeStep.transition_sum {S A O : Type*} [Fintype S] [Fintype A] [Fintype O]
    [DecidableEq S] (K : OutcomeStep S A O) (a : A) :
    (∑ s' : S, K.toFiniteControl.transition a s') = 1 := by
  unfold OutcomeStep.toFiniteControl
  rw [Finset.sum_comm]
  have hrow : ∀ o : O, (∑ s' : S, if K.next a o = s' then K.prob a o else 0) = K.prob a o := by
    intro o
    simp
  simp_rw [hrow]
  exact K.prob_sum a

theorem OutcomeStep.expected_reward_enclosed {S A O : Type*} [Fintype S] [Fintype A] [Fintype O]
    [DecidableEq S] (K : OutcomeStep S A O) (gainLo gainHi : A → O → ℝ)
    (hlog : LogGainConsistent K) (henc : LogEnclosureConsistent K gainLo gainHi) (a : A) :
    K.expectedOutcome gainLo a ≤ K.toFiniteControl.reward a ∧
      K.toFiniteControl.reward a ≤ K.expectedOutcome gainHi a := by
  unfold OutcomeStep.expectedOutcome OutcomeStep.toFiniteControl
  constructor
  · apply Finset.sum_le_sum
    intro o _
    by_cases hadm : K.admissibleOutcome a o
    · rw [hlog a o hadm]
      exact mul_le_mul_of_nonneg_left (henc a o hadm).1 (K.prob_nonneg a o)
    · rw [K.prob_supported a o hadm]; simp
  · apply Finset.sum_le_sum
    intro o _
    by_cases hadm : K.admissibleOutcome a o
    · rw [hlog a o hadm]
      exact mul_le_mul_of_nonneg_left (henc a o hadm).2 (K.prob_nonneg a o)
    · rw [K.prob_supported a o hadm]; simp

/-- Expected next-state bias on `toFiniteControl` equals the outcome-averaged bias. -/
theorem OutcomeStep.expected_next_bias {S A O : Type*} [Fintype S] [Fintype A] [Fintype O]
    [DecidableEq S] (K : OutcomeStep S A O) (bias : S → ℝ) (a : A) :
    (∑ s' : S, K.toFiniteControl.transition a s' * bias s') =
      ∑ o : O, K.prob a o * bias (K.next a o) := by
  unfold OutcomeStep.toFiniteControl
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  simp

/-- Outcome-level Bellman excess identity: checking `actionExcess` on `toFiniteControl` is
identical to averaging `gain + bias(next) - bias(source) - rate * duration` over all outcomes
(per action in expectation, NOT pointwise per outcome). -/
theorem OutcomeStep.actionExcess_eq_outcome_avg {S A O : Type*} [Fintype S] [Fintype A]
    [Fintype O] [DecidableEq S] (K : OutcomeStep S A O) (bias : S → ℝ) (rate : ℝ) (a : A) :
    actionExcess K.toFiniteControl bias rate a =
      ∑ o : O, K.prob a o * (K.gain a o + bias (K.next a o) - bias (K.source a) -
        rate * K.duration a o) := by
  unfold actionExcess
  rw [OutcomeStep.expected_next_bias]
  unfold OutcomeStep.toFiniteControl
  have hsrc : bias (K.source a) = ∑ o : O, K.prob a o * bias (K.source a) := by
    rw [← Finset.sum_mul, K.prob_sum a, one_mul]
  have hdur : rate * (∑ o : O, K.prob a o * K.duration a o) =
      ∑ o : O, K.prob a o * (rate * K.duration a o) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    ring
  conv_lhs => rw [hsrc, hdur]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro o _
  ring

/-! ## 3. Persistent trajectory laws, shared two-time-bias identity, and normalized mass -/

/-- A persistent trajectory law indexed by hypothesis identity `H`.
The hypothesis identity `h` is fixed once for the entire trajectory; at each step `k`, the
step kernel `step k` has normalized transition rows and may vary with step `k` (history
dependence requires history encoding in `S`), sharing the open action source map `source`. -/
structure PersistentLaw (H S A : Type*) [Fintype S] [Fintype A] where
  hypothesis : H
  source : A → S
  step : ℕ → FiniteControl S A
  source_eq : ∀ k, (step k).source = source
  transition_nonneg : ∀ k a s, 0 ≤ (step k).transition a s
  transition_sum : ∀ k a, (∑ s' : S, (step k).transition a s') = 1

/-- Normalized initial state distribution (`≥ 0` and total mass `1`). -/
def InitialDist {S : Type*} [Fintype S] (init : S → ℝ) : Prop :=
  (∀ s, 0 ≤ init s) ∧ (∑ s : S, init s) = 1

/-- Exact information-class measurability matching `exact::policy_certificate`
(`action_is_duplicate` and `action_information_matches`):
1. For every action `a` and every state `s` indistinguishable from `source a`, there is a
   *unique* action `b` at `s` carrying `actionTag a` (including zero-weight tags, rejecting
   both disjoint menus across indistinguishable states and duplicate tags within one state).
2. Matching actions in indistinguishable states receive equal policy probabilities. -/
def InfoMeasurable {S A I Tag : Type*} (infoClass : S → I) (source : A → S)
    (actionTag : A → Tag) (π : ℕ → A → ℝ) : Prop :=
  (∀ (a : A) (s : S), infoClass s = infoClass (source a) →
    ∃! b : A, source b = s ∧ actionTag b = actionTag a) ∧
  (∀ k a₁ a₂, infoClass (source a₁) = infoClass (source a₂) →
    actionTag a₁ = actionTag a₂ → π k a₁ = π k a₂)

/-- Induced probability assigned to observable tag `tag` at state `s` and step `k`. -/
def inducedTagProb {S A Tag : Type*} [Fintype A] [DecidableEq S] [DecidableEq Tag]
    (source : A → S) (actionTag : A → Tag) (π : ℕ → A → ℝ)
    (k : ℕ) (s : S) (tag : Tag) : ℝ :=
  ∑ a : A, if source a = s ∧ actionTag a = tag then π k a else 0

/-- Under `InfoMeasurable`, indistinguishable states induce identical probabilities on every
observable action tag `tag` at every step `k`. -/
theorem inducedTagProb_eq_of_infoMeasurable {S A I Tag : Type*}
    [Fintype A] [DecidableEq S] [DecidableEq Tag]
    {infoClass : S → I} {source : A → S} {actionTag : A → Tag} {π : ℕ → A → ℝ}
    (hinfo : InfoMeasurable infoClass source actionTag π)
    {s₁ s₂ : S} (hcls : infoClass s₁ = infoClass s₂) (k : ℕ) (tag : Tag) :
    inducedTagProb source actionTag π k s₁ tag = inducedTagProb source actionTag π k s₂ tag := by
  unfold inducedTagProb
  by_cases hex1 : ∃ a₁ : A, source a₁ = s₁ ∧ actionTag a₁ = tag
  · rcases hex1 with ⟨a₁, hs₁, htag₁⟩
    have huniq1 : ∀ a : A, source a = s₁ ∧ actionTag a = tag → a = a₁ := by
      intro a ha
      obtain ⟨b, _, hb_uniq⟩ := hinfo.1 a₁ s₁ (by rw [hs₁])
      have h1 : a₁ = b := hb_uniq a₁ ⟨hs₁, rfl⟩
      have h2 : a = b := hb_uniq a ⟨ha.1, ha.2.trans htag₁.symm⟩
      exact h2.trans h1.symm
    obtain ⟨a₂, ⟨hs₂, htag₂⟩, huniq2⟩ := hinfo.1 a₁ s₂ (by rw [← hcls, hs₁])
    have hsum1 : (∑ a : A, if source a = s₁ ∧ actionTag a = tag then π k a else 0) = π k a₁ := by
      rw [Finset.sum_eq_single a₁]
      · simp [hs₁, htag₁]
      · intro a _ hne
        have hnot : ¬ (source a = s₁ ∧ actionTag a = tag) := fun h => hne (huniq1 a h)
        simp [hnot]
      · intro h; exact False.elim (h (Finset.mem_univ a₁))
    have hsum2 : (∑ a : A, if source a = s₂ ∧ actionTag a = tag then π k a else 0) = π k a₂ := by
      rw [Finset.sum_eq_single a₂]
      · simp [hs₂, htag₂, htag₁]
      · intro a _ hne
        have hnot : ¬ (source a = s₂ ∧ actionTag a = tag) := fun h =>
          hne (huniq2 a ⟨h.1, h.2.trans htag₁.symm⟩)
        simp [hnot]
      · intro h; exact False.elim (h (Finset.mem_univ a₂))
    rw [hsum1, hsum2]
    exact hinfo.2 k a₁ a₂ (by rw [hs₁, hs₂, hcls]) htag₂.symm
  · have hnot2 : ¬ ∃ a₂ : A, source a₂ = s₂ ∧ actionTag a₂ = tag := by
      rintro ⟨a₂, hs₂, htag₂⟩
      obtain ⟨a₁, ⟨hs₁, htag₁⟩, _⟩ := hinfo.1 a₂ s₁ (by rw [hs₂, hcls])
      exact hex1 ⟨a₁, hs₁, htag₁.trans htag₂⟩
    have hsum1 : (∑ a : A, if source a = s₁ ∧ actionTag a = tag then π k a else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => by
        have : ¬ (source a = s₁ ∧ actionTag a = tag) := fun h => hex1 ⟨a, h⟩
        simp [this]
    have hsum2 : (∑ a : A, if source a = s₂ ∧ actionTag a = tag then π k a else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => by
        have : ¬ (source a = s₂ ∧ actionTag a = tag) := fun h => hnot2 ⟨a, h⟩
        simp [this]
    rw [hsum1, hsum2]

/-- **Counterexample (`disjoint_singleton_menus_refuted`):**
Two indistinguishable states (`infoClass false = infoClass true = ()`) with disjoint singleton
menus (`a = false` tagged `false` at `false`; `a = true` tagged `true` at `true`), each placing
probability `1` on its own tag, satisfy `PolicyProbability` and vacuously satisfy equal
probabilities on shared tags — yet leak the hidden state (`inducedTagProb` is `1` vs `0`) and
are strictly rejected by `InfoMeasurable`. -/
theorem disjoint_singleton_menus_refuted :
    let infoClass : Bool → Unit := fun _ => ()
    let source : Bool → Bool := id
    let actionTag : Bool → Bool := id
    let π : ℕ → Bool → ℝ := fun _ _ => 1
    (∀ k, PolicyProbability source (π k)) ∧
      (∀ k a₁ a₂, infoClass (source a₁) = infoClass (source a₂) →
        actionTag a₁ = actionTag a₂ → π k a₁ = π k a₂) ∧
      inducedTagProb source actionTag π 0 false false = 1 ∧
      inducedTagProb source actionTag π 0 true false = 0 ∧
      ¬ InfoMeasurable infoClass source actionTag π := by
  refine ⟨?_, fun _ _ _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro _
    refine ⟨fun _ => by norm_num, fun s => ?_⟩
    cases s <;> simp [stateActionSum]
  · simp [inducedTagProb]
  · simp [inducedTagProb]
  · intro hinfo
    obtain ⟨b, ⟨hs, htag⟩, _⟩ := hinfo.1 false true rfl
    dsimp only [id] at hs htag
    rw [hs] at htag
    exact Bool.noConfusion htag

/-- **Counterexample (`duplicate_tag_in_state_refuted`):**
Two distinct actions in the same state carrying the same observable tag violate `∃!` uniqueness
and are strictly rejected by `InfoMeasurable`. -/
theorem duplicate_tag_in_state_refuted :
    let infoClass : Unit → Unit := id
    let source : Bool → Unit := fun _ => ()
    let actionTag : Bool → Unit := fun _ => ()
    let π : ℕ → Bool → ℝ := fun _ _ => (1 : ℝ) / 2
    ¬ InfoMeasurable infoClass source actionTag π := by
  dsimp only
  intro hinfo
  obtain ⟨b, _, huniq⟩ := hinfo.1 false () rfl
  have h1 : false = b := huniq false ⟨rfl, rfl⟩
  have h2 : true = b := huniq true ⟨rfl, rfl⟩
  exact Bool.noConfusion (h1.trans h2.symm)

/-- State distribution evolution under a time-varying policy `π : ℕ → A → ℝ` and persistent
law `L` starting from initial state distribution `init`. -/
def evolveDist {H S A : Type*} [Fintype S] [Fintype A]
    (L : PersistentLaw H S A) (init : S → ℝ) (π : ℕ → A → ℝ) : ℕ → S → ℝ
  | 0 => init
  | k + 1 => nextDistribution (L.step k) (evolveDist L init π k) (π k)

theorem evolveDist_nonneg {H S A : Type*} [Fintype S] [Fintype A]
    (L : PersistentLaw H S A) (init : S → ℝ) (π : ℕ → A → ℝ)
    (hinit : ∀ s, 0 ≤ init s) (hπ : ∀ k a, 0 ≤ π k a) (k : ℕ) :
    ∀ s, 0 ≤ evolveDist L init π k s := by
  induction k with
  | zero => exact hinit
  | succ k ih =>
      exact nextDistribution_nonnegative (L.step k) (evolveDist L init π k) (π k)
        (L.transition_nonneg k) ih (hπ k)

/-- With normalized transition rows and a valid policy, total state mass stays `1` at every step. -/
theorem evolveDist_sum_one {H S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (L : PersistentLaw H S A) (init : S → ℝ) (π : ℕ → A → ℝ)
    (hinit : InitialDist init) (hπ : ∀ k, PolicyProbability L.source (π k)) (k : ℕ) :
    (∑ s : S, evolveDist L init π k s) = 1 := by
  induction k with
  | zero => exact hinit.2
  | succ k ih =>
      change (∑ s' : S, ∑ a : A, evolveDist L init π k ((L.step k).source a) * π k a *
        (L.step k).transition a s') = 1
      rw [Finset.sum_comm]
      have hinner : ∀ a : A,
          (∑ s' : S, evolveDist L init π k ((L.step k).source a) * π k a *
            (L.step k).transition a s') =
          evolveDist L init π k (L.source a) * π k a := by
        intro a
        rw [← Finset.mul_sum, L.transition_sum k a, mul_one, L.source_eq k]
      simp_rw [hinner]
      have hgrp := group_by_source L.source (π k) (fun _ => (1 : ℝ)) (evolveDist L init π k)
      have hgrp' : (∑ a : A, evolveDist L init π k (L.source a) * π k a) =
          ∑ s : S, evolveDist L init π k s * stateActionSum L.source (π k) (fun _ => 1) s := by
        simpa [mul_one] using hgrp.symm
      rw [hgrp']
      simp_rw [(hπ k).2, mul_one]
      exact ih

/-- Cumulative expected log-wealth gain over `n` steps under policy `π` and persistent law `L`. -/
def cumGain {H S A : Type*} [Fintype S] [Fintype A]
    (L : PersistentLaw H S A) (init : S → ℝ) (π : ℕ → A → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, expectedAction (L.step k) (evolveDist L init π k) (π k) (L.step k).reward

/-- Cumulative expected elapsed time over `n` steps under policy `π` and persistent law `L`. -/
def cumDuration {H S A : Type*} [Fintype S] [Fintype A]
    (L : PersistentLaw H S A) (init : S → ℝ) (π : ℕ → A → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, expectedAction (L.step k) (evolveDist L init π k) (π k) (L.step k).duration

/-- Uniform pointwise bias bound `|bias s| ≤ B / 2` over a normalized distribution implies
`|expectedBias init bias0 - expectedBias final biasN| ≤ B`. -/
theorem expectedBias_diff_le_of_uniform {S : Type*} [Fintype S]
    (mass0 massN bias0 biasN : S → ℝ) (B : ℝ)
    (hm0 : InitialDist mass0) (hmN : InitialDist massN)
    (hb0 : ∀ s, |bias0 s| ≤ B / 2) (hbN : ∀ s, |biasN s| ≤ B / 2) :
    |expectedBias mass0 bias0 - expectedBias massN biasN| ≤ B := by
  have h1 : |expectedBias mass0 bias0| ≤ B / 2 := by
    unfold expectedBias
    calc
      |∑ s : S, mass0 s * bias0 s| ≤ ∑ s : S, |mass0 s * bias0 s| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : S, mass0 s * |bias0 s| := by
        apply Finset.sum_congr rfl; intro s _
        rw [abs_mul, abs_of_nonneg (hm0.1 s)]
      _ ≤ ∑ s : S, mass0 s * (B / 2) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hb0 s) (hm0.1 s)
      _ = (∑ s : S, mass0 s) * (B / 2) := (Finset.sum_mul _ _ _).symm
      _ = B / 2 := by rw [hm0.2, one_mul]
  have h2 : |expectedBias massN biasN| ≤ B / 2 := by
    unfold expectedBias
    calc
      |∑ s : S, massN s * biasN s| ≤ ∑ s : S, |massN s * biasN s| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : S, massN s * |biasN s| := by
        apply Finset.sum_congr rfl; intro s _
        rw [abs_mul, abs_of_nonneg (hmN.1 s)]
      _ ≤ ∑ s : S, massN s * (B / 2) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hbN s) (hmN.1 s)
      _ = (∑ s : S, massN s) * (B / 2) := (Finset.sum_mul _ _ _).symm
      _ = B / 2 := by rw [hmN.2, one_mul]
  calc
    |expectedBias mass0 bias0 - expectedBias massN biasN|
        ≤ |expectedBias mass0 bias0| + |expectedBias massN biasN| := abs_sub _ _
    _ ≤ B / 2 + B / 2 := add_le_add h1 h2
    _ = B := by ring

/-- Positive per-step minimum duration `τ_min` gives a uniform lower bound `n * τ_min ≤ cumDuration`
for every normalized initial distribution and every feasible policy. -/
theorem cumDuration_ge_of_min_duration {H S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (L : PersistentLaw H S A) (init : S → ℝ) (π : ℕ → A → ℝ) (τmin : ℝ) (n : ℕ)
    (hinit : InitialDist init) (hπ : ∀ k, PolicyProbability L.source (π k))
    (hdur : ∀ k < n, ∀ a : A, τmin ≤ (L.step k).duration a) :
    (n : ℝ) * τmin ≤ cumDuration L init π n := by
  unfold cumDuration
  have hstep : ∀ k ∈ Finset.range n,
      τmin ≤ expectedAction (L.step k) (evolveDist L init π k) (π k) (L.step k).duration := by
    intro k hk
    have hlt : k < n := Finset.mem_range.mp hk
    have hmass := evolveDist_nonneg L init π hinit.1 (fun j => (hπ j).1) k
    have hsum1 := evolveDist_sum_one L init π hinit hπ k
    unfold expectedAction
    have hle : (∑ a : A, evolveDist L init π k ((L.step k).source a) * π k a * τmin) ≤
        ∑ a : A, evolveDist L init π k ((L.step k).source a) * π k a * (L.step k).duration a := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (hdur k hlt a)
        (mul_nonneg (hmass ((L.step k).source a)) ((hπ k).1 a))
    have heq : (∑ a : A, evolveDist L init π k ((L.step k).source a) * π k a * τmin) = τmin := by
      rw [L.source_eq k]
      have hgrp := group_by_source L.source (π k) (fun _ => τmin) (evolveDist L init π k)
      rw [← hgrp]
      have hconst : ∀ s : S, stateActionSum L.source (π k) (fun _ => τmin) s = τmin := by
        intro s
        unfold stateActionSum
        have h1 : (∑ a : A, if L.source a = s then π k a * τmin else 0) =
            (∑ a : A, if L.source a = s then π k a * 1 else 0) * τmin := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          split_ifs <;> ring
        rw [h1]
        change stateActionSum L.source (π k) (fun _ => 1) s * τmin = τmin
        rw [(hπ k).2 s, one_mul]
      simp_rw [hconst, ← Finset.sum_mul, hsum1, one_mul]
    linarith
  calc
    (n : ℝ) * τmin = ∑ _k ∈ Finset.range n, τmin := by simp
    _ ≤ _ := Finset.sum_le_sum hstep

/-- Shared two-time-bias expected excess identity, reused by both `persistent_finite_lower`
and `persistent_finite_upper`. -/
theorem step_expected_excess {H S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (L : PersistentLaw H S A) (init : S → ℝ) (π : ℕ → A → ℝ)
    (bias : ℕ → S → ℝ) (rate : ℝ) (k : ℕ)
    (hπk : PolicyProbability L.source (π k)) :
    (∑ a : A, evolveDist L init π k (L.source a) * π k a *
      ((L.step k).reward a + (∑ s' : S, (L.step k).transition a s' * bias (k + 1) s') -
        bias k (L.source a) - rate * (L.step k).duration a)) =
      expectedAction (L.step k) (evolveDist L init π k) (π k) (L.step k).reward +
      expectedBias (evolveDist L init π (k + 1)) (bias (k + 1)) -
      expectedBias (evolveDist L init π k) (bias k) -
      rate * expectedAction (L.step k) (evolveDist L init π k) (π k) (L.step k).duration := by
  have hsrc : (L.step k).source = L.source := L.source_eq k
  have hπk' : PolicyProbability (L.step k).source (π k) := by rw [hsrc]; exact hπk
  have h1 : (∑ a : A, evolveDist L init π k (L.source a) * π k a *
      ((L.step k).reward a + (∑ s' : S, (L.step k).transition a s' * bias (k + 1) s') -
        bias k (L.source a) - rate * (L.step k).duration a)) =
      expectedAction (L.step k) (evolveDist L init π k) (π k) (L.step k).reward +
      expectedAction (L.step k) (evolveDist L init π k) (π k)
        (fun a => ∑ s' : S, (L.step k).transition a s' * bias (k + 1) s') -
      expectedAction (L.step k) (evolveDist L init π k) (π k)
        (fun a => bias k ((L.step k).source a)) -
      rate * expectedAction (L.step k) (evolveDist L init π k) (π k) (L.step k).duration := by
    unfold expectedAction
    rw [hsrc]
    simp_rw [mul_sub, mul_add]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [h1, next_bias, source_bias (L.step k) (evolveDist L init π k) (π k) hπk' (bias k)]
  rfl

/-- **Finite-horizon lower bound under a persistent law (`persistent_finite_lower`).** -/
theorem persistent_finite_lower {H S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (L : PersistentLaw H S A) (init : S → ℝ) (π : ℕ → A → ℝ)
    (bias : ℕ → S → ℝ) (rate : ℝ) (n : ℕ)
    (hinit : ∀ s, 0 ≤ init s)
    (hπ : ∀ k, PolicyProbability L.source (π k))
    (hstep : ∀ k < n, ∀ s,
      0 ≤ stateActionSum L.source (π k)
        (fun a => (L.step k).reward a +
          (∑ s' : S, (L.step k).transition a s' * bias (k + 1) s') -
          bias k (L.source a) - rate * (L.step k).duration a) s) :
    rate * cumDuration L init π n +
      expectedBias init (bias 0) - expectedBias (evolveDist L init π n) (bias n) ≤
      cumGain L init π n := by
  unfold cumGain cumDuration
  apply finite_horizon_lower
    (fun k => expectedAction (L.step k) (evolveDist L init π k) (π k) (L.step k).reward)
    (fun k => expectedAction (L.step k) (evolveDist L init π k) (π k) (L.step k).duration)
    (fun k => expectedBias (evolveDist L init π k) (bias k)) rate n
  intro k hk
  have hmass := evolveDist_nonneg L init π hinit (fun j => (hπ j).1) k
  have hsum := Finset.sum_nonneg (fun s (_ : s ∈ Finset.univ) =>
    mul_nonneg (hmass s) (hstep k hk s))
  rw [group_by_source, step_expected_excess L init π bias rate k (hπ k)] at hsum
  linarith

/-- **Finite-horizon universal upper bound under a persistent law (`persistent_finite_upper`).**
Covers every feasible time-varying competitor policy `π : ℕ → A → ℝ` over the open action
type `A` whenever every feasible action `a : A` satisfies the per-action expected Bellman upper. -/
theorem persistent_finite_upper {H S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (L : PersistentLaw H S A) (init : S → ℝ) (π : ℕ → A → ℝ)
    (bias : ℕ → S → ℝ) (rate : ℝ) (n : ℕ)
    (hinit : ∀ s, 0 ≤ init s)
    (hπ : ∀ k, PolicyProbability L.source (π k))
    (hstep : ∀ k < n, ∀ a : A,
      (L.step k).reward a +
        (∑ s' : S, (L.step k).transition a s' * bias (k + 1) s') -
        bias k (L.source a) ≤ rate * (L.step k).duration a) :
    cumGain L init π n ≤
      rate * cumDuration L init π n +
      expectedBias init (bias 0) - expectedBias (evolveDist L init π n) (bias n) := by
  unfold cumGain cumDuration
  apply finite_horizon_upper
    (fun k => expectedAction (L.step k) (evolveDist L init π k) (π k) (L.step k).reward)
    (fun k => expectedAction (L.step k) (evolveDist L init π k) (π k) (L.step k).duration)
    (fun k => expectedBias (evolveDist L init π k) (bias k)) rate n
  intro k hk
  have hmass := evolveDist_nonneg L init π hinit (fun j => (hπ j).1) k
  have hsum : (∑ a : A, evolveDist L init π k (L.source a) * π k a *
      ((L.step k).reward a + (∑ s' : S, (L.step k).transition a s' * bias (k + 1) s') -
        bias k (L.source a) - rate * (L.step k).duration a)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro a _
    have hcoeff : 0 ≤ evolveDist L init π k (L.source a) * π k a :=
      mul_nonneg (hmass (L.source a)) ((hπ k).1 a)
    have hact : (L.step k).reward a + (∑ s' : S, (L.step k).transition a s' * bias (k + 1) s') -
        bias k (L.source a) - rate * (L.step k).duration a ≤ 0 := by
      linarith [hstep k hk a]
    exact mul_nonpos_of_nonneg_of_nonpos hcoeff hact
  rw [step_expected_excess L init π bias rate k (hπ k)] at hsum
  linarith

/-! ## 4. Universal robust bracket & uniform reportable finite-horizon bound -/

/-- The credal family `K` as the union of surviving persistent conditional hypotheses
`⋃ h ∈ surviving, K_h`, keeping hypothesis identity `h` fixed along each trajectory. -/
def SurvivingUnion {H S A : Type*} [Fintype S] [Fintype A]
    (surviving : Set H) (lawOf : H → Set (PersistentLaw H S A)) :
    Set (PersistentLaw H S A) :=
  { L | L.hypothesis ∈ surviving ∧ L ∈ lawOf L.hypothesis }

/-- **Finite-horizon robust continuing-policy bracket (`robust_continuing_bracket`).** -/
theorem robust_continuing_bracket {H S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (K : Set (PersistentLaw H S A))
    (source : A → S) (init : S → ℝ) (n : ℕ)
    (hsrc_all : ∀ θ ∈ K, θ.source = source)
    (hinit : ∀ s, 0 ≤ init s)
    (πStar : ℕ → A → ℝ) (hπStar : ∀ k, PolicyProbability source (πStar k))
    (Lrate Urate : ℝ)
    (biasLow : PersistentLaw H S A → ℕ → S → ℝ)
    (hlower : ∀ θ ∈ K, ∀ k < n, ∀ s,
      0 ≤ stateActionSum θ.source (πStar k)
        (fun a => (θ.step k).reward a +
          (∑ s' : S, (θ.step k).transition a s' * biasLow θ (k + 1) s') -
          biasLow θ k (θ.source a) - Lrate * (θ.step k).duration a) s)
    (θAdv : PersistentLaw H S A) (hAdv_mem : θAdv ∈ K)
    (biasAdv : ℕ → S → ℝ)
    (hupper : ∀ k < n, ∀ a : A,
      (θAdv.step k).reward a +
        (∑ s' : S, (θAdv.step k).transition a s' * biasAdv (k + 1) s') -
        biasAdv k (θAdv.source a) ≤ Urate * (θAdv.step k).duration a) :
    (∀ θ ∈ K, 0 < cumDuration θ init πStar n →
      Lrate + (expectedBias init (biasLow θ 0) -
        expectedBias (evolveDist θ init πStar n) (biasLow θ n)) / cumDuration θ init πStar n ≤
        cumGain θ init πStar n / cumDuration θ init πStar n) ∧
    (∀ (π : ℕ → A → ℝ), (∀ k, PolicyProbability source (π k)) →
      0 < cumDuration θAdv init π n →
      ∀ guarantee : ℝ,
        (∀ θ ∈ K, guarantee ≤ cumGain θ init π n / cumDuration θ init π n) →
        guarantee ≤ Urate + (expectedBias init (biasAdv 0) -
          expectedBias (evolveDist θAdv init π n) (biasAdv n)) / cumDuration θAdv init π n) := by
  constructor
  · intro θ hθ hdur
    have hπθ : ∀ k, PolicyProbability θ.source (πStar k) := by
      intro k; rw [hsrc_all θ hθ]; exact hπStar k
    have hbound := persistent_finite_lower θ init πStar (biasLow θ) Lrate n hinit hπθ (hlower θ hθ)
    exact time_normalized_lower Lrate (cumDuration θ init πStar n) (cumGain θ init πStar n)
      (expectedBias init (biasLow θ 0)) (expectedBias (evolveDist θ init πStar n) (biasLow θ n))
      hdur hbound
  · intro π hπ hdur guarantee hguar
    have hπAdv : ∀ k, PolicyProbability θAdv.source (π k) := by
      intro k; rw [hsrc_all θAdv hAdv_mem]; exact hπ k
    have hbound := persistent_finite_upper θAdv init π biasAdv Urate n hinit hπAdv hupper
    have hrate := time_normalized_upper Urate (cumDuration θAdv init π n) (cumGain θAdv init π n)
      (expectedBias init (biasAdv 0)) (expectedBias (evolveDist θAdv init π n) (biasAdv n))
      hdur hbound
    exact whole_law_upper K θAdv hAdv_mem
      (fun θ => cumGain θ init π n / cumDuration θ init π n) guarantee _ hguar hrate

/-- Explicit bias-vanishing bound: when `T > 0` and `B ≤ ε * T`, `B / T ≤ ε`. -/
theorem bias_ratio_vanishes_of_large_time {B T ε : ℝ}
    (hT : 0 < T) (hbig : B ≤ ε * T) :
    B / T ≤ ε := by
  exact (div_le_iff₀ hT).mpr hbig

/-- **Single uniform finite-horizon reportable bracket (`uniform_finite_horizon_bracket`).**
With a uniform absolute endpoint-bias bound `B ≥ 0` and a common positive lower bound `T > 0`
on cumulative expected elapsed time across all `θ ∈ K` and all feasible policies `π`, establishes
a single competitor- and law-independent bound:
- `L - B / T ≤ candidateRate θ` for every `θ ∈ K`,
- `guarantee ≤ U + B / T` for every feasible competitor `π` earning `guarantee` across `K`,
- `guarantee - candidateRate θ ≤ (U - L) + 2 * B / T` (uniform optimality gap). -/
theorem uniform_finite_horizon_bracket {H S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (K : Set (PersistentLaw H S A))
    (source : A → S) (init : S → ℝ) (n : ℕ)
    (hsrc_all : ∀ θ ∈ K, θ.source = source)
    (hinit : ∀ s, 0 ≤ init s)
    (πStar : ℕ → A → ℝ) (hπStar : ∀ k, PolicyProbability source (πStar k))
    (Lrate Urate B T : ℝ) (hB : 0 ≤ B) (hT : 0 < T)
    (biasLow : PersistentLaw H S A → ℕ → S → ℝ)
    (hlower : ∀ θ ∈ K, ∀ k < n, ∀ s,
      0 ≤ stateActionSum θ.source (πStar k)
        (fun a => (θ.step k).reward a +
          (∑ s' : S, (θ.step k).transition a s' * biasLow θ (k + 1) s') -
          biasLow θ k (θ.source a) - Lrate * (θ.step k).duration a) s)
    (hB_low : ∀ θ ∈ K,
      |expectedBias init (biasLow θ 0) - expectedBias (evolveDist θ init πStar n) (biasLow θ n)| ≤ B)
    (hT_low : ∀ θ ∈ K, T ≤ cumDuration θ init πStar n)
    (θAdv : PersistentLaw H S A) (hAdv_mem : θAdv ∈ K)
    (biasAdv : ℕ → S → ℝ)
    (hupper : ∀ k < n, ∀ a : A,
      (θAdv.step k).reward a +
        (∑ s' : S, (θAdv.step k).transition a s' * biasAdv (k + 1) s') -
        biasAdv k (θAdv.source a) ≤ Urate * (θAdv.step k).duration a)
    (hB_up : ∀ (π : ℕ → A → ℝ), (∀ k, PolicyProbability source (π k)) →
      |expectedBias init (biasAdv 0) - expectedBias (evolveDist θAdv init π n) (biasAdv n)| ≤ B)
    (hT_up : ∀ (π : ℕ → A → ℝ), (∀ k, PolicyProbability source (π k)) →
      T ≤ cumDuration θAdv init π n) :
    (∀ θ ∈ K, Lrate - B / T ≤ cumGain θ init πStar n / cumDuration θ init πStar n) ∧
    (∀ (π : ℕ → A → ℝ), (∀ k, PolicyProbability source (π k)) →
      ∀ guarantee : ℝ,
        (∀ θ ∈ K, guarantee ≤ cumGain θ init π n / cumDuration θ init π n) →
        guarantee ≤ Urate + B / T) ∧
    (∀ (π : ℕ → A → ℝ), (∀ k, PolicyProbability source (π k)) →
      ∀ guarantee : ℝ,
        (∀ θ ∈ K, guarantee ≤ cumGain θ init π n / cumDuration θ init π n) →
        ∀ θ ∈ K,
          guarantee - cumGain θ init πStar n / cumDuration θ init πStar n ≤
            (Urate - Lrate) + 2 * (B / T)) := by
  obtain ⟨hlow_raw, hup_raw⟩ := robust_continuing_bracket K source init n hsrc_all hinit
    πStar hπStar Lrate Urate biasLow hlower θAdv hAdv_mem biasAdv hupper
  have hcand : ∀ θ ∈ K, Lrate - B / T ≤ cumGain θ init πStar n / cumDuration θ init πStar n := by
    intro θ hθ
    have hdur_ge : T ≤ cumDuration θ init πStar n := hT_low θ hθ
    have hdur_pos : 0 < cumDuration θ init πStar n := lt_of_lt_of_le hT hdur_ge
    have h1 := hlow_raw θ hθ hdur_pos
    have hdiff_ge : -B ≤ expectedBias init (biasLow θ 0) -
        expectedBias (evolveDist θ init πStar n) (biasLow θ n) := (abs_le.mp (hB_low θ hθ)).1
    have hdiv1 : -(B / cumDuration θ init πStar n) ≤
        (expectedBias init (biasLow θ 0) -
          expectedBias (evolveDist θ init πStar n) (biasLow θ n)) / cumDuration θ init πStar n := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hdiff_ge (le_of_lt hdur_pos)
    have hdiv2 : B / cumDuration θ init πStar n ≤ B / T :=
      div_le_div_of_nonneg_left hB hT hdur_ge
    linarith
  have hcomp : ∀ (π : ℕ → A → ℝ), (∀ k, PolicyProbability source (π k)) →
      ∀ guarantee : ℝ,
        (∀ θ ∈ K, guarantee ≤ cumGain θ init π n / cumDuration θ init π n) →
        guarantee ≤ Urate + B / T := by
    intro π hπ guarantee hguar
    have hdur_ge : T ≤ cumDuration θAdv init π n := hT_up π hπ
    have hdur_pos : 0 < cumDuration θAdv init π n := lt_of_lt_of_le hT hdur_ge
    have h1 := hup_raw π hπ hdur_pos guarantee hguar
    have hdiff_le : expectedBias init (biasAdv 0) -
        expectedBias (evolveDist θAdv init π n) (biasAdv n) ≤ B := (abs_le.mp (hB_up π hπ)).2
    have hdiv1 : (expectedBias init (biasAdv 0) -
          expectedBias (evolveDist θAdv init π n) (biasAdv n)) / cumDuration θAdv init π n ≤
        B / cumDuration θAdv init π n :=
      div_le_div_of_nonneg_right hdiff_le (le_of_lt hdur_pos)
    have hdiv2 : B / cumDuration θAdv init π n ≤ B / T :=
      div_le_div_of_nonneg_left hB hT hdur_ge
    linarith
  refine ⟨hcand, hcomp, ?_⟩
  intro π hπ guarantee hguar θ hθ
  have hc := hcand θ hθ
  have hu := hcomp π hπ guarantee hguar
  linarith

/-- Combining `uniform_finite_horizon_bracket` with `B ≤ ε * T` delivers the explicit
`ε`-tolerance reportable bracket `L - ε ≤ candidate` and `optimal ≤ U + ε`. -/
theorem uniform_finite_horizon_epsilon_cor {Lrate Urate B T ε candRate optGuar : ℝ}
    (hT : 0 < T) (hbig : B ≤ ε * T)
    (hcand : Lrate - B / T ≤ candRate) (hopt : optGuar ≤ Urate + B / T) :
    Lrate - ε ≤ candRate ∧ optGuar ≤ Urate + ε ∧ optGuar - candRate ≤ (Urate - Lrate) + 2 * ε := by
  have hvan := bias_ratio_vanishes_of_large_time hT hbig
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ## 5. Economic instantiation from constitutive `OutcomeStep` + `Real.log` wealth + `SurvivingUnion` -/

/-- A persistent trajectory model grounded directly in a shared constitutive outcome structure
`(source, Γ, wealthFactor, duration, next)` and `Real.log (wealthFactor)` gains.
Every step kernel compiles via `OutcomeStep.toFiniteControl`, automatically supplying
normalized transition rows and sharing one fixed hypothesis identity `h` across every step. -/
structure ConstitutiveTrajectory (H S A O : Type*) [Fintype S] [Fintype A] [Fintype O]
    [DecidableEq S] where
  hypothesis : H
  source : A → S
  admissibleOutcome : A → O → Prop
  wealthFactor : A → O → ℝ
  duration : A → O → ℝ
  next : A → O → S
  duration_nonneg : ∀ a o, admissibleOutcome a o → 0 ≤ duration a o
  /-- Step-level conditional outcome kernels under this single persistent hypothesis `h`. -/
  stepKernel : ℕ → OutcomeStep S A O
  step_source : ∀ k, (stepKernel k).source = source
  step_admissible : ∀ k, (stepKernel k).admissibleOutcome = admissibleOutcome
  step_wealth : ∀ k, (stepKernel k).wealthFactor = wealthFactor
  step_duration : ∀ k, (stepKernel k).duration = duration
  step_next : ∀ k, (stepKernel k).next = next
  /-- Realized log-wealth gain binding on every constitutively admissible outcome. -/
  step_log_gain : ∀ k, LogGainConsistent (stepKernel k)

/-- Compile a `ConstitutiveTrajectory` directly into a `PersistentLaw` via
`OutcomeStep.toFiniteControl` (inheriting normalized transition rows). -/
def ConstitutiveTrajectory.toPersistentLaw {H S A O : Type*} [Fintype S] [Fintype A] [Fintype O]
    [DecidableEq S] (C : ConstitutiveTrajectory H S A O) : PersistentLaw H S A where
  hypothesis := C.hypothesis
  source := C.source
  step := fun k => (C.stepKernel k).toFiniteControl
  source_eq := fun k => C.step_source k
  transition_nonneg := fun k a s' => (C.stepKernel k).transition_nonneg a s'
  transition_sum := fun k a => (C.stepKernel k).transition_sum a

/-- **Economic continuing-policy corollary (`economic_continuing_bracket`).**
Instantiates `uniform_finite_horizon_bracket` from:
- a shared constitutive outcome model `(source, Γ, wealthFactor, duration ≥ τmin > 0, next)`,
- `Real.log (wealthFactor)` log-gain binding via proved enclosures `[gainLo, gainHi]` (meaningful
  strictly where `wealthFactor > 0` on `Γ`, since Mathlib sets `Real.log 0 = 0`),
- membership in the supplied persistent whole-law set `SurvivingUnion surviving lawOf` as a
  premise (ONE fixed `h` per trajectory),
- a normalized initial distribution `InitialDist init`,
- an information-measurable candidate policy `πStar` (`InfoMeasurable`, matching
  `exact::policy_certificate`'s unique-tag-per-state and equal-probability checks) that is
  `GammaSolvent` on *every* constitutively admissible outcome (including zero-probability ones),
- uniform pointwise bias bounds `|bias| ≤ B / 2`, yielding a relaxation upper bound over all
  competing time-varying `PolicyProbability` policies. -/
theorem economic_continuing_bracket
    {H S A O I Tag : Type*} [Fintype S] [Fintype A] [Fintype O] [DecidableEq S]
    (surviving : Set H)
    (lawOf : H → Set (ConstitutiveTrajectory H S A O))
    (source : A → S) (admissible : A → O → Prop)
    (wealthFactor duration : A → O → ℝ) (next : A → O → S)
    (infoClass : S → I) (actionTag : A → Tag)
    (init : S → ℝ) (hinit : InitialDist init)
    (n : ℕ) (hn : 0 < n) (τmin : ℝ) (hτmin : 0 < τmin)
    (hdur_min : ∀ a o, admissible a o → τmin ≤ duration a o)
    (hshared : ∀ h ∈ surviving, ∀ C ∈ lawOf h,
      C.hypothesis = h ∧ C.source = source ∧ C.admissibleOutcome = admissible ∧
        C.wealthFactor = wealthFactor ∧ C.duration = duration ∧ C.next = next)
    (πStar : ℕ → A → ℝ)
    (hπStar : ∀ k, PolicyProbability source (πStar k))
    (hinfo : InfoMeasurable infoClass source actionTag πStar)
    (hsolvent : ∀ k a, 0 < πStar k a → ∀ o, admissible a o → 0 < wealthFactor a o)
    (gainLo gainHi : A → O → ℝ)
    (henc : ∀ a o, admissible a o →
      gainLo a o ≤ Real.log (wealthFactor a o) ∧ Real.log (wealthFactor a o) ≤ gainHi a o)
    (Lrate Urate B : ℝ) (hB : 0 ≤ B)
    (biasLow : ConstitutiveTrajectory H S A O → ℕ → S → ℝ)
    (hB_low_pt : ∀ h ∈ surviving, ∀ C ∈ lawOf h, ∀ k s, |biasLow C k s| ≤ B / 2)
    (hlower_enc : ∀ h ∈ surviving, ∀ C ∈ lawOf h, ∀ k < n, ∀ s,
      0 ≤ stateActionSum source (πStar k)
        (fun a => (C.stepKernel k).expectedOutcome gainLo a +
          (∑ s' : S, (C.stepKernel k).toFiniteControl.transition a s' * biasLow C (k + 1) s') -
          biasLow C k (source a) - Lrate * (C.stepKernel k).toFiniteControl.duration a) s)
    (hAdv : H) (hAdv_surv : hAdv ∈ surviving)
    (CAdv : ConstitutiveTrajectory H S A O) (hCAdv_mem : CAdv ∈ lawOf hAdv)
    (biasAdv : ℕ → S → ℝ)
    (hB_up_pt : ∀ k s, |biasAdv k s| ≤ B / 2)
    (hupper_enc : ∀ k < n, ∀ a : A,
      (CAdv.stepKernel k).expectedOutcome gainHi a +
        (∑ s' : S, (CAdv.stepKernel k).toFiniteControl.transition a s' * biasAdv (k + 1) s') -
        biasAdv k (source a) ≤ Urate * (CAdv.stepKernel k).toFiniteControl.duration a) :
    let T : ℝ := (n : ℝ) * τmin
    let K : Set (PersistentLaw H S A) :=
      SurvivingUnion surviving (fun h => ConstitutiveTrajectory.toPersistentLaw '' lawOf h)
    InfoMeasurable infoClass source actionTag πStar ∧
    (∀ h ∈ surviving, ∀ C ∈ lawOf h, ∀ k a, 0 < πStar k a → GammaSolvent (C.stepKernel k) a) ∧
    (∀ h ∈ surviving, ∀ C ∈ lawOf h,
      Lrate - B / T ≤
        cumGain C.toPersistentLaw init πStar n / cumDuration C.toPersistentLaw init πStar n) ∧
    (∀ (π : ℕ → A → ℝ), (∀ k, PolicyProbability source (π k)) →
      ∀ guarantee : ℝ,
        (∀ θ ∈ K, guarantee ≤ cumGain θ init π n / cumDuration θ init π n) →
        guarantee ≤ Urate + B / T) := by
  intro T K
  have hT_pos : 0 < T := mul_pos (Nat.cast_pos.mpr hn) hτmin
  have hK_step_dur : ∀ h ∈ surviving, ∀ C ∈ lawOf h, ∀ k < n, ∀ a : A,
      τmin ≤ (C.toPersistentLaw.step k).duration a := by
    intro h hh C hC k _ a
    obtain ⟨_, _, hadm, _, hdur_eq, _⟩ := hshared h hh C hC
    change τmin ≤ ∑ o : O, (C.stepKernel k).prob a o * (C.stepKernel k).duration a o
    have h1 : (∑ o : O, (C.stepKernel k).prob a o * τmin) ≤
        ∑ o : O, (C.stepKernel k).prob a o * (C.stepKernel k).duration a o := by
      apply Finset.sum_le_sum
      intro o _
      by_cases ho : (C.stepKernel k).admissibleOutcome a o
      · have ho' : admissible a o := by rwa [C.step_admissible k, hadm] at ho
        have hdo : (C.stepKernel k).duration a o = duration a o := by
          rw [C.step_duration k, hdur_eq]
        rw [hdo]
        exact mul_le_mul_of_nonneg_left (hdur_min a o ho') ((C.stepKernel k).prob_nonneg a o)
      · rw [(C.stepKernel k).prob_supported a o ho]; simp
    have hsum1 : (∑ o : O, (C.stepKernel k).prob a o * τmin) = τmin := by
      rw [← Finset.sum_mul, (C.stepKernel k).prob_sum a, one_mul]
    linarith
  have hcand_rate : ∀ h ∈ surviving, ∀ C ∈ lawOf h,
      Lrate - B / T ≤
        cumGain C.toPersistentLaw init πStar n / cumDuration C.toPersistentLaw init πStar n := by
    intro h hh C hC
    obtain ⟨_, hsrcC, hadmC, hwfC, _, _⟩ := hshared h hh C hC
    have hπC : ∀ k, PolicyProbability C.toPersistentLaw.source (πStar k) := by
      intro k; show PolicyProbability C.source (πStar k); rw [hsrcC]; exact hπStar k
    have hlow_step : ∀ k < n, ∀ s,
        0 ≤ stateActionSum C.toPersistentLaw.source (πStar k)
          (fun a => (C.toPersistentLaw.step k).reward a +
            (∑ s' : S, (C.toPersistentLaw.step k).transition a s' * biasLow C (k + 1) s') -
            biasLow C k (C.toPersistentLaw.source a) -
            Lrate * (C.toPersistentLaw.step k).duration a) s := by
      intro k hk s
      have hbase := hlower_enc h hh C hC k hk s
      show 0 ≤ stateActionSum C.source (πStar k) _ s
      rw [hsrcC]
      refine le_trans hbase ?_
      unfold stateActionSum
      apply Finset.sum_le_sum
      intro a _
      split_ifs with ha
      · apply mul_le_mul_of_nonneg_left _ ((hπStar k).1 a)
        have hencC : LogEnclosureConsistent (C.stepKernel k) gainLo gainHi := by
          intro a' o' ho'
          rw [C.step_admissible k, hadmC] at ho'
          rw [C.step_wealth k, hwfC]
          exact henc a' o' ho'
        have hrew_le := ((C.stepKernel k).expected_reward_enclosed gainLo gainHi
          (C.step_log_gain k) hencC a).1
        dsimp only [ConstitutiveTrajectory.toPersistentLaw]
        rw [hsrcC]
        linarith
      · exact le_rfl
    have hbound := persistent_finite_lower C.toPersistentLaw init πStar (biasLow C) Lrate n
      hinit.1 hπC hlow_step
    have hdur_ge : T ≤ cumDuration C.toPersistentLaw init πStar n :=
      cumDuration_ge_of_min_duration C.toPersistentLaw init πStar τmin n hinit hπC
        (hK_step_dur h hh C hC)
    have hdur_pos : 0 < cumDuration C.toPersistentLaw init πStar n := lt_of_lt_of_le hT_pos hdur_ge
    have hnorm := time_normalized_lower Lrate (cumDuration C.toPersistentLaw init πStar n)
      (cumGain C.toPersistentLaw init πStar n)
      (expectedBias init (biasLow C 0))
      (expectedBias (evolveDist C.toPersistentLaw init πStar n) (biasLow C n))
      hdur_pos hbound
    have hmN : InitialDist (evolveDist C.toPersistentLaw init πStar n) :=
      ⟨evolveDist_nonneg C.toPersistentLaw init πStar hinit.1 (fun j => (hπC j).1) n,
       evolveDist_sum_one C.toPersistentLaw init πStar hinit hπC n⟩
    have hBdiff := expectedBias_diff_le_of_uniform init
      (evolveDist C.toPersistentLaw init πStar n) (biasLow C 0) (biasLow C n) B hinit hmN
      (hB_low_pt h hh C hC 0) (hB_low_pt h hh C hC n)
    have hdiff_ge : -B ≤ expectedBias init (biasLow C 0) -
        expectedBias (evolveDist C.toPersistentLaw init πStar n) (biasLow C n) :=
      (abs_le.mp hBdiff).1
    have hdiv1 : -(B / cumDuration C.toPersistentLaw init πStar n) ≤
        (expectedBias init (biasLow C 0) -
          expectedBias (evolveDist C.toPersistentLaw init πStar n) (biasLow C n)) /
          cumDuration C.toPersistentLaw init πStar n := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hdiff_ge (le_of_lt hdur_pos)
    have hdiv2 : B / cumDuration C.toPersistentLaw init πStar n ≤ B / T :=
      div_le_div_of_nonneg_left hB hT_pos hdur_ge
    linarith
  have hcomp_rate : ∀ (π : ℕ → A → ℝ), (∀ k, PolicyProbability source (π k)) →
      ∀ guarantee : ℝ,
        (∀ θ ∈ K, guarantee ≤ cumGain θ init π n / cumDuration θ init π n) →
        guarantee ≤ Urate + B / T := by
    intro π hπ guarantee hguar
    obtain ⟨hhAdv, hsrcAdv, hadmAdv, hwfAdv, _, _⟩ := hshared hAdv hAdv_surv CAdv hCAdv_mem
    have hAdv_in_K : CAdv.toPersistentLaw ∈ K := by
      refine ⟨?_, ?_⟩
      · change CAdv.hypothesis ∈ surviving; rw [hhAdv]; exact hAdv_surv
      · refine ⟨CAdv, ?_, rfl⟩
        change CAdv ∈ lawOf CAdv.hypothesis; rw [hhAdv]; exact hCAdv_mem
    have hπAdv : ∀ k, PolicyProbability CAdv.toPersistentLaw.source (π k) := by
      intro k; show PolicyProbability CAdv.source (π k); rw [hsrcAdv]; exact hπ k
    have hup_step : ∀ k < n, ∀ a : A,
        (CAdv.toPersistentLaw.step k).reward a +
          (∑ s' : S, (CAdv.toPersistentLaw.step k).transition a s' * biasAdv (k + 1) s') -
          biasAdv k (CAdv.toPersistentLaw.source a) ≤
          Urate * (CAdv.toPersistentLaw.step k).duration a := by
      intro k hk a
      have hbase := hupper_enc k hk a
      have hencAdv : LogEnclosureConsistent (CAdv.stepKernel k) gainLo gainHi := by
        intro a' o' ho'
        rw [CAdv.step_admissible k, hadmAdv] at ho'
        rw [CAdv.step_wealth k, hwfAdv]
        exact henc a' o' ho'
      have hrew_le := ((CAdv.stepKernel k).expected_reward_enclosed gainLo gainHi
        (CAdv.step_log_gain k) hencAdv a).2
      dsimp only [ConstitutiveTrajectory.toPersistentLaw]
      rw [hsrcAdv]
      linarith
    have hbound := persistent_finite_upper CAdv.toPersistentLaw init π biasAdv Urate n
      hinit.1 hπAdv hup_step
    have hdur_ge : T ≤ cumDuration CAdv.toPersistentLaw init π n :=
      cumDuration_ge_of_min_duration CAdv.toPersistentLaw init π τmin n hinit hπAdv
        (hK_step_dur hAdv hAdv_surv CAdv hCAdv_mem)
    have hdur_pos : 0 < cumDuration CAdv.toPersistentLaw init π n := lt_of_lt_of_le hT_pos hdur_ge
    have hnorm := time_normalized_upper Urate (cumDuration CAdv.toPersistentLaw init π n)
      (cumGain CAdv.toPersistentLaw init π n)
      (expectedBias init (biasAdv 0))
      (expectedBias (evolveDist CAdv.toPersistentLaw init π n) (biasAdv n))
      hdur_pos hbound
    have hmN : InitialDist (evolveDist CAdv.toPersistentLaw init π n) :=
      ⟨evolveDist_nonneg CAdv.toPersistentLaw init π hinit.1 (fun j => (hπAdv j).1) n,
       evolveDist_sum_one CAdv.toPersistentLaw init π hinit hπAdv n⟩
    have hBdiff := expectedBias_diff_le_of_uniform init
      (evolveDist CAdv.toPersistentLaw init π n) (biasAdv 0) (biasAdv n) B hinit hmN
      (hB_up_pt 0) (hB_up_pt n)
    have hdiff_le : expectedBias init (biasAdv 0) -
        expectedBias (evolveDist CAdv.toPersistentLaw init π n) (biasAdv n) ≤ B :=
      (abs_le.mp hBdiff).2
    have hdiv1 : (expectedBias init (biasAdv 0) -
          expectedBias (evolveDist CAdv.toPersistentLaw init π n) (biasAdv n)) /
          cumDuration CAdv.toPersistentLaw init π n ≤
        B / cumDuration CAdv.toPersistentLaw init π n :=
      div_le_div_of_nonneg_right hdiff_le (le_of_lt hdur_pos)
    have hdiv2 : B / cumDuration CAdv.toPersistentLaw init π n ≤ B / T :=
      div_le_div_of_nonneg_left hB hT_pos hdur_ge
    have hguar_adv := hguar CAdv.toPersistentLaw hAdv_in_K
    linarith
  refine ⟨hinfo, ?_, hcand_rate, hcomp_rate⟩
  intro h hh C hC k a hpos o ho
  obtain ⟨_, _, hadmC, hwfC, _, _⟩ := hshared h hh C hC
  rw [C.step_admissible k, hadmC] at ho
  rw [C.step_wealth k, hwfC]
  exact hsolvent k a hpos o ho

/-- **Stationary robust bracket across a persistent semi-Markov family (`stationary_robust_bracket`).** -/
theorem stationary_robust_bracket {Θ S A : Type*} [Fintype S] [Fintype A]
    (family : Set Θ) (model : Θ → SemArb.SemiMarkovModel S A)
    (policy : S → A → ℝ) (lower upper : Θ → S → A → ℝ)
    (Lrate Urate : ℝ) (biasLow : Θ → S → ℝ)
    (hgainLow : ∀ θ ∈ family, ∀ s a, lower θ s a ≤ (model θ).g s a)
    (hlower : ∀ θ ∈ family, PolicyLower (model θ) policy (lower θ) Lrate (biasLow θ))
    (θAdv : Θ) (hAdv : θAdv ∈ family) (biasAdv : S → ℝ)
    (hgainUp : ∀ s a, (model θAdv).g s a ≤ upper θAdv s a)
    (hupper : ∀ s a, upper θAdv s a +
      (∑ next : S, (model θAdv).P s a next * biasAdv next) - biasAdv s ≤
      Urate * (model θAdv).τ s a) :
    (∀ θ ∈ family, ∀ μ, SemArb.IsStationaryOccupancy (model θ) μ →
      PolicyCompatible μ policy →
      Lrate ≤ ∑ s : S, ∑ a : A, μ s a * (model θ).g s a) ∧
    (∀ μ, SemArb.IsStationaryOccupancy (model θAdv) μ →
      ∀ guarantee : ℝ,
        (∀ θ ∈ family, ∀ ν, SemArb.IsStationaryOccupancy (model θ) ν →
          (θ = θAdv → ν = μ) →
          guarantee ≤ ∑ s : S, ∑ a : A, ν s a * (model θ).g s a) →
        guarantee ≤ Urate) := by
  constructor
  · intro θ hθ μ hocc hcomp
    exact common_policy_lower (model θ) μ policy (lower θ) Lrate (biasLow θ)
      hocc hcomp (hgainLow θ hθ) (hlower θ hθ)
  · intro μ hocc guarantee hguar
    have hadv_val : guarantee ≤ ∑ s : S, ∑ a : A, μ s a * (model θAdv).g s a :=
      hguar θAdv hAdv μ hocc (fun _ => rfl)
    have hup := upper_from_enclosures (model θAdv) μ (upper θAdv) Urate biasAdv hocc hgainUp hupper
    exact le_trans hadv_val hup

/-! ## 6. Necessity counterexamples (reward, true log-wealth, bankruptcy, exit, persistence) -/

/-- **Counterexample 1a (reward-only control): `dropping_nofill_reward_control`.**
Reward-only illustration: `attempt` earns `-2` on fill (prob `1/4`) and `+1` on no-fill
(prob `3/4`), duration `1`, actual mean `1/4 > 0 = hold`. Deleting `noFill` and renormalizing
falsely caps the upper bound at `0`. (See `dropping_nofill_log_wealth_breaks_upper_bound`
below for the true `Real.log` wealth-ratio realization.) -/
theorem dropping_nofill_reward_control :
    let K : OutcomeStep Unit Bool Bool :=
      { source := fun _ => ()
        admissibleOutcome := fun _ _ => True
        prob := fun a o => if a then (if o then (1 : ℝ) / 4 else 3 / 4) else (if o then 1 else 0)
        gain := fun a o => if a then (if o then -2 else 1) else 0
        duration := fun _ _ => 1
        next := fun _ _ => ()
        wealthFactor := fun _ _ => 1
        prob_nonneg := fun a o => by cases a <;> cases o <;> norm_num
        prob_sum := fun a => by cases a <;> simp; norm_num
        prob_supported := fun _ _ h => False.elim (h trivial) }
    K.toFiniteControl.reward false = 0 ∧
      K.toFiniteControl.reward true = (1 : ℝ) / 4 ∧
      max (K.toFiniteControl.reward false) (-2 : ℝ) < K.toFiniteControl.reward true := by
  dsimp only [OutcomeStep.toFiniteControl]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num

/-- **Counterexample 1b (true `Real.log` wealth-ratio realization): `dropping_nofill_log_wealth_breaks_upper_bound`.**
`attempt` (`true`) has positive rational wealth factors `1/2` on fill (prob `1/4`, log gain
`-log 2`) and `2` on no-fill (prob `3/4`, log gain `+log 2`), duration `1`, satisfying
`GammaSolvent` and exact `LogGainConsistent`. Actual expected log growth is `(1/2) log 2 > 0 = hold`.
Dropping `noFill` and renormalizing on `fill` alone gives `-log 2 < 0` and falsely certifies
upper bound `U = 0`, strictly below the true achievable log-growth rate `(1/2) log 2`. -/
theorem dropping_nofill_log_wealth_breaks_upper_bound :
    let wf : Bool → Bool → ℝ := fun a o => if a then (if o then (1 : ℝ) / 2 else 2) else 1
    let K : OutcomeStep Unit Bool Bool :=
      { source := fun _ => ()
        admissibleOutcome := fun _ _ => True
        prob := fun a o => if a then (if o then (1 : ℝ) / 4 else 3 / 4) else (if o then 1 else 0)
        gain := fun a o => Real.log (wf a o)
        duration := fun _ _ => 1
        next := fun _ _ => ()
        wealthFactor := wf
        prob_nonneg := fun a o => by cases a <;> cases o <;> norm_num
        prob_sum := fun a => by cases a <;> simp; norm_num
        prob_supported := fun _ _ h => False.elim (h trivial) }
    LogGainConsistent K ∧
      (∀ a, GammaSolvent K a) ∧
      K.toFiniteControl.reward false = 0 ∧
      K.toFiniteControl.reward true = ((1 : ℝ) / 2) * Real.log 2 ∧
      max (K.toFiniteControl.reward false) (Real.log ((1 : ℝ) / 2)) = 0 ∧
      (0 : ℝ) < K.toFiniteControl.reward true := by
  dsimp only
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro a o _
    cases a <;> cases o <;> norm_num
  · simp [OutcomeStep.toFiniteControl]
  · simp [OutcomeStep.toFiniteControl]
    ring
  · simp [OutcomeStep.toFiniteControl]
    linarith
  · simp [OutcomeStep.toFiniteControl]
    linarith

/-- **Counterexample 2 (`zero_prob_bankrupt_outcome_blocks_candidate`).**
A candidate action passes its expected-reward Bellman lower inequality at strictly positive
rate `+log 2 > 0` (since the bankrupt outcome `false` has probability `0`), YET `false` is
constitutively admissible (`Γ`) with `wealthFactor = 0`, refuting `GammaSolvent`. Hard `Γ`
solvency blocks the candidate even when all expected-reward inequalities pass. -/
theorem zero_prob_bankrupt_outcome_blocks_candidate :
    let K : OutcomeStep Unit Unit Bool :=
      { source := fun _ => ()
        admissibleOutcome := fun _ _ => True
        prob := fun _ o => if o then 1 else 0
        gain := fun _ o => if o then Real.log 2 else 0
        duration := fun _ _ => 1
        next := fun _ _ => ()
        wealthFactor := fun _ o => if o then 2 else 0
        prob_nonneg := fun _ o => by cases o <;> norm_num
        prob_sum := fun _ => by simp
        prob_supported := fun _ _ h => False.elim (h trivial) }
    (0 : ℝ) < Real.log 2 ∧
      0 ≤ actionExcess K.toFiniteControl (fun _ => 0) (Real.log 2) () ∧
      K.prob () false = 0 ∧
      K.admissibleOutcome () false ∧
      ¬ GammaSolvent K () := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hlog2_pos, ?_, rfl, trivial, ?_⟩
  · simp [actionExcess, OutcomeStep.toFiniteControl]
  · intro hsolv
    have h := hsolv false trivial
    norm_num at h

/-- **Counterexample 3 (`omitting_early_exit_breaks_upper_bound`).**
Action `holdToMaturity` earns gain `1` in duration `10` (rate `1/10`).
Action `earlyExit` earns gain `1/2` in duration `1` (rate `1/2`).
An upper-bound dual checked only on proposed column `holdToMaturity` certifies `U = 1/10`,
strictly violating the true universal optimum `1/2` achievable when `earlyExit` is included. -/
theorem omitting_early_exit_breaks_upper_bound :
    let M : FiniteControl Unit Bool :=
      { source := fun _ => ()
        transition := fun _ _ => 1
        reward := fun a => if a then (1 : ℝ) / 2 else 1
        duration := fun a => if a then 1 else 10 }
    let proposedOnlyUpper : ℝ := (1 : ℝ) / 10
    let zeroBias : Unit → ℝ := fun _ => 0
    actionExcess M zeroBias proposedOnlyUpper false ≤ 0 ∧
      0 < actionExcess M zeroBias proposedOnlyUpper true ∧
      proposedOnlyUpper < M.reward true / M.duration true := by
  dsimp only [actionExcess]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- **Counterexample 4 (`reselecting_hypothesis_per_step_breaks_persistent_bound`).**
Under each persistent hypothesis `h ∈ {false, true}`, a 2-step sequence earns exact total gain
`1` (`-1` then `+2` under `false`; `+2` then `-1` under `true`), so the true persistent-law
worst-case total gain is `1`. Allowing an adversary to re-select `h` independently at each step
picks `-1` at both steps (total `-2`), strictly understating the true persistent guarantee. -/
theorem reselecting_hypothesis_per_step_breaks_persistent_bound :
    let stepGain : Bool → Fin 2 → ℝ := fun h k =>
      if h then (if k = 0 then 2 else -1) else (if k = 0 then -1 else 2)
    let persistentTotal : Bool → ℝ := fun h => stepGain h 0 + stepGain h 1
    let stepIndependentWorst : ℝ :=
      min (stepGain false 0) (stepGain true 0) + min (stepGain false 1) (stepGain true 1)
    persistentTotal false = 1 ∧ persistentTotal true = 1 ∧
      stepIndependentWorst = -2 ∧ stepIndependentWorst < min (persistentTotal false) (persistentTotal true) := by
  dsimp only
  norm_num

end SemArb.World.ContinuingPolicyDual
