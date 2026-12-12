import S1.CanonicalRealization
import Mathlib.Tactic

/-!
Checked finite certificate cores for the factor/transport proposal and its transition-law
transfer. These are numerical and probabilistic implications. Source coverage, authenticated
calibration, nonanticipation and native cash-prefix correspondence are explicit premises in
their production use; they are not inferred from a solver output.
-/

set_option autoImplicit false

namespace SemArb.FactorCertificates

open scoped BigOperators

section Transport

variable {S W : Type*} [Fintype S] [Fintype W]

/-- One-sided transport certificate. `mass` is any feasible transport plan, with reference
scenario masses `weight`. Every inner inequality must cover every target outcome.
No strong-duality or optimizer assumption occurs in this theorem. -/
theorem transport_lower_certificate
    (mass cost : S → W → ℝ) (weight potential : S → ℝ) (utility : W → ℝ)
    (multiplier radius : ℝ)
    (hmass : ∀ s w, 0 ≤ mass s w)
    (hmarginal : ∀ s, ∑ w, mass s w = weight s)
    (hmultiplier : 0 ≤ multiplier)
    (hcost : (∑ s, ∑ w, mass s w * cost s w) ≤ radius)
    (hinner : ∀ s w, potential s ≤ utility w + multiplier * cost s w) :
    (∑ s, weight s * potential s) - multiplier * radius ≤
      ∑ s, ∑ w, mass s w * utility w := by
  have hp : (∑ s, ∑ w, mass s w * potential s) ≤
      ∑ s, ∑ w, mass s w * (utility w + multiplier * cost s w) := by
    apply Finset.sum_le_sum
    intro s _
    exact Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (hinner s w) (hmass s w)
  have hleft : (∑ s, ∑ w, mass s w * potential s) =
      ∑ s, weight s * potential s := by
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.sum_mul, hmarginal s]
  have hright : (∑ s, ∑ w, mass s w * (utility w + multiplier * cost s w)) =
      (∑ s, ∑ w, mass s w * utility w) +
        multiplier * (∑ s, ∑ w, mass s w * cost s w) := by
    simp_rw [mul_add, mul_left_comm (mass _ _) multiplier _,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hleft, hright] at hp
  have hc := mul_le_mul_of_nonneg_left hcost hmultiplier
  linarith

/-- Replacing a utility by a pointwise lower enclosure keeps the transport certificate valid. -/
theorem transport_lower_enclosure
    (mass cost : S → W → ℝ) (weight potential : S → ℝ)
    (lower utility : W → ℝ) (multiplier radius : ℝ)
    (hmass : ∀ s w, 0 ≤ mass s w)
    (hmarginal : ∀ s, ∑ w, mass s w = weight s)
    (hmultiplier : 0 ≤ multiplier)
    (hcost : (∑ s, ∑ w, mass s w * cost s w) ≤ radius)
    (hlower : ∀ w, lower w ≤ utility w)
    (hinner : ∀ s w, potential s ≤ lower w + multiplier * cost s w) :
    (∑ s, weight s * potential s) - multiplier * radius ≤
      ∑ s, ∑ w, mass s w * utility w := by
  apply transport_lower_certificate mass cost weight potential utility multiplier radius
    hmass hmarginal hmultiplier hcost
  intro s w
  exact (hinner s w).trans (add_le_add (hlower w) le_rfl)

end Transport

section SoftBox

def boxPenalty (penalty lower upper moment : ℝ) : ℝ :=
  penalty * (max (lower - moment) 0 + max (moment - upper) 0)

noncomputable def boxSupport (lower upper multiplier : ℝ) : ℝ :=
  if 0 ≤ multiplier then upper * multiplier else lower * multiplier

/-- The support-function term is essential: bounded multipliers alone are not a dual
for distance to an off-centre bid/ask interval. -/
theorem soft_box_fenchel
    (penalty lower upper moment multiplier : ℝ)
    (hpenalty : 0 ≤ penalty) (hbox : lower ≤ upper)
    (hleft : -penalty ≤ multiplier) (hright : multiplier ≤ penalty) :
    multiplier * moment - boxSupport lower upper multiplier ≤
      boxPenalty penalty lower upper moment := by
  by_cases hsign : 0 ≤ multiplier
  · simp only [boxSupport, hsign, ↓reduceIte]
    rcases le_total moment lower with hml | hlm
    · have hmu : moment ≤ upper := hml.trans hbox
      simp only [boxPenalty, max_eq_left (sub_nonneg.mpr hml),
        max_eq_right (sub_nonpos.mpr hmu), add_zero]
      nlinarith [mul_nonneg hsign (sub_nonneg.mpr hmu),
        mul_nonneg hpenalty (sub_nonneg.mpr hml)]
    · rcases le_total moment upper with hmu | hum
      · simp only [boxPenalty, max_eq_right (sub_nonpos.mpr hlm),
          max_eq_right (sub_nonpos.mpr hmu), zero_add, mul_zero]
        nlinarith [mul_nonneg hsign (sub_nonneg.mpr hmu)]
      · simp only [boxPenalty, max_eq_right (sub_nonpos.mpr hlm),
          max_eq_left (sub_nonneg.mpr hum), zero_add]
        nlinarith [mul_nonneg (sub_nonneg.mpr hright) (sub_nonneg.mpr hum)]
  · simp only [boxSupport, hsign, ↓reduceIte]
    have hnegative : multiplier ≤ 0 := le_of_not_ge hsign
    rcases le_total moment lower with hml | hlm
    · have hmu : moment ≤ upper := hml.trans hbox
      simp only [boxPenalty, max_eq_left (sub_nonneg.mpr hml),
        max_eq_right (sub_nonpos.mpr hmu), add_zero]
      nlinarith [mul_nonneg (show 0 ≤ penalty + multiplier by linarith)
        (sub_nonneg.mpr hml)]
    · rcases le_total moment upper with hmu | hum
      · simp only [boxPenalty, max_eq_right (sub_nonpos.mpr hlm),
          max_eq_right (sub_nonpos.mpr hmu), zero_add, mul_zero]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hnegative (sub_nonneg.mpr hlm)]
      · simp only [boxPenalty, max_eq_right (sub_nonpos.mpr hlm),
          max_eq_left (sub_nonneg.mpr hum), zero_add]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hnegative (sub_nonneg.mpr hlm),
          mul_nonneg hpenalty (sub_nonneg.mpr hum)]

end SoftBox

section EntropyCertificate

variable {W I : Type*} [Fintype W] [Fintype I]

noncomputable def relativeEntropy (p q : W → ℝ) : ℝ :=
  ∑ w, p w * Real.log (p w / q w)

/-- Gibbs inequality, allowing zero candidate masses but requiring positive reference masses. -/
theorem relative_entropy_nonnegative (p q : W → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 < q w)
    (hp_sum : ∑ w, p w = 1) (hq_sum : ∑ w, q w = 1) :
    0 ≤ relativeEntropy p q := by
  have hterm : ∀ w, p w - q w ≤ p w * Real.log (p w / q w) := by
    intro w
    by_cases hz : p w = 0
    · simp only [hz, zero_sub, zero_div, zero_mul]
      exact neg_nonpos.mpr (hq w).le
    · have hpos : 0 < p w := lt_of_le_of_ne (hp w) (Ne.symm hz)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hq w) hpos)
      rw [Real.log_div (ne_of_gt (hq w)) hz] at hlog
      have hm := mul_le_mul_of_nonneg_left hlog (hp w)
      have halg : p w * (q w / p w - 1) = q w - p w := by
        field_simp
      rw [halg] at hm
      rw [Real.log_div hz (ne_of_gt (hq w))]
      nlinarith
  have hs := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hterm w
  simpa only [Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self,
    relativeEntropy] using hs

/-- A rational reference distribution plus checked log enclosures yields a lower bound
without evaluating an exponential partition function or trusting a Gibbs optimizer. -/
theorem entropy_reference_lower
    (candidate base reference cost : W → ℝ) (temperature bound : ℝ)
    (hcandidate : ∀ w, 0 ≤ candidate w)
    (hbase : ∀ w, 0 < base w) (hreference : ∀ w, 0 < reference w)
    (hcandidate_sum : ∑ w, candidate w = 1)
    (hreference_sum : ∑ w, reference w = 1)
    (htemperature : 0 ≤ temperature)
    (hpoint : ∀ w, bound ≤ temperature * Real.log (reference w / base w) + cost w) :
    bound ≤ temperature * relativeEntropy candidate base + ∑ w, candidate w * cost w := by
  have hsplit : relativeEntropy candidate base = relativeEntropy candidate reference +
      ∑ w, candidate w * Real.log (reference w / base w) := by
    unfold relativeEntropy
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hz : candidate w = 0
    · simp [hz]
    · rw [Real.log_div hz (ne_of_gt (hbase w)),
        Real.log_div hz (ne_of_gt (hreference w)),
        Real.log_div (ne_of_gt (hreference w)) (ne_of_gt (hbase w))]
      ring
  have hb := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hpoint w) (hcandidate w)
  have hl : (∑ w, candidate w * bound) = bound := by
    rw [← Finset.sum_mul, hcandidate_sum, one_mul]
  have hr : (∑ w, candidate w *
      (temperature * Real.log (reference w / base w) + cost w)) =
      temperature * (∑ w, candidate w * Real.log (reference w / base w)) +
        ∑ w, candidate w * cost w := by
    simp_rw [mul_add, mul_left_comm (candidate _) temperature _,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hl, hr] at hb
  have hn := mul_nonneg htemperature
    (relative_entropy_nonnegative candidate reference hcandidate hreference
      hcandidate_sum hreference_sum)
  nlinarith

/-- Complete finite soft-box KL lower certificate. It is valid for every candidate law;
an independent feasible candidate supplies an upper bound on the minimum. -/
theorem soft_box_kl_lower_certificate
    (candidate base reference : W → ℝ) (feature : I → W → ℝ)
    (penalty lower upper multiplier : I → ℝ) (temperature bound : ℝ)
    (hcandidate : ∀ w, 0 ≤ candidate w)
    (hbase : ∀ w, 0 < base w) (hreference : ∀ w, 0 < reference w)
    (hcandidate_sum : ∑ w, candidate w = 1)
    (hreference_sum : ∑ w, reference w = 1)
    (htemperature : 0 ≤ temperature)
    (hpenalty : ∀ i, 0 ≤ penalty i) (hbox : ∀ i, lower i ≤ upper i)
    (hleft : ∀ i, -penalty i ≤ multiplier i)
    (hright : ∀ i, multiplier i ≤ penalty i)
    (hpoint : ∀ w, bound ≤ temperature * Real.log (reference w / base w) +
      ∑ i, multiplier i * feature i w) :
    bound - (∑ i, boxSupport (lower i) (upper i) (multiplier i)) ≤
      temperature * relativeEntropy candidate base +
        ∑ i, boxPenalty (penalty i) (lower i) (upper i)
          (∑ w, candidate w * feature i w) := by
  have he := entropy_reference_lower candidate base reference
    (fun w => ∑ i, multiplier i * feature i w) temperature bound
    hcandidate hbase hreference hcandidate_sum hreference_sum htemperature hpoint
  have hp := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    soft_box_fenchel (penalty i) (lower i) (upper i)
      (∑ w, candidate w * feature i w) (multiplier i)
      (hpenalty i) (hbox i) (hleft i) (hright i)
  have hcost : (∑ w, candidate w * (∑ i, multiplier i * feature i w)) =
      ∑ i, multiplier i * (∑ w, candidate w * feature i w) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro w _
    ring
  rw [hcost] at he
  rw [Finset.sum_sub_distrib] at hp
  linarith

end EntropyCertificate

section Normalization

variable {W : Type*} [Fintype W]

/-- A nonnegative weighted model normalizes only when its partition function is positive. -/
theorem weighted_normalization (base factor : W → ℝ)
    (hbase : ∀ w, 0 ≤ base w) (hfactor : ∀ w, 0 ≤ factor w)
    (hpartition : 0 < ∑ w, factor w * base w) :
    (∀ w, 0 ≤ factor w * base w / (∑ v, factor v * base v)) ∧
    (∑ w, factor w * base w / (∑ v, factor v * base v)) = 1 := by
  constructor
  · intro w
    exact div_nonneg (mul_nonneg (hfactor w) (hbase w)) hpartition.le
  · rw [← Finset.sum_div, div_self (ne_of_gt hpartition)]

/-- Reweighting cannot create a world excluded by a zero hard factor. -/
theorem weighted_support (base factor : W → ℝ) (allowed : W → Prop)
    (hzero : ∀ w, ¬ allowed w → factor w = 0) :
    ∀ w, ¬ allowed w → factor w * base w / (∑ v, factor v * base v) = 0 := by
  intro w hw
  simp [hzero w hw]

end Normalization

section KernelTransfer

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def Stochastic (kernel : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ kernel x y) ∧ (∀ x, ∑ y, kernel x y = 1)

noncomputable def iterate (kernel : ℕ → X → X → ℝ) : ℕ → X → X → ℝ
  | 0 => fun x y => if x = y then 1 else 0
  | n + 1 => S1.garble (iterate kernel n) (kernel n)

theorem iterate_stochastic (kernel : ℕ → X → X → ℝ)
    (hkernel : ∀ n, Stochastic (kernel n)) : ∀ n, Stochastic (iterate kernel n) := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro x y
      simp only [iterate]
      split_ifs <;> norm_num
    · intro x
      simp [iterate]
  | succ n ih =>
    constructor
    · intro x z
      exact Finset.sum_nonneg fun y _ => mul_nonneg (ih.1 x y) ((hkernel n).1 y z)
    · intro x
      change (∑ z, ∑ y, iterate kernel n x y * kernel n y z) = 1
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, (hkernel n).2, mul_one]
      exact ih.2 x

/-- Uniform row errors compose over an arbitrary finite horizon. To cover path payoffs,
instantiate X with an adequate history-augmented state, not just the terminal observable. -/
theorem finite_horizon_l1
    (kernel approximate : ℕ → X → X → ℝ) (error : ℕ → ℝ)
    (hkernel : ∀ n, Stochastic (kernel n))
    (happroximate : ∀ n, Stochastic (approximate n))
    (herror : ∀ n x, S1.l1Dist (kernel n x) (approximate n x) ≤ error n) :
    ∀ n x, S1.l1Dist (iterate kernel n x) (iterate approximate n x) ≤
      ∑ k ∈ Finset.range n, error k := by
  intro n
  induction n with
  | zero =>
    intro x
    simp [iterate, S1.l1Dist]
  | succ n ih =>
    intro x
    have h := S1.compositionalAbstractionErrorBound
      (iterate kernel n) (iterate approximate n) (kernel n) (approximate n)
      (∑ k ∈ Finset.range n, error k) (error n)
      (iterate_stochastic approximate happroximate n).1
      (iterate_stochastic approximate happroximate n).2
      (hkernel n).1 (hkernel n).2 ih (herror n) x
    simpa only [iterate, Finset.sum_range_succ] using h

/-- An initial-law error is added once, not once per transition. -/
theorem finite_horizon_l1_with_initial
    (p q : X → ℝ) (kernel approximate : ℕ → X → X → ℝ)
    (initialError : ℝ) (error : ℕ → ℝ)
    (hq : ∀ x, 0 ≤ q x) (hq_sum : ∑ x, q x = 1)
    (hkernel : ∀ n, Stochastic (kernel n))
    (happroximate : ∀ n, Stochastic (approximate n))
    (hinitial : S1.l1Dist p q ≤ initialError)
    (herror : ∀ n x, S1.l1Dist (kernel n x) (approximate n x) ≤ error n) :
    ∀ n, S1.l1Dist
      (fun y => ∑ x, p x * iterate kernel n x y)
      (fun y => ∑ x, q x * iterate approximate n x y) ≤
        initialError + ∑ k ∈ Finset.range n, error k := by
  intro n
  have h := S1.compositionalAbstractionErrorBound
    (fun _ : Unit => p) (fun _ : Unit => q) (iterate kernel n) (iterate approximate n)
    initialError (∑ k ∈ Finset.range n, error k)
    (fun _ => hq) (fun _ => hq_sum)
    (iterate_stochastic kernel hkernel n).1 (iterate_stochastic kernel hkernel n).2
    (fun _ => hinitial) (finite_horizon_l1 kernel approximate error hkernel happroximate herror n) ()
  change S1.l1Dist (fun y => ∑ x, p x * iterate kernel n x y)
      (fun y => ∑ x, q x * iterate approximate n x y) ≤
        initialError + ∑ k ∈ Finset.range n, error k at h
  exact h

omit [DecidableEq X] in
/-- Every deterministic payout map contracts L1. The same inequality holds for all such
maps on the same covered path laws; no per-contract statistical union bound is needed. -/
theorem payout_pushforward_l1 (p q : X → ℝ) (payout : X → Y) :
    S1.l1Dist (S1.push payout p) (S1.push payout q) ≤ S1.l1Dist p q := by
  let kernel : X → Y → ℝ := fun x y => if payout x = y then 1 else 0
  have hn : ∀ x y, 0 ≤ kernel x y := by
    intro x y
    dsimp [kernel]
    split_ifs <;> norm_num
  have hs : ∀ x, ∑ y, kernel x y = 1 := by
    intro x
    simp [kernel]
  have h := S1.markovL1Contraction kernel hn hs p q
  change S1.l1Dist (fun y => ∑ x, if payout x = y then p x else 0)
      (fun y => ∑ x, if payout x = y then q x else 0) ≤ S1.l1Dist p q
  simpa [kernel, mul_ite] using h

end KernelTransfer

end SemArb.FactorCertificates

#print axioms SemArb.FactorCertificates.transport_lower_certificate
#print axioms SemArb.FactorCertificates.transport_lower_enclosure
#print axioms SemArb.FactorCertificates.soft_box_fenchel
#print axioms SemArb.FactorCertificates.relative_entropy_nonnegative
#print axioms SemArb.FactorCertificates.entropy_reference_lower
#print axioms SemArb.FactorCertificates.soft_box_kl_lower_certificate
#print axioms SemArb.FactorCertificates.weighted_normalization
#print axioms SemArb.FactorCertificates.weighted_support
#print axioms SemArb.FactorCertificates.finite_horizon_l1
#print axioms SemArb.FactorCertificates.finite_horizon_l1_with_initial
#print axioms SemArb.FactorCertificates.payout_pushforward_l1
