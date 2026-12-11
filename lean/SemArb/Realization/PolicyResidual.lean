import SemArb.Realization.PolicyInterval
import SemArb.Realization.Logarithm
import SemArb.Realization.StructuralEquality

/-! The continuous source Bellman residual is bounded as one expression. Logarithms retain
real semantics, rational endpoints retain exact machine refinement, and the same native
coordinates appear in the source cash paths, successor potential and moment features. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace SemArb.Realization.PolicyResidual

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyInterval
open scoped BigOperators

def RealBetween (lower upper : ℚ) (value : ℝ) : Prop :=
  (lower : ℝ) ≤ value ∧ value ≤ (upper : ℝ)

theorem log_between {lower upper value : ℚ} (hp : 0 < lower)
    (hv : Between lower upper value) (lowerLog upperLog : logarithm.LogInterval)
    (hl : Logarithm.Encloses lower lowerLog) (hu : Logarithm.Encloses upper upperLog) :
    0 < value ∧ RealBetween (absQ lowerLog.lower) (absQ upperLog.upper)
      (Real.log (value : ℝ)) := by
  have hvalue : 0 < value := lt_of_lt_of_le hp hv.1
  refine ⟨hvalue, ?_, ?_⟩
  · exact le_trans hl.1 (Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hv.1))
  · exact le_trans (Real.log_le_log (by exact_mod_cast hvalue) (by exact_mod_cast hv.2)) hu.2

theorem real_scaled_between {lower upper : ℚ} {value : ℝ} (coefficient : ℚ)
    (h : RealBetween lower upper value) :
    RealBetween (min (coefficient * lower) (coefficient * upper))
      (max (coefficient * lower) (coefficient * upper)) ((coefficient : ℝ) * value) := by
  unfold RealBetween at *
  push_cast
  by_cases hc : 0 ≤ (coefficient : ℝ)
  · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left h.1 hc),
      le_trans (mul_le_mul_of_nonneg_left h.2 hc) (le_max_right _ _)⟩
  · have hc' : (coefficient : ℝ) ≤ 0 := le_of_not_ge hc
    exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left h.2 hc'),
      le_trans (mul_le_mul_of_nonpos_left h.1 hc') (le_max_left _ _)⟩

theorem real_between_add {al au bl bu : ℚ} {x y : ℝ}
    (ha : RealBetween al au x) (hb : RealBetween bl bu y) :
    RealBetween (al + bl) (au + bu) (x + y) := by
  simpa only [RealBetween, Rat.cast_add] using
    And.intro (add_le_add ha.1 hb.1) (add_le_add ha.2 hb.2)

def logEndpointCap (B : Nat) (argument : amount.ScalarExpr Std.Usize) (terms : Std.U64) : Nat :=
  3 * (4 * Logarithm.logStorage (intervalLimbCap B argument) terms.val + 8) + 1

def LogExpressionEnclosure (argument : amount.ScalarExpr Std.Usize) (hwf : ScalarExprWF argument)
    (bounds : Slice (opt.Opt policy_interval.ScalarInterval)) (C : Nat) :
    opt.Opt policy_interval.ScalarInterval → Prop
  | .None => True
  | .Some interval => IntervalFits interval C ∧
      ∀ env : Std.Usize → ℚ, BoxContains bounds env →
        0 < (absScalarExpr id argument hwf).eval env ∧
        RealBetween (absQ interval.lower) (absQ interval.upper)
          (Real.log (((absScalarExpr id argument hwf).eval env : ℚ) : ℝ))

theorem log_expression_interval_spec (argument : amount.ScalarExpr Std.Usize)
    (bounds : Slice (opt.Opt policy_interval.ScalarInterval)) (terms : Std.U64) (B : Nat)
    (hwf : ScalarExprWF argument) (hbounds : BoundsRepresentation bounds B)
    (hexpr : intervalLimbCap B argument < Usize.max)
    (hlog : 1024 * Logarithm.logStorage (intervalLimbCap B argument) terms.val + 4096 < Usize.max) :
    policy_residual.log_expression_interval argument bounds terms ⦃ result =>
      LogExpressionEnclosure argument hwf bounds (logEndpointCap B argument terms) result ⦄ := by
  unfold policy_residual.log_expression_interval
  apply WP.spec_bind (expression_interval_spec argument bounds B hwf hbounds hexpr)
  intro enclosed henclosed
  cases enclosed with
  | None => simp [LogExpressionEnclosure]
  | Some argInterval =>
    rcases henclosed with ⟨harg, hvalues⟩
    apply WP.spec_bind (q_is_positive_spec argInterval.lower harg.lower_wf)
    intro positive hpositive
    cases positive with
    | false => simp [LogExpressionEnclosure]
    | true =>
      have hp : 0 < absQ argInterval.lower := hpositive.mp rfl
      simp only [↓reduceIte]
      apply WP.spec_bind (Logarithm.log_interval_spec argInterval.lower terms
        (intervalLimbCap B argument) harg.lower_wf harg.lower_size hlog)
      intro lowerResult hlower
      cases lowerResult with
      | None => exact False.elim (not_le_of_gt hp hlower)
      | Some lowerLog =>
        rcases hlower with ⟨_, hlwf, hlencloses, hllimbs, _⟩
        apply WP.spec_bind (Logarithm.log_interval_spec argInterval.upper terms
          (intervalLimbCap B argument) harg.upper_wf harg.upper_size hlog)
        intro upperResult hupper
        cases upperResult with
        | None => exact False.elim (not_le_of_gt (lt_of_lt_of_le hp harg.ordered) hupper)
        | Some upperLog =>
          rcases hupper with ⟨_, huwf, huencloses, _, huulimbs⟩
          rw [spec_ok]
          refine ⟨⟨⟨hlwf.1, huwf.2, hllimbs, huulimbs⟩, ?_⟩, ?_⟩
          · have horder : (absQ lowerLog.lower : ℝ) ≤ (absQ upperLog.upper : ℝ) :=
              le_trans hlencloses.1 (le_trans
                (Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast harg.ordered)) huencloses.2)
            exact_mod_cast horder
          · intro env henv
            exact log_between hp (hvalues env henv) lowerLog upperLog hlencloses huencloses

noncomputable def coefficientValue (term : policy_residual.LogTerm)
    (argument : amount.ScalarExpr Std.Usize) : ℚ := by
  classical
  exact if term.argument = argument then absQ term.coefficient else 0

theorem matching_coefficient_spec (term : policy_residual.LogTerm)
    (argument : amount.ScalarExpr Std.Usize) (hwf : QWF term.coefficient) :
    policy_residual.matching_coefficient term argument ⦃ value =>
      QWF value ∧ absQ value = coefficientValue term argument ∧
      qLimbs value ≤ qLimbs term.coefficient ⦄ := by
  unfold policy_residual.matching_coefficient
  apply WP.spec_bind (StructuralEquality.scalar_expr_eq_spec term.argument argument)
  intro equal hequal
  cases equal with
  | true =>
    have hsame := hequal.mp rfl
    simp [q_clone_eq, spec_ok, coefficientValue, hsame, hwf]
  | false =>
    have hdifferent : term.argument ≠ argument := fun h => Bool.false_ne_true (hequal.mpr h)
    simp [num.Q.zero, spec_ok, coefficientValue, hdifferent, QWF, absQ, qLimbs]

def argumentAt (terms : List policy_residual.LogTerm) (index : Nat) :
    Option (amount.ScalarExpr Std.Usize) := (terms[index]?).map (·.argument)

theorem earlier_argument_spec (terms : Slice policy_residual.LogTerm) (index : Std.Usize)
    (hi : index.val < terms.val.length) (hlen : terms.val.length < Usize.max) :
    policy_residual.earlier_argument terms index ⦃ found =>
      found = true ↔ ∃ j, j < index.val ∧ argumentAt terms.val j = argumentAt terms.val index.val ⦄ := by
  unfold policy_residual.earlier_argument policy_residual.earlier_argument_loop
  apply loop.spec_decr_nat
    (measure := fun earlier : Std.Usize => index.val - earlier.val)
    (inv := fun earlier => earlier.val ≤ index.val ∧
      ∀ j, j < earlier.val → argumentAt terms.val j ≠ argumentAt terms.val index.val)
  · intro earlier hearlier
    rcases hearlier with ⟨hle, hnot⟩
    unfold policy_residual.earlier_argument_loop.body
    by_cases hlt : earlier < index
    · rw [ite_eq_left hlt]
      have helix : earlier.val < index.val := hlt
      have hel : earlier.val < terms.val.length := by omega
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec terms earlier hel)]
      simp only [ok_bind]
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec terms index hi)]
      simp only [ok_bind]
      apply WP.spec_bind (StructuralEquality.scalar_expr_eq_spec
        (terms.val[earlier.val]'hel).argument (terms.val[index.val]'hi).argument)
      intro equal hequal
      cases equal with
      | true =>
        rw [ite_eq_left rfl, spec_ok]
        dsimp only
        refine ⟨fun _ => ⟨earlier.val, hlt, ?_⟩, fun _ => rfl⟩
        simpa [argumentAt, List.getElem?_eq_getElem hel, List.getElem?_eq_getElem hi]
          using hequal.mp rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (Usize.add_spec (x := earlier) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hv : next.val = earlier.val + 1 := by simpa using hnext
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj hsame
        by_cases hbefore : j < earlier.val
        · exact hnot j hbefore hsame
        · have hjv : j = earlier.val := by omega
          subst j
          have he : (terms.val[earlier.val]'hel).argument = (terms.val[index.val]'hi).argument := by
            simpa [argumentAt, List.getElem?_eq_getElem hel, List.getElem?_eq_getElem hi] using hsame
          exact Bool.false_ne_true (hequal.mpr he)
    · rw [ite_eq_right hlt, spec_ok]
      have hnlt : ¬ earlier.val < index.val := hlt
      have hend : earlier.val = index.val := by omega
      dsimp only
      constructor
      · intro hfalse
        exact False.elim (Bool.false_ne_true hfalse)
      · rintro ⟨j, hj, hsame⟩
        exact False.elim (hnot j (by omega) hsame)
  · simp

noncomputable def coefficientAt (terms : List policy_residual.LogTerm)
    (argument : amount.ScalarExpr Std.Usize) (index : Nat) : ℚ :=
  match terms[index]? with
  | none => 0
  | some term => coefficientValue term argument

noncomputable def coefficientSum (terms : List policy_residual.LogTerm)
    (argument : amount.ScalarExpr Std.Usize) (count : Nat) : ℚ :=
  ∑ j ∈ Finset.range count, coefficientAt terms argument j

theorem argument_coefficient_spec (terms : Slice policy_residual.LogTerm) (index : Std.Usize)
    (B : Nat) (hi : index.val < terms.val.length) (hlen : terms.val.length < Usize.max)
    (hwf : ∀ term ∈ terms.val, QWF term.coefficient ∧ qLimbs term.coefficient ≤ B)
    (hcap : 2 * (terms.val.length * (B + 1) + B + 1) + 4 < Usize.max) :
    policy_residual.argument_coefficient terms index ⦃ value =>
      QWF value ∧ absQ value = coefficientSum terms.val (terms.val[index.val]'hi).argument terms.val.length ∧
      qLimbs value ≤ terms.val.length * (B + 1) ⦄ := by
  unfold policy_residual.argument_coefficient
  apply WP.spec_bind q_zero_spec
  intro zero ⟨hz, hzwf, hzl⟩
  unfold policy_residual.argument_coefficient_loop
  apply loop.spec_decr_nat
    (measure := fun s : num.Q × Std.Usize => terms.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ terms.val.length ∧ QWF s.1 ∧
      absQ s.1 = coefficientSum terms.val (terms.val[index.val]'hi).argument s.2.val ∧
      qLimbs s.1 ≤ s.2.val * (B + 1))
  · rintro ⟨total, term⟩ ⟨hle, htwf, htotal, htlimbs⟩
    dsimp only at *
    unfold policy_residual.argument_coefficient_loop.body
    by_cases hlt : term < Slice.len terms
    · rw [ite_eq_left hlt]
      have ht : term.val < terms.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec terms term ht)]
      simp only [ok_bind]
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec terms index hi)]
      simp only [ok_bind]
      have hterm := hwf _ (List.getElem_mem ht)
      apply WP.spec_bind (matching_coefficient_spec _ _ hterm.1)
      intro contribution ⟨hcwf, hc, hclimbs⟩
      have hmul := Nat.mul_le_mul_right (B + 1) hle
      apply WP.spec_bind (q_add_spec total contribution htwf hcwf (by have := hterm.2; omega))
      intro nextTotal ⟨hnextTotal, hnwf, hnlimbs⟩
      apply WP.spec_bind (Usize.add_spec (x := term) (y := 1#usize) (by simp; omega))
      intro next hnext
      have hnextval : next.val = term.val + 1 := by simpa using hnext
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, hnwf, ?_, ?_⟩, by omega⟩
      · rw [hnextTotal, htotal, hc, hnextval]
        simp [coefficientSum, Finset.sum_range_succ, coefficientAt, List.getElem?_eq_getElem ht]
      · rw [hnextval, Nat.add_mul, Nat.one_mul]
        have := hterm.2
        omega
    · rw [ite_eq_right hlt, spec_ok]
      have hend : term.val = terms.val.length := by
        have : ¬ term.val < terms.val.length := by simpa [Slice.len] using hlt
        omega
      exact ⟨htwf, by simpa [hend] using htotal, by simpa [hend] using htlimbs⟩
  · simp [coefficientSum, hz, hzwf, hzl]

def LogArgumentsWF (terms : List policy_residual.LogTerm) : Prop :=
  ∀ term ∈ terms, ScalarExprWF term.argument

noncomputable def groupedTerm (terms : List policy_residual.LogTerm) (hwf : LogArgumentsWF terms)
    (env : Std.Usize → ℚ) (index : Nat) : ℝ := by
  classical
  exact if hi : index < terms.length then
    if ∃ j, j < index ∧ argumentAt terms j = argumentAt terms index then 0 else
      (coefficientSum terms (terms[index]'hi).argument terms.length : ℝ) *
        Real.log (((absScalarExpr id (terms[index]'hi).argument
          (hwf _ (List.getElem_mem hi))).eval env : ℚ) : ℝ)
  else 0

noncomputable def groupedPrefix (terms : List policy_residual.LogTerm) (hwf : LogArgumentsWF terms)
    (env : Std.Usize → ℚ) (count : Nat) : ℝ :=
  ∑ j ∈ Finset.range count, groupedTerm terms hwf env j

def weightedCap (n C : Nat) : Nat := n * (C + 1) + C
def residualCap (n C : Nat) : Nat := C + n * (weightedCap n C + 1)

def RealEnclosure (result : opt.Opt policy_interval.ScalarInterval) (value : ℝ) : Prop :=
  match result with
  | .None => True
  | .Some interval => RealBetween (absQ interval.lower) (absQ interval.upper) value

theorem residual_loop_spec (terms : alloc.vec.Vec policy_residual.LogTerm)
    (bounds : Slice (opt.Opt policy_interval.ScalarInterval)) (logTerms : Std.U64) (B C : Nat)
    (hwf : LogArgumentsWF terms.val)
    (hcoeff : ∀ term ∈ terms.val, QWF term.coefficient ∧ qLimbs term.coefficient ≤ C)
    (hbounds : BoundsRepresentation bounds B)
    (hargument : ∀ term ∈ terms.val, intervalLimbCap B term.argument < Usize.max ∧
      1024 * Logarithm.logStorage (intervalLimbCap B term.argument) logTerms.val + 4096 < Usize.max ∧
      logEndpointCap B term.argument logTerms ≤ C)
    (hlen : terms.val.length < Usize.max)
    (hcap : 2 * (residualCap terms.val.length C + weightedCap terms.val.length C + C + 1) + 4 < Usize.max)
    (initial : policy_interval.ScalarInterval) (hi : IntervalFits initial C)
    (initialValue : (Std.Usize → ℚ) → ℝ)
    (hvalue : ∀ env, BoxContains bounds env →
      RealBetween (absQ initial.lower) (absQ initial.upper) (initialValue env)) :
    policy_residual.residual_interval_loop terms bounds logTerms initial 0#usize ⦃ result =>
      EnclosureFits result (residualCap terms.val.length C) ∧
      ∀ env, BoxContains bounds env →
        RealEnclosure result (initialValue env + groupedPrefix terms.val hwf env terms.val.length) ⦄ := by
  classical
  have hderef : (alloc.vec.Vec.deref terms).val = terms.val := by simp [alloc.vec.Vec.deref]
  unfold policy_residual.residual_interval_loop
  apply loop.spec_decr_nat
    (measure := fun s : policy_interval.ScalarInterval × Std.Usize => terms.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ terms.val.length ∧
      IntervalFits s.1 (C + s.2.val * (weightedCap terms.val.length C + 1)) ∧
      ∀ env, BoxContains bounds env → RealBetween (absQ s.1.lower) (absQ s.1.upper)
        (initialValue env + groupedPrefix terms.val hwf env s.2.val))
  · rintro ⟨current, index⟩ ⟨hile, hcurrent, hcurrentValue⟩
    dsimp only at *
    have hmul := Nat.mul_le_mul_right (weightedCap terms.val.length C + 1) hile
    have hcurrentBound : C + index.val * (weightedCap terms.val.length C + 1) ≤
        residualCap terms.val.length C := by unfold residualCap; omega
    unfold policy_residual.residual_interval_loop.body
    by_cases hlt : index < alloc.vec.Vec.len terms
    · rw [ite_eq_left hlt]
      have hit : index.val < terms.val.length := by simpa [alloc.vec.Vec.len] using hlt
      apply WP.spec_bind (earlier_argument_spec (alloc.vec.Vec.deref terms) index
        (by simpa [alloc.vec.Vec.deref] using hit)
        (by simpa [alloc.vec.Vec.deref] using hlen))
      intro earlier hearlier
      simp only [hderef] at hearlier
      cases earlier with
      | true =>
        simp only [↓reduceIte]
        have hseen : ∃ j, j < index.val ∧ argumentAt terms.val j = argumentAt terms.val index.val :=
          hearlier.mp rfl
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hnextval : next.val = index.val + 1 := by simpa using hnext
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, hcurrent.enlarge ?_, ?_⟩, by omega⟩
        · rw [hnextval, Nat.add_mul, Nat.one_mul]
          omega
        · intro env henv
          simpa [hnextval, groupedPrefix, Finset.sum_range_succ, groupedTerm, hit, hseen]
            using hcurrentValue env henv
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hunseen : ¬∃ j, j < index.val ∧ argumentAt terms.val j = argumentAt terms.val index.val :=
          fun h => Bool.false_ne_true (hearlier.mpr h)
        apply WP.spec_bind (argument_coefficient_spec (alloc.vec.Vec.deref terms) index C
          (by simpa [alloc.vec.Vec.deref] using hit)
          (by simpa [alloc.vec.Vec.deref] using hlen)
          (by simpa [alloc.vec.Vec.deref] using hcoeff)
          (by rw [hderef]; simp only [residualCap, weightedCap] at hcap; omega))
        intro coefficient ⟨hcwf, hcvalue, hcsize⟩
        simp only [hderef] at hcvalue hcsize
        apply WP.spec_bind (q_is_zero_spec coefficient hcwf)
        intro isZero hzero
        cases isZero with
        | true =>
          simp only [↓reduceIte]
          have hczero : coefficientSum terms.val (terms.val[index.val]'hit).argument terms.val.length = 0 :=
            hcvalue.symm.trans (hzero.mp rfl)
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hnextval : next.val = index.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, hcurrent.enlarge ?_, ?_⟩, by omega⟩
          · rw [hnextval, Nat.add_mul, Nat.one_mul]
            omega
          · intro env henv
            simpa [hnextval, groupedPrefix, Finset.sum_range_succ, groupedTerm, hit, hunseen, hczero]
              using hcurrentValue env henv
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, alloc.vec.Vec.index_slice_index]
          rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec terms index hit)]
          simp only [ok_bind]
          have harg := hargument _ (List.getElem_mem hit)
          have hargwf := hwf _ (List.getElem_mem hit)
          apply WP.spec_bind (log_expression_interval_spec _ bounds logTerms B hargwf hbounds harg.1 harg.2.1)
          intro logResult hlogResult
          cases logResult with
          | None => simp [EnclosureFits, RealEnclosure]
          | Some logInterval =>
            rcases hlogResult with ⟨hlogFits, hlogValue⟩
            apply WP.spec_bind (interval_singleton_spec coefficient hcwf)
            intro coefficientInterval hcoefficientInterval
            apply WP.spec_bind (interval_mul_spec coefficientInterval logInterval
              (terms.val.length * (C + 1)) C
              (hcoefficientInterval.1.enlarge hcsize)
              (hlogFits.enlarge harg.2.2)
              (by unfold residualCap weightedCap at hcap; omega))
            intro weighted hweighted
            have hweightedFits : IntervalFits weighted (weightedCap terms.val.length C) := hweighted.1
            apply WP.spec_bind (interval_add_spec current weighted
              (C + index.val * (weightedCap terms.val.length C + 1))
              (weightedCap terms.val.length C) hcurrent hweightedFits (by omega))
            intro nextInterval hnextInterval
            apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
            intro next hnext
            have hnextval : next.val = index.val + 1 := by simpa using hnext
            rw [spec_ok]
            dsimp only
            refine ⟨⟨by omega, hnextInterval.1.enlarge ?_, ?_⟩, by omega⟩
            · rw [hnextval, Nat.add_mul, Nat.one_mul]
              omega
            · intro env henv
              have hscaled := real_scaled_between (absQ coefficient) (hlogValue env henv).2
              have hweightedValue : RealBetween (absQ weighted.lower) (absQ weighted.upper)
                  ((absQ coefficient : ℝ) * Real.log
                    (((absScalarExpr id (terms.val[index.val]'hit).argument hargwf).eval env : ℚ) : ℝ)) := by
                simpa [hweighted.2.1, hweighted.2.2, productLower, productUpper,
                  hcoefficientInterval.2.1, hcoefficientInterval.2.2] using hscaled
              have hadded := real_between_add (hcurrentValue env henv) hweightedValue
              simpa [hnextInterval.2.1, hnextInterval.2.2, hnextval, groupedPrefix,
                Finset.sum_range_succ, groupedTerm, hit, hunseen, hcvalue, add_assoc] using hadded
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = terms.val.length := by
        have : ¬index.val < terms.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      refine ⟨?_, ?_⟩
      · simpa [EnclosureFits, hend, residualCap] using hcurrent
      · intro env henv
        simpa [RealEnclosure, hend] using hcurrentValue env henv
  · refine ⟨by simp, ?_, ?_⟩
    · simpa using hi
    · intro env henv
      simpa [groupedPrefix] using hvalue env henv

structure ResidualRepresentation (residual : policy_residual.PolicyResidual)
    (logTerms : Std.U64) (B C : Nat) : Prop where
  scalar_wf : ScalarExprWF residual.scalar
  arguments_wf : LogArgumentsWF residual.logarithms.val
  coefficients : ∀ term ∈ residual.logarithms.val,
    QWF term.coefficient ∧ qLimbs term.coefficient ≤ C
  scalar_size : intervalLimbCap B residual.scalar ≤ C
  arguments : ∀ term ∈ residual.logarithms.val,
    intervalLimbCap B term.argument < Usize.max ∧
    1024 * Logarithm.logStorage (intervalLimbCap B term.argument) logTerms.val + 4096 < Usize.max ∧
    logEndpointCap B term.argument logTerms ≤ C
  length : residual.logarithms.val.length < Usize.max
  storage : 2 * (residualCap residual.logarithms.val.length C +
    weightedCap residual.logarithms.val.length C + C + 1) + 4 < Usize.max

noncomputable def residualValue (residual : policy_residual.PolicyResidual)
    (hs : ScalarExprWF residual.scalar) (ha : LogArgumentsWF residual.logarithms.val)
    (env : Std.Usize → ℚ) : ℝ :=
  (((absScalarExpr id residual.scalar hs).eval env : ℚ) : ℝ) +
    groupedPrefix residual.logarithms.val ha env residual.logarithms.val.length

/-- The public executable entry point bounds the entire original symbolic residual at every
valuation in its proof region. Premises concern representation and machine storage only. -/
theorem residual_interval_spec (residual : policy_residual.PolicyResidual)
    (bounds : Slice (opt.Opt policy_interval.ScalarInterval)) (logTerms : Std.U64) (B C : Nat)
    (h : ResidualRepresentation residual logTerms B C) (hb : BoundsRepresentation bounds B) :
    policy_residual.residual_interval residual bounds logTerms ⦃ result =>
      EnclosureFits result (residualCap residual.logarithms.val.length C) ∧
      ∀ env, BoxContains bounds env →
        RealEnclosure result (residualValue residual h.scalar_wf h.arguments_wf env) ⦄ := by
  unfold policy_residual.residual_interval
  have hC : C < Usize.max := by have := h.storage; omega
  apply WP.spec_bind (expression_interval_spec residual.scalar bounds B h.scalar_wf hb
    (lt_of_le_of_lt h.scalar_size hC))
  intro result hresult
  cases result with
  | None => simp [EnclosureFits, RealEnclosure]
  | Some initial =>
    rcases hresult with ⟨hi, hv⟩
    exact residual_loop_spec residual.logarithms bounds logTerms B C h.arguments_wf
      h.coefficients hb h.arguments h.length h.storage initial (hi.enlarge h.scalar_size)
      (fun env => (((absScalarExpr id residual.scalar h.scalar_wf).eval env : ℚ) : ℝ))
      (by
        intro env henv
        have h := hv env henv
        exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩)

theorem residual_interval_sound (residual : policy_residual.PolicyResidual)
    (bounds : Slice (opt.Opt policy_interval.ScalarInterval)) (logTerms : Std.U64) (B C : Nat)
    (h : ResidualRepresentation residual logTerms B C) (hb : BoundsRepresentation bounds B)
    (interval : policy_interval.ScalarInterval)
    (checked : policy_residual.residual_interval residual bounds logTerms = ok (.Some interval)) :
    IntervalFits interval (residualCap residual.logarithms.val.length C) ∧
      ∀ env, BoxContains bounds env →
        RealBetween (absQ interval.lower) (absQ interval.upper)
          (residualValue residual h.scalar_wf h.arguments_wf env) := by
  have actual := residual_interval_spec residual bounds logTerms B C h hb
  rw [checked, spec_ok] at actual
  exact actual

end SemArb.Realization.PolicyResidual
