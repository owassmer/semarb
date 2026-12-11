import SemArb.Realization.PolicyStateCost
import SemArb.Realization.PolicyResidual
import SemArb.Realization.FeeExpression
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A positive source floor permits a logarithm lower bound on an unbounded domain.
Negative log coefficients use a global concavity tangent; no upper wealth bound is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace SemArb.Realization.PolicyLogBound

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyInvariant
open SemArb.Realization.PolicyResidual
open SemArb.Realization.PolicyState SemArb.Realization.PolicyStateCost

attribute [local instance] Classical.propDecidable

theorem log_tangent_upper (x anchor : ℝ) (hx : 0 < x) (ha : 0 < anchor) :
    Real.log x ≤ Real.log anchor + (x - anchor) / anchor := by
  have ht := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div (ne_of_gt hx) (ne_of_gt ha)] at ht
  have hdivision : (x - anchor) / anchor = x / anchor - 1 := by
    rw [sub_div, div_self (ne_of_gt ha)]
  rw [hdivision]
  linarith

theorem nonnegative_log_floor_lower (coefficient floor lower x : ℝ)
    (hc : 0 ≤ coefficient) (hf : 0 < floor) (hfx : floor ≤ x)
    (hl : lower ≤ Real.log floor) :
    coefficient * lower ≤ coefficient * Real.log x :=
  mul_le_mul_of_nonneg_left (le_trans hl (Real.log_le_log hf hfx)) hc

theorem nonpositive_log_tangent_lower (coefficient anchor upper x : ℝ)
    (hc : coefficient ≤ 0) (ha : 0 < anchor) (hx : 0 < x)
    (hu : Real.log anchor ≤ upper) :
    coefficient * (upper + (x - anchor) / anchor) ≤ coefficient * Real.log x := by
  exact mul_le_mul_of_nonpos_left
    (le_trans (log_tangent_upper x anchor hx ha) (add_le_add hu (le_refl _))) hc

/-- Lower endpoint enclosures give a lower chord precisely on the original supported
interval. No assertion is made outside that interval. -/
theorem log_secant_lower (floor ceiling lower upper x : ℝ)
    (hf : 0 < floor) (hwidth : floor < ceiling) (hfx : floor ≤ x) (hxc : x ≤ ceiling)
    (hl : lower ≤ Real.log floor) (hu : upper ≤ Real.log ceiling) :
    lower + (upper - lower) / (ceiling - floor) * (x - floor) ≤ Real.log x := by
  let a := (ceiling - x) / (ceiling - floor)
  let b := (x - floor) / (ceiling - floor)
  have hw : 0 < ceiling - floor := sub_pos.mpr hwidth
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hxc) (le_of_lt hw)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hfx) (le_of_lt hw)
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp [ne_of_gt hw]
    ring
  have hx : a * floor + b * ceiling = x := by
    dsimp [a, b]
    field_simp [ne_of_gt hw]
    ring
  have hconc := (StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi).2
    hf (lt_trans hf hwidth) ha hb hab
  simp only [smul_eq_mul] at hconc
  have hendpoints := add_le_add (mul_le_mul_of_nonneg_left hl ha)
    (mul_le_mul_of_nonneg_left hu hb)
  calc
    _ = a * lower + b * upper := by
      dsimp [a, b]
      field_simp [ne_of_gt hw]
      ring
    _ ≤ a * Real.log floor + b * Real.log ceiling := hendpoints
    _ ≤ Real.log x := by simpa only [hx] using hconc

theorem nonnegative_log_secant_lower (coefficient floor ceiling lower upper x : ℝ)
    (hc : 0 ≤ coefficient) (hf : 0 < floor) (hwidth : floor < ceiling)
    (hfx : floor ≤ x) (hxc : x ≤ ceiling)
    (hl : lower ≤ Real.log floor) (hu : upper ≤ Real.log ceiling) :
    coefficient * (lower + (upper - lower) / (ceiling - floor) * (x - floor)) ≤
      coefficient * Real.log x :=
  mul_le_mul_of_nonneg_left (log_secant_lower floor ceiling lower upper x hf hwidth hfx hxc hl hu) hc

def endpointStorage (N : Nat) (terms : Std.U64) : Nat :=
  3 * (4 * Logarithm.logStorage N terms.val + 8) + 1

/-- Storage of the exact secant slope from two input endpoints and two independently
proved logarithm enclosures. This is a limb count, never a financial-state bound. -/
def slopeStorage (N : Nat) (terms : Std.U64) : Nat :=
  2 * endpointStorage N terms + 2 * N + 2

def tangentExpression (constant slope anchor : num.Q) (argument : Expression) : Expression :=
  .Add (.Const constant) (.Mul (.Const slope) (.Add argument (.Neg (.Const anchor))))

theorem tangent_represents (constant slope anchor : num.Q) (argument : Expression)
    (hc : QWF constant) (hs : QWF slope) (ha : QWF anchor) (he : ScalarExprWF argument) :
    Represents (tangentExpression constant slope anchor argument)
      (fun env => absQ constant + absQ slope * (expressionValue argument env - absQ anchor)) := by
  apply represents_add
  · exact FeeExpression.represents_constant constant hc
  · apply FeeExpression.represents_multiply
    · exact FeeExpression.represents_constant slope hs
    · exact represents_subtract argument (.Const anchor) _ _ (expression_represents argument he)
        (FeeExpression.represents_constant anchor ha)

/-- Tangent storage is linear in the original argument syntax and the independently
proved numeric endpoint/slope sizes. It never asks for a size bound on a computed AST. -/
theorem tangent_storage (constant slope anchor : num.Q) (argument : Expression)
    (B N C D : Nat) (hc : qLimbs constant ≤ C + D) (hs : qLimbs slope ≤ C + N)
    (ha : qLimbs anchor ≤ N) :
    formLimbCap (tangentExpression constant slope anchor argument) ≤ C + N + formLimbCap argument + 3 ∧
    expressionCost B (tangentExpression constant slope anchor argument) ≤
      expressionCost B argument + 2 * C + D + 2 * N + 7 ∧
    remainderCost B (tangentExpression constant slope anchor argument) ≤
      remainderCost B argument + 2 * C + D + 2 * N + 9 := by
  simp only [tangentExpression, formLimbCap, expressionCost, remainderCost]
  omega

theorem tangent_value (constant slope anchor : num.Q) (argument : Expression)
    (hc : QWF constant) (hs : QWF slope) (ha : QWF anchor) (he : ScalarExprWF argument)
    (coefficient upper : ℚ) (hconstant : absQ constant = coefficient * upper)
    (hslope : absQ slope = coefficient / absQ anchor) (env : Std.Usize → ℚ) :
    (expressionValue (tangentExpression constant slope anchor argument) env : ℝ) =
      (coefficient : ℝ) * ((upper : ℝ) +
        ((expressionValue argument env : ℝ) - (absQ anchor : ℝ)) / (absQ anchor : ℝ)) := by
  rw [represents_value _ _ (tangent_represents constant slope anchor argument hc hs ha he) env,
    hconstant, hslope]
  push_cast
  ring

def floorExpression (argument : Expression) (floor : num.Q) : Expression :=
  .Add argument (.Neg (.Const floor))

theorem floor_represents (argument : Expression) (floor : num.Q)
    (ha : ScalarExprWF argument) (hf : QWF floor) :
    Represents (floorExpression argument floor)
      (fun env => expressionValue argument env - absQ floor) :=
  represents_subtract argument (.Const floor) _ _ (expression_represents argument ha)
    (FeeExpression.represents_constant floor hf)

/-- The positive-argument obligation uses the original expression and floor. Its
state-form coefficients and remainder are bounded before the constructor runs. -/
theorem floor_form_spec (state : Slice Std.Usize) (argument : Expression) (floor : num.Q)
    (B : Nat) (ha : ScalarExprWF argument) (hf : QWF floor)
    (hform : formLimbCap argument + 2 ≤ B) (hlen : state.val.length < Usize.max)
    (hcap : 2 * (B + 1) + 4 < Usize.max) :
    policy_state.state_form state (floorExpression argument floor) ⦃ claim =>
      ConstraintResources claim B ∧
      expressionCost B claim.remainder ≤ remainderCost B argument + qLimbs floor + 5 ∧
      ∀ env, constraintValue state.val claim env = expressionValue argument env - absQ floor ⦄ := by
  have hrepresentation := floor_represents argument floor ha hf
  have hbound : formLimbCap (floorExpression argument floor) ≤ B := by
    simpa only [floorExpression, formLimbCap] using hform
  refine spec_mono (state_form_storage_spec state (floorExpression argument floor) B
    hrepresentation.1 hlen (by omega)) ?_
  rintro claim ⟨hclaim, hcost⟩
  have h := formRep_mono state.val (expressionValue (floorExpression argument floor))
    (formLimbCap (floorExpression argument floor)) B claim hclaim hbound
  refine ⟨h.2.1, ?_, ?_⟩
  · simp only [floorExpression, remainderCost, expressionCost] at hcost
    omega
  · intro env
    rw [h.2.2 env]
    exact represents_value _ _ hrepresentation env

def ceilingExpression (argument : Expression) (ceiling : num.Q) : Expression :=
  .Add (.Const ceiling) (.Neg argument)

theorem ceiling_form_spec (state : Slice Std.Usize) (argument : Expression) (ceiling : num.Q)
    (B : Nat) (ha : ScalarExprWF argument) (hc : QWF ceiling)
    (hform : formLimbCap argument + 2 ≤ B) (hlen : state.val.length < Usize.max)
    (hcap : 2 * (B + 1) + 4 < Usize.max) :
    policy_state.state_form state (ceilingExpression argument ceiling) ⦃ claim =>
      ConstraintResources claim B ∧
      expressionCost B claim.remainder ≤ remainderCost B argument + qLimbs ceiling + 5 ∧
      ∀ env, constraintValue state.val claim env = absQ ceiling - expressionValue argument env ⦄ := by
  have hrepresentation : Represents (ceilingExpression argument ceiling)
      (fun env => absQ ceiling - expressionValue argument env) :=
    represents_subtract (.Const ceiling) argument _ _
      (FeeExpression.represents_constant ceiling hc) (expression_represents argument ha)
  have hbound : formLimbCap (ceilingExpression argument ceiling) ≤ B := by
    simp only [ceilingExpression, formLimbCap]
    omega
  refine spec_mono (state_form_storage_spec state (ceilingExpression argument ceiling) B
    hrepresentation.1 hlen (by omega)) ?_
  rintro claim ⟨hclaim, hcost⟩
  have h := formRep_mono state.val (expressionValue (ceilingExpression argument ceiling))
    (formLimbCap (ceilingExpression argument ceiling)) B claim hclaim hbound
  refine ⟨h.2.1, ?_, ?_⟩
  · simp only [ceilingExpression, remainderCost, expressionCost] at hcost
    omega
  · intro env
    rw [h.2.2 env]
    exact represents_value _ _ hrepresentation env

def contributionFormCap (K N : Nat) (argument : Expression) : Nat :=
  K + N + formLimbCap argument + 3

def contributionCost (B K N D : Nat) (argument : Expression) : Nat :=
  expressionCost B argument + 2 * K + D + 2 * N + 7

def contributionRemainderCost (B K N D : Nat) (argument : Expression) : Nat :=
  remainderCost B argument + 2 * K + D + 2 * N + 9

def ContributionStorage (expression argument : Expression) (B K N D : Nat) : Prop :=
  ScalarExprWF expression ∧
  formLimbCap expression ≤ contributionFormCap K N argument ∧
  expressionCost B expression ≤ contributionCost B K N D argument ∧
  remainderCost B expression ≤ contributionRemainderCost B K N D argument

theorem constant_contribution_storage (constant : num.Q) (argument : Expression)
    (B K N D : Nat) (hwf : QWF constant) (hsize : qLimbs constant ≤ K + D) :
    ContributionStorage (.Const constant) argument B K N D := by
  refine ⟨hwf, ?_, ?_, ?_⟩ <;>
    simp only [formLimbCap, expressionCost, remainderCost,
      contributionFormCap, contributionCost, contributionRemainderCost] <;> omega

theorem tangent_contribution_storage (constant slope anchor : num.Q) (argument : Expression)
    (B K N D : Nat) (hc : QWF constant) (hs : QWF slope) (ha : QWF anchor)
    (he : ScalarExprWF argument) (hcs : qLimbs constant ≤ K + D)
    (hss : qLimbs slope ≤ K + N) (has : qLimbs anchor ≤ N) :
    ContributionStorage (tangentExpression constant slope anchor argument) argument B K N D :=
  ⟨(tangent_represents constant slope anchor argument hc hs ha he).1,
    tangent_storage constant slope anchor argument B N K D hcs hss has⟩

noncomputable def needsWitness (terms : List policy_residual.LogTerm) (index : Nat) : Prop := by
  classical
  exact if hi : index < terms.length then
    (¬∃ earlier, earlier < index ∧ argumentAt terms earlier = argumentAt terms index) ∧
      coefficientSum terms (terms[index]'hi).argument terms.length ≠ 0
  else False

noncomputable def witnessCount (terms : List policy_residual.LogTerm) (count : Nat) : Nat := by
  classical
  exact ∑ index ∈ Finset.range count, if needsWitness terms index then 1 else 0

theorem witnessCount_zero (terms : List policy_residual.LogTerm) : witnessCount terms 0 = 0 := by
  simp [witnessCount]

theorem witnessCount_succ (terms : List policy_residual.LogTerm) (index : Nat) :
    witnessCount terms (index + 1) = witnessCount terms index +
      if needsWitness terms index then 1 else 0 := by
  classical
  simp only [witnessCount, Finset.sum_range_succ]

theorem witnessCount_le (terms : List policy_residual.LogTerm) (count : Nat) :
    witnessCount terms count ≤ count := by
  induction count with
  | zero => simp [witnessCount_zero]
  | succ count ih =>
    classical
    rw [witnessCount_succ]
    split_ifs <;> omega

theorem groupedTerm_inactive (terms : List policy_residual.LogTerm) (hwf : LogArgumentsWF terms)
    (env : Std.Usize → ℚ) (index : Nat) (hinactive : ¬needsWitness terms index) :
    groupedTerm terms hwf env index = 0 := by
  classical
  by_cases hi : index < terms.length
  · simp only [needsWitness, dite_eq_left hi, not_and_or, not_not] at hinactive
    rcases hinactive with hearlier | hzero
    · simp [groupedTerm, hi, hearlier]
    · simp only [groupedTerm, dite_eq_left hi]
      split_ifs <;> simp [hzero]
  · simp [groupedTerm, hi]

theorem groupedTerm_active (terms : List policy_residual.LogTerm) (hwf : LogArgumentsWF terms)
    (env : Std.Usize → ℚ) (index : Nat) (hi : index < terms.length)
    (hactive : needsWitness terms index) :
    groupedTerm terms hwf env index =
      (coefficientSum terms (terms[index]'hi).argument terms.length : ℝ) *
        Real.log (expressionValue (terms[index]'hi).argument env : ℝ) := by
  classical
  simp only [needsWitness, dite_eq_left hi] at hactive
  simp only [groupedTerm, dite_eq_left hi, ite_eq_right hactive.1,
    expressionValue, dite_eq_left (hwf _ (List.getElem_mem hi))]

def witnessFloor : policy_log_bound.LogBoundWitness → num.Q
  | .Monotone floor _ => floor
  | .Tangent floor _ _ => floor
  | .Secant floor _ _ _ => floor

def WitnessCeiling (witness : policy_log_bound.LogBoundWitness) (value : ℚ) : Prop :=
  match witness with
  | .Monotone _ _ | .Tangent _ _ _ => True
  | .Secant _ _ ceiling _ => value ≤ absQ ceiling

def WitnessRepresentation (N : Nat) : policy_log_bound.LogBoundWitness → Prop
  | .Monotone floor _ => QWF floor ∧ qLimbs floor ≤ N
  | .Tangent floor _ anchor =>
      QWF floor ∧ qLimbs floor ≤ N ∧ PosQWF anchor ∧ posQLimbs anchor ≤ N
  | .Secant floor _ ceiling _ =>
      QWF floor ∧ qLimbs floor ≤ N ∧ QWF ceiling ∧ qLimbs ceiling ≤ N

def BoundExpressionResult (coefficient : num.Q) (argument : Expression)
    (witness : policy_log_bound.LogBoundWitness) (terms : Std.U64)
    (B K N : Nat) : opt.Opt Expression → Prop
  | .None => True
  | .Some expression =>
      ContributionStorage expression argument B K (slopeStorage N terms) (endpointStorage N terms) ∧
      ∀ env, 0 < absQ (witnessFloor witness) →
        absQ (witnessFloor witness) ≤ expressionValue argument env →
        WitnessCeiling witness (expressionValue argument env) →
        (expressionValue expression env : ℝ) ≤
          (absQ coefficient : ℝ) * Real.log (expressionValue argument env : ℝ)

def SecantResult (coefficient : num.Q) (argument : Expression) (floor ceiling : num.Q)
    (terms : Std.U64) (B K N : Nat) : opt.Opt Expression → Prop
  | .None => True
  | .Some expression =>
      ContributionStorage expression argument B K (slopeStorage N terms) (endpointStorage N terms) ∧
      ∀ env, 0 < absQ floor → absQ floor ≤ expressionValue argument env →
        expressionValue argument env ≤ absQ ceiling →
        (expressionValue expression env : ℝ) ≤
          (absQ coefficient : ℝ) * Real.log (expressionValue argument env : ℝ)

/-- Refinement of the exact endpoint arithmetic, including refusal of nonpositive width
and of the wrong coefficient direction. Endpoint logarithms are computed by the verified
enclosure kernel; no real number or approximate slope enters the executable certificate. -/
theorem secant_bound_expression_spec (coefficient : num.Q) (argument : Expression)
    (floor ceiling : num.Q) (terms : Std.U64) (B K N : Nat)
    (hc : QWF coefficient) (hcs : qLimbs coefficient ≤ K) (ha : ScalarExprWF argument)
    (hf : QWF floor) (hfs : qLimbs floor ≤ N) (hu : QWF ceiling) (hus : qLimbs ceiling ≤ N)
    (hlog : 1024 * Logarithm.logStorage N terms.val + 4096 < Usize.max)
    (hcap : 2 * (K + slopeStorage N terms) + 4 < Usize.max) :
    policy_log_bound.secant_bound_expression coefficient argument floor ceiling terms ⦃ result =>
      SecantResult coefficient argument floor ceiling terms B K N result ⦄ := by
  have hn : N ≤ slopeStorage N terms := by unfold slopeStorage; omega
  have hd : endpointStorage N terms ≤ slopeStorage N terms := by unfold slopeStorage; omega
  have hnumeric := hcap
  unfold slopeStorage at hnumeric
  unfold policy_log_bound.secant_bound_expression
  apply WP.spec_bind (q_is_positive_spec coefficient hc)
  intro positive hpositive
  cases positive with
  | false => simp [SecantResult]
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (q_sub_spec ceiling floor hu hf (by omega))
    rintro width ⟨hwidthValue, hwidthWF, hwidthSize⟩
    cases width with
    | Zero => simp [SecantResult]
    | Of sign width =>
      cases sign with
      | Neg => simp [SecantResult]
      | Pos =>
        have hwidthValue : absPosQ width = absQ ceiling - absQ floor := by
          simpa only [absQ, absSignQ, one_mul] using hwidthValue
        have hww : PosQWF width := hwidthWF
        have hws : posQLimbs width ≤ 2 * N + 1 := by
          simpa only [qLimbs] using le_trans hwidthSize (by omega)
        have hwidth : absQ floor < absQ ceiling := by
          have h := absPosQ_pos width hww
          rw [hwidthValue] at h
          linarith
        apply WP.spec_bind (Logarithm.log_interval_spec floor terms N hf hfs hlog)
        intro lower hlower
        cases lower with
        | None => simp [SecantResult]
        | Some lower =>
          obtain ⟨_, hlw, hle, hls, _⟩ := hlower
          apply WP.spec_bind (Logarithm.log_interval_spec ceiling terms N hu hus hlog)
          intro upper hupper
          cases upper with
          | None => simp [SecantResult]
          | Some upper =>
            obtain ⟨_, huw, hue, hus', _⟩ := hupper
            have hll : qLimbs lower.lower ≤ endpointStorage N terms := hls
            have hul : qLimbs upper.lower ≤ endpointStorage N terms := hus'
            apply WP.spec_bind (q_mul_spec coefficient lower.lower hc hlw.1 (by omega))
            rintro constant ⟨hconstant, hcw, hcss⟩
            simp only [constant_expression_eq, ok_bind]
            apply WP.spec_bind (q_sub_spec upper.lower lower.lower huw.1 hlw.1 (by omega))
            rintro difference ⟨hdifference, hdw, hds⟩
            apply WP.spec_bind (q_over_spec difference .Pos width hdw hww (by omega))
            rintro quotient ⟨hquotient, hqw, hqs⟩
            apply WP.spec_bind (q_mul_spec coefficient quotient hc hqw (by omega))
            rintro slope ⟨hslope, hsw, hss⟩
            simp only [constant_expression_eq, subtract_expression_eq,
              FeeExpression.multiply_expression_eq, add_expression_eq, ok_bind, spec_ok, SecantResult]
            change ContributionStorage (tangentExpression constant slope floor argument) argument
              B K (slopeStorage N terms) (endpointStorage N terms) ∧ _
            refine ⟨tangent_contribution_storage constant slope floor argument B K
              (slopeStorage N terms) (endpointStorage N terms) hcw hsw hf ha (by omega)
              (by unfold slopeStorage; omega) (by omega), ?_⟩
            intro env hfloor hargument hceiling
            change (expressionValue (tangentExpression constant slope floor argument) env : ℝ) ≤ _
            rw [represents_value _ _ (tangent_represents constant slope floor argument hcw hsw hf ha) env,
              hconstant, hslope, hquotient, hdifference]
            simp only [absSignQ, one_mul, hwidthValue]
            push_cast
            convert nonnegative_log_secant_lower (absQ coefficient : ℝ) (absQ floor : ℝ)
              (absQ ceiling : ℝ) (absQ lower.lower : ℝ) (absQ upper.lower : ℝ)
              (expressionValue argument env : ℝ)
              (by exact_mod_cast le_of_lt (hpositive.mp rfl))
              (by exact_mod_cast hfloor) (by exact_mod_cast hwidth)
              (by exact_mod_cast hargument) (by exact_mod_cast hceiling) hle.1 hue.1 using 1 <;> ring

/-- The actual constructor returns a lower bound for the original weighted logarithm.
Its directional checks reject a tangent for a positive coefficient and a monotone floor
for a negative coefficient. All machine bounds refer to the source syntax and inputs. -/
theorem log_bound_expression_spec (coefficient : num.Q) (argument : Expression)
    (witness : policy_log_bound.LogBoundWitness) (terms : Std.U64) (B K N : Nat)
    (hc : QWF coefficient) (hcs : qLimbs coefficient ≤ K) (ha : ScalarExprWF argument)
    (hw : WitnessRepresentation N witness)
    (hlog : 1024 * Logarithm.logStorage N terms.val + 4096 < Usize.max)
    (hcap : 2 * (K + slopeStorage N terms) + 4 < Usize.max) :
    policy_log_bound.log_bound_expression coefficient argument witness terms ⦃ result =>
      BoundExpressionResult coefficient argument witness terms B K N result ⦄ := by
  have hnumeric := hcap
  unfold slopeStorage at hnumeric
  cases witness with
  | Monotone floor proof =>
    obtain ⟨hfw, hfs⟩ := hw
    rw [policy_log_bound.log_bound_expression]
    apply WP.spec_bind (q_is_positive_spec coefficient hc)
    intro positive hpositive
    cases positive with
    | false => simp [BoundExpressionResult]
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (Logarithm.log_interval_spec floor terms N hfw hfs hlog)
      intro logarithm hlogarithm
      cases logarithm with
      | None => simp [BoundExpressionResult]
      | Some logarithm =>
        obtain ⟨_hfloorPositive, hlogwf, hencloses, hls, _hus⟩ := hlogarithm
        have hl : qLimbs logarithm.lower ≤ endpointStorage N terms := hls
        apply WP.spec_bind (q_mul_spec coefficient logarithm.lower hc hlogwf.1 (by omega))
        rintro product ⟨hproduct, hpw, hps⟩
        simp only [constant_expression_eq, ok_bind, spec_ok, BoundExpressionResult]
        refine ⟨constant_contribution_storage product argument B K (slopeStorage N terms) (endpointStorage N terms)
          hpw (by omega), ?_⟩
        intro env hfloor hargument _
        rw [represents_value _ _ (FeeExpression.represents_constant product hpw) env, hproduct]
        push_cast
        exact nonnegative_log_floor_lower (absQ coefficient : ℝ) (absQ floor : ℝ)
          (absQ logarithm.lower : ℝ) (expressionValue argument env : ℝ)
          (by exact_mod_cast le_of_lt (hpositive.mp rfl))
          (by exact_mod_cast hfloor) (by exact_mod_cast hargument) hencloses.1
  | Tangent floor proof anchor =>
    obtain ⟨_hfw, _hfs, haw, has⟩ := hw
    rw [policy_log_bound.log_bound_expression]
    apply WP.spec_bind (q_is_negative_spec coefficient hc)
    intro negative hnegative
    cases negative with
    | false => simp [BoundExpressionResult]
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (posQ_to_q_spec anchor haw)
      rintro anchorQ ⟨haq, haqw, haqs⟩
      apply WP.spec_bind (Logarithm.log_interval_spec anchorQ terms N haqw (by omega) hlog)
      intro logarithm hlogarithm
      cases logarithm with
      | None => simp [BoundExpressionResult]
      | Some logarithm =>
        obtain ⟨hanchorPositive, hlogwf, hencloses, _hls, hus⟩ := hlogarithm
        have hu : qLimbs logarithm.upper ≤ endpointStorage N terms := hus
        apply WP.spec_bind (q_mul_spec coefficient logarithm.upper hc hlogwf.2 (by omega))
        rintro product ⟨hproduct, hpw, hps⟩
        simp only [constant_expression_eq, ok_bind]
        apply WP.spec_bind (q_over_spec coefficient .Pos anchor hc haw (by omega))
        rintro slope ⟨hslope, hsw, hss⟩
        simp only [subtract_expression_eq,
          FeeExpression.multiply_expression_eq, add_expression_eq, ok_bind, spec_ok,
          BoundExpressionResult]
        change ContributionStorage (tangentExpression product slope anchorQ argument) argument
          B K (slopeStorage N terms) (endpointStorage N terms) ∧ _
        refine ⟨tangent_contribution_storage product slope anchorQ argument B K (slopeStorage N terms)
          (endpointStorage N terms) hpw hsw haqw ha (by omega)
          (by unfold slopeStorage; omega) (by unfold slopeStorage; omega), ?_⟩
        intro env hfloor hargument _
        change (expressionValue (tangentExpression product slope anchorQ argument) env : ℝ) ≤ _
        rw [tangent_value product slope anchorQ argument hpw hsw haqw ha
          (absQ coefficient) (absQ logarithm.upper) hproduct
          (by simpa only [absSignQ, one_mul, haq] using hslope) env]
        exact nonpositive_log_tangent_lower (absQ coefficient : ℝ) (absQ anchorQ : ℝ)
          (absQ logarithm.upper : ℝ) (expressionValue argument env : ℝ)
          (by exact_mod_cast le_of_lt (hnegative.mp rfl))
          (by exact_mod_cast hanchorPositive)
          (by exact_mod_cast lt_of_lt_of_le hfloor hargument) hencloses.2
  | Secant floor proof ceiling ceilingProof =>
    obtain ⟨hfw, hfs, hcw, hcs'⟩ := hw
    simpa only [policy_log_bound.log_bound_expression, BoundExpressionResult, witnessFloor,
      WitnessCeiling, SecantResult] using
      secant_bound_expression_spec coefficient argument floor ceiling terms B K N hc hcs ha
        hfw hfs hcw hcs' hlog hcap

end SemArb.Realization.PolicyLogBound
