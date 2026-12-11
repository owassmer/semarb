import SemArb.Realization.LinearKernel
import SemArb.World.PolicyCertificate

/-!
# Refinement of the time-normalized policy certificate

The functions below are the functions extracted from `exact::policy_certificate`.
Arithmetic bounds describe the machine representation and do not assume the
numerical certificate inequalities that the kernel checks.
-/

set_option autoImplicit false

namespace SemArb.Realization.PolicyCertificate

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers
open SemArb.Realization.LinearKernel

theorem bellman_excess_spec (gain nextBias currentBias rate duration : num.Q)
    (hg : QWF gain) (hn : QWF nextBias) (hc : QWF currentBias)
    (hr : QWF rate) (ht : QWF duration)
    (hcap : 2 * (qLimbs gain + qLimbs nextBias + qLimbs currentBias +
      qLimbs rate + qLimbs duration + 2) + 4 < Usize.max) :
    policy_certificate.bellman_excess gain nextBias currentBias rate duration
      ⦃ excess => absQ excess =
          SemArb.World.PolicyCertificate.bellmanExcess
            (absQ gain) (absQ nextBias) (absQ currentBias) (absQ rate) (absQ duration) ∧
        QWF excess ∧ qLimbs excess ≤ qLimbs gain + qLimbs nextBias +
          qLimbs currentBias + qLimbs rate + qLimbs duration + 3 ⦄ := by
  unfold policy_certificate.bellman_excess
  apply WP.spec_bind (q_add_spec gain nextBias hg hn (by omega))
  intro first ⟨hfirst, hwffirst, hsizefirst⟩
  apply WP.spec_bind (q_sub_spec first currentBias hwffirst hc (by omega))
  intro second ⟨hsecond, hwfsecond, hsizesecond⟩
  apply WP.spec_bind (q_mul_spec rate duration hr ht (by omega))
  intro clock ⟨hclock, hwfclock, hsizeclock⟩
  refine spec_mono (q_sub_spec second clock hwfsecond hwfclock (by omega)) ?_
  rintro excess ⟨hexcess, hwfexcess, hsizeexcess⟩
  exact ⟨by simpa [SemArb.World.PolicyCertificate.bellmanExcess, hfirst, hsecond, hclock]
    using hexcess, hwfexcess, by omega⟩

theorem flow_contribution_spec (occupancy probability : num.Q) (outgoing : Bool)
    (ho : QWF occupancy) (hp : QWF probability)
    (hcap : 2 * (2 * qLimbs occupancy + qLimbs probability) + 4 < Usize.max) :
    policy_certificate.flow_contribution occupancy outgoing probability
      ⦃ flow => absQ flow = SemArb.World.PolicyCertificate.flowContribution
          (absQ occupancy) (absQ probability) outgoing ∧
        QWF flow ∧ qLimbs flow ≤ 2 * qLimbs occupancy + qLimbs probability + 1 ⦄ := by
  unfold policy_certificate.flow_contribution
  apply WP.spec_bind (q_mul_spec occupancy probability ho hp (by omega))
  intro inflow ⟨hinflow, hwfinflow, hsizeinflow⟩
  cases outgoing with
  | false =>
    refine spec_mono (q_neg_spec inflow hwfinflow) ?_
    rintro flow ⟨hflow, hwfflow, hsizeflow⟩
    exact ⟨by simp [SemArb.World.PolicyCertificate.flowContribution, hflow, hinflow],
      hwfflow, by omega⟩
  | true =>
    refine spec_mono (q_sub_spec occupancy inflow ho hwfinflow (by omega)) ?_
    rintro flow ⟨hflow, hwfflow, hsizeflow⟩
    exact ⟨by simp [SemArb.World.PolicyCertificate.flowContribution, hflow, hinflow],
      hwfflow, by omega⟩

theorem mass_contribution_spec (occupancy : num.Q) (outgoing : Bool)
    (ho : QWF occupancy) :
    policy_certificate.mass_contribution occupancy outgoing
      ⦃ mass => absQ mass = (if outgoing then absQ occupancy else 0) ∧
        QWF mass ∧ qLimbs mass ≤ qLimbs occupancy ⦄ := by
  cases outgoing with
  | false => simp [policy_certificate.mass_contribution, num.Q.zero, absQ, QWF, qLimbs]
  | true => simp [policy_certificate.mass_contribution, q_clone_eq, ho]

theorem expected_bias_spec (probabilities bias : Slice num.Q) (B : Nat)
    (hp : SliceWF probabilities B) (hb : SliceWF bias B)
    (hlen : probabilities.val.length = bias.val.length)
    (hindex : probabilities.val.length < Usize.max)
    (hcap : 2 * (probabilities.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max) :
    policy_certificate.expected_bias probabilities bias
      ⦃ value => absQ value = dot probabilities bias ∧ QWF value ∧
        qLimbs value ≤ probabilities.val.length * (2 * B + 1) ⦄ := by
  have h := dot_q_spec probabilities bias B hp hb hlen hindex hcap
  have heq : Slice.len probabilities = Slice.len bias := by
    apply UScalar.eq_of_val_eq
    simpa [Slice.len] using hlen
  have hloop : policy_certificate.expected_bias_loop probabilities bias =
      certificate.dot_q_loop probabilities bias := by rfl
  have hwrapped : certificate.dot_q probabilities bias = (do
      let value ← policy_certificate.expected_bias probabilities bias
      ok (opt.Opt.Some value)) := by
    unfold certificate.dot_q policy_certificate.expected_bias
    simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hloop]
    simp [num.Q.zero]
  rw [hwrapped] at h
  cases hvalue : policy_certificate.expected_bias probabilities bias <;> simp_all

/-! A homogeneity certificate is relative to the declared transformation of the
governing term's inputs. It does not prove that a source calls a quantity variable
"fixed" or "capital proportional"; that source-to-model binding is explicit. -/

def ScalingRelation (degree : policy_certificate.ExpressionScaling)
    (capital before after : ℚ) : Prop :=
  match degree with
  | .Zero => before = 0 ∧ after = 0
  | .Fixed => after = before
  | .Capital => after = capital * before

def ScalingResult (result : opt.Opt policy_certificate.ExpressionScaling)
    (capital before after : ℚ) : Prop :=
  match result with
  | .None => True
  | .Some degree => ScalingRelation degree capital before after

theorem common_scaling_spec (left right : policy_certificate.ExpressionScaling)
    (capital a a' b b' : ℚ)
    (ha : ScalingRelation left capital a a')
    (hb : ScalingRelation right capital b b') :
    policy_certificate.common_scaling left right ⦃ result =>
      match result with
      | .None => True
      | .Some degree => ScalingRelation degree capital a a' ∧
          ScalingRelation degree capital b b' ⦄ := by
  cases left <;> cases right <;>
    simp_all [policy_certificate.common_scaling, ScalingRelation]

theorem product_scaling_spec (left right : policy_certificate.ExpressionScaling)
    (capital a a' b b' : ℚ)
    (ha : ScalingRelation left capital a a')
    (hb : ScalingRelation right capital b b') :
    policy_certificate.product_scaling left right ⦃ result =>
      ScalingResult result capital (a * b) (a' * b') ⦄ := by
  cases left <;> cases right <;>
    simp_all [policy_certificate.product_scaling, ScalingRelation, ScalingResult, mul_assoc, mul_left_comm]

private theorem scaling_add (degree : policy_certificate.ExpressionScaling)
    (capital a a' b b' : ℚ)
    (ha : ScalingRelation degree capital a a')
    (hb : ScalingRelation degree capital b b') :
    ScalingRelation degree capital (a + b) (a' + b') := by
  cases degree <;> simp_all [ScalingRelation, mul_add]

private theorem scaling_neg (degree : policy_certificate.ExpressionScaling)
    (capital a a' : ℚ) (ha : ScalingRelation degree capital a a') :
    ScalingRelation degree capital (-a) (-a') := by
  cases degree <;> simp_all [ScalingRelation]

private theorem scaling_min (degree : policy_certificate.ExpressionScaling)
    (capital a a' b b' : ℚ) (hk : 0 < capital)
    (ha : ScalingRelation degree capital a a')
    (hb : ScalingRelation degree capital b b') :
    ScalingRelation degree capital (min a b) (min a' b') := by
  cases degree <;> simp_all [ScalingRelation, mul_min_of_nonneg _ _ (le_of_lt hk)]

private theorem scaling_max (degree : policy_certificate.ExpressionScaling)
    (capital a a' b b' : ℚ) (hk : 0 < capital)
    (ha : ScalingRelation degree capital a a')
    (hb : ScalingRelation degree capital b b') :
    ScalingRelation degree capital (max a b) (max a' b') := by
  cases degree <;> simp_all [ScalingRelation, mul_max_of_nonneg _ _ (le_of_lt hk)]

private theorem scaling_le_iff (degree : policy_certificate.ExpressionScaling)
    (capital a a' b b' : ℚ) (hk : 0 < capital)
    (ha : ScalingRelation degree capital a a')
    (hb : ScalingRelation degree capital b b') :
    a' ≤ b' ↔ a ≤ b := by
  cases degree with
  | Zero => simp_all [ScalingRelation]
  | Fixed => simp_all [ScalingRelation]
  | Capital =>
    simp only [ScalingRelation] at ha hb
    rw [ha, hb]
    constructor <;> intro h <;> nlinarith

private theorem rounding_zero (mode : SemArb.World.Rounding) (quantum : SemArb.World.Quantum) :
    mode.apply quantum 0 = 0 := by
  cases mode <;> norm_num [SemArb.World.Rounding.apply, SemArb.World.Rounding.steps]

private theorem common_scaling_binary (left right : policy_certificate.ExpressionScaling)
    (capital a a' b b' : ℚ) (operation : ℚ → ℚ → ℚ)
    (ha : ScalingRelation left capital a a') (hb : ScalingRelation right capital b b')
    (hoperation : ∀ degree, ScalingRelation degree capital a a' →
      ScalingRelation degree capital b b' →
      ScalingRelation degree capital (operation a b) (operation a' b')) :
    policy_certificate.common_scaling left right ⦃ result =>
      ScalingResult result capital (operation a b) (operation a' b') ⦄ := by
  refine spec_mono (common_scaling_spec left right capital a a' b b' ha hb) ?_
  intro result hresult
  cases result with
  | None => trivial
  | Some degree => exact hoperation degree hresult.1 hresult.2

private theorem common_scaling_conditional (yes no : policy_certificate.ExpressionScaling)
    (capital a a' b b' : ℚ) (condition nextCondition : Prop)
    [Decidable condition] [Decidable nextCondition]
    (ha : ScalingRelation yes capital a a') (hb : ScalingRelation no capital b b')
    (hcondition : nextCondition ↔ condition) :
    policy_certificate.common_scaling yes no ⦃ result =>
      ScalingResult result capital (if condition then a else b)
        (if nextCondition then a' else b') ⦄ := by
  refine spec_mono (common_scaling_spec yes no capital a a' b b' ha hb) ?_
  intro result hresult
  cases result with
  | None => trivial
  | Some degree =>
    by_cases hc : condition
    · simpa [ScalingResult, hc, hcondition.mpr hc] using hresult.1
    · have hn : ¬ nextCondition := fun h => hc (hcondition.mp h)
      simpa [ScalingResult, hc, hn] using hresult.2

private theorem scaling_div_fixed (degree : policy_certificate.ExpressionScaling)
    (capital a a' denominator : ℚ) (ha : ScalingRelation degree capital a a') :
    ScalingRelation degree capital (a / denominator) (a' / denominator) := by
  cases degree <;> simp_all [ScalingRelation, mul_div_assoc]

/-- The actual syntax checker establishes a scaling law for the mathematical governing
expression. Its input transformation is an explicit model assumption, not a statement
about the correctness of the checker or the optimizer's supplied numerical gains. -/
theorem expression_scaling_spec
    (expression : amount.ScalarExpr Std.Usize)
    (inputs : Slice policy_certificate.InputScaling)
    (capital : ℚ) (beforeEnv afterEnv : Std.Usize → ℚ)
    (hk : 0 < capital)
    (hinputs : ∀ (i : Std.Usize) (hi : i.val < inputs.val.length),
      match inputs.val[i.val]'hi with
      | .Fixed => afterEnv i = beforeEnv i
      | .Capital => afterEnv i = capital * beforeEnv i)
    (he : ScalarExprWF expression) :
    policy_certificate.expression_scaling expression inputs ⦃ result =>
      ScalingResult result capital
        ((absScalarExpr id expression he).eval beforeEnv)
        ((absScalarExpr id expression he).eval afterEnv) ⦄ := by
  induction expression with
  | Const value =>
    rw [policy_certificate.expression_scaling]
    apply WP.spec_bind (q_is_zero_spec value he)
    intro zero hzero
    by_cases hz : zero = true
    · rw [ite_eq_left hz]
      simp [ScalingResult, ScalingRelation, absScalarExpr, SemArb.World.ScalarExpr.eval,
        hzero.mp hz]
    · rw [ite_eq_right hz]
      simp [ScalingResult, ScalingRelation, absScalarExpr, SemArb.World.ScalarExpr.eval]
  | Input input =>
    rw [policy_certificate.expression_scaling]
    by_cases hge : input ≥ Slice.len inputs
    · rw [ite_eq_left hge]
      simp [ScalingResult]
    · rw [ite_eq_right hge]
      have hi : input.val < inputs.val.length := by simpa [Slice.len] using hge
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec inputs input (by simpa [Slice.length] using hi))]
      simp only [ok_bind]
      have hinput := hinputs input hi
      cases hkind : inputs.val[input.val] <;>
        simp_all [ScalingResult, ScalingRelation, absScalarExpr, SemArb.World.ScalarExpr.eval]
  | Add a b iha ihb =>
    rw [policy_certificate.expression_scaling]
    apply WP.spec_bind (iha he.1)
    intro left hleft
    apply WP.spec_bind (ihb he.2)
    intro right hright
    cases left with
    | None => simp [ScalingResult]
    | Some left =>
      cases right with
      | None => simp [ScalingResult]
      | Some right =>
        simpa [absScalarExpr, SemArb.World.ScalarExpr.eval] using
          common_scaling_binary left right capital _ _ _ _ (· + ·) hleft hright
            (fun degree => scaling_add degree capital _ _ _ _)
  | Mul a b iha ihb =>
    rw [policy_certificate.expression_scaling]
    apply WP.spec_bind (iha he.1)
    intro left hleft
    apply WP.spec_bind (ihb he.2)
    intro right hright
    cases left with
    | None => simp [ScalingResult]
    | Some left =>
      cases right with
      | None => simp [ScalingResult]
      | Some right =>
        simpa [absScalarExpr, SemArb.World.ScalarExpr.eval] using
          product_scaling_spec left right capital _ _ _ _ hleft hright
  | Neg a iha =>
    rw [policy_certificate.expression_scaling]
    refine spec_mono (iha he) ?_
    intro result hresult
    cases result with
    | None => trivial
    | Some degree =>
      simpa [ScalingResult, absScalarExpr, SemArb.World.ScalarExpr.eval] using
        scaling_neg degree capital _ _ hresult
  | DivOr a b otherwise iha ihb ihotherwise =>
    rw [policy_certificate.expression_scaling]
    apply WP.spec_bind (iha he.1)
    intro numerator hn
    apply WP.spec_bind (ihb he.2.1)
    intro denominator hd
    apply WP.spec_bind (ihotherwise he.2.2)
    intro fallback hf
    cases numerator with
    | None => simp [ScalingResult]
    | Some numerator =>
      cases denominator with
      | None => simp [ScalingResult]
      | Some denominator =>
        cases fallback with
        | None => simp [ScalingResult]
        | Some fallback =>
          simp only [ScalingResult] at hn hd hf
          cases denominator with
          | Zero =>
            simp only [ScalingRelation] at hd
            simpa [ScalingResult, absScalarExpr, SemArb.World.ScalarExpr.eval, hd.1, hd.2] using hf
          | Fixed =>
            simp only [ScalingRelation] at hd
            have hquotient := scaling_div_fixed numerator capital _ _
              ((absScalarExpr id b he.2.1).eval beforeEnv) hn
            have hzero : ((absScalarExpr id b he.2.1).eval afterEnv = 0) ↔
                ((absScalarExpr id b he.2.1).eval beforeEnv = 0) := by rw [hd]
            simpa [absScalarExpr, SemArb.World.ScalarExpr.eval, hd] using
              common_scaling_conditional numerator fallback capital _ _ _ _
                (((absScalarExpr id b he.2.1).eval beforeEnv) ≠ 0)
                (((absScalarExpr id b he.2.1).eval afterEnv) ≠ 0)
                hquotient hf (not_congr hzero)
          | Capital =>
            simp only [ScalingRelation] at hd
            have hzero : ((absScalarExpr id b he.2.1).eval afterEnv = 0) ↔
                ((absScalarExpr id b he.2.1).eval beforeEnv = 0) := by
              rw [hd, mul_eq_zero]
              simp [ne_of_gt hk]
            cases numerator with
            | Fixed => simp [ScalingResult]
            | Zero =>
              simp only [ScalingRelation] at hn
              have hquotient : ScalingRelation .Zero capital
                  (((absScalarExpr id a he.1).eval beforeEnv) / ((absScalarExpr id b he.2.1).eval beforeEnv))
                  (((absScalarExpr id a he.1).eval afterEnv) / ((absScalarExpr id b he.2.1).eval afterEnv)) := by
                simp [ScalingRelation, hn.1, hn.2]
              simpa [absScalarExpr, SemArb.World.ScalarExpr.eval] using
                common_scaling_conditional .Zero fallback capital _ _ _ _
                  (((absScalarExpr id b he.2.1).eval beforeEnv) ≠ 0)
                  (((absScalarExpr id b he.2.1).eval afterEnv) ≠ 0)
                  hquotient hf (not_congr hzero)
            | Capital =>
              simp only [ScalingRelation] at hn
              have hquotient : ScalingRelation .Fixed capital
                  (((absScalarExpr id a he.1).eval beforeEnv) / ((absScalarExpr id b he.2.1).eval beforeEnv))
                  (((absScalarExpr id a he.1).eval afterEnv) / ((absScalarExpr id b he.2.1).eval afterEnv)) := by
                simp [ScalingRelation, hn, hd, mul_div_mul_left _ _ (ne_of_gt hk)]
              simpa [absScalarExpr, SemArb.World.ScalarExpr.eval] using
                common_scaling_conditional .Fixed fallback capital _ _ _ _
                  (((absScalarExpr id b he.2.1).eval beforeEnv) ≠ 0)
                  (((absScalarExpr id b he.2.1).eval afterEnv) ≠ 0)
                  hquotient hf (not_congr hzero)
  | Least a b iha ihb =>
    rw [policy_certificate.expression_scaling]
    apply WP.spec_bind (iha he.1)
    intro left hleft
    apply WP.spec_bind (ihb he.2)
    intro right hright
    cases left with
    | None => simp [ScalingResult]
    | Some left =>
      cases right with
      | None => simp [ScalingResult]
      | Some right =>
        simpa [absScalarExpr, SemArb.World.ScalarExpr.eval] using
          common_scaling_binary left right capital _ _ _ _ min hleft hright
            (fun degree => scaling_min degree capital _ _ _ _ hk)
  | Greatest a b iha ihb =>
    rw [policy_certificate.expression_scaling]
    apply WP.spec_bind (iha he.1)
    intro left hleft
    apply WP.spec_bind (ihb he.2)
    intro right hright
    cases left with
    | None => simp [ScalingResult]
    | Some left =>
      cases right with
      | None => simp [ScalingResult]
      | Some right =>
        simpa [absScalarExpr, SemArb.World.ScalarExpr.eval] using
          common_scaling_binary left right capital _ _ _ _ max hleft hright
            (fun degree => scaling_max degree capital _ _ _ _ hk)
  | IfLe a b whenLe otherwise iha ihb ihwhenLe ihotherwise =>
    rw [policy_certificate.expression_scaling]
    apply WP.spec_bind (iha he.1)
    intro left hleft
    apply WP.spec_bind (ihb he.2.1)
    intro right hright
    cases left with
    | None => simp [ScalingResult]
    | Some left =>
      cases right with
      | None => simp [ScalingResult]
      | Some right =>
        apply WP.spec_bind (common_scaling_spec left right capital _ _ _ _ hleft hright)
        intro comparison hcomparison
        cases comparison with
        | None => simp [ScalingResult]
        | Some degree =>
          have hcondition := scaling_le_iff degree capital _ _ _ _ hk hcomparison.1 hcomparison.2
          apply WP.spec_bind (ihwhenLe he.2.2.1)
          intro yes hyes
          apply WP.spec_bind (ihotherwise he.2.2.2)
          intro no hno
          cases yes with
          | None => simp [ScalingResult]
          | Some yes =>
            cases no with
            | None => simp [ScalingResult]
            | Some no =>
              simpa [absScalarExpr, SemArb.World.ScalarExpr.eval] using
                common_scaling_conditional yes no capital _ _ _ _ _ _ hyes hno hcondition
  | Round mode quantum a iha =>
    rw [policy_certificate.expression_scaling]
    apply WP.spec_bind (iha he.2)
    intro result hresult
    cases result with
    | None => simp [ScalingResult]
    | Some degree =>
      cases degree with
      | Zero =>
        simp only [ScalingResult, ScalingRelation] at hresult
        simp [ScalingResult, ScalingRelation, absScalarExpr, SemArb.World.ScalarExpr.eval,
          hresult.1, hresult.2, rounding_zero]
      | Fixed =>
        simp only [ScalingResult, ScalingRelation] at hresult
        simp [ScalingResult, ScalingRelation, absScalarExpr, SemArb.World.ScalarExpr.eval, hresult]
      | Capital => simp [ScalingResult]

def OnEstablished {T : Type} (verdict : certificate.Verdict T) (claim : Prop) : Prop :=
  match verdict with
  | .Established _ => claim
  | .Refuted _ _ _ | .Rejected _ => True

theorem check_posting_scaling_spec
    (entry : policy_certificate.PolicyPosting) (capital : ℚ)
    (beforeEnv afterEnv : Std.Usize → ℚ) (hk : 0 < capital)
    (he : ScalarExprWF entry.term.expression)
    (hinputs : ∀ (i : Std.Usize) (hi : i.val < entry.term_input_scaling.val.length),
      match entry.term_input_scaling.val[i.val]'hi with
      | .Fixed => afterEnv i = beforeEnv i
      | .Capital => afterEnv i = capital * beforeEnv i) :
    policy_certificate.check_posting_scaling entry .CapitalNormalized ⦃ verdict =>
      OnEstablished verdict
        (((absScalarExpr id entry.term.expression he).eval afterEnv) =
          capital * ((absScalarExpr id entry.term.expression he).eval beforeEnv)) ⦄ := by
  unfold policy_certificate.check_posting_scaling
  by_cases hsize : alloc.vec.Vec.len entry.term_input_scaling != entry.term.input_count
  · rw [ite_eq_left hsize]
    simp [policy_certificate.rejected, OnEstablished]
  · rw [ite_eq_right hsize]
    apply WP.spec_bind (expression_scaling_spec entry.term.expression
      (alloc.vec.Vec.deref entry.term_input_scaling) capital beforeEnv afterEnv hk
      (by simpa [alloc.vec.Vec.deref] using hinputs) he)
    intro result hresult
    cases result with
    | None => simp [policy_certificate.rejected, OnEstablished]
    | Some degree =>
      cases degree with
      | Zero =>
        simp only [ScalingResult, ScalingRelation] at hresult
        simp [OnEstablished, hresult.1, hresult.2]
      | Fixed => simp [policy_certificate.rejected, OnEstablished]
      | Capital => simpa [OnEstablished, ScalingResult, ScalingRelation] using hresult

structure MomentWF (moment : policy_certificate.PolicyActionMoments) (states B : Nat) : Prop where
  lower_wf : QWF moment.gain_lower
  upper_wf : QWF moment.gain_upper
  duration_wf : QWF moment.duration
  lower_size : qLimbs moment.gain_lower ≤ B
  upper_size : qLimbs moment.gain_upper ≤ B
  duration_size : qLimbs moment.duration ≤ B
  transition_wf : SliceWF (alloc.vec.Vec.deref moment.next_state_probability) B
  transition_length : moment.next_state_probability.val.length = states

theorem spec_value {T : Type} (computation : Result T) (claim : T → Prop)
    (hspec : computation ⦃ value => claim value ⦄) :
    ∃ value, computation = ok value ∧ claim value := by
  cases hvalue : computation <;> simp_all

def TermHomogeneous (entry : policy_certificate.PolicyPosting) : Prop :=
  ∃ he : ScalarExprWF entry.term.expression,
    ∀ (capital : ℚ), 0 < capital → ∀ (beforeEnv afterEnv : Std.Usize → ℚ),
      (∀ (i : Std.Usize) (hi : i.val < entry.term_input_scaling.val.length),
        match entry.term_input_scaling.val[i.val]'hi with
        | .Fixed => afterEnv i = beforeEnv i
        | .Capital => afterEnv i = capital * beforeEnv i) →
      ((absScalarExpr id entry.term.expression he).eval afterEnv) =
        capital * ((absScalarExpr id entry.term.expression he).eval beforeEnv)

/-- Acceptance preserves the universal transformation law, not just the law at the
single capital amount at which the recorded posting happened to be evaluated. -/
theorem check_posting_scaling_homogeneous_spec (entry : policy_certificate.PolicyPosting)
    (he : ScalarExprWF entry.term.expression) :
    policy_certificate.check_posting_scaling entry .CapitalNormalized
      ⦃ verdict => OnEstablished verdict (TermHomogeneous entry) ⦄ := by
  have htotal := check_posting_scaling_spec entry 1 (fun _ => 0) (fun _ => 0)
    (by norm_num) he (by intro i hi; cases entry.term_input_scaling.val[i.val]'hi <;> simp)
  obtain ⟨verdict, hresult, _⟩ := spec_value _ _ htotal
  rw [hresult, spec_ok]
  cases verdict with
  | Refuted kind loc violation => trivial
  | Rejected reason => trivial
  | Established checked =>
    refine ⟨he, ?_⟩
    intro capital hk beforeEnv afterEnv hinputs
    have h := check_posting_scaling_spec entry capital beforeEnv afterEnv hk he hinputs
    rw [hresult, spec_ok] at h
    exact h

end SemArb.Realization.PolicyCertificate
