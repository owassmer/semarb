import SemArb.Realization.PolicyPrimitives
import SemArb.Realization.GrowthLinear

set_option autoImplicit false

namespace SemArb.Realization.PolicyCertificate

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.GrowthLinear

def actionUpperExcess (action : policy_certificate.PolicyAction)
    (moment : policy_certificate.PolicyActionMoments) (bias : alloc.vec.Vec num.Q) (rate : num.Q) : ℚ :=
  SemArb.World.PolicyCertificate.bellmanExcess (absQ moment.gain_upper)
    (dot (alloc.vec.Vec.deref moment.next_state_probability) (alloc.vec.Vec.deref bias))
    (absQ (bias.val.getD action.from_state.val .Zero)) (absQ rate) (absQ moment.duration)

def UpperInequalities (model : policy_certificate.PolicyModel)
    (witness : policy_certificate.PolicyWitness)
    (moments : Slice policy_certificate.PolicyActionMoments) : Prop :=
  ∀ (j : Nat) (ha : j < model.actions.val.length) (hm : j < moments.val.length),
    actionUpperExcess (model.actions.val[j]'ha) (moments.val[j]'hm)
      witness.upper_bias witness.upper_rate ≤ 0

def UnitVerdict (verdict : certificate.Verdict Unit) (claim : Prop) : Prop :=
  match verdict with
  | .Established _ => claim
  | .Refuted _ _ _ | .Rejected _ => ¬ claim

theorem check_policy_upper_spec
    (model : policy_certificate.PolicyModel) (witness : policy_certificate.PolicyWitness)
    (moments : Slice policy_certificate.PolicyActionMoments) (B : Nat)
    (hlen : moments.val.length = model.actions.val.length)
    (hfrom : ∀ action ∈ model.actions.val, action.from_state.val < model.states.val.length)
    (hmoments : ∀ moment ∈ moments.val, MomentWF moment model.states.val.length B)
    (hbias : SliceWF (alloc.vec.Vec.deref witness.upper_bias) B)
    (hbiaslen : witness.upper_bias.val.length = model.states.val.length)
    (hrate : QWF witness.upper_rate) (hratesize : qLimbs witness.upper_rate ≤ B)
    (haindex : model.actions.val.length < Usize.max)
    (hsindex : model.states.val.length < Usize.max)
    (hcap : 2 * (model.states.val.length * (2 * B + 1) + 4 * B + 2) + 4 < Usize.max) :
    policy_certificate.check_policy_upper model witness moments ⦃ verdict =>
      UnitVerdict verdict (UpperInequalities model witness moments) ⦄ := by
  unfold policy_certificate.check_policy_upper policy_certificate.check_policy_upper_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => model.actions.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ model.actions.val.length ∧
      ∀ (j : Nat) (hj : j < i.val) (ha : j < model.actions.val.length)
        (hm : j < moments.val.length),
        actionUpperExcess (model.actions.val[j]'ha) (moments.val[j]'hm)
          witness.upper_bias witness.upper_rate ≤ 0)
  · intro i ⟨hile, hprevious⟩
    unfold policy_certificate.check_policy_upper_loop.body
    by_cases hlt : i < alloc.vec.Vec.len model.actions
    · rw [ite_eq_left hlt]
      have hi : i.val < model.actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have him : i.val < moments.val.length := by omega
      let action := model.actions.val[i.val]'hi
      let moment := moments.val[i.val]'him
      have hmoment := hmoments moment (List.getElem_mem him)
      have htransitionlen : (alloc.vec.Vec.deref moment.next_state_probability).val.length =
          model.states.val.length := by
        simpa [alloc.vec.Vec.deref] using hmoment.transition_length
      have hs : action.from_state.val < witness.upper_bias.val.length := by
        rw [hbiaslen]
        exact hfrom action (List.getElem_mem hi)
      have hcurrent := hbias (witness.upper_bias.val[action.from_state.val]'hs)
        (by simp [alloc.vec.Vec.deref])
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec moments i (by simpa [Slice.length] using him))]
      simp only [ok_bind]
      apply WP.spec_bind (expected_bias_spec
        (alloc.vec.Vec.deref moment.next_state_probability)
        (alloc.vec.Vec.deref witness.upper_bias) B hmoment.transition_wf hbias
        (by simp [alloc.vec.Vec.deref, hmoment.transition_length, hbiaslen])
        (by simpa [alloc.vec.Vec.deref, hmoment.transition_length] using hsindex)
        (by rw [htransitionlen]; omega))
      intro nextBias ⟨hnext, hnextwf, hnextsize⟩
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.actions i
        (by simpa [alloc.vec.Vec.length] using hi))]
      simp only [ok_bind]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec witness.upper_bias action.from_state
        (by simpa [alloc.vec.Vec.length] using hs))]
      simp only [ok_bind]
      have hnextcap : qLimbs nextBias ≤ model.states.val.length * (2 * B + 1) := by
        simpa only [htransitionlen] using hnextsize
      apply WP.spec_bind (bellman_excess_spec moment.gain_upper nextBias
        (witness.upper_bias.val[action.from_state.val]'hs) witness.upper_rate moment.duration
        hmoment.upper_wf hnextwf hcurrent.1 hrate hmoment.duration_wf
        (by have := hmoment.upper_size; have := hmoment.duration_size; omega))
      intro excess ⟨hexcess, hexcesswf, _⟩
      have hvalue : absQ excess = actionUpperExcess action moment witness.upper_bias witness.upper_rate := by
        unfold actionUpperExcess
        rw [List.getD_eq_getElem _ _ hs]
        simpa only [hnext] using hexcess
      apply WP.spec_bind (q_is_positive_spec excess hexcesswf)
      intro positive hpositive
      by_cases hpos : positive = true
      · rw [ite_eq_left hpos]
        simp only [policy_certificate.refuted, ok_bind, spec_ok]
        change ¬ UpperInequalities model witness moments
        intro hall
        have hbound := hall i.val hi him
        have hbad := hpositive.mp hpos
        rw [hvalue] at hbad
        exact (not_lt_of_ge hbound) hbad
      · rw [ite_eq_right hpos]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hnextIndex
        have hn : next.val = i.val + 1 := by simpa using hnextIndex
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj hja hjm
        by_cases hjold : j < i.val
        · exact hprevious j hjold hja hjm
        · have hji : j = i.val := by omega
          subst j
          have hnot : ¬ 0 < absQ excess := fun h => hpos (hpositive.mpr h)
          simpa [action, moment, hvalue] using (le_of_not_gt hnot)
    · rw [ite_eq_right hlt, spec_ok]
      have hi : i.val = model.actions.val.length := by
        have : ¬ i.val < model.actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro j hja hjm
      exact hprevious j (by omega) hja hjm
  · simp

/-! Shape, canonical-number and memory-resource assumptions for one joint law.
No probability, funding, stationarity or Bellman inequality is assumed here. -/

structure LawDomain (model : policy_certificate.PolicyModel)
    (witness : policy_certificate.PolicyWitness)
    (moments : Slice policy_certificate.PolicyActionMoments) (law : Std.Usize) (B : Nat) : Prop where
  moments_length : moments.val.length = model.actions.val.length
  moments_wf : ∀ moment ∈ moments.val, MomentWF moment model.states.val.length B
  action_states : ∀ action ∈ model.actions.val, action.from_state.val < model.states.val.length
  occupancy_index : law.val < witness.occupancy.val.length
  bias_index : law.val < witness.lower_bias.val.length
  occupancy_length : (witness.occupancy.val[law.val]'occupancy_index).val.length = model.actions.val.length
  occupancy_wf : SliceWF (alloc.vec.Vec.deref (witness.occupancy.val[law.val]'occupancy_index)) B
  bias_length : (witness.lower_bias.val[law.val]'bias_index).val.length = model.states.val.length
  bias_wf : SliceWF (alloc.vec.Vec.deref (witness.lower_bias.val[law.val]'bias_index)) B
  policy_length : witness.action_probability.val.length = model.actions.val.length
  policy_wf : SliceWF (alloc.vec.Vec.deref witness.action_probability) B
  rate_wf : QWF witness.lower_rate
  rate_size : qLimbs witness.lower_rate ≤ B
  actions_index : model.actions.val.length < Usize.max
  states_index : model.states.val.length < Usize.max

def actionLimbCap (states B : Nat) : Nat := states * (2 * B + 1) + 5 * B + 3

def actionLowerContribution (action : policy_certificate.PolicyAction)
    (moment : policy_certificate.PolicyActionMoments) (policy : num.Q)
    (bias : alloc.vec.Vec num.Q) (rate : num.Q) (state : Std.Usize) : ℚ :=
  if action.from_state = state then absQ policy *
    SemArb.World.PolicyCertificate.bellmanExcess (absQ moment.gain_lower)
      (dot (alloc.vec.Vec.deref moment.next_state_probability) (alloc.vec.Vec.deref bias))
      (absQ (bias.val.getD state.val .Zero)) (absQ rate) (absQ moment.duration)
  else 0

theorem policy_action_lower_excess_spec
    (model : policy_certificate.PolicyModel) (witness : policy_certificate.PolicyWitness)
    (moments : Slice policy_certificate.PolicyActionMoments) (law state action : Std.Usize)
    (B : Nat) (h : LawDomain model witness moments law B)
    (hs : state.val < model.states.val.length) (ha : action.val < model.actions.val.length)
    (hcap : 2 * (actionLimbCap model.states.val.length B + 2) + 4 < Usize.max) :
    policy_certificate.policy_action_lower_excess model witness moments law state action
      ⦃ value => absQ value = actionLowerContribution
          (model.actions.val[action.val]'ha)
          (moments.val[action.val]'(by rw [h.moments_length]; exact ha))
          (witness.action_probability.val[action.val]'(by rw [h.policy_length]; exact ha))
          (witness.lower_bias.val[law.val]'h.bias_index) witness.lower_rate state ∧
        QWF value ∧ qLimbs value ≤ actionLimbCap model.states.val.length B ⦄ := by
  have ham : action.val < moments.val.length := by rw [h.moments_length]; exact ha
  have hap : action.val < witness.action_probability.val.length := by rw [h.policy_length]; exact ha
  let act := model.actions.val[action.val]'ha
  let moment := moments.val[action.val]'ham
  let bias := witness.lower_bias.val[law.val]'h.bias_index
  have hmoment := h.moments_wf moment (List.getElem_mem ham)
  have hbs : state.val < bias.val.length := by simpa [bias, h.bias_length] using hs
  have hcurrent := h.bias_wf (bias.val[state.val]'hbs)
    (by simp [alloc.vec.Vec.deref, bias])
  have hpolicy := h.policy_wf (witness.action_probability.val[action.val]'hap)
    (by simp [alloc.vec.Vec.deref])
  have htransitionlen : (alloc.vec.Vec.deref moment.next_state_probability).val.length =
      model.states.val.length := by simpa [alloc.vec.Vec.deref] using hmoment.transition_length
  unfold policy_certificate.policy_action_lower_excess
  simp only [alloc.vec.Vec.index_slice_index]
  rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.actions action
    (by simpa [alloc.vec.Vec.length] using ha))]
  simp only [ok_bind]
  by_cases hfrom : act.from_state = state
  · have hnot : ¬ (act.from_state != state) := by simp [hfrom]
    rw [ite_eq_right hnot]
    rw [eq_ok_of_spec_eq (Slice.index_usize_spec moments action (by simpa [Slice.length] using ham))]
    simp only [ok_bind]
    rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec witness.lower_bias law
      (by simpa [alloc.vec.Vec.length] using h.bias_index))]
    simp only [ok_bind]
    apply WP.spec_bind (expected_bias_spec (alloc.vec.Vec.deref moment.next_state_probability)
      (alloc.vec.Vec.deref bias) B hmoment.transition_wf h.bias_wf
      (by simp [alloc.vec.Vec.deref, bias, hmoment.transition_length, h.bias_length])
      (by rw [htransitionlen]; exact h.states_index)
      (by rw [htransitionlen]; unfold actionLimbCap at hcap; omega))
    intro nextBias ⟨hnext, hnextwf, hnextsize⟩
    rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec bias state
      (by simpa [alloc.vec.Vec.length] using hbs))]
    simp only [ok_bind]
    have hnextcap : qLimbs nextBias ≤ model.states.val.length * (2 * B + 1) := by
      simpa only [htransitionlen] using hnextsize
    apply WP.spec_bind (bellman_excess_spec moment.gain_lower nextBias (bias.val[state.val]'hbs)
      witness.lower_rate moment.duration hmoment.lower_wf hnextwf hcurrent.1 h.rate_wf hmoment.duration_wf
      (by have := hmoment.lower_size; have := hmoment.duration_size; have := h.rate_size
          unfold actionLimbCap at hcap; omega))
    intro excess ⟨hexcess, hexcesswf, hexcesssize⟩
    rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec witness.action_probability action
      (by simpa [alloc.vec.Vec.length] using hap))]
    simp only [ok_bind]
    refine spec_mono (q_mul_spec (witness.action_probability.val[action.val]'hap) excess hpolicy.1 hexcesswf
      (by have := hmoment.lower_size; have := hmoment.duration_size; have := h.rate_size
          unfold actionLimbCap at hcap; omega)) ?_
    rintro value ⟨hvalue, hvaluewf, hvaluesize⟩
    refine ⟨?_, hvaluewf, ?_⟩
    · change absQ value = actionLowerContribution act moment _ bias witness.lower_rate state
      unfold actionLowerContribution
      rw [ite_eq_left hfrom, List.getD_eq_getElem _ _ hbs]
      simpa [hexcess, hnext] using hvalue
    · have := hmoment.lower_size
      have := hmoment.duration_size
      have := h.rate_size
      unfold actionLimbCap
      omega
  · have hne : act.from_state != state := by simp [hfrom]
    rw [ite_eq_left hne]
    refine spec_mono q_zero_spec ?_
    rintro value ⟨hvalue, hvaluewf, hvaluesize⟩
    refine ⟨?_, hvaluewf, by omega⟩
    change absQ value = actionLowerContribution act moment _ bias witness.lower_rate state
    simp [actionLowerContribution, hfrom, hvalue]

def sumPrefix {n : Nat} (f : Fin n → ℚ) (count : Nat) : ℚ :=
  ∑ j ∈ Finset.range count, if hj : j < n then f ⟨j, hj⟩ else 0

@[simp] theorem sumPrefix_zero {n : Nat} (f : Fin n → ℚ) : sumPrefix f 0 = 0 := by
  simp [sumPrefix]

theorem sumPrefix_succ {n : Nat} (f : Fin n → ℚ) (j : Nat) (hj : j < n) :
    sumPrefix f (j + 1) = sumPrefix f j + f ⟨j, hj⟩ := by
  simp [sumPrefix, Finset.sum_range_succ, hj]

def flowTerm {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : Slice policy_certificate.PolicyActionMoments} {law : Std.Usize} {B : Nat}
    (h : LawDomain model witness moments law B) (state : Std.Usize)
    (hs : state.val < model.states.val.length) (j : Fin model.actions.val.length) : ℚ :=
  let moment := moments.val[j.val]'(by rw [h.moments_length]; exact j.isLt)
  let hm := h.moments_wf moment (List.getElem_mem (by rw [h.moments_length]; exact j.isLt))
  let occupancy := witness.occupancy.val[law.val]'h.occupancy_index
  SemArb.World.PolicyCertificate.flowContribution
    (absQ (occupancy.val[j.val]'(by rw [h.occupancy_length]; exact j.isLt)))
    (absQ (moment.next_state_probability.val[state.val]'(by rw [hm.transition_length]; exact hs)))
    (decide ((model.actions.val[j.val]'j.isLt).from_state = state))

def massTerm {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : Slice policy_certificate.PolicyActionMoments} {law : Std.Usize} {B : Nat}
    (h : LawDomain model witness moments law B) (state : Std.Usize)
    (j : Fin model.actions.val.length) : ℚ :=
  let occupancy := witness.occupancy.val[law.val]'h.occupancy_index
  if (model.actions.val[j.val]'j.isLt).from_state = state then
    absQ (occupancy.val[j.val]'(by rw [h.occupancy_length]; exact j.isLt)) else 0

def lowerTerm {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : Slice policy_certificate.PolicyActionMoments} {law : Std.Usize} {B : Nat}
    (h : LawDomain model witness moments law B) (state : Std.Usize)
    (j : Fin model.actions.val.length) : ℚ :=
  actionLowerContribution (model.actions.val[j.val]'j.isLt)
    (moments.val[j.val]'(by rw [h.moments_length]; exact j.isLt))
    (witness.action_probability.val[j.val]'(by rw [h.policy_length]; exact j.isLt))
    (witness.lower_bias.val[law.val]'h.bias_index) witness.lower_rate state

def StateTotalsSpec {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : Slice policy_certificate.PolicyActionMoments} {law : Std.Usize} {B : Nat}
    (h : LawDomain model witness moments law B) (state : Std.Usize)
    (hs : state.val < model.states.val.length) (totals : policy_certificate.PolicyStateTotals) : Prop :=
  absQ totals.flow = sumPrefix (flowTerm h state hs) model.actions.val.length ∧
  absQ totals.mass = sumPrefix (massTerm h state) model.actions.val.length ∧
  absQ totals.lower_excess = sumPrefix (lowerTerm h state) model.actions.val.length ∧
  QWF totals.flow ∧ QWF totals.mass ∧ QWF totals.lower_excess ∧
  qLimbs totals.flow ≤ model.actions.val.length * (actionLimbCap model.states.val.length B + 1) ∧
  qLimbs totals.mass ≤ model.actions.val.length * (actionLimbCap model.states.val.length B + 1) ∧
  qLimbs totals.lower_excess ≤ model.actions.val.length * (actionLimbCap model.states.val.length B + 1)

theorem policy_state_totals_spec
    (model : policy_certificate.PolicyModel) (witness : policy_certificate.PolicyWitness)
    (moments : Slice policy_certificate.PolicyActionMoments) (law state : Std.Usize)
    (B : Nat) (h : LawDomain model witness moments law B)
    (hs : state.val < model.states.val.length)
    (hcap : 2 * (model.actions.val.length * (actionLimbCap model.states.val.length B + 1) +
      actionLimbCap model.states.val.length B + 4) + 4 < Usize.max) :
    policy_certificate.policy_state_totals model witness moments law state
      ⦃ totals => StateTotalsSpec h state hs totals ⦄ := by
  let C := actionLimbCap model.states.val.length B
  have hBC : 3 * B + 1 ≤ C := by dsimp [C, actionLimbCap]; omega
  have hhelper : 2 * (C + 2) + 4 < Usize.max := by dsimp [C] at *; omega
  unfold policy_certificate.policy_state_totals
  apply WP.spec_bind q_zero_spec
  intro zero ⟨hzero, hzerowf, hzerosize⟩
  apply WP.spec_bind (Pₘ := fun (flow, mass, lower) =>
    absQ flow = sumPrefix (flowTerm h state hs) model.actions.val.length ∧
    absQ mass = sumPrefix (massTerm h state) model.actions.val.length ∧
    absQ lower = sumPrefix (lowerTerm h state) model.actions.val.length ∧
    QWF flow ∧ QWF mass ∧ QWF lower ∧
    qLimbs flow ≤ model.actions.val.length * (C + 1) ∧
    qLimbs mass ≤ model.actions.val.length * (C + 1) ∧
    qLimbs lower ≤ model.actions.val.length * (C + 1))
  · unfold policy_certificate.policy_state_totals_loop
    apply loop.spec_decr_nat
      (measure := fun (s : num.Q × num.Q × num.Q × Std.Usize) => model.actions.val.length - s.2.2.2.val)
      (inv := fun (flow, mass, lower, i) => i.val ≤ model.actions.val.length ∧
        absQ flow = sumPrefix (flowTerm h state hs) i.val ∧
        absQ mass = sumPrefix (massTerm h state) i.val ∧
        absQ lower = sumPrefix (lowerTerm h state) i.val ∧
        QWF flow ∧ QWF mass ∧ QWF lower ∧
        qLimbs flow ≤ i.val * (C + 1) ∧
        qLimbs mass ≤ i.val * (C + 1) ∧
        qLimbs lower ≤ i.val * (C + 1))
    · rintro ⟨flow, mass, lower, i⟩ ⟨hile, hf, hm, hl, hfwf, hmwf, hlwf, hfsize, hmsize, hlsize⟩
      unfold policy_certificate.policy_state_totals_loop.body
      dsimp only at *
      have hprod : i.val * (C + 1) ≤ model.actions.val.length * (C + 1) := Nat.mul_le_mul_right _ hile
      by_cases hlt : i < alloc.vec.Vec.len model.actions
      · rw [ite_eq_left hlt]
        have hi : i.val < model.actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
        have him : i.val < moments.val.length := by rw [h.moments_length]; exact hi
        let act := model.actions.val[i.val]'hi
        let moment := moments.val[i.val]'him
        let occupancy := witness.occupancy.val[law.val]'h.occupancy_index
        have hmo := h.moments_wf moment (List.getElem_mem him)
        have hio : i.val < occupancy.val.length := by simpa [occupancy, h.occupancy_length] using hi
        have hsp : state.val < moment.next_state_probability.val.length := by rw [hmo.transition_length]; exact hs
        have hoccupancy := h.occupancy_wf (occupancy.val[i.val]'hio)
          (by simp [occupancy, alloc.vec.Vec.deref])
        have hprobability := hmo.transition_wf (moment.next_state_probability.val[state.val]'hsp)
          (by simp [alloc.vec.Vec.deref])
        simp only [alloc.vec.Vec.index_slice_index]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.actions i (by simpa [alloc.vec.Vec.length] using hi))]
        simp only [ok_bind]
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec moments i (by simpa [Slice.length] using him))]
        simp only [ok_bind]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec witness.occupancy law
          (by simpa [alloc.vec.Vec.length] using h.occupancy_index))]
        simp only [ok_bind]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec occupancy i (by simpa [alloc.vec.Vec.length] using hio))]
        simp only [ok_bind]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec moment.next_state_probability state
          (by simpa [alloc.vec.Vec.length] using hsp))]
        simp only [ok_bind]
        apply WP.spec_bind (flow_contribution_spec (occupancy.val[i.val]'hio)
          (moment.next_state_probability.val[state.val]'hsp) (decide (act.from_state = state))
          hoccupancy.1 hprobability.1 (by dsimp [C] at *; omega))
        intro flowPart ⟨hflowPart, hflowPartwf, hflowPartsize⟩
        have hflowC : qLimbs flowPart ≤ C := by omega
        apply WP.spec_bind (q_add_spec flow flowPart hfwf hflowPartwf (by dsimp [C] at *; omega))
        intro nextFlow ⟨hnextFlow, hnextFlowwf, hnextFlowsize⟩
        apply WP.spec_bind (mass_contribution_spec (occupancy.val[i.val]'hio) (decide (act.from_state = state)) hoccupancy.1)
        intro massPart ⟨hmassPart, hmassPartwf, hmassPartsize⟩
        have hmassC : qLimbs massPart ≤ C := by omega
        apply WP.spec_bind (q_add_spec mass massPart hmwf hmassPartwf (by dsimp [C] at *; omega))
        intro nextMass ⟨hnextMass, hnextMasswf, hnextMasssize⟩
        apply WP.spec_bind (policy_action_lower_excess_spec model witness moments law state i B h hs hi hhelper)
        intro lowerPart ⟨hlowerPart, hlowerPartwf, hlowerPartsize⟩
        apply WP.spec_bind (q_add_spec lower lowerPart hlwf hlowerPartwf (by dsimp [C] at *; omega))
        intro nextLower ⟨hnextLower, hnextLowerwf, hnextLowersize⟩
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by have := h.actions_index; simp; omega))
        intro next hnext
        have hn : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_, ?_, ?_, hnextFlowwf, hnextMasswf, hnextLowerwf, ?_, ?_, ?_⟩, by omega⟩
        · rw [hn, sumPrefix_succ _ _ hi]
          simpa [hf, flowTerm, act, moment, occupancy, hflowPart] using hnextFlow
        · rw [hn, sumPrefix_succ _ _ hi]
          simpa [hm, massTerm, act, occupancy, hmassPart] using hnextMass
        · rw [hn, sumPrefix_succ _ _ hi]
          simpa [hl, lowerTerm, hlowerPart] using hnextLower
        · rw [hn, Nat.add_mul, Nat.one_mul]; omega
        · rw [hn, Nat.add_mul, Nat.one_mul]; omega
        · rw [hn, Nat.add_mul, Nat.one_mul]; dsimp [C] at *; omega
      · rw [ite_eq_right hlt, spec_ok]
        have hi : i.val = model.actions.val.length := by
          have : ¬ i.val < model.actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
          omega
        simpa [hi] using And.intro hf (And.intro hm (And.intro hl
          (And.intro hfwf (And.intro hmwf (And.intro hlwf (And.intro hfsize (And.intro hmsize hlsize)))))))
    · simp [hzero, hzerowf, hzerosize]
  · rintro ⟨flow, mass, lower⟩ htotals
    simpa [StateTotalsSpec, C] using htotals

def StateCoupling {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : Slice policy_certificate.PolicyActionMoments} {law : Std.Usize} {B : Nat}
    (h : LawDomain model witness moments law B) (state : Std.Usize) (mass : ℚ) : Prop :=
  ∀ j : Fin model.actions.val.length,
    (model.actions.val[j.val]'j.isLt).from_state = state →
      absQ ((witness.occupancy.val[law.val]'h.occupancy_index).val[j.val]'
        (by rw [h.occupancy_length]; exact j.isLt)) =
      mass * absQ (witness.action_probability.val[j.val]'
        (by rw [h.policy_length]; exact j.isLt))

theorem check_occupancy_policy_spec
    (model : policy_certificate.PolicyModel) (witness : policy_certificate.PolicyWitness)
    (moments : Slice policy_certificate.PolicyActionMoments) (law state : Std.Usize)
    (B : Nat) (h : LawDomain model witness moments law B) (mass : num.Q) (hmass : QWF mass)
    (hcap : 2 * (qLimbs mass + 2 * B) + 4 < Usize.max) :
    policy_certificate.check_occupancy_policy model witness mass law state ⦃ verdict =>
      UnitVerdict verdict (StateCoupling h state (absQ mass)) ⦄ := by
  unfold policy_certificate.check_occupancy_policy policy_certificate.check_occupancy_policy_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => model.actions.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ model.actions.val.length ∧
      ∀ j : Fin model.actions.val.length, j.val < i.val →
        (model.actions.val[j.val]'j.isLt).from_state = state →
        absQ ((witness.occupancy.val[law.val]'h.occupancy_index).val[j.val]'
          (by rw [h.occupancy_length]; exact j.isLt)) =
        absQ mass * absQ (witness.action_probability.val[j.val]'
          (by rw [h.policy_length]; exact j.isLt)))
  · intro i ⟨hile, hprevious⟩
    unfold policy_certificate.check_occupancy_policy_loop.body
    by_cases hlt : i < alloc.vec.Vec.len model.actions
    · rw [ite_eq_left hlt]
      have hi : i.val < model.actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
      let action := model.actions.val[i.val]'hi
      let occupancy := witness.occupancy.val[law.val]'h.occupancy_index
      have hio : i.val < occupancy.val.length := by simpa [occupancy, h.occupancy_length] using hi
      have hip : i.val < witness.action_probability.val.length := by rw [h.policy_length]; exact hi
      have hoc := h.occupancy_wf (occupancy.val[i.val]'hio)
        (by simp [occupancy, alloc.vec.Vec.deref])
      have hpo := h.policy_wf (witness.action_probability.val[i.val]'hip)
        (by simp [alloc.vec.Vec.deref])
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.actions i (by simpa [alloc.vec.Vec.length] using hi))]
      simp only [ok_bind]
      by_cases hfrom : action.from_state = state
      · rw [ite_eq_left hfrom]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec witness.occupancy law
          (by simpa [alloc.vec.Vec.length] using h.occupancy_index))]
        simp only [ok_bind]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec occupancy i (by simpa [alloc.vec.Vec.length] using hio))]
        simp only [ok_bind]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec witness.action_probability i
          (by simpa [alloc.vec.Vec.length] using hip))]
        simp only [ok_bind]
        apply WP.spec_bind (q_mul_spec mass (witness.action_probability.val[i.val]'hip) hmass hpo.1 (by omega))
        intro weighted ⟨hweighted, hweightedwf, hweightedsize⟩
        apply WP.spec_bind (q_sub_spec (occupancy.val[i.val]'hio) weighted hoc.1 hweightedwf (by omega))
        intro discrepancy ⟨hdiscrepancy, hdiscrepancywf, _⟩
        apply WP.spec_bind (q_is_zero_spec discrepancy hdiscrepancywf)
        intro equal hequal
        by_cases heq : equal = true
        · rw [ite_eq_left heq]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by have := h.actions_index; simp; omega))
          intro next hnext
          have hn : next.val = i.val + 1 := by simpa using hnext
          rw [spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro j hj hjs
          by_cases hji : j.val < i.val
          · exact hprevious j hji hjs
          · have hjv : j.val = i.val := by omega
            have hz := hequal.mp heq
            have hvalue : absQ (occupancy.val[i.val]'hio) = absQ mass *
                absQ (witness.action_probability.val[i.val]'hip) := by linarith
            simpa [hjv, occupancy] using hvalue
        · rw [ite_eq_right heq]
          apply WP.spec_bind (q_abs_spec discrepancy hdiscrepancywf)
          intro violation _
          simp only [policy_certificate.refuted, ok_bind, spec_ok]
          change ¬ StateCoupling h state (absQ mass)
          intro hall
          have hcoupled := hall ⟨i.val, hi⟩ hfrom
          apply heq
          apply hequal.mpr
          change absQ (occupancy.val[i.val]'hio) = _ at hcoupled
          linarith
      · rw [ite_eq_right hfrom]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by have := h.actions_index; simp; omega))
        intro next hnext
        have hn : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj hjs
        by_cases hji : j.val < i.val
        · exact hprevious j hji hjs
        · have hjv : j.val = i.val := by omega
          exact False.elim (hfrom (by simpa [action, hjv] using hjs))
    · rw [ite_eq_right hlt, spec_ok]
      have hi : i.val = model.actions.val.length := by
        have : ¬ i.val < model.actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro j hjs
      exact hprevious j (by have := j.isLt; omega) hjs
  · simp

def StateCertificate {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : Slice policy_certificate.PolicyActionMoments} {law : Std.Usize} {B : Nat}
    (h : LawDomain model witness moments law B) (state : Std.Usize)
    (hs : state.val < model.states.val.length) : Prop :=
  sumPrefix (flowTerm h state hs) model.actions.val.length = 0 ∧
  0 ≤ sumPrefix (lowerTerm h state) model.actions.val.length ∧
  StateCoupling h state (sumPrefix (massTerm h state) model.actions.val.length)

theorem check_policy_state_spec
    (model : policy_certificate.PolicyModel) (witness : policy_certificate.PolicyWitness)
    (moments : Slice policy_certificate.PolicyActionMoments) (law state : Std.Usize)
    (B : Nat) (h : LawDomain model witness moments law B)
    (hs : state.val < model.states.val.length)
    (hcap : 2 * (model.actions.val.length * (actionLimbCap model.states.val.length B + 1) +
      actionLimbCap model.states.val.length B + 4) + 4 < Usize.max) :
    policy_certificate.check_policy_state model witness moments law state
      ⦃ verdict => UnitVerdict verdict (StateCertificate h state hs) ⦄ := by
  unfold policy_certificate.check_policy_state
  apply WP.spec_bind (policy_state_totals_spec model witness moments law state B h hs hcap)
  intro totals ⟨hflow, hmass, hlower, hflowwf, hmasswf, hlowerwf, hflowsize, hmasssize, hlowersize⟩
  apply WP.spec_bind (q_is_zero_spec totals.flow hflowwf)
  intro zero hzero
  by_cases hz : zero = true
  · rw [ite_eq_left hz]
    apply WP.spec_bind (q_is_negative_spec totals.lower_excess hlowerwf)
    intro negative hnegative
    by_cases hn : negative = true
    · rw [ite_eq_left hn]
      apply WP.spec_bind (q_neg_spec totals.lower_excess hlowerwf)
      intro violation _
      simp only [policy_certificate.refuted, spec_ok, UnitVerdict]
      intro hcertificate
      have hnegativeValue := hnegative.mp hn
      rw [hlower] at hnegativeValue
      exact (not_lt_of_ge hcertificate.2.1) hnegativeValue
    · rw [ite_eq_right hn]
      refine spec_mono (check_occupancy_policy_spec model witness moments law state B h totals.mass hmasswf
        (by unfold actionLimbCap at hcap hmasssize; omega)) ?_
      intro verdict hclaim
      cases verdict with
      | Refuted kind loc violation =>
        intro hcertificate
        exact hclaim (by simpa [hmass] using hcertificate.2.2)
      | Rejected reason =>
        intro hcertificate
        exact hclaim (by simpa [hmass] using hcertificate.2.2)
      | Established checked =>
        change StateCertificate h state hs
        refine ⟨by rw [← hflow]; exact hzero.mp hz, ?_, ?_⟩
        · rw [← hlower]
          exact le_of_not_gt (fun hneg => hn (hnegative.mpr hneg))
        · simpa [UnitVerdict, hmass] using hclaim
  · rw [ite_eq_right hz]
    apply WP.spec_bind (q_abs_spec totals.flow hflowwf)
    intro violation _
    simp only [policy_certificate.refuted, spec_ok, UnitVerdict]
    intro hcertificate
    apply hz
    apply hzero.mpr
    rw [hflow, hcertificate.1]

def weightedMoment {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : Slice policy_certificate.PolicyActionMoments} {law : Std.Usize} {B : Nat}
    (h : LawDomain model witness moments law B) (field : policy_certificate.PolicyActionMoments → num.Q)
    (j : Fin model.actions.val.length) : ℚ :=
  absQ ((witness.occupancy.val[law.val]'h.occupancy_index).val[j.val]'
      (by rw [h.occupancy_length]; exact j.isLt)) *
    absQ (field (moments.val[j.val]'(by rw [h.moments_length]; exact j.isLt)))

def OccupancyCertificate {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : Slice policy_certificate.PolicyActionMoments} {law : Std.Usize} {B : Nat}
    (h : LawDomain model witness moments law B) : Prop :=
  (∀ j : Fin model.actions.val.length,
    0 ≤ absQ ((witness.occupancy.val[law.val]'h.occupancy_index).val[j.val]'
      (by rw [h.occupancy_length]; exact j.isLt))) ∧
  sumPrefix (weightedMoment h (fun moment => moment.duration)) model.actions.val.length = 1

def LawGainFacts {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : Slice policy_certificate.PolicyActionMoments} {law : Std.Usize} {B : Nat}
    (h : LawDomain model witness moments law B)
    (totals : policy_certificate.PolicyLawGains) : Prop :=
  absQ totals.lower = sumPrefix (weightedMoment h (fun moment => moment.gain_lower)) model.actions.val.length ∧
      absQ totals.upper = sumPrefix (weightedMoment h (fun moment => moment.gain_upper)) model.actions.val.length ∧
      QWF totals.lower ∧ QWF totals.upper ∧
      qLimbs totals.lower ≤ model.actions.val.length * (2 * B + 1) ∧
      qLimbs totals.upper ≤ model.actions.val.length * (2 * B + 1)

def OccupancyTotalsSpec {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : Slice policy_certificate.PolicyActionMoments} {law : Std.Usize} {B : Nat}
    (h : LawDomain model witness moments law B)
    (verdict : certificate.Verdict policy_certificate.PolicyLawGains) : Prop :=
  match verdict with
  | .Established totals => OccupancyCertificate h ∧ LawGainFacts h totals
  | .Refuted _ _ _ | .Rejected _ => ¬ OccupancyCertificate h

theorem check_occupancy_totals_spec
    (model : policy_certificate.PolicyModel) (witness : policy_certificate.PolicyWitness)
    (moments : Slice policy_certificate.PolicyActionMoments) (law : Std.Usize)
    (B : Nat) (h : LawDomain model witness moments law B)
    (hcap : 2 * (model.actions.val.length * (2 * B + 1) + 2 * B + 2) + 4 < Usize.max) :
    policy_certificate.check_occupancy_totals model witness moments law
      ⦃ verdict => OccupancyTotalsSpec h verdict ⦄ := by
  unfold policy_certificate.check_occupancy_totals
  apply WP.spec_bind q_zero_spec
  intro zero ⟨hzero, hzerowf, hzerosize⟩
  unfold policy_certificate.check_occupancy_totals_loop
  apply loop.spec_decr_nat
    (measure := fun (s : num.Q × num.Q × num.Q × Std.Usize) => model.actions.val.length - s.2.2.2.val)
    (inv := fun (time, lower, upper, i) => i.val ≤ model.actions.val.length ∧
      (∀ j : Fin model.actions.val.length, j.val < i.val →
        0 ≤ absQ ((witness.occupancy.val[law.val]'h.occupancy_index).val[j.val]'
          (by rw [h.occupancy_length]; exact j.isLt))) ∧
      absQ time = sumPrefix (weightedMoment h (fun moment => moment.duration)) i.val ∧
      absQ lower = sumPrefix (weightedMoment h (fun moment => moment.gain_lower)) i.val ∧
      absQ upper = sumPrefix (weightedMoment h (fun moment => moment.gain_upper)) i.val ∧
      QWF time ∧ QWF lower ∧ QWF upper ∧
      qLimbs time ≤ i.val * (2 * B + 1) ∧
      qLimbs lower ≤ i.val * (2 * B + 1) ∧
      qLimbs upper ≤ i.val * (2 * B + 1))
  · rintro ⟨time, lower, upper, i⟩ ⟨hile, hprevious, ht, hl, hu, htwf, hlwf, huwf, htsize, hlsize, husize⟩
    unfold policy_certificate.check_occupancy_totals_loop.body
    dsimp only at *
    have hprod : i.val * (2 * B + 1) ≤ model.actions.val.length * (2 * B + 1) := Nat.mul_le_mul_right _ hile
    by_cases hlt : i < alloc.vec.Vec.len model.actions
    · rw [ite_eq_left hlt]
      have hi : i.val < model.actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have him : i.val < moments.val.length := by rw [h.moments_length]; exact hi
      let occupancy := witness.occupancy.val[law.val]'h.occupancy_index
      let moment := moments.val[i.val]'him
      have hio : i.val < occupancy.val.length := by simpa [occupancy, h.occupancy_length] using hi
      have hoc := h.occupancy_wf (occupancy.val[i.val]'hio)
        (by simp [occupancy, alloc.vec.Vec.deref])
      have hmo := h.moments_wf moment (List.getElem_mem him)
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec witness.occupancy law
        (by simpa [alloc.vec.Vec.length] using h.occupancy_index))]
      simp only [ok_bind]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec occupancy i (by simpa [alloc.vec.Vec.length] using hio))]
      simp only [ok_bind]
      apply WP.spec_bind (q_is_negative_spec (occupancy.val[i.val]'hio) hoc.1)
      intro negative hnegative
      by_cases hn : negative = true
      · rw [ite_eq_left hn]
        apply WP.spec_bind (q_neg_spec (occupancy.val[i.val]'hio) hoc.1)
        intro violation _
        simp only [policy_certificate.refuted, ok_bind, spec_ok, OccupancyTotalsSpec]
        intro hcertificate
        have hbound := hcertificate.1 ⟨i.val, hi⟩
        have hnegativeValue := hnegative.mp hn
        exact (not_lt_of_ge hbound) hnegativeValue
      · rw [ite_eq_right hn]
        have hnonneg : 0 ≤ absQ (occupancy.val[i.val]'hio) :=
          le_of_not_gt (fun hneg => hn (hnegative.mpr hneg))
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec moments i (by simpa [Slice.length] using him))]
        simp only [ok_bind]
        apply WP.spec_bind (q_mul_spec (occupancy.val[i.val]'hio) moment.duration hoc.1 hmo.duration_wf
          (by have := hmo.duration_size; omega))
        intro timePart ⟨htimePart, htimePartwf, htimePartsize⟩
        apply WP.spec_bind (q_add_spec time timePart htwf htimePartwf (by have := hmo.duration_size; omega))
        intro nextTime ⟨hnextTime, hnextTimewf, hnextTimesize⟩
        apply WP.spec_bind (q_mul_spec (occupancy.val[i.val]'hio) moment.gain_lower hoc.1 hmo.lower_wf
          (by have := hmo.lower_size; omega))
        intro lowerPart ⟨hlowerPart, hlowerPartwf, hlowerPartsize⟩
        apply WP.spec_bind (q_add_spec lower lowerPart hlwf hlowerPartwf (by have := hmo.lower_size; omega))
        intro nextLower ⟨hnextLower, hnextLowerwf, hnextLowersize⟩
        apply WP.spec_bind (q_mul_spec (occupancy.val[i.val]'hio) moment.gain_upper hoc.1 hmo.upper_wf
          (by have := hmo.upper_size; omega))
        intro upperPart ⟨hupperPart, hupperPartwf, hupperPartsize⟩
        apply WP.spec_bind (q_add_spec upper upperPart huwf hupperPartwf (by have := hmo.upper_size; omega))
        intro nextUpper ⟨hnextUpper, hnextUpperwf, hnextUppersize⟩
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by have := h.actions_index; simp; omega))
        intro next hnext
        have hi1 : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_, ?_, ?_, ?_, hnextTimewf, hnextLowerwf, hnextUpperwf, ?_, ?_, ?_⟩, by omega⟩
        · intro j hj
          by_cases hji : j.val < i.val
          · exact hprevious j hji
          · have hjeq : j.val = i.val := by omega
            simpa [hjeq, occupancy] using hnonneg
        · rw [hi1, sumPrefix_succ _ _ hi]
          simpa [weightedMoment, moment, occupancy, htimePart, ht] using hnextTime
        · rw [hi1, sumPrefix_succ _ _ hi]
          simpa [weightedMoment, moment, occupancy, hlowerPart, hl] using hnextLower
        · rw [hi1, sumPrefix_succ _ _ hi]
          simpa [weightedMoment, moment, occupancy, hupperPart, hu] using hnextUpper
        · rw [hi1, Nat.add_mul, Nat.one_mul]; have := hmo.duration_size; omega
        · rw [hi1, Nat.add_mul, Nat.one_mul]; have := hmo.lower_size; omega
        · rw [hi1, Nat.add_mul, Nat.one_mul]; have := hmo.upper_size; omega
    · rw [ite_eq_right hlt]
      have hi : i.val = model.actions.val.length := by
        have : ¬ i.val < model.actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      apply WP.spec_bind q_one_spec
      intro one ⟨hone, honewf, honesize⟩
      apply WP.spec_bind (q_sub_spec time one htwf honewf (by omega))
      intro discrepancy ⟨hdiscrepancy, hdiscrepancywf, _⟩
      apply WP.spec_bind (q_is_zero_spec discrepancy hdiscrepancywf)
      intro equal hequal
      by_cases heq : equal = true
      · rw [ite_eq_left heq, spec_ok]
        change OccupancyCertificate h ∧ _
        refine ⟨⟨?_, ?_⟩, ?_, ?_, hlwf, huwf, ?_, ?_⟩
        · intro j
          exact hprevious j (by have := j.isLt; omega)
        · have hz := hequal.mp heq
          have htime : absQ time = 1 := by linarith
          simpa [hi, ht] using htime
        · simpa [hi] using hl
        · simpa [hi] using hu
        · simpa [hi] using hlsize
        · simpa [hi] using husize
      · rw [ite_eq_right heq]
        apply WP.spec_bind (q_abs_spec discrepancy hdiscrepancywf)
        intro violation _
        simp only [policy_certificate.refuted, ok_bind, spec_ok, OccupancyTotalsSpec]
        intro hcertificate
        apply heq
        apply hequal.mpr
        have htime : absQ time = 1 := by rw [ht, hi, hcertificate.2]
        linarith
  · simp [hzero, hzerowf, hzerosize]

def LawStates {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : Slice policy_certificate.PolicyActionMoments} {law : Std.Usize} {B : Nat}
    (h : LawDomain model witness moments law B) : Prop :=
  ∀ (state : Std.Usize) (hs : state.val < model.states.val.length), StateCertificate h state hs

def Refusal {T : Type} (verdict : certificate.Verdict T) (claim : Prop) : Prop :=
  match verdict with
  | .Established _ => False
  | .Refuted _ _ _ | .Rejected _ => ¬ claim

def StateFailureSpec {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : Slice policy_certificate.PolicyActionMoments} {law : Std.Usize} {B : Nat}
    (h : LawDomain model witness moments law B)
    (failure : opt.Opt (certificate.Verdict policy_certificate.PolicyLawGains)) : Prop :=
  match failure with
  | .None => LawStates h
  | .Some verdict => Refusal verdict (LawStates h)

def StatesProgress {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : Slice policy_certificate.PolicyActionMoments} {law : Std.Usize} {B : Nat}
    (h : LawDomain model witness moments law B) (count : Nat)
    (failure : opt.Opt (certificate.Verdict policy_certificate.PolicyLawGains)) (stopped : Bool) : Prop :=
  match failure with
  | .None => stopped = false ∧
      ∀ (state : Std.Usize) (hs : state.val < model.states.val.length),
        state.val < count → StateCertificate h state hs
  | .Some verdict => stopped = true ∧ Refusal verdict (LawStates h)

theorem check_policy_law_states_spec
    (model : policy_certificate.PolicyModel) (witness : policy_certificate.PolicyWitness)
    (moments : Slice policy_certificate.PolicyActionMoments) (law : Std.Usize)
    (B : Nat) (h : LawDomain model witness moments law B)
    (hcap : 2 * (model.actions.val.length * (actionLimbCap model.states.val.length B + 1) +
      actionLimbCap model.states.val.length B + 4) + 4 < Usize.max) :
    policy_certificate.check_policy_law_loop model.coordinates model.states model.actions model.laws
      witness.action_probability witness.occupancy witness.lower_bias witness.upper_law witness.upper_bias
      witness.lower_rate witness.upper_rate witness.maximum_gap moments law 0#usize .None false
      ⦃ failure => StateFailureSpec h failure ⦄ := by
  unfold policy_certificate.check_policy_law_loop
  apply loop.spec_decr_nat
    (measure := fun (s : Std.Usize × opt.Opt (certificate.Verdict policy_certificate.PolicyLawGains) × Bool) =>
      model.states.val.length - s.1.val)
    (inv := fun (state, failure, stopped) => state.val ≤ model.states.val.length ∧
      StatesProgress h state.val failure stopped)
  · rintro ⟨state, failure, stopped⟩ ⟨hile, hprogress⟩
    unfold policy_certificate.check_policy_law_loop.body
    dsimp only at *
    by_cases hlt : state < alloc.vec.Vec.len model.states
    · rw [ite_eq_left hlt]
      have hs : state.val < model.states.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases failure with
      | None =>
        rcases hprogress with ⟨hstop, hprevious⟩
        rw [hstop]
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (check_policy_state_spec model witness moments law state B h hs hcap)
        intro verdict hclaim
        cases verdict with
        | Established checked =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := state) (y := 1#usize)
            (by have := h.states_index; simp; omega))
          intro next hnext
          have hn : next.val = state.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          refine ⟨rfl, ?_⟩
          intro s hsb hsn
          by_cases hbefore : s.val < state.val
          · exact hprevious s hsb hbefore
          · have hseq : s = state := UScalar.eq_of_val_eq (by omega)
            subst s
            exact hclaim
        | Refuted kind loc violation =>
          simp only [policy_certificate.refuted, ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := state) (y := 1#usize)
            (by have := h.states_index; simp; omega))
          intro next hnext
          have hn : next.val = state.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          refine ⟨rfl, ?_⟩
          intro hall
          exact hclaim (hall state hs)
        | Rejected reason =>
          simp only [policy_certificate.rejected, ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := state) (y := 1#usize)
            (by have := h.states_index; simp; omega))
          intro next hnext
          have hn : next.val = state.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          refine ⟨rfl, ?_⟩
          intro hall
          exact hclaim (hall state hs)
      | Some verdict =>
        rcases hprogress with ⟨hstop, hfailure⟩
        rw [hstop]
        simpa [StateFailureSpec] using hfailure
    · rw [ite_eq_right hlt, spec_ok]
      have hi : state.val = model.states.val.length := by
        have : ¬ state.val < model.states.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      cases failure with
      | None =>
        intro s hsb
        exact hprogress.2 s hsb (by omega)
      | Some verdict => exact hprogress.2
  · simp [StatesProgress]

def LawCertificate {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : Slice policy_certificate.PolicyActionMoments} {law : Std.Usize} {B : Nat}
    (h : LawDomain model witness moments law B) : Prop := OccupancyCertificate h ∧ LawStates h

def LawVerdictSpec {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : Slice policy_certificate.PolicyActionMoments} {law : Std.Usize} {B : Nat}
    (h : LawDomain model witness moments law B)
    (verdict : certificate.Verdict policy_certificate.PolicyLawGains) : Prop :=
  match verdict with
  | .Established totals => LawCertificate h ∧ LawGainFacts h totals
  | .Refuted _ _ _ | .Rejected _ => ¬ LawCertificate h

theorem check_policy_law_spec
    (model : policy_certificate.PolicyModel) (witness : policy_certificate.PolicyWitness)
    (moments : Slice policy_certificate.PolicyActionMoments) (law : Std.Usize)
    (B : Nat) (h : LawDomain model witness moments law B)
    (hcap : 2 * (model.actions.val.length * (actionLimbCap model.states.val.length B + 1) +
      actionLimbCap model.states.val.length B + 4) + 4 < Usize.max) :
    policy_certificate.check_policy_law model witness moments law
      ⦃ verdict => LawVerdictSpec h verdict ⦄ := by
  unfold policy_certificate.check_policy_law
  simp only [alloc.vec.Vec.index_slice_index]
  rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec witness.occupancy law
    (by simpa [alloc.vec.Vec.length] using h.occupancy_index))]
  simp only [ok_bind]
  have hocclen : alloc.vec.Vec.len (witness.occupancy.val[law.val]'h.occupancy_index) =
      alloc.vec.Vec.len model.actions := UScalar.eq_of_val_eq
        (by simpa [alloc.vec.Vec.len] using h.occupancy_length)
  simp only [hocclen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec witness.lower_bias law
    (by simpa [alloc.vec.Vec.length] using h.bias_index))]
  simp only [ok_bind]
  have hbiaslen : alloc.vec.Vec.len (witness.lower_bias.val[law.val]'h.bias_index) =
      alloc.vec.Vec.len model.states := UScalar.eq_of_val_eq
        (by simpa [alloc.vec.Vec.len] using h.bias_length)
  simp only [hbiaslen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hsmall : 2 * (model.actions.val.length * (2 * B + 1) + 2 * B + 2) + 4 < Usize.max := by
    have hbound : 2 * B + 1 ≤ actionLimbCap model.states.val.length B + 1 := by unfold actionLimbCap; omega
    have hprod := Nat.mul_le_mul_left model.actions.val.length hbound
    unfold actionLimbCap at hcap hprod
    omega
  apply WP.spec_bind (check_occupancy_totals_spec model witness moments law B h hsmall)
  intro totals htotals
  cases totals with
  | Refuted kind loc violation =>
    simp only [policy_certificate.refuted, spec_ok, LawVerdictSpec]
    intro hcertificate
    exact htotals hcertificate.1
  | Rejected reason =>
    simp only [policy_certificate.rejected, spec_ok, LawVerdictSpec]
    intro hcertificate
    exact htotals hcertificate.1
  | Established checked =>
    apply WP.spec_bind (check_policy_law_states_spec model witness moments law B h hcap)
    intro failure hfailure
    cases failure with
    | None =>
      rw [spec_ok]
      exact ⟨⟨htotals.1, hfailure⟩, htotals.2⟩
    | Some verdict =>
      cases verdict with
      | Established checked => exact False.elim hfailure
      | Refuted kind loc violation =>
        rw [spec_ok]
        intro hcertificate
        exact hfailure hcertificate.2
      | Rejected reason =>
        rw [spec_ok]
        intro hcertificate
        exact hfailure hcertificate.2

def indexOfFin {n : Nat} (hn : n < Usize.max) (i : Fin n) : Std.Usize :=
  Usize.ofNatCore i.val (by
    have hi := i.isLt
    have hb : n < 2 ^ UScalarTy.Usize.numBits - 1 := by simpa [Usize.max, Usize.numBits] using hn
    omega)

@[simp] theorem indexOfFin_val {n : Nat} (hn : n < Usize.max) (i : Fin n) :
    (indexOfFin hn i).val = i.val := by simp [indexOfFin, Usize.ofNatCore]

structure FamilyDomain (model : policy_certificate.PolicyModel)
    (witness : policy_certificate.PolicyWitness)
    (moments : Slice (alloc.vec.Vec policy_certificate.PolicyActionMoments)) (B : Nat) : Prop where
  moments_length : moments.val.length = model.laws.val.length
  laws_index : model.laws.val.length < Usize.max
  per_law : ∀ (law : Std.Usize) (hlaw : law.val < model.laws.val.length),
    LawDomain model witness
      (alloc.vec.Vec.deref (moments.val[law.val]'(by rw [moments_length]; exact hlaw))) law B

def FamilyCertificate {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : Slice (alloc.vec.Vec policy_certificate.PolicyActionMoments)} {B : Nat}
    (h : FamilyDomain model witness moments B) : Prop :=
  ∀ (law : Std.Usize) (hlaw : law.val < model.laws.val.length), LawCertificate (h.per_law law hlaw)

def familyGain {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : Slice (alloc.vec.Vec policy_certificate.PolicyActionMoments)} {B : Nat}
    (h : FamilyDomain model witness moments B) (field : policy_certificate.PolicyActionMoments → num.Q)
    (i : Nat) : ℚ :=
  if hi : i < model.laws.val.length then
    let law := indexOfFin h.laws_index ⟨i, hi⟩
    sumPrefix (weightedMoment (h.per_law law (by simpa [law] using hi)) field) model.actions.val.length
  else 0

theorem familyGain_eq {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : Slice (alloc.vec.Vec policy_certificate.PolicyActionMoments)} {B : Nat}
    (h : FamilyDomain model witness moments B) (field : policy_certificate.PolicyActionMoments → num.Q)
    (law : Std.Usize) (hlaw : law.val < model.laws.val.length) :
    familyGain h field law.val =
      sumPrefix (weightedMoment (h.per_law law hlaw) field) model.actions.val.length := by
  unfold familyGain
  rw [dite_eq_left hlaw]
  simp [sumPrefix, weightedMoment, indexOfFin, Usize.ofNatCore, alloc.vec.Vec.deref]

def FamilyGainFacts {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : Slice (alloc.vec.Vec policy_certificate.PolicyActionMoments)} {B : Nat}
    (h : FamilyDomain model witness moments B) (count : Nat)
    (lower upper : alloc.vec.Vec num.Q) : Prop :=
  VectorResult lower count (familyGain h (fun moment => moment.gain_lower)) (model.actions.val.length * (2 * B + 1)) ∧
  VectorResult upper count (familyGain h (fun moment => moment.gain_upper)) (model.actions.val.length * (2 * B + 1))

def FamilyLoopSpec {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : Slice (alloc.vec.Vec policy_certificate.PolicyActionMoments)} {B : Nat}
    (h : FamilyDomain model witness moments B) (lower upper : alloc.vec.Vec num.Q)
    (failure : opt.Opt (certificate.Verdict policy_certificate.PolicyStationaryGains)) : Prop :=
  match failure with
  | .None => FamilyCertificate h ∧ FamilyGainFacts h model.laws.val.length lower upper
  | .Some verdict => Refusal verdict (FamilyCertificate h)

def FamilyProgress {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : Slice (alloc.vec.Vec policy_certificate.PolicyActionMoments)} {B : Nat}
    (h : FamilyDomain model witness moments B) (count : Nat) (lower upper : alloc.vec.Vec num.Q)
    (failure : opt.Opt (certificate.Verdict policy_certificate.PolicyStationaryGains)) (stopped : Bool) : Prop :=
  match failure with
  | .None => stopped = false ∧ FamilyGainFacts h count lower upper ∧
      ∀ (law : Std.Usize) (hlaw : law.val < model.laws.val.length),
        law.val < count → LawCertificate (h.per_law law hlaw)
  | .Some verdict => stopped = true ∧ Refusal verdict (FamilyCertificate h)

def FamilyVerdictSpec {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : Slice (alloc.vec.Vec policy_certificate.PolicyActionMoments)} {B : Nat}
    (h : FamilyDomain model witness moments B)
    (verdict : certificate.Verdict policy_certificate.PolicyStationaryGains) : Prop :=
  match verdict with
  | .Established checked => FamilyCertificate h ∧
      FamilyGainFacts h model.laws.val.length checked.lower checked.upper
  | .Refuted _ _ _ | .Rejected _ => ¬ FamilyCertificate h

theorem check_all_policy_laws_spec
    (model : policy_certificate.PolicyModel) (witness : policy_certificate.PolicyWitness)
    (moments : Slice (alloc.vec.Vec policy_certificate.PolicyActionMoments))
    (B : Nat) (h : FamilyDomain model witness moments B)
    (hcap : 2 * (model.actions.val.length * (actionLimbCap model.states.val.length B + 1) +
      actionLimbCap model.states.val.length B + 4) + 4 < Usize.max) :
    policy_certificate.check_all_policy_laws model witness moments
      ⦃ verdict => FamilyVerdictSpec h verdict ⦄ := by
  unfold policy_certificate.check_all_policy_laws
  apply WP.spec_bind (Pₘ := fun (lower, upper, failure) => FamilyLoopSpec h lower upper failure)
  · unfold policy_certificate.check_all_policy_laws_loop
    apply loop.spec_decr_nat
      (measure := fun (s : alloc.vec.Vec num.Q × alloc.vec.Vec num.Q × Std.Usize ×
        opt.Opt (certificate.Verdict policy_certificate.PolicyStationaryGains) × Bool) =>
        model.laws.val.length - s.2.2.1.val)
      (inv := fun (lower, upper, law, failure, stopped) => law.val ≤ model.laws.val.length ∧
        FamilyProgress h law.val lower upper failure stopped)
    · rintro ⟨lower, upper, law, failure, stopped⟩ ⟨hile, hprogress⟩
      unfold policy_certificate.check_all_policy_laws_loop.body
      dsimp only at *
      by_cases hlt : law < alloc.vec.Vec.len model.laws
      · rw [ite_eq_left hlt]
        have hlaw : law.val < model.laws.val.length := by simpa [alloc.vec.Vec.len] using hlt
        have him : law.val < moments.val.length := by rw [h.moments_length]; exact hlaw
        cases failure with
        | None =>
          rcases hprogress with ⟨hstop, hvalues, hprevious⟩
          rw [hstop]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [eq_ok_of_spec_eq (Slice.index_usize_spec moments law (by simpa [Slice.length] using him))]
          simp only [ok_bind]
          apply WP.spec_bind (check_policy_law_spec model witness
            (alloc.vec.Vec.deref (moments.val[law.val]'him)) law B (h.per_law law hlaw) hcap)
          intro verdict hclaim
          cases verdict with
          | Established checked =>
            dsimp only
            have hlowerlen := hvalues.1.1
            have hupperlen := hvalues.2.1
            apply WP.spec_bind (Pₘ := fun (nextLower, nextUpper, nextFailure, nextStopped) =>
              nextFailure = (opt.Opt.None : opt.Opt (certificate.Verdict policy_certificate.PolicyStationaryGains)) ∧
              nextStopped = false ∧ FamilyGainFacts h (law.val + 1) nextLower nextUpper)
            · apply WP.spec_bind (alloc.vec.Vec.push_spec lower checked.lower
                (by simpa [alloc.vec.Vec.length, hlowerlen] using Nat.lt_trans hlaw h.laws_index))
              intro lowerNext hlowerNext
              apply WP.spec_bind (alloc.vec.Vec.push_spec upper checked.upper
                (by simpa [alloc.vec.Vec.length, hupperlen] using Nat.lt_trans hlaw h.laws_index))
              intro upperNext hupperNext
              rw [spec_ok]
              refine ⟨rfl, rfl, ?_, ?_⟩
              · exact vectorResult_append lower lowerNext checked.lower law.val _ _ hvalues.1 hlowerNext
                  hclaim.2.2.2.1 hclaim.2.2.2.2.2.1 (by rw [familyGain_eq h _ law hlaw]; exact hclaim.2.1)
              · exact vectorResult_append upper upperNext checked.upper law.val _ _ hvalues.2 hupperNext
                  hclaim.2.2.2.2.1 hclaim.2.2.2.2.2.2 (by rw [familyGain_eq h _ law hlaw]; exact hclaim.2.2.1)
            · rintro ⟨lowerNext, upperNext, failureNext, stoppedNext⟩ ⟨rfl, rfl, hnextvalues⟩
              apply WP.spec_bind (Usize.add_spec (x := law) (y := 1#usize)
                (by have := h.laws_index; simp; omega))
              intro next hnext
              have hn : next.val = law.val + 1 := by simpa using hnext
              rw [spec_ok]
              dsimp only
              refine ⟨⟨by omega, rfl, ?_, ?_⟩, by omega⟩
              · simpa only [hn] using hnextvalues
              · intro j hj hji
                by_cases hbefore : j.val < law.val
                · exact hprevious j hj hbefore
                · have heq : j = law := UScalar.eq_of_val_eq (by omega)
                  subst j
                  exact hclaim.1
          | Refuted kind loc violation =>
            simp only [policy_certificate.refuted, ok_bind]
            apply WP.spec_bind (Usize.add_spec (x := law) (y := 1#usize)
              (by have := h.laws_index; simp; omega))
            intro next hnext
            have hn : next.val = law.val + 1 := by simpa using hnext
            rw [spec_ok]
            dsimp only
            refine ⟨⟨by omega, ⟨rfl, ?_⟩⟩, by omega⟩
            intro hall
            exact hclaim (hall law hlaw)
          | Rejected reason =>
            simp only [policy_certificate.rejected, ok_bind]
            apply WP.spec_bind (Usize.add_spec (x := law) (y := 1#usize)
              (by have := h.laws_index; simp; omega))
            intro next hnext
            have hn : next.val = law.val + 1 := by simpa using hnext
            rw [spec_ok]
            dsimp only
            refine ⟨⟨by omega, ⟨rfl, ?_⟩⟩, by omega⟩
            intro hall
            exact hclaim (hall law hlaw)
        | Some verdict =>
          rcases hprogress with ⟨hstop, hfailure⟩
          rw [hstop]
          simpa [FamilyLoopSpec] using hfailure
      · rw [ite_eq_right hlt, spec_ok]
        have hi : law.val = model.laws.val.length := by
          have : ¬ law.val < model.laws.val.length := by simpa [alloc.vec.Vec.len] using hlt
          omega
        cases failure with
        | None =>
          refine ⟨?_, ?_⟩
          · intro j hj
            exact hprogress.2.2 j hj (by omega)
          · simpa [hi] using hprogress.2.1
        | Some verdict => exact hprogress.2
    · refine ⟨by simp, rfl, ⟨?_, ?_⟩, ?_⟩
      · exact vectorResult_empty _ _
      · exact vectorResult_empty _ _
      · intro law hlaw hlt
        simp at hlt
  · rintro ⟨lower, upper, failure⟩ hresult
    cases failure with
    | None => simpa [FamilyVerdictSpec, FamilyLoopSpec] using hresult
    | Some verdict =>
      cases verdict with
      | Established checked => exact False.elim hresult
      | Refuted kind loc violation => simpa [FamilyVerdictSpec, FamilyLoopSpec, Refusal] using hresult
      | Rejected reason => simpa [FamilyVerdictSpec, FamilyLoopSpec, Refusal] using hresult

end SemArb.Realization.PolicyCertificate
