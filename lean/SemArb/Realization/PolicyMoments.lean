import SemArb.Realization.PolicyMomentPrimitives

/-! Exact expectations of source-derived policy cash gains, elapsed time and successor states.
Every outcome was already funded by `AllGains`; probability zero does not erase its cash path. -/

set_option autoImplicit false

namespace SemArb.Realization.PolicyCertificate

open scoped BigOperators
open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.GrowthLinear SemArb.Realization.Logarithm

def momentOutcome (outcomes : alloc.vec.Vec policy_certificate.PolicyOutcome) (i : Nat) :=
  outcomes.val.getD i { next_state := 0#usize, clock := { earliest := .Zero, latest := .None }, pool_paths := alloc.vec.Vec.new _ }

def momentGainRow (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (action : Nat) :=
  gains.val.getD action (alloc.vec.Vec.new logarithm.LogInterval)

def probabilityAt (probabilities : Slice num.Q) (i : Nat) : ℚ :=
  absQ (probabilities.val.getD i .Zero)

def weightedPrefix (probabilities : Slice num.Q) (value : Nat → ℚ) (count : Nat) : ℚ :=
  ∑ i ∈ Finset.range count, probabilityAt probabilities i * value i

def transitionPrefix (outcomes : alloc.vec.Vec policy_certificate.PolicyOutcome)
    (probabilities : Slice num.Q) (count state : Nat) : ℚ :=
  ∑ i ∈ Finset.range count,
    if (momentOutcome outcomes i).next_state.val = state then probabilityAt probabilities i else 0

def momentStorage (outcomes B : Nat) : Nat := outcomes * (2 * B + 1)

theorem momentStorage_succ (count B : Nat) :
    momentStorage (count + 1) B = momentStorage count B + 2 * B + 1 := by
  unfold momentStorage
  ring

structure MomentRowDomain (gains : Slice (alloc.vec.Vec logarithm.LogInterval))
    (action : Std.Usize) (outcomes : alloc.vec.Vec policy_certificate.PolicyOutcome)
    (probabilities occupation : Slice num.Q) (states B : Nat) : Prop where
  gain_index : action.val < gains.val.length
  gain_length : (momentGainRow gains action.val).val.length = outcomes.val.length
  probability_length : probabilities.val.length = outcomes.val.length
  probability_wf : SliceWF probabilities B
  gain_wf : ∀ i, i < outcomes.val.length → IntervalWF (intervalAt (momentGainRow gains action.val) i)
  lower_size : ∀ i, i < outcomes.val.length →
    qLimbs (intervalAt (momentGainRow gains action.val) i).lower ≤ B
  upper_size : ∀ i, i < outcomes.val.length →
    qLimbs (intervalAt (momentGainRow gains action.val) i).upper ≤ B
  occupation_length : occupation.val.length = outcomes.val.length
  occupation_wf : SliceWF occupation B
  clock_fits : ∀ i, i < outcomes.val.length → ClockFits (momentOutcome outcomes i).clock B
  next_index : ∀ i, i < outcomes.val.length → (momentOutcome outcomes i).next_state.val < states
  outcome_index : outcomes.val.length < Usize.max
  state_index : states < Usize.max

structure MomentLoopFacts (gains : Slice (alloc.vec.Vec logarithm.LogInterval))
    (action : Std.Usize) (outcomes : alloc.vec.Vec policy_certificate.PolicyOutcome)
    (probabilities occupation : Slice num.Q) (states B count : Nat)
    (next : alloc.vec.Vec num.Q) (mass lower upper duration : num.Q) : Prop where
  transitions : VectorResult next states (transitionPrefix outcomes probabilities count)
    (momentStorage count B)
  mass_wf : QWF mass
  lower_wf : QWF lower
  upper_wf : QWF upper
  duration_wf : QWF duration
  mass_size : qLimbs mass ≤ momentStorage count B
  lower_size : qLimbs lower ≤ momentStorage count B
  upper_size : qLimbs upper ≤ momentStorage count B
  duration_size : qLimbs duration ≤ momentStorage count B
  mass_value : absQ mass = ∑ i ∈ Finset.range count, probabilityAt probabilities i
  lower_value : absQ lower = weightedPrefix probabilities
    (fun i => absQ (intervalAt (momentGainRow gains action.val) i).lower) count
  upper_value : absQ upper = weightedPrefix probabilities
    (fun i => absQ (intervalAt (momentGainRow gains action.val) i).upper) count
  duration_value : absQ duration = sumPrefix occupation count

private theorem vectorResult_set (out : alloc.vec.Vec num.Q) (index : Std.Usize)
    (value : num.Q) (n B C : Nat) (f : Nat → ℚ)
    (h : VectorResult out n f B) (hBC : B ≤ C)
    (hwf : QWF value) (hsize : qLimbs value ≤ C) :
    VectorResult (out.set index value) n (fun j => if index.val = j then absQ value else f j) C := by
  have hlen := h.1
  refine ⟨by simp [alloc.vec.Vec.set_val_eq, hlen], ?_, ?_⟩
  · intro q hq
    have hmem : q ∈ out.val.set index.val value := by
      simpa [alloc.vec.Vec.deref, alloc.vec.Vec.set_val_eq] using hq
    rcases List.mem_or_eq_of_mem_set hmem with hqold | rfl
    · have hold := h.2.1 q (by simpa [alloc.vec.Vec.deref] using hqold)
      exact ⟨hold.1, le_trans hold.2 hBC⟩
    · exact ⟨hwf, hsize⟩
  · intro j hj
    have hjold : j < out.val.length := by omega
    have hjnew : j < (out.set index value).val.length := by
      simpa [alloc.vec.Vec.set_val_eq] using hjold
    rw [List.getD_eq_getElem _ _ hjnew]
    simp only [alloc.vec.Vec.set_val_eq, List.getElem_set]
    by_cases heq : index.val = j
    · simp [heq]
    · simp only [heq, ↓reduceIte]
      simpa only [List.getD_eq_getElem _ _ hjold] using h.2.2 j hj

private theorem vector_index_mut (values : alloc.vec.Vec num.Q) (index : Std.Usize)
    (hi : index.val < values.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice num.Q) values index =
      ok (values.val[index.val]'hi, values.set index) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  have h := alloc.vec.Vec.index_mut_usize_spec values index hi
  obtain ⟨⟨value, back⟩, hok, hvalue, hback⟩ := exists_ok_of_spec h
  rw [hok, hvalue, hback]

theorem law_action_moments_loop_spec (gains : Slice (alloc.vec.Vec logarithm.LogInterval))
    (action : Std.Usize) (outcomes : alloc.vec.Vec policy_certificate.PolicyOutcome)
    (probabilities occupation : Slice num.Q) (states B : Nat)
    (domain : MomentRowDomain gains action outcomes probabilities occupation states B)
    (next : alloc.vec.Vec num.Q)
    (hnext : VectorResult next states (fun _ => 0) 0)
    (hcap : 8 * (momentStorage outcomes.val.length B + 2 * B + 3) + 16 < Usize.max) :
    policy_certificate.law_action_moments_loop gains action probabilities occupation outcomes next
      .Zero .Zero .Zero .Zero 0#usize ⦃ result =>
        MomentLoopFacts gains action outcomes probabilities occupation states B outcomes.val.length
          result.1 result.2.1 result.2.2.1 result.2.2.2.1 result.2.2.2.2 ⦄ := by
  unfold policy_certificate.law_action_moments_loop
  apply loop.spec_decr_nat
    (measure := fun (st : alloc.vec.Vec num.Q × num.Q × num.Q × num.Q × num.Q × Std.Usize) =>
      outcomes.val.length - st.2.2.2.2.2.val)
    (inv := fun st => st.2.2.2.2.2.val ≤ outcomes.val.length ∧
      MomentLoopFacts gains action outcomes probabilities occupation states B st.2.2.2.2.2.val
        st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1)
  · rintro ⟨transition, mass, lower, upper, duration, i⟩ ⟨hile, h⟩
    dsimp only at *
    unfold policy_certificate.law_action_moments_loop.body
    by_cases hlt : i < alloc.vec.Vec.len outcomes
    · rw [ite_eq_left hlt]
      have hi : i.val < outcomes.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have hip : i.val < probabilities.val.length := by rw [domain.probability_length]; exact hi
      have hig : i.val < (momentGainRow gains action.val).val.length := by rw [domain.gain_length]; exact hi
      have hp := domain.probability_wf (probabilities.val[i.val]'hip)
        (List.getElem_mem hip)
      have hlwf := (domain.gain_wf i.val hi).1
      have huwf := (domain.gain_wf i.val hi).2
      have hls := domain.lower_size i.val hi
      have hus := domain.upper_size i.val hi
      have him : i.val < occupation.val.length := by rw [domain.occupation_length]; exact hi
      have htime := domain.occupation_wf (occupation.val[i.val]'him) (List.getElem_mem him)
      have hn := domain.next_index i.val hi
      have hbound : momentStorage i.val B ≤ momentStorage outcomes.val.length B := by
        unfold momentStorage
        exact Nat.mul_le_mul_right _ hile
      have hms := h.mass_size
      have hlos := h.lower_size
      have hups := h.upper_size
      have hdus := h.duration_size
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec probabilities i hip)]
      simp only [ok_bind]
      apply WP.spec_bind (q_add_spec mass _ h.mass_wf hp.1 (by omega))
      intro mass1 ⟨hmass, hmasswf, hmasssize⟩
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec gains action domain.gain_index)]
      simp only [ok_bind]
      have hrow : gains.val[action.val]'domain.gain_index = momentGainRow gains action.val := by
        simp [momentGainRow, domain.gain_index]
      rw [hrow]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec (momentGainRow gains action.val) i hig)]
      simp only [ok_bind]
      have hinterval : (momentGainRow gains action.val).val[i.val]'hig =
          intervalAt (momentGainRow gains action.val) i.val := by simp [intervalAt, hig]
      rw [hinterval]
      apply WP.spec_bind (q_mul_spec _ _ hp.1 hlwf (by omega))
      intro lowerPart ⟨hlowerPart, hlowerPartWF, hlowerPartSize⟩
      apply WP.spec_bind (q_add_spec lower lowerPart h.lower_wf hlowerPartWF (by omega))
      intro lower1 ⟨hlower, hlowerWF, hlowerSize⟩
      apply WP.spec_bind (q_mul_spec _ _ hp.1 huwf (by omega))
      intro upperPart ⟨hupperPart, hupperPartWF, hupperPartSize⟩
      apply WP.spec_bind (q_add_spec upper upperPart h.upper_wf hupperPartWF (by omega))
      intro upper1 ⟨hupper, hupperWF, hupperSize⟩
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec occupation i him)]
      simp only [ok_bind]
      apply WP.spec_bind (q_add_spec duration _ h.duration_wf htime.1 (by have := htime.2; omega))
      intro duration1 ⟨hduration, hdurationWF, hdurationSize⟩
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec outcomes i hi)]
      simp only [ok_bind]
      have houtcome : outcomes.val[i.val]'hi = momentOutcome outcomes i.val := by simp [momentOutcome, hi]
      rw [houtcome]
      have hntr : (momentOutcome outcomes i.val).next_state.val < transition.val.length := by
        rw [h.transitions.1]; exact hn
      have htr := h.transitions.2.1 (transition.val[(momentOutcome outcomes i.val).next_state.val]'hntr)
        (by simp [alloc.vec.Vec.deref])
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec transition
        (momentOutcome outcomes i.val).next_state hntr)]
      simp only [ok_bind]
      apply WP.spec_bind (q_add_spec _ _ htr.1 hp.1 (by omega))
      intro nextValue ⟨hnextValue, hnextValueWF, hnextValueSize⟩
      rw [vector_index_mut transition (momentOutcome outcomes i.val).next_state hntr]
      simp only [ok_bind]
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by
        have := domain.outcome_index; simp; omega))
      intro i1 hi1
      have hi1v : i1.val = i.val + 1 := by simpa using hi1
      rw [spec_ok]
      change (i1.val ≤ outcomes.val.length ∧ MomentLoopFacts gains action outcomes probabilities occupation states B
        i1.val (transition.set (momentOutcome outcomes i.val).next_state nextValue)
        mass1 lower1 upper1 duration1) ∧
        outcomes.val.length - i1.val < outcomes.val.length - i.val
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hi1v]
      refine ⟨?_, hmasswf, hlowerWF, hupperWF, hdurationWF,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hstorage : momentStorage i.val B ≤ momentStorage (i.val + 1) B := by
          rw [momentStorage_succ]; omega
        have hvalueSize : qLimbs nextValue ≤ momentStorage (i.val + 1) B := by
          rw [momentStorage_succ]; omega
        have hset := vectorResult_set transition (momentOutcome outcomes i.val).next_state
          nextValue states (momentStorage i.val B) (momentStorage (i.val + 1) B)
          (transitionPrefix outcomes probabilities i.val) h.transitions hstorage hnextValueWF hvalueSize
        refine ⟨hset.1, hset.2.1, ?_⟩
        intro state hstate
        rw [hset.2.2 state hstate]
        dsimp only
        unfold transitionPrefix
        rw [Finset.sum_range_succ]
        by_cases heq : (momentOutcome outcomes i.val).next_state.val = state
        · simp only [heq, ↓reduceIte]
          rw [hnextValue]
          have hprevious := h.transitions.2.2 (momentOutcome outcomes i.val).next_state.val hn
          rw [List.getD_eq_getElem _ _ hntr] at hprevious
          rw [hprevious]
          simp only [probabilityAt, List.getD_eq_getElem _ _ hip]
          simp only [heq, transitionPrefix, probabilityAt]
        · simp only [heq, ↓reduceIte, add_zero]
      · rw [momentStorage_succ]; omega
      · rw [momentStorage_succ]; omega
      · rw [momentStorage_succ]; omega
      · rw [momentStorage_succ]; omega
      · rw [hmass, h.mass_value, Finset.sum_range_succ]
        simp [probabilityAt, hip]
      · rw [hlower, hlowerPart, h.lower_value]
        simp [weightedPrefix, Finset.sum_range_succ, probabilityAt, hip]
      · rw [hupper, hupperPart, h.upper_value]
        simp [weightedPrefix, Finset.sum_range_succ, probabilityAt, hip]
      · rw [hduration, h.duration_value]
        simp [sumPrefix, Finset.sum_range_succ, him]
    · rw [ite_eq_right hlt, spec_ok]
      have hieq : i.val = outcomes.val.length := by
        have : ¬ i.val < outcomes.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa [hieq] using h
  · change 0 ≤ outcomes.val.length ∧ MomentLoopFacts gains action outcomes probabilities occupation states B 0
      next .Zero .Zero .Zero .Zero
    refine ⟨by simp, ?_⟩
    refine ⟨?_, trivial, trivial, trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hzero : transitionPrefix outcomes probabilities 0 = (fun _ => 0) := by
        funext state
        simp [transitionPrefix]
      rw [hzero]
      simpa [momentStorage] using hnext
    all_goals simp [momentStorage, qLimbs, absQ, weightedPrefix, sumPrefix]

structure MomentDomain (model : policy_certificate.PolicyModel)
    (gains : alloc.vec.Vec (alloc.vec.Vec logarithm.LogInterval))
    (action : Std.Usize) (probabilities occupation : Slice num.Q) (B : Nat) : Prop where
  action_index : action.val < model.actions.val.length
  row : MomentRowDomain (alloc.vec.Vec.deref gains) action (actionAt model action.val).outcomes
    probabilities occupation model.states.val.length B

noncomputable def expectedEconomicGain (model : policy_certificate.PolicyModel)
    (action : Nat) (probabilities : Slice num.Q) : ℝ :=
  ∑ i ∈ Finset.range (actionAt model action).outcomes.val.length,
    (probabilityAt probabilities i : ℝ) * economicLogGain model action i

def expectedDuration (occupation : Slice num.Q) : ℚ :=
  sumPrefix occupation occupation.val.length

structure ActionMomentFacts (model : policy_certificate.PolicyModel) (action : Nat)
    (probabilities occupation : Slice num.Q)
    (moment : policy_certificate.PolicyActionMoments) (R : Nat) : Prop where
  wf : MomentWF moment model.states.val.length R
  probability : Probability probabilities
  occupation_support : ActionOccupation (alloc.vec.Vec.deref (actionAt model action).outcomes) probabilities occupation
  duration_eq : absQ moment.duration = expectedDuration occupation
  duration_positive : 0 < absQ moment.duration
  transitions : ∀ state, state < model.states.val.length →
    absQ (moment.next_state_probability.val.getD state .Zero) =
      transitionPrefix (actionAt model action).outcomes probabilities
        (actionAt model action).outcomes.val.length state
  transition_nonnegative : Nonnegative (alloc.vec.Vec.deref moment.next_state_probability)
  transition_mass : sumPrefix (alloc.vec.Vec.deref moment.next_state_probability)
    moment.next_state_probability.val.length = 1
  gain_lower : (absQ moment.gain_lower : ℝ) ≤ expectedEconomicGain model action probabilities
  gain_upper : expectedEconomicGain model action probabilities ≤ (absQ moment.gain_upper : ℝ)

theorem ActionMomentFacts.enlarge {model : policy_certificate.PolicyModel} {action R S : Nat}
    {probabilities occupation : Slice num.Q}
    {moment : policy_certificate.PolicyActionMoments}
    (h : ActionMomentFacts model action probabilities occupation moment R)
    (hRS : R ≤ S) : ActionMomentFacts model action probabilities occupation moment S := by
  refine ⟨?_, h.probability, h.occupation_support, h.duration_eq, h.duration_positive, h.transitions,
    h.transition_nonnegative, h.transition_mass, h.gain_lower, h.gain_upper⟩
  refine ⟨h.wf.lower_wf, h.wf.upper_wf, h.wf.duration_wf,
    le_trans h.wf.lower_size hRS, le_trans h.wf.upper_size hRS,
    le_trans h.wf.duration_size hRS, ?_, h.wf.transition_length⟩
  intro value hv
  have hf := h.wf.transition_wf value hv
  exact ⟨hf.1, le_trans hf.2 hRS⟩

def MomentAdmissible (model : policy_certificate.PolicyModel) (action : Nat)
    (probabilities occupation : Slice num.Q) : Prop :=
  Probability probabilities ∧
    ActionOccupation (alloc.vec.Vec.deref (actionAt model action).outcomes) probabilities occupation ∧
    0 < expectedDuration occupation

def ActionMomentVerdict (model : policy_certificate.PolicyModel) (action : Nat)
    (probabilities occupation : Slice num.Q) (R : Nat)
    (verdict : certificate.Verdict policy_certificate.PolicyActionMoments) : Prop :=
  match verdict with
  | .Established moment => ActionMomentFacts model action probabilities occupation moment R
  | .Refuted _ _ _ | .Rejected _ => ¬ MomentAdmissible model action probabilities occupation

theorem transition_sum (outcomes : alloc.vec.Vec policy_certificate.PolicyOutcome)
    (probabilities : Slice num.Q) (states : Nat)
    (hnext : ∀ i, i < outcomes.val.length → (momentOutcome outcomes i).next_state.val < states) :
    (∑ state ∈ Finset.range states, transitionPrefix outcomes probabilities outcomes.val.length state) =
      ∑ i ∈ Finset.range outcomes.val.length, probabilityAt probabilities i := by
  unfold transitionPrefix
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single (momentOutcome outcomes i).next_state.val]
  · simp
  · intro state _ hne
    simp [Ne.symm hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (hnext i (Finset.mem_range.mp hi))))

theorem moment_facts_of_loop (model : policy_certificate.PolicyModel)
    (gains : alloc.vec.Vec (alloc.vec.Vec logarithm.LogInterval))
    (action : Std.Usize) (probabilities occupation : Slice num.Q)
    (B L : Nat) (domain : MomentDomain model gains action probabilities occupation B)
    (allGains : AllGains model gains L)
    (next : alloc.vec.Vec num.Q) (mass lower upper duration : num.Q)
    (h : MomentLoopFacts (alloc.vec.Vec.deref gains) action (actionAt model action.val).outcomes
      probabilities occupation model.states.val.length B
      (actionAt model action.val).outcomes.val.length next mass lower upper duration)
    (hp : Nonnegative probabilities)
    (hsupport : ActionOccupation (alloc.vec.Vec.deref (actionAt model action.val).outcomes) probabilities occupation)
    (hm : absQ mass = 1) (hd : 0 < absQ duration) :
    ActionMomentFacts model action.val probabilities occupation
      { gain_lower := lower, gain_upper := upper, duration, next_state_probability := next }
      (momentStorage (actionAt model action.val).outcomes.val.length B) := by
  have hprobLength := domain.row.probability_length
  have hmass : (∑ i ∈ Finset.range (actionAt model action.val).outcomes.val.length,
      probabilityAt probabilities i) = 1 := by
    rw [← h.mass_value, hm]
  have hprob : Probability probabilities := by
    refine ⟨hp, ?_⟩
    simpa [sumPrefix, probabilityAt, alloc.vec.Vec.deref, hprobLength] using hmass
  have hpvalue : ∀ i, i < (actionAt model action.val).outcomes.val.length →
      0 ≤ probabilityAt probabilities i := by
    intro i hi
    have hip : i < probabilities.val.length := by
      simpa [alloc.vec.Vec.deref, hprobLength] using hi
    simpa [probabilityAt, alloc.vec.Vec.deref] using hp i hip
  have hrow := (allGains.2 action.val domain.action_index).1
  refine ⟨⟨h.lower_wf, h.upper_wf, h.duration_wf, h.lower_size, h.upper_size, h.duration_size,
    h.transitions.2.1, h.transitions.1⟩, hprob, hsupport, ?_, hd, h.transitions.2.2, ?_, ?_, ?_, ?_⟩
  · simpa [expectedDuration, domain.row.occupation_length] using h.duration_value
  · intro state hstate
    have hs : state < model.states.val.length := by
      simpa [alloc.vec.Vec.deref, h.transitions.1] using hstate
    have heq := h.transitions.2.2 state hs
    suffices 0 ≤ absQ (next.val.getD state .Zero) by
      simpa [alloc.vec.Vec.deref] using this
    rw [heq]
    unfold transitionPrefix
    apply Finset.sum_nonneg
    intro i hi
    split_ifs
    · exact hpvalue i (Finset.mem_range.mp hi)
    · exact le_rfl
  · change sumPrefix (alloc.vec.Vec.deref next) next.val.length = 1
    rw [sumPrefix, h.transitions.1]
    calc
      _ = ∑ state ∈ Finset.range model.states.val.length,
          transitionPrefix (actionAt model action.val).outcomes probabilities
            (actionAt model action.val).outcomes.val.length state := by
        apply Finset.sum_congr rfl
        intro state hstate
        simpa [alloc.vec.Vec.deref] using h.transitions.2.2 state (Finset.mem_range.mp hstate)
      _ = 1 := (transition_sum _ _ _ domain.row.next_index).trans hmass
  · change (absQ lower : ℝ) ≤ expectedEconomicGain model action.val probabilities
    rw [h.lower_value]
    unfold weightedPrefix expectedEconomicGain
    push_cast
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hpvalue i (Finset.mem_range.mp hi))
    have hgain := (hrow.2 i (Finset.mem_range.mp hi)).lower_bound
    simpa [momentGainRow, gainRowAt, alloc.vec.Vec.deref] using hgain
  · change expectedEconomicGain model action.val probabilities ≤ (absQ upper : ℝ)
    rw [h.upper_value]
    unfold weightedPrefix expectedEconomicGain
    push_cast
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hpvalue i (Finset.mem_range.mp hi))
    have hgain := (hrow.2 i (Finset.mem_range.mp hi)).upper_bound
    simpa [momentGainRow, gainRowAt, alloc.vec.Vec.deref] using hgain

/-- Actual probability and occupation rows are checked together; elapsed time is the sum of
joint occupation moments and is never reconstructed from independent marginal forecasts. -/
theorem law_action_moments_spec (model : policy_certificate.PolicyModel)
    (gains : alloc.vec.Vec (alloc.vec.Vec logarithm.LogInterval))
    (law action : Std.Usize) (probabilities occupation : Slice num.Q)
    (B L : Nat) (domain : MomentDomain model gains action probabilities occupation B)
    (allGains : AllGains model gains L)
    (hcap : 8 * (momentStorage (actionAt model action.val).outcomes.val.length B + 2 * B + 3) + 16 < Usize.max) :
    policy_certificate.law_action_moments model (alloc.vec.Vec.deref gains) law action
      probabilities occupation ⦃ result =>
      ActionMomentVerdict model action.val probabilities occupation
        (momentStorage (actionAt model action.val).outcomes.val.length B) result ⦄ := by
  unfold policy_certificate.law_action_moments
  simp only [alloc.vec.Vec.index_slice_index]
  rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.actions action domain.action_index)]
  simp only [ok_bind]
  have hact : model.actions.val[action.val]'domain.action_index = actionAt model action.val := by
    simp [actionAt, domain.action_index]
  rw [hact]
  have hplen : Slice.len probabilities = alloc.vec.Vec.len (actionAt model action.val).outcomes := by
    apply UScalar.eq_of_val_eq
    simpa [Slice.len, alloc.vec.Vec.len] using domain.row.probability_length
  have hmlen : Slice.len occupation = alloc.vec.Vec.len (actionAt model action.val).outcomes := by
    apply UScalar.eq_of_val_eq
    simpa [Slice.len, alloc.vec.Vec.len] using domain.row.occupation_length
  simp only [hplen, hmlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hpwf := domain.row.probability_wf
  apply WP.spec_bind (first_negative_spec probabilities
    (fun q hq => (hpwf q hq).1)
    (by simpa [domain.row.probability_length] using domain.row.outcome_index))
  intro negative hnegative
  cases negative with
  | Some index =>
    dsimp only
    have hi : index.val < probabilities.val.length := hnegative.2.1
    rw [eq_ok_of_spec_eq (Slice.index_usize_spec probabilities index hi)]
    simp only [ok_bind]
    apply WP.spec_bind (q_neg_spec _ (hpwf _ (List.getElem_mem hi)).1)
    intro violation _
    simp only [policy_certificate.refuted, spec_ok, ActionMomentVerdict]
    intro hadmissible
    have hpos := hadmissible.1.1 index.val hnegative.2.1
    exact not_lt_of_ge hpos hnegative.2.2
  | None =>
    have hnonnegative := hnegative.1.mp rfl
    have hclock : ∀ out ∈ (alloc.vec.Vec.deref (actionAt model action.val).outcomes).val,
        ClockFits out.clock B := by
      intro out hout
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hout
      subst out
      have hi' : i < (actionAt model action.val).outcomes.val.length := by
        simpa [alloc.vec.Vec.deref] using hi
      have hc := domain.row.clock_fits i hi'
      simpa [momentOutcome, hi', alloc.vec.Vec.deref] using hc
    apply WP.spec_bind (check_action_occupation_spec
      (alloc.vec.Vec.deref (actionAt model action.val).outcomes) probabilities occupation B
      (by simpa [alloc.vec.Vec.deref] using domain.row.probability_length)
      (by simpa [alloc.vec.Vec.deref] using domain.row.occupation_length) hclock
      domain.row.probability_wf domain.row.occupation_wf
      (by simpa [alloc.vec.Vec.deref] using domain.row.outcome_index) (by omega))
    intro support hsupport
    cases support with
    | Rejected reason =>
      simp only [policy_certificate.rejected, spec_ok, ActionMomentVerdict]
      exact fun admissible => hsupport admissible.2.1
    | Refuted kind loc violation =>
      simp only [policy_certificate.refuted, spec_ok, ActionMomentVerdict]
      exact fun admissible => hsupport admissible.2.1
    | Established checked =>
      apply WP.spec_bind (policy_zeros_spec (alloc.vec.Vec.len model.states)
        (by simpa [alloc.vec.Vec.len] using domain.row.state_index))
      intro initial hinitial
      simp only [num.Q.zero, ok_bind]
      apply WP.spec_bind (law_action_moments_loop_spec (alloc.vec.Vec.deref gains) action
        (actionAt model action.val).outcomes probabilities occupation
        model.states.val.length B domain.row initial
        (by simpa [alloc.vec.Vec.len] using hinitial) hcap)
      rintro ⟨next, mass, lower, upper, duration⟩ hloop
      dsimp only at hloop
      apply WP.spec_bind q_one_spec
      intro one ⟨hone, honewf, honesize⟩
      have hms := hloop.mass_size
      apply WP.spec_bind (q_sub_spec mass one hloop.mass_wf honewf (by omega))
      intro discrepancy ⟨hdiscrepancy, hdiscrepancyWF, _⟩
      apply WP.spec_bind (q_is_zero_spec discrepancy hdiscrepancyWF)
      intro normalized hnormalized
      by_cases hnorm : normalized = true
      · rw [ite_eq_left hnorm]
        have hmass : absQ mass = 1 := by
          have hz := hnormalized.mp hnorm
          rw [hdiscrepancy, hone] at hz
          exact sub_eq_zero.mp hz
        apply WP.spec_bind (q_is_positive_spec duration hloop.duration_wf)
        intro positive hpositive
        by_cases hpos : positive = true
        · rw [ite_eq_left hpos, spec_ok]
          exact moment_facts_of_loop model gains action probabilities occupation B L domain allGains
            next mass lower upper duration hloop hnonnegative hsupport hmass (hpositive.mp hpos)
        · rw [ite_eq_right hpos]
          simp only [policy_certificate.rejected, spec_ok, ActionMomentVerdict]
          intro hadmissible
          apply hpos
          apply hpositive.mpr
          have htime : absQ duration = expectedDuration occupation := by
            simpa [expectedDuration, domain.row.occupation_length] using hloop.duration_value
          rw [htime]
          exact hadmissible.2.2
      · rw [ite_eq_right hnorm]
        apply WP.spec_bind (q_abs_spec discrepancy hdiscrepancyWF)
        intro violation _
        simp only [policy_certificate.refuted, spec_ok, ActionMomentVerdict]
        intro hadmissible
        have hmass : absQ mass = 1 := by
          rw [hloop.mass_value]
          simpa [sumPrefix, probabilityAt, domain.row.probability_length]
            using hadmissible.1.2
        exact hnorm (hnormalized.mpr (by rw [hdiscrepancy, hmass, hone]; ring))

end SemArb.Realization.PolicyCertificate
