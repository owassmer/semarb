import SemArb.Realization.PolicyPrimitives

set_option autoImplicit false

namespace SemArb.Realization.PolicyCertificate

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open scoped BigOperators

/-- The finite model's action identity is its state and public decision identifier. -/
def Matching (model : policy_certificate.PolicyModel) (state : Std.Usize)
    (decision : Std.U64) (index : Nat) : Prop :=
  ∃ hi : index < model.actions.val.length,
    (model.actions.val[index]'hi).from_state = state ∧
    (model.actions.val[index]'hi).decision_id = decision

def FirstMatching (model : policy_certificate.PolicyModel) (state : Std.Usize)
    (decision : Std.U64) (index : Nat) : Prop :=
  Matching model state decision index ∧ ∀ j < index, ¬ Matching model state decision j

def MatchingResult (model : policy_certificate.PolicyModel) (state : Std.Usize)
    (decision : Std.U64) (result : opt.Opt Std.Usize) : Prop :=
  match result with
  | .None => ∀ j, ¬ Matching model state decision j
  | .Some index => FirstMatching model state decision index.val

theorem firstMatching_unique {model : policy_certificate.PolicyModel} {state : Std.Usize}
    {decision : Std.U64} {i j : Nat} (hi : FirstMatching model state decision i)
    (hj : FirstMatching model state decision j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hj.2 i hlt hi.1
  · exact hi.2 j hgt hj.1

theorem matching_action_spec (model : policy_certificate.PolicyModel)
    (state : Std.Usize) (decision : Std.U64)
    (hindex : model.actions.val.length < Usize.max) :
    policy_certificate.matching_action model state decision ⦃ result =>
      MatchingResult model state decision result ⦄ := by
  unfold policy_certificate.matching_action policy_certificate.matching_action_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => model.actions.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ model.actions.val.length ∧
      ∀ j < i.val, ¬ Matching model state decision j)
  · intro i ⟨hile, hprevious⟩
    unfold policy_certificate.matching_action_loop.body
    by_cases hlt : i < alloc.vec.Vec.len model.actions
    · rw [ite_eq_left hlt]
      have hi : i.val < model.actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.actions i
        (by simpa [alloc.vec.Vec.length] using hi))]
      simp only [ok_bind]
      by_cases hs : (model.actions.val[i.val]'hi).from_state = state
      · rw [ite_eq_left hs]
        by_cases hd : (model.actions.val[i.val]'hi).decision_id = decision
        · rw [ite_eq_left hd, spec_ok]
          exact ⟨⟨hi, hs, hd⟩, hprevious⟩
        · rw [ite_eq_right hd]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hn : next.val = i.val + 1 := by simpa using hnext
          rw [spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro j hj hmatch
          by_cases hold : j < i.val
          · exact hprevious j hold hmatch
          · have heq : j = i.val := by omega
            subst j
            exact hd hmatch.choose_spec.2
      · rw [ite_eq_right hs]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hn : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj hmatch
        by_cases hold : j < i.val
        · exact hprevious j hold hmatch
        · have heq : j = i.val := by omega
          subst j
          exact hs hmatch.choose_spec.1
    · rw [ite_eq_right hlt, spec_ok]
      have hi : i.val = model.actions.val.length := by
        have : ¬ i.val < model.actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro j hmatch
      exact hprevious j (by have := hmatch.choose; omega) hmatch
  · simp

structure InformationDomain (model : policy_certificate.PolicyModel) (policy : Slice num.Q)
    (B : Nat) : Prop where
  policy_length : policy.val.length = model.actions.val.length
  policy_wf : SliceWF policy B
  action_states : ∀ action ∈ model.actions.val, action.from_state.val < model.states.val.length
  actions_index : model.actions.val.length < Usize.max
  states_index : model.states.val.length < Usize.max

/-- The same decision and weight must be available in every indistinguishable state.
The first-match form follows the executable lookup; action uniqueness is separately
established by the economic model validator. -/
def InformationAt (model : policy_certificate.PolicyModel) (policy : Slice num.Q)
    (action : policy_certificate.PolicyAction) (weight : ℚ) (state : Std.Usize) : Prop :=
  ∃ other : Std.Usize, FirstMatching model state action.decision_id other.val ∧
    absQ (policy.val.getD other.val .Zero) = weight

def ActionInformation (model : policy_certificate.PolicyModel) (policy : Slice num.Q)
    (action : policy_certificate.PolicyAction) (weight : ℚ) : Prop :=
  ∀ (state : Std.Usize) (hs : state.val < model.states.val.length)
    (hfrom : action.from_state.val < model.states.val.length),
    (model.states.val[state.val]'hs).information_class =
      (model.states.val[action.from_state.val]'hfrom).information_class →
    InformationAt model policy action weight state

theorem action_information_matches_spec (model : policy_certificate.PolicyModel)
    (policy : Slice num.Q) (action : Std.Usize) (B : Nat)
    (h : InformationDomain model policy B) (ha : action.val < model.actions.val.length)
    (hcap : 4 * B + 4 < Usize.max) :
    policy_certificate.action_information_matches model policy action ⦃ result =>
      result = true ↔ ActionInformation model policy (model.actions.val[action.val]'ha)
        (absQ (policy.val.getD action.val .Zero)) ⦄ := by
  let act := model.actions.val[action.val]'ha
  have hfrom := h.action_states act (List.getElem_mem ha)
  have hpa : action.val < policy.val.length := by rw [h.policy_length]; exact ha
  have hweight := h.policy_wf (policy.val[action.val]'hpa) (List.getElem_mem hpa)
  unfold policy_certificate.action_information_matches
  simp only [alloc.vec.Vec.index_slice_index]
  rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.actions action
    (by simpa [alloc.vec.Vec.length] using ha))]
  simp only [ok_bind]
  unfold policy_certificate.action_information_matches_loop
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize => model.states.val.length - s.val)
    (inv := fun s : Std.Usize => s.val ≤ model.states.val.length ∧
      ∀ (state : Std.Usize) (hs : state.val < model.states.val.length), state.val < s.val →
        (model.states.val[state.val]'hs).information_class =
          (model.states.val[act.from_state.val]'hfrom).information_class →
        InformationAt model policy act (absQ (policy.val.getD action.val .Zero)) state)
  · intro s ⟨hsle, hprevious⟩
    unfold policy_certificate.action_information_matches_loop.body
    by_cases hlt : s < alloc.vec.Vec.len model.states
    · rw [ite_eq_left hlt]
      have hs : s.val < model.states.val.length := by simpa [alloc.vec.Vec.len] using hlt
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.states s
        (by simpa [alloc.vec.Vec.length] using hs))]
      simp only [ok_bind]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.states act.from_state
        (by simpa [alloc.vec.Vec.length] using hfrom))]
      simp only [ok_bind]
      by_cases hinfo : (model.states.val[s.val]'hs).information_class =
          (model.states.val[act.from_state.val]'hfrom).information_class
      · rw [ite_eq_left hinfo]
        apply WP.spec_bind (matching_action_spec model s act.decision_id h.actions_index)
        intro found hfound
        cases found with
        | None =>
          rw [spec_ok]
          constructor
          · simp
          · intro hall
            rcases hall s hs hfrom hinfo with ⟨other, hfirst, _⟩
            exact False.elim (hfound other.val hfirst.1)
        | Some other =>
          dsimp only
          have ho : other.val < model.actions.val.length := hfound.1.choose
          have hop : other.val < policy.val.length := by rw [h.policy_length]; exact ho
          have hother := h.policy_wf (policy.val[other.val]'hop) (List.getElem_mem hop)
          rw [eq_ok_of_spec_eq (Slice.index_usize_spec policy other (by simpa [Slice.length] using hop))]
          simp only [ok_bind]
          rw [eq_ok_of_spec_eq (Slice.index_usize_spec policy action (by simpa [Slice.length] using hpa))]
          simp only [ok_bind]
          apply WP.spec_bind (q_sub_spec _ _ hother.1 hweight.1 (by have := hother.2; have := hweight.2; omega))
          intro difference ⟨hdiff, hdwf, _⟩
          apply WP.spec_bind (q_is_zero_spec difference hdwf)
          intro zero hzero
          by_cases heq : zero = true
          · rw [ite_eq_left heq]
            apply WP.spec_bind (Usize.add_spec (x := s) (y := 1#usize) (by have := h.states_index; simp; omega))
            intro next hnext
            have hn : next.val = s.val + 1 := by simpa using hnext
            rw [spec_ok]
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            intro state hstate hsn hinformation
            by_cases hold : state.val < s.val
            · exact hprevious state hstate hold hinformation
            · have hseq : state = s := UScalar.eq_of_val_eq (by omega)
              subst state
              refine ⟨other, hfound, ?_⟩
              rw [List.getD_eq_getElem _ _ hop, List.getD_eq_getElem _ _ hpa]
              have hz := hzero.mp heq
              rw [hdiff] at hz
              linarith
          · rw [ite_eq_right heq, spec_ok]
            constructor
            · simp
            · intro hall
              rcases hall s hs hfrom hinfo with ⟨matchIndex, hfirst, hsame⟩
              have hi : matchIndex = other := UScalar.eq_of_val_eq (firstMatching_unique hfirst hfound)
              subst matchIndex
              rw [List.getD_eq_getElem _ _ hop, List.getD_eq_getElem _ _ hpa] at hsame
              apply False.elim
              apply heq
              apply hzero.mpr
              rw [hdiff, hsame, sub_self]
      · rw [ite_eq_right hinfo]
        apply WP.spec_bind (Usize.add_spec (x := s) (y := 1#usize) (by have := h.states_index; simp; omega))
        intro next hnext
        have hn : next.val = s.val + 1 := by simpa using hnext
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro state hstate hsn hinformation
        by_cases hold : state.val < s.val
        · exact hprevious state hstate hold hinformation
        · have hseq : state = s := UScalar.eq_of_val_eq (by omega)
          subst state
          exact False.elim (hinfo hinformation)
    · rw [ite_eq_right hlt, spec_ok]
      have hs : s.val = model.states.val.length := by
        have : ¬ s.val < model.states.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      constructor
      · intro _ state hstate _ hinformation
        exact hprevious state hstate (by omega) hinformation
      · intro _; rfl
  · simp

def InformationVerdict (verdict : certificate.Verdict Unit) (claim : Prop) : Prop :=
  match verdict with
  | .Established _ => claim
  | .Refuted _ _ _ | .Rejected _ => ¬ claim

theorem check_policy_nonnegative_spec (policy : Slice num.Q) (B : Nat)
    (h : SliceWF policy B) (hindex : policy.val.length < Usize.max) :
    policy_certificate.check_policy_nonnegative policy ⦃ verdict =>
      InformationVerdict verdict (Nonnegative policy) ⦄ := by
  unfold policy_certificate.check_policy_nonnegative policy_certificate.check_policy_nonnegative_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => policy.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ policy.val.length ∧
      ∀ j, j < i.val → 0 ≤ absQ (policy.val.getD j .Zero))
  · intro i ⟨hile, hprevious⟩
    unfold policy_certificate.check_policy_nonnegative_loop.body
    by_cases hlt : i < Slice.len policy
    · rw [ite_eq_left hlt]
      have hi : i.val < policy.val.length := by simpa [Slice.len] using hlt
      have hwf := (h _ (List.getElem_mem hi)).1
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec policy i (by simpa [Slice.length] using hi))]
      simp only [ok_bind]
      apply WP.spec_bind (q_is_negative_spec _ hwf)
      intro negative hnegative
      by_cases hneg : negative = true
      · rw [ite_eq_left hneg]
        apply WP.spec_bind (q_neg_spec _ hwf)
        intro violation _
        simp only [policy_certificate.refuted, ok_bind, spec_ok, InformationVerdict]
        intro hall
        have hn := hall i.val hi
        rw [List.getD_eq_getElem _ _ hi] at hn
        have hn' := hnegative.mp hneg
        linarith
      · rw [ite_eq_right hneg]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hn : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj
        by_cases hold : j < i.val
        · exact hprevious j hold
        · have heq : j = i.val := by omega
          subst j
          rw [List.getD_eq_getElem _ _ hi]
          exact le_of_not_gt (fun hbad => hneg (hnegative.mpr hbad))
    · rw [ite_eq_right hlt, spec_ok]
      have hi : i.val = policy.val.length := by
        have : ¬ i.val < policy.val.length := by simpa [Slice.len] using hlt
        omega
      intro j hj
      exact hprevious j (by omega)
  · simp

def statePolicyWeight (model : policy_certificate.PolicyModel) (policy : Slice num.Q)
    (state : Std.Usize) (j : Nat) : ℚ :=
  if hj : j < model.actions.val.length then
    if (model.actions.val[j]'hj).from_state = state then absQ (policy.val.getD j .Zero) else 0
  else 0

def StateInformation (model : policy_certificate.PolicyModel) (policy : Slice num.Q)
    (state : Std.Usize) : Prop :=
  (∑ j ∈ Finset.range model.actions.val.length, statePolicyWeight model policy state j) = 1 ∧
  ∀ (j : Nat) (hj : j < model.actions.val.length),
    (model.actions.val[j]'hj).from_state = state →
    ActionInformation model policy (model.actions.val[j]'hj) (absQ (policy.val.getD j .Zero))

theorem check_state_policy_spec (model : policy_certificate.PolicyModel)
    (policy : Slice num.Q) (state : Std.Usize) (B : Nat)
    (h : InformationDomain model policy B)
    (hcap : 2 * (model.actions.val.length * (B + 1) + 2 * B + 2) + 4 < Usize.max) :
    policy_certificate.check_state_policy model policy state ⦃ verdict =>
      InformationVerdict verdict (StateInformation model policy state) ⦄ := by
  unfold policy_certificate.check_state_policy
  apply WP.spec_bind q_zero_spec
  intro zero ⟨hz, hzwf, hzsize⟩
  unfold policy_certificate.check_state_policy_loop
  apply loop.spec_decr_nat
    (measure := fun st : num.Q × Std.Usize => model.actions.val.length - st.2.val)
    (inv := fun (mass, i) => i.val ≤ model.actions.val.length ∧ QWF mass ∧
      absQ mass = ∑ j ∈ Finset.range i.val, statePolicyWeight model policy state j ∧
      qLimbs mass ≤ i.val * (B + 1) ∧
      ∀ (j : Nat) (hj : j < model.actions.val.length), j < i.val →
        (model.actions.val[j]'hj).from_state = state →
        ActionInformation model policy (model.actions.val[j]'hj) (absQ (policy.val.getD j .Zero)))
  · rintro ⟨mass, i⟩ ⟨hile, hmasswf, hmass, hmasssize, hprevious⟩
    unfold policy_certificate.check_state_policy_loop.body
    dsimp only at *
    by_cases hlt : i < alloc.vec.Vec.len model.actions
    · rw [ite_eq_left hlt]
      have hi : i.val < model.actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have hip : i.val < policy.val.length := by rw [h.policy_length]; exact hi
      have hweight := h.policy_wf (policy.val[i.val]'hip) (List.getElem_mem hip)
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.actions i
        (by simpa [alloc.vec.Vec.length] using hi))]
      simp only [ok_bind]
      by_cases hs : (model.actions.val[i.val]'hi).from_state = state
      · rw [ite_eq_left hs]
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec policy i (by simpa [Slice.length] using hip))]
        simp only [ok_bind]
        have hsizele : i.val * (B + 1) ≤ model.actions.val.length * (B + 1) := Nat.mul_le_mul_right _ hile
        apply WP.spec_bind (q_add_spec mass _ hmasswf hweight.1 (by have := hweight.2; omega))
        intro nextMass ⟨hnextMass, hnextwf, hnextsize⟩
        apply WP.spec_bind (action_information_matches_spec model policy i B h hi (by omega))
        intro informationMatches hmatches
        by_cases htrue : informationMatches = true
        · rw [ite_eq_left htrue]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize)
            (by have := h.actions_index; simp; omega))
          intro next hnext
          have hn : next.val = i.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, hnextwf, ?_, ?_, ?_⟩, by omega⟩
          · rw [hn, Finset.sum_range_succ, ← hmass]
            simpa only [statePolicyWeight, dite_eq_left hi, ite_eq_left hs,
              List.getD_eq_getElem _ _ hip] using hnextMass
          · rw [hn, Nat.add_mul, Nat.one_mul]
            have := hweight.2
            omega
          · intro j hj hjn hsource
            by_cases hold : j < i.val
            · exact hprevious j hj hold hsource
            · have heq : j = i.val := by omega
              subst j
              exact hmatches.mp htrue
        · rw [ite_eq_right htrue]
          simp only [policy_certificate.rejected, ok_bind, spec_ok, InformationVerdict]
          intro hall
          exact htrue (hmatches.mpr (hall.2 i.val hi hs))
      · rw [ite_eq_right hs]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize)
          (by have := h.actions_index; simp; omega))
        intro next hnext
        have hn : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, hmasswf, ?_, ?_, ?_⟩, by omega⟩
        · rw [hn, Finset.sum_range_succ]
          simpa [statePolicyWeight, hi, hs] using hmass
        · rw [hn, Nat.add_mul, Nat.one_mul]
          omega
        · intro j hj hjn hsource
          by_cases hold : j < i.val
          · exact hprevious j hj hold hsource
          · have heq : j = i.val := by omega
            subst j
            exact False.elim (hs hsource)
    · rw [ite_eq_right hlt]
      have hi : i.val = model.actions.val.length := by
        have : ¬ i.val < model.actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      apply WP.spec_bind q_one_spec
      intro one ⟨hone, honewf, honesize⟩
      apply WP.spec_bind (q_sub_spec mass one hmasswf honewf (by rw [hi] at hmasssize; omega))
      intro discrepancy ⟨hdiscrepancy, hdwf, _⟩
      apply WP.spec_bind (q_is_zero_spec discrepancy hdwf)
      intro equal hequal
      by_cases heq : equal = true
      · rw [ite_eq_left heq, spec_ok]
        refine ⟨?_, ?_⟩
        · have hz' := hequal.mp heq
          rw [hdiscrepancy, hone, hmass, hi] at hz'
          linarith
        · intro j hj hs
          exact hprevious j hj (by omega) hs
      · rw [ite_eq_right heq]
        apply WP.spec_bind (q_abs_spec discrepancy hdwf)
        intro violation _
        simp only [policy_certificate.refuted, ok_bind, spec_ok, InformationVerdict]
        intro hall
        apply heq
        apply hequal.mpr
        rw [hdiscrepancy, hone, hmass, hi, hall.1, sub_self]
  · simp only [UScalar.ofNatCore_val_eq, Finset.range_zero, Finset.sum_empty, Nat.zero_mul]
    refine ⟨Nat.zero_le _, hzwf, hz, ?_, ?_⟩
    · omega
    · intro j hj hzero
      omega

def InformationPolicy (model : policy_certificate.PolicyModel) (policy : Slice num.Q) : Prop :=
  Nonnegative policy ∧ ∀ state : Std.Usize, state.val < model.states.val.length →
    StateInformation model policy state

theorem check_information_policy_spec (model : policy_certificate.PolicyModel)
    (policy : Slice num.Q) (B : Nat) (h : InformationDomain model policy B)
    (hcap : 2 * (model.actions.val.length * (B + 1) + 2 * B + 2) + 4 < Usize.max) :
    policy_certificate.check_information_policy model policy ⦃ verdict =>
      InformationVerdict verdict (InformationPolicy model policy) ⦄ := by
  unfold policy_certificate.check_information_policy
  have hlen : Slice.len policy = alloc.vec.Vec.len model.actions :=
    UScalar.eq_of_val_eq (by simpa [Slice.len, alloc.vec.Vec.len] using h.policy_length)
  simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (check_policy_nonnegative_spec policy B h.policy_wf
    (by rw [h.policy_length]; exact h.actions_index))
  intro nonnegative hnonnegative
  cases nonnegative with
  | Refuted kind loc violation =>
    simp only [policy_certificate.refuted, spec_ok, InformationVerdict]
    exact fun hall => hnonnegative hall.1
  | Rejected reason =>
    simp only [policy_certificate.rejected, spec_ok, InformationVerdict]
    exact fun hall => hnonnegative hall.1
  | Established checked =>
    dsimp only
    unfold policy_certificate.check_information_policy_loop
    apply loop.spec_decr_nat
      (measure := fun s : Std.Usize => model.states.val.length - s.val)
      (inv := fun s : Std.Usize => s.val ≤ model.states.val.length ∧
        ∀ state : Std.Usize, state.val < s.val → StateInformation model policy state)
    · intro s ⟨hsle, hprevious⟩
      unfold policy_certificate.check_information_policy_loop.body
      by_cases hlt : s < alloc.vec.Vec.len model.states
      · rw [ite_eq_left hlt]
        have hs : s.val < model.states.val.length := by simpa [alloc.vec.Vec.len] using hlt
        apply WP.spec_bind (check_state_policy_spec model policy s B h hcap)
        intro verdict hclaim
        cases verdict with
        | Refuted kind loc violation =>
          simp only [policy_certificate.refuted, ok_bind, spec_ok, InformationVerdict]
          exact fun hall => hclaim (hall.2 s hs)
        | Rejected reason =>
          simp only [policy_certificate.rejected, ok_bind, spec_ok, InformationVerdict]
          exact fun hall => hclaim (hall.2 s hs)
        | Established checked =>
          dsimp only
          apply WP.spec_bind (Usize.add_spec (x := s) (y := 1#usize)
            (by have := h.states_index; simp; omega))
          intro next hnext
          have hn : next.val = s.val + 1 := by simpa using hnext
          rw [spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro state hsn
          by_cases hold : state.val < s.val
          · exact hprevious state hold
          · have heq : state = s := UScalar.eq_of_val_eq (by omega)
            subst state
            exact hclaim
      · rw [ite_eq_right hlt, spec_ok]
        have hs : s.val = model.states.val.length := by
          have : ¬ s.val < model.states.val.length := by simpa [alloc.vec.Vec.len] using hlt
          omega
        exact ⟨hnonnegative, fun state hstate => hprevious state (by omega)⟩
    · simp

end SemArb.Realization.PolicyCertificate
