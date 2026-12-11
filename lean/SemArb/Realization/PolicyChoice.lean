import SemArb.Realization.LinearKernel

/-! The recorded random choice selects one complete action, using the exact cumulative
distribution. Its producer's independent uniform entropy is a separate evidence premise.
The executable scan validates every probability in the row before admitting the choice. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace SemArb.Realization.PolicyChoice

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open scoped BigOperators

/-- Construct exactly one information row, preserving every complete native alternative.
The row carries no invented financial states, outcomes or probability law. -/
theorem choice_row_spec (alternatives : Std.Usize) (hlen : alternatives.val < Usize.max) :
    policy_binding.choice_row alternatives ⦃ row => row.states = 1#usize ∧
      row.actions.val.length = alternatives.val ∧ ∀ action ∈ row.actions.val, action = 0#usize ⦄ := by
  unfold policy_binding.choice_row
  have hloop : policy_binding.choice_row_loop alternatives (alloc.vec.Vec.new Std.Usize) 0#usize
      ⦃ actions => actions.val.length = alternatives.val ∧
        ∀ action ∈ actions.val, action = 0#usize ⦄ := by
    unfold policy_binding.choice_row_loop
    apply loop.spec_decr_nat
      (measure := fun s : alloc.vec.Vec Std.Usize × Std.Usize => alternatives.val - s.2.val)
      (inv := fun s : alloc.vec.Vec Std.Usize × Std.Usize => s.2.val ≤ alternatives.val ∧
        s.1.val.length = s.2.val ∧ ∀ action ∈ s.1.val, action = 0#usize)
    · rintro ⟨actions, i⟩ ⟨hile, hsize, hzero⟩
      dsimp only at *
      unfold policy_binding.choice_row_loop.body
      by_cases hlt : i < alternatives
      · rw [ite_eq_left hlt]
        have hi : i.val < alternatives.val := hlt
        apply WP.spec_bind (alloc.vec.Vec.push_spec actions 0#usize (by omega))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro nextIndex hnextIndex
        have hnextValue : nextIndex.val = i.val + 1 := by simpa using hnextIndex
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · simp only [hnext, List.length_append, List.length_singleton, hsize, hnextValue]
        · intro action haction
          rw [hnext] at haction
          rcases List.mem_append.mp haction with haction | haction
          · exact hzero action haction
          · simpa using haction
      · rw [ite_eq_right hlt, spec_ok]
        have hend : i.val = alternatives.val := by
          have : ¬i.val < alternatives.val := hlt
          omega
        exact ⟨hsize.trans hend, hzero⟩
    · simp [alloc.vec.Vec.new]
  apply WP.spec_bind hloop
  intro actions hactions
  rw [spec_ok]
  exact ⟨rfl, hactions⟩

def weight (actions : List Std.Usize) (probabilities : List num.Q)
    (state : Std.Usize) (index : Nat) : ℚ :=
  if hi : index < actions.length then
    if (actions[index]'hi) = state then absQ (probabilities.getD index .Zero) else 0
  else 0

def mass (actions : List Std.Usize) (probabilities : List num.Q)
    (state : Std.Usize) (count : Nat) : ℚ :=
  ∑ j ∈ Finset.range count, weight actions probabilities state j

def NonnegativeThrough (actions : List Std.Usize)
    (probabilities : List num.Q) (state : Std.Usize) (count : Nat) : Prop :=
  ∀ (j : Nat) (hj : j < actions.length), j < count →
    (actions[j]'hj) = state → 0 ≤ absQ (probabilities.getD j .Zero)

def Row (actions : List Std.Usize) (probabilities : List num.Q)
    (state : Std.Usize) : Prop :=
  NonnegativeThrough actions probabilities state actions.length ∧
  mass actions probabilities state actions.length = 1

def Interval (actions : List Std.Usize) (probabilities : List num.Q)
    (state : Std.Usize) (draw : ℚ) (index : Nat) : Prop :=
  ∃ hi : index < actions.length, (actions[index]'hi) = state ∧
    mass actions probabilities state index ≤ draw ∧
    draw < mass actions probabilities state (index + 1)

def SelectionThrough (actions : List Std.Usize)
    (probabilities : List num.Q) (state : Std.Usize) (draw : ℚ) (count : Nat) :
    opt.Opt Std.Usize → Prop
  | .None => mass actions probabilities state count ≤ draw
  | .Some index => index.val < count ∧ Interval actions probabilities state draw index.val

def RowVerdict (actions : List Std.Usize) (probabilities : List num.Q)
    (state : Std.Usize) (draw : ℚ) : certificate.Verdict Std.Usize → Prop
  | .Established index => Row actions probabilities state ∧
      Interval actions probabilities state draw index.val
  | .Rejected _ => ¬ Row actions probabilities state
  | .Refuted _ _ _ => False

private theorem compare_selection_spec (draw cumulative next : num.Q)
    (selected : opt.Opt Std.Usize) (index : Std.Usize)
    (hd : QWF draw) (hc : QWF cumulative) (hn : QWF next)
    (hcap₁ : 2 * (qLimbs draw + qLimbs cumulative) + 4 < Usize.max)
    (hcap₂ : 2 * (qLimbs draw + qLimbs next) + 4 < Usize.max) :
    policy_binding.choose_interval draw cumulative next selected index
      ⦃ result => result = if absQ cumulative ≤ absQ draw ∧ absQ draw < absQ next
        then .Some index else selected ⦄ := by
  unfold policy_binding.choose_interval
  apply WP.spec_bind (q_compare_spec draw cumulative hd hc (by omega))
  intro c hcmp
  cases c with
  | Less =>
    have hlt : absQ draw < absQ cumulative := hcmp
    simp [spec_ok, not_le_of_gt hlt]
  | Equal =>
    have hle : absQ cumulative ≤ absQ draw := le_of_eq hcmp.symm
    simp only [ok_bind, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (q_compare_spec draw next hd hn (by omega))
    intro c₁ hcmp₁
    cases c₁ <;> simp only [ok_bind, Bool.false_eq_true, ↓reduceIte, spec_ok]
    · simp [hle, show absQ draw < absQ next from hcmp₁]
    · simp [hle, show ¬ absQ draw < absQ next from not_lt_of_ge (le_of_eq hcmp₁.symm)]
    · simp [hle, show ¬ absQ draw < absQ next from not_lt_of_ge (le_of_lt hcmp₁)]
  | Greater =>
    have hle : absQ cumulative ≤ absQ draw := le_of_lt hcmp
    simp only [ok_bind, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (q_compare_spec draw next hd hn (by omega))
    intro c₁ hcmp₁
    cases c₁ <;> simp only [ok_bind, Bool.false_eq_true, ↓reduceIte, spec_ok]
    · simp [hle, show absQ draw < absQ next from hcmp₁]
    · simp [hle, show ¬ absQ draw < absQ next from not_lt_of_ge (le_of_eq hcmp₁.symm)]
    · simp [hle, show ¬ absQ draw < absQ next from not_lt_of_ge (le_of_lt hcmp₁)]

private theorem selection_advance (actions : List Std.Usize)
    (probabilities : List num.Q) (state : Std.Usize) (draw : ℚ)
    (index : Nat) (selected : opt.Opt Std.Usize) (machineIndex : Std.Usize)
    (hi : index < actions.length) (hmachine : machineIndex.val = index)
    (hs : (actions[index]'hi) = state)
    (hprevious : SelectionThrough actions probabilities state draw index selected) :
    SelectionThrough actions probabilities state draw (index + 1)
      (if mass actions probabilities state index ≤ draw ∧
          draw < mass actions probabilities state (index + 1)
        then .Some machineIndex else selected) := by
  split
  · rename_i hhit
    exact ⟨by omega, ⟨by omega, by simpa [hmachine] using hs, by simpa [hmachine] using hhit⟩⟩
  · rename_i hmiss
    cases selected with
    | None =>
      dsimp only [SelectionThrough] at *
      exact le_of_not_gt (fun hlt => hmiss ⟨hprevious, hlt⟩)
    | Some previous => exact ⟨by have := hprevious.1; omega, hprevious.2⟩

theorem choice_loop_spec (one : num.Q) (actions : alloc.vec.Vec Std.Usize)
    (probabilities : Slice num.Q) (state : Std.Usize) (draw : num.Q)
    (cumulative : num.Q) (selected : opt.Opt Std.Usize) (index : Std.Usize) (B : Nat)
    (hone : QWF one ∧ absQ one = 1 ∧ qLimbs one ≤ 1)
    (hdraw : QWF draw) (hdraw_range : 0 ≤ absQ draw ∧ absQ draw < 1)
    (hshape : probabilities.val.length = actions.val.length)
    (hwf : SliceWF probabilities B) (hindex : actions.val.length < Usize.max)
    (hcap : 2 * (actions.val.length * (B + 1) + qLimbs draw + B + 2) + 4 < Usize.max)
    (hstart : index.val ≤ actions.val.length ∧ QWF cumulative ∧
      absQ cumulative = mass actions.val probabilities.val state index.val ∧
      qLimbs cumulative ≤ index.val * (B + 1) ∧
      NonnegativeThrough actions.val probabilities.val state index.val ∧
      SelectionThrough actions.val probabilities.val state (absQ draw) index.val selected) :
    policy_binding.check_policy_choice_loop one actions probabilities state draw cumulative selected index
      ⦃ result => RowVerdict actions.val probabilities.val state (absQ draw) result ⦄ := by
  unfold policy_binding.check_policy_choice_loop
  apply loop.spec_decr_nat
    (measure := fun st : num.Q × opt.Opt Std.Usize × Std.Usize => actions.val.length - st.2.2.val)
    (inv := fun (total, chosen, i) => i.val ≤ actions.val.length ∧ QWF total ∧
      absQ total = mass actions.val probabilities.val state i.val ∧
      qLimbs total ≤ i.val * (B + 1) ∧
      NonnegativeThrough actions.val probabilities.val state i.val ∧
      SelectionThrough actions.val probabilities.val state (absQ draw) i.val chosen)
  · rintro ⟨total, chosen, i⟩ ⟨hile, htwf, ht, htl, hnonnegative, hchosen⟩
    unfold policy_binding.check_policy_choice_loop.body
    dsimp only at *
    have hmul : i.val * (B + 1) ≤ actions.val.length * (B + 1) :=
      Nat.mul_le_mul_right _ hile
    by_cases hlt : i < alloc.vec.Vec.len actions
    · rw [ite_eq_left hlt]
      have hi : i.val < actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have hip : i.val < probabilities.val.length := by omega
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec actions i
        (by simpa [alloc.vec.Vec.length] using hi))]
      simp only [ok_bind]
      by_cases hs : (actions.val[i.val]'hi) = state
      · rw [ite_eq_left hs]
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec probabilities i
          (by simpa [Slice.length] using hip))]
        simp only [ok_bind]
        have hp := hwf _ (List.getElem_mem hip)
        apply WP.spec_bind (q_is_negative_spec _ hp.1)
        intro negative hnegative
        by_cases hneg : negative = true
        · rw [ite_eq_left hneg, spec_ok]
          dsimp only [RowVerdict]
          intro hrow
          have hn := hrow.1 i.val hi hi hs
          rw [List.getD_eq_getElem _ _ hip] at hn
          have hn' := hnegative.mp hneg
          linarith
        · rw [ite_eq_right hneg]
          have hpnonnegative : 0 ≤ absQ (probabilities.val[i.val]'hip) :=
            le_of_not_gt (fun hbad => hneg (hnegative.mpr hbad))
          apply WP.spec_bind (q_add_spec total _ htwf hp.1 (by have := hp.2; omega))
          intro next ⟨hn, hnwf, hnl⟩
          have hnext : absQ next = mass actions.val probabilities.val state (i.val + 1) := by
            rw [hn, ht]
            simp only [mass, Finset.sum_range_succ]
            congr 1
            simp only [weight, dite_eq_left hi, ite_eq_left hs, List.getD_eq_getElem _ _ hip]
          apply WP.spec_bind (compare_selection_spec draw total next chosen i hdraw htwf hnwf
            (by omega) (by have := hp.2; omega))
          intro chosen₁ hchosen₁
          have hnextchosen : SelectionThrough actions.val probabilities.val state (absQ draw)
              (i.val + 1) chosen₁ := by
            rw [hchosen₁, ht, hnext]
            exact selection_advance _ _ _ _ _ _ _ hi rfl hs hchosen
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro j hj
          have hjv : j.val = i.val + 1 := by simpa using hj
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, hnwf, by simpa [hjv] using hnext, ?_, ?_,
            by simpa [hjv] using hnextchosen⟩, by omega⟩
          · rw [hjv, Nat.add_mul, Nat.one_mul]
            have := hp.2
            omega
          · intro k hk hkj hks
            by_cases hki : k < i.val
            · exact hnonnegative k hk hki hks
            · have heq : k = i.val := by omega
              subst k
              change 0 ≤ absQ (probabilities.val.getD i.val .Zero)
              rw [List.getD_eq_getElem _ _ hip]
              exact hpnonnegative
      · rw [ite_eq_right hs]
        have hsame : mass actions.val probabilities.val state (i.val + 1) =
            mass actions.val probabilities.val state i.val := by
          simp [mass, Finset.sum_range_succ, weight, hi, hs]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro j hj
        have hjv : j.val = i.val + 1 := by simpa using hj
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, htwf, by simpa [hjv, hsame] using ht, ?_, ?_, ?_⟩, by omega⟩
        · rw [hjv, Nat.add_mul, Nat.one_mul]
          omega
        · intro k hk hkj hks
          by_cases hki : k < i.val
          · exact hnonnegative k hk hki hks
          · have heq : k = i.val := by omega
            subst k
            exact False.elim (hs hks)
        · cases chosen with
          | None => simpa [SelectionThrough, hjv, hsame] using hchosen
          | Some previous => exact ⟨by have := hchosen.1; omega, hchosen.2⟩
    · rw [ite_eq_right hlt]
      have hi : i.val = actions.val.length := by
        have : ¬ i.val < actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      apply WP.spec_bind (q_compare_spec total one htwf hone.1 (by have := hone.2.2; omega))
      intro c hc
      cases c with
      | Less =>
        simp only [ok_bind, Bool.false_eq_true, ↓reduceIte, spec_ok, RowVerdict]
        intro hrow
        have htone : absQ total = 1 := by rw [ht, hi, hrow.2]
        have hlt' : absQ total < absQ one := hc
        rw [htone, hone.2.1] at hlt'
        exact (lt_irrefl 1) hlt'
      | Equal =>
        simp only [ok_bind, ↓reduceIte]
        have hrow : Row actions.val probabilities.val state :=
          ⟨by simpa [hi] using hnonnegative, by rw [← hi, ← ht, hc, hone.2.1]⟩
        cases chosen with
        | None =>
          have hnone : absQ total ≤ absQ draw := by simpa [SelectionThrough, ← ht] using hchosen
          have htotal : absQ total = 1 := hc.trans hone.2.1
          exact False.elim (by have := hdraw_range.2; linarith)
        | Some previous =>
          rw [spec_ok]
          exact ⟨hrow, hchosen.2⟩
      | Greater =>
        simp only [ok_bind, Bool.false_eq_true, ↓reduceIte, spec_ok, RowVerdict]
        intro hrow
        have htone : absQ total = 1 := by rw [ht, hi, hrow.2]
        have hgt' : absQ one < absQ total := hc
        rw [htone, hone.2.1] at hgt'
        exact (lt_irrefl 1) hgt'
  · exact hstart

def AdmissibleChoice (model : policy_binding.ChoiceDomain) (probabilities : Slice num.Q)
    (choice : policy_binding.RecordedPolicyChoice) : Prop :=
  choice.state.val < model.states.val ∧
  probabilities.val.length = model.actions.val.length ∧
  0 ≤ absQ choice.draw ∧ absQ choice.draw < 1 ∧
  Row model.actions.val probabilities.val choice.state

def ChoiceVerdict (model : policy_binding.ChoiceDomain) (probabilities : Slice num.Q)
    (choice : policy_binding.RecordedPolicyChoice) : certificate.Verdict Std.Usize → Prop
  | .Established index => AdmissibleChoice model probabilities choice ∧
      Interval model.actions.val probabilities.val choice.state (absQ choice.draw) index.val
  | .Rejected _ => ¬ AdmissibleChoice model probabilities choice
  | .Refuted _ _ _ => False

/-- The actual extracted selector admits exactly the well-formed probability rows and draws;
its returned action is in the recorded draw's half-open cumulative-probability interval. -/
theorem check_policy_choice_spec (model : policy_binding.ChoiceDomain)
    (probabilities : Slice num.Q) (choice : policy_binding.RecordedPolicyChoice) (B : Nat)
    (hdraw : QWF choice.draw) (hwf : SliceWF probabilities B)
    (hindex : model.actions.val.length < Usize.max)
    (hcap : 2 * (model.actions.val.length * (B + 1) + qLimbs choice.draw + B + 2) + 4 < Usize.max) :
    policy_binding.check_policy_choice model probabilities choice
      ⦃ result => ChoiceVerdict model probabilities choice result ⦄ := by
  unfold policy_binding.check_policy_choice
  by_cases hstate : choice.state ≥ model.states
  · rw [ite_eq_left hstate, spec_ok]
    intro hadmissible
    have hstate' : model.states.val ≤ choice.state.val := by
      simpa [alloc.vec.Vec.len] using hstate
    exact (Nat.not_lt_of_ge hstate') hadmissible.1
  · rw [ite_eq_right hstate]
    have hs : choice.state.val < model.states.val := by
      have : ¬ model.states.val ≤ choice.state.val := by
        simpa [alloc.vec.Vec.len] using hstate
      omega
    dsimp only
    by_cases hlen : Slice.len probabilities = alloc.vec.Vec.len model.actions
    · simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hshape : probabilities.val.length = model.actions.val.length := by
        simpa [Slice.len, alloc.vec.Vec.len] using congrArg UScalar.val hlen
      apply WP.spec_bind (q_is_negative_spec choice.draw hdraw)
      intro negative hnegative
      by_cases hneg : negative = true
      · rw [ite_eq_left hneg, spec_ok]
        intro hadmissible
        exact (not_lt_of_ge hadmissible.2.2.1) (hnegative.mp hneg)
      · rw [ite_eq_right hneg]
        have hnonnegative : 0 ≤ absQ choice.draw :=
          le_of_not_gt (fun hbad => hneg (hnegative.mpr hbad))
        apply WP.spec_bind q_one_spec
        intro one ⟨hone, howf, hol⟩
        apply WP.spec_bind (q_compare_spec choice.draw one hdraw howf (by omega))
        intro c hc
        cases c with
        | Less =>
          simp only [ok_bind, ↓reduceIte]
          have hless : absQ choice.draw < 1 := by
            have hc' : absQ choice.draw < absQ one := hc
            simpa [hone] using hc'
          apply WP.spec_bind q_zero_spec
          intro zero ⟨hz, hzwf, hzl⟩
          apply spec_mono (choice_loop_spec one model.actions probabilities choice.state choice.draw
            zero .None (0#usize) B ⟨howf, hone, by omega⟩ hdraw ⟨hnonnegative, hless⟩
            hshape hwf hindex hcap ?_) ?_
          · refine ⟨by simp, hzwf, by simpa [mass] using hz, by simp; omega, ?_, ?_⟩
            · intro j _ hzero
              simp at hzero
            · simpa [SelectionThrough, mass] using hnonnegative
          · intro result hr
            cases result with
            | Established index => exact ⟨⟨hs, hshape, hnonnegative, hless, hr.1⟩, hr.2⟩
            | Rejected reason => exact fun hvalid => hr hvalid.2.2.2.2
            | Refuted kind loc violation => exact hr
        | Equal =>
          simp only [ok_bind, Bool.false_eq_true, ↓reduceIte, spec_ok]
          intro hadmissible
          have hequal : absQ choice.draw = 1 := hc.trans hone
          have hless := hadmissible.2.2.2.1
          linarith
        | Greater =>
          simp only [ok_bind, Bool.false_eq_true, ↓reduceIte, spec_ok]
          intro hadmissible
          have hgreater : 1 < absQ choice.draw := by
            have hc' : absQ one < absQ choice.draw := hc
            simpa [hone] using hc'
          have hless := hadmissible.2.2.2.1
          linarith
    · have hne : (Slice.len probabilities != alloc.vec.Vec.len model.actions) = true := by simp [hlen]
      rw [hne, ite_eq_left rfl, spec_ok]
      intro hadmissible
      exact hlen (UScalar.eq_of_val_eq (by
        simpa [Slice.len, alloc.vec.Vec.len] using hadmissible.2.1))

theorem check_policy_choice_positive (model : policy_binding.ChoiceDomain)
    (probabilities : Slice num.Q) (choice : policy_binding.RecordedPolicyChoice) (B : Nat)
    (hdraw : QWF choice.draw) (hwf : SliceWF probabilities B)
    (hindex : model.actions.val.length < Usize.max)
    (hcap : 2 * (model.actions.val.length * (B + 1) + qLimbs choice.draw + B + 2) + 4 < Usize.max)
    (hvalid : AdmissibleChoice model probabilities choice) :
    ∃ index, policy_binding.check_policy_choice model probabilities choice =
        ok (.Established index) ∧
      Interval model.actions.val probabilities.val choice.state (absQ choice.draw) index.val := by
  obtain ⟨result, hresult, hspec⟩ := exists_ok_of_spec
    (check_policy_choice_spec model probabilities choice B hdraw hwf hindex hcap)
  cases result with
  | Established index => exact ⟨index, hresult, hspec.2⟩
  | Rejected reason => exact False.elim (hspec hvalid)
  | Refuted kind loc violation => exact False.elim hspec

end SemArb.Realization.PolicyChoice
