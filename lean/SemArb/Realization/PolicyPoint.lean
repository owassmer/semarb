import SemArb.Realization.SparseSemantics

/-! The actual joint-law slicing loop preserves probability and occupation coordinates
at the same offset. Neither quantity is independently selected or reordered. -/

set_option autoImplicit false

namespace SemArb.Realization.PolicyCertificate

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel

def PointActionShape (point : policy_domain.PolicyLawPoint) (offset length : Nat) : Prop :=
  offset + length ≤ point.probability.val.length ∧
  point.probability.val.length = point.occupation.val.length

structure PointActionEvidence (point : policy_domain.PolicyLawPoint) (offset length : Nat)
    (probability occupation : alloc.vec.Vec num.Q) : Prop where
  probability_length : probability.val.length = length
  occupation_length : occupation.val.length = length
  probability_value : ∀ i, i < length →
    probability.val.getD i .Zero = point.probability.val.getD (offset + i) .Zero
  occupation_value : ∀ i, i < length →
    occupation.val.getD i .Zero = point.occupation.val.getD (offset + i) .Zero

private theorem point_action_loop_spec (point : policy_domain.PolicyLawPoint)
    (offset length : Std.Usize) (hshape : PointActionShape point offset.val length.val)
    (hindex : point.probability.val.length < Usize.max) :
    policy_certificate.point_action_loop point.probability point.occupation offset length
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize ⦃ result =>
        PointActionEvidence point offset.val length.val result.1 result.2 ⦄ := by
  unfold policy_certificate.point_action_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec num.Q × alloc.vec.Vec num.Q × Std.Usize =>
      length.val - st.2.2.val)
    (inv := fun st : alloc.vec.Vec num.Q × alloc.vec.Vec num.Q × Std.Usize =>
      st.2.2.val ≤ length.val ∧ PointActionEvidence point offset.val st.2.2.val st.1 st.2.1)
  · rintro ⟨probability, occupation, index⟩ ⟨hile, hevidence⟩
    dsimp only at *
    unfold policy_certificate.point_action_loop.body
    by_cases hlt : index < length
    · rw [ite_eq_left hlt]
      have hi : index.val < length.val := hlt
      have hp : offset.val + index.val < point.probability.val.length := by
        have := hshape.1
        omega
      have hm : offset.val + index.val < point.occupation.val.length := by
        rw [← hshape.2]
        exact hp
      apply WP.spec_bind (Usize.add_spec (x := offset) (y := index) (by omega))
      intro sourceIndex hs
      have hsv : sourceIndex.val = offset.val + index.val := hs
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec point.probability sourceIndex (by
        change sourceIndex.val < point.probability.val.length
        omega))]
      simp only [ok_bind, q_clone_eq]
      apply WP.spec_bind (alloc.vec.Vec.push_spec probability
        (point.probability.val[sourceIndex.val]'(by omega)) (by
          have := hevidence.probability_length
          have := hshape.1
          omega))
      intro probability' hp'
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec point.occupation sourceIndex (by
        change sourceIndex.val < point.occupation.val.length
        omega))]
      simp only [ok_bind]
      apply WP.spec_bind (alloc.vec.Vec.push_spec occupation
        (point.occupation.val[sourceIndex.val]'(by omega)) (by
          have := hevidence.occupation_length
          have := hshape.1
          omega))
      intro occupation' hm'
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by
        have := hshape.1
        simp
        omega))
      intro next hn
      have hnv : next.val = index.val + 1 := by simpa using hn
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      refine ⟨by simp [hp', hevidence.probability_length, hnv],
        by simp [hm', hevidence.occupation_length, hnv], ?_, ?_⟩
      · intro i hi'
        rw [hp']
        by_cases hprior : i < index.val
        · rw [List.getD_append _ _ _ _ (by rw [hevidence.probability_length]; exact hprior)]
          exact hevidence.probability_value i hprior
        · have heq : i = index.val := by omega
          subst i
          rw [List.getD_append_right _ _ _ _ (by rw [hevidence.probability_length]),
            hevidence.probability_length]
          simp only [Nat.sub_self, List.getD_cons_zero]
          rw [List.getD_eq_getElem _ _ hp]
          congr 1
      · intro i hi'
        rw [hm']
        by_cases hprior : i < index.val
        · rw [List.getD_append _ _ _ _ (by rw [hevidence.occupation_length]; exact hprior)]
          exact hevidence.occupation_value i hprior
        · have heq : i = index.val := by omega
          subst i
          rw [List.getD_append_right _ _ _ _ (by rw [hevidence.occupation_length]),
            hevidence.occupation_length]
          simp only [Nat.sub_self, List.getD_cons_zero]
          rw [List.getD_eq_getElem _ _ hm]
          congr 1
    · rw [ite_eq_right hlt, spec_ok]
      have heq : index.val = length.val := by
        have hge : ¬ index.val < length.val := hlt
        omega
      simpa [heq] using hevidence
  · refine ⟨by simp, ?_⟩
    exact ⟨by simp, by simp, by simp, by simp⟩

/-- The Option result exactly reports dimensional validity. A successful result copies both
projections from the same positions in the same region member. -/
theorem point_action_spec (point : policy_domain.PolicyLawPoint) (offset length : Std.Usize)
    (hindex : point.probability.val.length < Usize.max) :
    policy_certificate.point_action point offset length ⦃ result =>
      match result with
      | .None => ¬ PointActionShape point offset.val length.val
      | .Some pair => PointActionShape point offset.val length.val ∧
          PointActionEvidence point offset.val length.val pair.1 pair.2 ⦄ := by
  unfold policy_certificate.point_action
  by_cases hoffset : offset > alloc.vec.Vec.len point.probability
  · rw [ite_eq_left hoffset, spec_ok]
    intro hshape
    have hoffsetv : point.probability.val.length < offset.val := by
      simpa [alloc.vec.Vec.len] using hoffset
    have := hshape.1
    omega
  · rw [ite_eq_right hoffset]
    have hoffsetv : offset.val ≤ point.probability.val.length := by
      have hnot : ¬ (alloc.vec.Vec.len point.probability).val < offset.val := hoffset
      simpa [alloc.vec.Vec.len] using Nat.le_of_not_gt hnot
    apply WP.spec_bind (Usize.sub_spec (x := alloc.vec.Vec.len point.probability) (y := offset)
      (by simpa [alloc.vec.Vec.len] using hoffsetv))
    intro available havailable
    have hav : available.val = point.probability.val.length - offset.val := by
      simpa [alloc.vec.Vec.len] using havailable.1
    by_cases hlength : length > available
    · rw [ite_eq_left hlength, spec_ok]
      intro hshape
      have := hshape.1
      have hlengthv : available.val < length.val := hlength
      omega
    · rw [ite_eq_right hlength]
      by_cases hequal : alloc.vec.Vec.len point.probability = alloc.vec.Vec.len point.occupation
      · simp only [hequal, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hshape : PointActionShape point offset.val length.val := by
          constructor
          · have hlengthv : length.val ≤ available.val := Nat.le_of_not_gt hlength
            omega
          · simpa [alloc.vec.Vec.len] using congrArg UScalar.val hequal
        apply WP.spec_bind (point_action_loop_spec point offset length hshape hindex)
        rintro ⟨probability, occupation⟩ hpair
        simp only [Aeneas.Std.uncurry, spec_ok]
        exact And.intro hshape hpair
      · have hbool : (alloc.vec.Vec.len point.probability != alloc.vec.Vec.len point.occupation) = true := by
          simp [hequal]
        rw [ite_eq_left hbool, spec_ok]
        intro hshape
        apply hequal
        apply UScalar.eq_of_val_eq
        simpa [alloc.vec.Vec.len] using hshape.2

theorem copied_coordinates_wf (source values : alloc.vec.Vec num.Q) (offset length B : Nat)
    (hshape : offset + length ≤ source.val.length) (hlen : values.val.length = length)
    (hcopy : ∀ i, i < length → values.val.getD i .Zero = source.val.getD (offset + i) .Zero)
    (hwf : SliceWF (alloc.vec.Vec.deref source) B) :
    SliceWF (alloc.vec.Vec.deref values) B := by
  intro value hvalue
  have hmem : value ∈ values.val := by simpa [alloc.vec.Vec.deref] using hvalue
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
  subst value
  have hs : offset + i < source.val.length := by omega
  have heq := hcopy i (by omega)
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hs] at heq
  rw [heq]
  exact hwf _ (by simp [alloc.vec.Vec.deref])

end SemArb.Realization.PolicyCertificate
