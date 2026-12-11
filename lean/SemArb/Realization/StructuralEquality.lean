import Exact.Funs

/-! Structural equality of the extracted immutable economic records.

These lemmas concern the actual derived Rust equality implementations. They let identity
checks establish that one term identifier denotes one expression and one occurrence
identifier denotes one input vector, without assuming that consistency in the model.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace SemArb.Realization.StructuralEquality

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact

private theorem list_pair_eq_spec {α : Type} (test : α → α → Result Bool)
    (htest : ∀ a b, test a b ⦃ equal => equal = true ↔ a = b ⦄)
    (a b : List α) (hlen : a.length = b.length) :
    List.allM (fun pair : α × α => test pair.1 pair.2) (List.zip a b)
      ⦃ equal => equal = true ↔ a = b ⦄ := by
  induction a generalizing b with
  | nil =>
    have hb : b = [] := by simpa using hlen.symm
    subst b
    simp [pure, spec_ok]
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have ht : xs.length = ys.length := by simpa using hlen
      simp only [List.zip_cons_cons, List.allM]
      apply WP.spec_bind (htest x y)
      intro equal hequal
      cases equal with
      | true =>
        have hxy : x = y := hequal.mp rfl
        subst y
        exact spec_mono (ih ys ht) (by intro r hr; simpa using hr)
      | false =>
        have hxy : x ≠ y := fun h => Bool.noConfusion (hequal.mpr h)
        simp [pure, spec_ok, hxy]

theorem vec_eq_spec {α : Type} (inst : core.cmp.PartialEq α α)
    (hinst : ∀ a b, inst.eq a b ⦃ equal => equal = true ↔ a = b ⦄)
    (a b : alloc.vec.Vec α) :
    alloc.vec.partial_eq.PartialEqVec.eq inst a b
      ⦃ equal => equal = true ↔ a = b ⦄ := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  by_cases hlen : a.length = b.length
  · rw [ite_eq_left hlen]
    exact spec_mono (list_pair_eq_spec inst.eq hinst a.val b.val hlen)
      (by intro r hr; simpa [alloc.vec.Vec.eq_iff] using hr)
  · rw [ite_eq_right hlen, spec_ok]
    have hne : a ≠ b := fun h => hlen (congrArg alloc.vec.Vec.length h)
    simp [hne]

theorem limbs_eq_spec (a b : num.Limbs) :
    num.Limbs.Insts.CoreCmpPartialEqLimbs.eq a b
      ⦃ equal => equal = true ↔ a = b ⦄ := by
  unfold num.Limbs.Insts.CoreCmpPartialEqLimbs.eq
  apply spec_mono (vec_eq_spec core.cmp.PartialEqU64
    (by intro x y; simp [core.cmp.impls.PartialEqU64.eq, spec_ok])
    a.words b.words)
  intro r hr
  cases a; cases b
  simpa using hr

theorem mag_eq_spec (a b : num.Mag) :
    num.Mag.Insts.CoreCmpPartialEqMag.eq a b
      ⦃ equal => equal = true ↔ a = b ⦄ := by
  cases a <;> cases b <;>
    simp only [num.Mag.Insts.CoreCmpPartialEqMag.eq, num.Mag.read_discriminant,
      ↓reduceIte]
  · simp [core.cmp.impls.PartialEqU64.eq, lift, spec_ok]
  · simp [spec_ok]
  · simp [spec_ok]
  · exact spec_mono (limbs_eq_spec _ _) (by intro r hr; simpa using hr)

theorem posmag_eq_spec (a b : num.PosMag) :
    num.PosMag.Insts.CoreCmpPartialEqPosMag.eq a b
      ⦃ equal => equal = true ↔ a = b ⦄ := by
  unfold num.PosMag.Insts.CoreCmpPartialEqPosMag.eq
  apply spec_mono (mag_eq_spec a.mag b.mag)
  intro r hr
  cases a; cases b
  simpa using hr

theorem posq_eq_spec (a b : num.PosQ) :
    num.PosQ.Insts.CoreCmpPartialEqPosQ.eq a b
      ⦃ equal => equal = true ↔ a = b ⦄ := by
  unfold num.PosQ.Insts.CoreCmpPartialEqPosQ.eq
  apply WP.spec_bind (posmag_eq_spec a.numer b.numer)
  intro equal hequal
  cases equal with
  | false =>
    have hne : a ≠ b := fun h => Bool.noConfusion (hequal.mpr (congrArg num.PosQ.numer h))
    simp [spec_ok, hne]
  | true =>
    apply spec_mono (posmag_eq_spec a.denom b.denom)
    intro r hr
    have hn := hequal.mp rfl
    cases a; cases b
    simp_all

theorem sign_eq_spec (a b : num.Sign) :
    num.Sign.Insts.CoreCmpPartialEqSign.eq a b
      ⦃ equal => equal = true ↔ a = b ⦄ := by
  cases a <;> cases b <;>
    simp [num.Sign.Insts.CoreCmpPartialEqSign.eq, num.Sign.read_discriminant, spec_ok]

theorem q_eq_spec (a b : num.Q) :
    num.Q.Insts.CoreCmpPartialEqQ.eq a b
      ⦃ equal => equal = true ↔ a = b ⦄ := by
  cases a with
  | Zero => cases b <;>
      simp [num.Q.Insts.CoreCmpPartialEqQ.eq, num.Q.read_discriminant, spec_ok]
  | Of sa qa =>
    cases b with
    | Zero => simp [num.Q.Insts.CoreCmpPartialEqQ.eq, num.Q.read_discriminant, spec_ok]
    | Of sb qb =>
      simp only [num.Q.Insts.CoreCmpPartialEqQ.eq, num.Q.read_discriminant,
        ↓reduceIte]
      apply WP.spec_bind (sign_eq_spec sa sb)
      intro equal hequal
      cases equal with
      | false =>
        have hne : sa ≠ sb := fun h => Bool.noConfusion (hequal.mpr h)
        simp [spec_ok, hne]
      | true =>
        have hs := hequal.mp rfl
        subst sb
        exact spec_mono (posq_eq_spec qa qb) (by intro r hr; simpa using hr)

theorem q_vec_eq_spec (a b : alloc.vec.Vec num.Q) :
    alloc.vec.partial_eq.PartialEqVec.eq num.Q.Insts.CoreCmpPartialEqQ a b
      ⦃ equal => equal = true ↔ a = b ⦄ :=
  vec_eq_spec _ q_eq_spec a b

theorem rounding_eq_spec (a b : amount.Rounding) :
    amount.Rounding.Insts.CoreCmpPartialEqRounding.eq a b
      ⦃ equal => equal = true ↔ a = b ⦄ := by
  cases a <;> cases b <;>
    simp [amount.Rounding.Insts.CoreCmpPartialEqRounding.eq, amount.Rounding.read_discriminant, spec_ok]

private theorem and_eq_spec {p q : Prop} {first second : Result Bool}
    (hp : first ⦃ equal => equal = true ↔ p ⦄)
    (hq : second ⦃ equal => equal = true ↔ q ⦄) :
    (do let equal ← first; if equal then second else ok false)
      ⦃ equal => equal = true ↔ p ∧ q ⦄ := by
  apply WP.spec_bind hp
  intro equal hequal
  cases equal with
  | true =>
    have hp' := hequal.mp rfl
    exact spec_mono hq (by intro r hr; simpa [hp'] using hr)
  | false =>
    have hp' : ¬p := fun h => Bool.noConfusion (hequal.mpr h)
    simp [spec_ok, hp']

theorem scalar_expr_eq_spec (a b : amount.ScalarExpr Std.Usize) :
    amount.ScalarExpr.Insts.CoreCmpPartialEqScalarExpr.eq core.cmp.PartialEqUsize a b
      ⦃ equal => equal = true ↔ a = b ⦄ := by
  induction a generalizing b <;> cases b <;>
    rw [amount.ScalarExpr.Insts.CoreCmpPartialEqScalarExpr.eq] <;>
    simp only [amount.ScalarExpr.read_discriminant, ↓reduceIte] <;>
    simp [spec_ok]
  · exact spec_mono (q_eq_spec _ _) (by intro r hr; simpa using hr)
  · rename_i a₁ a₂ ha₁ ha₂ b₁ b₂
    exact spec_mono (and_eq_spec (ha₁ b₁) (ha₂ b₂)) (by intro r hr; simpa using hr)
  · rename_i a₁ a₂ ha₁ ha₂ b₁ b₂
    exact spec_mono (and_eq_spec (ha₁ b₁) (ha₂ b₂)) (by intro r hr; simpa using hr)
  · rename_i a ha b
    exact spec_mono (ha b) (by intro r hr; simpa using hr)
  · rename_i a₁ a₂ a₃ ha₁ ha₂ ha₃ b₁ b₂ b₃
    exact spec_mono (and_eq_spec (ha₁ b₁) (and_eq_spec (ha₂ b₂) (ha₃ b₃)))
      (by intro r hr; simpa [and_assoc] using hr)
  · rename_i a₁ a₂ ha₁ ha₂ b₁ b₂
    exact spec_mono (and_eq_spec (ha₁ b₁) (ha₂ b₂)) (by intro r hr; simpa using hr)
  · rename_i a₁ a₂ ha₁ ha₂ b₁ b₂
    exact spec_mono (and_eq_spec (ha₁ b₁) (ha₂ b₂)) (by intro r hr; simpa using hr)
  · rename_i a₁ a₂ a₃ a₄ ha₁ ha₂ ha₃ ha₄ b₁ b₂ b₃ b₄
    exact spec_mono
      (and_eq_spec (ha₁ b₁) (and_eq_spec (ha₂ b₂) (and_eq_spec (ha₃ b₃) (ha₄ b₄))))
      (by intro r hr; simpa [and_assoc] using hr)
  · rename_i mode quantum child hc otherMode otherQuantum otherChild
    exact spec_mono
      (and_eq_spec (rounding_eq_spec mode otherMode)
        (and_eq_spec (posq_eq_spec quantum otherQuantum) (hc otherChild)))
      (by intro r hr; simpa [and_assoc] using hr)

theorem input_scaling_eq_spec (a b : policy_certificate.InputScaling) :
    policy_certificate.InputScaling.Insts.CoreCmpPartialEqInputScaling.eq a b
      ⦃ equal => equal = true ↔ a = b ⦄ := by
  cases a <;> cases b <;>
    simp [policy_certificate.InputScaling.Insts.CoreCmpPartialEqInputScaling.eq,
      policy_certificate.InputScaling.read_discriminant, spec_ok]

theorem input_scaling_vec_eq_spec (a b : alloc.vec.Vec policy_certificate.InputScaling) :
    alloc.vec.partial_eq.PartialEqVec.eq
      policy_certificate.InputScaling.Insts.CoreCmpPartialEqInputScaling a b
      ⦃ equal => equal = true ↔ a = b ⦄ :=
  vec_eq_spec _ input_scaling_eq_spec a b

end SemArb.Realization.StructuralEquality
