import S1.Credal

namespace S1
open Finset
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {A B Z I : Type*}

/-- Marginal mass on a fiber of a finite boundary map. -/
def push [Fintype A] [DecidableEq B] (key : A → B) (p : A → 𝕜) (b : B) :=
  ∑ a, if key a = b then p a else 0

theorem zeroSlice [Fintype I] (v : I → 𝕜) (hv : ∀ i, 0 ≤ v i)
    (h : ∑ i, v i = 0) (i : I) : v i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hv j)).mp h i (Finset.mem_univ _)

/-- Attaching a bag introduces fresh private coordinates Z and reads its
separator through key. All previously accumulated coordinates stay in A. -/
theorem extendBag [Fintype A] [Fintype Z] [DecidableEq B]
    (key : A → B) (p : A → 𝕜) (q : B → Z → 𝕜)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ b z, 0 ≤ q b z)
    (agree : ∀ b, ∑ z, q b z = push key p b) :
    ∃ joint : A × Z → 𝕜, (∀ s, 0 ≤ joint s) ∧
      (∀ a, ∑ z, joint (a,z) = p a) ∧
      (∀ b z, push key (fun a => joint (a,z)) b = q b z) := by
  let m := push key p
  have nonneg b : 0 ≤ m b := by
    apply Finset.sum_nonneg
    intro i _; split <;> simp_all
  have zeroP a (h : m (key a) = 0) : p a = 0 := by
    have hz := zeroSlice (fun i => if key i = key a then p i else 0)
      (fun i => by split <;> simp_all) h a
    simpa using hz
  refine ⟨fun s => p s.1 * q (key s.1) s.2 / m (key s.1),
    fun s => glueNonnegative _ _ _ (hp _) (hq ..) (nonneg _), ?_, ?_⟩
  · intro a
    simp only
    rw [← Finset.sum_div, ← Finset.mul_sum, agree]
    change p a * m (key a) / m (key a) = p a
    by_cases h : m (key a) = 0
    · simp [h, zeroP a h]
    · field_simp
  · intro b z
    unfold push
    have rearrange (a : A) :
        (if key a = b then p a * q (key a) z / m (key a) else 0) =
        (if key a = b then p a else 0) * q b z / m b := by
      by_cases h : key a = b <;> simp [h]
    simp_rw [rearrange]
    rw [← Finset.sum_div, ← Finset.sum_mul]
    change m b * q b z / m b = q b z
    by_cases h : m b = 0
    · have hz := zeroSlice (q b) (hq b) ((agree b).trans h) z
      simp [h,hz]
    · field_simp

/-- A constructive running-intersection decomposition. At each attachment the
separator marginal follows from earlier bag constraints; Z consists of fresh
variables. Predicates can enforce forbidden states and specified marginals. -/
inductive BagConstraints : (A : Type) → ((A → 𝕜) → Prop) → Type 1
  | root (A : Type) (bag : A → 𝕜) (nonneg : ∀ a, 0 ≤ bag a) :
      BagConstraints A (fun p => p = bag)
  | attach {A B Z : Type} [Fintype A] [Fintype Z] [DecidableEq B]
      {previous : (A → 𝕜) → Prop} (tree : BagConstraints A previous)
      (key : A → B) (bag : B → Z → 𝕜) (nonneg : ∀ b z, 0 ≤ bag b z)
      (agree : ∀ p, previous p → ∀ b, ∑ z, bag b z = push key p b) :
      BagConstraints (A × Z) (fun joint =>
        previous (fun a => ∑ z, joint (a,z)) ∧
        ∀ b z, push key (fun a => joint (a,z)) b = bag b z)

theorem treeRealization {A : Type} {P : (A → 𝕜) → Prop} (tree : BagConstraints A P) :
    ∃ joint, (∀ a, 0 ≤ joint a) ∧ P joint := by
  induction tree with
  | root _ bag h => exact ⟨bag,h,rfl⟩
  | attach _ key bag hn agree ih =>
    obtain ⟨prev,hp,ok⟩ := ih
    obtain ⟨joint,hj,old,new⟩ := extendBag key prev bag hp hn (agree prev ok)
    exact ⟨joint,hj, (funext old).symm ▸ ok,new⟩

theorem scopeDistribution [Fintype I] [Fintype Z] (inside : Set (I → B → 𝕜))
    (outside : B → Z → 𝕜) (externalNonnegative : ∀ b z, 0 ≤ outside b z)
    (internalNonnegative : ∀ p ∈ inside, ∀ i b, 0 ≤ p i b) :
    (∃ j : I → B → Z → 𝕜, (fun i b => ∑ z, j i b z) ∈ inside ∧
        (∀ b z, ∑ i, j i b z = outside b z) ∧ ∀ i b z, 0 ≤ j i b z) ↔
    ∃ p ∈ inside, ∀ b, ∑ i, p i b = ∑ z, outside b z := by
  constructor
  · rintro ⟨j,hi,ho,_⟩
    refine ⟨_,hi,fun b => ?_⟩
    rw [Finset.sum_comm]; simp_rw [ho]
  · rintro ⟨p,hi,agree⟩
    let m := fun b => ∑ z, outside b z
    have zl i b (h : m b = 0) :=
      zeroSlice (fun j => p j b) (fun j => internalNonnegative p hi j b) ((agree b).trans h) i
    have zr b z (h : m b = 0) := zeroSlice (outside b) (externalNonnegative b) h z
    refine ⟨glue p outside m, ?_, glueRight p outside m agree zr, ?_⟩
    · have eq : (fun i b => ∑ z, glue p outside m i b z) = p :=
        funext fun i => funext fun b => glueLeft p outside m (fun _ => rfl) zl i b
      rwa [eq]
    · intro i b z
      exact glueNonnegative _ _ _ (internalNonnegative p hi i b)
        (externalNonnegative b z) (Finset.sum_nonneg fun j _ => externalNonnegative b j)

end S1
