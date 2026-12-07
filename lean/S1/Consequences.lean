import Mathlib.Data.Real.Basic
import S1.Information
import S1.Gluing

namespace S1
variable {X I Y : Type*}

theorem removals (e : X → I → Y → Prop) (old new : Set I) (x : X) (y : Y) :
    (imageRel e old x y ∧ ¬ imageRel e new x y) ↔
    (imageRel e (old \ new) x y ∧ ¬ imageRel e new x y) :=
  additions e new old x y

theorem regionalAnswer (r f : Set X) (q : X → Y) (condition : I → Set X)
    (answer : I → Y) (cover : ∀ x ∈ f, ∃ i, x ∈ condition i)
    (sound : ∀ i x, x ∈ r → x ∈ f → x ∈ condition i → q x = answer i) :
    answers r f q = {y | ∃ i, (r ∩ f ∩ condition i).Nonempty ∧ y = answer i} := by
  ext y; constructor
  · rintro ⟨x,⟨hr,hf⟩,rfl⟩
    obtain ⟨i,hi⟩ := cover x hf
    exact ⟨i,⟨x,⟨hr,hf⟩,hi⟩,sound i x hr hf hi⟩
  · rintro ⟨i,⟨x,⟨hr,hf⟩,hi⟩,rfl⟩
    exact ⟨x,⟨hr,hf⟩,sound i x hr hf hi⟩

theorem coarsestRetention (step : X → I → X) (qs : Set (X → Y)) (ret : X → X → Prop)
    (observes : ∀ x z, ret x z → ∀ q ∈ qs, q x = q z)
    (stable : ∀ x z, ret x z → ∀ i, ret (step x i) (step z i)) :
    ∀ x z, ret x z → equivalent step qs x z := by
  intro x z h us; induction us generalizing x z with
  | nil => exact observes x z h
  | cons i rest ih => exact ih _ _ (stable _ _ h i)

theorem dependencyFixedPoint (dep : X → X → Prop) (root : Set X) (x : X) :
    Closure dep root x ↔ x ∈ root ∨ ∃ fromNode, Closure dep root fromNode ∧ dep fromNode x := by
  constructor
  · intro h; cases h with
    | seed h => exact Or.inl h
    | edge path last => exact Or.inr ⟨_,path,last⟩
  · rintro (h | ⟨_,path,last⟩)
    · exact .seed h
    · exact .edge path last

/-- Explicit semantic locality assumption on a demand. All selected and full
source valuations must agree on the complete dependency closure. -/
theorem selectionExact {V : Type*} (dep : X → X → Prop) (roots : Set X)
    (needs : Set X) (complete : needs ⊆ {x | Closure dep roots x})
    (q : (X → V) → Y) (locality : ∀ a b, (∀ x ∈ needs, a x = b x) → q a = q b)
    (full selected : X → V) (kept : ∀ x, Closure dep roots x → full x = selected x) :
    q full = q selected :=
  locality _ _ (fun x hx => kept x (complete hx))

/-- Every feasible completion retains the strict interval separation if tight
lower and upper endpoints of the refined problem are attained. -/
theorem stableIntervals {O : Type*} (K : Set (O → ℝ))
    (lo hi lo' hi' : O → ℝ) (bounds : ∀ p ∈ K, ∀ o, lo o ≤ p o ∧ p o ≤ hi o)
    (sharpLo : ∀ o, ∃ p ∈ K, p o = lo' o) (sharpHi : ∀ o, ∃ p ∈ K, p o = hi' o)
    (w : O) (gap : ∀ o, o ≠ w → hi o < lo w) :
    ∀ o, o ≠ w → hi' o < lo' w := by
  intro o ho
  obtain ⟨p,hp,ep⟩ := sharpHi o
  obtain ⟨v,hv,ev⟩ := sharpLo w
  rw [← ep, ← ev]
  exact lt_of_le_of_lt (bounds p hp o).2 (lt_of_lt_of_le (gap o ho) (bounds v hv w).1)

end S1
