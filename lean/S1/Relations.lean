import Mathlib.Tactic.Tauto
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Disjoint

namespace S1
variable {X Y B I Z : Type*}

/-- Answers are images of admissible worlds. A partial evaluator can use Option Y
as its codomain, keeping undefinedness visible to callers. -/
def answers (rules facts : Set X) (q : X → Y) : Set Y := q '' (rules ∩ facts)

theorem refinement (rules facts evidence : Set X) (q : X → Y) :
    answers rules (facts ∩ evidence) q ⊆ answers rules facts q := by
  rintro y ⟨x, ⟨hr, hf, _⟩, rfl⟩
  exact ⟨x, ⟨hr, hf⟩, rfl⟩

theorem emptyImage (rules facts : Set X) (q : X → Y)
    (h : Disjoint rules facts) : answers rules facts q = ∅ := by
  simp [answers, Set.disjoint_iff_inter_eq_empty.mp h]

theorem noReversal (r f h : Set X) (q : X → Y) (v : Y)
    (old : answers r f q = {v}) (consistent : (r ∩ (f ∩ h)).Nonempty) :
    answers r (f ∩ h) q = {v} := by
  obtain ⟨x, hx⟩ := consistent
  have sub := refinement r f h q
  rw [old] at sub
  have mem : q x ∈ answers r (f ∩ h) q := ⟨x, hx, rfl⟩
  have eq : q x = v := sub mem
  exact Set.Subset.antisymm sub (Set.singleton_subset_iff.mpr (eq ▸ mem))

def project (r : I → B → Prop) (b : B) := ∃ i, r i b

theorem scopeReuse (r : I → B → Prop) (ctx : B → Z → Prop) (b : B) (z : Z) :
    (∃ i, r i b ∧ ctx b z) ↔ project r b ∧ ctx b z := by
  unfold project
  constructor
  · rintro ⟨i, hi, hc⟩; exact ⟨⟨i, hi⟩, hc⟩
  · rintro ⟨⟨i, hi⟩, hc⟩; exact ⟨i, hi, hc⟩

theorem interchangeable (a b : Set B) :
    (∀ ctx : Set B, (a ∩ ctx).Nonempty ↔ (b ∩ ctx).Nonempty) ↔ a = b := by
  constructor
  · intro h; ext x; simpa only [Set.inter_singleton_nonempty] using h {x}
  · rintro rfl _; rfl

def imageRel (e : X → B → Y → Prop) (s : Set B) (x : X) (y : Y) :=
  ∃ b ∈ s, e x b y

def changed (a b : X → Y → Prop) (x : X) := ∃ y, ¬ (a x y ↔ b x y)

theorem preservation (a b : X → Y → Prop) (region : Set X) :
    (¬ ∃ x ∈ region, changed a b x) ↔ ∀ x ∈ region, ∀ y, a x y ↔ b x y := by
  classical
  simp [changed]

theorem additions (e : X → B → Y → Prop) (old new : Set B) (x : X) (y : Y) :
    (imageRel e new x y ∧ ¬ imageRel e old x y) ↔
    (imageRel e (new \ old) x y ∧ ¬ imageRel e old x y) := by
  constructor
  · rintro ⟨⟨b, hn, he⟩, h⟩
    exact ⟨⟨b, ⟨hn, fun ho => h ⟨b, ho, he⟩⟩, he⟩, h⟩
  · rintro ⟨⟨b, ⟨hn, _⟩, he⟩, h⟩; exact ⟨⟨b, hn, he⟩, h⟩

/-- Fold the pointwise XOR before projecting out the output. -/
def edgeParity (first : Bool) : List Bool → Bool
  | [] => false
  | next :: rest => xor (xor first next) (edgeParity next rest)

theorem telescopes (first : Bool) (rest : List Bool) :
    edgeParity first rest = xor first (rest.getLastD first) := by
  induction rest generalizing first with
  | nil => cases first <;> rfl
  | cons b bs ih =>
    rw [edgeParity, ih]
    rw [List.getLastD_cons]
    generalize bs.getLastD b = z
    cases first <;> cases b <;> cases z <;> rfl

theorem disagreeFunctions (a b : X → Y) (x : X) :
    changed (fun t y => y = a t) (fun t y => y = b t) x ↔ a x ≠ b x := by
  constructor
  · rintro ⟨y, h⟩ eq; apply h; change (y = a x ↔ y = b x); rw [eq]
  · intro h; exact ⟨a x, fun same => h (same.mp rfl)⟩

theorem differentWitnesses :
    (∃ a b : Bool, a ≠ b) ∧ ¬ changed (fun (_ _ : Bool) => True) (fun _ _ => True) true := by
  exact ⟨⟨true, false, by decide⟩, fun ⟨_, h⟩ => h Iff.rfl⟩

def after (step : X → I → X) (x : X) (updates : List I) := updates.foldl step x

def equivalent (step : X → I → X) (questions : Set (X → Y)) (x z : X) :=
  ∀ us : List I, ∀ q ∈ questions, q (after step x us) = q (after step z us)

theorem updateCongruence (step : X → I → X) (qs : Set (X → Y)) {x z : X}
    (h : equivalent step qs x z) (u : I) : equivalent step qs (step x u) (step z u) :=
  fun us => h (u :: us)

theorem addQuestion (step : X → I → X) (qs : Set (X → Y)) (q : X → Y) (x z : X) :
    equivalent step (insert q qs) x z ↔
      equivalent step qs x z ∧ ∀ us : List I, q (after step x us) = q (after step z us) := by
  constructor
  · intro h; exact ⟨fun us f hf => h us f (Set.mem_insert_of_mem _ hf),
      fun us => h us q (Set.mem_insert ..)⟩
  · rintro ⟨h, hq⟩ us f (rfl | hf)
    · exact hq us
    · exact h us f hf

/-- Kernel equality for the new question today does not imply equality after updates. -/
theorem currentKernelInsufficient :
    let step := fun (p : Bool × Bool) (_ : Unit) => (p.2, p.1)
    let q := Prod.fst (β := Bool) (α := Bool)
    q (false,false) = q (false,true) ∧
      ¬ equivalent step {q} (false,false) (false,true) := by
  exact ⟨rfl, fun h => Bool.noConfusion (h [()] _ (Set.mem_singleton _))⟩

inductive Closure (dep : X → X → Prop) (root : Set X) : X → Prop
  | seed {x} : x ∈ root → Closure dep root x
  | edge {x y} : Closure dep root x → dep x y → Closure dep root y

theorem closureLeast (dep : X → X → Prop) (roots target : Set X)
    (hroot : roots ⊆ target) (closed : ∀ x ∈ target, ∀ y, dep x y → y ∈ target) :
    ∀ x, Closure dep roots x → x ∈ target := by
  intro x hx
  induction hx with
  | seed h => exact hroot h
  | edge _ e ih => exact closed _ ih _ e

end S1
