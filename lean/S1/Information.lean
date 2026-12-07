import S1.Relations

namespace S1
inductive Info (V : Type) where
  | absent | value (v : V) | clash
  deriving DecidableEq, Repr

namespace Info
variable {V : Type}
def override : Info V → Info V → Info V
  | absent, base => base
  | e, _ => e

def normative : Info V → Info V → Info V
  | absent, b => b
  | a, absent => a
  | _, _ => clash

def corroborate [DecidableEq V] : Info V → Info V → Info V
  | absent, b => b
  | a, absent => a
  | value a, value b => if a = b then value a else clash
  | _, _ => clash

theorem corroborateIdem [DecidableEq V] (a : Info V) : corroborate a a = a := by
  cases a <;> simp [corroborate]
theorem simultaneousClash (a : V) : normative (value a) (value a) = clash := rfl

/-- Missing knowledge about a guard is modeled by quantifying over its Boolean
worlds. Absence of an exception in one concrete world has a different type. -/
theorem unknownGuard (base exc : V) (v : V) :
    (∃ guard : Bool, override (if guard then value exc else absent) (value base) = value v)
      ↔ v = base ∨ v = exc := by
  constructor
  · rintro ⟨b, h⟩; cases b <;> simp_all [override]
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

def withConflict (b : Bool) : Info Bool := if b then clash else value false
theorem conflictImage (v : Info Bool) :
    (∃ b, withConflict b = v) ↔ v = value false ∨ v = clash := by
  constructor
  · rintro ⟨b, rfl⟩; cases b <;> simp [withConflict]
  · rintro (rfl | rfl)
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
/-- Independent specification by counting the active exceptions. -/
def defaultSpec (exceptions : List (Info V)) (base : Info V) : Info V :=
  match exceptions.filter (fun e => match e with | absent => false | _ => true) with
  | [] => base
  | [e] => e
  | _ => clash

theorem defaultFactorization (exceptions : List (Info V)) (base : Info V) :
    override (exceptions.foldr normative absent) base = defaultSpec exceptions base := by
  let active := fun e : Info V => match e with | absent => false | _ => true
  have folded (es : List (Info V)) : es.foldr normative absent =
      (match es.filter active with | [] => absent | [e] => e | _ => clash) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [List.foldr_cons,ih,List.filter_cons]
      generalize h : List.filter active es = l
      have valid : ∀ x ∈ l, active x = true := by
        intro x hx; rw [← h] at hx; exact (List.mem_filter.mp hx).2
      cases e <;> cases l with
      | nil => rfl
      | cons a more =>
        have ha := valid a (by simp)
        cases a <;> cases more <;> simp_all [active,normative]
  rw [folded]; unfold defaultSpec
  generalize h : exceptions.filter active = l
  cases l with
  | nil => rfl
  | cons a more =>
    have ha : active a = true := (List.mem_filter.mp (show a ∈ exceptions.filter active by rw [h]; simp)).2
    cases a <;> cases more <;> simp_all [active,override]

end Info

variable {X V W Y : Type*}
def lift₂ (g : V → W → Y) (a : Set V) (b : Set W) : Set Y :=
  {y | ∃ v ∈ a, ∃ w ∈ b, g v w = y}

theorem liftExact (r : Set X) (a : X → V) (b : X → W) (g : V → W → Y)
    (combine : ∀ v ∈ a '' r, ∀ w ∈ b '' r, ∃ x ∈ r, a x = v ∧ b x = w) :
    (fun x => g (a x) (b x)) '' r = lift₂ g (a '' r) (b '' r) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨a x, ⟨x,hx,rfl⟩, b x, ⟨x,hx,rfl⟩, rfl⟩
  · rintro ⟨v,hv,w,hw,rfl⟩
    obtain ⟨x,hx,rfl,rfl⟩ := combine v hv w hw
    exact ⟨x,hx,rfl⟩

theorem completionCriterion (possible : Set X) (nonempty : possible.Nonempty) (q : X → Y) :
    (∀ x ∈ possible, ∀ z ∈ possible, q x = q z) ↔
      ∃ y, q '' possible = {y} := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := nonempty
    refine ⟨q x, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨x,hx,rfl⟩)⟩
    rintro _ ⟨z,hz,rfl⟩
    exact h z hz x hx
  · rintro ⟨y,eq⟩ x hx z hz
    have atY (t : X) (ht : t ∈ possible) : q t = y :=
      Set.mem_singleton_iff.mp (eq ▸ Set.mem_image_of_mem q ht)
    exact (atY x hx).trans (atY z hz).symm

end S1
