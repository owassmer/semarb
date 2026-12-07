import S1.Information
import S1.Planning

namespace S1
variable {X V I : Type}

inductive Expr (I V : Type) where
  | leaf (name : I)
  | gate (children : List (Expr I V)) (applyGate : List V → V)

def Expr.run (env : I → V) : Expr I V → V
  | .leaf i => env i
  | .gate es g => g (es.map (fun e => e.run env))

/-- Lifting each child independently, allowing one admissible value per child. -/
inductive Expr.local (allowed : I → Set V) : Expr I V → V → Prop
  | leaf {i v} : v ∈ allowed i → Expr.local allowed (.leaf i) v
  | gate {es g vals} : List.Forall₂ (Expr.local allowed) es vals →
        Expr.local allowed (.gate es g) (g vals)

/-- Simultaneous realizability is needed at each gate when variables or
constraints couple its children. Stating it here allows variable arity. -/
inductive Expr.compatible (world : Set (I → V)) : Expr I V → Prop
  | leaf (i) : Expr.compatible world (.leaf i)
  | gate (es g) : (∀ e ∈ es, Expr.compatible world e) →
      (∀ vals, List.Forall₂ (fun (e : Expr I V) v => ∃ x ∈ world, e.run x = v) es vals →
        ∃ x ∈ world, es.map (fun e => e.run x) = vals) → Expr.compatible world (.gate es g)

theorem Expr.wholeOfLocal {world : Set (I → V)} (e : Expr I V)
    (ok : e.compatible world) (v : V) :
    e.local (fun i => (fun x : I → V => x i) '' world) v ↔ ∃ x ∈ world, e.run x = v := by
  induction ok generalizing v with
  | leaf i =>
    constructor
    · intro h; cases h with | leaf hv => simpa [Expr.run] using hv
    · intro h; exact .leaf (by simpa [Expr.run] using h)
  | gate es g _ joint ih =>
    constructor
    · intro h
      cases h with
      | gate related =>
        have lift {ls : List (Expr I V)} {vs : List V}
            (sub : ∀ e ∈ ls, e ∈ es) (r : List.Forall₂ (Expr.local
              (fun i => (fun x : I → V => x i) '' world)) ls vs) :
            List.Forall₂ (fun e v => ∃ x ∈ world, e.run x = v) ls vs := by
          induction r with
          | nil => exact .nil
          | @cons a b as bs h t rec =>
            exact .cons ((ih a (sub a (by simp)) b).mp h) (rec (fun e he => sub e (by simp [he])))
        obtain ⟨x,hx,eq⟩ := joint _ (lift (by simp) related)
        exact ⟨x,hx,by simpa only [Expr.run] using congrArg g eq⟩
    · rintro ⟨x,hx,rfl⟩
      rw [Expr.run]
      apply Expr.local.gate
      have build (ls : List (Expr I V)) (sub : ∀ e ∈ ls, e ∈ es) :
          List.Forall₂ (Expr.local (fun i => (fun x : I → V => x i) '' world)) ls
            (ls.map (fun e => e.run x)) := by
        induction ls with
        | nil => exact .nil
        | cons e t rec =>
          exact .cons ((ih e (sub e (by simp)) _).mpr ⟨x,hx,rfl⟩)
            (rec (fun a ha => sub a (by simp [ha])))
      exact build es (by simp)

theorem conditionalAgreement (v : V) (g : Set Bool) (live : g.Nonempty) :
    ((fun b => if b = true then v else v) '' g) = {v} := by
  simp [live]

theorem strictTighteningUnsound {s t : Set X} (tight : t ⊂ s) : ¬s ⊆ t :=
  tight.2

end S1
