import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import S1.Relations

/-!
# Closed-World V₅ McCarthy Congruence & Open-World Two-Update Epistemic Separation

Formalizes the derived MECE outcome partition for a truth-valued System One leaf:
1. Exact 5-state Myhill–Nerode congruence `V₅ = {T, F, O, V, K}` over all 2³ = 8 subsets
   of `Val3 = {T, F, ⊥}` under McCarthy sequential partiality `(¬_M, ∧_M, ∨_M, if_M)`
   and root observability (`yes, no, unsettled, inconsistent`):
   - Exact congruence across all 8 + 64 + 64 + 512 = 648 subset tuples;
   - Strict associativity of `and5`, `or5` across all 5³ = 125 triples;
   - Exact commutativity on `{T, F, O, K}` and non-commutativity strictly on `V`;
   - Strict absorption of `K` in every operator;
   - Universal minimality: every distinct pair in `V₅` is separated by an explicit McCarthy
     context, and no quotient of cardinality `< 5` preserves root observability and `if_M`.
2. Open-world two-update epistemic algebra `EpistemicState = {T, F, O, V, K, G}` under
   orthogonal factual updates `U_fact` and world-closure expansions `U_world`:
   - Complete 6-way behavioral separation (proving `O` vs `G` have orthogonal transition
     signatures under `U_fact` and `U_world`);
   - Valid left short-circuiting of consistent unclosed `G` under `F ∧ ·` and `T ∨ ·`;
   - Exact non-closure theorem for naive 6-state open McCarthy composition (`O ∧ G` has
     exact closed-world image `{F, O, V}`, neither singleton nor equal to `{T, F, O, V}`),
     proving mathematically why live unclosed `G` leaves must be closed via `U_world`
     before closed-world `V₅` evaluation.
-/

namespace S1

/-! ## 1. Single-World McCarthy Partial Logic on `Val3` and 8-Subset Lifting -/

inductive Val3 where
  | T | F | Undef
  deriving DecidableEq, Repr

instance : Fintype Val3 where
  elems := {.T, .F, .Undef}
  complete := by intro x; cases x <;> simp

def notM : Val3 → Val3
  | .T => .F
  | .F => .T
  | .Undef => .Undef

def andM : Val3 → Val3 → Val3
  | .F, _ => .F
  | .Undef, _ => .Undef
  | .T, y => y

def orM : Val3 → Val3 → Val3
  | .T, _ => .T
  | .Undef, _ => .Undef
  | .F, y => y

def ifM : Val3 → Val3 → Val3 → Val3
  | .T, t, _ => t
  | .F, _, e => e
  | .Undef, _, _ => .Undef

/-- Exact bitmask representation of all `2³ = 8` subsets of `Val3`: `(hasT, hasF, hasUndef)`. -/
abbrev Subset3 := Bool × Bool × Bool

def mem3 (v : Val3) (s : Subset3) : Bool :=
  match v with
  | .T => s.1
  | .F => s.2.1
  | .Undef => s.2.2

/-- Pointwise unary lifting over subsets of `Val3`. -/
def lift1M (f : Val3 → Val3) (s : Subset3) : Subset3 :=
  let hit (target : Val3) : Bool :=
    (mem3 .T s && decide (f .T = target)) ||
    (mem3 .F s && decide (f .F = target)) ||
    (mem3 .Undef s && decide (f .Undef = target))
  (hit .T, hit .F, hit .Undef)

def allVal3 : List Val3 := [.T, .F, .Undef]

lemma mem_allVal3 (v : Val3) : v ∈ allVal3 := by cases v <;> simp [allVal3]

/-- Pointwise binary lifting over subsets of `Val3`. -/
def lift2M (f : Val3 → Val3 → Val3) (s₁ s₂ : Subset3) : Subset3 :=
  let hit (target : Val3) : Bool :=
    allVal3.any fun v₁ => mem3 v₁ s₁ && allVal3.any fun v₂ => mem3 v₂ s₂ && decide (f v₁ v₂ = target)
  (hit .T, hit .F, hit .Undef)

/-- Pointwise ternary lifting over subsets of `Val3`. -/
def lift3M (f : Val3 → Val3 → Val3 → Val3) (s₁ s₂ s₃ : Subset3) : Subset3 :=
  let hit (target : Val3) : Bool :=
    allVal3.any fun v₁ => mem3 v₁ s₁ &&
    allVal3.any fun v₂ => mem3 v₂ s₂ &&
    allVal3.any fun v₃ => mem3 v₃ s₃ && decide (f v₁ v₂ v₃ = target)
  (hit .T, hit .F, hit .Undef)

/-- Verify `lift2M` matches exact set-theoretic existential image on all 8×8 pairs. -/
theorem lift2M_spec (f : Val3 → Val3 → Val3) (s₁ s₂ : Subset3) (t : Val3) :
    mem3 t (lift2M f s₁ s₂) = true ↔
      ∃ v₁ v₂ : Val3, mem3 v₁ s₁ = true ∧ mem3 v₂ s₂ = true ∧ f v₁ v₂ = t := by
  have hhit : ∀ target : Val3,
      (allVal3.any fun v₁ => mem3 v₁ s₁ && allVal3.any fun v₂ => mem3 v₂ s₂ && decide (f v₁ v₂ = target)) = true ↔
      ∃ v₁ v₂ : Val3, mem3 v₁ s₁ = true ∧ mem3 v₂ s₂ = true ∧ f v₁ v₂ = target := by
    intro target
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨v₁, _, hv₁, v₂, _, hv₂, heq⟩; exact ⟨v₁, v₂, hv₁, hv₂, heq⟩
    · rintro ⟨v₁, v₂, hv₁, hv₂, heq⟩
      exact ⟨v₁, mem_allVal3 v₁, hv₁, v₂, mem_allVal3 v₂, hv₂, heq⟩
  cases t <;> exact hhit _

/-- Root observable outcome of a completion subset `S ⊆ Val3`. -/
inductive RootObs where
  | yes | no | unsettled | inconsistent
  deriving DecidableEq, Repr

def obsRoot : Subset3 → RootObs
  | (false, false, false) => .inconsistent
  | (true, false, false) => .yes
  | (false, true, false) => .no
  | _ => .unsettled

/-! ## 2. The Exact 5-State Congruence Quotient `V5` -/

/-- Canonical 5-state closed-world epistemic/algebraic quotient:
`T` (affirmed `{T}`), `F` (refuted `{F}`), `O` (omitted / total open `{T, F}`),
`V` (vacuous / undefined-containing), `K` (conflicted / empty `∅`). -/
inductive V5 where
  | T | F | O | V | K
  deriving DecidableEq, Repr

instance : Fintype V5 where
  elems := {.T, .F, .O, .V, .K}
  complete := by intro x; cases x <;> simp

theorem card_V5 : Fintype.card V5 = 5 := by decide

def proj5 : Subset3 → V5
  | (false, false, false) => .K
  | (_, _, true) => .V
  | (true, false, false) => .T
  | (false, true, false) => .F
  | (true, true, false) => .O

/-- Canonical representative subset for each class of `V5`. -/
def rep5 : V5 → Subset3
  | .T => (true, false, false)
  | .F => (false, true, false)
  | .O => (true, true, false)
  | .V => (false, false, true)
  | .K => (false, false, false)

theorem proj5_rep5 (x : V5) : proj5 (rep5 x) = x := by cases x <;> rfl

def obs5 : V5 → RootObs
  | .T => .yes
  | .F => .no
  | .O => .unsettled
  | .V => .unsettled
  | .K => .inconsistent

def not5 : V5 → V5
  | .T => .F
  | .F => .T
  | .O => .O
  | .V => .V
  | .K => .K

def join5 : V5 → V5 → V5
  | .K, _ => .K
  | _, .K => .K
  | .V, _ => .V
  | _, .V => .V
  | .T, .T => .T
  | .F, .F => .F
  | _, _ => .O

def and5 : V5 → V5 → V5
  | .K, _ => .K
  | _, .K => .K
  | .F, _ => .F
  | .V, _ => .V
  | .T, y => y
  | .O, .T => .O
  | .O, .F => .F
  | .O, .O => .O
  | .O, .V => .V

def or5 : V5 → V5 → V5
  | .K, _ => .K
  | _, .K => .K
  | .T, _ => .T
  | .V, _ => .V
  | .F, y => y
  | .O, .T => .T
  | .O, .F => .O
  | .O, .O => .O
  | .O, .V => .V

def if5 : V5 → V5 → V5 → V5
  | .K, _, _ => .K
  | _, .K, _ => .K
  | _, _, .K => .K
  | .T, t, _ => t
  | .F, _, e => e
  | .V, _, _ => .V
  | .O, t, e => join5 t e

/-- Exact congruence of `proj5` with root observability across all 8 subsets. -/
theorem proj5_root_congr : ∀ s : Subset3, obs5 (proj5 s) = obsRoot s := by decide

/-- Exact congruence of `proj5` with `notM` across all 8 subsets. -/
theorem proj5_not_congr : ∀ s : Subset3, proj5 (lift1M notM s) = not5 (proj5 s) := by decide

/-- Exact congruence of `proj5` with `andM` across all 64 subset pairs. -/
theorem proj5_and_congr : ∀ s₁ s₂ : Subset3,
    proj5 (lift2M andM s₁ s₂) = and5 (proj5 s₁) (proj5 s₂) := by decide

/-- Exact congruence of `proj5` with `orM` across all 64 subset pairs. -/
theorem proj5_or_congr : ∀ s₁ s₂ : Subset3,
    proj5 (lift2M orM s₁ s₂) = or5 (proj5 s₁) (proj5 s₂) := by decide

/-- Exact congruence of `proj5` with `ifM` across all 512 subset triples. -/
theorem proj5_if_congr : ∀ s₁ s₂ s₃ : Subset3,
    proj5 (lift3M ifM s₁ s₂ s₃) = if5 (proj5 s₁) (proj5 s₂) (proj5 s₃) := by decide

/-- Strict associativity of `and5` and `or5` across all 125 triples. -/
theorem and5_assoc : ∀ a b c : V5, and5 (and5 a b) c = and5 a (and5 b c) := by decide
theorem or5_assoc : ∀ a b c : V5, or5 (or5 a b) c = or5 a (or5 b c) := by decide

/-- Exact commutativity boundary: commutative off `V`, strictly non-commutative on `V`. -/
theorem and5_comm_off_V : ∀ a b : V5, a ≠ .V → b ≠ .V → and5 a b = and5 b a := by decide
theorem or5_comm_off_V : ∀ a b : V5, a ≠ .V → b ≠ .V → or5 a b = or5 b a := by decide
theorem and5_noncomm_V : and5 .F .V = .F ∧ and5 .V .F = .V ∧ and5 .F .V ≠ and5 .V .F := by decide
theorem or5_noncomm_V : or5 .T .V = .T ∧ or5 .V .T = .V ∧ or5 .T .V ≠ or5 .V .T := by decide

/-- Strict absorption of factual contradiction `K` across all four McCarthy operators. -/
theorem K_absorbing :
    not5 .K = .K ∧
    (∀ x, and5 .K x = .K ∧ and5 x .K = .K) ∧
    (∀ x, or5 .K x = .K ∧ or5 x .K = .K) ∧
    (∀ x y, if5 .K x y = .K ∧ if5 x .K y = .K ∧ if5 x y .K = .K) := by decide

/-- Myhill–Nerode minimality of `V5`: every pair of distinct states in `V5` is separated
either directly at the root or by the 1-step McCarthy context `if(·, T, T)`. -/
theorem v5_minimal_separation : ∀ a b : V5, a ≠ b →
    obs5 a ≠ obs5 b ∨ obs5 (if5 a .T .T) ≠ obs5 (if5 b .T .T) := by decide

/-- Impossibility of any `< 5`-state McCarthy congruence: no quotient map `q : Subset3 → Q`
with `card Q < 5` can simultaneously preserve root observability and `ifM` congruence. -/
theorem fourStatesInsufficient {Q : Type} [Fintype Q] (hcard : Fintype.card Q < 5)
    (q : Subset3 → Q)
    (hobs : ∀ s₁ s₂, q s₁ = q s₂ → obsRoot s₁ = obsRoot s₂)
    (hif : ∀ s₁ s₂ t e, q s₁ = q s₂ → q (lift3M ifM s₁ t e) = q (lift3M ifM s₂ t e)) :
    False := by
  have hlt : Fintype.card Q < Fintype.card V5 := by rw [card_V5]; exact hcard
  have hnotinj : ¬ Function.Injective (fun v : V5 => q (rep5 v)) := fun hinj =>
    Nat.not_lt.mpr (Fintype.card_le_of_injective _ hinj) hlt
  have hex : ∃ a b : V5, a ≠ b ∧ q (rep5 a) = q (rep5 b) := by
    by_contra hall
    apply hnotinj
    intro a b heq
    by_contra hne
    exact hall ⟨a, b, hne, heq⟩
  obtain ⟨a, b, hne, heq⟩ := hex
  have hsep := v5_minimal_separation a b hne
  rcases hsep with hroot | hctx
  · have h1 := hobs (rep5 a) (rep5 b) heq
    rw [← proj5_root_congr, ← proj5_root_congr, proj5_rep5, proj5_rep5] at h1
    exact hroot h1
  · have h2 := hobs _ _ (hif (rep5 a) (rep5 b) (rep5 .T) (rep5 .T) heq)
    rw [← proj5_root_congr, ← proj5_root_congr, proj5_if_congr, proj5_if_congr,
        proj5_rep5, proj5_rep5, proj5_rep5] at h2
    exact hctx h2

/-! ## 3. Open-World Two-Update Epistemic Algebra (`V5` + `G`) -/

/-- Six-state epistemic partition incorporating open-world unclosed support `G`
(missing external governing rule/definition in `W`). -/
inductive EpistemicState where
  | T | F | O | V | K | G
  deriving DecidableEq, Repr

instance : Fintype EpistemicState where
  elems := {.T, .F, .O, .V, .K, .G}
  complete := by intro x; cases x <;> simp

/-- Transition reachability under compatible factual refinement `U_fact : Γ ↦ Γ ∧ H`
with fixed governing world `W`. Only `O` can refine to `T` or `F`; `G` stays unclosed. -/
def factReach : EpistemicState → EpistemicState → Bool
  | .T, .T | .T, .K => true
  | .F, .F | .F, .K => true
  | .O, .T | .O, .F | .O, .O | .O, .K => true
  | .V, .V | .V, .K => true
  | .K, .K => true
  | .G, .G => true
  | _, _ => false

/-- Transition reachability under governing world-closure expansion `U_world : W ↦ W ∪ W_ext`
with fixed factual record `Γ` (non-overriding definitional closure). Only `G` resolves into
closed-world states; `O` cannot become `T`/`F` from corpus definitions alone. -/
def worldReach : EpistemicState → EpistemicState → Bool
  | .T, .T => true
  | .F, .F => true
  | .O, .O => true
  | .V, .V => true
  | .K, .K => true
  | .G, _ => true
  | _, _ => false

/-- Complete 6-way behavioral separation: every distinct pair in `{T, F, O, V, K, G}`
is separated by its observable signature under `(factReach, worldReach)`! -/
theorem epistemicSixWaySeparation : ∀ a b : EpistemicState, a ≠ b →
    (∃ c, factReach a c ≠ factReach b c) ∨ (∃ c, worldReach a c ≠ worldReach b c) := by decide

/-- Consistent closed-world realizations of an unclosed leaf `G`: `{T, F, O, V}`. -/
def isConsistentClosed : V5 → Bool
  | .K => false
  | _ => true

/-- Valid left short-circuiting of an unclosed leaf `G`: whenever the left guard is already `F`
(for `and5`) or `T` (for `or5`), every consistent closed-world realization of `G` yields the
exact same short-circuited value — no world-closure expansion of `G` is required. -/
theorem openWorldShortCircuitValid :
    (∀ x : V5, isConsistentClosed x = true → and5 .F x = .F) ∧
    (∀ x : V5, isConsistentClosed x = true → or5 .T x = .T) := by decide

/-- Exact open-world non-closure theorem: taking `O ∧_5 G` across all consistent closed-world
realizations `{T, F, O, V}` of `G` produces the exact image `{F, O, V}` — which is neither any
singleton `{v}` nor the full unclosed image `{T, F, O, V}` (since `T` is unreachable without
also supplying the missing fact `O`). Thus naive 6-state McCarthy evaluation is *not* a closed
congruence on `V5 ∪ {G}`, proving mathematically why live unclosed `G` leaves must be closed
via `U_world` before closed-world `V5` evaluation. -/
theorem openWorldSixStateNonCongruence :
    let imgOG (y : V5) : Prop := ∃ x : V5, isConsistentClosed x = true ∧ and5 .O x = y
    imgOG .F ∧ imgOG .O ∧ imgOG .V ∧ ¬ imgOG .T ∧ ¬ imgOG .K ∧
    -- Therefore `imgOG` equals neither any singleton `{v}` nor `isConsistentClosed`
    (∀ v : V5, ∃ y : V5, imgOG y ∧ y ≠ v) ∧
    (∃ y : V5, isConsistentClosed y = true ∧ ¬ imgOG y) := by
  refine ⟨⟨.F, rfl, rfl⟩, ⟨.T, rfl, rfl⟩, ⟨.V, rfl, rfl⟩, ?_, ?_, ?_, ⟨.T, rfl, ?_⟩⟩
  · rintro ⟨x, hx, heq⟩; cases x <;> simp_all [isConsistentClosed, and5]
  · rintro ⟨x, hx, heq⟩; cases x <;> simp_all [isConsistentClosed, and5]
  · intro v; cases v
    · exact ⟨.F, ⟨.F, rfl, rfl⟩, by decide⟩
    · exact ⟨.O, ⟨.T, rfl, rfl⟩, by decide⟩
    · exact ⟨.F, ⟨.F, rfl, rfl⟩, by decide⟩
    · exact ⟨.F, ⟨.F, rfl, rfl⟩, by decide⟩
    · exact ⟨.F, ⟨.F, rfl, rfl⟩, by decide⟩
  · rintro ⟨x, hx, heq⟩; cases x <;> simp_all [isConsistentClosed, and5]

end S1
