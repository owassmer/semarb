import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Pre-Collapse Epistemic Algebra (`N4`, `B3`, `B3Subset`, `V5`, and `kand5`)

Formalizes:
- Default-bilattice world-level normative verdict algebra `N4` (Def. 10.1 / FORMAL_FOUNDATIONS-v3 §1.2)
- Pre-collapse 3-valued settlement space `B3` and 8-subset powerset `B3Subset` (Prop. 2.2, Def. 10.2)
- 5-state McCarthy sequential congruence `V5` and commutative Kleene-strong universal conjunction `kand5`
- Exact separation of `K_fact` (empty world set) vs `K_rule` (realizable normative clash) (Prop. 10.3)
-/

namespace SemArb

/-- World-level normative verdict algebra `N4 = {U_gap, top, bot, K_rule}`. -/
inductive N4 where
  | uGap
  | top
  | bot
  | kRule
  deriving DecidableEq, Repr

instance : Fintype N4 := derive_fintype% _

namespace N4

/-- Non-idempotent normative exception combination `⊕_norm`. -/
def opNorm : N4 → N4 → N4
  | .uGap, y => y
  | x, .uGap => x
  | _, _ => .kRule

/-- Prioritized override `▷`. -/
def override : N4 → N4 → N4
  | .uGap, y => y
  | x, _ => x

/-- Rule guard `guard(j, c)`. -/
def guard : Bool → N4 → N4
  | true, c => c
  | false, _ => .uGap

theorem opNorm_comm (x y : N4) : opNorm x y = opNorm y x := by
  cases x <;> cases y <;> rfl

theorem opNorm_assoc (x y z : N4) : opNorm (opNorm x y) z = opNorm x (opNorm y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem opNorm_uGap_left (x : N4) : opNorm .uGap x = x := by
  cases x <;> rfl

theorem opNorm_non_idempotent_top : opNorm .top .top = .kRule := rfl
theorem opNorm_non_idempotent_bot : opNorm .bot .bot = .kRule := rfl

theorem override_assoc (x y z : N4) : override (override x y) z = override x (override y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem override_uGap_left (x : N4) : override .uGap x = x := rfl
theorem override_uGap_right (x : N4) : override x .uGap = x := by
  cases x <;> rfl

end N4

/-- Pre-collapse settlement truth space `B3 = {T, F, ⊥_disp}`. -/
inductive B3 where
  | T
  | F
  | disp
  deriving DecidableEq, Repr

instance : Fintype B3 := derive_fintype% _

/-- Exact 8-subset powerset `2^{B3}` encoded as a bitmask triple `(hasT, hasF, hasDisp)`. -/
structure B3Subset where
  hasT : Bool
  hasF : Bool
  hasDisp : Bool
  deriving DecidableEq, Repr, Fintype

namespace B3Subset

def isEmpty (s : B3Subset) : Bool := !s.hasT && !s.hasF && !s.hasDisp

def subset (a b : B3Subset) : Prop :=
  (a.hasT → b.hasT) ∧ (a.hasF → b.hasF) ∧ (a.hasDisp → b.hasDisp)

def union (a b : B3Subset) : B3Subset :=
  ⟨a.hasT || b.hasT, a.hasF || b.hasF, a.hasDisp || b.hasDisp⟩

def singleton : B3 → B3Subset
  | .T => ⟨true, false, false⟩
  | .F => ⟨false, true, false⟩
  | .disp => ⟨false, false, true⟩

/-- Pointwise lift of McCarthy sequential negation `¬_M`. -/
def negM (s : B3Subset) : B3Subset :=
  ⟨s.hasF, s.hasT, s.hasDisp⟩

/-- Pointwise lift of McCarthy sequential conjunction `∧_M`. -/
def andM (a b : B3Subset) : B3Subset :=
  if a.isEmpty || b.isEmpty then ⟨false, false, false⟩
  else
    { hasT := a.hasT && b.hasT
      hasF := a.hasF || (a.hasT && b.hasF)
      hasDisp := a.hasDisp || (a.hasT && b.hasDisp) }

/-- Pointwise lift of McCarthy sequential disjunction `∨_M`. -/
def orM (a b : B3Subset) : B3Subset :=
  if a.isEmpty || b.isEmpty then ⟨false, false, false⟩
  else
    { hasT := a.hasT || (a.hasF && b.hasT)
      hasF := a.hasF && b.hasF
      hasDisp := a.hasDisp || (a.hasF && b.hasDisp) }

/-- Pointwise lift of McCarthy conditional `if_M(c, t, e)`. -/
def ifM (c t e : B3Subset) : B3Subset :=
  if c.isEmpty || t.isEmpty || e.isEmpty then ⟨false, false, false⟩
  else
    { hasT := (c.hasT && t.hasT) || (c.hasF && e.hasT)
      hasF := (c.hasT && t.hasF) || (c.hasF && e.hasF)
      hasDisp := c.hasDisp || (c.hasT && t.hasDisp) || (c.hasF && e.hasDisp) }

/-- Pointwise lift of Kleene-strong universal conjunction `∧_K` (order-independent). -/
def kand (a b : B3Subset) : B3Subset :=
  if a.isEmpty || b.isEmpty then ⟨false, false, false⟩
  else
    { hasT := a.hasT && b.hasT
      hasF := a.hasF || b.hasF
      hasDisp := (a.hasDisp && (b.hasT || b.hasDisp)) || (b.hasDisp && (a.hasT || a.hasDisp)) }

end B3Subset

/-- 5-state Myhill-Nerode quotient `V5 = {top, bot, U, D, K}`. -/
inductive V5 where
  | top
  | bot
  | U
  | D
  | K
  deriving DecidableEq, Repr

instance : Fintype V5 := derive_fintype% _

/-- Canonical quotient map `q5 : 2^{B3} → V5`. -/
def q5 (s : B3Subset) : V5 :=
  if s.isEmpty then .K
  else if s.hasDisp then .D
  else if s.hasT && s.hasF then .U
  else if s.hasT then .top
  else .bot

namespace V5

def neg5 : V5 → V5
  | .top => .bot
  | .bot => .top
  | .U => .U
  | .D => .D
  | .K => .K

def and5 : V5 → V5 → V5
  | .K, _ | _, .K => .K
  | .bot, _ => .bot
  | .D, _ => .D
  | .top, y => y
  | .U, .top => .U
  | .U, .bot => .bot
  | .U, .U => .U
  | .U, .D => .D

def or5 : V5 → V5 → V5
  | .K, _ | _, .K => .K
  | .top, _ => .top
  | .D, _ => .D
  | .bot, y => y
  | .U, .top => .top
  | .U, .bot => .U
  | .U, .U => .U
  | .U, .D => .D

def if5 : V5 → V5 → V5 → V5
  | .K, _, _ | _, .K, _ | _, _, .K => .K
  | .D, _, _ => .D
  | .top, t, _ => t
  | .bot, _, e => e
  | .U, t, e =>
    match t, e with
    | .D, _ | _, .D => .D
    | .top, .top => .top
    | .bot, .bot => .bot
    | _, _ => .U

/-- Exact commutative, associative Kleene-strong universal conjunction `_KAND5`. -/
def kand5 : V5 → V5 → V5
  | .K, _ | _, .K => .K
  | .bot, _ | _, .bot => .bot
  | .D, _ | _, .D => .D
  | .top, y => y
  | x, .top => x
  | .U, .U => .U

/-- Theorem 4A (Exact 5-State McCarthy Congruence — all 8 + 64 + 64 + 512 = 648 tuples). -/
theorem q5_negM (s : B3Subset) : q5 (B3Subset.negM s) = neg5 (q5 s) := by
  cases s with | mk a b c => cases a <;> cases b <;> cases c <;> rfl

theorem q5_andM (s₁ s₂ : B3Subset) : q5 (B3Subset.andM s₁ s₂) = and5 (q5 s₁) (q5 s₂) := by
  cases s₁ with | mk a₁ b₁ c₁ =>
  cases s₂ with | mk a₂ b₂ c₂ =>
  cases a₁ <;> cases b₁ <;> cases c₁ <;> cases a₂ <;> cases b₂ <;> cases c₂ <;> rfl

theorem q5_orM (s₁ s₂ : B3Subset) : q5 (B3Subset.orM s₁ s₂) = or5 (q5 s₁) (q5 s₂) := by
  cases s₁ with | mk a₁ b₁ c₁ =>
  cases s₂ with | mk a₂ b₂ c₂ =>
  cases a₁ <;> cases b₁ <;> cases c₁ <;> cases a₂ <;> cases b₂ <;> cases c₂ <;> rfl

theorem q5_ifM (c t e : B3Subset) : q5 (B3Subset.ifM c t e) = if5 (q5 c) (q5 t) (q5 e) := by
  cases c with | mk c₁ c₂ c₃ =>
  cases t with | mk t₁ t₂ t₃ =>
  cases e with | mk e₁ e₂ e₃ =>
  cases c₁ <;> cases c₂ <;> cases c₃ <;>
  cases t₁ <;> cases t₂ <;> cases t₃ <;>
  cases e₁ <;> cases e₂ <;> cases e₃ <;> rfl

/-- Exact 5-State Congruence, Commutativity, and Associativity for `kand5`. -/
theorem q5_kand (s₁ s₂ : B3Subset) : q5 (B3Subset.kand s₁ s₂) = kand5 (q5 s₁) (q5 s₂) := by
  cases s₁ with | mk a₁ b₁ c₁ =>
  cases s₂ with | mk a₂ b₂ c₂ =>
  cases a₁ <;> cases b₁ <;> cases c₁ <;> cases a₂ <;> cases b₂ <;> cases c₂ <;> rfl

theorem kand5_comm (x y : V5) : kand5 x y = kand5 y x := by
  cases x <;> cases y <;> rfl

theorem kand5_assoc (x y z : V5) : kand5 (kand5 x y) z = kand5 x (kand5 y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem and5_assoc (x y z : V5) : and5 (and5 x y) z = and5 x (and5 y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem or5_assoc (x y z : V5) : or5 (or5 x y) z = or5 x (or5 y z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- Non-commutativity boundary of sequential McCarthy `and5` vs commutative `kand5`. -/
theorem and5_noncomm_D : and5 .bot .D ≠ and5 .D .bot := by decide
theorem kand5_comm_D : kand5 .bot .D = kand5 .D .bot := rfl

end V5

/-- Closed interval `[lo, hi] ⊆ [0, 1]` representing pre-collapse settlement bounds. -/
structure PayoutInterval where
  lo : ℝ
  hi : ℝ
  h_lo : 0 ≤ lo
  h_le : lo ≤ hi
  h_hi : hi ≤ 1

/-- Venue dispute map `ρ : N4 → B3` fixing `top ↦ T`, `bot ↦ F`, `kRule ↦ disp`. -/
structure VenueDisputeMap where
  uGapTarget : B3

def VenueDisputeMap.eval (ρ : VenueDisputeMap) : N4 → B3
  | .top => .T
  | .bot => .F
  | .kRule => .disp
  | .uGap => ρ.uGapTarget

/-- Pre-collapse payout interval `Φ(S)` for a nonempty `B3Subset` given dispute band `[δ_lo, δ_hi]`. -/
noncomputable def preCollapseBounds (δ : PayoutInterval) (s : B3Subset) : ℝ × ℝ :=
  let lo :=
    if s.hasF then 0
    else if s.hasDisp then δ.lo
    else 1
  let hi :=
    if s.hasT then 1
    else if s.hasDisp then δ.hi
    else 0
  (lo, hi)

/-- Proposition 10.3(2): Any sound post-`V5` evaluator must map `D ↦ [0, 1]`, strictly widening
    `{disp}`, `{T, disp}`, and `{F, disp}` whenever `0 < δ.lo` or `δ.hi < 1`. -/
theorem prop_10_3_post_V5_strict_widening
    (δ : PayoutInterval)
    (eval5 : V5 → ℝ × ℝ)
    (h_sound : ∀ s : B3Subset, s.isEmpty = false →
      (eval5 (q5 s)).1 ≤ (preCollapseBounds δ s).1 ∧
      (preCollapseBounds δ s).2 ≤ (eval5 (q5 s)).2) :
    (eval5 .D).1 ≤ 0 ∧ 1 ≤ (eval5 .D).2 := by
  have hAll := h_sound ⟨true, true, true⟩ rfl
  simpa [q5, preCollapseBounds, B3Subset.isEmpty] using hAll

end SemArb
