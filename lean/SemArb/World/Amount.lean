import Mathlib.Data.Rat.Floor
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Logic.Function.Basic

/-!
# Amount: total exact expressions over typed inputs

An amount expression states a fee, a carry rate, a margin requirement, or a contract flow in exact
rationals. Evaluation is total:

- every rounding quantum is positive by type (`Quantum`);
- division carries its own zero-divisor branch (`divOr`);
- every input is typed by the cause or leg that supplies it, so no input is unbound;
- aggregation over the legs of a combination or multi-leg package (`overLegs`) separates per-leg
  inputs (`κ`) from cause inputs (`ι`), so a leg input cannot appear outside a leg aggregation.

Locality of revision holds at the grain of one expression: `Expr.eval_eq_of_not_reads` proves that
changing any unread input leaves the value unchanged.
-/

namespace SemArb
namespace World

/-! ## 1. Rounding and positive quanta -/

/-- A positive rational quantum to which amounts are rounded. -/
structure Quantum where
  val : ℚ
  pos : 0 < val

instance : DecidableEq Quantum := fun a b =>
  decidable_of_iff (a.val = b.val)
    ⟨fun h => by cases a; cases b; cases h; rfl, congrArg Quantum.val⟩

/-- How an amount is rounded to a multiple of a positive quantum. -/
inductive Rounding where
  /-- To the multiple at or below. -/
  | down
  /-- To the multiple at or above. -/
  | up
  /-- To the nearest multiple, a half going up. -/
  | halfUp
  /-- To the nearest multiple, a half going to the even multiple. -/
  | halfEven
  deriving DecidableEq, Repr

/-- The whole number of quanta that `x` quanta round to. -/
def Rounding.steps (mode : Rounding) (x : ℚ) : ℤ :=
  match mode with
  | .down => ⌊x⌋
  | .up => ⌈x⌉
  | .halfUp => ⌊x + 1 / 2⌋
  | .halfEven =>
    if x - ((⌊x⌋ : ℤ) : ℚ) < 1 / 2 then ⌊x⌋
    else if 1 / 2 < x - ((⌊x⌋ : ℤ) : ℚ) then ⌊x⌋ + 1
    else if ⌊x⌋ % 2 = 0 then ⌊x⌋
    else ⌊x⌋ + 1

/-- Round `x` to a multiple of a positive `quantum`. Total. -/
def Rounding.apply (mode : Rounding) (quantum : Quantum) (x : ℚ) : ℚ :=
  quantum.val * ((mode.steps (x / quantum.val) : ℤ) : ℚ)

/-- Rounding up charges at least the amount. -/
theorem Rounding.up_covers (quantum : Quantum) (x : ℚ) :
    x ≤ Rounding.up.apply quantum x := by
  unfold Rounding.apply Rounding.steps
  have h := (div_le_iff₀ quantum.pos).mp (Int.le_ceil (x / quantum.val))
  calc x ≤ ((⌈x / quantum.val⌉ : ℤ) : ℚ) * quantum.val := h
    _ = quantum.val * ((⌈x / quantum.val⌉ : ℤ) : ℚ) := mul_comm _ _

/-- Rounding down pays at most the amount. -/
theorem Rounding.down_within (quantum : Quantum) (x : ℚ) :
    Rounding.down.apply quantum x ≤ x := by
  unfold Rounding.apply Rounding.steps
  have h := (le_div_iff₀ quantum.pos).mp (Int.floor_le (x / quantum.val))
  calc quantum.val * ((⌊x / quantum.val⌋ : ℤ) : ℚ)
      = ((⌊x / quantum.val⌋ : ℤ) : ℚ) * quantum.val := mul_comm _ _
    _ ≤ x := h

/-! ## 2. Scalar expressions and leg aggregation -/

/-- How a per-leg expression aggregates across the legs of a combination or package. -/
inductive LegCombine where
  | sum
  | product
  | least
  | greatest
  deriving DecidableEq, Repr

/-- Binary step of a leg aggregation. -/
def LegCombine.step (c : LegCombine) (acc x : ℚ) : ℚ :=
  match c with
  | .sum => acc + x
  | .product => acc * x
  | .least => min acc x
  | .greatest => max acc x

/-- Fold a list of leg values using `c`, returning `emptyValue` when there are no legs. -/
def LegCombine.fold (c : LegCombine) (emptyValue : ℚ) : List ℚ → ℚ
  | [] => emptyValue
  | x :: xs => xs.foldl c.step x

/-- A scalar amount expression over inputs `ι` (no leg aggregation inside). -/
inductive ScalarExpr (ι : Type) : Type where
  | const (value : ℚ)
  | input (name : ι)
  | add (a b : ScalarExpr ι)
  | mul (a b : ScalarExpr ι)
  | neg (a : ScalarExpr ι)
  /-- `a / b` when `b ≠ 0`, and `otherwise` when `b = 0`. -/
  | divOr (a b otherwise : ScalarExpr ι)
  | least (a b : ScalarExpr ι)
  | greatest (a b : ScalarExpr ι)
  /-- `whenLe` if `a ≤ b`, and `otherwise` if `b < a`. -/
  | ifLe (a b whenLe otherwise : ScalarExpr ι)
  | round (mode : Rounding) (quantum : Quantum) (a : ScalarExpr ι)
  deriving DecidableEq

/-- Total evaluation of a scalar expression. -/
def ScalarExpr.eval {ι : Type} (env : ι → ℚ) : ScalarExpr ι → ℚ
  | .const value => value
  | .input name => env name
  | .add a b => a.eval env + b.eval env
  | .mul a b => a.eval env * b.eval env
  | .neg a => -a.eval env
  | .divOr a b otherwise =>
    let d := b.eval env
    if d = 0 then otherwise.eval env else a.eval env / d
  | .least a b => min (a.eval env) (b.eval env)
  | .greatest a b => max (a.eval env) (b.eval env)
  | .ifLe a b whenLe otherwise =>
    if a.eval env ≤ b.eval env then whenLe.eval env else otherwise.eval env
  | .round mode quantum a => mode.apply quantum (a.eval env)

/-- The finite set of inputs a scalar expression mentions. -/
def ScalarExpr.reads {ι : Type} [DecidableEq ι] : ScalarExpr ι → Finset ι
  | .const _ => ∅
  | .input name => {name}
  | .add a b => a.reads ∪ b.reads
  | .mul a b => a.reads ∪ b.reads
  | .neg a => a.reads
  | .divOr a b otherwise => a.reads ∪ b.reads ∪ otherwise.reads
  | .least a b => a.reads ∪ b.reads
  | .greatest a b => a.reads ∪ b.reads
  | .ifLe a b whenLe otherwise => a.reads ∪ b.reads ∪ whenLe.reads ∪ otherwise.reads
  | .round _ _ a => a.reads

/-- Changing inputs a scalar expression does not read leaves its value unchanged. -/
theorem ScalarExpr.eval_eq_of_agree {ι : Type} [DecidableEq ι]
    (e : ScalarExpr ι) (env₁ env₂ : ι → ℚ)
    (h : ∀ i ∈ e.reads, env₁ i = env₂ i) :
    e.eval env₁ = e.eval env₂ := by
  induction e with
  | const _ => rfl
  | input name =>
    exact h name (Finset.mem_singleton_self name)
  | add a b iha ihb =>
    simp only [ScalarExpr.eval]
    rw [iha (fun i hi => h i (Finset.mem_union_left _ hi)),
        ihb (fun i hi => h i (Finset.mem_union_right _ hi))]
  | mul a b iha ihb =>
    simp only [ScalarExpr.eval]
    rw [iha (fun i hi => h i (Finset.mem_union_left _ hi)),
        ihb (fun i hi => h i (Finset.mem_union_right _ hi))]
  | neg a iha =>
    simp only [ScalarExpr.eval]
    rw [iha h]
  | divOr a b otherwise iha ihb iho =>
    simp only [ScalarExpr.eval]
    have ha := iha (fun i hi => h i (Finset.mem_union_left _ (Finset.mem_union_left _ hi)))
    have hb := ihb (fun i hi => h i (Finset.mem_union_left _ (Finset.mem_union_right _ hi)))
    have ho := iho (fun i hi => h i (Finset.mem_union_right _ hi))
    rw [ha, hb, ho]
  | least a b iha ihb =>
    simp only [ScalarExpr.eval]
    rw [iha (fun i hi => h i (Finset.mem_union_left _ hi)),
        ihb (fun i hi => h i (Finset.mem_union_right _ hi))]
  | greatest a b iha ihb =>
    simp only [ScalarExpr.eval]
    rw [iha (fun i hi => h i (Finset.mem_union_left _ hi)),
        ihb (fun i hi => h i (Finset.mem_union_right _ hi))]
  | ifLe a b whenLe otherwise iha ihb ihw iho =>
    simp only [ScalarExpr.eval]
    have ha := iha (fun i hi => h i (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hi))))
    have hb := ihb (fun i hi => h i (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hi))))
    have hw := ihw (fun i hi => h i (Finset.mem_union_left _ (Finset.mem_union_right _ hi)))
    have ho := iho (fun i hi => h i (Finset.mem_union_right _ hi))
    rw [ha, hb, hw, ho]
  | round mode quantum a iha =>
    simp only [ScalarExpr.eval]
    rw [iha h]

/-! ## 3. Full amount expressions with leg aggregation -/

/-- An amount expression over cause inputs `ι` and per-leg inputs `κ`. Leg inputs are only in
scope inside `overLegs`. -/
inductive Expr (ι κ : Type) : Type where
  | const (value : ℚ)
  | input (name : ι)
  | add (a b : Expr ι κ)
  | mul (a b : Expr ι κ)
  | neg (a : Expr ι κ)
  | divOr (a b otherwise : Expr ι κ)
  | least (a b : Expr ι κ)
  | greatest (a b : Expr ι κ)
  | ifLe (a b whenLe otherwise : Expr ι κ)
  | round (mode : Rounding) (quantum : Quantum) (a : Expr ι κ)
  /-- Evaluate `body` on each leg (with access to both outer inputs `ι` and that leg's inputs `κ`)
  and fold the results with `combine`, returning `emptyValue` when the leg list is empty. -/
  | overLegs (combine : LegCombine) (emptyValue : ℚ) (body : ScalarExpr (ι ⊕ κ))
  deriving DecidableEq

/-- Total evaluation of an expression against cause inputs `env` and per-leg inputs `legs`. -/
def Expr.eval {ι κ : Type} (env : ι → ℚ) (legs : List (κ → ℚ)) : Expr ι κ → ℚ
  | .const value => value
  | .input name => env name
  | .add a b => a.eval env legs + b.eval env legs
  | .mul a b => a.eval env legs * b.eval env legs
  | .neg a => -a.eval env legs
  | .divOr a b otherwise =>
    let d := b.eval env legs
    if d = 0 then otherwise.eval env legs else a.eval env legs / d
  | .least a b => min (a.eval env legs) (b.eval env legs)
  | .greatest a b => max (a.eval env legs) (b.eval env legs)
  | .ifLe a b whenLe otherwise =>
    if a.eval env legs ≤ b.eval env legs then whenLe.eval env legs else otherwise.eval env legs
  | .round mode quantum a => mode.apply quantum (a.eval env legs)
  | .overLegs combine emptyValue body =>
    combine.fold emptyValue (legs.map (fun legEnv => body.eval (Sum.elim env legEnv)))

/-- Cause inputs read inside a `ScalarExpr (ι ⊕ κ)`. -/
def ScalarExpr.outerReads {ι κ : Type} [DecidableEq ι] : ScalarExpr (ι ⊕ κ) → Finset ι
  | .const _ => ∅
  | .input (.inl i) => {i}
  | .input (.inr _) => ∅
  | .add a b => a.outerReads ∪ b.outerReads
  | .mul a b => a.outerReads ∪ b.outerReads
  | .neg a => a.outerReads
  | .divOr a b otherwise => a.outerReads ∪ b.outerReads ∪ otherwise.outerReads
  | .least a b => a.outerReads ∪ b.outerReads
  | .greatest a b => a.outerReads ∪ b.outerReads
  | .ifLe a b whenLe otherwise => a.outerReads ∪ b.outerReads ∪ whenLe.outerReads ∪ otherwise.outerReads
  | .round _ _ a => a.outerReads

/-- Leg inputs read inside a `ScalarExpr (ι ⊕ κ)`. -/
def ScalarExpr.legReads {ι κ : Type} [DecidableEq κ] : ScalarExpr (ι ⊕ κ) → Finset κ
  | .const _ => ∅
  | .input (.inl _) => ∅
  | .input (.inr l) => {l}
  | .add a b => a.legReads ∪ b.legReads
  | .mul a b => a.legReads ∪ b.legReads
  | .neg a => a.legReads
  | .divOr a b otherwise => a.legReads ∪ b.legReads ∪ otherwise.legReads
  | .least a b => a.legReads ∪ b.legReads
  | .greatest a b => a.legReads ∪ b.legReads
  | .ifLe a b whenLe otherwise => a.legReads ∪ b.legReads ∪ whenLe.legReads ∪ otherwise.legReads
  | .round _ _ a => a.legReads

/-- The finite set of cause inputs `ι` an expression mentions. -/
def Expr.reads {ι κ : Type} [DecidableEq ι] : Expr ι κ → Finset ι
  | .const _ => ∅
  | .input name => {name}
  | .add a b => a.reads ∪ b.reads
  | .mul a b => a.reads ∪ b.reads
  | .neg a => a.reads
  | .divOr a b otherwise => a.reads ∪ b.reads ∪ otherwise.reads
  | .least a b => a.reads ∪ b.reads
  | .greatest a b => a.reads ∪ b.reads
  | .ifLe a b whenLe otherwise => a.reads ∪ b.reads ∪ whenLe.reads ∪ otherwise.reads
  | .round _ _ a => a.reads
  | .overLegs _ _ body => body.outerReads

/-- The finite set of per-leg inputs `κ` an expression mentions. -/
def Expr.readsLeg {ι κ : Type} [DecidableEq κ] : Expr ι κ → Finset κ
  | .const _ => ∅
  | .input _ => ∅
  | .add a b => a.readsLeg ∪ b.readsLeg
  | .mul a b => a.readsLeg ∪ b.readsLeg
  | .neg a => a.readsLeg
  | .divOr a b otherwise => a.readsLeg ∪ b.readsLeg ∪ otherwise.readsLeg
  | .least a b => a.readsLeg ∪ b.readsLeg
  | .greatest a b => a.readsLeg ∪ b.readsLeg
  | .ifLe a b whenLe otherwise => a.readsLeg ∪ b.readsLeg ∪ whenLe.readsLeg ∪ otherwise.readsLeg
  | .round _ _ a => a.readsLeg
  | .overLegs _ _ body => body.legReads

private theorem ScalarExpr.mem_outerReads_of_mem_reads {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (e : ScalarExpr (ι ⊕ κ)) (i : ι) (h : Sum.inl i ∈ e.reads) :
    i ∈ e.outerReads := by
  induction e with
  | const _ => simp [ScalarExpr.reads] at h
  | input x =>
    cases x with
    | inl i' =>
      simp only [ScalarExpr.reads, Finset.mem_singleton, Sum.inl.injEq] at h
      subst h
      exact Finset.mem_singleton_self i
    | inr l =>
      simp [ScalarExpr.reads] at h
  | add a b iha ihb =>
    simp only [ScalarExpr.reads, Finset.mem_union] at h
    rcases h with ha | hb
    · exact Finset.mem_union_left _ (iha ha)
    · exact Finset.mem_union_right _ (ihb hb)
  | mul a b iha ihb =>
    simp only [ScalarExpr.reads, Finset.mem_union] at h
    rcases h with ha | hb
    · exact Finset.mem_union_left _ (iha ha)
    · exact Finset.mem_union_right _ (ihb hb)
  | neg a iha => exact iha h
  | divOr a b otherwise iha ihb iho =>
    simp only [ScalarExpr.reads, Finset.mem_union] at h
    rcases h with (ha | hb) | ho
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (iha ha))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (ihb hb))
    · exact Finset.mem_union_right _ (iho ho)
  | least a b iha ihb =>
    simp only [ScalarExpr.reads, Finset.mem_union] at h
    rcases h with ha | hb
    · exact Finset.mem_union_left _ (iha ha)
    · exact Finset.mem_union_right _ (ihb hb)
  | greatest a b iha ihb =>
    simp only [ScalarExpr.reads, Finset.mem_union] at h
    rcases h with ha | hb
    · exact Finset.mem_union_left _ (iha ha)
    · exact Finset.mem_union_right _ (ihb hb)
  | ifLe a b whenLe otherwise iha ihb ihw iho =>
    simp only [ScalarExpr.reads, Finset.mem_union] at h
    rcases h with ((ha | hb) | hw) | ho
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (iha ha)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (ihb hb)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (ihw hw))
    · exact Finset.mem_union_right _ (iho ho)
  | round _ _ a iha => exact iha h

private theorem ScalarExpr.mem_legReads_of_mem_reads {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (e : ScalarExpr (ι ⊕ κ)) (l : κ) (h : Sum.inr l ∈ e.reads) :
    l ∈ e.legReads := by
  induction e with
  | const _ => simp [ScalarExpr.reads] at h
  | input x =>
    cases x with
    | inl i => simp [ScalarExpr.reads] at h
    | inr l' =>
      simp only [ScalarExpr.reads, Finset.mem_singleton, Sum.inr.injEq] at h
      subst h
      exact Finset.mem_singleton_self l
  | add a b iha ihb =>
    simp only [ScalarExpr.reads, Finset.mem_union] at h
    rcases h with ha | hb
    · exact Finset.mem_union_left _ (iha ha)
    · exact Finset.mem_union_right _ (ihb hb)
  | mul a b iha ihb =>
    simp only [ScalarExpr.reads, Finset.mem_union] at h
    rcases h with ha | hb
    · exact Finset.mem_union_left _ (iha ha)
    · exact Finset.mem_union_right _ (ihb hb)
  | neg a iha => exact iha h
  | divOr a b otherwise iha ihb iho =>
    simp only [ScalarExpr.reads, Finset.mem_union] at h
    rcases h with (ha | hb) | ho
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (iha ha))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (ihb hb))
    · exact Finset.mem_union_right _ (iho ho)
  | least a b iha ihb =>
    simp only [ScalarExpr.reads, Finset.mem_union] at h
    rcases h with ha | hb
    · exact Finset.mem_union_left _ (iha ha)
    · exact Finset.mem_union_right _ (ihb hb)
  | greatest a b iha ihb =>
    simp only [ScalarExpr.reads, Finset.mem_union] at h
    rcases h with ha | hb
    · exact Finset.mem_union_left _ (iha ha)
    · exact Finset.mem_union_right _ (ihb hb)
  | ifLe a b whenLe otherwise iha ihb ihw iho =>
    simp only [ScalarExpr.reads, Finset.mem_union] at h
    rcases h with ((ha | hb) | hw) | ho
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (iha ha)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (ihb hb)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (ihw hw))
    · exact Finset.mem_union_right _ (iho ho)
  | round _ _ a iha => exact iha h

/-- **Locality at the grain of one expression.** Two environments that agree on every cause input
an expression reads give the same value on any list of legs. -/
theorem Expr.eval_eq_of_agree {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (e : Expr ι κ) (env₁ env₂ : ι → ℚ) (legs : List (κ → ℚ))
    (h : ∀ i ∈ e.reads, env₁ i = env₂ i) :
    e.eval env₁ legs = e.eval env₂ legs := by
  induction e with
  | const _ => rfl
  | input name =>
    exact h name (Finset.mem_singleton_self name)
  | add a b iha ihb =>
    simp only [Expr.eval]
    rw [iha (fun i hi => h i (Finset.mem_union_left _ hi)),
        ihb (fun i hi => h i (Finset.mem_union_right _ hi))]
  | mul a b iha ihb =>
    simp only [Expr.eval]
    rw [iha (fun i hi => h i (Finset.mem_union_left _ hi)),
        ihb (fun i hi => h i (Finset.mem_union_right _ hi))]
  | neg a iha =>
    simp only [Expr.eval]
    rw [iha h]
  | divOr a b otherwise iha ihb iho =>
    simp only [Expr.eval]
    have ha := iha (fun i hi => h i (Finset.mem_union_left _ (Finset.mem_union_left _ hi)))
    have hb := ihb (fun i hi => h i (Finset.mem_union_left _ (Finset.mem_union_right _ hi)))
    have ho := iho (fun i hi => h i (Finset.mem_union_right _ hi))
    rw [ha, hb, ho]
  | least a b iha ihb =>
    simp only [Expr.eval]
    rw [iha (fun i hi => h i (Finset.mem_union_left _ hi)),
        ihb (fun i hi => h i (Finset.mem_union_right _ hi))]
  | greatest a b iha ihb =>
    simp only [Expr.eval]
    rw [iha (fun i hi => h i (Finset.mem_union_left _ hi)),
        ihb (fun i hi => h i (Finset.mem_union_right _ hi))]
  | ifLe a b whenLe otherwise iha ihb ihw iho =>
    simp only [Expr.eval]
    have ha := iha (fun i hi => h i (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hi))))
    have hb := ihb (fun i hi => h i (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hi))))
    have hw := ihw (fun i hi => h i (Finset.mem_union_left _ (Finset.mem_union_right _ hi)))
    have ho := iho (fun i hi => h i (Finset.mem_union_right _ hi))
    rw [ha, hb, hw, ho]
  | round mode quantum a iha =>
    simp only [Expr.eval]
    rw [iha h]
  | overLegs combine emptyValue body =>
    simp only [Expr.eval]
    congr 1
    apply List.map_congr_left
    intro legEnv _
    apply ScalarExpr.eval_eq_of_agree
    intro x hx
    cases x with
    | inl i => exact h i (ScalarExpr.mem_outerReads_of_mem_reads body i hx)
    | inr l => rfl

/-- Changing one cause input that `e` does not read leaves `e.eval` unchanged. -/
theorem Expr.eval_eq_of_not_reads {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (e : Expr ι κ) (env : ι → ℚ) (legs : List (κ → ℚ)) (i : ι) (v : ℚ) (hi : i ∉ e.reads) :
    e.eval (Function.update env i v) legs = e.eval env legs := by
  apply Expr.eval_eq_of_agree
  intro j hj
  have hne : j ≠ i := fun heq => hi (heq ▸ hj)
  exact Function.update_of_ne hne v env

/-- Two leg lists of equal length that agree on every leg input `e` reads give the same value. -/
theorem Expr.eval_eq_of_legs_agree {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (e : Expr ι κ) (env : ι → ℚ) (legs₁ legs₂ : List (κ → ℚ))
    (h : List.Forall₂ (fun f g => ∀ l ∈ e.readsLeg, f l = g l) legs₁ legs₂) :
    e.eval env legs₁ = e.eval env legs₂ := by
  induction e with
  | const _ => rfl
  | input _ => rfl
  | add a b iha ihb =>
    simp only [Expr.eval]
    rw [iha (h.imp fun _ _ hf l hl => hf l (Finset.mem_union_left _ hl)),
        ihb (h.imp fun _ _ hf l hl => hf l (Finset.mem_union_right _ hl))]
  | mul a b iha ihb =>
    simp only [Expr.eval]
    rw [iha (h.imp fun _ _ hf l hl => hf l (Finset.mem_union_left _ hl)),
        ihb (h.imp fun _ _ hf l hl => hf l (Finset.mem_union_right _ hl))]
  | neg a iha =>
    simp only [Expr.eval]
    rw [iha h]
  | divOr a b otherwise iha ihb iho =>
    simp only [Expr.eval]
    have ha := iha (h.imp fun _ _ hf l hl => hf l (Finset.mem_union_left _ (Finset.mem_union_left _ hl)))
    have hb := ihb (h.imp fun _ _ hf l hl => hf l (Finset.mem_union_left _ (Finset.mem_union_right _ hl)))
    have ho := iho (h.imp fun _ _ hf l hl => hf l (Finset.mem_union_right _ hl))
    rw [ha, hb, ho]
  | least a b iha ihb =>
    simp only [Expr.eval]
    rw [iha (h.imp fun _ _ hf l hl => hf l (Finset.mem_union_left _ hl)),
        ihb (h.imp fun _ _ hf l hl => hf l (Finset.mem_union_right _ hl))]
  | greatest a b iha ihb =>
    simp only [Expr.eval]
    rw [iha (h.imp fun _ _ hf l hl => hf l (Finset.mem_union_left _ hl)),
        ihb (h.imp fun _ _ hf l hl => hf l (Finset.mem_union_right _ hl))]
  | ifLe a b whenLe otherwise iha ihb ihw iho =>
    simp only [Expr.eval]
    have ha := iha (h.imp fun _ _ hf l hl => hf l (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hl))))
    have hb := ihb (h.imp fun _ _ hf l hl => hf l (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hl))))
    have hw := ihw (h.imp fun _ _ hf l hl => hf l (Finset.mem_union_left _ (Finset.mem_union_right _ hl)))
    have ho := iho (h.imp fun _ _ hf l hl => hf l (Finset.mem_union_right _ hl))
    rw [ha, hb, hw, ho]
  | round mode quantum a iha =>
    simp only [Expr.eval]
    rw [iha h]
  | overLegs combine emptyValue body =>
    simp only [Expr.eval]
    congr 1
    induction h with
    | nil => rfl
    | cons hf _ ih =>
      simp only [List.map_cons, ih, List.cons.injEq, and_true]
      apply ScalarExpr.eval_eq_of_agree
      intro x hx
      cases x with
      | inl i => rfl
      | inr l => exact hf l (ScalarExpr.mem_legReads_of_mem_reads body l hx)

end World
end SemArb
