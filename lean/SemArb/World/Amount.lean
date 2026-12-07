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

/-! ## 6. Universal keeper balance-alignment posting law and partition supremum -/

/-- Exact parameters of a balance-aligned per-fill keeper posting law on an atomic quantity grid:
- `rawFee p q`: exact per-fill raw fee expression as a function of price `p` and fill quantity `q`,
  homogeneous of degree 1 in quantity (`rawFee p (m * q) = m * rawFee p q` — satisfied by linear
  per-contract fees, quadratic binary fees `coeff * q * p * (1 - p)`, tiered series multipliers,
  and combo fees);
- `feeMicroQuantum`: per-fill trade-fee upward rounding quantum (e.g. `$0.000001`);
- `alignQuantum`: per-fill balance-alignment upward debit quantum (e.g. `$0.0001`);
- `minFillQty`: minimum admissible fractional fill size (`1 / 100` on fractional listings, `1` on
  integer listings). -/
structure KeeperPostingLaw where
  rawFee : ℚ → ℚ → ℚ
  rawFee_homog_qty : ∀ (m : ℕ) (p q : ℚ), rawFee p ((m : ℚ) * q) = (m : ℚ) * rawFee p q
  feeMicroQuantum : Quantum
  alignQuantum : Quantum
  minFillQty : ℚ
  minFillQty_pos : 0 < minFillQty

/-- Exact raw quadratic fee for quantity `q` at YES price `p` (one venue family instance). -/
def quadraticRawFee (coeff p q : ℚ) : ℚ :=
  coeff * q * p * (1 - p)

/-- Exact raw linear per-contract fee `rate * q` (e.g. ForecastEx `$0.01/ct`, CME `$0.02/ct`). -/
def linearRawFee (rate _p q : ℚ) : ℚ :=
  rate * q

/-- Quadratic binary-contract instance of `KeeperPostingLaw`. -/
def KeeperPostingLaw.ofQuadratic (coeff : ℚ) (feeMicroQuantum alignQuantum : Quantum)
    (minFillQty : ℚ) (minFillQty_pos : 0 < minFillQty) : KeeperPostingLaw where
  rawFee := quadraticRawFee coeff
  rawFee_homog_qty := fun m p q => by unfold quadraticRawFee; ring
  feeMicroQuantum := feeMicroQuantum
  alignQuantum := alignQuantum
  minFillQty := minFillQty
  minFillQty_pos := minFillQty_pos

/-- Linear per-contract instance of `KeeperPostingLaw`. -/
def KeeperPostingLaw.ofLinear (rate : ℚ) (feeMicroQuantum alignQuantum : Quantum)
    (minFillQty : ℚ) (minFillQty_pos : 0 < minFillQty) : KeeperPostingLaw where
  rawFee := linearRawFee rate
  rawFee_homog_qty := fun m p q => by unfold linearRawFee; ring
  feeMicroQuantum := feeMicroQuantum
  alignQuantum := alignQuantum
  minFillQty := minFillQty
  minFillQty_pos := minFillQty_pos

/-- Exact aligned cash debit posted by the keeper for one fill of quantity `q`, unit outlay `u`,
and price `p`: `ceil_align(q * u + ceil_micro(rawFee p q))`. -/
def KeeperPostingLaw.fillAlignedDebit (law : KeeperPostingLaw) (u p q : ℚ) : ℚ :=
  Rounding.up.apply law.alignQuantum
    (q * u + Rounding.up.apply law.feeMicroQuantum (law.rawFee p q))

/-- Exact atomic-fill aligned debit for one `minFillQty` fill. -/
def KeeperPostingLaw.atomicFillDebit (law : KeeperPostingLaw) (u p : ℚ) : ℚ :=
  law.fillAlignedDebit u p law.minFillQty

/-- Exact partition supremum over `N` atomic fills (`N * atomicFillDebit`). -/
def KeeperPostingLaw.worstPartitionDebit (law : KeeperPostingLaw) (u p : ℚ) (nAtomic : ℕ) : ℚ :=
  (nAtomic : ℚ) * law.atomicFillDebit u p

/-- Ceiling rounding is monotone (`x ≤ y → round_up q x ≤ round_up q y`). -/
theorem roundUp_mono (q : Quantum) {x y : ℚ} (hxy : x ≤ y) :
    Rounding.up.apply q x ≤ Rounding.up.apply q y := by
  simp only [Rounding.apply, Rounding.steps]
  have hdiv : x / q.val ≤ y / q.val := div_le_div_of_nonneg_right hxy (le_of_lt q.pos)
  have hceil : ((⌈x / q.val⌉ : ℤ) : ℚ) ≤ ((⌈y / q.val⌉ : ℤ) : ℚ) := by
    exact_mod_cast Int.ceil_mono hdiv
  exact mul_le_mul_of_nonneg_left hceil (le_of_lt q.pos)

/-- Ceiling rounding is subadditive for natural multiples (`round_up q (m * x) ≤ m * round_up q x`). -/
theorem roundUp_nat_mul_le (q : Quantum) (m : ℕ) (x : ℚ) :
    Rounding.up.apply q ((m : ℚ) * x) ≤ (m : ℚ) * Rounding.up.apply q x := by
  simp only [Rounding.apply, Rounding.steps]
  have hstep : 0 < q.val := q.pos
  have h1 : x / q.val ≤ ((⌈x / q.val⌉ : ℤ) : ℚ) := Int.le_ceil _
  have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
  have hmul : (m : ℚ) * x / q.val ≤ (((m : ℤ) * ⌈x / q.val⌉ : ℤ) : ℚ) := by
    rw [mul_div_assoc]
    have := mul_le_mul_of_nonneg_left h1 hm
    simpa [Int.cast_mul, Int.cast_natCast] using this
  have hceil : ⌈(m : ℚ) * x / q.val⌉ ≤ (m : ℤ) * ⌈x / q.val⌉ := Int.ceil_le.mpr hmul
  have hcast : ((⌈(m : ℚ) * x / q.val⌉ : ℤ) : ℚ) ≤ (m : ℚ) * ((⌈x / q.val⌉ : ℤ) : ℚ) := by
    exact_mod_cast hceil
  calc
    q.val * ((⌈(m : ℚ) * x / q.val⌉ : ℤ) : ℚ)
        ≤ q.val * ((m : ℚ) * ((⌈x / q.val⌉ : ℤ) : ℚ)) :=
          mul_le_mul_of_nonneg_left hcast (le_of_lt hstep)
    _ = (m : ℚ) * (q.val * ((⌈x / q.val⌉ : ℤ) : ℚ)) := by ring

/-- Adding a natural multiple of `q.val` commutes exactly with ceiling rounding. -/
theorem roundUp_add_nat_mul (q : Quantum) (x : ℚ) (k : ℕ) :
    Rounding.up.apply q (x + (k : ℚ) * q.val) = Rounding.up.apply q x + (k : ℚ) * q.val := by
  simp only [Rounding.apply, Rounding.steps]
  have hne : q.val ≠ 0 := ne_of_gt q.pos
  have hdiv : (x + (k : ℚ) * q.val) / q.val = x / q.val + (k : ℤ) := by
    rw [add_div, mul_div_cancel_right₀ _ hne]
    simp
  rw [hdiv, Int.ceil_add_intCast]
  push_cast
  ring

/-- **Single-fill subadditivity (general degree-1 quantity-homogeneous fees):** Any fill of
`m * minFillQty` contracts has aligned balance debit at most `m * atomicFillDebit`. -/
theorem KeeperPostingLaw.fillAlignedDebit_le_mul_atomic
    (law : KeeperPostingLaw) (u p : ℚ) (m : ℕ) :
    law.fillAlignedDebit u p ((m : ℚ) * law.minFillQty) ≤
      (m : ℚ) * law.atomicFillDebit u p := by
  unfold KeeperPostingLaw.fillAlignedDebit KeeperPostingLaw.atomicFillDebit
  have hraw :
      law.rawFee p ((m : ℚ) * law.minFillQty) =
        (m : ℚ) * law.rawFee p law.minFillQty :=
    law.rawFee_homog_qty m p law.minFillQty
  have hfee :
      Rounding.up.apply law.feeMicroQuantum
          (law.rawFee p ((m : ℚ) * law.minFillQty)) ≤
        (m : ℚ) * Rounding.up.apply law.feeMicroQuantum
          (law.rawFee p law.minFillQty) := by
    rw [hraw]
    exact roundUp_nat_mul_le law.feeMicroQuantum m _
  have hinner :
      (m : ℚ) * law.minFillQty * u +
          Rounding.up.apply law.feeMicroQuantum
            (law.rawFee p ((m : ℚ) * law.minFillQty)) ≤
        (m : ℚ) * (law.minFillQty * u +
          Rounding.up.apply law.feeMicroQuantum
            (law.rawFee p law.minFillQty)) := by
    linarith
  calc
    Rounding.up.apply law.alignQuantum
        ((m : ℚ) * law.minFillQty * u +
          Rounding.up.apply law.feeMicroQuantum
            (law.rawFee p ((m : ℚ) * law.minFillQty)))
        ≤ Rounding.up.apply law.alignQuantum
            ((m : ℚ) * (law.minFillQty * u +
              Rounding.up.apply law.feeMicroQuantum
                (law.rawFee p law.minFillQty))) :=
          roundUp_mono law.alignQuantum hinner
    _ ≤ (m : ℚ) * Rounding.up.apply law.alignQuantum
            (law.minFillQty * u +
              Rounding.up.apply law.feeMicroQuantum
                (law.rawFee p law.minFillQty)) :=
          roundUp_nat_mul_le law.alignQuantum m _

/-- **Universal partition supremum theorem (`partition_debit_sum_le`):** Across EVERY finite fill
partition `[m₁, ..., mₖ]` of `N = ∑ mᵢ` atomic grid units, for ANY degree-1 quantity-homogeneous
fee law with upward micro-fee and balance-alignment rounding, total balance-aligned debits NEVER
exceed `worstPartitionDebit u p N` (and equality holds at the `N`-fill atomic partition!). -/
theorem KeeperPostingLaw.partition_debit_sum_le
    (law : KeeperPostingLaw) (u p : ℚ) (parts : List ℕ) :
    (parts.map (fun (m : ℕ) => law.fillAlignedDebit u p ((m : ℚ) * law.minFillQty))).sum ≤
      law.worstPartitionDebit u p parts.sum := by
  induction parts with
  | nil =>
    simp [KeeperPostingLaw.worstPartitionDebit]
  | cons m ms ih =>
    simp only [List.map_cons, List.sum_cons, KeeperPostingLaw.worstPartitionDebit, Nat.cast_add]
    have hhead := law.fillAlignedDebit_le_mul_atomic u p m
    have htail :
        (ms.map (fun (k : ℕ) => law.fillAlignedDebit u p ((k : ℚ) * law.minFillQty))).sum ≤
          (ms.sum : ℚ) * law.atomicFillDebit u p := ih
    linarith

/-- **Universal grid price-improvement monotonicity (BUY):** For any `KeeperPostingLaw` whose raw
fee increases by at most the outlay saved `q * (p - p')` when price improves from `p` to `p'`,
and whenever `q * (p - p')` is a natural multiple of `feeMicroQuantum`, `fillAlignedDebit` never
increases. -/
theorem KeeperPostingLaw.buy_fillAlignedDebit_mono_on_grid
    (law : KeeperPostingLaw) {p' p q : ℚ}
    (hlip : law.rawFee p' q ≤ law.rawFee p q + q * (p - p'))
    (k : ℕ) (hgrid : q * (p - p') = (k : ℚ) * law.feeMicroQuantum.val) :
    law.fillAlignedDebit p' p' q ≤ law.fillAlignedDebit p p q := by
  unfold KeeperPostingLaw.fillAlignedDebit
  apply roundUp_mono law.alignQuantum
  have hraw : law.rawFee p' q ≤ law.rawFee p q + (k : ℚ) * law.feeMicroQuantum.val := by
    linarith
  have hfee :
      Rounding.up.apply law.feeMicroQuantum (law.rawFee p' q) ≤
        Rounding.up.apply law.feeMicroQuantum (law.rawFee p q) + (k : ℚ) * law.feeMicroQuantum.val := by
    calc
      Rounding.up.apply law.feeMicroQuantum (law.rawFee p' q)
          ≤ Rounding.up.apply law.feeMicroQuantum
              (law.rawFee p q + (k : ℚ) * law.feeMicroQuantum.val) :=
            roundUp_mono law.feeMicroQuantum hraw
      _ = Rounding.up.apply law.feeMicroQuantum (law.rawFee p q) +
            (k : ℚ) * law.feeMicroQuantum.val :=
            roundUp_add_nat_mul law.feeMicroQuantum _ k
  linarith

/-- **Universal grid price-improvement monotonicity (SELL):** For any `KeeperPostingLaw` whose raw
fee increases by at most the outlay saved `q * (p' - p)` when YES price improves from `p` to `p'`,
and whenever `q * (p' - p)` is a natural multiple of `feeMicroQuantum`, `fillAlignedDebit` never
increases. -/
theorem KeeperPostingLaw.sell_fillAlignedDebit_anti_on_grid
    (law : KeeperPostingLaw) {p p' q : ℚ}
    (hlip : law.rawFee p' q ≤ law.rawFee p q + q * (p' - p))
    (k : ℕ) (hgrid : q * (p' - p) = (k : ℚ) * law.feeMicroQuantum.val) :
    law.fillAlignedDebit (1 - p') p' q ≤ law.fillAlignedDebit (1 - p) p q := by
  unfold KeeperPostingLaw.fillAlignedDebit
  apply roundUp_mono law.alignQuantum
  have hraw : law.rawFee p' q ≤ law.rawFee p q + (k : ℚ) * law.feeMicroQuantum.val := by
    linarith
  have hfee :
      Rounding.up.apply law.feeMicroQuantum (law.rawFee p' q) ≤
        Rounding.up.apply law.feeMicroQuantum (law.rawFee p q) + (k : ℚ) * law.feeMicroQuantum.val := by
    calc
      Rounding.up.apply law.feeMicroQuantum (law.rawFee p' q)
          ≤ Rounding.up.apply law.feeMicroQuantum
              (law.rawFee p q + (k : ℚ) * law.feeMicroQuantum.val) :=
            roundUp_mono law.feeMicroQuantum hraw
      _ = Rounding.up.apply law.feeMicroQuantum (law.rawFee p q) +
            (k : ℚ) * law.feeMicroQuantum.val :=
            roundUp_add_nat_mul law.feeMicroQuantum _ k
  linarith

/-- **Universal heterogeneous (multi-price, multi-fill) supremum theorem (BUY):** Across EVERY
reachable sequence of fills `[(m₁, p₁), ..., (mₖ, pₖ)]` satisfying the fee-Lipschitz and grid
hypotheses, total balance-aligned debits NEVER exceed `worstPartitionDebit p p (∑ mᵢ)`. -/
theorem KeeperPostingLaw.buy_heterogeneous_fills_debit_sum_le
    (law : KeeperPostingLaw) {p : ℚ}
    (fills : List (ℕ × ℚ))
    (hfills : ∀ f ∈ fills,
      law.rawFee f.2 ((f.1 : ℚ) * law.minFillQty) ≤
        law.rawFee p ((f.1 : ℚ) * law.minFillQty) + ((f.1 : ℚ) * law.minFillQty) * (p - f.2) ∧
      ∃ k : ℕ, ((f.1 : ℚ) * law.minFillQty) * (p - f.2) = (k : ℚ) * law.feeMicroQuantum.val) :
    (fills.map (fun (f : ℕ × ℚ) => law.fillAlignedDebit f.2 f.2 ((f.1 : ℚ) * law.minFillQty))).sum ≤
      law.worstPartitionDebit p p (fills.map Prod.fst).sum := by
  induction fills with
  | nil =>
    simp [KeeperPostingLaw.worstPartitionDebit]
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons, KeeperPostingLaw.worstPartitionDebit, Nat.cast_add]
    obtain ⟨hlip, k, hgrid⟩ := hfills f (List.mem_cons_self ..)
    have hprice := law.buy_fillAlignedDebit_mono_on_grid hlip k hgrid
    have hpart := law.fillAlignedDebit_le_mul_atomic p p f.1
    have htail := ih (fun g hg => hfills g (List.mem_cons_of_mem f hg))
    unfold KeeperPostingLaw.worstPartitionDebit at htail
    linarith

/-- **Universal heterogeneous (multi-price, multi-fill) supremum theorem (SELL):** Across EVERY
reachable sequence of fills `[(m₁, p₁), ..., (mₖ, pₖ)]` satisfying the fee-Lipschitz and grid
hypotheses, total balance-aligned debits NEVER exceed `worstPartitionDebit (1 - p) p (∑ mᵢ)`. -/
theorem KeeperPostingLaw.sell_heterogeneous_fills_debit_sum_le
    (law : KeeperPostingLaw) {p : ℚ}
    (fills : List (ℕ × ℚ))
    (hfills : ∀ f ∈ fills,
      law.rawFee f.2 ((f.1 : ℚ) * law.minFillQty) ≤
        law.rawFee p ((f.1 : ℚ) * law.minFillQty) + ((f.1 : ℚ) * law.minFillQty) * (f.2 - p) ∧
      ∃ k : ℕ, ((f.1 : ℚ) * law.minFillQty) * (f.2 - p) = (k : ℚ) * law.feeMicroQuantum.val) :
    (fills.map (fun (f : ℕ × ℚ) => law.fillAlignedDebit (1 - f.2) f.2 ((f.1 : ℚ) * law.minFillQty))).sum ≤
      law.worstPartitionDebit (1 - p) p (fills.map Prod.fst).sum := by
  induction fills with
  | nil =>
    simp [KeeperPostingLaw.worstPartitionDebit]
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons, KeeperPostingLaw.worstPartitionDebit, Nat.cast_add]
    obtain ⟨hlip, k, hgrid⟩ := hfills f (List.mem_cons_self ..)
    have hprice := law.sell_fillAlignedDebit_anti_on_grid hlip k hgrid
    have hpart := law.fillAlignedDebit_le_mul_atomic (1 - p) p f.1
    have htail := ih (fun g hg => hfills g (List.mem_cons_of_mem f hg))
    unfold KeeperPostingLaw.worstPartitionDebit at htail
    linarith

/-! ### Specialized instances: quadratic binary fees & linear per-contract fees -/

/-- **Quadratic Lipschitz bound (BUY, `0 ≤ coeff ≤ 1`):** Filling a BUY order at `p' ≤ p ≤ 1`
never increases `quadraticRawFee` by more than the outlay saved `q * (p - p')`. -/
theorem quadraticRawFee_buy_lip
    {coeff p' p q : ℚ} (hc0 : 0 ≤ coeff) (hc1 : coeff ≤ 1)
    (hq : 0 ≤ q) (hp1 : p ≤ 1) (hle : p' ≤ p) :
    quadraticRawFee coeff p' q ≤ quadraticRawFee coeff p q + q * (p - p') := by
  unfold quadraticRawFee
  have hdp : 0 ≤ p - p' := sub_nonneg.mpr hle
  have hdiff :
      coeff * q * p' * (1 - p') - coeff * q * p * (1 - p) =
        coeff * (q * (p - p')) * (p + p' - 1) := by ring
  have hqp : 0 ≤ q * (p - p') := mul_nonneg hq hdp
  have h1 : p + p' - 1 ≤ 1 := by linarith
  have h2 : coeff * (p + p' - 1) ≤ 1 := by nlinarith
  nlinarith

/-- **Quadratic Lipschitz bound (SELL, `0 ≤ coeff ≤ 1`):** Filling a SELL order at `0 ≤ p ≤ p'`
never increases `quadraticRawFee` by more than the outlay saved `q * (p' - p)`. -/
theorem quadraticRawFee_sell_lip
    {coeff p p' q : ℚ} (hc0 : 0 ≤ coeff) (hc1 : coeff ≤ 1)
    (hq : 0 ≤ q) (hp0 : 0 ≤ p) (hle : p ≤ p') :
    quadraticRawFee coeff p' q ≤ quadraticRawFee coeff p q + q * (p' - p) := by
  unfold quadraticRawFee
  have hdp : 0 ≤ p' - p := sub_nonneg.mpr hle
  have hdiff :
      coeff * q * p' * (1 - p') - coeff * q * p * (1 - p) =
        coeff * (q * (p' - p)) * (1 - p - p') := by ring
  have hqp : 0 ≤ q * (p' - p) := mul_nonneg hq hdp
  have h1 : 1 - p - p' ≤ 1 := by linarith
  have h2 : coeff * (1 - p - p') ≤ 1 := by nlinarith
  nlinarith

/-- **Price-improvement monotonicity (BUY, quadratic `0 ≤ coeff ≤ 1`).** -/
theorem buy_outlay_plus_raw_fee_mono
    {coeff p' p q : ℚ} (hc0 : 0 ≤ coeff) (hc1 : coeff ≤ 1)
    (hq : 0 ≤ q) (_hp'0 : 0 ≤ p') (hp1 : p ≤ 1) (hle : p' ≤ p) :
    q * p' + quadraticRawFee coeff p' q ≤ q * p + quadraticRawFee coeff p q := by
  have := quadraticRawFee_buy_lip hc0 hc1 hq hp1 hle
  linarith

/-- **Price-improvement monotonicity (SELL, quadratic `0 ≤ coeff ≤ 1`).** -/
theorem sell_outlay_plus_raw_fee_anti
    {coeff p p' q : ℚ} (hc0 : 0 ≤ coeff) (hc1 : coeff ≤ 1)
    (hq : 0 ≤ q) (hp0 : 0 ≤ p) (_hp'1 : p' ≤ 1) (hle : p ≤ p') :
    q * (1 - p') + quadraticRawFee coeff p' q ≤ q * (1 - p) + quadraticRawFee coeff p q := by
  have := quadraticRawFee_sell_lip hc0 hc1 hq hp0 hle
  linarith

/-- **Linear per-contract Lipschitz bound (BUY/SELL):** A constant per-contract fee `rate * q`
satisfies the price-improvement Lipschitz bound trivially for any improved price. -/
theorem linearRawFee_price_lip {rate p₁ p₂ q : ℚ} (hq : 0 ≤ q) (hdp : 0 ≤ p₂ - p₁) :
    linearRawFee rate p₁ q ≤ linearRawFee rate p₂ q + q * (p₂ - p₁) := by
  unfold linearRawFee
  have : 0 ≤ q * (p₂ - p₁) := mul_nonneg hq hdp
  linarith

/-- **Closing witness (`sierra-prelive-c791237` §3):** On Kalshi's direct-member quadratic posting
law (`coeff = 0.07`, microdollar fee `$0.000001`, `$0.0001` alignment, `0.01`-ct grid), buying `2`
contracts at `$0.981` (`200` atomic `0.01`-ct fills) has exact partition supremum `$1.9800`
(`198 / 100`). -/
theorem kalshi_0981_200_fills_exact :
    let law := KeeperPostingLaw.ofQuadratic (7 / 100)
      ⟨1 / 1000000, by norm_num⟩ ⟨1 / 10000, by norm_num⟩ (1 / 100) (by norm_num)
    law.worstPartitionDebit (981 / 1000) (981 / 1000) 200 = 198 / 100 := by
  dsimp only [KeeperPostingLaw.ofQuadratic, KeeperPostingLaw.worstPartitionDebit,
    KeeperPostingLaw.atomicFillDebit, KeeperPostingLaw.fillAlignedDebit,
    quadraticRawFee, Rounding.apply, Rounding.steps]
  have h1 : ⌈(7 / 100 * (1 / 100) * (981 / 1000) * (1 - 981 / 1000) : ℚ) / (1 / 1000000)⌉ = 14 := by
    rw [Int.ceil_eq_iff]
    norm_num
  rw [h1]
  have h2 : ⌈((1 / 100 : ℚ) * (981 / 1000) + (1 / 1000000) * ((14 : ℤ) : ℚ)) / (1 / 10000)⌉ = 99 := by
    rw [Int.ceil_eq_iff]
    norm_num
  rw [h2]
  norm_num

end World
end SemArb
