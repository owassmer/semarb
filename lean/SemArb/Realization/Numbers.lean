import SemArb.Realization.NumbersQ
import SemArb.World.Amount

/-!
# Realization.Numbers: Complete Aeneas refinement proofs for `rust/exact` (`num`, `amount`)

Links the fallback-free Charon + Aeneas `--release` model (`Exact.Types`, `Exact.Funs`) directly
to `SemArb.World.Amount`, `ℕ`, `ℤ`, and `ℚ` across EVERY arithmetic, rounding, leg-combination,
and generic expression-evaluation function:

1. **`SemArb.Realization.NumbersMag`:** `split_u128`, `join_u128`, `and_then`, `zeros`,
   `radix_complement`, `Mag::{zero, one, from_u64, from_u128, from_limbs, is_zero, is_one,
   is_even, limb_len, limb_at, clone, compare, add, difference, minus, twice_plus, mul, div_rem}`,
   `PosMag::{one, from_u64, from_mag, as_mag, into_mag, is_one, clone, compare, mul, plus}`,
   `Int::{of, is_even, plus, plus_one, compare, clone}`, `descend`, and `PosQ.of` (lowest-terms
   `Nat.Coprime` via Bezout invariant `a * e = b * c + 1`).
2. **`SemArb.Realization.NumbersQ`:** `Sign::{flip, times, clone}`, `PosQ::{whole, one,
   unit_fraction, numer, denom, reciprocal, times, compare, to_q, clone}`, `Int.to_q`,
   `int_over`, and `Q::{clone, zero, one, from_u64, from_ratio, from_u64_ratio, is_zero,
   is_positive, is_negative, neg, abs, compare, min, max, scaled, over, mul, add, sub, floored}`.
3. **`SemArb.Realization.Numbers` (this file):**
   - `Rounding.{goes_up, apply}` for ALL four modes (`Down`, `Up`, `HalfUp`, `HalfEven`) matching
     `SemArb.World.Rounding.apply` (zero division fallback — `PosQ` is positive by type!);
   - `LegCombine.{step, fold}` for ALL four combinators (`Sum`, `Product`, `Least`, `Greatest`)
     matching `SemArb.World.LegCombine.fold`;
   - Generic `ScalarExpr.eval` over any `amount.Inputs E I` matching `SemArb.World.ScalarExpr.eval`;
   - Generic `Expr.eval` (including `OverLegs`) over any `amount.Inputs E I` and `amount.Inputs L K`
     matching `SemArb.World.Expr.eval`.

Zero `sorryAx`, zero fallbacks, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

set_option autoImplicit false

namespace SemArb
namespace Realization
namespace Numbers

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact

/-! ## 1. Abstractions and invariants for `amount` types -/

/-- Abstraction of `exact::amount::Rounding` into `SemArb.World.Rounding`. -/
def absRounding : amount.Rounding → SemArb.World.Rounding
  | .Down => .down
  | .Up => .up
  | .HalfUp => .halfUp
  | .HalfEven => .halfEven

/-- Abstraction of `exact::amount::LegCombine` into `SemArb.World.LegCombine`. -/
def absLegCombine : amount.LegCombine → SemArb.World.LegCombine
  | .Sum => .sum
  | .Product => .product
  | .Least => .least
  | .Greatest => .greatest

/-- Lift a well-formed `exact::num::PosQ` to `SemArb.World.Quantum`. -/
def absQuantum (pq : num.PosQ) (hwf : PosQWF pq) : SemArb.World.Quantum :=
  ⟨absPosQ pq, absPosQ_pos pq hwf⟩

/-- Lift `exact::amount::Scoped I K` into `I ⊕ K`. -/
def absScoped {I K : Type} : amount.Scoped I K → I ⊕ K
  | .Outer i => .inl i
  | .Leg k => .inr k

/-- Refinement relation for any `exact::amount::Inputs E I` environment into `absEnv : I → ℚ`
with every lookup well-formed and bounded by `B` limbs. -/
def InputsRefines {I E : Type} (inst : amount.Inputs E I) (env : E)
    (absEnv : I → ℚ) (B : Nat) : Prop :=
  ∀ i : I, inst.value env i ⦃ q => absQ q = absEnv i ∧ QWF q ∧ qLimbs q ≤ B ⦄

/-- Well-formedness of every embedded constant and rounding quantum inside `amount.ScalarExpr I`. -/
def ScalarExprWF {I : Type} : amount.ScalarExpr I → Prop
  | .Const q => QWF q
  | .Input _ => True
  | .Add a b | .Mul a b | .Least a b | .Greatest a b =>
    ScalarExprWF a ∧ ScalarExprWF b
  | .Neg a => ScalarExprWF a
  | .DivOr a b o => ScalarExprWF a ∧ ScalarExprWF b ∧ ScalarExprWF o
  | .IfLe a b y n =>
    ScalarExprWF a ∧ ScalarExprWF b ∧ ScalarExprWF y ∧ ScalarExprWF n
  | .Round _ qm a => PosQWF qm ∧ ScalarExprWF a

/-- Lift a well-formed `amount.ScalarExpr I` into `SemArb.World.ScalarExpr I'` along `mapIn`. -/
def absScalarExpr {I I' : Type} (mapIn : I → I') :
    (e : amount.ScalarExpr I) → ScalarExprWF e → SemArb.World.ScalarExpr I'
  | .Const q, _ => .const (absQ q)
  | .Input i, _ => .input (mapIn i)
  | .Add a b, h => .add (absScalarExpr mapIn a h.1) (absScalarExpr mapIn b h.2)
  | .Mul a b, h => .mul (absScalarExpr mapIn a h.1) (absScalarExpr mapIn b h.2)
  | .Neg a, h => .neg (absScalarExpr mapIn a h)
  | .DivOr a b o, h =>
    .divOr (absScalarExpr mapIn a h.1) (absScalarExpr mapIn b h.2.1) (absScalarExpr mapIn o h.2.2)
  | .Least a b, h => .least (absScalarExpr mapIn a h.1) (absScalarExpr mapIn b h.2)
  | .Greatest a b, h => .greatest (absScalarExpr mapIn a h.1) (absScalarExpr mapIn b h.2)
  | .IfLe a b y n, h =>
    .ifLe (absScalarExpr mapIn a h.1) (absScalarExpr mapIn b h.2.1)
      (absScalarExpr mapIn y h.2.2.1) (absScalarExpr mapIn n h.2.2.2)
  | .Round mode qm a, h =>
    .round (absRounding mode) (absQuantum qm h.1) (absScalarExpr mapIn a h.2)

/-- Well-formedness of every embedded constant, quantum, and leg body inside `amount.Expr I K`. -/
def ExprWF {I K : Type} : amount.Expr I K → Prop
  | .Const q => QWF q
  | .Input _ => True
  | .Add a b | .Mul a b | .Least a b | .Greatest a b => ExprWF a ∧ ExprWF b
  | .Neg a => ExprWF a
  | .DivOr a b o => ExprWF a ∧ ExprWF b ∧ ExprWF o
  | .IfLe a b y n => ExprWF a ∧ ExprWF b ∧ ExprWF y ∧ ExprWF n
  | .Round _ qm a => PosQWF qm ∧ ExprWF a
  | .OverLegs _ empty body => QWF empty ∧ ScalarExprWF body

/-- Lift a well-formed `amount.Expr I K` into `SemArb.World.Expr I K`. -/
def absExpr {I K : Type} : (e : amount.Expr I K) → ExprWF e → SemArb.World.Expr I K
  | .Const q, _ => .const (absQ q)
  | .Input i, _ => .input i
  | .Add a b, h => .add (absExpr a h.1) (absExpr b h.2)
  | .Mul a b, h => .mul (absExpr a h.1) (absExpr b h.2)
  | .Neg a, h => .neg (absExpr a h)
  | .DivOr a b o, h => .divOr (absExpr a h.1) (absExpr b h.2.1) (absExpr o h.2.2)
  | .Least a b, h => .least (absExpr a h.1) (absExpr b h.2)
  | .Greatest a b, h => .greatest (absExpr a h.1) (absExpr b h.2)
  | .IfLe a b y n, h =>
    .ifLe (absExpr a h.1) (absExpr b h.2.1) (absExpr y h.2.2.1) (absExpr n h.2.2.2)
  | .Round mode qm a, h => .round (absRounding mode) (absQuantum qm h.1) (absExpr a h.2)
  | .OverLegs comb empty body, h =>
    .overLegs (absLegCombine comb) (absQ empty) (absScalarExpr absScoped body h.2)

/-! ## 2. Complete `Rounding.{goes_up, apply}` refinement across ALL four modes -/

theorem rounding_goes_up_spec (mode : amount.Rounding) (part : num.Part) (floor_is_even : Bool)
    (x : ℚ) (hpart : PartSpec part (x - ((⌊x⌋ : ℤ) : ℚ)))
    (heven : floor_is_even = true ↔ ⌊x⌋ % 2 = 0) :
    amount.Rounding.goes_up mode part floor_is_even ⦃ up =>
      ⌊x⌋ + (if up then 1 else 0) = (absRounding mode).steps x ⦄ := by
  have hceil_eq : (x - ((⌊x⌋ : ℤ) : ℚ) = 0) → ⌈x⌉ = ⌊x⌋ := by
    intro h0; rw [Int.ceil_eq_iff]; constructor <;> linarith
  have hceil_succ : (0 < x - ((⌊x⌋ : ℤ) : ℚ) ∧ x - ((⌊x⌋ : ℤ) : ℚ) < 1) → ⌈x⌉ = ⌊x⌋ + 1 := by
    intro ⟨h1, h2⟩; rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  have hhalf_lo : (0 ≤ x - ((⌊x⌋ : ℤ) : ℚ) ∧ x - ((⌊x⌋ : ℤ) : ℚ) < 1 / 2) → ⌊x + 1 / 2⌋ = ⌊x⌋ := by
    intro ⟨h1, h2⟩; rw [Int.floor_eq_iff]; constructor <;> linarith
  have hhalf_hi : (1 / 2 ≤ x - ((⌊x⌋ : ℤ) : ℚ) ∧ x - ((⌊x⌋ : ℤ) : ℚ) < 1) → ⌊x + 1 / 2⌋ = ⌊x⌋ + 1 := by
    intro ⟨h1, h2⟩; rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  cases mode with
  | Down =>
    simp [amount.Rounding.goes_up, absRounding, SemArb.World.Rounding.steps]
  | Up =>
    cases part with
    | Whole =>
      simp only [PartSpec] at hpart
      simp [amount.Rounding.goes_up, absRounding, SemArb.World.Rounding.steps, hceil_eq hpart]
    | UnderHalf =>
      simp only [PartSpec] at hpart
      simp [amount.Rounding.goes_up, absRounding, SemArb.World.Rounding.steps,
        hceil_succ ⟨hpart.1, by linarith⟩]
    | Half =>
      simp only [PartSpec] at hpart
      simp [amount.Rounding.goes_up, absRounding, SemArb.World.Rounding.steps,
        hceil_succ ⟨by linarith, by linarith⟩]
    | OverHalf =>
      simp only [PartSpec] at hpart
      simp [amount.Rounding.goes_up, absRounding, SemArb.World.Rounding.steps,
        hceil_succ ⟨by linarith, hpart.2⟩]
  | HalfUp =>
    cases part with
    | Whole =>
      simp only [PartSpec] at hpart
      simp only [amount.Rounding.goes_up, absRounding, SemArb.World.Rounding.steps,
        spec_ok, Bool.false_eq_true, ite_false, add_zero]
      exact (hhalf_lo ⟨by linarith, by linarith⟩).symm
    | UnderHalf =>
      simp only [PartSpec] at hpart
      simp only [amount.Rounding.goes_up, absRounding, SemArb.World.Rounding.steps,
        spec_ok, Bool.false_eq_true, ite_false, add_zero]
      exact (hhalf_lo ⟨by linarith, hpart.2⟩).symm
    | Half =>
      simp only [PartSpec] at hpart
      simp only [amount.Rounding.goes_up, absRounding, SemArb.World.Rounding.steps,
        spec_ok, ite_true]
      exact (hhalf_hi ⟨by linarith, by linarith⟩).symm
    | OverHalf =>
      simp only [PartSpec] at hpart
      simp only [amount.Rounding.goes_up, absRounding, SemArb.World.Rounding.steps,
        spec_ok, ite_true]
      exact (hhalf_hi ⟨by linarith, hpart.2⟩).symm
  | HalfEven =>
    cases part with
    | Whole =>
      simp only [PartSpec] at hpart
      have hlt : x - ((⌊x⌋ : ℤ) : ℚ) < 1 / 2 := by linarith
      simp only [amount.Rounding.goes_up, absRounding, SemArb.World.Rounding.steps,
        spec_ok, Bool.false_eq_true, ite_false, add_zero, if_pos hlt]
    | UnderHalf =>
      simp only [PartSpec] at hpart
      simp only [amount.Rounding.goes_up, absRounding, SemArb.World.Rounding.steps,
        spec_ok, Bool.false_eq_true, ite_false, add_zero, if_pos hpart.2]
    | OverHalf =>
      simp only [PartSpec] at hpart
      have hnotlt : ¬ (x - ((⌊x⌋ : ℤ) : ℚ) < 1 / 2) := by linarith
      simp only [amount.Rounding.goes_up, absRounding, SemArb.World.Rounding.steps,
        spec_ok, ite_true, if_neg hnotlt, if_pos hpart.1]
    | Half =>
      simp only [PartSpec] at hpart
      have hnotlt : ¬ (x - ((⌊x⌋ : ℤ) : ℚ) < 1 / 2) := by linarith
      have hnotgt : ¬ (1 / 2 < x - ((⌊x⌋ : ℤ) : ℚ)) := by linarith
      cases hfe : floor_is_even with
      | true =>
        have hev : ⌊x⌋ % 2 = 0 := heven.mp hfe
        simp only [amount.Rounding.goes_up, absRounding, SemArb.World.Rounding.steps,
          spec_ok, if_neg hnotlt, if_neg hnotgt, if_pos hev]
        simp
      | false =>
        have hodd : ¬ (⌊x⌋ % 2 = 0) := fun h => by have := heven.mpr h; rw [hfe] at this; cases this
        simp only [amount.Rounding.goes_up, absRounding, SemArb.World.Rounding.steps,
          spec_ok, if_neg hnotlt, if_neg hnotgt, if_neg hodd]
        simp

theorem rounding_apply_spec (mode : amount.Rounding) (quantum : num.PosQ) (x : num.Q)
    (hwfqm : PosQWF quantum) (hwfx : QWF x)
    (hcap : 2 * (qLimbs x + 2 * posQLimbs quantum) + 10 < Usize.max) :
    amount.Rounding.apply mode quantum x ⦃ r =>
      absQ r = (absRounding mode).apply (absQuantum quantum hwfqm) (absQ x) ∧
      QWF r ∧
      qLimbs r ≤ qLimbs x + 2 * posQLimbs quantum + 2 ⦄ := by
  have hqm_pos : 1 ≤ posQLimbs quantum := posQLimbs_pos quantum hwfqm
  unfold amount.Rounding.apply
  apply WP.spec_bind (q_over_spec x .Pos quantum hwfx hwfqm (by omega))
  intro scaled ⟨hsc_val, hsc_wf, hsc_lc⟩
  have hsc_eq : absQ scaled = absQ x / absPosQ quantum := by
    simpa [absSignQ] using hsc_val
  apply WP.spec_bind (q_floored_spec scaled hsc_wf (by omega))
  intro fl ⟨hfl_wf, hfl_eq, hfl_part, hfl_lc⟩
  apply WP.spec_bind (int_is_even_spec fl.floor hfl_wf)
  intro be hbe
  have hbe' : be = true ↔ ⌊absQ scaled⌋ % 2 = 0 := by rw [← hfl_eq]; exact hbe
  apply WP.spec_bind (rounding_goes_up_spec mode fl.part be (absQ scaled) hfl_part hbe')
  intro up hup
  have hsteps_spec :
      (if up = true then num.Int.plus_one fl.floor else ok fl.floor) ⦃ st =>
        IntWF st ∧
        absInt st = (absRounding mode).steps (absQ x / absPosQ quantum) ∧
        intLimbs st ≤ qLimbs x + posQLimbs quantum + 2 ⦄ := by
    by_cases hupt : up = true
    · rw [if_pos hupt]
      refine spec_mono (int_plus_one_spec fl.floor hfl_wf (by omega)) ?_
      rintro st ⟨hst_v, hst_wf, hst_lc⟩
      refine ⟨hst_wf, ?_, by omega⟩
      rw [hst_v, hfl_eq, ← hsc_eq]
      simpa [hupt] using hup
    · rw [if_neg hupt, spec_ok]
      refine ⟨hfl_wf, ?_, by omega⟩
      rw [hfl_eq, ← hsc_eq]
      simpa [hupt] using hup
  apply WP.spec_bind hsteps_spec
  intro st ⟨hst_wf, hst_eq, hst_lc⟩
  apply WP.spec_bind (int_to_q_spec st hst_wf)
  intro q1 ⟨hq1_v, hq1_wf, hq1_lc⟩
  refine spec_mono (q_scaled_spec q1 .Pos quantum hq1_wf hwfqm (by omega)) ?_
  rintro r ⟨hrv, hrwf, hrlc⟩
  refine ⟨?_, hrwf, by omega⟩
  rw [hrv, absSignQ, one_mul, hq1_v, hst_eq, mul_comm]
  rfl

/-! ## 3. `LegCombine.step` and `LegCombine.fold` refinements -/

theorem legCombine_step_spec (comb : amount.LegCombine) (acc x : num.Q)
    (hwfa : QWF acc) (hwfx : QWF x)
    (hcap : 2 * (qLimbs acc + qLimbs x) + 4 < Usize.max) :
    amount.LegCombine.step comb acc x ⦃ r =>
      absQ r = (absLegCombine comb).step (absQ acc) (absQ x) ∧
      QWF r ∧
      qLimbs r ≤ qLimbs acc + qLimbs x + 1 ⦄ := by
  unfold amount.LegCombine.step
  cases comb with
  | Sum =>
    exact spec_mono (q_add_spec acc x hwfa hwfx hcap)
      (fun r ⟨hv, hw, hl⟩ => ⟨by simpa [absLegCombine, SemArb.World.LegCombine.step] using hv, hw, hl⟩)
  | Product =>
    exact spec_mono (q_mul_spec acc x hwfa hwfx (by omega))
      (fun r ⟨hv, hw, hl⟩ => ⟨by simpa [absLegCombine, SemArb.World.LegCombine.step] using hv, hw, by omega⟩)
  | Least =>
    exact spec_mono (q_min_spec acc x hwfa hwfx (by omega))
      (fun r ⟨hv, hw, hl⟩ => ⟨by simpa [absLegCombine, SemArb.World.LegCombine.step] using hv, hw, by omega⟩)
  | Greatest =>
    exact spec_mono (q_max_spec acc x hwfa hwfx (by omega))
      (fun r ⟨hv, hw, hl⟩ => ⟨by simpa [absLegCombine, SemArb.World.LegCombine.step] using hv, hw, by omega⟩)

theorem legCombine_fold_spec (comb : amount.LegCombine) (empty_value : num.Q) (items : Slice num.Q)
    (B : Nat) (hwfe : QWF empty_value) (hle : qLimbs empty_value ≤ B)
    (hwfitems : ∀ q ∈ items.val, QWF q ∧ qLimbs q ≤ B)
    (hcap : 2 * (items.val.length + 2) * (B + 2) + 4 < Usize.max) :
    amount.LegCombine.fold comb empty_value items ⦃ r =>
      absQ r = (absLegCombine comb).fold (absQ empty_value) (items.val.map absQ) ∧
      QWF r ∧
      qLimbs r ≤ (items.val.length + 1) * (B + 1) ⦄ := by
  unfold amount.LegCombine.fold
  cases hlist : items.val with
  | nil =>
    have hemp : core.slice.Slice.is_empty items = ok true := by
      simp [core.slice.Slice.is_empty, Slice.length, hlist]
    rw [hemp]
    simp only [ok_bind, ↓reduceIte, q_clone_eq, spec_ok]
    refine ⟨by simp [SemArb.World.LegCombine.fold], hwfe, ?_⟩
    have : B ≤ B + 1 := by omega
    simpa using le_trans hle this
  | cons x0 xs =>
    have hne : core.slice.Slice.is_empty items = ok false := by
      simp [core.slice.Slice.is_empty, Slice.length, hlist]
    have hidx0 : Slice.index_usize items 0#usize = ok x0 := by
      have h := eq_ok_of_spec_eq (Slice.index_usize_spec items 0#usize (by simp [Slice.length, hlist]))
      simpa [hlist] using h
    rw [hne]
    simp only [ok_bind, Bool.false_eq_true, ↓reduceIte, hidx0, q_clone_eq]
    have hx0 : QWF x0 ∧ qLimbs x0 ≤ B := hwfitems x0 (by rw [hlist]; exact List.mem_cons_self ..)
    unfold amount.LegCombine.fold_loop
    have hlen : items.val.length = xs.length + 1 := by simp [hlist]
    have hloop :
        loop (fun (acc1, i1) => amount.LegCombine.fold_loop.body comb items acc1 i1) (x0, 1#usize) ⦃ r =>
          absQ r = (xs.map absQ).foldl (absLegCombine comb).step (absQ x0) ∧
          QWF r ∧
          qLimbs r ≤ (items.val.length + 1) * (B + 1) ⦄ := by
      apply loop.spec_decr_nat
        (measure := fun st : num.Q × Std.Usize => items.val.length - st.2.val)
        (inv := fun st : num.Q × Std.Usize =>
          1 ≤ st.2.val ∧ st.2.val ≤ items.val.length ∧
          QWF st.1 ∧
          qLimbs st.1 ≤ st.2.val * (B + 1) ∧
          absQ st.1 = ((xs.take (st.2.val - 1)).map absQ).foldl (absLegCombine comb).step (absQ x0))
      · rintro ⟨acc, i⟩ ⟨hi1, hile, hacc_wf, hacc_lc, hacc_val⟩
        dsimp only at *
        unfold amount.LegCombine.fold_loop.body
        by_cases hlt : i < Slice.len items
        · rw [if_pos hlt]
          have hilt : i.val < items.val.length := by simpa [Slice.len] using hlt
          have hidx : Slice.index_usize items i = ok (items.val[i.val]'hilt) :=
            eq_ok_of_spec_eq (Slice.index_usize_spec items i (by simpa [Slice.length] using hilt))
          rw [hidx]
          simp only [ok_bind]
          let qi := items.val[i.val]'hilt
          have hqi : QWF qi ∧ qLimbs qi ≤ B := hwfitems qi (List.getElem_mem hilt)
          have hstep_cap : 2 * (qLimbs acc + qLimbs qi) + 4 < Usize.max := by
            have hle1 : i.val ≤ items.val.length := Nat.le_of_lt hilt
            have h1 : 2 * (qLimbs acc + qLimbs qi) + 4 ≤ 2 * (items.val.length + 2) * (B + 2) + 4 := by
              nlinarith [hacc_lc, hqi.2]
            exact lt_of_le_of_lt h1 hcap
          apply WP.spec_bind (legCombine_step_spec comb acc qi hacc_wf hqi.1 hstep_cap)
          intro acc1 ⟨hacc1_v, hacc1_wf, hacc1_lc⟩
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by
            have : items.val.length ≤ Usize.max := items.length_ineq
            simp; omega))
          intro i2 hi2
          simp only [spec_ok]
          have hi2v : i2.val = i.val + 1 := by simpa using hi2
          have hxs_lt : i.val - 1 < xs.length := by omega
          have hqi_eq : qi = xs[i.val - 1]'hxs_lt := by
            have h1 : (items.val[i.val]? : Option num.Q) = some qi := List.getElem?_eq_getElem hilt
            have h2 : (items.val[i.val]? : Option num.Q) = some (xs[i.val - 1]'hxs_lt) := by
              calc (items.val[i.val]? : Option num.Q)
                  = (x0 :: xs)[(i.val - 1) + 1]? := by rw [hlist]; congr 1; omega
                _ = xs[i.val - 1]? := List.getElem?_cons_succ
                _ = some (xs[i.val - 1]'hxs_lt) := List.getElem?_eq_getElem hxs_lt
            exact Option.some.inj (h1.symm.trans h2)
          refine ⟨⟨by omega, by omega, hacc1_wf, ?_, ?_⟩, by omega⟩
          · rw [hi2v, Nat.add_mul, one_mul]; omega
          · have htake : xs.take (i2.val - 1) = xs.take (i.val - 1) ++ [xs[i.val - 1]'hxs_lt] := by
              have : i2.val - 1 = (i.val - 1) + 1 := by omega
              rw [this, List.take_succ_eq_append_getElem hxs_lt]
            rw [htake, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
                List.foldl_nil, ← hacc_val, ← hqi_eq, hacc1_v]
        · rw [if_neg hlt]
          simp only [spec_ok]
          have hieq : i.val = items.val.length := by
            have : ¬ (i.val < items.val.length) := by simpa [Slice.len] using hlt
            omega
          have htake_all : xs.take (i.val - 1) = xs := by
            rw [List.take_of_length_le (by omega)]
          rw [htake_all] at hacc_val
          refine ⟨hacc_val, hacc_wf, ?_⟩
          have : i.val * (B + 1) ≤ (items.val.length + 1) * (B + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      · refine ⟨by simp, by simp [hlen], hx0.1, by simp; omega, by simp⟩
    exact spec_mono hloop (fun r ⟨hv, hw, hl⟩ =>
      ⟨by simpa [SemArb.World.LegCombine.fold] using hv, hw, by rw [← hlist]; exact hl⟩)

/-! ## 4. Complete generic `ScalarExpr.eval` and `Expr.eval` refinements -/

/-- Structural limb-capacity upper bound for evaluating `amount.ScalarExpr I` with environment
inputs bounded by `envB` limbs. Bounds BOTH every intermediate operation AND the output limb count. -/
def scalarExprLimbCap {I : Type} (envB : Nat) : amount.ScalarExpr I → Nat
  | .Const q => max (qLimbs q) 1
  | .Input _ => max envB 1
  | .Add a b => 2 * (scalarExprLimbCap envB a + scalarExprLimbCap envB b) + 4
  | .Mul a b => 2 * (scalarExprLimbCap envB a + scalarExprLimbCap envB b) + 2
  | .Neg a => scalarExprLimbCap envB a + 1
  | .DivOr a b o =>
    2 * (scalarExprLimbCap envB a + scalarExprLimbCap envB b) + scalarExprLimbCap envB o + 2
  | .Least a b => scalarExprLimbCap envB a + scalarExprLimbCap envB b + 1
  | .Greatest a b => scalarExprLimbCap envB a + scalarExprLimbCap envB b + 1
  | .IfLe a b y n =>
    scalarExprLimbCap envB a + scalarExprLimbCap envB b +
    scalarExprLimbCap envB y + scalarExprLimbCap envB n + 1
  | .Round _ qm a => 2 * (scalarExprLimbCap envB a + 2 * posQLimbs qm) + 10

/-- **Full generic `ScalarExpr.eval` refinement:** For ANY input type `I` and environment `E`
implementing `amount.Inputs E I`, `ScalarExpr.eval` evaluates without error to the exact rational
defined by `SemArb.World.ScalarExpr.eval`. -/
theorem scalarExpr_eval_spec {I I' E : Type} (mapIn : I → I')
    (inst : amount.Inputs E I) (e : amount.ScalarExpr I) (env : E)
    (absEnv : I' → ℚ) (envB : Nat)
    (he : ScalarExprWF e) (henv : InputsRefines inst env (fun i => absEnv (mapIn i)) envB)
    (hcap : scalarExprLimbCap envB e < Usize.max) :
    amount.ScalarExpr.eval inst e env ⦃ r =>
      absQ r = (absScalarExpr mapIn e he).eval absEnv ∧
      QWF r ∧
      qLimbs r ≤ scalarExprLimbCap envB e ⦄ := by
  induction e with
  | Const q =>
    rw [amount.ScalarExpr.eval]
    rw [q_clone_eq q, spec_ok]
    exact ⟨rfl, he, by simp [scalarExprLimbCap]⟩
  | Input i =>
    rw [amount.ScalarExpr.eval]
    exact spec_mono (henv i)
      (fun r ⟨hv, hw, hlc⟩ => ⟨by simpa [absScalarExpr, SemArb.World.ScalarExpr.eval] using hv,
        hw, by simp [scalarExprLimbCap]; omega⟩)
  | Add a b iha ihb =>
    rw [amount.ScalarExpr.eval]
    simp only [scalarExprLimbCap] at hcap ⊢
    apply WP.spec_bind (iha he.1 (by omega))
    intro qa ⟨hqav, hqawf, hqalc⟩
    apply WP.spec_bind (ihb he.2 (by omega))
    intro qb ⟨hqbv, hqbwf, hqblc⟩
    refine spec_mono (q_add_spec qa qb hqawf hqbwf (by omega)) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨by simp [absScalarExpr, SemArb.World.ScalarExpr.eval, hrv, hqav, hqbv], hrwf, by omega⟩
  | Mul a b iha ihb =>
    rw [amount.ScalarExpr.eval]
    simp only [scalarExprLimbCap] at hcap ⊢
    apply WP.spec_bind (iha he.1 (by omega))
    intro qa ⟨hqav, hqawf, hqalc⟩
    apply WP.spec_bind (ihb he.2 (by omega))
    intro qb ⟨hqbv, hqbwf, hqblc⟩
    refine spec_mono (q_mul_spec qa qb hqawf hqbwf (by omega)) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨by simp [absScalarExpr, SemArb.World.ScalarExpr.eval, hrv, hqav, hqbv], hrwf, by omega⟩
  | Neg a iha =>
    rw [amount.ScalarExpr.eval]
    simp only [scalarExprLimbCap] at hcap ⊢
    apply WP.spec_bind (iha he (by omega))
    intro qa ⟨hqav, hqawf, hqalc⟩
    refine spec_mono (q_neg_spec qa hqawf) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨by simp [absScalarExpr, SemArb.World.ScalarExpr.eval, hrv, hqav], hrwf, by omega⟩
  | DivOr a b o iha ihb iho =>
    rw [amount.ScalarExpr.eval]
    simp only [scalarExprLimbCap] at hcap ⊢
    apply WP.spec_bind (ihb he.2.1 (by omega))
    intro d ⟨hdv, hdwf, hdlc⟩
    cases d with
    | Zero =>
      have hd0 : (absScalarExpr mapIn b he.2.1).eval absEnv = 0 := by simpa [absQ] using hdv.symm
      refine spec_mono (iho he.2.2 (by omega)) ?_
      rintro r ⟨hrv, hrwf, hrlc⟩
      exact ⟨by simp [absScalarExpr, SemArb.World.ScalarExpr.eval, hd0, hrv], hrwf, by omega⟩
    | Of sign size =>
      have hdnz : absQ (.Of sign size) ≠ 0 := by
        have hpos := absPosQ_pos size hdwf
        cases sign <;> simp [absQ, absSignQ] <;> linarith
      apply WP.spec_bind (iha he.1 (by omega))
      intro qa ⟨hqav, hqawf, hqalc⟩
      refine spec_mono (q_over_spec qa sign size hqawf hdwf (by simp only [qLimbs] at hdlc; omega)) ?_
      rintro r ⟨hrv, hrwf, hrlc⟩
      refine ⟨?_, hrwf, by simp only [qLimbs] at hdlc; omega⟩
      simp only [absScalarExpr, SemArb.World.ScalarExpr.eval]
      rw [← hdv, if_neg hdnz, hrv, hqav, absQ]
  | Least a b iha ihb =>
    rw [amount.ScalarExpr.eval]
    simp only [scalarExprLimbCap] at hcap ⊢
    apply WP.spec_bind (iha he.1 (by omega))
    intro qa ⟨hqav, hqawf, hqalc⟩
    apply WP.spec_bind (ihb he.2 (by omega))
    intro qb ⟨hqbv, hqbwf, hqblc⟩
    refine spec_mono (q_min_spec qa qb hqawf hqbwf (by omega)) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨by simp [absScalarExpr, SemArb.World.ScalarExpr.eval, hrv, hqav, hqbv], hrwf, by omega⟩
  | Greatest a b iha ihb =>
    rw [amount.ScalarExpr.eval]
    simp only [scalarExprLimbCap] at hcap ⊢
    apply WP.spec_bind (iha he.1 (by omega))
    intro qa ⟨hqav, hqawf, hqalc⟩
    apply WP.spec_bind (ihb he.2 (by omega))
    intro qb ⟨hqbv, hqbwf, hqblc⟩
    refine spec_mono (q_max_spec qa qb hqawf hqbwf (by omega)) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨by simp [absScalarExpr, SemArb.World.ScalarExpr.eval, hrv, hqav, hqbv], hrwf, by omega⟩
  | IfLe a b y n iha ihb ihy ihn =>
    rw [amount.ScalarExpr.eval]
    simp only [scalarExprLimbCap] at hcap ⊢
    apply WP.spec_bind (iha he.1 (by omega))
    intro qa ⟨hqav, hqawf, hqalc⟩
    apply WP.spec_bind (ihb he.2.1 (by omega))
    intro qb ⟨hqbv, hqbwf, hqblc⟩
    apply WP.spec_bind (q_compare_spec qa qb hqawf hqbwf (by omega))
    intro c hc
    cases c with
    | Less =>
      simp only [cmpRel] at hc
      refine spec_mono (ihy he.2.2.1 (by omega)) ?_
      rintro r ⟨hrv, hrwf, hrlc⟩
      refine ⟨?_, hrwf, by omega⟩
      simp only [absScalarExpr, SemArb.World.ScalarExpr.eval]
      rw [← hqav, ← hqbv, if_pos (le_of_lt hc), hrv]
    | Equal =>
      simp only [cmpRel] at hc
      refine spec_mono (ihy he.2.2.1 (by omega)) ?_
      rintro r ⟨hrv, hrwf, hrlc⟩
      refine ⟨?_, hrwf, by omega⟩
      simp only [absScalarExpr, SemArb.World.ScalarExpr.eval]
      rw [← hqav, ← hqbv, if_pos (le_of_eq hc), hrv]
    | Greater =>
      simp only [cmpRel] at hc
      refine spec_mono (ihn he.2.2.2 (by omega)) ?_
      rintro r ⟨hrv, hrwf, hrlc⟩
      refine ⟨?_, hrwf, by omega⟩
      simp only [absScalarExpr, SemArb.World.ScalarExpr.eval]
      rw [← hqav, ← hqbv, if_neg (not_le_of_gt hc), hrv]
  | Round mode qm a iha =>
    rw [amount.ScalarExpr.eval]
    simp only [scalarExprLimbCap] at hcap ⊢
    apply WP.spec_bind (iha he.2 (by omega))
    intro qa ⟨hqav, hqawf, hqalc⟩
    refine spec_mono (rounding_apply_spec mode qm qa he.1 hqawf (by omega)) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨by simp [absScalarExpr, SemArb.World.ScalarExpr.eval, hrv, hqav], hrwf, by omega⟩

theorem inLeg_inputsRefines {I K E L : Type}
    (instE : amount.Inputs E I) (instL : amount.Inputs L K)
    (outer : E) (leg : L) (absOuter : I → ℚ) (absLeg : K → ℚ) (B : Nat)
    (hE : InputsRefines instE outer absOuter B)
    (hL : InputsRefines instL leg absLeg B) :
    InputsRefines (amount.InLeg.Insts.ExactAmountInputsScoped instE instL)
      { outer := outer, leg := leg }
      (fun s => Sum.elim absOuter absLeg (absScoped s)) B := by
  intro s
  cases s with
  | Outer i => exact hE i
  | Leg k => exact hL k

/-- Structural limb-capacity upper bound for evaluating `amount.Expr I K`. -/
def exprLimbCap {I K : Type} (envB nLegs : Nat) : amount.Expr I K → Nat
  | .Const q => max (qLimbs q) 1
  | .Input _ => max envB 1
  | .Add a b => 2 * (exprLimbCap envB nLegs a + exprLimbCap envB nLegs b) + 4
  | .Mul a b => 2 * (exprLimbCap envB nLegs a + exprLimbCap envB nLegs b) + 2
  | .Neg a => exprLimbCap envB nLegs a + 1
  | .DivOr a b o =>
    2 * (exprLimbCap envB nLegs a + exprLimbCap envB nLegs b) + exprLimbCap envB nLegs o + 2
  | .Least a b => exprLimbCap envB nLegs a + exprLimbCap envB nLegs b + 1
  | .Greatest a b => exprLimbCap envB nLegs a + exprLimbCap envB nLegs b + 1
  | .IfLe a b y n =>
    exprLimbCap envB nLegs a + exprLimbCap envB nLegs b +
    exprLimbCap envB nLegs y + exprLimbCap envB nLegs n + 1
  | .Round _ qm a => 2 * (exprLimbCap envB nLegs a + 2 * posQLimbs qm) + 10
  | .OverLegs _ empty body =>
    2 * (nLegs + 2) * (max (qLimbs empty) (scalarExprLimbCap envB body) + 2) + 4

private theorem expr_eval_loop_spec {I K E L : Type}
    (instE : amount.Inputs E I) (instL : amount.Inputs L K)
    (body : amount.ScalarExpr (amount.Scoped I K)) (env : E) (legs : Slice L)
    (absOuter : I → ℚ) (absLeg : L → K → ℚ) (envB : Nat)
    (hbody : ScalarExprWF body)
    (henv : InputsRefines instE env absOuter envB)
    (hlegs : ∀ l ∈ legs.val, InputsRefines instL l (absLeg l) envB)
    (hcap_body : scalarExprLimbCap envB body < Usize.max)
    (hcap_len : legs.val.length < Usize.max) :
    amount.Expr.eval_loop instE instL body env legs (alloc.vec.Vec.new num.Q) 0#usize ⦃ vals =>
      vals.val.length = legs.val.length ∧
      (∀ q ∈ vals.val, QWF q ∧ qLimbs q ≤ scalarExprLimbCap envB body) ∧
      vals.val.map absQ =
        legs.val.map (fun l => (absScalarExpr absScoped body hbody).eval (Sum.elim absOuter (absLeg l))) ⦄ := by
  unfold amount.Expr.eval_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec num.Q × Std.Usize => legs.val.length - st.2.val)
    (inv := fun st : alloc.vec.Vec num.Q × Std.Usize =>
      st.2.val ≤ legs.val.length ∧
      st.1.val.length = st.2.val ∧
      (∀ q ∈ st.1.val, QWF q ∧ qLimbs q ≤ scalarExprLimbCap envB body) ∧
      st.1.val.map absQ =
        (legs.val.take st.2.val).map
          (fun l => (absScalarExpr absScoped body hbody).eval (Sum.elim absOuter (absLeg l))))
  · rintro ⟨vals, i⟩ ⟨hle, hvlen, hvwf, hvmap⟩
    dsimp only at *
    unfold amount.Expr.eval_loop.body
    by_cases hlt : i < Slice.len legs
    · rw [if_pos hlt]
      have hilt : i.val < legs.val.length := by simpa [Slice.len] using hlt
      have hidx : Slice.index_usize legs i = ok (legs.val[i.val]'hilt) :=
        eq_ok_of_spec_eq (Slice.index_usize_spec legs i (by simpa [Slice.length] using hilt))
      rw [hidx]
      simp only [ok_bind]
      let le := legs.val[i.val]'hilt
      have hle_ref := hlegs le (List.getElem_mem hilt)
      have hscoped := inLeg_inputsRefines instE instL env le absOuter (absLeg le) envB henv hle_ref
      apply WP.spec_bind (scalarExpr_eval_spec absScoped
        (amount.InLeg.Insts.ExactAmountInputsScoped instE instL) body { outer := env, leg := le }
        (Sum.elim absOuter (absLeg le)) envB hbody hscoped hcap_body)
      intro q ⟨hqv, hqwf, hqlc⟩
      apply WP.spec_bind (alloc.vec.Vec.push_spec vals q (by omega))
      intro vals1 hvals1
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro i2 hi2
      simp only [spec_ok]
      have hi2v : i2.val = i.val + 1 := by simpa using hi2
      refine ⟨⟨by omega, by simp [hvals1, hvlen, hi2v], ?_, ?_⟩, by omega⟩
      · intro x hx
        rw [hvals1, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hvwf x hx
        · exact ⟨hqwf, hqlc⟩
      · rw [hvals1, List.map_append, List.map_singleton, hvmap, hi2v,
            List.take_succ_eq_append_getElem hilt, List.map_append, List.map_singleton, hqv]
    · rw [if_neg hlt]
      simp only [spec_ok]
      have hieq : i.val = legs.val.length := by
        have : ¬ (i.val < legs.val.length) := by simpa [Slice.len] using hlt
        omega
      rw [hieq, List.take_length] at hvmap
      exact ⟨by omega, hvwf, hvmap⟩
  · simp [alloc.vec.Vec.new]

/-- **Full generic `Expr.eval` refinement (including `OverLegs`):** For ANY input types `I, K` and
environments `E, L`, `Expr.eval` evaluates without error to the exact rational defined by
`SemArb.World.Expr.eval`. -/
theorem expr_eval_spec {I K E L : Type}
    (instE : amount.Inputs E I) (instL : amount.Inputs L K)
    (e : amount.Expr I K) (env : E) (legs : Slice L)
    (absOuter : I → ℚ) (absLeg : L → K → ℚ) (envB : Nat)
    (he : ExprWF e)
    (henv : InputsRefines instE env absOuter envB)
    (hlegs : ∀ l ∈ legs.val, InputsRefines instL l (absLeg l) envB)
    (hcap : exprLimbCap envB legs.val.length e < Usize.max) :
    amount.Expr.eval instE instL e env legs ⦃ r =>
      absQ r = (absExpr e he).eval absOuter (legs.val.map absLeg) ∧
      QWF r ∧
      qLimbs r ≤ exprLimbCap envB legs.val.length e ⦄ := by
  induction e with
  | Const q =>
    rw [amount.Expr.eval]
    rw [q_clone_eq q, spec_ok]
    exact ⟨rfl, he, by simp [exprLimbCap]⟩
  | Input i =>
    rw [amount.Expr.eval]
    exact spec_mono (henv i)
      (fun r ⟨hv, hw, hlc⟩ => ⟨by simpa [absExpr, SemArb.World.Expr.eval] using hv,
        hw, by simp [exprLimbCap]; omega⟩)
  | Add a b iha ihb =>
    rw [amount.Expr.eval]
    simp only [exprLimbCap] at hcap ⊢
    apply WP.spec_bind (iha he.1 (by omega))
    intro qa ⟨hqav, hqawf, hqalc⟩
    apply WP.spec_bind (ihb he.2 (by omega))
    intro qb ⟨hqbv, hqbwf, hqblc⟩
    refine spec_mono (q_add_spec qa qb hqawf hqbwf (by omega)) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨by simp [absExpr, SemArb.World.Expr.eval, hrv, hqav, hqbv], hrwf, by omega⟩
  | Mul a b iha ihb =>
    rw [amount.Expr.eval]
    simp only [exprLimbCap] at hcap ⊢
    apply WP.spec_bind (iha he.1 (by omega))
    intro qa ⟨hqav, hqawf, hqalc⟩
    apply WP.spec_bind (ihb he.2 (by omega))
    intro qb ⟨hqbv, hqbwf, hqblc⟩
    refine spec_mono (q_mul_spec qa qb hqawf hqbwf (by omega)) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨by simp [absExpr, SemArb.World.Expr.eval, hrv, hqav, hqbv], hrwf, by omega⟩
  | Neg a iha =>
    rw [amount.Expr.eval]
    simp only [exprLimbCap] at hcap ⊢
    apply WP.spec_bind (iha he (by omega))
    intro qa ⟨hqav, hqawf, hqalc⟩
    refine spec_mono (q_neg_spec qa hqawf) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨by simp [absExpr, SemArb.World.Expr.eval, hrv, hqav], hrwf, by omega⟩
  | DivOr a b o iha ihb iho =>
    rw [amount.Expr.eval]
    simp only [exprLimbCap] at hcap ⊢
    apply WP.spec_bind (ihb he.2.1 (by omega))
    intro d ⟨hdv, hdwf, hdlc⟩
    cases d with
    | Zero =>
      have hd0 : (absExpr b he.2.1).eval absOuter (legs.val.map absLeg) = 0 := by
        simpa [absQ] using hdv.symm
      refine spec_mono (iho he.2.2 (by omega)) ?_
      rintro r ⟨hrv, hrwf, hrlc⟩
      exact ⟨by simp [absExpr, SemArb.World.Expr.eval, hd0, hrv], hrwf, by omega⟩
    | Of sign size =>
      have hdnz : absQ (.Of sign size) ≠ 0 := by
        have hpos := absPosQ_pos size hdwf
        cases sign <;> simp [absQ, absSignQ] <;> linarith
      apply WP.spec_bind (iha he.1 (by omega))
      intro qa ⟨hqav, hqawf, hqalc⟩
      refine spec_mono (q_over_spec qa sign size hqawf hdwf (by simp only [qLimbs] at hdlc; omega)) ?_
      rintro r ⟨hrv, hrwf, hrlc⟩
      refine ⟨?_, hrwf, by simp only [qLimbs] at hdlc; omega⟩
      simp only [absExpr, SemArb.World.Expr.eval]
      rw [← hdv, if_neg hdnz, hrv, hqav, absQ]
  | Least a b iha ihb =>
    rw [amount.Expr.eval]
    simp only [exprLimbCap] at hcap ⊢
    apply WP.spec_bind (iha he.1 (by omega))
    intro qa ⟨hqav, hqawf, hqalc⟩
    apply WP.spec_bind (ihb he.2 (by omega))
    intro qb ⟨hqbv, hqbwf, hqblc⟩
    refine spec_mono (q_min_spec qa qb hqawf hqbwf (by omega)) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨by simp [absExpr, SemArb.World.Expr.eval, hrv, hqav, hqbv], hrwf, by omega⟩
  | Greatest a b iha ihb =>
    rw [amount.Expr.eval]
    simp only [exprLimbCap] at hcap ⊢
    apply WP.spec_bind (iha he.1 (by omega))
    intro qa ⟨hqav, hqawf, hqalc⟩
    apply WP.spec_bind (ihb he.2 (by omega))
    intro qb ⟨hqbv, hqbwf, hqblc⟩
    refine spec_mono (q_max_spec qa qb hqawf hqbwf (by omega)) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨by simp [absExpr, SemArb.World.Expr.eval, hrv, hqav, hqbv], hrwf, by omega⟩
  | IfLe a b y n iha ihb ihy ihn =>
    rw [amount.Expr.eval]
    simp only [exprLimbCap] at hcap ⊢
    apply WP.spec_bind (iha he.1 (by omega))
    intro qa ⟨hqav, hqawf, hqalc⟩
    apply WP.spec_bind (ihb he.2.1 (by omega))
    intro qb ⟨hqbv, hqbwf, hqblc⟩
    apply WP.spec_bind (q_compare_spec qa qb hqawf hqbwf (by omega))
    intro c hc
    cases c with
    | Less =>
      simp only [cmpRel] at hc
      refine spec_mono (ihy he.2.2.1 (by omega)) ?_
      rintro r ⟨hrv, hrwf, hrlc⟩
      refine ⟨?_, hrwf, by omega⟩
      simp only [absExpr, SemArb.World.Expr.eval]
      rw [← hqav, ← hqbv, if_pos (le_of_lt hc), hrv]
    | Equal =>
      simp only [cmpRel] at hc
      refine spec_mono (ihy he.2.2.1 (by omega)) ?_
      rintro r ⟨hrv, hrwf, hrlc⟩
      refine ⟨?_, hrwf, by omega⟩
      simp only [absExpr, SemArb.World.Expr.eval]
      rw [← hqav, ← hqbv, if_pos (le_of_eq hc), hrv]
    | Greater =>
      simp only [cmpRel] at hc
      refine spec_mono (ihn he.2.2.2 (by omega)) ?_
      rintro r ⟨hrv, hrwf, hrlc⟩
      refine ⟨?_, hrwf, by omega⟩
      simp only [absExpr, SemArb.World.Expr.eval]
      rw [← hqav, ← hqbv, if_neg (not_le_of_gt hc), hrv]
  | Round mode qm a iha =>
    rw [amount.Expr.eval]
    simp only [exprLimbCap] at hcap ⊢
    apply WP.spec_bind (iha he.2 (by omega))
    intro qa ⟨hqav, hqawf, hqalc⟩
    refine spec_mono (rounding_apply_spec mode qm qa he.1 hqawf (by omega)) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨by simp [absExpr, SemArb.World.Expr.eval, hrv, hqav], hrwf, by omega⟩
  | OverLegs comb empty body =>
    rw [amount.Expr.eval]
    simp only [exprLimbCap] at hcap ⊢
    let B := max (qLimbs empty) (scalarExprLimbCap envB body)
    change 2 * (legs.val.length + 2) * (B + 2) + 4 < Usize.max at hcap
    have hcap_body : scalarExprLimbCap envB body < Usize.max := by
      have h1 : B + 2 ≤ 2 * (legs.val.length + 2) * (B + 2) := by
        have hpos : 1 ≤ 2 * (legs.val.length + 2) := by omega
        exact Nat.le_mul_of_pos_left _ hpos
      have h2 : scalarExprLimbCap envB body ≤ B := Nat.le_max_right _ _
      omega
    have hcap_len : legs.val.length < Usize.max := by
      have h1 : legs.val.length + 2 ≤ 2 * (legs.val.length + 2) * (B + 2) := by
        nlinarith
      omega
    apply WP.spec_bind (expr_eval_loop_spec instE instL body env legs absOuter absLeg envB
      he.2 henv hlegs hcap_body hcap_len)
    intro vals ⟨hvlen, hvwf, hvmap⟩
    have hslice_val : (alloc.vec.Vec.deref vals).val = vals.val := by
      simp [alloc.vec.Vec.deref, Slice.from_val]
    have hfold_cap : 2 * ((alloc.vec.Vec.deref vals).val.length + 2) * (B + 2) + 4 < Usize.max := by
      rw [hslice_val, hvlen]; exact hcap
    have hfold_items : ∀ q ∈ (alloc.vec.Vec.deref vals).val, QWF q ∧ qLimbs q ≤ B := by
      intro q hq
      rw [hslice_val] at hq
      have ⟨hw, hl⟩ := hvwf q hq
      exact ⟨hw, le_trans hl (Nat.le_max_right _ _)⟩
    refine spec_mono (legCombine_fold_spec comb empty (alloc.vec.Vec.deref vals) B he.1
      (Nat.le_max_left _ _) hfold_items hfold_cap) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    refine ⟨?_, hrwf, ?_⟩
    · simp only [absExpr, SemArb.World.Expr.eval]
      rw [hrv, hslice_val, hvmap, List.map_map]
      rfl
    · rw [hslice_val, hvlen] at hrlc
      change qLimbs r ≤ 2 * (legs.val.length + 2) * (B + 2) + 4
      have hle : (legs.val.length + 1) * (B + 1) ≤ 2 * (legs.val.length + 2) * (B + 2) := by
        nlinarith
      omega

/-! ## 5. Direct `∃ r, ... = ok r` refinement corollaries -/

theorem mag_zero_refines : ∃ m, num.Mag.zero = ok m ∧ absMag m = 0 ∧ MagWF m := by
  obtain ⟨m, hok, hv, hwf, _⟩ := exists_ok_of_spec mag_zero_spec
  exact ⟨m, hok, hv, hwf⟩

theorem mag_one_refines : ∃ m, num.Mag.one = ok m ∧ absMag m = 1 ∧ MagWF m := by
  obtain ⟨m, hok, hv, hwf, _⟩ := exists_ok_of_spec mag_one_spec
  exact ⟨m, hok, hv, hwf⟩

theorem posMag_one_refines : ∃ p, num.PosMag.one = ok p ∧ absPosMag p = 1 ∧ PosMagWF p := by
  obtain ⟨p, hok, hv, hwf, _⟩ := exists_ok_of_spec posMag_one_spec
  exact ⟨p, hok, hv, hwf⟩

theorem posQ_one_refines : ∃ pq, num.PosQ.one = ok pq ∧ absPosQ pq = 1 ∧ PosQWF pq := by
  obtain ⟨pq, hok, hwf, hv, _⟩ := exists_ok_of_spec posQ_one_spec
  exact ⟨pq, hok, hv, hwf⟩

theorem q_zero_refines : ∃ q, num.Q.zero = ok q ∧ absQ q = 0 ∧ QWF q := by
  obtain ⟨q, hok, hv, hwf, _⟩ := exists_ok_of_spec q_zero_spec
  exact ⟨q, hok, hv, hwf⟩

theorem q_one_refines : ∃ q, num.Q.one = ok q ∧ absQ q = 1 ∧ QWF q := by
  obtain ⟨q, hok, hv, hwf, _⟩ := exists_ok_of_spec q_one_spec
  exact ⟨q, hok, hv, hwf⟩

theorem q_from_u64_refines (v : Std.U64) :
    ∃ q, num.Q.from_u64 v = ok q ∧ absQ q = (v.val : ℚ) ∧ QWF q := by
  obtain ⟨q, hok, hv, hwf, _⟩ := exists_ok_of_spec (q_from_u64_spec v)
  exact ⟨q, hok, hv, hwf⟩

theorem q_neg_refines (q : num.Q) (hwf : QWF q) :
    ∃ r, num.Q.neg q = ok r ∧ absQ r = -absQ q ∧ QWF r := by
  obtain ⟨r, hok, hv, hrwf, _⟩ := exists_ok_of_spec (q_neg_spec q hwf)
  exact ⟨r, hok, hv, hrwf⟩

theorem q_abs_refines (q : num.Q) (hwf : QWF q) :
    ∃ r, num.Q.abs q = ok r ∧ absQ r = |absQ q| ∧ QWF r := by
  obtain ⟨r, hok, hv, hrwf, _⟩ := exists_ok_of_spec (q_abs_spec q hwf)
  exact ⟨r, hok, hv, hrwf⟩

end Numbers
end Realization
end SemArb
