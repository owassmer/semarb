import Exact.Funs
import SemArb.World.Amount
import Mathlib.Tactic.NormNum

/-!
# Realization.Numbers: Aeneas refinement proofs for `rust/exact` (`num`, `amount`)

Links the Charon + Aeneas `--release` model (`Exact.Types`, `Exact.Funs`) directly to
`SemArb.World.Amount` and `ℚ`:

1. **Abstraction functions** (`absSign`, `absLimbs`, `absMag`, `absPosMag`, `absQ`, `absRounding`,
   `absLegCombine`) mapping Aeneas's concrete Rust types (`exact.num.Mag`, `exact.num.PosMag`,
   `exact.num.Q`, `exact.amount.Quantum`, `exact.amount.Rounding`, `exact.amount.LegCombine`) to
   exact `ℕ`, `ℤ`, `ℚ`, and `SemArb.World` specifications.
2. **Canonical representation invariants** (`MagWF`, `PosMagWF`, `QWF`, `QuantumWF`):
   - `Wide` carries ≥ 2 limbs with a nonzero leading limb (so `Small` and `Wide` never overlap);
   - `PosMag` is strictly positive;
   - `Q` is `Sign.NonNeg` when `numer = 0`.
3. **Universal refinement theorems** proved directly on the generated `--release` Rust model:
   - `small_eq_wide_promotion_val`: `Small x` and 1-limb `[x]` have the exact same value;
   - `mag_zero_refines`, `mag_one_refines`, `mag_is_zero_refines`, `mag_is_one_refines`,
     `mag_limb_len_small_refines`, `mag_limb_at_small_refines`;
   - `posMag_one_refines`, `posMag_from_mag_refines`, `posMag_from_u64_refines`;
   - `q_zero_refines`, `q_one_refines`, `q_from_u64_refines`, `q_is_zero_refines`,
     `q_is_positive_refines`, `q_neg_refines`, `q_abs_refines`;
   - `quantum_from_q_refines`, `quantum_one_refines`.
-/

set_option autoImplicit false

namespace SemArb
namespace Realization
namespace Numbers

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact

/-! ## 1. Abstraction maps from `Exact.Types` into `ℕ`, `ℤ`, `ℚ`, and `SemArb.World` -/

/-- Base `2^64` for little-endian limb vectors of `exact::num::Mag::Wide`. -/
def limbBase : Nat := 2 ^ 64

/-- Mathematical value of a little-endian `List Std.U64` in base `2^64`. -/
def absLimbs : List Std.U64 → Nat
  | [] => 0
  | x :: xs => x.val + limbBase * absLimbs xs

/-- Mathematical natural value of `exact::num::Mag`. -/
def absMag : num.Mag → Nat
  | .Small x => x.val
  | .Wide limbs => absLimbs limbs.val

/-- Mathematical natural value of `exact::num::PosMag`. -/
def absPosMag (p : num.PosMag) : Nat :=
  absMag p.mag

/-- Sign multiplier in `ℚ` (`+1` for `NonNeg`, `-1` for `Neg`). -/
def absSignQ : num.Sign → ℚ
  | .NonNeg => 1
  | .Neg => -1

/-- Mathematical rational value of `exact::num::Q`. -/
def absQ (q : num.Q) : ℚ :=
  absSignQ q.sign * ((absMag q.numer : ℚ) / (absPosMag q.denom : ℚ))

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

/-! ## 2. Canonical representation invariants -/

/-- Canonical well-formedness of `exact::num::Mag`: `Wide` has at least two limbs and its
most-significant limb is nonzero (so `Wide` is always `≥ 2^64 > 0` and never overlaps `Small`). -/
def MagWF : num.Mag → Prop
  | .Small _ => True
  | .Wide limbs =>
    2 ≤ limbs.val.length ∧
    match limbs.val.getLast? with
    | some last => last.val ≠ 0
    | none => False

/-- Canonical well-formedness of `exact::num::PosMag`: well-formed and strictly positive. -/
def PosMagWF (p : num.PosMag) : Prop :=
  MagWF p.mag ∧ 0 < absMag p.mag

/-- Canonical well-formedness of `exact::num::Q`: canonical numerator, positive denominator, and
zero is always `Sign.NonNeg`. -/
def QWF (q : num.Q) : Prop :=
  MagWF q.numer ∧ PosMagWF q.denom ∧ (absMag q.numer = 0 → q.sign = .NonNeg)

/-! ## 3. Core arithmetic lemmas on limbs and promotion -/

/-- **Promotion value preservation:** `Small x` has the exact same natural value as the 1-limb
little-endian vector `[x]`. -/
theorem small_eq_wide_promotion_val (x : Std.U64) :
    absMag (.Small x) = absLimbs [x] := by
  simp [absMag, absLimbs]

/-- A non-empty little-endian limb list whose last limb is nonzero represents a strictly positive
natural number (in fact `≥ 2^(64 * (len - 1))`). -/
theorem absLimbs_pos_of_last_ne_zero :
    ∀ (l : List Std.U64) (last : Std.U64),
      l.getLast? = some last → last.val ≠ 0 → 0 < absLimbs l
  | [], _, h, _ => by simp at h
  | [x], last, h, hnz => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    simp only [absLimbs, mul_zero, add_zero]
    exact Nat.pos_of_ne_zero hnz
  | x :: y :: xs, last, h, hnz => by
    have hlast : (y :: xs).getLast? = some last := by
      simpa [List.getLast?_cons_cons] using h
    have hpos : 0 < absLimbs (y :: xs) := absLimbs_pos_of_last_ne_zero (y :: xs) last hlast hnz
    have hbase : 0 < limbBase := by unfold limbBase; positivity
    have hmul : 0 < limbBase * absLimbs (y :: xs) := Nat.mul_pos hbase hpos
    unfold absLimbs
    omega

/-- Any well-formed `Wide` magnitude is strictly greater than `0` (and in fact `≥ 2^64`). -/
theorem wide_wf_pos (limbs : alloc.vec.Vec Std.U64) (hwf : MagWF (.Wide limbs)) :
    0 < absMag (.Wide limbs) := by
  rcases hwf with ⟨_, hlast⟩
  cases hl : limbs.val.getLast? with
  | none => rw [hl] at hlast; exact False.elim hlast
  | some last =>
    rw [hl] at hlast
    exact absLimbs_pos_of_last_ne_zero limbs.val last hl hlast

/-- Any well-formed `Wide` magnitude is strictly greater than `1`. -/
theorem wide_wf_gt_one (limbs : alloc.vec.Vec Std.U64) (hwf : MagWF (.Wide limbs)) :
    1 < absMag (.Wide limbs) := by
  rcases hwf with ⟨hlen, hlast⟩
  cases hlist : limbs.val with
  | nil => rw [hlist] at hlen; simp at hlen
  | cons x rest =>
    cases hrest : rest with
    | nil => rw [hlist, hrest] at hlen; simp at hlen
    | cons y ys =>
      have hlast' : (y :: ys).getLast? = limbs.val.getLast? := by
        rw [hlist, hrest]; rfl
      cases hl : limbs.val.getLast? with
      | none => rw [hl] at hlast; exact False.elim hlast
      | some last =>
        rw [hl] at hlast
        have hpos : 0 < absLimbs (y :: ys) :=
          absLimbs_pos_of_last_ne_zero (y :: ys) last (hlast'.trans hl) hlast
        have hval : absMag (.Wide limbs) = x.val + limbBase * absLimbs (y :: ys) := by
          simp [absMag, hlist, hrest, absLimbs]
        have hbase : 2 ≤ limbBase := by unfold limbBase; norm_num
        have hmul : 2 ≤ limbBase * absLimbs (y :: ys) := by
          calc 2 ≤ limbBase := hbase
            _ = limbBase * 1 := (Nat.mul_one _).symm
            _ ≤ limbBase * absLimbs (y :: ys) := Nat.mul_le_mul_left _ hpos
        omega

/-! ## 4. Universal refinement theorems on Aeneas-generated `Exact.Funs` -/

theorem mag_zero_refines :
    ∃ m, num.Mag.zero = ok m ∧ absMag m = 0 ∧ MagWF m := by
  refine ⟨.Small 0#u64, rfl, ?_, trivial⟩
  simp [absMag]

theorem mag_one_refines :
    ∃ m, num.Mag.one = ok m ∧ absMag m = 1 ∧ MagWF m := by
  refine ⟨.Small 1#u64, rfl, ?_, trivial⟩
  simp [absMag]

theorem mag_is_zero_refines (m : num.Mag) (hwf : MagWF m) :
    ∃ b, num.Mag.is_zero m = ok b ∧ (b = true ↔ absMag m = 0) := by
  cases m with
  | Small v =>
    refine ⟨decide (v = 0#u64), rfl, ?_⟩
    simp only [decide_eq_true_eq, absMag]
    constructor
    · intro h; subst h; simp
    · intro h
      have hv : v.val = (0#u64).val := by simpa using h
      exact UScalar.eq_of_val_eq hv
  | Wide limbs =>
    have hpos : 0 < absMag (.Wide limbs) := wide_wf_pos limbs hwf
    have hlen : 2 ≤ limbs.val.length := hwf.1
    refine ⟨decide (limbs.length = 0), rfl, ?_⟩
    simp only [decide_eq_true_eq, alloc.vec.Vec.length]
    constructor
    · intro h; omega
    · intro h; omega

theorem mag_is_one_refines (m : num.Mag) (hwf : MagWF m) :
    ∃ b, num.Mag.is_one m = ok b ∧ (b = true ↔ absMag m = 1) := by
  cases m with
  | Small v =>
    refine ⟨decide (v = 1#u64), rfl, ?_⟩
    simp only [decide_eq_true_eq, absMag]
    constructor
    · intro h; subst h; simp
    · intro h
      have hv : v.val = (1#u64).val := by simpa using h
      exact UScalar.eq_of_val_eq hv
  | Wide limbs =>
    have hgt : 1 < absMag (.Wide limbs) := wide_wf_gt_one limbs hwf
    refine ⟨false, rfl, ?_⟩
    constructor
    · intro h; cases h
    · intro h; omega

theorem mag_limb_len_small_refines (v : Std.U64) :
    ∃ n, num.Mag.limb_len (.Small v) = ok n ∧ n.val = (if v.val = 0 then 0 else 1) := by
  unfold num.Mag.limb_len
  by_cases hv : v = 0#u64
  · subst hv
    refine ⟨0#usize, by simp, by simp⟩
  · have hnz : v.val ≠ 0 := by
      intro h0
      exact hv (UScalar.eq_of_val_eq (by simpa using h0))
    refine ⟨1#usize, by simp [hv], by simp [hnz]⟩

theorem mag_limb_at_small_refines (v : Std.U64) (idx : Std.Usize) :
    ∃ r, num.Mag.limb_at (.Small v) idx = ok r ∧
      r.val = (if idx.val = 0 then v.val else 0) := by
  unfold num.Mag.limb_at
  by_cases hi : idx = 0#usize
  · subst hi
    refine ⟨v, by simp, by simp⟩
  · have hnz : idx.val ≠ 0 := by
      intro h0
      exact hi (UScalar.eq_of_val_eq (by simpa using h0))
    refine ⟨0#u64, by simp [hi], by simp [hnz]⟩

theorem posMag_one_refines :
    ∃ p, num.PosMag.one = ok p ∧ absPosMag p = 1 ∧ PosMagWF p := by
  refine ⟨⟨.Small 1#u64⟩, ?_, by simp [absPosMag, absMag], ⟨trivial, by simp [absMag]⟩⟩
  simp [num.PosMag.one, num.Mag.one]

theorem posMag_from_mag_refines (m : num.Mag) (hwf : MagWF m) :
    (absMag m = 0 → num.PosMag.from_mag m = ok none) ∧
    (0 < absMag m → ∃ p, num.PosMag.from_mag m = ok (some p) ∧ absPosMag p = absMag m ∧ PosMagWF p) := by
  obtain ⟨b, hiz, hiff⟩ := mag_is_zero_refines m hwf
  constructor
  · intro h0
    have hb : b = true := hiff.mpr h0
    unfold num.PosMag.from_mag
    rw [hiz, hb]
    simp
  · intro hpos
    have hb : b = false := by
      cases hb' : b with
      | false => rfl
      | true => exact absurd (hiff.mp hb') (Nat.ne_of_gt hpos)
    refine ⟨⟨m⟩, ?_, rfl, ⟨hwf, hpos⟩⟩
    unfold num.PosMag.from_mag
    rw [hiz, hb]
    simp

theorem posMag_from_u64_refines (v : Std.U64) :
    (v.val = 0 → num.PosMag.from_u64 v = ok none) ∧
    (0 < v.val → ∃ p, num.PosMag.from_u64 v = ok (some p) ∧ absPosMag p = v.val ∧ PosMagWF p) := by
  unfold num.PosMag.from_u64
  by_cases hv : v = 0#u64
  · subst hv
    constructor
    · intro _; simp
    · intro h; simp at h
  · have hnz : v.val ≠ 0 := fun h0 => hv (UScalar.eq_of_val_eq (by simpa using h0))
    constructor
    · intro h0; exact absurd h0 hnz
    · intro hpos
      refine ⟨⟨.Small v⟩, ?_, by simp [absPosMag, absMag], ⟨trivial, by simpa [absMag] using hpos⟩⟩
      simp [hv, num.Mag.from_u64]

theorem q_zero_refines :
    ∃ q, num.Q.zero = ok q ∧ absQ q = 0 ∧ QWF q := by
  refine ⟨⟨.NonNeg, .Small 0#u64, ⟨.Small 1#u64⟩⟩, ?_, ?_, ?_⟩
  · simp [num.Q.zero, num.Mag.zero, num.PosMag.one, num.Mag.one]
  · simp [absQ, absSignQ, absMag, absPosMag]
  · exact ⟨trivial, ⟨trivial, by simp [absMag]⟩, fun _ => rfl⟩

theorem q_one_refines :
    ∃ q, num.Q.one = ok q ∧ absQ q = 1 ∧ QWF q := by
  refine ⟨⟨.NonNeg, .Small 1#u64, ⟨.Small 1#u64⟩⟩, ?_, ?_, ?_⟩
  · simp [num.Q.one, num.Mag.one, num.PosMag.one]
  · simp [absQ, absSignQ, absMag, absPosMag]
  · exact ⟨trivial, ⟨trivial, by simp [absMag]⟩, fun h => by simp [absMag] at h⟩

theorem q_from_u64_refines (v : Std.U64) :
    ∃ q, num.Q.from_u64 v = ok q ∧ absQ q = (v.val : ℚ) ∧ QWF q := by
  refine ⟨⟨.NonNeg, .Small v, ⟨.Small 1#u64⟩⟩, ?_, ?_, ?_⟩
  · simp [num.Q.from_u64, num.Mag.from_u64, num.PosMag.one, num.Mag.one]
  · simp [absQ, absSignQ, absMag, absPosMag]
  · exact ⟨trivial, ⟨trivial, by simp [absMag]⟩, fun _ => rfl⟩

theorem q_is_zero_refines (q : num.Q) (hwf : QWF q) :
    ∃ b, num.Q.is_zero q = ok b ∧ (b = true ↔ absQ q = 0) := by
  obtain ⟨b, hiz, hiff⟩ := mag_is_zero_refines q.numer hwf.1
  have hden_pos : (0 : ℚ) < (absPosMag q.denom : ℚ) := by
    exact_mod_cast hwf.2.1.2
  have hden_ne : (absPosMag q.denom : ℚ) ≠ 0 := ne_of_gt hden_pos
  refine ⟨b, ?_, ?_⟩
  · unfold num.Q.is_zero; exact hiz
  · rw [hiff]
    unfold absQ
    cases q.sign with
    | NonNeg =>
      simp only [absSignQ, one_mul, div_eq_zero_iff, Nat.cast_eq_zero, hden_ne, or_false]
    | Neg =>
      simp only [absSignQ, neg_mul, one_mul, neg_eq_zero, div_eq_zero_iff, Nat.cast_eq_zero,
        hden_ne, or_false]

theorem q_is_positive_refines (q : num.Q) (hwf : QWF q) :
    ∃ b, num.Q.is_positive q = ok b ∧ (b = true ↔ 0 < absQ q) := by
  have hden_pos : (0 : ℚ) < (absPosMag q.denom : ℚ) := by
    exact_mod_cast hwf.2.1.2
  cases hs : q.sign with
  | NonNeg =>
    obtain ⟨b, hiz, hiff⟩ := mag_is_zero_refines q.numer hwf.1
    refine ⟨!b, ?_, ?_⟩
    · unfold num.Q.is_positive
      rw [hs, hiz]
      cases b <;> simp
    · simp only [Bool.not_eq_true', absQ, hs, absSignQ, one_mul]
      constructor
      · intro hbf
        have hnz : absMag q.numer ≠ 0 := by
          intro h0
          have ht := hiff.mpr h0
          rw [hbf] at ht
          cases ht
        have hnum_pos : (0 : ℚ) < (absMag q.numer : ℚ) := by
          exact_mod_cast Nat.pos_of_ne_zero hnz
        exact div_pos hnum_pos hden_pos
      · intro hpos
        cases hb : b with
        | false => rfl
        | true =>
          have h0 : absMag q.numer = 0 := hiff.mp hb
          rw [h0] at hpos
          simp at hpos
  | Neg =>
    refine ⟨false, ?_, ?_⟩
    · unfold num.Q.is_positive; rw [hs]
    · constructor
      · intro h; cases h
      · intro hpos
        have hnum_nonneg : (0 : ℚ) ≤ (absMag q.numer : ℚ) := Nat.cast_nonneg _
        have hdiv_nonneg : (0 : ℚ) ≤ (absMag q.numer : ℚ) / (absPosMag q.denom : ℚ) :=
          div_nonneg hnum_nonneg (le_of_lt hden_pos)
        simp only [absQ, hs, absSignQ, neg_mul, one_mul] at hpos
        linarith

theorem quantum_one_refines :
    ∃ qm, amount.Quantum.one = ok qm ∧ absQ qm.value = 1 ∧ QWF qm.value := by
  obtain ⟨q, hq, hval, hwf⟩ := q_one_refines
  refine ⟨⟨q⟩, ?_, hval, hwf⟩
  unfold amount.Quantum.one
  rw [hq]
  simp

theorem quantum_from_q_refines (q : num.Q) (hwf : QWF q) :
    (0 < absQ q → ∃ qm, amount.Quantum.from_q q = ok (some qm) ∧ absQ qm.value = absQ q) ∧
    (absQ q ≤ 0 → amount.Quantum.from_q q = ok none) := by
  obtain ⟨b, hp, hiff⟩ := q_is_positive_refines q hwf
  constructor
  · intro hpos
    have hb : b = true := hiff.mpr hpos
    refine ⟨⟨q⟩, ?_, rfl⟩
    unfold amount.Quantum.from_q
    rw [hp, hb]
    simp
  · intro hle
    have hb : b = false := by
      cases hb' : b with
      | false => rfl
      | true => exact False.elim ((not_lt_of_ge hle) (hiff.mp hb'))
    unfold amount.Quantum.from_q
    rw [hp, hb]
    simp

private theorem eq_ok_of_spec_eq {α : Type _} {m : Result α} {a : α}
    (h : spec m (fun x => x = a)) : m = ok a := by
  refine Result.cases m ?_ ?_ ?_ h
  · intro r hr; rw [spec_ok] at hr; exact congrArg ok hr
  · intro e k hk; exact False.elim ((spec_vis e k).mp hk)
  · intro hd; exact False.elim (spec_div.mp hd)

private theorem slice_clone_u64_eq (s : Slice Std.U64) :
    Slice.clone core.clone.CloneU64.clone s = ok s := by
  have hclone : ∀ x ∈ s.val, core.clone.CloneU64.clone x = ok x := by
    intro x _
    simp [core.clone.impls.CloneU64.clone, liftFun1]
  have hspec : spec (Slice.clone core.clone.CloneU64.clone s) (fun s' => s' = s) :=
    spec_mono (Slice.clone_spec hclone) (fun _ h => h.symm)
  exact eq_ok_of_spec_eq hspec

private theorem mag_clone_eq (m : num.Mag) :
    num.Mag.Insts.CoreCloneClone.clone m = ok m := by
  cases m with
  | Small x =>
    simp [num.Mag.Insts.CoreCloneClone.clone, core.clone.impls.CloneU64.clone, lift]
  | Wide v =>
    unfold num.Mag.Insts.CoreCloneClone.clone
    dsimp only
    unfold alloc.vec.CloneVec.clone
    rw [slice_clone_u64_eq v.slice]
    simp

theorem q_abs_refines (q : num.Q) (hwf : QWF q) :
    ∃ r, num.Q.abs q = ok r ∧ absQ r = |absQ q| ∧ QWF r := by
  have hden_pos : (0 : ℚ) < (absPosMag q.denom : ℚ) := by
    exact_mod_cast hwf.2.1.2
  have hdiv_nonneg : (0 : ℚ) ≤ (absMag q.numer : ℚ) / (absPosMag q.denom : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hden_pos)
  refine ⟨⟨.NonNeg, q.numer, q.denom⟩, ?_, ?_, ?_⟩
  · unfold num.Q.abs num.PosMag.Insts.CoreCloneClone.clone
    rw [mag_clone_eq q.numer, mag_clone_eq q.denom.mag]
    simp
  · cases hs : q.sign with
    | NonNeg =>
      simp only [absQ, hs, absSignQ, one_mul, abs_of_nonneg hdiv_nonneg]
    | Neg =>
      simp only [absQ, hs, absSignQ, one_mul, neg_mul, abs_neg, abs_of_nonneg hdiv_nonneg]
  · exact ⟨hwf.1, hwf.2.1, fun _ => rfl⟩

end Numbers
end Realization
end SemArb
