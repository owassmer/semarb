import Exact.Funs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Realization.NumbersMag: Full arbitrary-precision `Mag`, `PosMag`, `Int`, & `PosQ.of` proofs

Machine-checked refinements for EVERY operation of `exact::num::{Mag, PosMag, Int}` and
cofactor-carrying Euclidean reduction (`descend`, `PosQ::of`) in the fallback-free Charon + Aeneas
`--release` model (`Exact.Types`, `Exact.Funs`), across BOTH the `Small` (64-bit) and growable
`Wide` (`Limbs { words }`, base `2^64`) paths:

- `split_u128`, `join_u128`, `and_then`, `zeros`, `radix_complement`
- `Mag::{zero, one, from_u64, from_u128, from_limbs, is_zero, is_one, is_even, limb_len, limb_at,
  clone, compare, add, difference, minus, twice_plus, mul, div_rem}`
- `PosMag::{one, from_u64, from_mag, as_mag, into_mag, is_one, clone, compare, mul, plus}`
- `Int::{of, is_even, plus, plus_one, compare, clone}`
- `descend`, `PosQ.of` (proving exact ratio, lowest-terms `Nat.Coprime` via Bezout invariant
  `a * e = b * c + 1`, and tight output limb bounds)

Zero `sorryAx`, zero fallbacks, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

set_option autoImplicit false

namespace SemArb
namespace Realization
namespace Numbers

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow exact

universe u

@[simp] theorem ok_bind {α β : Type u} (x : α) (f : α → Result β) :
    (do let y ← ok x; f y) = f x := bind_tc_ok x f

private theorem usize_add1_spec (i : Std.Usize) (h : i.val + 1 ≤ Usize.max) :
    (i + 1#usize) ⦃ j => j.val = i.val + 1 ⦄ := by
  have hs := Usize.add_spec (x := i) (y := 1#usize) (by simpa using h)
  exact spec_mono hs (fun j hj => by simpa using hj)

private theorem usize_sub1_spec (i : Std.Usize) (h : 0 < i.val) :
    (i - 1#usize) ⦃ j => j.val = i.val - 1 ⦄ := by
  have hs := Usize.sub_spec (x := i) (y := 1#usize) (by simp; omega)
  exact spec_mono hs (fun j hj => by simpa using hj.1)

private theorem u32_sub1_spec (i : Std.U32) (h : 0 < i.val) :
    (i - 1#u32) ⦃ j => j.val = i.val - 1 ⦄ := by
  have hs := U32.sub_spec (x := i) (y := 1#u32) (by simp; omega)
  exact spec_mono hs (fun j hj => by simpa using hj.1)

/-! ## 1. Abstraction maps, invariants, and helpers -/

/-- Base `2^64` for little-endian limb vectors of `exact::num::Mag::Wide`. -/
def limbBase : Nat := 2 ^ 64

/-- Mathematical value of a little-endian `List Std.U64` in base `2^64`. -/
def absLimbs : List Std.U64 → Nat
  | [] => 0
  | x :: xs => x.val + limbBase * absLimbs xs

/-- Mathematical natural value of `exact::num::Mag`. -/
def absMag : num.Mag → Nat
  | .Small x => x.val
  | .Wide limbs => absLimbs limbs.words.val

/-- Mathematical natural value of `exact::num::PosMag`. -/
def absPosMag (p : num.PosMag) : Nat :=
  absMag p.mag

/-- Canonical limb count matching `exact::num::Mag::limb_len`. -/
def limbCount : num.Mag → Nat
  | .Small v => if v.val = 0 then 0 else 1
  | .Wide limbs => limbs.words.val.length

/-- Mathematical value of limb `i` of `m` (`0` past the end), matching `exact::num::Mag::limb_at`. -/
def limbAtNat (m : num.Mag) (i : Nat) : Nat :=
  match m with
  | .Small v => if i = 0 then v.val else 0
  | .Wide limbs =>
    if h : i < limbs.words.val.length then (limbs.words.val[i]'h).val else 0

/-- Value of the lowest `k` limbs of `m` in base `2^64`. -/
def magPrefixVal (m : num.Mag) : Nat → Nat
  | 0 => 0
  | k + 1 => magPrefixVal m k + limbBase ^ k * limbAtNat m k

/-- Canonical well-formedness of `exact::num::Mag`: `Wide` has at least two limbs and its
most-significant limb is nonzero (so `Wide` is always `≥ 2^64 > 0` and never overlaps `Small`). -/
def MagWF : num.Mag → Prop
  | .Small _ => True
  | .Wide limbs =>
    2 ≤ limbs.words.val.length ∧
    match limbs.words.val.getLast? with
    | some last => last.val ≠ 0
    | none => False

/-- Canonical well-formedness of `exact::num::PosMag`: well-formed and strictly positive. -/
def PosMagWF (p : num.PosMag) : Prop :=
  MagWF p.mag ∧ 0 < absMag p.mag

/-- Sign multiplier in `ℤ` (`+1` for `Pos`, `-1` for `Neg`). -/
def absSignZ : num.Sign → ℤ
  | .Pos => 1
  | .Neg => -1

/-- Sign multiplier in `ℚ` (`+1` for `Pos`, `-1` for `Neg`). -/
def absSignQ : num.Sign → ℚ
  | .Pos => 1
  | .Neg => -1

/-- Mathematical integer value of `exact::num::Int`. -/
def absInt : num.Int → ℤ
  | .Zero => 0
  | .Of .Pos mag => (absPosMag mag : ℤ)
  | .Of .Neg mag => -(absPosMag mag : ℤ)

/-- Canonical well-formedness of `exact::num::Int`. -/
def IntWF : num.Int → Prop
  | .Zero => True
  | .Of _ mag => PosMagWF mag

/-- Limb count of `exact::num::Int` (`0` for `Zero`). -/
def intLimbs : num.Int → Nat
  | .Zero => 0
  | .Of _ mag => limbCount mag.mag

/-- Mathematical rational value of `exact::num::PosQ`. -/
def absPosQ (q : num.PosQ) : ℚ :=
  (absPosMag q.numer : ℚ) / (absPosMag q.denom : ℚ)

/-- Canonical well-formedness of `exact::num::PosQ`: positive well-formed numerator and denominator
in lowest terms (`Nat.Coprime`). -/
def PosQWF (q : num.PosQ) : Prop :=
  PosMagWF q.numer ∧ PosMagWF q.denom ∧ Nat.Coprime (absPosMag q.numer) (absPosMag q.denom)

/-- Maximum limb count of numerator and denominator of `exact::num::PosQ`. -/
def posQLimbs (q : num.PosQ) : Nat :=
  max (limbCount q.numer.mag) (limbCount q.denom.mag)

/-- Ordering relation denoted by `exact::num::Cmp` on any linear order. -/
def cmpRel {α : Type _} [LT α] (c : num.Cmp) (a b : α) : Prop :=
  match c with
  | .Less => a < b
  | .Equal => a = b
  | .Greater => b < a

/-- Bridge from Aeneas WP `spec` (`m ⦃ p ⦄`) to `∃ r, m = ok r ∧ p r`. -/
theorem exists_ok_of_spec {α : Type _} {m : Result α} {p : α → Prop}
    (h : spec m p) : ∃ r, m = ok r ∧ p r := by
  refine Result.cases m ?_ ?_ ?_ h
  · intro r hr
    rw [spec_ok] at hr
    exact ⟨r, rfl, hr⟩
  · intro e k hk
    exact False.elim ((spec_vis e k).mp hk)
  · intro hd
    exact False.elim (spec_div.mp hd)

theorem eq_ok_of_spec_eq {α : Type _} {m : Result α} {a : α}
    (h : spec m (fun x => x = a)) : m = ok a := by
  obtain ⟨r, hok, hr⟩ := exists_ok_of_spec h
  subst hr
  exact hok

private theorem array_index_eq_ok {α : Type _} {n : Std.Usize} (a : Array α n) (i : Std.Usize)
    (hi : i.val < a.val.length) :
    Array.index_usize a i = ok (a.val[i.val]'hi) :=
  eq_ok_of_spec_eq (Array.index_usize_spec a i (by simpa [Array.length] using hi))

private theorem slice_index_eq_ok {α : Type _} (s : Slice α) (i : Std.Usize)
    (hi : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val[i.val]'hi) :=
  eq_ok_of_spec_eq (Slice.index_usize_spec s i (by simpa [Slice.length] using hi))

theorem spec_of_exists_ok {α : Type _} {m : Result α} {p : α → Prop}
    (h : ∃ r, m = ok r ∧ p r) : spec m p := by
  obtain ⟨r, hok, hr⟩ := h
  rw [hok, spec_ok]
  exact hr

theorem spec_bind_iff {α β : Type _} {m : Result α} {f : α → Result β} {p : β → Prop}
    (hm : spec m (fun x => spec (f x) p)) : spec (m >>= f) p :=
  WP.spec_bind hm (fun _ hx => hx)

/-! ## 2. Pure algebraic lemmas on `absLimbs`, `magPrefixVal`, and `limbCount` -/

theorem limbBase_pos : 0 < limbBase := by
  unfold limbBase; positivity

theorem limbBase_eq : limbBase = 2 ^ 64 := rfl

theorem u64_val_lt_limbBase (x : Std.U64) : x.val < limbBase := by
  unfold limbBase
  exact x.bv.isLt

theorem u64_max_const_val : (core.num.U64.MAX).val = limbBase - 1 := by
  simp [core.num.U64.MAX, U64.rMax, U64.max, U64.numBits, limbBase]

theorem usize_max_ge_u32_max : U32.max ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h
  · omega
  · rw [h]; simp [U32.max, U64.max, U32.numBits, U64.numBits]

theorem small_eq_wide_promotion_val (x : Std.U64) :
    absMag (.Small x) = absLimbs [x] := by
  simp [absMag, absLimbs]

theorem absLimbs_append (xs ys : List Std.U64) :
    absLimbs (xs ++ ys) = absLimbs xs + limbBase ^ xs.length * absLimbs ys := by
  induction xs with
  | nil => simp [absLimbs]
  | cons x xs ih =>
    simp only [List.cons_append, absLimbs, List.length_cons, ih]
    rw [pow_succ']
    ring

theorem absLimbs_snoc (xs : List Std.U64) (y : Std.U64) :
    absLimbs (xs ++ [y]) = absLimbs xs + limbBase ^ xs.length * y.val := by
  rw [absLimbs_append]
  simp [absLimbs]

theorem absLimbs_take_drop (xs : List Std.U64) (k : Nat) (hk : k ≤ xs.length) :
    absLimbs xs = absLimbs (xs.take k) + limbBase ^ k * absLimbs (xs.drop k) := by
  have hlen : (xs.take k).length = k := List.length_take_of_le hk
  conv_lhs => rw [← List.take_append_drop k xs]
  rw [absLimbs_append, hlen]

theorem absLimbs_take_succ (xs : List Std.U64) (k : Nat) (hk : k < xs.length) :
    absLimbs (xs.take (k + 1)) = absLimbs (xs.take k) + limbBase ^ k * (xs[k]'hk).val := by
  rw [List.take_succ_eq_append_getElem hk, absLimbs_snoc, List.length_take_of_le (Nat.le_of_lt hk)]

theorem absLimbs_drop_eq_cons (xs : List Std.U64) (k : Nat) (hk : k < xs.length) :
    absLimbs (xs.drop k) = (xs[k]'hk).val + limbBase * absLimbs (xs.drop (k + 1)) := by
  rw [List.drop_eq_getElem_cons hk, absLimbs]

theorem absLimbs_lt_pow (xs : List Std.U64) : absLimbs xs < limbBase ^ xs.length := by
  induction xs with
  | nil => simp [absLimbs]
  | cons x xs ih =>
    simp only [absLimbs, List.length_cons]
    have hx : x.val < limbBase := u64_val_lt_limbBase x
    have hmul : limbBase * absLimbs xs + limbBase ≤ limbBase * limbBase ^ xs.length := by
      have : absLimbs xs + 1 ≤ limbBase ^ xs.length := ih
      calc limbBase * absLimbs xs + limbBase
          = limbBase * (absLimbs xs + 1) := by ring
        _ ≤ limbBase * limbBase ^ xs.length := Nat.mul_le_mul_left _ this
    rw [pow_succ']
    omega

theorem absLimbs_ge_pow_of_last_ne_zero :
    ∀ (l : List Std.U64) (last : Std.U64),
      l.getLast? = some last → last.val ≠ 0 → limbBase ^ (l.length - 1) ≤ absLimbs l
  | [], _, h, _ => by simp at h
  | [x], last, h, hnz => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    simp only [absLimbs, List.length_singleton, Nat.sub_self, pow_zero, mul_zero, add_zero]
    exact Nat.pos_of_ne_zero hnz
  | x :: y :: xs, last, h, hnz => by
    have hlast : (y :: xs).getLast? = some last := by
      simpa [List.getLast?_cons_cons] using h
    have ih := absLimbs_ge_pow_of_last_ne_zero (y :: xs) last hlast hnz
    have hlen : (x :: y :: xs).length - 1 = xs.length + 1 := by simp
    have hpow : limbBase ^ (xs.length + 1) = limbBase * limbBase ^ ((y :: xs).length - 1) := by
      simp [pow_succ']
    have hmul : limbBase * limbBase ^ ((y :: xs).length - 1) ≤ limbBase * absLimbs (y :: xs) :=
      Nat.mul_le_mul_left _ ih
    have habs : absLimbs (x :: y :: xs) = x.val + limbBase * absLimbs (y :: xs) := rfl
    rw [hlen, hpow, habs]
    omega

theorem absLimbs_pos_of_last_ne_zero (l : List Std.U64) (last : Std.U64)
    (h : l.getLast? = some last) (hnz : last.val ≠ 0) : 0 < absLimbs l := by
  have hge := absLimbs_ge_pow_of_last_ne_zero l last h hnz
  have hpos : 0 < limbBase ^ (l.length - 1) := Nat.pow_pos limbBase_pos
  omega

theorem wide_wf_pos (limbs : num.Limbs) (hwf : MagWF (.Wide limbs)) :
    0 < absMag (.Wide limbs) := by
  rcases hwf with ⟨_, hlast⟩
  cases hl : limbs.words.val.getLast? with
  | none => rw [hl] at hlast; exact False.elim hlast
  | some last =>
    rw [hl] at hlast
    exact absLimbs_pos_of_last_ne_zero limbs.words.val last hl hlast

theorem wide_wf_ge_base (limbs : num.Limbs) (hwf : MagWF (.Wide limbs)) :
    limbBase ≤ absMag (.Wide limbs) := by
  rcases hwf with ⟨hlen, hlast⟩
  cases hl : limbs.words.val.getLast? with
  | none => rw [hl] at hlast; exact False.elim hlast
  | some last =>
    rw [hl] at hlast
    have hge := absLimbs_ge_pow_of_last_ne_zero limbs.words.val last hl hlast
    have hpow : limbBase ≤ limbBase ^ (limbs.words.val.length - 1) := by
      calc limbBase = limbBase ^ 1 := (pow_one _).symm
        _ ≤ limbBase ^ (limbs.words.val.length - 1) := Nat.pow_le_pow_right limbBase_pos (by omega)
    exact le_trans hpow hge

theorem wide_wf_gt_one (limbs : num.Limbs) (hwf : MagWF (.Wide limbs)) :
    1 < absMag (.Wide limbs) := by
  have hge := wide_wf_ge_base limbs hwf
  have hb : 2 ≤ limbBase := by unfold limbBase; norm_num
  omega

theorem absLimbs_set (xs : List Std.U64) (i : Nat) (v : Std.U64) (hi : i < xs.length) :
    absLimbs (xs.set i v) + limbBase ^ i * (xs[i]'hi).val =
      absLimbs xs + limbBase ^ i * v.val := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, absLimbs, pow_zero, one_mul, List.getElem_cons_zero]
      omega
    | succ i =>
      simp only [List.set_cons_succ, absLimbs, List.getElem_cons_succ]
      have hi' : i < xs.length := by simpa using hi
      have hrec := ih i hi'
      rw [pow_succ']
      have hmul : limbBase * (absLimbs (xs.set i v) + limbBase ^ i * (xs[i]'hi').val) =
          limbBase * (absLimbs xs + limbBase ^ i * v.val) := congrArg (limbBase * ·) hrec
      linarith

theorem absLimbs_set_eq_of_zero (xs : List Std.U64) (i : Nat) (v : Std.U64) (hi : i < xs.length)
    (hz : (xs[i]'hi).val = 0) :
    absLimbs (xs.set i v) = absLimbs xs + limbBase ^ i * v.val := by
  have h := absLimbs_set xs i v hi
  rw [hz, mul_zero, add_zero] at h
  exact h

theorem absLimbs_replicate_zero (n : Nat) :
    absLimbs (List.replicate n 0#u64) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ, absLimbs, ih]

theorem absLimbs_zero_of_all_zero (xs : List Std.U64)
    (hz : ∀ j (hj : j < xs.length), (xs[j]'hj).val = 0) : absLimbs xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x.val = 0 := hz 0 (by simp)
    have hxs : absLimbs xs = 0 := ih (fun j hj => hz (j + 1) (by simpa using hj))
    simp [absLimbs, hx, hxs]

theorem absLimbs_take_eq_of_trailing_zero (xs : List Std.U64) (k : Nat) (hk : k ≤ xs.length)
    (hz : ∀ j, k ≤ j → (hj : j < xs.length) → (xs[j]'hj).val = 0) :
    absLimbs (xs.take k) = absLimbs xs := by
  rw [absLimbs_take_drop xs k hk]
  have hdrop : absLimbs (xs.drop k) = 0 := by
    apply absLimbs_zero_of_all_zero
    intro j hj
    have hj' : k + j < xs.length := by rw [List.length_drop] at hj; omega
    simpa [List.getElem_drop] using hz (k + j) (Nat.le_add_right k j) hj'
  rw [hdrop, mul_zero, add_zero]

theorem absLimbs_lt_of_last_lt {xs ys : List Std.U64}
    (hlen : xs.length = ys.length) (k : Nat) (hk : k < xs.length)
    (hlt : (xs[k]'hk).val < (ys[k]'(hlen ▸ hk)).val)
    (heq : ∀ j, k < j → (hj : j < xs.length) → (xs[j]'hj).val = (ys[j]'(hlen ▸ hj)).val) :
    absLimbs xs < absLimbs ys := by
  have hk1 : k + 1 ≤ xs.length := hk
  have hk1y : k + 1 ≤ ys.length := hlen ▸ hk1
  rw [absLimbs_take_drop xs (k + 1) hk1, absLimbs_take_drop ys (k + 1) hk1y]
  have hdrop : xs.drop (k + 1) = ys.drop (k + 1) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro j hj1 hj2
      have hjx : k + 1 + j < xs.length := by rw [List.length_drop] at hj1; omega
      have hveq := heq (k + 1 + j) (by omega) hjx
      simpa [List.getElem_drop] using UScalar.eq_of_val_eq hveq
  rw [hdrop]
  rw [absLimbs_take_succ xs k hk, absLimbs_take_succ ys k (hlen ▸ hk)]
  have hlt_take : absLimbs (xs.take k) < limbBase ^ k := by
    have := absLimbs_lt_pow (xs.take k)
    rwa [List.length_take_of_le (Nat.le_of_lt hk)] at this
  have hstep : limbBase ^ k * ((xs[k]'hk).val + 1) ≤ limbBase ^ k * (ys[k]'(hlen ▸ hk)).val :=
    Nat.mul_le_mul_left _ hlt
  have hmul_expand : limbBase ^ k * ((xs[k]'hk).val + 1) = limbBase ^ k * (xs[k]'hk).val + limbBase ^ k := by
    ring
  omega

theorem magPrefixVal_wide (limbs : num.Limbs) (k : Nat) (hk : k ≤ limbs.words.val.length) :
    magPrefixVal (.Wide limbs) k = absLimbs (limbs.words.val.take k) := by
  induction k with
  | zero => simp [magPrefixVal, absLimbs]
  | succ k ih =>
    have hk' : k < limbs.words.val.length := hk
    rw [magPrefixVal, ih (Nat.le_of_lt hk'), absLimbs_take_succ limbs.words.val k hk']
    simp [limbAtNat, hk']

theorem magPrefixVal_eq_absMag (m : num.Mag) (k : Nat) (hk : limbCount m ≤ k) :
    magPrefixVal m k = absMag m := by
  induction k with
  | zero =>
    cases m with
    | Small v =>
      simp only [limbCount] at hk
      split at hk
      · rename_i hv; simp [magPrefixVal, absMag, hv]
      · omega
    | Wide l =>
      simp only [limbCount] at hk
      have hnil : l.words.val = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hk)
      simp [magPrefixVal, absMag, hnil, absLimbs]
  | succ k ih =>
    by_cases hle : limbCount m ≤ k
    · rw [magPrefixVal, ih hle]
      have hat : limbAtNat m k = 0 := by
        cases m with
        | Small v =>
          simp only [limbCount] at hle
          simp only [limbAtNat]
          split at hle
          · rename_i hv; split <;> simp [hv]
          · have hk0 : k ≠ 0 := by omega
            simp [hk0]
        | Wide l =>
          simp only [limbCount] at hle
          simp [limbAtNat, Nat.not_lt.mpr hle]
      simp [hat]
    · have heq : limbCount m = k + 1 := by omega
      cases m with
      | Small v =>
        simp only [limbCount] at heq
        split at heq
        · omega
        · have hk0 : k = 0 := by omega
          subst hk0
          simp [magPrefixVal, limbAtNat, absMag]
      | Wide l =>
        simp only [limbCount] at heq
        rw [magPrefixVal_wide l (k + 1) (by omega)]
        simp [absMag, ← heq]

theorem absMag_lt_pow_limbCount (m : num.Mag) : absMag m < limbBase ^ limbCount m := by
  cases m with
  | Small v =>
    simp only [limbCount, absMag]
    split
    · rename_i hv; simp [hv]
    · simp only [pow_one]; exact u64_val_lt_limbBase v
  | Wide l =>
    simp only [limbCount, absMag]
    exact absLimbs_lt_pow l.words.val

theorem absMag_ge_pow_pred_limbCount (m : num.Mag) (hwf : MagWF m) (hpos : 0 < absMag m) :
    limbBase ^ (limbCount m - 1) ≤ absMag m := by
  cases m with
  | Small v =>
    simp only [absMag] at hpos
    have hnz : v.val ≠ 0 := Nat.ne_of_gt hpos
    simp [limbCount, hnz, absMag]
    omega
  | Wide l =>
    rcases hwf with ⟨_, hlast⟩
    cases hl : l.words.val.getLast? with
    | none => rw [hl] at hlast; exact False.elim hlast
    | some last =>
      rw [hl] at hlast
      exact absLimbs_ge_pow_of_last_ne_zero l.words.val last hl hlast

theorem limbCount_le_of_le {a b : num.Mag} (hwfa : MagWF a) (hle : absMag a ≤ absMag b) :
    limbCount a ≤ limbCount b := by
  by_cases ha0 : absMag a = 0
  · cases a with
    | Small v =>
      simp only [absMag] at ha0
      simp [limbCount, ha0]
    | Wide l =>
      have := wide_wf_pos l hwfa
      omega
  · have hapos : 0 < absMag a := Nat.pos_of_ne_zero ha0
    by_contra hgt
    have hlt : limbCount b < limbCount a := Nat.lt_of_not_le hgt
    have h1 : absMag b < limbBase ^ limbCount b := absMag_lt_pow_limbCount b
    have h2 : limbBase ^ limbCount b ≤ limbBase ^ (limbCount a - 1) :=
      Nat.pow_le_pow_right limbBase_pos (by omega)
    have h3 : limbBase ^ (limbCount a - 1) ≤ absMag a :=
      absMag_ge_pow_pred_limbCount a hwfa hapos
    omega

theorem limbCount_lt_implies_absMag_lt {a b : num.Mag} (hwfb : MagWF b)
    (hlt : limbCount a < limbCount b) : absMag a < absMag b := by
  have hbpos : 0 < absMag b := by
    cases b with
    | Small v =>
      by_cases hv : v.val = 0
      · simp [limbCount, hv] at hlt
      · simp [absMag]; omega
    | Wide l => exact wide_wf_pos l hwfb
  have h1 : absMag a < limbBase ^ limbCount a := absMag_lt_pow_limbCount a
  have h2 : limbBase ^ limbCount a ≤ limbBase ^ (limbCount b - 1) :=
    Nat.pow_le_pow_right limbBase_pos (by omega)
  have h3 : limbBase ^ (limbCount b - 1) ≤ absMag b :=
    absMag_ge_pow_pred_limbCount b hwfb hbpos
  omega

theorem mag_getLast_of_length_pos {α : Type _} (l : List α) (h : 0 < l.length) :
    l.getLast? = some (l[l.length - 1]'(by omega)) := by
  rw [List.getLast?_eq_getElem?]
  simp [List.getElem?_eq_getElem (by omega : l.length - 1 < l.length)]

theorem coprime_of_bezout_nat {p q r s : Nat} (h : p * r = q * s + 1) : Nat.Coprime p q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd1 : Nat.gcd p q ∣ p * r := dvd_mul_of_dvd_left (Nat.gcd_dvd_left p q) r
  have hd2 : Nat.gcd p q ∣ q * s := dvd_mul_of_dvd_left (Nat.gcd_dvd_right p q) s
  have hd3 : Nat.gcd p q ∣ 1 := by
    have := Nat.dvd_sub hd1 hd2
    rw [h, Nat.add_sub_cancel_left] at this
    exact this
  exact Nat.eq_one_of_dvd_one hd3

/-! ## 3. Exact bit-level specs for `split_u128` and `join_u128` -/

private theorem spec_bind_pair {α₁ α₂ β : Type _} {m : Result (α₁ × α₂)}
    {f : α₁ → α₂ → Result β} {P : α₁ × α₂ → Prop} {Q : β → Prop}
    (hm : m ⦃ P ⦄) (hf : ∀ x y, P (x, y) → f x y ⦃ Q ⦄) :
    (do let (x, y) ← m; f x y) ⦃ Q ⦄ :=
  WP.spec_bind hm (fun ⟨x, y⟩ hp => hf x y hp)

private theorem bv_fromLEBytes_u64_testBit (bs : List Std.U8) (hlen : bs.length = 8) (k : Nat) :
    ((⟨(BitVec.fromLEBytes (bs.map U8.bv)).cast (by simp [hlen])⟩ : Std.U64).val).testBit k =
      if h : k < 64 then ((bs[k / 8]'(by omega)).bv.toNat).testBit (k % 8) else false := by
  have hcast :
      ((⟨(BitVec.fromLEBytes (bs.map U8.bv)).cast (by simp [hlen])⟩ : Std.U64).val).testBit k =
        ((BitVec.fromLEBytes (bs.map U8.bv)).cast (m := 64) (by simp [hlen]))[k]! := by
    rw [BitVec.getElem!_eq_testBit_toNat]; rfl
  rw [hcast, BitVec.getElem!_cast, BitVec.fromLEBytes_getElem!]
  by_cases hk : k < 64
  · rw [dif_pos hk]
    have hlt : k / 8 < (bs.map U8.bv).length := by simp [hlen]; omega
    rw [← List.Inhabited_getElem_eq_getElem! _ _ hlt]
    simp [List.getElem_map, Byte.testBit]
  · rw [dif_neg hk]
    have hge : (bs.map U8.bv).length ≤ k / 8 := by simp [hlen]; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none hge]
    simp [Byte.testBit_default]

private theorem bv_fromLEBytes_u128_testBit (bs : List Std.U8) (hlen : bs.length = 16) (k : Nat) :
    ((⟨(BitVec.fromLEBytes (bs.map U8.bv)).cast (by simp [hlen])⟩ : Std.U128).val).testBit k =
      if h : k < 128 then ((bs[k / 8]'(by omega)).bv.toNat).testBit (k % 8) else false := by
  have hcast :
      ((⟨(BitVec.fromLEBytes (bs.map U8.bv)).cast (by simp [hlen])⟩ : Std.U128).val).testBit k =
        ((BitVec.fromLEBytes (bs.map U8.bv)).cast (m := 128) (by simp [hlen]))[k]! := by
    rw [BitVec.getElem!_eq_testBit_toNat]; rfl
  rw [hcast, BitVec.getElem!_cast, BitVec.fromLEBytes_getElem!]
  by_cases hk : k < 128
  · rw [dif_pos hk]
    have hlt : k / 8 < (bs.map U8.bv).length := by simp [hlen]; omega
    rw [← List.Inhabited_getElem_eq_getElem! _ _ hlt]
    simp [List.getElem_map, Byte.testBit]
  · rw [dif_neg hk]
    have hge : (bs.map U8.bv).length ≤ k / 8 := by simp [hlen]; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none hge]
    simp [Byte.testBit_default]

private theorem u128_toLEBytes_getElem_testBit (x : Std.U128) (i j : Nat)
    (hi : i < 16) (hj : j < 8) :
    (((x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))[i]'(by
        simp [BitVec.toLEBytes_length]; omega)).bv.toNat).testBit j =
      x.val.testBit (8 * i + j) := by
  rw [List.getElem_map]
  change (x.bv.toLEBytes[i]'(by simp [BitVec.toLEBytes_length]; omega)).testBit j =
    x.bv.toNat.testBit (8 * i + j)
  rw [List.Inhabited_getElem_eq_getElem! _ _ (by simp [BitVec.toLEBytes_length]; omega),
      BitVec.toLEBytes_getElem!_testBit x.bv i j hj, BitVec.getElem!_eq_testBit_toNat]

private theorem u64_toLEBytes_getElem_testBit (x : Std.U64) (i j : Nat)
    (hi : i < 8) (hj : j < 8) :
    (((x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))[i]'(by
        simp [BitVec.toLEBytes_length]; omega)).bv.toNat).testBit j =
      x.val.testBit (8 * i + j) := by
  rw [List.getElem_map]
  change (x.bv.toLEBytes[i]'(by simp [BitVec.toLEBytes_length]; omega)).testBit j =
    x.bv.toNat.testBit (8 * i + j)
  rw [List.Inhabited_getElem_eq_getElem! _ _ (by simp [BitVec.toLEBytes_length]; omega),
      BitVec.toLEBytes_getElem!_testBit x.bv i j hj, BitVec.getElem!_eq_testBit_toNat]

@[step]
theorem split_u128_spec (x : Std.U128) :
    num.split_u128 x ⦃ p =>
      p.lo.val = x.val % limbBase ∧
      p.hi.val = x.val / limbBase ∧
      p.lo.val + limbBase * p.hi.val = x.val ⦄ := by
  unfold num.split_u128
  simp only [lift, ok_bind]
  set b := core.num.U128.to_le_bytes x
  have hbval : b.val = x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
    simp [b, core.num.U128.to_le_bytes, Array.from_val]
  have hblen : b.val.length = 16 := by simp [hbval, BitVec.toLEBytes_length]
  have h0 : Array.index_usize b 0#usize = ok (b.val[0]'(by omega)) := array_index_eq_ok b 0#usize (by rw [hblen]; decide)
  have h1 : Array.index_usize b 1#usize = ok (b.val[1]'(by omega)) := array_index_eq_ok b 1#usize (by rw [hblen]; decide)
  have h2 : Array.index_usize b 2#usize = ok (b.val[2]'(by omega)) := array_index_eq_ok b 2#usize (by rw [hblen]; decide)
  have h3 : Array.index_usize b 3#usize = ok (b.val[3]'(by omega)) := array_index_eq_ok b 3#usize (by rw [hblen]; decide)
  have h4 : Array.index_usize b 4#usize = ok (b.val[4]'(by omega)) := array_index_eq_ok b 4#usize (by rw [hblen]; decide)
  have h5 : Array.index_usize b 5#usize = ok (b.val[5]'(by omega)) := array_index_eq_ok b 5#usize (by rw [hblen]; decide)
  have h6 : Array.index_usize b 6#usize = ok (b.val[6]'(by omega)) := array_index_eq_ok b 6#usize (by rw [hblen]; decide)
  have h7 : Array.index_usize b 7#usize = ok (b.val[7]'(by omega)) := array_index_eq_ok b 7#usize (by rw [hblen]; decide)
  have h8 : Array.index_usize b 8#usize = ok (b.val[8]'(by omega)) := array_index_eq_ok b 8#usize (by rw [hblen]; decide)
  have h9 : Array.index_usize b 9#usize = ok (b.val[9]'(by omega)) := array_index_eq_ok b 9#usize (by rw [hblen]; decide)
  have h10 : Array.index_usize b 10#usize = ok (b.val[10]'(by omega)) := array_index_eq_ok b 10#usize (by rw [hblen]; decide)
  have h11 : Array.index_usize b 11#usize = ok (b.val[11]'(by omega)) := array_index_eq_ok b 11#usize (by rw [hblen]; decide)
  have h12 : Array.index_usize b 12#usize = ok (b.val[12]'(by omega)) := array_index_eq_ok b 12#usize (by rw [hblen]; decide)
  have h13 : Array.index_usize b 13#usize = ok (b.val[13]'(by omega)) := array_index_eq_ok b 13#usize (by rw [hblen]; decide)
  have h14 : Array.index_usize b 14#usize = ok (b.val[14]'(by omega)) := array_index_eq_ok b 14#usize (by rw [hblen]; decide)
  have h15 : Array.index_usize b 15#usize = ok (b.val[15]'(by omega)) := array_index_eq_ok b 15#usize (by rw [hblen]; decide)
  rw [h0, ok_bind, h1, ok_bind, h2, ok_bind, h3, ok_bind, h4, ok_bind, h5, ok_bind,
      h6, ok_bind, h7, ok_bind]
  rw [h8, ok_bind, h9, ok_bind, h10, ok_bind, h11, ok_bind, h12, ok_bind, h13, ok_bind,
      h14, ok_bind, h15, ok_bind]
  simp only [lift, ok_bind, spec_ok]
  let loBytes : List Std.U8 :=
    [b.val[0]'(by omega), b.val[1]'(by omega), b.val[2]'(by omega), b.val[3]'(by omega),
     b.val[4]'(by omega), b.val[5]'(by omega), b.val[6]'(by omega), b.val[7]'(by omega)]
  let hiBytes : List Std.U8 :=
    [b.val[8]'(by omega), b.val[9]'(by omega), b.val[10]'(by omega), b.val[11]'(by omega),
     b.val[12]'(by omega), b.val[13]'(by omega), b.val[14]'(by omega), b.val[15]'(by omega)]
  have hlo : (core.num.U64.from_le_bytes (Array.make 8#usize loBytes rfl)).val = x.val % limbBase := by
    apply Nat.eq_of_testBit_eq
    intro k
    unfold core.num.U64.from_le_bytes limbBase
    have hmlen : (Array.make 8#usize loBytes rfl).val.length = 8 := by simp [loBytes]
    rw [bv_fromLEBytes_u64_testBit (Array.make 8#usize loBytes rfl).val hmlen k, Nat.testBit_mod_two_pow]
    by_cases hk : k < 64
    · rw [dif_pos hk, decide_eq_true hk, Bool.true_and]
      have hidx_eq : ∀ q (hq : q < 8), (Array.make 8#usize loBytes rfl).val[q]'(by omega) =
          (x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))[q]'(by
            simp [BitVec.toLEBytes_length]; omega) := by
        intro q hq
        interval_cases q <;> simp [loBytes, hbval]
      rw [hidx_eq (k / 8) (by omega), u128_toLEBytes_getElem_testBit x (k / 8) (k % 8) (by omega) (by omega)]
      congr 1; omega
    · rw [dif_neg hk, decide_eq_false hk, Bool.false_and]
  have hhi : (core.num.U64.from_le_bytes (Array.make 8#usize hiBytes rfl)).val = x.val / limbBase := by
    apply Nat.eq_of_testBit_eq
    intro k
    unfold core.num.U64.from_le_bytes limbBase
    have hmlen : (Array.make 8#usize hiBytes rfl).val.length = 8 := by simp [hiBytes]
    rw [bv_fromLEBytes_u64_testBit (Array.make 8#usize hiBytes rfl).val hmlen k, Nat.testBit_div_two_pow]
    by_cases hk : k < 64
    · rw [dif_pos hk]
      have hidx_eq : ∀ q (hq : q < 8), (Array.make 8#usize hiBytes rfl).val[q]'(by omega) =
          (x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))[8 + q]'(by
            simp [BitVec.toLEBytes_length]; omega) := by
        intro q hq
        interval_cases q <;> simp [hiBytes, hbval]
      rw [hidx_eq (k / 8) (by omega), u128_toLEBytes_getElem_testBit x (8 + k / 8) (k % 8) (by omega) (by omega)]
      congr 1; omega
    · rw [dif_neg hk]
      symm
      apply Nat.testBit_lt_two_pow
      have hx : x.val < 2 ^ 128 := x.bv.isLt
      exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨hlo, hhi, ?_⟩
  rw [hlo, hhi]
  have hdiv := Nat.mod_add_div x.val limbBase
  omega

@[step]
theorem join_u128_spec (lo hi : Std.U64) :
    num.join_u128 lo hi ⦃ r => r.val = lo.val + limbBase * hi.val ⦄ := by
  unfold num.join_u128
  simp only [lift, ok_bind]
  set lb := core.num.U64.to_le_bytes lo
  set hb := core.num.U64.to_le_bytes hi
  have hlbval : lb.val = lo.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
    simp [lb, core.num.U64.to_le_bytes, Array.from_val]
  have hhbval : hb.val = hi.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
    simp [hb, core.num.U64.to_le_bytes, Array.from_val]
  have hlblen : lb.val.length = 8 := by simp [hlbval, BitVec.toLEBytes_length]
  have hhblen : hb.val.length = 8 := by simp [hhbval, BitVec.toLEBytes_length]
  have hl0 : Array.index_usize lb 0#usize = ok (lb.val[0]'(by omega)) := array_index_eq_ok lb 0#usize (by rw [hlblen]; decide)
  have hl1 : Array.index_usize lb 1#usize = ok (lb.val[1]'(by omega)) := array_index_eq_ok lb 1#usize (by rw [hlblen]; decide)
  have hl2 : Array.index_usize lb 2#usize = ok (lb.val[2]'(by omega)) := array_index_eq_ok lb 2#usize (by rw [hlblen]; decide)
  have hl3 : Array.index_usize lb 3#usize = ok (lb.val[3]'(by omega)) := array_index_eq_ok lb 3#usize (by rw [hlblen]; decide)
  have hl4 : Array.index_usize lb 4#usize = ok (lb.val[4]'(by omega)) := array_index_eq_ok lb 4#usize (by rw [hlblen]; decide)
  have hl5 : Array.index_usize lb 5#usize = ok (lb.val[5]'(by omega)) := array_index_eq_ok lb 5#usize (by rw [hlblen]; decide)
  have hl6 : Array.index_usize lb 6#usize = ok (lb.val[6]'(by omega)) := array_index_eq_ok lb 6#usize (by rw [hlblen]; decide)
  have hl7 : Array.index_usize lb 7#usize = ok (lb.val[7]'(by omega)) := array_index_eq_ok lb 7#usize (by rw [hlblen]; decide)
  have hh0 : Array.index_usize hb 0#usize = ok (hb.val[0]'(by omega)) := array_index_eq_ok hb 0#usize (by rw [hhblen]; decide)
  have hh1 : Array.index_usize hb 1#usize = ok (hb.val[1]'(by omega)) := array_index_eq_ok hb 1#usize (by rw [hhblen]; decide)
  have hh2 : Array.index_usize hb 2#usize = ok (hb.val[2]'(by omega)) := array_index_eq_ok hb 2#usize (by rw [hhblen]; decide)
  have hh3 : Array.index_usize hb 3#usize = ok (hb.val[3]'(by omega)) := array_index_eq_ok hb 3#usize (by rw [hhblen]; decide)
  have hh4 : Array.index_usize hb 4#usize = ok (hb.val[4]'(by omega)) := array_index_eq_ok hb 4#usize (by rw [hhblen]; decide)
  have hh5 : Array.index_usize hb 5#usize = ok (hb.val[5]'(by omega)) := array_index_eq_ok hb 5#usize (by rw [hhblen]; decide)
  have hh6 : Array.index_usize hb 6#usize = ok (hb.val[6]'(by omega)) := array_index_eq_ok hb 6#usize (by rw [hhblen]; decide)
  have hh7 : Array.index_usize hb 7#usize = ok (hb.val[7]'(by omega)) := array_index_eq_ok hb 7#usize (by rw [hhblen]; decide)
  rw [hl0, ok_bind, hl1, ok_bind, hl2, ok_bind, hl3, ok_bind, hl4, ok_bind, hl5, ok_bind,
      hl6, ok_bind, hl7, ok_bind, hh0, ok_bind, hh1, ok_bind, hh2, ok_bind, hh3, ok_bind,
      hh4, ok_bind, hh5, ok_bind, hh6, ok_bind, hh7, ok_bind, spec_ok]
  let allBytes : List Std.U8 :=
    [lb.val[0]'(by omega), lb.val[1]'(by omega), lb.val[2]'(by omega), lb.val[3]'(by omega),
     lb.val[4]'(by omega), lb.val[5]'(by omega), lb.val[6]'(by omega), lb.val[7]'(by omega),
     hb.val[0]'(by omega), hb.val[1]'(by omega), hb.val[2]'(by omega), hb.val[3]'(by omega),
     hb.val[4]'(by omega), hb.val[5]'(by omega), hb.val[6]'(by omega), hb.val[7]'(by omega)]
  apply Nat.eq_of_testBit_eq
  intro k
  change (core.num.U128.from_le_bytes (Array.make 16#usize allBytes rfl)).val.testBit k =
    (lo.val + limbBase * hi.val).testBit k
  unfold core.num.U128.from_le_bytes limbBase
  have hall_len : (Array.make 16#usize allBytes rfl).val.length = 16 := by simp [allBytes]
  rw [bv_fromLEBytes_u128_testBit (Array.make 16#usize allBytes rfl).val hall_len k]
  have hlo_lt : lo.val < 2 ^ 64 := lo.bv.isLt
  have hhi_lt : hi.val < 2 ^ 64 := hi.bv.isLt
  have hsum_test : (lo.val + 2 ^ 64 * hi.val).testBit k =
      if k < 64 then lo.val.testBit k else hi.val.testBit (k - 64) := by
    by_cases hk : k < 64
    · rw [if_pos hk, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by rw [← Nat.pow_add]; congr 1; omega
      have hdiv : (lo.val + 2 ^ 64 * hi.val) / 2 ^ k = lo.val / 2 ^ k + 2 ^ (64 - k) * hi.val := by
        rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
      have heven : 2 ∣ 2 ^ (64 - k) * hi.val := by
        have h1 : 64 - k = (64 - k - 1) + 1 := by omega
        rw [h1, Nat.pow_succ]
        exact dvd_mul_of_dvd_left (dvd_mul_left 2 _) _
      rcases heven with ⟨m, hm⟩
      rw [hdiv, hm, Nat.add_mul_mod_self_left]
    · rw [if_neg hk, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ k = 2 ^ 64 * 2 ^ (k - 64) := by rw [← Nat.pow_add]; congr 1; omega
      have hdiv64 : (lo.val + 2 ^ 64 * hi.val) / 2 ^ 64 = hi.val := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
      rw [hpow, ← Nat.div_div_eq_div_mul, hdiv64]
  rw [hsum_test]
  by_cases hk128 : k < 128
  · rw [dif_pos hk128]
    by_cases hk64 : k < 64
    · rw [if_pos hk64]
      have hidx_eq : ∀ q (hq : q < 8), (Array.make 16#usize allBytes rfl).val[q]'(by omega) =
          (lo.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))[q]'(by
            simp [BitVec.toLEBytes_length]; omega) := by
        intro q hq
        interval_cases q <;> simp [allBytes, hlbval]
      rw [hidx_eq (k / 8) (by omega), u64_toLEBytes_getElem_testBit lo (k / 8) (k % 8) (by omega) (by omega)]
      congr 1; omega
    · rw [if_neg hk64]
      have hidx_eq : ∀ q (hq1 : 8 ≤ q) (hq2 : q < 16), (Array.make 16#usize allBytes rfl).val[q]'(by omega) =
          (hi.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))[q - 8]'(by
            simp [BitVec.toLEBytes_length]; omega) := by
        intro q hq1 hq2
        interval_cases q <;> simp [allBytes, hhbval]
      rw [hidx_eq (k / 8) (by omega) (by omega), u64_toLEBytes_getElem_testBit hi (k / 8 - 8) (k % 8) (by omega) (by omega)]
      congr 1; omega
  · rw [dif_neg hk128]
    have hge64 : ¬ (k < 64) := by omega
    rw [if_neg hge64]
    symm
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hhi_lt (Nat.pow_le_pow_right (by omega) (by omega)))

/-! ## 4. Clones, `and_then`, `zeros`, `Mag` constructors, predicates, and limb accessors -/

theorem slice_clone_u64_eq (s : Slice Std.U64) :
    Slice.clone core.clone.CloneU64.clone s = ok s := by
  have hclone : ∀ x ∈ s.val, core.clone.CloneU64.clone x = ok x := by
    intro x _
    simp [core.clone.impls.CloneU64.clone, liftFun1]
  have hspec : spec (Slice.clone core.clone.CloneU64.clone s) (fun s' => s' = s) :=
    spec_mono (Slice.clone_spec hclone) (fun _ h => h.symm)
  exact eq_ok_of_spec_eq hspec

theorem limbs_clone_eq (l : num.Limbs) :
    num.Limbs.Insts.CoreCloneClone.clone l = ok l := by
  unfold num.Limbs.Insts.CoreCloneClone.clone alloc.vec.CloneVec.clone
  rw [slice_clone_u64_eq l.words.slice]
  simp

theorem mag_clone_eq (m : num.Mag) :
    num.Mag.Insts.CoreCloneClone.clone m = ok m := by
  cases m with
  | Small x =>
    simp [num.Mag.Insts.CoreCloneClone.clone, core.clone.impls.CloneU64.clone, lift]
  | Wide l =>
    unfold num.Mag.Insts.CoreCloneClone.clone
    dsimp only
    rw [limbs_clone_eq l]
    simp

theorem posMag_clone_eq (p : num.PosMag) :
    num.PosMag.Insts.CoreCloneClone.clone p = ok p := by
  unfold num.PosMag.Insts.CoreCloneClone.clone
  rw [mag_clone_eq p.mag]
  simp

theorem sign_clone_eq (s : num.Sign) :
    num.Sign.Insts.CoreCloneClone.clone s = ok s := rfl

theorem int_clone_eq (z : num.Int) :
    num.Int.Insts.CoreCloneClone.clone z = ok z := by
  cases z with
  | Zero => rfl
  | Of s m =>
    unfold num.Int.Insts.CoreCloneClone.clone
    dsimp only
    rw [sign_clone_eq s, posMag_clone_eq m]
    simp

private theorem vec_index_eq_ok (v : alloc.vec.Vec Std.U64) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i =
      ok (v.val[i.val]'hi) := by
  rw [alloc.vec.Vec.index_slice_index]
  exact eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec v i (by simpa [alloc.vec.Vec.length] using hi))

private theorem vec_index_mut_eq_ok (v : alloc.vec.Vec Std.U64) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v i =
      ok (v.val[i.val]'hi, v.set i) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  have h := alloc.vec.Vec.index_mut_usize_spec v i hi
  obtain ⟨⟨x, back⟩, hok, hx, hback⟩ := exists_ok_of_spec h
  rw [hok, hx, hback]

theorem and_then_spec (words : alloc.vec.Vec Std.U64) (word : Std.U64)
    (hcap : words.val.length < Usize.max) :
    num.and_then words word ⦃ out => out.val = words.val ++ [word] ⦄ :=
  alloc.vec.Vec.push_spec words word hcap

theorem zeros_spec (count : Std.Usize) (hcap : count.val < Usize.max) :
    num.zeros count ⦃ out => out.val = List.replicate count.val 0#u64 ⦄ := by
  unfold num.zeros num.zeros_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec Std.U64 × Std.Usize => count.val - st.2.val)
    (inv := fun st : alloc.vec.Vec Std.U64 × Std.Usize =>
      st.2.val ≤ count.val ∧ st.1.val = List.replicate st.2.val 0#u64)
  · rintro ⟨out, i⟩ ⟨hle, hout⟩
    dsimp only at *
    unfold num.zeros_loop.body
    by_cases hlt : i < count
    · rw [if_pos hlt]
      have hilt : i.val < count.val := by simpa using hlt
      have houtlen : out.val.length = i.val := by simp [hout]
      apply WP.spec_bind (alloc.vec.Vec.push_spec out 0#u64 (by omega))
      intro out1 hout1
      apply WP.spec_bind (usize_add1_spec i (by omega))
      intro i1 hi1v
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hout1, hout, hi1v, List.replicate_succ']
    · rw [if_neg hlt]
      simp only [spec_ok]
      have hieq : i.val = count.val := by
        have : ¬ (i.val < count.val) := by simpa using hlt
        omega
      rw [hout, hieq]
  · simp [alloc.vec.Vec.new]

theorem mag_zero_spec :
    num.Mag.zero ⦃ m => absMag m = 0 ∧ MagWF m ∧ limbCount m = 0 ⦄ := by
  simp [num.Mag.zero, absMag, MagWF, limbCount]

theorem mag_one_spec :
    num.Mag.one ⦃ m => absMag m = 1 ∧ MagWF m ∧ limbCount m = 1 ⦄ := by
  simp [num.Mag.one, absMag, MagWF, limbCount]

theorem mag_from_u64_spec (v : Std.U64) :
    num.Mag.from_u64 v ⦃ m => absMag m = v.val ∧ MagWF m ∧ limbCount m ≤ 1 ⦄ := by
  simp only [num.Mag.from_u64, spec_ok, absMag, MagWF, limbCount, true_and]
  split <;> omega

theorem mag_is_zero_spec (m : num.Mag) (hwf : MagWF m) :
    num.Mag.is_zero m ⦃ b => b = true ↔ absMag m = 0 ⦄ := by
  cases m with
  | Small v =>
    simp only [num.Mag.is_zero, spec_ok, decide_eq_true_eq, absMag]
    constructor
    · intro h; subst h; simp
    · intro h; exact UScalar.eq_of_val_eq (by simpa using h)
  | Wide limbs =>
    have hpos : 0 < absMag (.Wide limbs) := wide_wf_pos limbs hwf
    simp only [num.Mag.is_zero, spec_ok]
    constructor
    · intro h; cases h
    · intro h; omega

theorem mag_is_one_spec (m : num.Mag) (hwf : MagWF m) :
    num.Mag.is_one m ⦃ b => b = true ↔ absMag m = 1 ⦄ := by
  cases m with
  | Small v =>
    simp only [num.Mag.is_one, spec_ok, decide_eq_true_eq, absMag]
    constructor
    · intro h; subst h; simp
    · intro h; exact UScalar.eq_of_val_eq (by simpa using h)
  | Wide limbs =>
    have hgt : 1 < absMag (.Wide limbs) := wide_wf_gt_one limbs hwf
    simp only [num.Mag.is_one, spec_ok]
    constructor
    · intro h; cases h
    · intro h; omega

theorem mag_is_even_spec (m : num.Mag) (hwf : MagWF m) :
    num.Mag.is_even m ⦃ b => b = true ↔ absMag m % 2 = 0 ⦄ := by
  have hmod2 : ∀ (v : Std.U64), ((v &&& 1#u64).val = 0 ↔ v.val % 2 = 0) := by
    intro v
    have hbv : (v &&& 1#u64).val = v.val &&& 1 := rfl
    rw [hbv, Nat.and_one_is_mod]
  cases m with
  | Small v =>
    simp only [num.Mag.is_even, lift, ok_bind, spec_ok, decide_eq_true_eq, absMag]
    constructor
    · intro h
      have h0 : (v &&& 1#u64).val = 0 := by rw [h]; rfl
      exact (hmod2 v).mp h0
    · intro h
      exact UScalar.eq_of_val_eq ((hmod2 v).mpr h)
  | Wide limbs =>
    unfold num.Mag.is_even
    dsimp only
    have hlen : 2 ≤ limbs.words.val.length := hwf.1
    cases hl : limbs.words.val with
    | nil => rw [hl] at hlen; simp at hlen
    | cons x xs =>
      have h0lt : (0#usize).val < limbs.words.val.length := by simp [hl]
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) limbs.words 0#usize = ok x := by
        rw [vec_index_eq_ok limbs.words 0#usize h0lt]
        simp [hl]
      rw [hidx]
      simp only [ok_bind, lift, spec_ok, decide_eq_true_eq]
      have hpar : absMag (.Wide limbs) % 2 = x.val % 2 := by
        simp only [absMag, hl, absLimbs, limbBase]
        omega
      rw [hpar]
      constructor
      · intro h
        have h0 : (x &&& 1#u64).val = 0 := by rw [h]; rfl
        exact (hmod2 x).mp h0
      · intro h
        exact UScalar.eq_of_val_eq ((hmod2 x).mpr h)

theorem mag_limb_len_spec (m : num.Mag) :
    num.Mag.limb_len m ⦃ n => n.val = limbCount m ⦄ := by
  cases m with
  | Small v =>
    unfold num.Mag.limb_len
    by_cases hv : v = 0#u64
    · subst hv; simp [limbCount]
    · have hnz : v.val ≠ 0 := fun h => hv (UScalar.eq_of_val_eq (by simpa using h))
      simp [hv, limbCount, hnz]
  | Wide limbs =>
    simp [num.Mag.limb_len, alloc.vec.Vec.len, limbCount]

theorem mag_limb_at_spec (m : num.Mag) (idx : Std.Usize) :
    num.Mag.limb_at m idx ⦃ r => r.val = limbAtNat m idx.val ⦄ := by
  cases m with
  | Small v =>
    unfold num.Mag.limb_at
    by_cases hi : idx = 0#usize
    · subst hi; simp [limbAtNat]
    · have hnz : idx.val ≠ 0 := fun h => hi (UScalar.eq_of_val_eq (by simpa using h))
      simp [hi, limbAtNat, hnz]
  | Wide limbs =>
    unfold num.Mag.limb_at
    dsimp only
    by_cases hlt : idx < alloc.vec.Vec.len limbs.words
    · have hlt' : idx.val < limbs.words.val.length := by simpa [alloc.vec.Vec.len] using hlt
      rw [if_pos hlt, vec_index_eq_ok limbs.words idx hlt', spec_ok]
      simp [limbAtNat, hlt']
    · have hge : ¬ (idx.val < limbs.words.val.length) := by simpa [alloc.vec.Vec.len] using hlt
      rw [if_neg hlt, spec_ok]
      simp [limbAtNat, hge]

/-- Spec for `from_limbs_loop0`: trims trailing zero limbs. -/
private theorem mag_from_limbs_loop0_spec (words : alloc.vec.Vec Std.U64) :
    num.Mag.from_limbs_loop0 words (alloc.vec.Vec.len words) ⦃ t =>
      t.val ≤ words.val.length ∧
      (∀ j, t.val ≤ j → (hj : j < words.val.length) → (words.val[j]'hj).val = 0) ∧
      (∀ (hpos : 0 < t.val) (hle : t.val ≤ words.val.length), (words.val[t.val - 1]'(by omega)).val ≠ 0) ⦄ := by
  unfold num.Mag.from_limbs_loop0
  apply loop.spec_decr_nat
    (measure := fun t : Std.Usize => t.val)
    (inv := fun t : Std.Usize =>
      t.val ≤ words.val.length ∧
      (∀ j, t.val ≤ j → (hj : j < words.val.length) → (words.val[j]'hj).val = 0))
  · intro t ⟨hle, hz⟩
    unfold num.Mag.from_limbs_loop0.body
    by_cases hpos : t > 0#usize
    · rw [if_pos hpos]
      have htpos : 0 < t.val := by simpa using hpos
      apply WP.spec_bind (usize_sub1_spec t htpos)
      intro i hival
      have hlt : i.val < words.val.length := by omega
      rw [vec_index_eq_ok words i hlt]
      simp only [ok_bind]
      by_cases h0 : (words.val[i.val]'hlt) = 0#u64
      · rw [if_pos h0, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj hjlen
        by_cases hjeq : j = i.val
        · subst hjeq; simp [h0]
        · exact hz j (by omega) hjlen
      · rw [if_neg h0, spec_ok]
        refine ⟨hle, hz, ?_⟩
        intro _ _ hzero
        have : words.val[i.val]'hlt = 0#u64 := UScalar.eq_of_val_eq (by simpa [hival] using hzero)
        exact h0 this
    · rw [if_neg hpos, spec_ok]
      have ht0 : t.val = 0 := by
        have : ¬ (0 < t.val) := by simpa using hpos
        omega
      exact ⟨hle, hz, fun h _ => by omega⟩
  · refine ⟨by simp [alloc.vec.Vec.len], fun j hj hjlen => ?_⟩
    simp [alloc.vec.Vec.len] at hj
    omega

/-- Spec for `from_limbs_loop1`: copies prefix `words.take kept`. -/
private theorem mag_from_limbs_loop1_spec (words : alloc.vec.Vec Std.U64)
    (kept : Std.Usize) (ht : kept.val ≤ words.val.length)
    (hcap : kept.val < Usize.max) :
    num.Mag.from_limbs_loop1 words kept (alloc.vec.Vec.new Std.U64) 0#usize ⦃ out =>
      out.val = words.val.take kept.val ⦄ := by
  unfold num.Mag.from_limbs_loop1
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec Std.U64 × Std.Usize => kept.val - st.2.val)
    (inv := fun st : alloc.vec.Vec Std.U64 × Std.Usize =>
      st.2.val ≤ kept.val ∧ st.1.val = words.val.take st.2.val)
  · rintro ⟨out, i⟩ ⟨hle, hout⟩
    dsimp only at *
    unfold num.Mag.from_limbs_loop1.body
    by_cases hlt : i < kept
    · rw [if_pos hlt]
      have hilt : i.val < kept.val := by simpa using hlt
      have hilen : i.val < words.val.length := by omega
      rw [vec_index_eq_ok words i hilen]
      simp only [ok_bind]
      have houtlen : out.val.length = i.val := by rw [hout, List.length_take_of_le (by omega)]
      apply WP.spec_bind (alloc.vec.Vec.push_spec out (words.val[i.val]'hilen) (by omega))
      intro out1 hout1
      apply WP.spec_bind (usize_add1_spec i (by omega))
      intro i2 hi2val
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hi2val, List.take_succ_eq_append_getElem hilen, hout1, hout]
    · rw [if_neg hlt]
      simp only [spec_ok]
      have hieq : i.val = kept.val := by
        have : ¬ (i.val < kept.val) := by simpa using hlt
        omega
      rw [hout, hieq]
  · simp [alloc.vec.Vec.new]

theorem mag_from_limbs_spec (words : alloc.vec.Vec Std.U64)
    (hcap : words.val.length < Usize.max) :
    num.Mag.from_limbs words ⦃ m =>
      absMag m = absLimbs words.val ∧ MagWF m ∧ limbCount m ≤ words.val.length ⦄ := by
  unfold num.Mag.from_limbs
  apply WP.spec_bind (mag_from_limbs_loop0_spec words)
  intro t ⟨htle, htz, htnz⟩
  have htake_eq : absLimbs (words.val.take t.val) = absLimbs words.val :=
    absLimbs_take_eq_of_trailing_zero words.val t.val htle htz
  by_cases ht0 : t = 0#usize
  · rw [if_pos ht0, spec_ok]
    have ht0v : t.val = 0 := by simp [ht0]
    rw [ht0v] at htake_eq
    simp only [List.take_zero, absLimbs] at htake_eq
    exact ⟨by simp [absMag, ← htake_eq], trivial, by simp [limbCount]⟩
  · rw [if_neg ht0]
    have htpos : 0 < t.val := by
      by_contra h
      exact ht0 (UScalar.eq_of_val_eq (by simp; omega))
    by_cases ht1 : t = 1#usize
    · rw [if_pos ht1]
      have ht1v : t.val = 1 := by simp [ht1]
      have hlen0 : (0#usize).val < words.val.length := by simp; omega
      rw [vec_index_eq_ok words 0#usize hlen0]
      simp only [ok_bind, spec_ok]
      have h1 : words.val.take 1 = [words.val[0]'(by omega)] := by
        rw [List.take_succ_eq_append_getElem (by omega), List.take_zero, List.nil_append]
      rw [ht1v, h1] at htake_eq
      simp only [absLimbs, mul_zero, add_zero] at htake_eq
      refine ⟨by simpa [absMag] using htake_eq, trivial, ?_⟩
      simp only [limbCount]; split <;> omega
    · rw [if_neg ht1]
      have htge2 : 2 ≤ t.val := by
        have : t.val ≠ 1 := fun h => ht1 (UScalar.eq_of_val_eq (by simpa using h))
        omega
      by_cases hteq : t = alloc.vec.Vec.len words
      · rw [if_pos hteq, spec_ok]
        have hteqv : t.val = words.val.length := by rw [hteq]; simp [alloc.vec.Vec.len]
        refine ⟨rfl, ⟨by dsimp only [MagWF]; omega, ?_⟩, by simp [limbCount]⟩
        rw [mag_getLast_of_length_pos words.val (by omega)]
        simpa [hteqv] using htnz htpos htle
      · rw [if_neg hteq]
        apply WP.spec_bind (mag_from_limbs_loop1_spec words t htle (by omega))
        intro out hout
        rw [spec_ok]
        have houtlen : out.val.length = t.val := by rw [hout, List.length_take_of_le htle]
        refine ⟨by rw [absMag, hout, htake_eq], ⟨by dsimp only [MagWF]; omega, ?_⟩, by simp [limbCount, houtlen, htle]⟩
        rw [mag_getLast_of_length_pos out.val (by omega)]
        have hidx : out.val[out.val.length - 1]'(by omega) = words.val[t.val - 1]'(by omega) := by
          simp only [houtlen]
          simp only [hout, List.getElem_take]
        rw [hidx]
        exact htnz htpos htle

theorem mag_from_u128_spec (v : Std.U128) :
    num.Mag.from_u128 v ⦃ m => absMag m = v.val ∧ MagWF m ∧ limbCount m ≤ 2 ⦄ := by
  have hmax : 2 < Usize.max := by
    have := usize_max_ge_u32_max; simp [U32.max, U32.numBits] at *; omega
  unfold num.Mag.from_u128
  apply WP.spec_bind (split_u128_spec v)
  intro p ⟨hlo, hhi, hsum⟩
  by_cases h0 : p.hi = 0#u64
  · rw [if_pos h0, spec_ok]
    have hhi0 : p.hi.val = 0 := by simp [h0]
    rw [hhi0, mul_zero, add_zero] at hsum
    refine ⟨by simp [absMag, hsum], trivial, ?_⟩
    simp only [limbCount]; split <;> omega
  · rw [if_neg h0]
    have hhinz : p.hi.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
    apply WP.spec_bind (and_then_spec (alloc.vec.Vec.new Std.U64) p.lo (by simp [alloc.vec.Vec.new]; omega))
    intro v0 hv0
    apply WP.spec_bind (and_then_spec v0 p.hi (by simp [hv0, alloc.vec.Vec.new]; omega))
    intro v1 hv1
    rw [spec_ok]
    have hv1list : v1.val = [p.lo, p.hi] := by simp [hv1, hv0, alloc.vec.Vec.new]
    refine ⟨?_, ⟨by simp [hv1list], ?_⟩, by simp [limbCount, hv1list]⟩
    · simp only [absMag, hv1list, absLimbs, mul_zero, add_zero]; omega
    · simp [hv1list, hhinz]

/-! ## 5. `PosMag` constructors, `Int.of`, `Mag` comparison, addition, `radix_complement`, difference, minus, and `twice_plus` -/

theorem posMag_one_spec :
    num.PosMag.one ⦃ p => absPosMag p = 1 ∧ PosMagWF p ∧ limbCount p.mag = 1 ⦄ := by
  unfold num.PosMag.one
  apply WP.spec_bind mag_one_spec
  intro m ⟨hmv, hmwf, hmlc⟩
  simp only [spec_ok]
  exact ⟨by dsimp [absPosMag]; exact hmv, ⟨hmwf, by dsimp [absPosMag]; omega⟩, hmlc⟩

theorem posMag_as_mag_spec (p : num.PosMag) :
    num.PosMag.as_mag p ⦃ m => m = p.mag ⦄ := by
  simp [num.PosMag.as_mag]

theorem posMag_into_mag_spec (p : num.PosMag) :
    num.PosMag.into_mag p ⦃ m => m = p.mag ⦄ := by
  simp [num.PosMag.into_mag]

theorem posMag_is_one_spec (p : num.PosMag) (hwf : PosMagWF p) :
    num.PosMag.is_one p ⦃ b => b = true ↔ absPosMag p = 1 ⦄ :=
  mag_is_one_spec p.mag hwf.1

theorem posMag_from_mag_spec (m : num.Mag) (hwf : MagWF m) :
    num.PosMag.from_mag m ⦃ opt =>
      match opt with
      | none => absMag m = 0
      | some p => absPosMag p = absMag m ∧ PosMagWF p ∧ limbCount p.mag = limbCount m ⦄ := by
  unfold num.PosMag.from_mag
  apply WP.spec_bind (mag_is_zero_spec m hwf)
  intro b hb
  by_cases hbt : b = true
  · rw [if_pos hbt, spec_ok]; exact hb.mp hbt
  · rw [if_neg hbt, spec_ok]
    have hpos : 0 < absMag m := Nat.pos_of_ne_zero (fun h => hbt (hb.mpr h))
    exact ⟨rfl, ⟨hwf, hpos⟩, rfl⟩

theorem posMag_from_u64_spec (v : Std.U64) :
    num.PosMag.from_u64 v ⦃ opt =>
      match opt with
      | none => v.val = 0
      | some p => absPosMag p = v.val ∧ PosMagWF p ∧ limbCount p.mag = 1 ⦄ := by
  unfold num.PosMag.from_u64
  by_cases hv : v = 0#u64
  · rw [if_pos hv, spec_ok]; simp [hv]
  · rw [if_neg hv]
    have hnz : v.val ≠ 0 := fun h => hv (UScalar.eq_of_val_eq (by simpa using h))
    apply WP.spec_bind (mag_from_u64_spec v)
    intro m ⟨hmv, hmwf, _⟩
    rw [spec_ok]
    have hlc : limbCount m = 1 := by
      cases m with
      | Small u => simp only [absMag] at hmv; simp [limbCount, hmv, hnz]
      | Wide l =>
        have := wide_wf_ge_base l hmwf
        have := u64_val_lt_limbBase v
        omega
    exact ⟨by dsimp [absPosMag]; exact hmv, ⟨hmwf, by dsimp [absPosMag]; omega⟩, hlc⟩

theorem int_of_spec (sign : num.Sign) (mag : num.Mag) (hwf : MagWF mag) :
    num.Int.of sign mag ⦃ z =>
      absInt z = absSignZ sign * (absMag mag : ℤ) ∧ IntWF z ∧ intLimbs z ≤ limbCount mag ⦄ := by
  unfold num.Int.of
  apply WP.spec_bind (posMag_from_mag_spec mag hwf)
  intro opt hopt
  cases opt with
  | none =>
    rw [spec_ok]
    simp only [absInt, IntWF, intLimbs, hopt, Nat.cast_zero, mul_zero, true_and, Nat.zero_le, and_true]
  | some p =>
    obtain ⟨hpv, hpwf, hplc⟩ := hopt
    rw [spec_ok]
    refine ⟨?_, hpwf, by simp [intLimbs, hplc]⟩
    cases sign <;> simp [absInt, absSignZ, hpv]

private theorem mag_compare_loop_spec (a b : alloc.vec.Vec Std.U64)
    (hlen : a.val.length = b.val.length) :
    num.Mag.compare_loop a b (alloc.vec.Vec.len a) ⦃ c =>
      cmpRel c (absLimbs a.val) (absLimbs b.val) ⦄ := by
  unfold num.Mag.compare_loop
  apply loop.spec_decr_nat
    (measure := fun idx : Std.Usize => idx.val)
    (inv := fun idx : Std.Usize =>
      idx.val ≤ a.val.length ∧
      ∀ j, idx.val ≤ j → (hj : j < a.val.length) →
        (a.val[j]'hj).val = (b.val[j]'(hlen ▸ hj)).val)
  · intro idx ⟨hle, heq⟩
    unfold num.Mag.compare_loop.body
    by_cases hpos : idx > 0#usize
    · rw [if_pos hpos]
      have hidxpos : 0 < idx.val := by simpa using hpos
      apply WP.spec_bind (usize_sub1_spec idx hidxpos)
      intro idx1 hi1v
      have hlt_a : idx1.val < a.val.length := by omega
      have hlt_b : idx1.val < b.val.length := hlen ▸ hlt_a
      rw [vec_index_eq_ok a idx1 hlt_a, vec_index_eq_ok b idx1 hlt_b]
      simp only [ok_bind]
      by_cases hlt : (a.val[idx1.val]'hlt_a) < (b.val[idx1.val]'hlt_b)
      · rw [if_pos hlt, spec_ok]
        exact absLimbs_lt_of_last_lt hlen idx1.val hlt_a (by simpa using hlt)
          (fun j hj hja => heq j (by omega) hja)
      · rw [if_neg hlt]
        by_cases hgt : (a.val[idx1.val]'hlt_a) > (b.val[idx1.val]'hlt_b)
        · rw [if_pos hgt, spec_ok]
          exact absLimbs_lt_of_last_lt hlen.symm idx1.val hlt_b (by simpa using hgt)
            (fun j hj hjb => (heq j (by omega) (hlen.symm ▸ hjb)).symm)
        · rw [if_neg hgt, spec_ok]
          have hvaleq : (a.val[idx1.val]'hlt_a).val = (b.val[idx1.val]'hlt_b).val := by
            have h1 : ¬ ((a.val[idx1.val]'hlt_a).val < (b.val[idx1.val]'hlt_b).val) := by simpa using hlt
            have h2 : ¬ ((b.val[idx1.val]'hlt_b).val < (a.val[idx1.val]'hlt_a).val) := by simpa using hgt
            omega
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro j hj hja
          by_cases hjeq : j = idx1.val
          · subst hjeq; exact hvaleq
          · exact heq j (by omega) hja
    · rw [if_neg hpos, spec_ok]
      have h0 : idx.val = 0 := by
        have : ¬ (0 < idx.val) := by simpa using hpos
        omega
      have hlist : a.val = b.val := by
        apply List.ext_getElem hlen
        intro j hja hjb
        exact UScalar.eq_of_val_eq (heq j (by omega) hja)
      simp [cmpRel, hlist]
  · refine ⟨by simp [alloc.vec.Vec.len], fun j hj hja => ?_⟩
    simp [alloc.vec.Vec.len] at hj
    omega

theorem mag_compare_spec (a b : num.Mag) (hwfa : MagWF a) (hwfb : MagWF b) :
    num.Mag.compare a b ⦃ c => cmpRel c (absMag a) (absMag b) ⦄ := by
  unfold num.Mag.compare
  cases a with
  | Small x =>
    cases b with
    | Small y =>
      dsimp only
      by_cases hlt : x < y
      · rw [if_pos hlt, spec_ok]; simpa [cmpRel, absMag] using hlt
      · rw [if_neg hlt]
        by_cases hgt : x > y
        · rw [if_pos hgt, spec_ok]; simpa [cmpRel, absMag] using hgt
        · rw [if_neg hgt, spec_ok]
          have h1 : ¬ (x.val < y.val) := by simpa using hlt
          have h2 : ¬ (y.val < x.val) := by simpa using hgt
          simp [cmpRel, absMag]; omega
    | Wide vb =>
      rw [spec_ok]
      have h1 : x.val < limbBase := u64_val_lt_limbBase x
      have h2 : limbBase ≤ absMag (.Wide vb) := wide_wf_ge_base vb hwfb
      simp only [cmpRel, absMag] at *; omega
  | Wide va =>
    cases b with
    | Small y =>
      rw [spec_ok]
      have h1 : y.val < limbBase := u64_val_lt_limbBase y
      have h2 : limbBase ≤ absMag (.Wide va) := wide_wf_ge_base va hwfa
      simp only [cmpRel, absMag] at *; omega
    | Wide vb =>
      dsimp only
      by_cases hlt : alloc.vec.Vec.len va.words < alloc.vec.Vec.len vb.words
      · rw [if_pos hlt, spec_ok]
        have hlc : limbCount (.Wide va) < limbCount (.Wide vb) := by
          simpa [limbCount, alloc.vec.Vec.len] using hlt
        exact limbCount_lt_implies_absMag_lt hwfb hlc
      · rw [if_neg hlt]
        by_cases hgt : alloc.vec.Vec.len va.words > alloc.vec.Vec.len vb.words
        · rw [if_pos hgt, spec_ok]
          have hlc : limbCount (.Wide vb) < limbCount (.Wide va) := by
            simpa [limbCount, alloc.vec.Vec.len] using hgt
          exact limbCount_lt_implies_absMag_lt hwfa hlc
        · rw [if_neg hgt]
          have hlen : va.words.val.length = vb.words.val.length := by
            have h1 : ¬ (va.words.val.length < vb.words.val.length) := by simpa [alloc.vec.Vec.len] using hlt
            have h2 : ¬ (vb.words.val.length < va.words.val.length) := by simpa [alloc.vec.Vec.len] using hgt
            omega
          exact mag_compare_loop_spec va.words vb.words hlen

theorem posMag_compare_spec (a b : num.PosMag) (hwfa : PosMagWF a) (hwfb : PosMagWF b) :
    num.PosMag.compare a b ⦃ c => cmpRel c (absPosMag a) (absPosMag b) ⦄ :=
  mag_compare_spec a.mag b.mag hwfa.1 hwfb.1

private theorem mag_add_loop_body_step (a b : num.Mag) (max_len : Std.Usize)
    (hcap : max_len.val < Usize.max)
    (out : alloc.vec.Vec Std.U64) (carry : Std.U128) (i : Std.Usize)
    (hle : i.val ≤ max_len.val) (hc : carry.val ≤ 1)
    (hlen : out.val.length = i.val)
    (hinv : absLimbs out.val + limbBase ^ i.val * carry.val =
      magPrefixVal a i.val + magPrefixVal b i.val) :
    (if i < max_len then do
        let i1 ← num.Mag.limb_at a i
        let i2 ← lift (core.convert.num.FromU128U64.from i1)
        let i3 ← num.Mag.limb_at b i
        let i4 ← lift (core.convert.num.FromU128U64.from i3)
        let i5 ← i2 + i4
        let sum ← i5 + carry
        let parts ← num.split_u128 sum
        let out1 ← alloc.vec.Vec.push out parts.lo
        let carry1 ← lift (core.convert.num.FromU128U64.from parts.hi)
        let i6 ← i + 1#usize
        ok (cont (out1, carry1, i6))
      else ok (done (out, carry))) ⦃ r =>
      match r with
      | .done (out', carry') =>
        out'.val.length = max_len.val ∧ carry'.val ≤ 1 ∧
        absLimbs out'.val + limbBase ^ max_len.val * carry'.val =
          magPrefixVal a max_len.val + magPrefixVal b max_len.val
      | .cont (out', carry', i') =>
        (i'.val ≤ max_len.val ∧ carry'.val ≤ 1 ∧ out'.val.length = i'.val ∧
         absLimbs out'.val + limbBase ^ i'.val * carry'.val =
           magPrefixVal a i'.val + magPrefixVal b i'.val) ∧
        max_len.val - i'.val < max_len.val - i.val ⦄ := by
  by_cases hlt : i < max_len
  · rw [if_pos hlt]
    have hilt : i.val < max_len.val := by simpa using hlt
    apply WP.spec_bind (mag_limb_at_spec a i)
    intro l1 hl1
    simp only [lift, ok_bind]
    apply WP.spec_bind (mag_limb_at_spec b i)
    intro l3 hl3
    have hl1_lt : l1.val < limbBase := u64_val_lt_limbBase l1
    have hl3_lt : l3.val < limbBase := u64_val_lt_limbBase l3
    have h128max : 2 * limbBase ≤ U128.max := by unfold limbBase; simp [U128.max, U128.numBits]
    have hf1 : (core.convert.num.FromU128U64.from l1).val = l1.val :=
      core.convert.num.FromU128U64.from_val_eq l1
    have hf3 : (core.convert.num.FromU128U64.from l3).val = l3.val :=
      core.convert.num.FromU128U64.from_val_eq l3
    apply WP.spec_bind (U128.add_spec (x := core.convert.num.FromU128U64.from l1)
      (y := core.convert.num.FromU128U64.from l3) (by omega))
    intro i5 hi5
    have hi5v : i5.val = l1.val + l3.val := by omega
    apply WP.spec_bind (U128.add_spec (x := i5) (y := carry) (by omega))
    intro sum hsum
    have hsumv : sum.val = l1.val + l3.val + carry.val := by omega
    apply WP.spec_bind (split_u128_spec sum)
    intro parts ⟨_, _, hp⟩
    have hphi : parts.hi.val ≤ 1 := by
      have : parts.lo.val + limbBase * parts.hi.val < 2 * limbBase := by omega
      have hb := limbBase_pos
      nlinarith
    apply WP.spec_bind (alloc.vec.Vec.push_spec out parts.lo (by omega))
    intro out1 hout1
    apply WP.spec_bind (usize_add1_spec i (by omega))
    intro i6 hi6v
    rw [spec_ok]
    have hc1 : (core.convert.num.FromU128U64.from parts.hi).val = parts.hi.val :=
      core.convert.num.FromU128U64.from_val_eq parts.hi
    refine ⟨⟨by omega, by omega, by simp [hout1, hlen, hi6v], ?_⟩, by omega⟩
    rw [hout1, absLimbs_snoc, hlen, hi6v, hc1, magPrefixVal, magPrefixVal, ← hl1, ← hl3]
    have hpow : limbBase ^ (i.val + 1) = limbBase ^ i.val * limbBase := pow_succ limbBase i.val
    rw [hpow]
    have hstep : limbBase ^ i.val * parts.lo.val + limbBase ^ i.val * limbBase * parts.hi.val =
        limbBase ^ i.val * l1.val + limbBase ^ i.val * l3.val + limbBase ^ i.val * carry.val := by
      have h1 : parts.lo.val + limbBase * parts.hi.val = l1.val + l3.val + carry.val := hp.trans hsumv
      calc limbBase ^ i.val * parts.lo.val + limbBase ^ i.val * limbBase * parts.hi.val
          = limbBase ^ i.val * (parts.lo.val + limbBase * parts.hi.val) := by ring
        _ = limbBase ^ i.val * (l1.val + l3.val + carry.val) := by rw [h1]
        _ = limbBase ^ i.val * l1.val + limbBase ^ i.val * l3.val + limbBase ^ i.val * carry.val := by ring
    linarith [hinv, hstep]
  · rw [if_neg hlt, spec_ok]
    have hieq : i.val = max_len.val := by
      have : ¬ (i.val < max_len.val) := by simpa using hlt
      omega
    rw [hieq] at hlen hinv
    exact ⟨hlen, hc, hinv⟩

private theorem mag_add_wide_finish (a b : num.Mag)
    (max_len : Std.Usize) (ha : limbCount a ≤ max_len.val) (hb : limbCount b ≤ max_len.val)
    (hcap : max_len.val + 1 < Usize.max)
    (out : alloc.vec.Vec Std.U64) (carry : Std.U128)
    (hlen : out.val.length = max_len.val) (hc : carry.val ≤ 1)
    (hinv : absLimbs out.val + limbBase ^ max_len.val * carry.val =
      magPrefixVal a max_len.val + magPrefixVal b max_len.val) :
    (do
      let out1 ←
        if carry > 0#u128 then do
          let up ← num.split_u128 carry
          alloc.vec.Vec.push out up.lo
        else ok out
      num.Mag.from_limbs out1) ⦃ m =>
      absMag m = absMag a + absMag b ∧ MagWF m ∧ limbCount m ≤ max_len.val + 1 ⦄ := by
  have hva : magPrefixVal a max_len.val = absMag a := magPrefixVal_eq_absMag a max_len.val ha
  have hvb : magPrefixVal b max_len.val = absMag b := magPrefixVal_eq_absMag b max_len.val hb
  rw [hva, hvb] at hinv
  have hout1_spec :
      (if carry > 0#u128 then do
          let up ← num.split_u128 carry
          alloc.vec.Vec.push out up.lo
        else ok out) ⦃ out1 =>
        out1.val.length ≤ max_len.val + 1 ∧ absLimbs out1.val = absMag a + absMag b ⦄ := by
    by_cases hcp : carry > 0#u128
    · rw [if_pos hcp]
      apply WP.spec_bind (split_u128_spec carry)
      intro parts ⟨hplo, _, _⟩
      have hlo_eq : parts.lo.val = carry.val := by
        rw [hplo, Nat.mod_eq_of_lt]
        have : 2 ≤ limbBase := by unfold limbBase; norm_num
        omega
      refine spec_mono (alloc.vec.Vec.push_spec out parts.lo (by omega)) ?_
      intro out1 hout1
      refine ⟨by simp [hout1, hlen], ?_⟩
      rw [hout1, absLimbs_snoc, hlen, hlo_eq, hinv]
    · rw [if_neg hcp, spec_ok]
      have hc0 : carry.val = 0 := by
        have : ¬ (0 < carry.val) := by simpa using hcp
        omega
      rw [hc0, mul_zero, add_zero] at hinv
      exact ⟨by omega, hinv⟩
  apply WP.spec_bind hout1_spec
  intro out1 ⟨hout1len, hout1val⟩
  refine spec_mono (mag_from_limbs_spec out1 (by omega)) ?_
  rintro m ⟨hmval, hmwf, hmlc⟩
  exact ⟨by rw [hmval, hout1val], hmwf, by omega⟩

theorem mag_add_spec (a b : num.Mag)
    (hcap : max (limbCount a) (limbCount b) + 1 < Usize.max) :
    num.Mag.add a b ⦃ m =>
      absMag m = absMag a + absMag b ∧ MagWF m ∧
      limbCount m ≤ max (limbCount a) (limbCount b) + 1 ⦄ := by
  unfold num.Mag.add
  cases a with
  | Small x =>
    cases b with
    | Small y =>
      dsimp only
      simp only [lift, ok_bind]
      have hchk := U64.checked_add_bv_spec x y
      cases hres : U64.checked_add x y with
      | none =>
        rw [hres] at hchk
        simp only [lift, ok_bind]
        have hx128 : (core.convert.num.FromU128U64.from x).val = x.val :=
          core.convert.num.FromU128U64.from_val_eq x
        have hy128 : (core.convert.num.FromU128U64.from y).val = y.val :=
          core.convert.num.FromU128U64.from_val_eq y
        have hlt128 : x.val + y.val ≤ U128.max := by
          have := u64_val_lt_limbBase x; have := u64_val_lt_limbBase y
          unfold limbBase at *; simp [U128.max, U128.numBits]; omega
        apply WP.spec_bind (U128.add_spec (x := core.convert.num.FromU128U64.from x)
          (y := core.convert.num.FromU128U64.from y) (by omega))
        intro wide hwide
        refine spec_mono (mag_from_u128_spec wide) ?_
        rintro m ⟨hmval, hmwf, hmlc⟩
        have hlc_ge : 1 ≤ max (limbCount (.Small x)) (limbCount (.Small y)) := by
          have hgt : U64.max < x.val + y.val := by simpa [U64.max] using hchk
          simp only [limbCount]
          split <;> split <;> simp_all [U64.max] <;> omega
        exact ⟨by rw [hmval, hwide, hx128, hy128]; simp [absMag], hmwf, by omega⟩
      | some sum =>
        rw [hres] at hchk
        rw [spec_ok]
        refine ⟨by simp [absMag]; omega, trivial, ?_⟩
        simp only [limbCount]
        split <;> omega
    | Wide vb =>
      dsimp only
      apply WP.spec_bind (mag_limb_len_spec (.Small x))
      intro la hla
      apply WP.spec_bind (mag_limb_len_spec (.Wide vb))
      intro lb hlb
      have hmax : (if la >= lb then ok la else ok lb) ⦃ ml =>
          ml.val = max (limbCount (.Small x)) (limbCount (.Wide vb)) ⦄ := by
        by_cases h : la >= lb
        · rw [if_pos h, spec_ok]
          have : lb.val ≤ la.val := by simpa using h
          omega
        · rw [if_neg h, spec_ok]
          have : la.val < lb.val := by
            have : ¬ (lb.val ≤ la.val) := by simpa using h
            omega
          omega
      apply WP.spec_bind hmax
      intro max_len hml
      have hloop : num.Mag.add_loop0 (.Small x) (.Wide vb) max_len (alloc.vec.Vec.new Std.U64) 0#u128 0#usize ⦃ p =>
          p.1.val.length = max_len.val ∧ p.2.val ≤ 1 ∧
          absLimbs p.1.val + limbBase ^ max_len.val * p.2.val =
            magPrefixVal (.Small x) max_len.val + magPrefixVal (.Wide vb) max_len.val ⦄ := by
        unfold num.Mag.add_loop0
        apply loop.spec_decr_nat
          (measure := fun st : alloc.vec.Vec Std.U64 × Std.U128 × Std.Usize => max_len.val - st.2.2.val)
          (inv := fun st : alloc.vec.Vec Std.U64 × Std.U128 × Std.Usize =>
            st.2.2.val ≤ max_len.val ∧ st.2.1.val ≤ 1 ∧ st.1.val.length = st.2.2.val ∧
            absLimbs st.1.val + limbBase ^ st.2.2.val * st.2.1.val =
              magPrefixVal (.Small x) st.2.2.val + magPrefixVal (.Wide vb) st.2.2.val)
        · rintro ⟨out, carry, i⟩ ⟨hle, hc, hlen, hinv⟩
          dsimp only at *
          unfold num.Mag.add_loop0.body
          refine spec_mono (mag_add_loop_body_step (.Small x) (.Wide vb) max_len (by omega) out carry i hle hc hlen hinv) ?_
          rintro (⟨o, c⟩ | ⟨o, c, j⟩) h <;> exact h
        · simp [alloc.vec.Vec.new, absLimbs, magPrefixVal]
      apply WP.spec_bind hloop
      rintro ⟨out, carry⟩ ⟨hlen, hc, hinv⟩
      dsimp only at *
      have hfin := mag_add_wide_finish (.Small x) (.Wide vb) max_len
        (by omega) (by omega) (by omega) out carry hlen hc hinv
      exact spec_mono hfin (fun m ⟨hv, hw, hl⟩ => ⟨hv, hw, by omega⟩)
  | Wide va =>
    dsimp only
    apply WP.spec_bind (mag_limb_len_spec (.Wide va))
    intro la hla
    apply WP.spec_bind (mag_limb_len_spec b)
    intro lb hlb
    have hmax : (if la >= lb then ok la else ok lb) ⦃ ml =>
        ml.val = max (limbCount (.Wide va)) (limbCount b) ⦄ := by
      by_cases h : la >= lb
      · rw [if_pos h, spec_ok]
        have : lb.val ≤ la.val := by simpa using h
        omega
      · rw [if_neg h, spec_ok]
        have : la.val < lb.val := by
          have : ¬ (lb.val ≤ la.val) := by simpa using h
          omega
        omega
    apply WP.spec_bind hmax
    intro max_len hml
    have hloop : num.Mag.add_loop1 (.Wide va) b max_len (alloc.vec.Vec.new Std.U64) 0#u128 0#usize ⦃ p =>
        p.1.val.length = max_len.val ∧ p.2.val ≤ 1 ∧
        absLimbs p.1.val + limbBase ^ max_len.val * p.2.val =
          magPrefixVal (.Wide va) max_len.val + magPrefixVal b max_len.val ⦄ := by
      unfold num.Mag.add_loop1
      apply loop.spec_decr_nat
        (measure := fun st : alloc.vec.Vec Std.U64 × Std.U128 × Std.Usize => max_len.val - st.2.2.val)
        (inv := fun st : alloc.vec.Vec Std.U64 × Std.U128 × Std.Usize =>
          st.2.2.val ≤ max_len.val ∧ st.2.1.val ≤ 1 ∧ st.1.val.length = st.2.2.val ∧
          absLimbs st.1.val + limbBase ^ st.2.2.val * st.2.1.val =
            magPrefixVal (.Wide va) st.2.2.val + magPrefixVal b st.2.2.val)
      · rintro ⟨out, carry, i⟩ ⟨hle, hc, hlen, hinv⟩
        dsimp only at *
        unfold num.Mag.add_loop1.body
        refine spec_mono (mag_add_loop_body_step (.Wide va) b max_len (by omega) out carry i hle hc hlen hinv) ?_
        rintro (⟨o, c⟩ | ⟨o, c, j⟩) h <;> exact h
      · simp [alloc.vec.Vec.new, absLimbs, magPrefixVal]
    apply WP.spec_bind hloop
    rintro ⟨out, carry⟩ ⟨hlen, hc, hinv⟩
    dsimp only at *
    have hfin := mag_add_wide_finish (.Wide va) b max_len
      (by omega) (by omega) (by omega) out carry hlen hc hinv
    exact spec_mono hfin (fun m ⟨hv, hw, hl⟩ => ⟨hv, hw, by omega⟩)

theorem posMag_plus_spec (a : num.PosMag) (more : num.Mag) (hwfa : PosMagWF a)
    (hcap : max (limbCount a.mag) (limbCount more) + 1 < Usize.max) :
    num.PosMag.plus a more ⦃ p =>
      absPosMag p = absPosMag a + absMag more ∧ PosMagWF p ∧
      limbCount p.mag ≤ max (limbCount a.mag) (limbCount more) + 1 ⦄ := by
  unfold num.PosMag.plus
  apply WP.spec_bind (mag_add_spec a.mag more hcap)
  intro m ⟨hmv, hmwf, hmlc⟩
  rw [spec_ok]
  exact ⟨hmv, ⟨hmwf, by have := hwfa.2; dsimp only [absPosMag] at *; omega⟩, hmlc⟩

theorem posMag_after_spec (n : num.Mag)
    (hcap : max (limbCount n) 1 + 1 < Usize.max) :
    num.PosMag.after n ⦃ p =>
      absPosMag p = absMag n + 1 ∧ PosMagWF p ∧
      limbCount p.mag ≤ max (limbCount n) 1 + 1 ⦄ := by
  unfold num.PosMag.after
  apply WP.spec_bind mag_one_spec
  intro one ⟨hone_v, _, hone_lc⟩
  apply WP.spec_bind (mag_add_spec n one (by omega))
  intro m ⟨hmv, hmwf, hmlc⟩
  rw [spec_ok]
  dsimp only [absPosMag, PosMagWF]
  exact ⟨by omega, ⟨hmwf, by omega⟩, by omega⟩

private theorem radix_complement_loop_spec (words : Slice Std.U64)
    (hcap : words.val.length < Usize.max) :
    num.radix_complement_loop words (alloc.vec.Vec.new Std.U64) 1#u128 0#usize ⦃ p =>
      p.1.val.length = words.val.length ∧ p.2.val ≤ 1 ∧
      absLimbs p.1.val + absLimbs words.val + limbBase ^ words.val.length * p.2.val =
        limbBase ^ words.val.length ⦄ := by
  unfold num.radix_complement_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec Std.U64 × Std.U128 × Std.Usize => words.val.length - st.2.2.val)
    (inv := fun st : alloc.vec.Vec Std.U64 × Std.U128 × Std.Usize =>
      st.2.2.val ≤ words.val.length ∧ st.2.1.val ≤ 1 ∧ st.1.val.length = st.2.2.val ∧
      absLimbs st.1.val + absLimbs (words.val.take st.2.2.val) + limbBase ^ st.2.2.val * st.2.1.val =
        limbBase ^ st.2.2.val)
  · rintro ⟨out, carry, i⟩ ⟨hle, hc, houtlen, hinv⟩
    dsimp only at *
    unfold num.radix_complement_loop.body
    by_cases hlt : i < Slice.len words
    · rw [if_pos hlt]
      have hilt : i.val < words.val.length := by simpa [Slice.len] using hlt
      rw [slice_index_eq_ok words i hilt]
      simp only [ok_bind]
      let wi := words.val[i.val]'hilt
      have hwi_lt : wi.val < limbBase := u64_val_lt_limbBase wi
      have hmax64 : (core.num.U64.MAX).val = limbBase - 1 := u64_max_const_val
      apply WP.spec_bind (U64.sub_spec (x := core.num.U64.MAX) (y := wi) (by omega))
      rintro flipped ⟨hflip, _⟩
      simp only [lift, ok_bind]
      have hff : (core.convert.num.FromU128U64.from flipped).val = flipped.val :=
        core.convert.num.FromU128U64.from_val_eq flipped
      have h128max : limbBase ≤ U128.max := by unfold limbBase; simp [U128.max, U128.numBits]
      apply WP.spec_bind (U128.add_spec (x := core.convert.num.FromU128U64.from flipped) (y := carry) (by omega))
      intro i4 hi4
      have hi4v : i4.val + wi.val + 1 = limbBase + carry.val := by omega
      apply WP.spec_bind (split_u128_spec i4)
      intro parts ⟨_, _, hp⟩
      have hphi : parts.hi.val ≤ 1 := by
        have : parts.lo.val + limbBase * parts.hi.val ≤ limbBase := by omega
        have hb := limbBase_pos
        nlinarith
      apply WP.spec_bind (alloc.vec.Vec.push_spec out parts.lo (by omega))
      intro out1 hout1
      apply WP.spec_bind (usize_add1_spec i (by omega))
      intro i5 hi5v
      simp only [spec_ok]
      have hc1 : (core.convert.num.FromU128U64.from parts.hi).val = parts.hi.val :=
        core.convert.num.FromU128U64.from_val_eq parts.hi
      refine ⟨⟨by omega, by omega, by simp [hout1, houtlen, hi5v], ?_⟩, by omega⟩
      rw [hout1, absLimbs_snoc, houtlen, hi5v, absLimbs_take_succ words.val i.val hilt, hc1]
      have hstep_eq : parts.lo.val + wi.val + limbBase * parts.hi.val + 1 = limbBase + carry.val := by omega
      have hstep_mul := congrArg (limbBase ^ i.val * ·) hstep_eq
      have hpow : limbBase ^ (i.val + 1) = limbBase ^ i.val * limbBase := pow_succ limbBase i.val
      rw [hpow]
      linarith
    · rw [if_neg hlt]
      simp only [spec_ok]
      have hieq : i.val = words.val.length := by
        have : ¬ (i.val < words.val.length) := by simpa [Slice.len] using hlt
        omega
      rw [hieq, List.take_length] at hinv
      rw [hieq] at houtlen
      exact ⟨houtlen, hc, hinv⟩
  · simp [alloc.vec.Vec.new, absLimbs]

theorem radix_complement_spec (words : Slice Std.U64)
    (hcap : words.val.length + 1 < Usize.max) :
    num.radix_complement words ⦃ out =>
      out.val.length ≤ words.val.length + 1 ∧
      absLimbs out.val + absLimbs words.val = limbBase ^ words.val.length ⦄ := by
  unfold num.radix_complement
  apply spec_bind_pair (radix_complement_loop_spec words (by omega))
  intro out carry ⟨houtlen, hc, hinv⟩
  dsimp only at houtlen hc hinv
  by_cases hcp : carry > 0#u128
  · rw [if_pos hcp]
    have hc1 : carry.val = 1 := by
      have : 0 < carry.val := by simpa using hcp
      omega
    apply WP.spec_bind (split_u128_spec carry)
    intro parts ⟨hplo, _, _⟩
    have hlo_eq : parts.lo.val = 1 := by
      rw [hplo, hc1, Nat.mod_eq_of_lt]
      have : 2 ≤ limbBase := by unfold limbBase; norm_num
      omega
    refine spec_mono (alloc.vec.Vec.push_spec out parts.lo (by omega)) ?_
    intro out1 hout1
    refine ⟨by simp [hout1, houtlen], ?_⟩
    rw [hout1, absLimbs_snoc, houtlen, hlo_eq, mul_one]
    rw [hc1, mul_one] at hinv
    omega
  · rw [if_neg hcp, spec_ok]
    have hc0 : carry.val = 0 := by
      have : ¬ (0 < carry.val) := by simpa using hcp
      omega
    rw [hc0, mul_zero, add_zero] at hinv
    exact ⟨by omega, hinv⟩

private theorem mag_difference_loop_body_step (a b : num.Mag) (max_len : Std.Usize)
    (base : Std.U128) (hbase : base.val = limbBase)
    (hcap : max_len.val < Usize.max)
    (out : alloc.vec.Vec Std.U64) (borrow : Std.U128) (i : Std.Usize)
    (hle : i.val ≤ max_len.val) (hbor : borrow.val ≤ 1)
    (houtlen : out.val.length = i.val)
    (hinv : absLimbs out.val + magPrefixVal b i.val =
      magPrefixVal a i.val + limbBase ^ i.val * borrow.val) :
    (if i < max_len then do
        let i1 ← num.Mag.limb_at a i
        let a_i ← lift (core.convert.num.FromU128U64.from i1)
        let i2 ← num.Mag.limb_at b i
        let i3 ← lift (core.convert.num.FromU128U64.from i2)
        let b_i ← i3 + borrow
        let (out1, borrow1) ←
          if a_i >= b_i then do
            let i4 ← a_i - b_i
            let up ← num.split_u128 i4
            let out2 ← alloc.vec.Vec.push out up.lo
            ok (out2, 0#u128)
          else do
            let i4 ← base + a_i
            let i5 ← i4 - b_i
            let up ← num.split_u128 i5
            let out2 ← alloc.vec.Vec.push out up.lo
            ok (out2, 1#u128)
        let i4 ← i + 1#usize
        ok (cont (out1, borrow1, i4))
      else ok (done (out, borrow))) ⦃ r =>
      match r with
      | .done (out', borrow') =>
        out'.val.length = max_len.val ∧ borrow'.val ≤ 1 ∧
        absLimbs out'.val + magPrefixVal b max_len.val =
          magPrefixVal a max_len.val + limbBase ^ max_len.val * borrow'.val
      | .cont (out', borrow', i') =>
        (i'.val ≤ max_len.val ∧ borrow'.val ≤ 1 ∧ out'.val.length = i'.val ∧
         absLimbs out'.val + magPrefixVal b i'.val =
           magPrefixVal a i'.val + limbBase ^ i'.val * borrow'.val) ∧
        max_len.val - i'.val < max_len.val - i.val ⦄ := by
  by_cases hlt : i < max_len
  · rw [if_pos hlt]
    have hilt : i.val < max_len.val := by simpa using hlt
    apply WP.spec_bind (mag_limb_at_spec a i)
    intro l1 hl1
    simp only [lift, ok_bind]
    apply WP.spec_bind (mag_limb_at_spec b i)
    intro l2 hl2
    have hf1 : (core.convert.num.FromU128U64.from l1).val = l1.val :=
      core.convert.num.FromU128U64.from_val_eq l1
    have hf2 : (core.convert.num.FromU128U64.from l2).val = l2.val :=
      core.convert.num.FromU128U64.from_val_eq l2
    have hl1_lt : l1.val < limbBase := u64_val_lt_limbBase l1
    have hl2_lt : l2.val < limbBase := u64_val_lt_limbBase l2
    have h128max : 2 * limbBase ≤ U128.max := by unfold limbBase; simp [U128.max, U128.numBits]
    apply WP.spec_bind (U128.add_spec (x := core.convert.num.FromU128U64.from l2) (y := borrow) (by omega))
    intro bi hbi
    have hbiv : bi.val = l2.val + borrow.val := by omega
    have hbranch :
        (if core.convert.num.FromU128U64.from l1 >= bi then do
          let i4 ← core.convert.num.FromU128U64.from l1 - bi
          let up ← num.split_u128 i4
          let out2 ← alloc.vec.Vec.push out up.lo
          ok (out2, 0#u128)
        else do
          let i4 ← base + core.convert.num.FromU128U64.from l1
          let i5 ← i4 - bi
          let up ← num.split_u128 i5
          let out2 ← alloc.vec.Vec.push out up.lo
          ok (out2, 1#u128)) ⦃ p =>
          p.1.val.length = i.val + 1 ∧ p.2.val ≤ 1 ∧
          absLimbs p.1.val + magPrefixVal b (i.val + 1) =
            magPrefixVal a (i.val + 1) + limbBase ^ (i.val + 1) * p.2.val ⦄ := by
      by_cases hge : core.convert.num.FromU128U64.from l1 >= bi
      · rw [if_pos hge]
        have hge' : bi.val ≤ l1.val := by
          have : bi.val ≤ (core.convert.num.FromU128U64.from l1).val := by simpa using hge
          omega
        apply WP.spec_bind (U128.sub_spec (x := core.convert.num.FromU128U64.from l1) (y := bi) (by omega))
        rintro i4 ⟨hi4, _⟩
        apply WP.spec_bind (split_u128_spec i4)
        intro parts ⟨hplo, _, _⟩
        have hlo_eq : parts.lo.val = l1.val - bi.val := by
          rw [hplo, Nat.mod_eq_of_lt (by omega)]; omega
        apply WP.spec_bind (alloc.vec.Vec.push_spec out parts.lo (by omega))
        intro out2 hout2
        rw [spec_ok]
        refine ⟨by simp [hout2, houtlen], by simp, ?_⟩
        rw [hout2, absLimbs_snoc, houtlen, hlo_eq, magPrefixVal, magPrefixVal, ← hl1, ← hl2]
        have hstep : limbBase ^ i.val * (l1.val - bi.val) + limbBase ^ i.val * bi.val =
            limbBase ^ i.val * l1.val := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hge']
        have hbi_mul : limbBase ^ i.val * bi.val =
            limbBase ^ i.val * l2.val + limbBase ^ i.val * borrow.val := by
          rw [hbiv, Nat.mul_add]
        have h0v : (0#u128).val = 0 := rfl
        rw [h0v, mul_zero, add_zero]
        linarith
      · rw [if_neg hge]
        have hlt' : l1.val < bi.val := by
          have : ¬ (bi.val ≤ (core.convert.num.FromU128U64.from l1).val) := by simpa using hge
          omega
        apply WP.spec_bind (U128.add_spec (x := base) (y := core.convert.num.FromU128U64.from l1) (by omega))
        intro i4 hi4
        apply WP.spec_bind (U128.sub_spec (x := i4) (y := bi) (by omega))
        rintro diff ⟨hdiff, _⟩
        apply WP.spec_bind (split_u128_spec diff)
        intro parts ⟨hplo, _, _⟩
        have hlo_eq : parts.lo.val = limbBase + l1.val - bi.val := by
          rw [hplo, Nat.mod_eq_of_lt (by omega)]; omega
        apply WP.spec_bind (alloc.vec.Vec.push_spec out parts.lo (by omega))
        intro out2 hout2
        rw [spec_ok]
        refine ⟨by simp [hout2, houtlen], by simp, ?_⟩
        rw [hout2, absLimbs_snoc, houtlen, hlo_eq, magPrefixVal, magPrefixVal, ← hl1, ← hl2]
        have hstep : limbBase ^ i.val * (limbBase + l1.val - bi.val) + limbBase ^ i.val * bi.val =
            limbBase ^ i.val * (limbBase + l1.val) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        have hbi_mul : limbBase ^ i.val * bi.val =
            limbBase ^ i.val * l2.val + limbBase ^ i.val * borrow.val := by
          rw [hbiv, Nat.mul_add]
        have hpow : limbBase ^ (i.val + 1) = limbBase ^ i.val * limbBase := pow_succ limbBase i.val
        have h1v : (1#u128).val = 1 := rfl
        rw [h1v, mul_one, hpow]
        linarith
    apply WP.spec_bind hbranch
    rintro ⟨out1, borrow1⟩ ⟨hout1len, hbor1, hinv1⟩
    dsimp only at *
    apply WP.spec_bind (usize_add1_spec i (by omega))
    intro i4 hi4v
    simp only [spec_ok]
    refine ⟨⟨by omega, hbor1, by omega, by simpa [hi4v] using hinv1⟩, by omega⟩
  · rw [if_neg hlt, spec_ok]
    have hieq : i.val = max_len.val := by
      have : ¬ (i.val < max_len.val) := by simpa using hlt
      omega
    rw [hieq] at houtlen hinv
    exact ⟨houtlen, hbor, hinv⟩

private theorem mag_difference_wide_finish (a b : num.Mag) (max_len : Std.Usize)
    (ha : limbCount a ≤ max_len.val) (hb : limbCount b ≤ max_len.val)
    (hcap : max_len.val + 1 < Usize.max)
    (out : alloc.vec.Vec Std.U64) (borrow : Std.U128)
    (hlen : out.val.length = max_len.val) (hbor : borrow.val ≤ 1)
    (hinv : absLimbs out.val + magPrefixVal b max_len.val =
      magPrefixVal a max_len.val + limbBase ^ max_len.val * borrow.val) :
    (if borrow = 0#u128 then do
        let m ← num.Mag.from_limbs out
        num.Int.of num.Sign.Pos m
      else do
        let s := alloc.vec.Vec.deref out
        let v ← num.radix_complement s
        let m ← num.Mag.from_limbs v
        num.Int.of num.Sign.Neg m) ⦃ z =>
      absInt z = (absMag a : ℤ) - (absMag b : ℤ) ∧ IntWF z ∧ intLimbs z ≤ max_len.val ⦄ := by
  rw [magPrefixVal_eq_absMag a max_len.val ha, magPrefixVal_eq_absMag b max_len.val hb] at hinv
  by_cases hb0 : borrow = 0#u128
  · rw [if_pos hb0]
    have hb0v : borrow.val = 0 := by simp [hb0]
    rw [hb0v, mul_zero, add_zero] at hinv
    apply WP.spec_bind (mag_from_limbs_spec out (by omega))
    intro m ⟨hmv, hmwf, hmlc⟩
    refine spec_mono (int_of_spec .Pos m hmwf) ?_
    rintro z ⟨hzv, hzwf, hzlc⟩
    refine ⟨?_, hzwf, by omega⟩
    rw [hzv, absSignZ, one_mul, hmv]
    omega
  · rw [if_neg hb0]
    have hb1v : borrow.val = 1 := by
      have hnz : borrow.val ≠ 0 := fun h => hb0 (UScalar.eq_of_val_eq (by simpa using h))
      omega
    rw [hb1v, mul_one] at hinv
    have hderef : (alloc.vec.Vec.deref out).val = out.val := by
      simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
    apply WP.spec_bind (radix_complement_spec (alloc.vec.Vec.deref out) (by rw [hderef, hlen]; exact hcap))
    intro v ⟨hvlen, hvsum⟩
    rw [hderef, hlen] at hvlen hvsum
    have hv_eq : absLimbs v.val + absMag a = absMag b := by omega
    apply WP.spec_bind (mag_from_limbs_spec v (by omega))
    intro m ⟨hmv, hmwf, _⟩
    have hm_le_b : absMag m ≤ absMag b := by omega
    have hmlc : limbCount m ≤ max_len.val := le_trans (limbCount_le_of_le hmwf hm_le_b) hb
    refine spec_mono (int_of_spec .Neg m hmwf) ?_
    rintro z ⟨hzv, hzwf, hzlc⟩
    refine ⟨?_, hzwf, by omega⟩
    rw [hzv, absSignZ, neg_one_mul, hmv]
    omega

theorem mag_difference_spec (a b : num.Mag)
    (hcap : max (limbCount a) (limbCount b) + 1 < Usize.max) :
    num.Mag.difference a b ⦃ z =>
      absInt z = (absMag a : ℤ) - (absMag b : ℤ) ∧ IntWF z ∧
      intLimbs z ≤ max (limbCount a) (limbCount b) ⦄ := by
  unfold num.Mag.difference
  cases a with
  | Small x =>
    cases b with
    | Small y =>
      dsimp only
      by_cases hge : x >= y
      · rw [if_pos hge]
        have hge' : y.val ≤ x.val := by simpa using hge
        apply WP.spec_bind (U64.sub_spec (x := x) (y := y) hge')
        rintro d ⟨hd, _⟩
        refine spec_mono (int_of_spec .Pos (.Small d) trivial) ?_
        rintro z ⟨hzv, hzwf, hzlc⟩
        refine ⟨?_, hzwf, ?_⟩
        · rw [hzv, absSignZ, one_mul]; simp only [absMag, hd]; omega
        · have hdlc : limbCount (.Small d) ≤ limbCount (.Small x) :=
            limbCount_le_of_le trivial (by simp only [absMag, hd]; omega)
          exact le_trans hzlc (le_trans hdlc (Nat.le_max_left _ _))
      · rw [if_neg hge]
        have hlt' : x.val < y.val := by
          have : ¬ (y.val ≤ x.val) := by simpa using hge
          omega
        apply WP.spec_bind (U64.sub_spec (x := y) (y := x) (by omega))
        rintro d ⟨hd, _⟩
        refine spec_mono (int_of_spec .Neg (.Small d) trivial) ?_
        rintro z ⟨hzv, hzwf, hzlc⟩
        refine ⟨?_, hzwf, ?_⟩
        · rw [hzv, absSignZ, neg_one_mul]; simp only [absMag, hd]; omega
        · have hdlc : limbCount (.Small d) ≤ limbCount (.Small y) :=
            limbCount_le_of_le trivial (by simp only [absMag, hd]; omega)
          exact le_trans hzlc (le_trans hdlc (Nat.le_max_right _ _))
    | Wide vb =>
      dsimp only
      apply WP.spec_bind (mag_limb_len_spec (.Small x))
      intro la hla
      apply WP.spec_bind (mag_limb_len_spec (.Wide vb))
      intro lb hlb
      have hmax : (if la >= lb then ok la else ok lb) ⦃ ml =>
          ml.val = max (limbCount (.Small x)) (limbCount (.Wide vb)) ⦄ := by
        by_cases h : la >= lb
        · rw [if_pos h, spec_ok]
          have : lb.val ≤ la.val := by simpa using h
          omega
        · rw [if_neg h, spec_ok]
          have : la.val < lb.val := by
            have : ¬ (lb.val ≤ la.val) := by simpa using h
            omega
          omega
      apply WP.spec_bind hmax
      intro max_len hml
      apply WP.spec_bind (join_u128_spec 0#u64 1#u64)
      intro base hbase
      have hbasev : base.val = limbBase := by simpa using hbase
      have hloop : num.Mag.difference_loop0 (.Small x) (.Wide vb) max_len base
          (alloc.vec.Vec.new Std.U64) 0#u128 0#usize ⦃ p =>
          p.1.val.length = max_len.val ∧ p.2.val ≤ 1 ∧
          absLimbs p.1.val + magPrefixVal (.Wide vb) max_len.val =
            magPrefixVal (.Small x) max_len.val + limbBase ^ max_len.val * p.2.val ⦄ := by
        unfold num.Mag.difference_loop0
        apply loop.spec_decr_nat
          (measure := fun st : alloc.vec.Vec Std.U64 × Std.U128 × Std.Usize => max_len.val - st.2.2.val)
          (inv := fun st : alloc.vec.Vec Std.U64 × Std.U128 × Std.Usize =>
            st.2.2.val ≤ max_len.val ∧ st.2.1.val ≤ 1 ∧ st.1.val.length = st.2.2.val ∧
            absLimbs st.1.val + magPrefixVal (.Wide vb) st.2.2.val =
              magPrefixVal (.Small x) st.2.2.val + limbBase ^ st.2.2.val * st.2.1.val)
        · rintro ⟨out, borrow, i⟩ ⟨hle, hbor, houtlen, hinv⟩
          dsimp only at *
          unfold num.Mag.difference_loop0.body
          refine spec_mono (mag_difference_loop_body_step (.Small x) (.Wide vb) max_len base hbasev
            (by omega) out borrow i hle hbor houtlen hinv) ?_
          rintro (⟨o, c⟩ | ⟨o, c, j⟩) h <;> exact h
        · simp [alloc.vec.Vec.new, absLimbs, magPrefixVal]
      apply WP.spec_bind hloop
      rintro ⟨out, borrow⟩ ⟨hlen, hbor, hinv⟩
      dsimp only at *
      have hfin := mag_difference_wide_finish (.Small x) (.Wide vb) max_len
        (by omega) (by omega) (by omega) out borrow hlen hbor hinv
      exact spec_mono hfin (fun z ⟨hv, hw, hl⟩ => ⟨hv, hw, by omega⟩)
  | Wide va =>
    dsimp only
    apply WP.spec_bind (mag_limb_len_spec (.Wide va))
    intro la hla
    apply WP.spec_bind (mag_limb_len_spec b)
    intro lb hlb
    have hmax : (if la >= lb then ok la else ok lb) ⦃ ml =>
        ml.val = max (limbCount (.Wide va)) (limbCount b) ⦄ := by
      by_cases h : la >= lb
      · rw [if_pos h, spec_ok]
        have : lb.val ≤ la.val := by simpa using h
        omega
      · rw [if_neg h, spec_ok]
        have : la.val < lb.val := by
          have : ¬ (lb.val ≤ la.val) := by simpa using h
          omega
        omega
    apply WP.spec_bind hmax
    intro max_len hml
    apply WP.spec_bind (join_u128_spec 0#u64 1#u64)
    intro base hbase
    have hbasev : base.val = limbBase := by simpa using hbase
    have hloop : num.Mag.difference_loop1 (.Wide va) b max_len base
        (alloc.vec.Vec.new Std.U64) 0#u128 0#usize ⦃ p =>
        p.1.val.length = max_len.val ∧ p.2.val ≤ 1 ∧
        absLimbs p.1.val + magPrefixVal b max_len.val =
          magPrefixVal (.Wide va) max_len.val + limbBase ^ max_len.val * p.2.val ⦄ := by
      unfold num.Mag.difference_loop1
      apply loop.spec_decr_nat
        (measure := fun st : alloc.vec.Vec Std.U64 × Std.U128 × Std.Usize => max_len.val - st.2.2.val)
        (inv := fun st : alloc.vec.Vec Std.U64 × Std.U128 × Std.Usize =>
          st.2.2.val ≤ max_len.val ∧ st.2.1.val ≤ 1 ∧ st.1.val.length = st.2.2.val ∧
          absLimbs st.1.val + magPrefixVal b st.2.2.val =
            magPrefixVal (.Wide va) st.2.2.val + limbBase ^ st.2.2.val * st.2.1.val)
      · rintro ⟨out, borrow, i⟩ ⟨hle, hbor, houtlen, hinv⟩
        dsimp only at *
        unfold num.Mag.difference_loop1.body
        refine spec_mono (mag_difference_loop_body_step (.Wide va) b max_len base hbasev
          (by omega) out borrow i hle hbor houtlen hinv) ?_
        rintro (⟨o, c⟩ | ⟨o, c, j⟩) h <;> exact h
      · simp [alloc.vec.Vec.new, absLimbs, magPrefixVal]
    apply WP.spec_bind hloop
    rintro ⟨out, borrow⟩ ⟨hlen, hbor, hinv⟩
    dsimp only at *
    have hfin := mag_difference_wide_finish (.Wide va) b max_len
      (by omega) (by omega) (by omega) out borrow hlen hbor hinv
    exact spec_mono hfin (fun z ⟨hv, hw, hl⟩ => ⟨hv, hw, by omega⟩)

theorem mag_minus_spec (a b : num.Mag)
    (hcap : max (limbCount a) (limbCount b) + 1 < Usize.max) :
    num.Mag.minus a b ⦃ opt =>
      match opt with
      | none => absMag a < absMag b
      | some m => absMag b ≤ absMag a ∧ absMag m = absMag a - absMag b ∧ MagWF m ∧
          limbCount m ≤ limbCount a ⦄ := by
  unfold num.Mag.minus
  apply WP.spec_bind (mag_difference_spec a b hcap)
  intro z ⟨hzv, hzwf, _⟩
  cases z with
  | Zero =>
    apply WP.spec_bind mag_zero_spec
    intro m ⟨hmv, hmwf, hmlc⟩
    rw [spec_ok]
    simp only [absInt] at hzv
    exact ⟨by omega, by omega, hmwf, by omega⟩
  | Of sign pm =>
    cases sign with
    | Pos =>
      apply WP.spec_bind (posMag_into_mag_spec pm)
      intro m hm; subst hm
      rw [spec_ok]
      simp only [absInt, absPosMag] at hzv
      have hle : absMag pm.mag ≤ absMag a := by omega
      exact ⟨by omega, by omega, hzwf.1, limbCount_le_of_le hzwf.1 hle⟩
    | Neg =>
      rw [spec_ok]
      simp only [absInt, absPosMag] at hzv
      have hpos : 0 < absMag pm.mag := hzwf.2
      omega

private theorem mag_twice_plus_loop_spec (m : num.Mag) (len : Std.Usize) (bit : Std.U64)
    (hlen : len.val = limbCount m) (hbit : bit.val ≤ 1) (hcap : len.val < Usize.max) :
    num.Mag.twice_plus_loop m len (alloc.vec.Vec.new Std.U64) bit 0#usize ⦃ p =>
      p.1.val.length = len.val ∧ p.2.val ≤ 1 ∧
      absLimbs p.1.val + limbBase ^ len.val * p.2.val = 2 * absMag m + bit.val ⦄ := by
  unfold num.Mag.twice_plus_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec Std.U64 × Std.U64 × Std.Usize => len.val - st.2.2.val)
    (inv := fun st : alloc.vec.Vec Std.U64 × Std.U64 × Std.Usize =>
      st.2.2.val ≤ len.val ∧ st.2.1.val ≤ 1 ∧ st.1.val.length = st.2.2.val ∧
      absLimbs st.1.val + limbBase ^ st.2.2.val * st.2.1.val =
        2 * magPrefixVal m st.2.2.val + bit.val)
  · rintro ⟨out, carry, i⟩ ⟨hle, hc, houtlen, hinv⟩
    dsimp only at *
    unfold num.Mag.twice_plus_loop.body
    by_cases hlt : i < len
    · rw [if_pos hlt]
      have hilt : i.val < len.val := by simpa using hlt
      apply WP.spec_bind (mag_limb_at_spec m i)
      intro limb hlimb
      simp only [lift, ok_bind]
      have hfl : (core.convert.num.FromU128U64.from limb).val = limb.val :=
        core.convert.num.FromU128U64.from_val_eq limb
      have hfc : (core.convert.num.FromU128U64.from carry).val = carry.val :=
        core.convert.num.FromU128U64.from_val_eq carry
      have hlimb_lt : limb.val < limbBase := u64_val_lt_limbBase limb
      have h128max : 2 * limbBase ≤ U128.max := by unfold limbBase; simp [U128.max, U128.numBits]
      have h2_128 : (2#u128).val = 2 := rfl
      apply WP.spec_bind (U128.mul_spec (x := core.convert.num.FromU128U64.from limb) (y := 2#u128) (by
        rw [hfl, h2_128]; omega))
      intro i3 hi3
      apply WP.spec_bind (U128.add_spec (x := i3) (y := core.convert.num.FromU128U64.from carry) (by
        rw [hi3, hfl, hfc, h2_128]; omega))
      intro shifted hshifted
      have hshv : shifted.val = 2 * limb.val + carry.val := by
        have hi3v : i3.val = limb.val * 2 := by simpa [hfl] using hi3
        omega
      apply WP.spec_bind (split_u128_spec shifted)
      intro parts ⟨_, _, hp⟩
      have hphi : parts.hi.val ≤ 1 := by
        have : parts.lo.val + limbBase * parts.hi.val < 2 * limbBase := by omega
        have hb := limbBase_pos
        nlinarith
      apply WP.spec_bind (alloc.vec.Vec.push_spec out parts.lo (by omega))
      intro out1 hout1
      apply WP.spec_bind (usize_add1_spec i (by omega))
      intro i6 hi6v
      simp only [spec_ok]
      refine ⟨⟨by omega, hphi, by simp [hout1, houtlen, hi6v], ?_⟩, by omega⟩
      rw [hout1, absLimbs_snoc, houtlen, hi6v, magPrefixVal, ← hlimb]
      have hpow : limbBase ^ (i.val + 1) = limbBase ^ i.val * limbBase := pow_succ limbBase i.val
      rw [hpow, Nat.mul_assoc]
      have hmul := congrArg (limbBase ^ i.val * ·) (hp.trans hshv)
      simp only [Nat.mul_add] at hmul ⊢
      linarith
    · rw [if_neg hlt]
      simp only [spec_ok]
      have hieq : i.val = len.val := by
        have : ¬ (i.val < len.val) := by simpa using hlt
        omega
      rw [hieq, magPrefixVal_eq_absMag m len.val (by omega)] at hinv
      rw [hieq] at houtlen
      exact ⟨houtlen, hc, hinv⟩
  · simp [alloc.vec.Vec.new, absLimbs, magPrefixVal, hbit]

theorem mag_twice_plus_spec (m : num.Mag) (and_one : Bool)
    (hcap : limbCount m + 1 < Usize.max) :
    num.Mag.twice_plus m and_one ⦃ r =>
      absMag r = 2 * absMag m + (if and_one then 1 else 0) ∧ MagWF r ∧
      limbCount r ≤ limbCount m + 1 ⦄ := by
  unfold num.Mag.twice_plus
  apply WP.spec_bind (mag_limb_len_spec m)
  intro len hlen
  have hcarry : (if and_one then ok 1#u64 else ok 0#u64) ⦃ c =>
      c.val = (if and_one then 1 else 0) ∧ c.val ≤ 1 ⦄ := by
    cases and_one <;> simp
  apply WP.spec_bind hcarry
  intro bit ⟨hbit_eq, hbit_le⟩
  apply WP.spec_bind (mag_twice_plus_loop_spec m len bit hlen hbit_le (by omega))
  rintro ⟨out, carry⟩ ⟨houtlen, hcarry_le, hinv⟩
  dsimp only at *
  have hout1_spec :
      (if carry > 0#u64 then alloc.vec.Vec.push out carry else ok out) ⦃ out1 =>
        out1.val.length ≤ len.val + 1 ∧ absLimbs out1.val = 2 * absMag m + bit.val ⦄ := by
    by_cases hcp : carry > 0#u64
    · rw [if_pos hcp]
      refine spec_mono (alloc.vec.Vec.push_spec out carry (by omega)) ?_
      intro out1 hout1
      refine ⟨by simp [hout1, houtlen], ?_⟩
      rw [hout1, absLimbs_snoc, houtlen, hinv]
    · rw [if_neg hcp, spec_ok]
      have hc0 : carry.val = 0 := by
        have : ¬ (0 < carry.val) := by simpa using hcp
        omega
      rw [hc0, mul_zero, add_zero] at hinv
      exact ⟨by omega, hinv⟩
  apply WP.spec_bind hout1_spec
  intro out1 ⟨hout1len, hout1val⟩
  refine spec_mono (mag_from_limbs_spec out1 (by omega)) ?_
  rintro r ⟨hrval, hrwf, hrlc⟩
  exact ⟨by rw [hrval, hout1val, hbit_eq], hrwf, by omega⟩

/-! ## 6. `Mag` multiplication, Euclidean division, `Int` operations, and `PosQ.of` -/

private theorem mag_mul_inner_loop_spec (other : num.Mag) (len_b : Std.Usize)
    (out0 : alloc.vec.Vec Std.U64) (i : Std.Usize) (a_i : Std.U128)
    (hai : a_i.val < limbBase)
    (hbound : i.val + len_b.val < out0.val.length)
    (hcap : out0.val.length ≤ Usize.max) :
    loop (fun (out1, carry1, j1) =>
      if j1 < len_b then do
        let i1 ← num.Mag.limb_at other j1
        let b_j ← lift (core.convert.num.FromU128U64.from i1)
        let i2 ← a_i * b_j
        let i3 ← i + j1
        let i4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) out1 i3
        let i5 ← lift (core.convert.num.FromU128U64.from i4)
        let i6 ← i2 + i5
        let prod ← i6 + carry1
        let parts ← num.split_u128 prod
        let (_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) out1 i3
        let carry2 ← lift (core.convert.num.FromU128U64.from parts.hi)
        let j2 ← j1 + 1#usize
        let out2 := index_mut_back parts.lo
        ok (cont (out2, carry2, j2))
      else ok (done (out1, carry1))) (out0, 0#u128, 0#usize) ⦃ p =>
      p.1.val.length = out0.val.length ∧
      p.2.val < limbBase ∧
      (∀ k, i.val + len_b.val ≤ k → k < out0.val.length → p.1.val[k]? = out0.val[k]?) ∧
      absLimbs p.1.val + limbBase ^ (i.val + len_b.val) * p.2.val =
        absLimbs out0.val + limbBase ^ i.val * a_i.val * magPrefixVal other len_b.val ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec Std.U64 × Std.U128 × Std.Usize => len_b.val - st.2.2.val)
    (inv := fun st : alloc.vec.Vec Std.U64 × Std.U128 × Std.Usize =>
      st.2.2.val ≤ len_b.val ∧
      st.1.val.length = out0.val.length ∧
      st.2.1.val < limbBase ∧
      (∀ k, i.val + st.2.2.val ≤ k → k < out0.val.length → st.1.val[k]? = out0.val[k]?) ∧
      absLimbs st.1.val + limbBase ^ (i.val + st.2.2.val) * st.2.1.val =
        absLimbs out0.val + limbBase ^ i.val * a_i.val * magPrefixVal other st.2.2.val)
  · rintro ⟨out, carry, j⟩ ⟨hjle, houtlen, hcarry, htail, hinv⟩
    dsimp only at *
    by_cases hlt : j < len_b
    · rw [if_pos hlt]
      have hjlt : j.val < len_b.val := by simpa using hlt
      apply WP.spec_bind (mag_limb_at_spec other j)
      intro l1 hl1
      simp only [lift, ok_bind]
      have hfb : (core.convert.num.FromU128U64.from l1).val = l1.val :=
        core.convert.num.FromU128U64.from_val_eq l1
      have hl1_lt : l1.val < limbBase := u64_val_lt_limbBase l1
      have h128max : limbBase * limbBase - 1 = U128.max := by
        unfold limbBase; simp [U128.max, U128.numBits]
      have hmul_bound : a_i.val * l1.val ≤ (limbBase - 1) * (limbBase - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      apply WP.spec_bind (U128.mul_spec (x := a_i) (y := core.convert.num.FromU128U64.from l1) (by
        rw [hfb]
        have h1 : (limbBase - 1) * (limbBase - 1) ≤ U128.max := by
          unfold limbBase; simp [U128.max, U128.numBits]
        omega))
      intro i2 hi2
      have hi2v : i2.val = a_i.val * l1.val := by rw [hi2, hfb]
      apply WP.spec_bind (Usize.add_spec (x := i) (y := j) (by omega))
      intro i3 hi3
      have hi3v : i3.val = i.val + j.val := by simpa using hi3
      have hi3lt : i3.val < out.val.length := by omega
      rw [vec_index_eq_ok out i3 hi3lt]
      simp only [ok_bind, lift]
      let oldLimb := out.val[i3.val]'hi3lt
      have hold_lt : oldLimb.val < limbBase := u64_val_lt_limbBase oldLimb
      have hf5 : (core.convert.num.FromU128U64.from oldLimb).val = oldLimb.val :=
        core.convert.num.FromU128U64.from_val_eq oldLimb
      have hsum_max : a_i.val * l1.val + oldLimb.val + carry.val ≤ U128.max := by
        have hsq : (limbBase - 1) * (limbBase - 1) + (limbBase - 1) + (limbBase - 1) =
            limbBase * limbBase - 1 := by
          unfold limbBase; norm_num
        omega
      apply WP.spec_bind (U128.add_spec (x := i2) (y := core.convert.num.FromU128U64.from oldLimb) (by omega))
      intro i6 hi6
      apply WP.spec_bind (U128.add_spec (x := i6) (y := carry) (by omega))
      intro prod hprod
      have hprodv : prod.val = a_i.val * l1.val + oldLimb.val + carry.val := by omega
      apply WP.spec_bind (split_u128_spec prod)
      intro parts ⟨_, _, hp⟩
      rw [vec_index_mut_eq_ok out i3 hi3lt]
      simp only [ok_bind, lift]
      apply WP.spec_bind (usize_add1_spec j (by omega))
      intro j1 hj1v
      simp only [spec_ok]
      have hc1 : (core.convert.num.FromU128U64.from parts.hi).val = parts.hi.val :=
        core.convert.num.FromU128U64.from_val_eq parts.hi
      have hphi_lt : parts.hi.val < limbBase := u64_val_lt_limbBase parts.hi
      have hout1len : (out.set i3 parts.lo).val.length = out0.val.length := by simp [houtlen]
      refine ⟨⟨by omega, hout1len, by omega, ?_, ?_⟩, by omega⟩
      · intro k hk hklen
        have hne : k ≠ i3.val := by omega
        have hset : (out.set i3 parts.lo).val[k]? = out.val[k]? := by
          simp [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hne)]
        rw [hset]
        exact htail k (by omega) hklen
      · have hset_val := absLimbs_set out.val i3.val parts.lo hi3lt
        have hset_eq : absLimbs (out.set i3 parts.lo).val = absLimbs (out.val.set i3.val parts.lo) := by
          simp [alloc.vec.Vec.set_val_eq]
        rw [hset_eq, hc1, hj1v, magPrefixVal, ← hl1]
        have hpow1 : limbBase ^ (i.val + (j.val + 1)) = limbBase ^ (i.val + j.val) * limbBase := by
          rw [← Nat.add_assoc, pow_succ]
        have hpow2 : limbBase ^ i.val * a_i.val * (limbBase ^ j.val * l1.val) =
            limbBase ^ (i.val + j.val) * (a_i.val * l1.val) := by
          rw [pow_add]; ring
        have hmul_p := congrArg (limbBase ^ (i.val + j.val) * ·) (hp.trans hprodv)
        simp only [Nat.mul_add] at hmul_p
        rw [hpow1, Nat.mul_assoc, Nat.mul_add, hpow2]
        have hset_val' : absLimbs (out.val.set i3.val parts.lo) + limbBase ^ (i.val + j.val) * oldLimb.val =
            absLimbs out.val + limbBase ^ (i.val + j.val) * parts.lo.val := by
          simpa [hi3v, oldLimb] using hset_val
        linarith
    · rw [if_neg hlt]
      simp only [spec_ok]
      have hjeq : j.val = len_b.val := by
        have : ¬ (j.val < len_b.val) := by simpa using hlt
        omega
      rw [hjeq] at htail hinv
      exact ⟨houtlen, hcarry, htail, hinv⟩
  · refine ⟨by simp, rfl, by simp [limbBase_pos], fun k _ _ => rfl, ?_⟩
    simp [magPrefixVal]

private theorem mag_mul_outer_loop_spec (a b : num.Mag) (len_a len_b : Std.Usize)
    (out0 : alloc.vec.Vec Std.U64)
    (hla : len_a.val = limbCount a) (hlb : len_b.val = limbCount b)
    (hout0 : out0.val = List.replicate (len_a.val + len_b.val) 0#u64)
    (hcap : len_a.val + len_b.val < Usize.max) :
    loop (fun (st : alloc.vec.Vec Std.U64 × Std.Usize) =>
      let (out1, i1) := st
      if i1 < len_a then do
        let i2 ← num.Mag.limb_at a i1
        let a_i ← lift (core.convert.num.FromU128U64.from i2)
        let (out2, carry) ←
          loop (fun (st2 : alloc.vec.Vec Std.U64 × Std.U128 × Std.Usize) =>
            let (o, c, j) := st2
            if j < len_b then do
              let l1 ← num.Mag.limb_at b j
              let b_j ← lift (core.convert.num.FromU128U64.from l1)
              let p0 ← a_i * b_j
              let idx ← i1 + j
              let l4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) o idx
              let l5 ← lift (core.convert.num.FromU128U64.from l4)
              let s6 ← p0 + l5
              let prod ← s6 + c
              let parts ← num.split_u128 prod
              let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) o idx
              let c2 ← lift (core.convert.num.FromU128U64.from parts.hi)
              let j2 ← j + 1#usize
              let o2 := back parts.lo
              ok (cont (o2, c2, j2))
            else ok (done (o, c))) (out1, 0#u128, 0#usize)
        let up ← num.split_u128 carry
        let idx ← i1 + len_b
        let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) out2 idx
        let i4 ← i1 + 1#usize
        let out3 := back up.lo
        ok (cont (out3, i4))
      else ok (done out1)) (out0, 0#usize) ⦃ out =>
      out.val.length = len_a.val + len_b.val ∧
      absLimbs out.val = absMag a * absMag b ⦄ := by
  have hout0len : out0.val.length = len_a.val + len_b.val := by simp [hout0]
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec Std.U64 × Std.Usize => len_a.val - st.2.val)
    (inv := fun st : alloc.vec.Vec Std.U64 × Std.Usize =>
      st.2.val ≤ len_a.val ∧
      st.1.val.length = len_a.val + len_b.val ∧
      (∀ k, st.2.val + len_b.val ≤ k → (hk : k < st.1.val.length) → (st.1.val[k]'hk).val = 0) ∧
      absLimbs st.1.val = magPrefixVal a st.2.val * absMag b)
  · rintro ⟨out, i⟩ ⟨hile, houtlen, hzeros, hinv⟩
    dsimp only at *
    by_cases hlt : i < len_a
    · rw [if_pos hlt]
      have hilt : i.val < len_a.val := by simpa using hlt
      apply WP.spec_bind (mag_limb_at_spec a i)
      intro l2 hl2
      rw [lift, ok_bind]
      have hfai : (core.convert.num.FromU128U64.from l2).val = l2.val :=
        core.convert.num.FromU128U64.from_val_eq l2
      have hai_lt : (core.convert.num.FromU128U64.from l2).val < limbBase := by
        rw [hfai]; exact u64_val_lt_limbBase l2
      refine spec_bind_pair (mag_mul_inner_loop_spec b len_b out i (core.convert.num.FromU128U64.from l2)
        hai_lt (by omega) (by omega)) ?_
      intro out2 carry ⟨hout2len, hcarry, htail, hinner⟩
      dsimp only at hout2len hcarry htail hinner
      apply WP.spec_bind (split_u128_spec carry)
      intro parts ⟨hplo, _, _⟩
      have hlo_eq : parts.lo.val = carry.val := by rw [hplo, Nat.mod_eq_of_lt hcarry]
      apply WP.spec_bind (Usize.add_spec (x := i) (y := len_b) (by omega))
      intro idx hidx
      have hidxv : idx.val = i.val + len_b.val := by simpa using hidx
      have hidxlt : idx.val < out2.val.length := by omega
      rw [alloc.vec.Vec.index_mut_slice_index]
      refine spec_bind_pair (alloc.vec.Vec.index_mut_usize_spec out2 idx (by simpa [alloc.vec.Vec.length] using hidxlt)) ?_
      intro _ back ⟨_, hback⟩
      rw [hback]
      apply WP.spec_bind (usize_add1_spec i (by omega))
      intro i4 hi4v
      simp only [spec_ok]
      have hold0 : (out2.val[idx.val]'hidxlt).val = 0 := by
        have h1 := htail idx.val (by omega) (by omega)
        rw [List.getElem?_eq_getElem hidxlt, List.getElem?_eq_getElem (by omega)] at h1
        have heq := Option.some.inj h1
        have h2 := hzeros idx.val (by omega) (by omega)
        rw [heq]; exact h2
      refine ⟨⟨by omega, by simp [hout2len, houtlen], ?_, ?_⟩, by omega⟩
      · intro k hk hklen
        have hne : k ≠ idx.val := by omega
        have hset : ((out2.set idx parts.lo).val[k]'hklen) = out2.val[k]'(by simp [hout2len] at hklen ⊢; omega) := by
          simp [alloc.vec.Vec.set_val_eq, List.getElem_set_ne (Ne.symm hne)]
        rw [hset]
        have h1 := htail k (by omega) (by simp [hout2len, houtlen] at hklen ⊢; omega)
        rw [List.getElem?_eq_getElem (by simp [hout2len] at hklen ⊢; omega),
            List.getElem?_eq_getElem (by simp [hout2len, houtlen] at hklen ⊢; omega)] at h1
        have heq := Option.some.inj h1
        have h2 := hzeros k (by omega) (by simp [hout2len, houtlen] at hklen ⊢; omega)
        rw [heq]; exact h2
      · have hset_val := absLimbs_set_eq_of_zero out2.val idx.val parts.lo hidxlt hold0
        have hset_eq : absLimbs (out2.set idx parts.lo).val = absLimbs (out2.val.set idx.val parts.lo) := by
          simp [alloc.vec.Vec.set_val_eq]
        rw [hset_eq, hset_val, hidxv, hlo_eq, hinner, hinv, hi4v, magPrefixVal, ← hl2,
            magPrefixVal_eq_absMag b len_b.val (by omega), hfai]
        ring
    · rw [if_neg hlt, spec_ok]
      have hieq : i.val = len_a.val := by
        have : ¬ (i.val < len_a.val) := by simpa using hlt
        omega
      rw [hieq, magPrefixVal_eq_absMag a len_a.val (by omega)] at hinv
      exact ⟨houtlen, hinv⟩
  · refine ⟨by simp, hout0len, ?_, ?_⟩
    · intro k _ hk; simp [hout0]
    · simp [hout0, absLimbs_replicate_zero, magPrefixVal]

theorem mag_mul_spec (a b : num.Mag) (hwfa : MagWF a) (hwfb : MagWF b)
    (hcap : limbCount a + limbCount b < Usize.max) :
    num.Mag.mul a b ⦃ m =>
      absMag m = absMag a * absMag b ∧ MagWF m ∧
      limbCount m ≤ limbCount a + limbCount b ⦄ := by
  unfold num.Mag.mul
  apply WP.spec_bind (mag_is_zero_spec a hwfa)
  intro ba hba
  by_cases hbat : ba = true
  · rw [if_pos hbat]
    have ha0 : absMag a = 0 := hba.mp hbat
    exact spec_mono mag_zero_spec (fun m ⟨hv, hw, hl⟩ => ⟨by simp [hv, ha0], hw, by omega⟩)
  · rw [if_neg hbat]
    apply WP.spec_bind (mag_is_zero_spec b hwfb)
    intro bb hbb
    by_cases hbbt : bb = true
    · rw [if_pos hbbt]
      have hb0 : absMag b = 0 := hbb.mp hbbt
      exact spec_mono mag_zero_spec (fun m ⟨hv, hw, hl⟩ => ⟨by simp [hv, hb0], hw, by omega⟩)
    · rw [if_neg hbbt]
      have hanz : absMag a ≠ 0 := fun h => hbat (hba.mpr h)
      have hbnz : absMag b ≠ 0 := fun h => hbbt (hbb.mpr h)
      cases a with
      | Small x =>
        cases b with
        | Small y =>
          simp only [lift, ok_bind]
          have hfx := core.convert.num.FromU128U64.from_val_eq x
          have hfy := core.convert.num.FromU128U64.from_val_eq y
          have hmul_max : x.val * y.val ≤ U128.max := by
            have := u64_val_lt_limbBase x; have := u64_val_lt_limbBase y
            have : (limbBase - 1) * (limbBase - 1) ≤ U128.max := by
              unfold limbBase; simp [U128.max, U128.numBits]
            have : x.val * y.val ≤ (limbBase - 1) * (limbBase - 1) := Nat.mul_le_mul (by omega) (by omega)
            omega
          apply WP.spec_bind (U128.mul_spec (x := core.convert.num.FromU128U64.from x)
            (y := core.convert.num.FromU128U64.from y) (by rw [hfx, hfy]; exact hmul_max))
          intro prod hprod
          refine spec_mono (mag_from_u128_spec prod) ?_
          rintro m ⟨hmval, hmwf, hmlc⟩
          have hxnz : x.val ≠ 0 := by simpa [absMag] using hanz
          have hynz : y.val ≠ 0 := by simpa [absMag] using hbnz
          refine ⟨by rw [hmval, hprod, hfx, hfy]; simp [absMag], hmwf, ?_⟩
          simp [limbCount, hxnz, hynz] at *
          exact hmlc
        | Wide vb =>
          apply WP.spec_bind (mag_limb_len_spec (.Small x))
          intro len_a hla
          apply WP.spec_bind (mag_limb_len_spec (.Wide vb))
          intro len_b hlb
          apply WP.spec_bind (Usize.add_spec (x := len_a) (y := len_b) (by omega))
          intro total_len htot
          have htotv : total_len.val = len_a.val + len_b.val := by simpa using htot
          apply WP.spec_bind (zeros_spec total_len (by omega))
          intro out hout
          have hloop0 : num.Mag.mul_loop0 x vb len_a len_b out 0#usize ⦃ out1 =>
              out1.val.length = len_a.val + len_b.val ∧
              absLimbs out1.val = absMag (.Small x) * absMag (.Wide vb) ⦄ :=
            mag_mul_outer_loop_spec (.Small x) (.Wide vb) len_a len_b out hla hlb
              (by simpa [htotv] using hout) (by omega)
          apply WP.spec_bind hloop0
          intro out1 ⟨hout1len, hout1val⟩
          refine spec_mono (mag_from_limbs_spec out1 (by omega)) ?_
          rintro m ⟨hmval, hmwf, hmlc⟩
          exact ⟨by rw [hmval, hout1val], hmwf, by omega⟩
      | Wide va =>
        have hother : (match b with | .Small _ => ok b | .Wide _ => ok b) ⦃ b' => b' = b ⦄ := by
          cases b <;> simp
        apply WP.spec_bind hother
        intro b' hb'; subst b'
        apply WP.spec_bind (mag_limb_len_spec (.Wide va))
        intro len_a hla
        apply WP.spec_bind (mag_limb_len_spec b)
        intro len_b hlb
        apply WP.spec_bind (Usize.add_spec (x := len_a) (y := len_b) (by omega))
        intro total_len htot
        have htotv : total_len.val = len_a.val + len_b.val := by simpa using htot
        apply WP.spec_bind (zeros_spec total_len (by omega))
        intro out hout
        have hloop1 : num.Mag.mul_loop1 va b len_a len_b out 0#usize ⦃ out1 =>
            out1.val.length = len_a.val + len_b.val ∧
            absLimbs out1.val = absMag (.Wide va) * absMag b ⦄ :=
          mag_mul_outer_loop_spec (.Wide va) b len_a len_b out hla hlb
            (by simpa [htotv] using hout) (by omega)
        apply WP.spec_bind hloop1
        intro out1 ⟨hout1len, hout1val⟩
        refine spec_mono (mag_from_limbs_spec out1 (by omega)) ?_
        rintro m ⟨hmval, hmwf, hmlc⟩
        exact ⟨by rw [hmval, hout1val], hmwf, by omega⟩

theorem posMag_mul_spec (a b : num.PosMag) (hwfa : PosMagWF a) (hwfb : PosMagWF b)
    (hcap : limbCount a.mag + limbCount b.mag < Usize.max) :
    num.PosMag.mul a b ⦃ p =>
      absPosMag p = absPosMag a * absPosMag b ∧ PosMagWF p ∧
      limbCount p.mag ≤ limbCount a.mag + limbCount b.mag ⦄ := by
  unfold num.PosMag.mul
  apply WP.spec_bind (mag_mul_spec a.mag b.mag hwfa.1 hwfb.1 hcap)
  intro m ⟨hmv, hmwf, hmlc⟩
  rw [spec_ok]
  exact ⟨hmv, ⟨hmwf, by rw [hmv]; exact Nat.mul_pos hwfa.2 hwfb.2⟩, hmlc⟩

private theorem drop_set_of_eq (xs : List Std.U64) (idx : Nat) (v : Std.U64) (h : idx < xs.length) :
    (xs.set idx v).drop idx = v :: xs.drop (idx + 1) := by
  apply List.ext_getElem
  · simp; omega
  · intro j hj1 hj2
    cases j with
    | zero => simp [List.getElem_drop, List.getElem_set_self (by simp; exact h)]
    | succ j =>
      simp only [List.getElem_drop, List.getElem_cons_succ]
      have hne : idx ≠ idx + (j + 1) := by omega
      rw [List.getElem_set_ne hne]
      congr 1; omega

private theorem mag_div_rem_loop0_spec (words : alloc.vec.Vec Std.U64) (d : Std.U64)
    (q0 : alloc.vec.Vec Std.U64) (hd : 0 < d.val)
    (hq0 : q0.val = List.replicate words.val.length 0#u64) :
    num.Mag.div_rem_loop0 words (core.convert.num.FromU128U64.from d) q0 0#u64
      (alloc.vec.Vec.len words) ⦃ p =>
      p.1.val.length = words.val.length ∧
      p.2.val < d.val ∧
      absLimbs words.val = absLimbs p.1.val * d.val + p.2.val ⦄ := by
  unfold num.Mag.div_rem_loop0
  have hfd : (core.convert.num.FromU128U64.from d).val = d.val :=
    core.convert.num.FromU128U64.from_val_eq d
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec Std.U64 × Std.U64 × Std.Usize => st.2.2.val)
    (inv := fun st : alloc.vec.Vec Std.U64 × Std.U64 × Std.Usize =>
      st.2.2.val ≤ words.val.length ∧
      st.1.val.length = words.val.length ∧
      st.2.1.val < d.val ∧
      absLimbs (words.val.drop st.2.2.val) =
        absLimbs (st.1.val.drop st.2.2.val) * d.val + st.2.1.val)
  · rintro ⟨ql, rem, idx⟩ ⟨hle, hqlen, hrem, hinv⟩
    dsimp only at *
    unfold num.Mag.div_rem_loop0.body
    by_cases hpos : idx > 0#usize
    · rw [if_pos hpos]
      have hidxpos : 0 < idx.val := by simpa using hpos
      apply WP.spec_bind (usize_sub1_spec idx hidxpos)
      intro idx1 hi1v
      have hi1lt : idx1.val < words.val.length := by omega
      rw [vec_index_eq_ok words idx1 hi1lt]
      simp only [ok_bind]
      let curLimb := words.val[idx1.val]'hi1lt
      apply WP.spec_bind (join_u128_spec curLimb rem)
      intro cur hcur
      apply WP.spec_bind (U128.div_spec cur (y := core.convert.num.FromU128U64.from d) (by omega))
      intro qv hqv
      apply WP.spec_bind (split_u128_spec qv)
      intro up ⟨huplo, _, _⟩
      have hql_lt : idx1.val < ql.val.length := by omega
      rw [vec_index_mut_eq_ok ql idx1 hql_lt]
      simp only [ok_bind]
      apply WP.spec_bind (U128.rem_spec cur (y := core.convert.num.FromU128U64.from d) (by omega))
      intro rv hrv
      apply WP.spec_bind (split_u128_spec rv)
      intro up1 ⟨hup1lo, _, _⟩
      simp only [spec_ok]
      have hqvv : qv.val = cur.val / d.val := by simpa [hfd] using hqv
      have hrvv : rv.val = cur.val % d.val := by simpa [hfd] using hrv
      have hcur_lt : cur.val < limbBase * d.val := by
        have h1 : curLimb.val < limbBase := u64_val_lt_limbBase curLimb
        have h2 : limbBase * rem.val + limbBase ≤ limbBase * d.val := by
          have : rem.val + 1 ≤ d.val := hrem
          calc limbBase * rem.val + limbBase = limbBase * (rem.val + 1) := by ring
            _ ≤ limbBase * d.val := Nat.mul_le_mul_left _ this
        omega
      have hqv_lt : qv.val < limbBase := by
        rw [hqvv]
        exact Nat.div_lt_of_lt_mul (by linarith)
      have hrv_lt : rv.val < d.val := by rw [hrvv]; exact Nat.mod_lt _ hd
      have hrv_lt_base : rv.val < limbBase := lt_trans hrv_lt (u64_val_lt_limbBase d)
      have huplo_eq : up.lo.val = qv.val := by rw [huplo, Nat.mod_eq_of_lt hqv_lt]
      have hup1lo_eq : up1.lo.val = rv.val := by rw [hup1lo, Nat.mod_eq_of_lt hrv_lt_base]
      refine ⟨⟨by omega, by simp [hqlen], by omega, ?_⟩, by omega⟩
      have hset_drop : (ql.set idx1 up.lo).val.drop idx1.val = up.lo :: ql.val.drop (idx1.val + 1) := by
        simpa [alloc.vec.Vec.set_val_eq] using drop_set_of_eq ql.val idx1.val up.lo hql_lt
      rw [absLimbs_drop_eq_cons words.val idx1.val hi1lt, hset_drop, absLimbs]
      have hidx_eq : idx1.val + 1 = idx.val := by omega
      rw [hidx_eq, hinv, huplo_eq, hup1lo_eq]
      have heuc : cur.val = qv.val * d.val + rv.val := by
        rw [hqvv, hrvv, Nat.mul_comm]; exact (Nat.div_add_mod cur.val d.val).symm
      linarith [hcur, heuc]
    · rw [if_neg hpos]
      simp only [spec_ok]
      have h0 : idx.val = 0 := by
        have : ¬ (0 < idx.val) := by simpa using hpos
        omega
      rw [h0, List.drop_zero, List.drop_zero] at hinv
      exact ⟨hqlen, hrem, hinv⟩
  · refine ⟨by simp [alloc.vec.Vec.len], by simp [hq0], by simpa using hd, ?_⟩
    simp [alloc.vec.Vec.len, hq0, absLimbs]

private theorem u64_bit_extract_and_set (word q_word : Std.U64) (b : Nat) (hb : b < 64)
    (hlow : ∀ k, k ≤ b → q_word.val.testBit k = false) :
    ((word.val >>> b) &&& 1 = (word.val / 2 ^ b) % 2) ∧
    (word.val / 2 ^ b = 2 * (word.val / 2 ^ (b + 1)) + (word.val / 2 ^ b) % 2) ∧
    (q_word.val / 2 ^ b = 2 * (q_word.val / 2 ^ (b + 1))) ∧
    ((q_word.val ||| ((1 <<< b) % U64.size)) / 2 ^ b = 2 * (q_word.val / 2 ^ (b + 1)) + 1) ∧
    (∀ k, k < b → (q_word.val ||| ((1 <<< b) % U64.size)).testBit k = false) := by
  have hbit_eq : (word.val >>> b) &&& 1 = (word.val / 2 ^ b) % 2 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  have hword_step : word.val / 2 ^ b = 2 * (word.val / 2 ^ (b + 1)) + (word.val / 2 ^ b) % 2 := by
    have hdiv : word.val / 2 ^ (b + 1) = (word.val / 2 ^ b) / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [hdiv]
    exact (Nat.div_add_mod (word.val / 2 ^ b) 2).symm
  have hqb0 : q_word.val / 2 ^ b = 2 * (q_word.val / 2 ^ (b + 1)) := by
    have htb : q_word.val.testBit b = false := hlow b (Nat.le_refl b)
    have hdiv : q_word.val / 2 ^ (b + 1) = (q_word.val / 2 ^ b) / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    have hmod0 : (q_word.val / 2 ^ b) % 2 = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at htb
      simp at htb
      omega
    rw [hdiv]
    have := Nat.div_add_mod (q_word.val / 2 ^ b) 2
    omega
  have hpow_lt : 2 ^ b < U64.size := by
    simp only [U64.size, U64.numBits]
    exact Nat.pow_lt_pow_right (by norm_num) hb
  have hshl : (1 <<< b) % U64.size = 2 ^ b := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt hpow_lt]
  have hor_eq : q_word.val ||| 2 ^ b = q_word.val + 2 ^ b := by
    have hmod : q_word.val % 2 ^ (b + 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
      by_cases hk : k < b + 1
      · simp [hk, hlow k (by omega)]
      · simp [hk]
    have hq_decomp : q_word.val = 2 ^ (b + 1) * (q_word.val / 2 ^ (b + 1)) := by
      have := Nat.div_add_mod q_word.val (2 ^ (b + 1))
      omega
    have h2 : q_word.val + 2 ^ b = 2 ^ b * (2 * (q_word.val / 2 ^ (b + 1)) + 1) := by
      conv_lhs => rw [hq_decomp]
      rw [pow_succ]; ring
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hkb : k < b
    · have hne : b ≠ k := by omega
      have htb1 : q_word.val.testBit k = false := hlow k (by omega)
      have htb2 : (q_word.val + 2 ^ b).testBit k = false := by
        rw [h2, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : 2 ^ b * (2 * (q_word.val / 2 ^ (b + 1)) + 1) / 2 ^ k =
            2 ^ (b - k) * (2 * (q_word.val / 2 ^ (b + 1)) + 1) := by
          have hpow : 2 ^ b = 2 ^ k * 2 ^ (b - k) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
          rw [hpow, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
        rw [hdiv]
        have h2div : 2 ∣ 2 ^ (b - k) := by
          have : b - k = (b - k - 1) + 1 := by omega
          rw [this, pow_succ]; exact Nat.dvd_mul_left 2 _
        have hmod2 : (2 ^ (b - k) * (2 * (q_word.val / 2 ^ (b + 1)) + 1)) % 2 = 0 := by
          obtain ⟨t, ht⟩ := h2div
          rw [ht, Nat.mul_assoc, Nat.mul_mod_right]
        simp [hmod2]
      simp [hne, htb1, htb2]
    · by_cases heq : k = b
      · subst heq
        have htb2 : (q_word.val + 2 ^ k).testBit k = true := by
          rw [h2, Nat.testBit_eq_decide_div_mod_eq, Nat.mul_div_cancel_left _ (by positivity)]
          simp
        simp [htb2]
      · have hgt : b < k := by omega
        have hne : b ≠ k := by omega
        have htb2 : (q_word.val + 2 ^ b).testBit k = q_word.val.testBit k := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          rw [hq_decomp]
          have hkge : b + 1 ≤ k := by omega
          have hmul_div : 2 ^ (b + 1) * (q_word.val / 2 ^ (b + 1)) / 2 ^ k =
              (2 ^ (b + 1) * (q_word.val / 2 ^ (b + 1)) + 2 ^ b) / 2 ^ k := by
            have hk_split : 2 ^ k = 2 ^ (b + 1) * 2 ^ (k - (b + 1)) := by
              rw [← pow_add, Nat.add_sub_of_le hkge]
            rw [hk_split]
            set m := q_word.val / 2 ^ (b + 1)
            set d := 2 ^ (k - (b + 1))
            have hdpos : 0 < d := by positivity
            have hlt_rem : (2 ^ (b + 1) * m) % (2 ^ (b + 1) * d) + 2 ^ b < 2 ^ (b + 1) * d := by
              have hrem : (2 ^ (b + 1) * m) % (2 ^ (b + 1) * d) = 2 ^ (b + 1) * (m % d) :=
                Nat.mul_mod_mul_left (2 ^ (b + 1)) m d
              rw [hrem]
              have hmlt : m % d + 1 ≤ d := Nat.mod_lt m hdpos
              have h1 : 2 ^ (b + 1) * (m % d) + 2 ^ (b + 1) ≤ 2 ^ (b + 1) * d := by
                calc 2 ^ (b + 1) * (m % d) + 2 ^ (b + 1)
                    = 2 ^ (b + 1) * (m % d + 1) := by ring
                  _ ≤ 2 ^ (b + 1) * d := Nat.mul_le_mul_left _ hmlt
              have h2b : 2 ^ b < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
              omega
            have hqeq : (2 ^ (b + 1) * m + 2 ^ b) / (2 ^ (b + 1) * d) = (2 ^ (b + 1) * m) / (2 ^ (b + 1) * d) := by
              have hdiv1 : (2 ^ (b + 1) * m) = (2 ^ (b + 1) * d) * ((2 ^ (b + 1) * m) / (2 ^ (b + 1) * d)) +
                  (2 ^ (b + 1) * m) % (2 ^ (b + 1) * d) := (Nat.div_add_mod _ _).symm
              set q0 := (2 ^ (b + 1) * m) / (2 ^ (b + 1) * d)
              set r0 := (2 ^ (b + 1) * m) % (2 ^ (b + 1) * d)
              have hsum : 2 ^ (b + 1) * m + 2 ^ b = (2 ^ (b + 1) * d) * q0 + (r0 + 2 ^ b) := by omega
              rw [hsum, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt_rem, add_zero]
            exact hqeq.symm
          rw [← hmul_div]
        simp [hne, htb2]
  refine ⟨hbit_eq, hword_step, hqb0, ?_, ?_⟩
  · rw [hshl, hor_eq]
    have hdiv : (q_word.val + 2 ^ b) / 2 ^ b = q_word.val / 2 ^ b + 1 := by
      rw [Nat.add_div_right _ (by positivity)]
    rw [hdiv, hqb0]
  · intro k hk
    rw [hshl, Nat.testBit_or, Nat.testBit_two_pow]
    have hne : b ≠ k := by omega
    simp [hne, hlow k (by omega)]

private theorem mag_div_rem_loop1_loop0_spec (divisor : num.PosMag)
    (hwfd : PosMagWF divisor) (rem0 : num.Mag) (word : Std.U64)
    (hrem0_wf : MagWF rem0) (hrem0_lt : absMag rem0 < absPosMag divisor)
    (hcap : limbCount divisor.mag + 2 < Usize.max) :
    num.Mag.div_rem_loop1_loop0 divisor rem0 word 64#u32 0#u64 ⦃ p =>
      MagWF p.1 ∧ absMag p.1 < absPosMag divisor ∧
      limbBase * absMag rem0 + word.val = p.2.val * absPosMag divisor + absMag p.1 ⦄ := by
  unfold num.Mag.div_rem_loop1_loop0
  apply loop.spec_decr_nat
    (measure := fun st : num.Mag × Std.U32 × Std.U64 => st.2.1.val)
    (inv := fun st : num.Mag × Std.U32 × Std.U64 =>
      st.2.1.val ≤ 64 ∧
      MagWF st.1 ∧
      absMag st.1 < absPosMag divisor ∧
      (∀ k, k < st.2.1.val → st.2.2.val.testBit k = false) ∧
      2 ^ (64 - st.2.1.val) * absMag rem0 + word.val / 2 ^ st.2.1.val =
        (st.2.2.val / 2 ^ st.2.1.val) * absPosMag divisor + absMag st.1)
  · rintro ⟨rem, bit_idx, q_word⟩ ⟨hble, hrem_wf, hrem_lt, hqlow, hinv⟩
    dsimp only at *
    unfold num.Mag.div_rem_loop1_loop0.body
    by_cases hpos : bit_idx > 0#u32
    · rw [if_pos hpos]
      have hbpos : 0 < bit_idx.val := by simpa using hpos
      apply WP.spec_bind (u32_sub1_spec bit_idx hbpos)
      intro bit_idx1 hb1v
      have hb1lt : bit_idx1.val < 64 := by omega
      apply WP.spec_bind (U64.ShiftRight_spec word bit_idx1 hb1lt)
      intro i ⟨hival, _⟩
      simp only [lift, ok_bind]
      have hhelpers := u64_bit_extract_and_set word q_word bit_idx1.val hb1lt
        (fun k hk => hqlow k (by omega))
      rcases hhelpers with ⟨hbit_eq, hword_step, hqb0, hqset_div, hqset_low⟩
      have hi1val : (i &&& 1#u64).val = (word.val / 2 ^ bit_idx1.val) % 2 := by
        have h1 : (i &&& 1#u64).val = i.val &&& 1 := rfl
        rw [h1, hival, hbit_eq]
      have hbool_eq : (if decide ((i &&& 1#u64) = 1#u64) then 1 else 0) = (word.val / 2 ^ bit_idx1.val) % 2 := by
        by_cases h1 : (i &&& 1#u64) = 1#u64
        · rw [if_pos (decide_eq_true h1)]
          have : (i &&& 1#u64).val = 1 := by simp [h1]
          omega
        · rw [if_neg (by simpa using h1)]
          have hne : (i &&& 1#u64).val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by simpa using h))
          omega
      have hrem_lc : limbCount rem ≤ limbCount divisor.mag :=
        limbCount_le_of_le hrem_wf (Nat.le_of_lt hrem_lt)
      apply WP.spec_bind (mag_twice_plus_spec rem (decide ((i &&& 1#u64) = 1#u64)) (by omega))
      intro rem1 ⟨hrem1_val, hrem1_wf, hrem1_lc⟩
      apply WP.spec_bind (posMag_as_mag_spec divisor)
      intro md hmd; subst hmd
      apply WP.spec_bind (mag_minus_spec rem1 divisor.mag (by omega))
      intro opt hopt
      have hinv2 :
          2 ^ (64 - bit_idx1.val) * absMag rem0 + word.val / 2 ^ bit_idx1.val =
            (2 * (q_word.val / 2 ^ bit_idx.val)) * absPosMag divisor + absMag rem1 := by
        have hpow : 2 ^ (64 - bit_idx1.val) = 2 * 2 ^ (64 - bit_idx.val) := by
          have : 64 - bit_idx1.val = (64 - bit_idx.val) + 1 := by omega
          rw [this, pow_succ']
        have hidx_eq : bit_idx1.val + 1 = bit_idx.val := by omega
        rw [hpow, hword_step, hidx_eq, hrem1_val, hbool_eq]
        linarith
      cases opt with
      | none =>
        simp only [spec_ok]
        have hidx_eq : bit_idx1.val + 1 = bit_idx.val := by omega
        refine ⟨⟨by omega, hrem1_wf, hopt, fun k hk => hqlow k (by omega), ?_⟩, by omega⟩
        rw [hqb0, hidx_eq]
        exact hinv2
      | some rem2 =>
        obtain ⟨hge, hrem2_val, hrem2_wf, _⟩ := hopt
        apply WP.spec_bind (U64.ShiftLeft_spec 1#u64 bit_idx1 hb1lt)
        intro i2 ⟨hi2v, _⟩
        simp only [lift, ok_bind, spec_ok]
        have hq1_nat : (q_word ||| i2).val = q_word.val ||| ((1 <<< bit_idx1.val) % U64.size) := by
          have h1 : (q_word ||| i2).val = q_word.val ||| i2.val := rfl
          rw [h1, hi2v]; rfl
        have hidx_eq : bit_idx1.val + 1 = bit_idx.val := by omega
        have hrem2_lt : absMag rem2 < absPosMag divisor := by
          have hrem1_lt2 : absMag rem1 < 2 * absPosMag divisor := by
            rw [hrem1_val, hbool_eq]; omega
          unfold absPosMag at *
          omega
        refine ⟨⟨by omega, hrem2_wf, hrem2_lt, fun k hk => by rw [hq1_nat]; exact hqset_low k hk, ?_⟩, by omega⟩
        rw [hq1_nat, hqset_div, hidx_eq, hrem2_val]
        have hsub : absPosMag divisor + (absMag rem1 - absPosMag divisor) = absMag rem1 :=
          Nat.add_sub_of_le hge
        unfold absPosMag at *
        linarith
    · rw [if_neg hpos]
      simp only [spec_ok]
      have hb0 : bit_idx.val = 0 := by
        have : ¬ (0 < bit_idx.val) := by simpa using hpos
        omega
      rw [hb0] at hinv
      simp only [Nat.sub_zero, pow_zero, Nat.div_one] at hinv
      exact ⟨hrem_wf, hrem_lt, by simpa [limbBase] using hinv⟩
  · refine ⟨by simp, hrem0_wf, hrem0_lt, fun k _ => by simp, ?_⟩
    dsimp only
    have hlt64 : word.val < 2 ^ 64 := word.bv.isLt
    have h64v : (64#u32).val = 64 := rfl
    have h0v : (0#u64).val = 0 := rfl
    rw [h64v, h0v, Nat.div_eq_of_lt hlt64]
    simp

private theorem mag_div_rem_loop1_spec (divisor : num.PosMag) (words : alloc.vec.Vec Std.U64)
    (hwfd : PosMagWF divisor) (q0 : alloc.vec.Vec Std.U64)
    (hq0 : q0.val = List.replicate words.val.length 0#u64)
    (hcap : limbCount divisor.mag + 2 < Usize.max) :
    num.Mag.div_rem_loop1 divisor words q0 (.Small 0#u64) (alloc.vec.Vec.len words) ⦃ p =>
      p.1.val.length = words.val.length ∧
      MagWF p.2 ∧ absMag p.2 < absPosMag divisor ∧
      absLimbs words.val = absLimbs p.1.val * absPosMag divisor + absMag p.2 ⦄ := by
  unfold num.Mag.div_rem_loop1
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec Std.U64 × num.Mag × Std.Usize => st.2.2.val)
    (inv := fun st : alloc.vec.Vec Std.U64 × num.Mag × Std.Usize =>
      st.2.2.val ≤ words.val.length ∧
      st.1.val.length = words.val.length ∧
      MagWF st.2.1 ∧
      absMag st.2.1 < absPosMag divisor ∧
      absLimbs (words.val.drop st.2.2.val) =
        absLimbs (st.1.val.drop st.2.2.val) * absPosMag divisor + absMag st.2.1)
  · rintro ⟨ql, rem, limb_idx⟩ ⟨hle, hqlen, hrem_wf, hrem_lt, hinv⟩
    dsimp only at *
    unfold num.Mag.div_rem_loop1.body
    by_cases hpos : limb_idx > 0#usize
    · rw [if_pos hpos]
      have hidxpos : 0 < limb_idx.val := by simpa using hpos
      apply WP.spec_bind (usize_sub1_spec limb_idx hidxpos)
      intro limb_idx1 hi1v
      have hi1lt : limb_idx1.val < words.val.length := by omega
      rw [vec_index_eq_ok words limb_idx1 hi1lt]
      simp only [ok_bind]
      let word := words.val[limb_idx1.val]'hi1lt
      refine spec_bind_pair (mag_div_rem_loop1_loop0_spec divisor hwfd rem word hrem_wf hrem_lt hcap) ?_
      intro rem1 q_word ⟨hrem1_wf, hrem1_lt, hword_eq⟩
      dsimp only at hrem1_wf hrem1_lt hword_eq
      have hql_lt : limb_idx1.val < ql.val.length := by omega
      rw [alloc.vec.Vec.index_mut_slice_index]
      refine spec_bind_pair (alloc.vec.Vec.index_mut_usize_spec ql limb_idx1 (by simpa [alloc.vec.Vec.length] using hql_lt)) ?_
      intro _ back ⟨_, hback⟩
      rw [hback]; simp only [spec_ok]
      refine ⟨⟨by omega, by simp [hqlen], hrem1_wf, hrem1_lt, ?_⟩, by omega⟩
      have hset_drop : (ql.set limb_idx1 q_word).val.drop limb_idx1.val =
          q_word :: ql.val.drop (limb_idx1.val + 1) := by
        simpa [alloc.vec.Vec.set_val_eq] using drop_set_of_eq ql.val limb_idx1.val q_word hql_lt
      rw [absLimbs_drop_eq_cons words.val limb_idx1.val hi1lt, hset_drop, absLimbs]
      have hidx_eq : limb_idx1.val + 1 = limb_idx.val := by omega
      rw [hidx_eq, hinv]
      linarith [hword_eq]
    · rw [if_neg hpos]
      simp only [spec_ok]
      have h0 : limb_idx.val = 0 := by
        have : ¬ (0 < limb_idx.val) := by simpa using hpos
        omega
      rw [h0, List.drop_zero, List.drop_zero] at hinv
      exact ⟨hqlen, hrem_wf, hrem_lt, hinv⟩
  · refine ⟨by simp [alloc.vec.Vec.len], by simp [hq0], trivial, by unfold absPosMag; simpa [absMag] using hwfd.2, ?_⟩
    simp [alloc.vec.Vec.len, hq0, absLimbs, absMag]

private theorem digit_safe (top den : Std.U128) :
    (match den with
     | 0#uscalar => ok 0#u64
     | _ => do
       let q ← top / den
       let p ← num.split_u128 q
       ok p.lo) ⦃ _ => True ⦄ := by
  split
  · rw [spec_ok]; trivial
  · rename_i _ nz
    have ne : den.val ≠ 0 := fun h => nz (UScalar.eq_of_val_eq h)
    apply WP.spec_bind (U128.div_spec top (y:=den) ne)
    intro q _
    apply WP.spec_bind (split_u128_spec q)
    intro _ _; rw [spec_ok]; trivial

/-- A leading-word division only proposes a digit. Its sole unconditional
    obligation is totality; the full-width multiplication below verifies it. -/
private theorem trial_digit_total (a d : num.Mag) :
    num.Mag.trial_digit a d ⦃ _ => True ⦄ := by
  unfold num.Mag.trial_digit
  apply WP.spec_bind (mag_limb_len_spec d)
  intro n hn
  by_cases small : n < 2#usize
  · rw [ite_eq_left small, spec_ok]; trivial
  rw [ite_eq_right small]
  apply WP.spec_bind (Usize.sub_spec (x:=n) (y:=1#usize) (by scalar_tac))
  intro high _
  apply WP.spec_bind (Usize.sub_spec (x:=n) (y:=2#usize) (by scalar_tac))
  intro low _
  apply WP.spec_bind (mag_limb_len_spec a)
  intro i _
  by_cases big : i > n
  · rw [ite_eq_left big]
    simp only [Aeneas.Std.bind_assoc]
    apply WP.spec_bind (mag_limb_at_spec a high)
    intro x _
    apply WP.spec_bind (mag_limb_at_spec a n)
    intro y _
    apply WP.spec_bind (join_u128_spec x y)
    intro top _
    apply WP.spec_bind (mag_limb_at_spec d high)
    intro digit _
    simp only [lift,ok_bind]
    exact digit_safe top (core.convert.num.FromU128U64.from digit)
  · rw [ite_eq_right big]
    simp only [Aeneas.Std.bind_assoc]
    apply WP.spec_bind (mag_limb_at_spec a low)
    intro x _
    apply WP.spec_bind (mag_limb_at_spec a high)
    intro y _
    apply WP.spec_bind (join_u128_spec x y)
    intro top _
    apply WP.spec_bind (mag_limb_at_spec d low)
    intro lowD _
    apply WP.spec_bind (mag_limb_at_spec d high)
    intro highD _
    apply WP.spec_bind (join_u128_spec lowD highD)
    intro den _
    simp only [ok_bind]
    exact digit_safe top den

/-- Every accepted short quotient is the full Euclidean division result.
    The natural remainder is nonnegative. Failure says nothing about it and
    leaves the original unrestricted digit recurrence to compute it. -/
theorem short_quotient_spec (a d : num.Mag) (hd : MagWF d)
    (hcap : max (limbCount a) (limbCount d) + 2 < Usize.max) :
    num.Mag.short_quotient a d ⦃ out => match out with
      | none => True
      | some r => MagWF r.quot ∧ MagWF r.rem ∧
          absMag a = absMag r.quot * absMag d + absMag r.rem ∧ absMag r.rem < absMag d ⦄ := by
  unfold num.Mag.short_quotient
  apply WP.spec_bind (trial_digit_total a d)
  intro word _
  apply WP.spec_bind (mag_from_u64_spec word)
  intro q ⟨_,qw,ql⟩
  apply WP.spec_bind (mag_mul_spec q d qw hd (by omega))
  intro p ⟨pv,_,pl⟩
  apply WP.spec_bind (mag_minus_spec a p (by omega))
  intro diff h
  cases diff with
  | none => rw [spec_ok]; trivial
  | some rem =>
    rcases h with ⟨hle, hv, hw, _⟩
    apply WP.spec_bind (mag_compare_spec rem d hw hd)
    intro c hc
    cases c with
    | Less =>
      rw [spec_ok]
      exact ⟨qw,hw,by dsimp only; rw [← pv,hv,Nat.add_sub_of_le hle],hc⟩
    | Equal => rw [spec_ok]; trivial
    | Greater => rw [spec_ok]; trivial

theorem mag_div_rem_spec (a : num.Mag) (divisor : num.PosMag)
    (hwfa : MagWF a) (hwfd : PosMagWF divisor)
    (hcap : max (limbCount a) (limbCount divisor.mag) + 2 < Usize.max) :
    num.Mag.div_rem a divisor ⦃ dr =>
      MagWF dr.quot ∧ MagWF dr.rem ∧
      limbCount dr.quot ≤ limbCount a ∧
      limbCount dr.rem ≤ limbCount a ∧
      limbCount dr.rem ≤ limbCount divisor.mag ∧
      absMag dr.quot = absMag a / absPosMag divisor ∧
      absMag dr.rem = absMag a % absPosMag divisor ⦄ := by
  have hdpos : 0 < absPosMag divisor := hwfd.2
  have hdiv_unique : ∀ (q r : Nat), absMag a = q * absPosMag divisor + r → r < absPosMag divisor →
      q = absMag a / absPosMag divisor ∧ r = absMag a % absPosMag divisor := by
    intro q r heq hlt
    constructor
    · rw [heq, Nat.mul_comm, Nat.mul_add_div hdpos, Nat.div_eq_of_lt hlt, add_zero]
    · rw [heq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  unfold num.Mag.div_rem
  apply WP.spec_bind (posMag_as_mag_spec divisor)
  intro md hmd; subst hmd
  cases a with
  | Small x =>
    cases hdm : divisor.mag with
    | Small y =>
      dsimp only
      have hypos : 0 < y.val := by simpa [absPosMag, hdm, absMag] using hdpos
      apply WP.spec_bind (U64.div_spec x (y := y) (by omega))
      intro qv hqv
      apply WP.spec_bind (U64.rem_spec x (y := y) (by omega))
      intro rv hrv
      simp only [spec_ok]
      have hqle : limbCount (.Small qv) ≤ limbCount (.Small x) :=
        limbCount_le_of_le trivial (by simp only [absMag, hqv]; exact Nat.div_le_self _ _)
      have hrle_a : limbCount (.Small rv) ≤ limbCount (.Small x) :=
        limbCount_le_of_le trivial (by simp only [absMag, hrv]; exact Nat.mod_le _ _)
      have hrle_d : limbCount (.Small rv) ≤ limbCount (.Small y) :=
        limbCount_le_of_le trivial (by simp only [absMag, hrv]; exact Nat.le_of_lt (Nat.mod_lt _ hypos))
      exact ⟨trivial, trivial, hqle, hrle_a, hrle_d,
        by simpa [absMag, absPosMag, hdm] using hqv,
        by simpa [absMag, absPosMag, hdm] using hrv⟩
    | Wide vd =>
      dsimp only
      apply WP.spec_bind mag_zero_spec
      intro m1 ⟨hm1v, hm1wf, hm1lc⟩
      rw [mag_clone_eq (.Small x)]
      simp only [ok_bind, spec_ok]
      have hwfvd : MagWF (.Wide vd) := by simpa [hdm] using hwfd.1
      have hlt : absMag (.Small x) < absPosMag divisor := by
        have h1 := u64_val_lt_limbBase x
        have h2 := wide_wf_ge_base vd hwfvd
        simp only [absPosMag, hdm, absMag] at h2 ⊢; omega
      have hrle_d : limbCount (.Small x) ≤ limbCount (.Wide vd) := by
        simpa [hdm] using limbCount_le_of_le (a := .Small x) trivial (Nat.le_of_lt hlt)
      exact ⟨hm1wf, trivial, by omega, Nat.le_refl _, hrle_d,
        by rw [hm1v, Nat.div_eq_of_lt hlt], (Nat.mod_eq_of_lt hlt).symm⟩
  | Wide va =>
    cases hdm : divisor.mag with
    | Small y =>
      dsimp only
      simp only [lift, ok_bind]
      have hypos : 0 < y.val := by simpa [absPosMag, hdm, absMag] using hdpos
      have hva_cap : (alloc.vec.Vec.len va.words).val < Usize.max := by
        rw [alloc.vec.Vec.len_val]; simp only [alloc.vec.Vec.length, limbCount] at hcap ⊢; omega
      apply WP.spec_bind (zeros_spec (alloc.vec.Vec.len va.words) hva_cap)
      intro ql hql
      refine spec_bind_pair (mag_div_rem_loop0_spec va.words y ql hypos hql) ?_
      intro ql1 rem ⟨hql1_len, hrem_lt, heuc⟩
      dsimp only at hql1_len hrem_lt heuc
      apply WP.spec_bind (mag_from_limbs_spec ql1 (by simp only [limbCount] at hcap; omega))
      intro mq ⟨hmqv, hmqwf, hmqlc⟩
      simp only [spec_ok]
      have ⟨hqeq, hreq⟩ := hdiv_unique (absMag mq) rem.val
        (by rw [hmqv]; simpa [absMag, absPosMag, hdm] using heuc)
        (by simpa [absPosMag, hdm, absMag] using hrem_lt)
      have hrle_a : limbCount (.Small rem) ≤ limbCount (.Wide va) :=
        limbCount_le_of_le (a := .Small rem) trivial (by simp only [absMag, hreq]; exact Nat.mod_le _ _)
      have hrle_d : limbCount (.Small rem) ≤ limbCount (.Small y) :=
        limbCount_le_of_le (a := .Small rem) trivial (by simp only [absMag]; exact Nat.le_of_lt hrem_lt)
      exact ⟨hmqwf, trivial, by simpa [limbCount, hql1_len] using hmqlc, hrle_a, hrle_d, hqeq, hreq⟩
    | Wide vd =>
      dsimp only
      have hdw : MagWF (.Wide vd) := by simpa [hdm] using hwfd.1
      apply WP.spec_bind (short_quotient_spec (.Wide va) (.Wide vd) hdw (by simpa [hdm] using hcap))
      intro trial htrial
      cases trial with
      | some r =>
        rcases htrial with ⟨qw, rwf, he, hr⟩
        have he' : absMag (.Wide va) = absMag r.quot * absPosMag divisor + absMag r.rem := by
          simpa only [absPosMag,hdm] using he
        have hr' : absMag r.rem < absPosMag divisor := by simpa only [absPosMag,hdm] using hr
        obtain ⟨qv,rv⟩ := hdiv_unique _ _ he' hr'
        rw [spec_ok]
        exact ⟨qw,rwf,limbCount_le_of_le qw (by rw [qv]; exact Nat.div_le_self _ _),
          limbCount_le_of_le rwf (by rw [rv]; exact Nat.mod_le _ _),
          limbCount_le_of_le rwf hr.le,qv,rv⟩
      | none =>
        have hva_cap : (alloc.vec.Vec.len va.words).val < Usize.max := by
          rw [alloc.vec.Vec.len_val]; simp only [alloc.vec.Vec.length, limbCount] at hcap ⊢; omega
        apply WP.spec_bind (zeros_spec (alloc.vec.Vec.len va.words) hva_cap)
        intro ql hql
        apply WP.spec_bind mag_zero_spec
        intro rem0 ⟨hrem0_v, hrem0_wf, _⟩
        have hrem0_eq : rem0 = .Small 0#u64 := by
          cases rem0 with
          | Small v =>
            congr 1; exact UScalar.eq_of_val_eq (by simpa [absMag] using hrem0_v)
          | Wide l =>
            have := wide_wf_pos l hrem0_wf; omega
        rw [hrem0_eq]
        refine spec_bind_pair (mag_div_rem_loop1_spec divisor va.words hwfd ql hql (by omega)) ?_
        intro ql1 rem1 ⟨hql1_len, hrem1_wf, hrem1_lt, heuc⟩
        dsimp only at hql1_len hrem1_wf hrem1_lt heuc
        apply WP.spec_bind (mag_from_limbs_spec ql1 (by simp only [limbCount] at hcap; omega))
        intro mq ⟨hmqv, hmqwf, hmqlc⟩
        simp only [spec_ok]
        have ⟨hqeq, hreq⟩ := hdiv_unique (absMag mq) (absMag rem1)
          (by rw [hmqv]; exact heuc) hrem1_lt
        have hrle_a : limbCount rem1 ≤ limbCount (.Wide va) :=
          limbCount_le_of_le hrem1_wf (by rw [hreq]; exact Nat.mod_le _ _)
        have hrle_d : limbCount rem1 ≤ limbCount (.Wide vd) := by
          simpa [hdm] using limbCount_le_of_le hrem1_wf (Nat.le_of_lt hrem1_lt)
        exact ⟨hmqwf, hrem1_wf, by simpa [limbCount, hql1_len] using hmqlc, hrle_a, hrle_d, hqeq, hreq⟩

/-! ### `Int` operations -/

theorem int_is_even_spec (z : num.Int) (hwf : IntWF z) :
    num.Int.is_even z ⦃ b => b = true ↔ absInt z % 2 = 0 ⦄ := by
  unfold num.Int.is_even
  cases z with
  | Zero => simp [absInt]
  | Of sign pm =>
    apply WP.spec_bind (posMag_as_mag_spec pm)
    intro m hm; subst hm
    refine spec_mono (mag_is_even_spec pm.mag hwf.1) ?_
    intro b hb
    rw [hb]
    cases sign <;> simp [absInt, absPosMag] <;> omega

theorem int_plus_spec (z : num.Int) (more : num.Mag) (hwfz : IntWF z) (hwfm : MagWF more)
    (hcap : max (intLimbs z) (limbCount more) + 1 < Usize.max) :
    num.Int.plus z more ⦃ z' =>
      absInt z' = absInt z + (absMag more : ℤ) ∧ IntWF z' ∧
      intLimbs z' ≤ max (intLimbs z) (limbCount more) + 1 ⦄ := by
  unfold num.Int.plus
  cases z with
  | Zero =>
    rw [mag_clone_eq more]
    simp only [ok_bind]
    refine spec_mono (int_of_spec .Pos more hwfm) ?_
    rintro z' ⟨hzv, hzwf, hzlc⟩
    refine ⟨?_, hzwf, by simp [intLimbs] at *; omega⟩
    rw [hzv, absSignZ, one_mul]; simp [absInt]
  | Of sign pm =>
    cases sign with
    | Pos =>
      apply WP.spec_bind (posMag_plus_spec pm more hwfz (by simpa [intLimbs] using hcap))
      intro pm1 ⟨hpmv, hpmwf, hpmlc⟩
      rw [spec_ok]
      exact ⟨by simp only [absInt, hpmv]; push_cast; rfl, hpmwf, by simp [intLimbs] at *; omega⟩
    | Neg =>
      apply WP.spec_bind (posMag_as_mag_spec pm)
      intro m hm; subst hm
      refine spec_mono (mag_difference_spec more pm.mag (by simp only [intLimbs] at hcap; omega)) ?_
      rintro z' ⟨hzv, hzwf, hzlc⟩
      refine ⟨?_, hzwf, by simp only [intLimbs] at *; omega⟩
      rw [hzv]; simp only [absInt, absPosMag]; omega

theorem int_plus_one_spec (z : num.Int) (hwfz : IntWF z)
    (hcap : max (intLimbs z) 1 + 1 < Usize.max) :
    num.Int.plus_one z ⦃ z' =>
      absInt z' = absInt z + 1 ∧ IntWF z' ∧
      intLimbs z' ≤ max (intLimbs z) 1 + 1 ⦄ := by
  unfold num.Int.plus_one
  apply WP.spec_bind mag_one_spec
  intro m1 ⟨hm1v, hm1wf, hm1lc⟩
  refine spec_mono (int_plus_spec z m1 hwfz hm1wf (by omega)) ?_
  rintro z' ⟨hzv, hzwf, hzlc⟩
  exact ⟨by rw [hzv, hm1v]; norm_num, hzwf, by omega⟩

theorem int_compare_spec (a b : num.Int) (hwfa : IntWF a) (hwfb : IntWF b) :
    num.Int.compare a b ⦃ c => cmpRel c (absInt a) (absInt b) ⦄ := by
  unfold num.Int.compare
  cases a with
  | Zero =>
    cases b with
    | Zero => simp [cmpRel, absInt]
    | Of sb pb =>
      have hpos : 0 < absPosMag pb := hwfb.2
      cases sb <;> simp [cmpRel, absInt] <;> omega
  | Of sa pa =>
    have hposa : 0 < absPosMag pa := hwfa.2
    cases b with
    | Zero =>
      cases sa <;> simp [cmpRel, absInt] <;> omega
    | Of sb pb =>
      have hposb : 0 < absPosMag pb := hwfb.2
      cases sa with
      | Pos =>
        cases sb with
        | Pos =>
          refine spec_mono (posMag_compare_spec pa pb hwfa hwfb) ?_
          intro c hc
          cases c <;> simp only [cmpRel, absInt] at hc ⊢ <;> omega
        | Neg =>
          simp [cmpRel, absInt]; omega
      | Neg =>
        cases sb with
        | Pos =>
          simp [cmpRel, absInt]; omega
        | Neg =>
          refine spec_mono (posMag_compare_spec pb pa hwfb hwfa) ?_
          intro c hc
          cases c <;> simp only [cmpRel, absInt] at hc ⊢ <;> omega

/-! ### Cofactor-carrying Euclidean descent (`num.descend` and `num.PosQ.of`) -/

/-- Invariant of cofactor-carrying Euclidean descent from `(numer, denom)`:
`n = a * x + b * y`, `d = c * x + e * y`, and Bezout determinant `a * e = b * c + 1`. -/
def DescentInv (n d : Nat) (st : num.Descent) : Prop :=
  PosMagWF st.x ∧ PosMagWF st.y ∧ PosMagWF st.a ∧ MagWF st.b ∧ MagWF st.c ∧ PosMagWF st.e ∧
  n = absPosMag st.a * absPosMag st.x + absMag st.b * absPosMag st.y ∧
  d = absMag st.c * absPosMag st.x + absPosMag st.e * absPosMag st.y ∧
  absPosMag st.a * absPosMag st.e = absMag st.b * absMag st.c + 1

private theorem descent_limb_bounds (numer denom : num.PosMag) (st : num.Descent)
    (hinv : DescentInv (absPosMag numer) (absPosMag denom) st) :
    limbCount st.x.mag ≤ limbCount numer.mag ∧
    limbCount st.y.mag ≤ limbCount denom.mag ∧
    limbCount st.a.mag ≤ limbCount numer.mag ∧
    limbCount st.b ≤ limbCount numer.mag ∧
    limbCount st.c ≤ limbCount denom.mag ∧
    limbCount st.e.mag ≤ limbCount denom.mag := by
  rcases hinv with ⟨hx, hy, ha, hb, hc, he, hn, hd, _⟩
  have hxa : absPosMag st.x ≤ absPosMag st.a * absPosMag st.x :=
    Nat.le_mul_of_pos_left _ ha.2
  have hax : absPosMag st.a ≤ absPosMag st.a * absPosMag st.x :=
    Nat.le_mul_of_pos_right _ hx.2
  have hby : absMag st.b ≤ absMag st.b * absPosMag st.y :=
    Nat.le_mul_of_pos_right _ hy.2
  have hye : absPosMag st.y ≤ absPosMag st.e * absPosMag st.y :=
    Nat.le_mul_of_pos_left _ he.2
  have hcx : absMag st.c ≤ absMag st.c * absPosMag st.x :=
    Nat.le_mul_of_pos_right _ hx.2
  have hey : absPosMag st.e ≤ absPosMag st.e * absPosMag st.y :=
    Nat.le_mul_of_pos_right _ hy.2
  refine ⟨limbCount_le_of_le hx.1 (by unfold absPosMag at *; omega),
          limbCount_le_of_le hy.1 (by unfold absPosMag at *; omega),
          limbCount_le_of_le ha.1 (by unfold absPosMag at *; omega),
          limbCount_le_of_le hb (by unfold absPosMag at *; omega),
          limbCount_le_of_le hc (by unfold absPosMag at *; omega),
          limbCount_le_of_le he.1 (by unfold absPosMag at *; omega)⟩

private theorem descend_spec (numer denom : num.PosMag) (st : num.Descent)
    (hinv : DescentInv (absPosMag numer) (absPosMag denom) st)
    (hcap : 2 * max (limbCount numer.mag) (limbCount denom.mag) + 2 < Usize.max) :
    num.descend st ⦃ res =>
      match res with
      | .Lowest pq =>
        PosQWF pq ∧
        absPosMag pq.numer * absPosMag denom = absPosMag numer * absPosMag pq.denom ∧
        limbCount pq.numer.mag ≤ limbCount numer.mag ∧
        limbCount pq.denom.mag ≤ limbCount denom.mag
      | .Further next =>
        DescentInv (absPosMag numer) (absPosMag denom) next ∧
        absPosMag next.x + absPosMag next.y < absPosMag st.x + absPosMag st.y ⦄ := by
  have hbounds := descent_limb_bounds numer denom st hinv
  rcases hbounds with ⟨hlx, hly, hla, hlb, hlc, hle⟩
  rcases hinv with ⟨hx, hy, ha, hb, hc, he, hn, hd, hdet⟩
  unfold num.descend
  apply WP.spec_bind (posMag_as_mag_spec st.x)
  intro mx hmx; subst hmx
  apply WP.spec_bind (posMag_as_mag_spec st.y)
  intro my hmy; subst hmy
  apply WP.spec_bind (mag_difference_spec st.x.mag st.y.mag (by omega))
  intro diff ⟨hdiff_v, hdiff_wf, _⟩
  cases diff with
  | Zero =>
    simp only [absInt] at hdiff_v
    have hxy : absPosMag st.x = absPosMag st.y := by unfold absPosMag; omega
    apply WP.spec_bind (posMag_plus_spec st.a st.b ha (by omega))
    intro pm ⟨hpmv, hpmwf, _⟩
    apply WP.spec_bind (posMag_plus_spec st.e st.c he (by omega))
    intro pm1 ⟨hpm1v, hpm1wf, _⟩
    rw [spec_ok]
    have hbez : absPosMag pm * absPosMag st.e = absPosMag pm1 * absMag st.b + 1 := by
      rw [hpmv, hpm1v]; nlinarith [hdet]
    have hcop : Nat.Coprime (absPosMag pm) (absPosMag pm1) := coprime_of_bezout_nat hbez
    have hne : absPosMag numer = absPosMag pm * absPosMag st.x := by
      rw [hn, hpmv, hxy]; ring
    have hde : absPosMag denom = absPosMag pm1 * absPosMag st.x := by
      rw [hd, hpm1v, hxy]; ring
    have hratio : absPosMag pm * absPosMag denom = absPosMag numer * absPosMag pm1 := by
      rw [hne, hde]; ring
    have hpm_le : absPosMag pm ≤ absPosMag numer := by
      rw [hne]; exact Nat.le_mul_of_pos_right _ hx.2
    have hpm1_le : absPosMag pm1 ≤ absPosMag denom := by
      rw [hde]; exact Nat.le_mul_of_pos_right _ hx.2
    exact ⟨⟨hpmwf, hpm1wf, hcop⟩, hratio,
      limbCount_le_of_le hpmwf.1 hpm_le,
      limbCount_le_of_le hpm1wf.1 hpm1_le⟩
  | Of sign over =>
    cases sign with
    | Pos =>
      simp only [absInt, absPosMag] at hdiff_v
      have hover_eq : absPosMag over + absPosMag st.y = absPosMag st.x := by
        unfold absPosMag; omega
      have hlover : limbCount over.mag ≤ limbCount numer.mag :=
        le_trans (limbCount_le_of_le hdiff_wf.1 (by unfold absPosMag at *; omega)) hlx
      apply WP.spec_bind (posMag_as_mag_spec over)
      intro mo hmo; subst hmo
      apply WP.spec_bind (mag_div_rem_spec over.mag st.y hdiff_wf.1 hy (by omega))
      intro parts ⟨hq_wf, hr_wf, hq_lc, _, _, hq_eq, hr_eq⟩
      apply WP.spec_bind posMag_one_spec
      intro pm1 ⟨hpm1v, hpm1wf, hpm1lc⟩
      apply WP.spec_bind (posMag_plus_spec pm1 parts.quot hpm1wf (by omega))
      intro times ⟨htimes_v, htimes_wf, _⟩
      have htimes_euc : absPosMag times * absPosMag st.y + absMag parts.rem = absPosMag st.x := by
        have hdm := Nat.div_add_mod (absMag over.mag) (absPosMag st.y)
        rw [htimes_v, hpm1v, hq_eq, hr_eq]
        calc (1 + absMag over.mag / absPosMag st.y) * absPosMag st.y + absMag over.mag % absPosMag st.y
            = absPosMag st.y + (absPosMag st.y * (absMag over.mag / absPosMag st.y) + absMag over.mag % absPosMag st.y) := by ring
          _ = absPosMag st.y + absMag over.mag := by rw [hdm]
          _ = absPosMag st.x := by unfold absPosMag at hover_eq ⊢; omega
      have htimes_le_x : absPosMag times ≤ absPosMag st.x := by
        have : absPosMag times ≤ absPosMag times * absPosMag st.y := Nat.le_mul_of_pos_right _ hy.2
        omega
      have hltimes : limbCount times.mag ≤ limbCount numer.mag :=
        le_trans (limbCount_le_of_le htimes_wf.1 htimes_le_x) hlx
      apply WP.spec_bind (posMag_mul_spec st.a times ha htimes_wf (by omega))
      intro atimes ⟨hat_v, hat_wf, _⟩
      have hat_le_n : absPosMag atimes ≤ absPosMag numer := by
        have h1 : absPosMag atimes ≤ absPosMag atimes * absPosMag st.y := Nat.le_mul_of_pos_right _ hy.2
        have h2 : absPosMag atimes * absPosMag st.y ≤ absPosMag st.a * absPosMag st.x := by
          rw [hat_v, ← htimes_euc, Nat.mul_add, Nat.mul_assoc]
          exact Nat.le_add_right _ _
        omega
      have hlat : limbCount atimes.mag ≤ limbCount numer.mag :=
        limbCount_le_of_le hat_wf.1 hat_le_n
      apply WP.spec_bind (posMag_plus_spec atimes st.b hat_wf (by omega))
      intro b_next ⟨hbn_v, hbn_wf, _⟩
      apply WP.spec_bind (posMag_as_mag_spec times)
      intro mt hmt; subst hmt
      apply WP.spec_bind (mag_mul_spec st.c times.mag hc htimes_wf.1 (by omega))
      intro ctimes ⟨hct_v, hct_wf, _⟩
      have hct_le_d : absMag ctimes ≤ absPosMag denom := by
        have h1 : absMag ctimes ≤ absMag ctimes * absPosMag st.y := Nat.le_mul_of_pos_right _ hy.2
        have h2 : absMag ctimes * absPosMag st.y ≤ absMag st.c * absPosMag st.x := by
          rw [hct_v, ← htimes_euc, Nat.mul_add, Nat.mul_assoc]
          exact Nat.le_add_right _ _
        omega
      have hlct : limbCount ctimes ≤ limbCount denom.mag :=
        limbCount_le_of_le hct_wf hct_le_d
      apply WP.spec_bind (posMag_plus_spec st.e ctimes he (by omega))
      intro e_next ⟨hen_v, hen_wf, _⟩
      have hdet' : absPosMag st.a * absPosMag e_next = absPosMag b_next * absMag st.c + 1 := by
        calc absPosMag st.a * absPosMag e_next
            = absPosMag st.a * absPosMag st.e + absPosMag st.a * absMag st.c * absPosMag times := by
                rw [hen_v, hct_v]; unfold absPosMag; ring
          _ = absMag st.b * absMag st.c + 1 + absPosMag st.a * absMag st.c * absPosMag times := by rw [hdet]
          _ = absPosMag b_next * absMag st.c + 1 := by rw [hbn_v, hat_v]; unfold absPosMag; ring
      have hn' : absPosMag numer = absPosMag st.a * absMag parts.rem + absPosMag b_next * absPosMag st.y := by
        rw [hn, ← htimes_euc, hbn_v, hat_v]; ring
      have hd' : absPosMag denom = absMag st.c * absMag parts.rem + absPosMag e_next * absPosMag st.y := by
        rw [hd, ← htimes_euc, hen_v, hct_v]; unfold absPosMag at *; ring
      apply WP.spec_bind (posMag_from_mag_spec parts.rem hr_wf)
      intro opt hopt
      cases opt with
      | none =>
        rw [spec_ok]
        have hr0 : absMag parts.rem = 0 := hopt
        rw [hr0, mul_zero, zero_add] at hn' hd'
        have hcop : Nat.Coprime (absPosMag b_next) (absPosMag e_next) :=
          (coprime_of_bezout_nat (by rw [Nat.mul_comm]; exact hdet')).symm
        have hratio : absPosMag b_next * absPosMag denom = absPosMag numer * absPosMag e_next := by
          rw [hn', hd']; ring
        have hbn_le : absPosMag b_next ≤ absPosMag numer := by
          rw [hn']; exact Nat.le_mul_of_pos_right _ hy.2
        have hen_le : absPosMag e_next ≤ absPosMag denom := by
          rw [hd']; exact Nat.le_mul_of_pos_right _ hy.2
        exact ⟨⟨hbn_wf, hen_wf, hcop⟩, hratio,
          limbCount_le_of_le hbn_wf.1 hbn_le,
          limbCount_le_of_le hen_wf.1 hen_le⟩
      | some rest =>
        obtain ⟨hrest_v, hrest_wf, _⟩ := hopt
        apply WP.spec_bind (posMag_into_mag_spec b_next)
        intro mbn hmbn; subst hmbn
        rw [spec_ok]
        have hrest_lt : absPosMag rest < absPosMag st.y := by
          rw [hrest_v, hr_eq]; exact Nat.mod_lt _ hy.2
        refine ⟨⟨hrest_wf, hy, ha, hbn_wf.1, hc, hen_wf, ?_, ?_, ?_⟩, ?_⟩
        · dsimp only; rw [hrest_v]; exact hn'
        · dsimp only; rw [hrest_v]; exact hd'
        · dsimp only; exact hdet'
        · dsimp only
          have hx_gt_y : absPosMag st.y < absPosMag st.x := by
            have := hdiff_wf.2; unfold absPosMag at *; omega
          omega
    | Neg =>
      simp only [absInt, absPosMag] at hdiff_v
      have hover_eq : absPosMag over + absPosMag st.x = absPosMag st.y := by
        unfold absPosMag; omega
      have hlover : limbCount over.mag ≤ limbCount denom.mag :=
        le_trans (limbCount_le_of_le hdiff_wf.1 (by unfold absPosMag at *; omega)) hly
      apply WP.spec_bind (posMag_as_mag_spec over)
      intro mo hmo; subst hmo
      apply WP.spec_bind (mag_div_rem_spec over.mag st.x hdiff_wf.1 hx (by omega))
      intro parts ⟨hq_wf, hr_wf, hq_lc, _, _, hq_eq, hr_eq⟩
      apply WP.spec_bind posMag_one_spec
      intro pm1 ⟨hpm1v, hpm1wf, hpm1lc⟩
      apply WP.spec_bind (posMag_plus_spec pm1 parts.quot hpm1wf (by omega))
      intro times ⟨htimes_v, htimes_wf, _⟩
      have htimes_euc : absPosMag times * absPosMag st.x + absMag parts.rem = absPosMag st.y := by
        have hdm := Nat.div_add_mod (absMag over.mag) (absPosMag st.x)
        rw [htimes_v, hpm1v, hq_eq, hr_eq]
        calc (1 + absMag over.mag / absPosMag st.x) * absPosMag st.x + absMag over.mag % absPosMag st.x
            = absPosMag st.x + (absPosMag st.x * (absMag over.mag / absPosMag st.x) + absMag over.mag % absPosMag st.x) := by ring
          _ = absPosMag st.x + absMag over.mag := by rw [hdm]
          _ = absPosMag st.y := by unfold absPosMag at hover_eq ⊢; omega
      have htimes_le_y : absPosMag times ≤ absPosMag st.y := by
        have : absPosMag times ≤ absPosMag times * absPosMag st.x := Nat.le_mul_of_pos_right _ hx.2
        omega
      have hltimes : limbCount times.mag ≤ limbCount denom.mag :=
        le_trans (limbCount_le_of_le htimes_wf.1 htimes_le_y) hly
      apply WP.spec_bind (posMag_as_mag_spec times)
      intro mt hmt; subst hmt
      apply WP.spec_bind (mag_mul_spec st.b times.mag hb htimes_wf.1 (by omega))
      intro btimes ⟨hbt_v, hbt_wf, _⟩
      have hbt_le_n : absMag btimes ≤ absPosMag numer := by
        have h1 : absMag btimes ≤ absMag btimes * absPosMag st.x := Nat.le_mul_of_pos_right _ hx.2
        have h2 : absMag btimes * absPosMag st.x ≤ absMag st.b * absPosMag st.y := by
          rw [hbt_v, ← htimes_euc, Nat.mul_add, Nat.mul_assoc]
          exact Nat.le_add_right _ _
        omega
      have hlbt : limbCount btimes ≤ limbCount numer.mag :=
        limbCount_le_of_le hbt_wf hbt_le_n
      apply WP.spec_bind (posMag_plus_spec st.a btimes ha (by omega))
      intro a_next ⟨han_v, han_wf, _⟩
      apply WP.spec_bind (posMag_mul_spec st.e times he htimes_wf (by omega))
      intro etimes ⟨het_v, het_wf, _⟩
      have het_le_d : absPosMag etimes ≤ absPosMag denom := by
        have h1 : absPosMag etimes ≤ absPosMag etimes * absPosMag st.x := Nat.le_mul_of_pos_right _ hx.2
        have h2 : absPosMag etimes * absPosMag st.x ≤ absPosMag st.e * absPosMag st.y := by
          rw [het_v, ← htimes_euc, Nat.mul_add, Nat.mul_assoc]
          exact Nat.le_add_right _ _
        omega
      have hlet : limbCount etimes.mag ≤ limbCount denom.mag :=
        limbCount_le_of_le het_wf.1 het_le_d
      apply WP.spec_bind (posMag_plus_spec etimes st.c het_wf (by omega))
      intro c_next ⟨hcn_v, hcn_wf, _⟩
      have hdet' : absPosMag a_next * absPosMag st.e = absMag st.b * absPosMag c_next + 1 := by
        calc absPosMag a_next * absPosMag st.e
            = absPosMag st.a * absPosMag st.e + absMag st.b * absPosMag st.e * absPosMag times := by
                rw [han_v, hbt_v]; unfold absPosMag; ring
          _ = absMag st.b * absMag st.c + 1 + absMag st.b * absPosMag st.e * absPosMag times := by rw [hdet]
          _ = absMag st.b * absPosMag c_next + 1 := by rw [hcn_v, het_v]; unfold absPosMag; ring
      have hn' : absPosMag numer = absPosMag a_next * absPosMag st.x + absMag st.b * absMag parts.rem := by
        rw [hn, ← htimes_euc, han_v, hbt_v]; unfold absPosMag at *; ring
      have hd' : absPosMag denom = absPosMag c_next * absPosMag st.x + absPosMag st.e * absMag parts.rem := by
        rw [hd, ← htimes_euc, hcn_v, het_v]; ring
      apply WP.spec_bind (posMag_from_mag_spec parts.rem hr_wf)
      intro opt hopt
      cases opt with
      | none =>
        rw [spec_ok]
        have hr0 : absMag parts.rem = 0 := hopt
        rw [hr0, mul_zero, add_zero] at hn' hd'
        have hcop : Nat.Coprime (absPosMag a_next) (absPosMag c_next) :=
          coprime_of_bezout_nat (by rw [Nat.mul_comm (absMag st.b)] at hdet'; exact hdet')
        have hratio : absPosMag a_next * absPosMag denom = absPosMag numer * absPosMag c_next := by
          rw [hn', hd']; ring
        have han_le : absPosMag a_next ≤ absPosMag numer := by
          rw [hn']; exact Nat.le_mul_of_pos_right _ hx.2
        have hcn_le : absPosMag c_next ≤ absPosMag denom := by
          rw [hd']; exact Nat.le_mul_of_pos_right _ hx.2
        exact ⟨⟨han_wf, hcn_wf, hcop⟩, hratio,
          limbCount_le_of_le han_wf.1 han_le,
          limbCount_le_of_le hcn_wf.1 hcn_le⟩
      | some rest =>
        obtain ⟨hrest_v, hrest_wf, _⟩ := hopt
        apply WP.spec_bind (posMag_into_mag_spec c_next)
        intro mcn hmcn; subst hmcn
        rw [spec_ok]
        have hrest_lt : absPosMag rest < absPosMag st.x := by
          rw [hrest_v, hr_eq]; exact Nat.mod_lt _ hx.2
        refine ⟨⟨hx, hrest_wf, han_wf, hb, hcn_wf.1, he, ?_, ?_, ?_⟩, ?_⟩
        · dsimp only; rw [hrest_v]; exact hn'
        · dsimp only; rw [hrest_v]; exact hd'
        · dsimp only; exact hdet'
        · dsimp only
          have hy_gt_x : absPosMag st.x < absPosMag st.y := by
            have := hdiff_wf.2; unfold absPosMag at *; omega
          omega

theorem posQ_of_spec (numer denom : num.PosMag)
    (hwfn : PosMagWF numer) (hwfd : PosMagWF denom)
    (hcap : 2 * max (limbCount numer.mag) (limbCount denom.mag) + 2 < Usize.max) :
    num.PosQ.of numer denom ⦃ pq =>
      PosQWF pq ∧
      absPosQ pq = (absPosMag numer : ℚ) / (absPosMag denom : ℚ) ∧
      limbCount pq.numer.mag ≤ limbCount numer.mag ∧
      limbCount pq.denom.mag ≤ limbCount denom.mag ⦄ := by
  unfold num.PosQ.of
  apply WP.spec_bind posMag_one_spec
  intro pm1 ⟨hpm1v, hpm1wf, _⟩
  apply WP.spec_bind mag_zero_spec
  intro m0 ⟨hm0v, hm0wf, _⟩
  unfold num.PosQ.of_loop
  have hloop :
      loop (fun at1 => num.PosQ.of_loop.body at1)
        { x := numer, y := denom, a := pm1, b := m0, c := m0, e := pm1 } ⦃ pq =>
        PosQWF pq ∧
        absPosMag pq.numer * absPosMag denom = absPosMag numer * absPosMag pq.denom ∧
        limbCount pq.numer.mag ≤ limbCount numer.mag ∧
        limbCount pq.denom.mag ≤ limbCount denom.mag ⦄ := by
    apply loop.spec_decr_nat
      (measure := fun st : num.Descent => absPosMag st.x + absPosMag st.y)
      (inv := DescentInv (absPosMag numer) (absPosMag denom))
    · intro st hinv
      unfold num.PosQ.of_loop.body
      apply WP.spec_bind (descend_spec numer denom st hinv hcap)
      intro res hres
      cases res with
      | Further next => simp only [spec_ok]; exact hres
      | Lowest pq => simp only [spec_ok]; exact hres
    · refine ⟨hwfn, hwfd, hpm1wf, hm0wf, hm0wf, hpm1wf, ?_, ?_, ?_⟩
      · rw [hpm1v, hm0v]; ring
      · rw [hpm1v, hm0v]; ring
      · rw [hpm1v, hm0v]
  refine spec_mono hloop ?_
  rintro pq ⟨hpqwf, hratio, hln, hld⟩
  refine ⟨hpqwf, ?_, hln, hld⟩
  have hden_ne : (absPosMag pq.denom : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hpqwf.2.1.2
  have hd0_ne : (absPosMag denom : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hwfd.2
  unfold absPosQ
  rw [div_eq_div_iff hden_ne hd0_ne]
  exact_mod_cast hratio

end Numbers
end Realization
end SemArb
