import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Coupled Pair-Semiring `R × R[z]/(z^(m+1))`, Shared-Variable Elimination, and TRW Duals

This module formalizes the exact pair-semiring representation `PairTrunc R m` carrying an
**untruncated normalizer** `tot : R` alongside **truncated degree-`≤ m` miss-count coefficients**
`coeff : Fin (m + 1) → R`, for coupled multi-leg `m-MISS` combination laws on factor graphs with
shared variables, together with tree-reweighted (TRW) and variational log-partition brackets for
high-treewidth fallback.

**Scope boundary:** All results concern discrete/integer miss-count laws (`Option ℕ`, where
`none` denotes an unmapped/missing leg outcome strictly distinct from `some 0`) over finite
joint assignment spaces. This module makes **no** claims about graded rank products, does
**not** duplicate independent Bernoulli threshold recurrences, and neither modifies hard
solvency `Γ` nor confers execution authority.

Five core components are proved:

1. **Commutative pair semiring (`PairTrunc R m`, `CommSemiring`):**
   Componentwise addition with exact product on `tot` and truncated Cauchy convolution on
   `coeff : Fin (m + 1) → R`.

2. **Monadic miss-count homomorphism (`addMiss`, `sumMiss`, `embedWeight`, `scalar`,
   `missIndicator`):**
   - `none` (missing/unmapped miss count) is strictly distinct from `some 0` (known zero
     misses): `embedWeight m w none = ⟨w, 0⟩` while `embedWeight m w (some 0) = ⟨w, δ₀ · w⟩`.
   - `embedWeight_mul` proves exact multiplicativity on `(R, ×) × (Option ℕ, addMiss)`.
   - `weight_once_factor_product` attaches each potential factor via `scalar m (ψ f ω)` and
     each distinct leg via unit-weight `missIndicator m (legMiss ℓ ω)`, guaranteeing that the
     joint assignment weight `∏ f, ψ f ω` enters **once per joint assignment**, never once per
     incident leg.

3. **Exact coupled `m-MISS` partition and mass conservation (`coupledPartition`):**
   - `coupledPartition_tot`: `.tot` equals the full untruncated normalizer `∑ ω, W ω`,
     including mass with known misses `> m` and mass with missing misses `none`.
   - `coupledPartition_coeff` and `coupledPartition_sumTrunc`: exact unnormalized mass of
     known-`k`-miss and known-`≤ m`-miss assignments.
   - `coupledPartition_mass_decomposition`: `sumTrunc Z + aboveMMass + missingMass = Z.tot`.
   - `missing_optimistic_bracket`: replacing `none` by `some 0` shifts `sumTrunc` by at most
     `missingMass`.

4. **Preservation under sum/product elimination with shared variables and adverse controls:**
   - `var_elim_step_preserves`, `coupled_shared_var_elim_exact`, and
     `chain_shared_var_elim_exact` prove exact preservation of `.tot`, every `.coeff k`, and
     `sumTrunc` under variable elimination across overlapping cliques sharing variables.
   - Four concrete adverse controls:
     - `missing_distinct_from_zero_miss_control` (`none` vs. `some 0` on positive weight);
     - `mass_above_m_remains_in_normalizer_control` (mass above `m` stays in `Z.tot`);
     - `repeated_leg_adverse_control` (attaching a shared leg twice distorts `1-MISS` from `1`
       to `0`);
     - `weight_per_incident_leg_adverse_control` (weighting per incident leg distorts `0-MISS`
       from `1/4` to `1/10`).

5. **High-treewidth TRW convex dual upper bound & variational lower bound:**
   - `trw_log_partition_upper_bound` (for any nonempty event subset `S ⊆ Ω`, hence both full
     normalizer `Z_tot` and `≤ m`-miss mass `sumTrunc Z`);
   - `variational_log_partition_lower_bound` (Gibbs lower bound);
   - `trw_variational_prob_bracket` (certified `[L, U]` interval on `sumTrunc Z / Z_tot`).
-/

set_option autoImplicit false

namespace SemArb.World.PairSemiring

open scoped BigOperators

/-! ## 1. The commutative pair semiring `PairTrunc R m` -/

/-- Element of the pair semiring `R × R[z]/(z^(m+1))`:
`tot` tracks the full untruncated normalizer, while `coeff k` tracks the degree-`k`
coefficient for `0 ≤ k ≤ m`. -/
@[ext]
structure PairTrunc (R : Type*) (m : ℕ) where
  tot : R
  coeff : Fin (m + 1) → R

namespace PairTrunc

variable {R : Type*} {m : ℕ}

section SemiringOps

variable [CommSemiring R]

def zero : PairTrunc R m :=
  ⟨0, fun _ => 0⟩

def one : PairTrunc R m :=
  ⟨1, fun k => if k.val = 0 then 1 else 0⟩

def add (a b : PairTrunc R m) : PairTrunc R m :=
  ⟨a.tot + b.tot, fun k => a.coeff k + b.coeff k⟩

def mul (a b : PairTrunc R m) : PairTrunc R m :=
  ⟨a.tot * b.tot, fun k =>
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if i.val + j.val = k.val then a.coeff i * b.coeff j else 0⟩

instance : Zero (PairTrunc R m) := ⟨zero⟩
instance : One (PairTrunc R m) := ⟨one⟩
instance : Add (PairTrunc R m) := ⟨add⟩
instance : Mul (PairTrunc R m) := ⟨mul⟩

@[simp] theorem zero_tot : (0 : PairTrunc R m).tot = 0 := rfl
@[simp] theorem zero_coeff (k : Fin (m + 1)) : (0 : PairTrunc R m).coeff k = 0 := rfl

@[simp] theorem one_tot : (1 : PairTrunc R m).tot = 1 := rfl
@[simp] theorem one_coeff (k : Fin (m + 1)) :
    (1 : PairTrunc R m).coeff k = if k.val = 0 then 1 else 0 := rfl

@[simp] theorem add_tot (a b : PairTrunc R m) : (a + b).tot = a.tot + b.tot := rfl
@[simp] theorem add_coeff (a b : PairTrunc R m) (k : Fin (m + 1)) :
    (a + b).coeff k = a.coeff k + b.coeff k := rfl

@[simp] theorem mul_tot (a b : PairTrunc R m) : (a * b).tot = a.tot * b.tot := rfl
@[simp] theorem mul_coeff (a b : PairTrunc R m) (k : Fin (m + 1)) :
    (a * b).coeff k = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if i.val + j.val = k.val then a.coeff i * b.coeff j else 0 := rfl

private theorem add_assoc_aux (a b c : PairTrunc R m) : a + b + c = a + (b + c) := by
  ext k <;> simp [add_assoc]

private theorem zero_add_aux (a : PairTrunc R m) : 0 + a = a := by
  ext k <;> simp

private theorem add_zero_aux (a : PairTrunc R m) : a + 0 = a := by
  ext k <;> simp

private theorem add_comm_aux (a b : PairTrunc R m) : a + b = b + a := by
  ext k <;> simp [add_comm]

private theorem zero_mul_aux (a : PairTrunc R m) : 0 * a = 0 := by
  ext k <;> simp

private theorem mul_zero_aux (a : PairTrunc R m) : a * 0 = 0 := by
  ext k <;> simp

private theorem mul_comm_aux (a b : PairTrunc R m) : a * b = b * a := by
  ext k
  · simp [mul_comm]
  · simp only [mul_coeff]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _
    rw [Nat.add_comm j.val i.val, mul_comm (a.coeff i) (b.coeff j)]

private theorem one_mul_aux (a : PairTrunc R m) : 1 * a = a := by
  ext k
  · simp
  · simp only [mul_coeff, one_coeff]
    let z0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
    have hinner : ∀ i : Fin (m + 1),
        (∑ j : Fin (m + 1),
          if i.val + j.val = k.val then (if i.val = 0 then (1 : R) else 0) * a.coeff j else 0) =
        if i = z0 then a.coeff k else 0 := by
      intro i
      by_cases hi0 : i = z0
      · subst hi0
        simp only [z0, ↓reduceIte, zero_add, one_mul]
        have hsum : (∑ j : Fin (m + 1), if j.val = k.val then a.coeff j else 0) =
            ∑ j : Fin (m + 1), if j = k then a.coeff j else 0 := by
          apply Finset.sum_congr rfl; intro j _
          by_cases hjk : j = k
          · simp [hjk]
          · have hne : j.val ≠ k.val := fun hv => hjk (Fin.ext hv)
            simp [hjk, hne]
        rw [hsum, Finset.sum_ite_eq' Finset.univ k]
        simp
      · have hiv : i.val ≠ 0 := fun hv => hi0 (Fin.ext hv)
        simp only [hiv, ↓reduceIte, zero_mul, ite_self, Finset.sum_const_zero, hi0]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq' Finset.univ z0]
    simp

private theorem mul_one_aux (a : PairTrunc R m) : a * 1 = a := by
  rw [mul_comm_aux, one_mul_aux]

private theorem left_distrib_aux (a b c : PairTrunc R m) : a * (b + c) = a * b + a * c := by
  ext k
  · simp [left_distrib]
  · simp only [mul_coeff, add_coeff]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> simp [left_distrib]

private theorem right_distrib_aux (a b c : PairTrunc R m) : (a + b) * c = a * c + b * c := by
  rw [mul_comm_aux, left_distrib_aux, mul_comm_aux c a, mul_comm_aux c b]

private theorem mul_assoc_aux (a b c : PairTrunc R m) : a * b * c = a * (b * c) := by
  ext k
  · simp [mul_assoc]
  · simp only [mul_coeff]
    -- Rewrite LHS as a triple sum over `i, j, l : Fin (m + 1)`.
    have hL : (∑ u : Fin (m + 1), ∑ l : Fin (m + 1),
          if u.val + l.val = k.val then
            (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              if i.val + j.val = u.val then a.coeff i * b.coeff j else 0) * c.coeff l
          else 0) =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
          if i.val + j.val + l.val = k.val then a.coeff i * b.coeff j * c.coeff l else 0 := by
      have h1 : ∀ u l : Fin (m + 1),
          (if u.val + l.val = k.val then
            (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              if i.val + j.val = u.val then a.coeff i * b.coeff j else 0) * c.coeff l
          else 0) =
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            if u.val + l.val = k.val ∧ i.val + j.val = u.val then
              a.coeff i * b.coeff j * c.coeff l
            else 0 := by
        intro u l
        by_cases hul : u.val + l.val = k.val
        · simp only [hul, true_and, ↓reduceIte, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          split_ifs <;> simp
        · simp [hul]
      simp_rw [h1]
      -- Swap `u` inside `(i, j, l)`.
      calc
        ∑ u : Fin (m + 1), ∑ l : Fin (m + 1), ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            (if u.val + l.val = k.val ∧ i.val + j.val = u.val then
              a.coeff i * b.coeff j * c.coeff l else 0)
            = ∑ l : Fin (m + 1), ∑ u : Fin (m + 1), ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                (if u.val + l.val = k.val ∧ i.val + j.val = u.val then
                  a.coeff i * b.coeff j * c.coeff l else 0) := Finset.sum_comm
        _ = ∑ l : Fin (m + 1), ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ u : Fin (m + 1),
              (if u.val + l.val = k.val ∧ i.val + j.val = u.val then
                a.coeff i * b.coeff j * c.coeff l else 0) := by
              apply Finset.sum_congr rfl; intro l _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro i _
              exact Finset.sum_comm
        _ = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ l : Fin (m + 1), ∑ u : Fin (m + 1),
              (if u.val + l.val = k.val ∧ i.val + j.val = u.val then
                a.coeff i * b.coeff j * c.coeff l else 0) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro i _
              exact Finset.sum_comm
        _ = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
              if i.val + j.val + l.val = k.val then a.coeff i * b.coeff j * c.coeff l else 0 := by
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro j _
              apply Finset.sum_congr rfl; intro l _
              by_cases hsum : i.val + j.val + l.val = k.val
              · have hij_lt : i.val + j.val < m + 1 := by omega
                let u₀ : Fin (m + 1) := ⟨i.val + j.val, hij_lt⟩
                have hite : ∀ u : Fin (m + 1),
                    (if u.val + l.val = k.val ∧ i.val + j.val = u.val then
                      a.coeff i * b.coeff j * c.coeff l else 0) =
                    if u = u₀ then a.coeff i * b.coeff j * c.coeff l else 0 := by
                  intro u
                  by_cases hu : u = u₀
                  · subst hu; simp [u₀, hsum]
                  · have hne : i.val + j.val ≠ u.val := fun heq => hu (Fin.ext heq.symm)
                    simp [hu, hne]
                simp_rw [hite]
                rw [Finset.sum_ite_eq' Finset.univ u₀]
                simp [hsum]
              · have hzero : ∀ u : Fin (m + 1),
                    (if u.val + l.val = k.val ∧ i.val + j.val = u.val then
                      a.coeff i * b.coeff j * c.coeff l else 0) = 0 := by
                  intro u
                  have hnot : ¬ (u.val + l.val = k.val ∧ i.val + j.val = u.val) := by omega
                  simp [hnot]
                simp [hsum, hzero]
    -- Rewrite RHS as the exact same triple sum over `i, j, l : Fin (m + 1)`.
    have hR : (∑ i : Fin (m + 1), ∑ v : Fin (m + 1),
          if i.val + v.val = k.val then
            a.coeff i * (∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
              if j.val + l.val = v.val then b.coeff j * c.coeff l else 0)
          else 0) =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
          if i.val + j.val + l.val = k.val then a.coeff i * b.coeff j * c.coeff l else 0 := by
      have h1 : ∀ i v : Fin (m + 1),
          (if i.val + v.val = k.val then
            a.coeff i * (∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
              if j.val + l.val = v.val then b.coeff j * c.coeff l else 0)
          else 0) =
          ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
            if i.val + v.val = k.val ∧ j.val + l.val = v.val then
              a.coeff i * b.coeff j * c.coeff l
            else 0 := by
        intro i v
        by_cases hiv : i.val + v.val = k.val
        · simp only [hiv, true_and, ↓reduceIte, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro l _
          split_ifs <;> simp [mul_assoc]
        · simp [hiv]
      simp_rw [h1]
      apply Finset.sum_congr rfl; intro i _
      calc
        ∑ v : Fin (m + 1), ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
            (if i.val + v.val = k.val ∧ j.val + l.val = v.val then
              a.coeff i * b.coeff j * c.coeff l else 0)
            = ∑ j : Fin (m + 1), ∑ l : Fin (m + 1), ∑ v : Fin (m + 1),
                (if i.val + v.val = k.val ∧ j.val + l.val = v.val then
                  a.coeff i * b.coeff j * c.coeff l else 0) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro j _
              exact Finset.sum_comm
        _ = ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
              if i.val + j.val + l.val = k.val then a.coeff i * b.coeff j * c.coeff l else 0 := by
              apply Finset.sum_congr rfl; intro j _
              apply Finset.sum_congr rfl; intro l _
              by_cases hsum : i.val + j.val + l.val = k.val
              · have hjl_lt : j.val + l.val < m + 1 := by omega
                let v₀ : Fin (m + 1) := ⟨j.val + l.val, hjl_lt⟩
                have hite : ∀ v : Fin (m + 1),
                    (if i.val + v.val = k.val ∧ j.val + l.val = v.val then
                      a.coeff i * b.coeff j * c.coeff l else 0) =
                    if v = v₀ then a.coeff i * b.coeff j * c.coeff l else 0 := by
                  intro v
                  by_cases hv : v = v₀
                  · subst hv; simp [v₀]; omega
                  · have hne : j.val + l.val ≠ v.val := fun heq => hv (Fin.ext heq.symm)
                    simp [hv, hne]
                simp_rw [hite]
                rw [Finset.sum_ite_eq' Finset.univ v₀]
                simp [hsum]
              · have hzero : ∀ v : Fin (m + 1),
                    (if i.val + v.val = k.val ∧ j.val + l.val = v.val then
                      a.coeff i * b.coeff j * c.coeff l else 0) = 0 := by
                  intro v
                  have hnot : ¬ (i.val + v.val = k.val ∧ j.val + l.val = v.val) := by omega
                  simp [hnot]
                simp [hsum, hzero]
    rw [hL, hR]

instance : CommSemiring (PairTrunc R m) where
  add := add
  add_assoc := add_assoc_aux
  zero := zero
  zero_add := zero_add_aux
  add_zero := add_zero_aux
  nsmul := nsmulRec
  add_comm := add_comm_aux
  mul := mul
  left_distrib := left_distrib_aux
  right_distrib := right_distrib_aux
  zero_mul := zero_mul_aux
  mul_zero := mul_zero_aux
  mul_assoc := mul_assoc_aux
  one := one
  one_mul := one_mul_aux
  mul_one := mul_one_aux
  npow := npowRec
  mul_comm := mul_comm_aux

/-- Sum of all kept coefficients `coeff 0 + ... + coeff m` (the total unnormalized mass
with known miss count `≤ m`). -/
def sumTrunc (x : PairTrunc R m) : R :=
  ∑ k : Fin (m + 1), x.coeff k

theorem sum_tot {ι : Type*} (s : Finset ι) (f : ι → PairTrunc R m) :
    (∑ i ∈ s, f i).tot = ∑ i ∈ s, (f i).tot := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem sum_coeff {ι : Type*} (s : Finset ι) (f : ι → PairTrunc R m) (k : Fin (m + 1)) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem sum_sumTrunc {ι : Type*} (s : Finset ι) (f : ι → PairTrunc R m) :
    sumTrunc (∑ i ∈ s, f i) = ∑ i ∈ s, sumTrunc (f i) := by
  unfold sumTrunc
  simp_rw [sum_coeff]
  exact Finset.sum_comm

theorem prod_tot {ι : Type*} (s : Finset ι) (f : ι → PairTrunc R m) :
    (∏ i ∈ s, f i).tot = ∏ i ∈ s, (f i).tot := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, ih]

end SemiringOps

end PairTrunc

/-! ## 2. Monadic miss-count algebra (`Option ℕ`) and weight-once embedding -/

/-- Exact monadic addition of optional miss counts.
`none` (missing / unmapped / unresolved miss outcome) absorbs all operands and is strictly
distinct from `some 0` (known zero misses). -/
def addMiss : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (a + b)
  | _, _ => none

@[simp] theorem addMiss_some (a b : ℕ) : addMiss (some a) (some b) = some (a + b) := rfl
@[simp] theorem addMiss_none_left (o : Option ℕ) : addMiss none o = none := by cases o <;> rfl
@[simp] theorem addMiss_none_right (o : Option ℕ) : addMiss o none = none := by cases o <;> rfl
@[simp] theorem addMiss_zero_left (o : Option ℕ) : addMiss (some 0) o = o := by
  cases o <;> simp [addMiss]
@[simp] theorem addMiss_zero_right (o : Option ℕ) : addMiss o (some 0) = o := by
  cases o <;> simp [addMiss]

theorem addMiss_comm (a b : Option ℕ) : addMiss a b = addMiss b a := by
  cases a <;> cases b <;> simp [addMiss, Nat.add_comm]

theorem addMiss_assoc (a b c : Option ℕ) : addMiss (addMiss a b) c = addMiss a (addMiss b c) := by
  cases a <;> cases b <;> cases c <;> simp [addMiss, Nat.add_assoc]

/-- Order-independent exact sum of optional miss counts over a finite set of legs `s`.
Returns `none` whenever *any* leg in `s` has `f i = none`; returns `some (∑ i ∈ s, d_i)`
only when every leg in `s` has a known miss count `some d_i`. -/
def sumMiss {ι : Type*} (s : Finset ι) (f : ι → Option ℕ) : Option ℕ :=
  if ∀ i ∈ s, (f i).isSome then some (∑ i ∈ s, (f i).getD 0) else none

@[simp] theorem sumMiss_empty {ι : Type*} (f : ι → Option ℕ) :
    sumMiss (∅ : Finset ι) f = some 0 := by
  simp [sumMiss]

theorem sumMiss_insert {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∉ s)
    (f : ι → Option ℕ) :
    sumMiss (insert a s) f = addMiss (f a) (sumMiss s f) := by
  unfold sumMiss
  cases hfa : f a with
  | none =>
      have hnot : ¬ ∀ i ∈ insert a s, (f i).isSome := by
        intro hall
        have := hall a (Finset.mem_insert_self a s)
        rw [hfa] at this
        exact Bool.false_ne_true this
      simp only [hnot, ↓reduceIte, addMiss_none_left]
  | some d =>
      by_cases hs : ∀ i ∈ s, (f i).isSome
      · have hins : ∀ i ∈ insert a s, (f i).isSome := by
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hmem
          · simp [hfa]
          · exact hs i hmem
        split_ifs
        simp only [Finset.sum_insert ha, hfa, Option.getD_some, addMiss_some]
      · have hnot : ¬ ∀ i ∈ insert a s, (f i).isSome := by
          intro hall
          exact hs fun i hi => hall i (Finset.mem_insert_of_mem hi)
        simp only [hnot, hs, ↓reduceIte, addMiss_none_right]

theorem sumMiss_eq_some_iff {ι : Type*} (s : Finset ι) (f : ι → Option ℕ) (d : ℕ) :
    sumMiss s f = some d ↔ (∀ i ∈ s, (f i).isSome) ∧ (∑ i ∈ s, (f i).getD 0) = d := by
  unfold sumMiss
  split_ifs with h1
  · exact ⟨fun h => ⟨h1, Option.some.inj h⟩, fun h => congrArg some h.2⟩
  · exact ⟨False.elim, fun h => False.elim (h1 h.1)⟩

theorem sumMiss_eq_none_iff {ι : Type*} (s : Finset ι) (f : ι → Option ℕ) :
    sumMiss s f = none ↔ ∃ i ∈ s, f i = none := by
  unfold sumMiss
  split_ifs with h1
  · refine ⟨False.elim, ?_⟩
    rintro ⟨i, hi, hnone⟩
    have h2 := h1 i hi
    rw [hnone] at h2
    exact Bool.false_ne_true h2
  · refine ⟨fun _ => ?_, fun _ => rfl⟩
    push Not at h1
    obtain ⟨i, hi, hns⟩ := h1
    refine ⟨i, hi, ?_⟩
    cases hfi : f i with
    | none => rfl
    | some _ => rw [hfi] at hns; exact False.elim (hns rfl)

theorem sumMiss_union_disjoint {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (hd : Disjoint s t) (f : ι → Option ℕ) :
    sumMiss (s ∪ t) f = addMiss (sumMiss s f) (sumMiss t f) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_t : a ∉ t := Finset.disjoint_left.mp hd (Finset.mem_insert_self a s)
      have hd' : Disjoint s t := Disjoint.mono_left (Finset.subset_insert a s) hd
      have ha_ut : a ∉ s ∪ t := by simp [ha, ha_t]
      rw [Finset.insert_union, sumMiss_insert ha_ut, sumMiss_insert ha, ih hd', addMiss_assoc]

/-- Embed a scalar weight `w : R` and an optional miss count `o : Option ℕ` into
`PairTrunc R m`.
- `some d` with `d ≤ m` puts `w` into BOTH `tot` and `coeff d`;
- `some d` with `d > m` puts `w` into `tot` and `0` into all `coeff k` (preserving mass above
  `m` in the normalizer!);
- `none` (missing/unmapped miss count) puts `w` into `tot` and `0` into all `coeff k`
  (strictly distinct from `some 0`!). -/
def embedWeight {R : Type*} [CommSemiring R] (m : ℕ) (w : R) : Option ℕ → PairTrunc R m
  | some d => ⟨w, fun k => if k.val = d then w else 0⟩
  | none => ⟨w, fun _ => 0⟩

/-- Pure potential-factor embedding (carries weight `w`, adds `some 0` misses). -/
def scalar {R : Type*} [CommSemiring R] (m : ℕ) (w : R) : PairTrunc R m :=
  embedWeight m w (some 0)

/-- Unit-weight leg miss-indicator embedding (carries weight `1`, adds optional miss count `o`).
Multiplying `missIndicator` across legs NEVER re-multiplies the joint assignment weight! -/
def missIndicator {R : Type*} [CommSemiring R] (m : ℕ) (o : Option ℕ) : PairTrunc R m :=
  embedWeight m 1 o

section EmbedProps

variable {R : Type*} [CommSemiring R] {m : ℕ}

@[simp] theorem embedWeight_tot (w : R) (o : Option ℕ) :
    (embedWeight m w o).tot = w := by
  cases o <;> rfl

theorem embedWeight_coeff_some (w : R) (d : ℕ) (k : Fin (m + 1)) :
    (embedWeight m w (some d)).coeff k = if k.val = d then w else 0 := rfl

@[simp] theorem embedWeight_coeff_none (w : R) (k : Fin (m + 1)) :
    (embedWeight m w none).coeff k = 0 := rfl

theorem embedWeight_sumTrunc_some (w : R) (d : ℕ) :
    PairTrunc.sumTrunc (embedWeight m w (some d)) = if d ≤ m then w else 0 := by
  unfold PairTrunc.sumTrunc
  simp only [embedWeight_coeff_some]
  by_cases hdm : d ≤ m
  · let k₀ : Fin (m + 1) := ⟨d, Nat.lt_succ_of_le hdm⟩
    have hite : ∀ k : Fin (m + 1),
        (if k.val = d then w else 0) = if k = k₀ then w else 0 := by
      intro k
      by_cases hk : k = k₀
      · subst hk; simp [k₀]
      · have hne : k.val ≠ d := fun hv => hk (Fin.ext hv)
        simp [hk, hne]
    simp_rw [hite]
    rw [Finset.sum_ite_eq' Finset.univ k₀]
    simp [hdm]
  · have hzero : ∀ k : Fin (m + 1), (if k.val = d then w else 0) = 0 := by
      intro k
      have hne : k.val ≠ d := by omega
      simp [hne]
    simp [hdm, hzero]

@[simp] theorem embedWeight_sumTrunc_none (w : R) :
    PairTrunc.sumTrunc (embedWeight m w none) = 0 := by
  simp [PairTrunc.sumTrunc]

/-- **Exact monoid homomorphism (`embedWeight_mul`):**
Multiplying embedded `(weight, optionalMiss)` elements in `PairTrunc R m` multiplies weights
exactly and adds optional miss counts monadically (`addMiss`), preserving both `tot` and
every `coeff k` simultaneously. -/
theorem embedWeight_mul (w₁ w₂ : R) (o₁ o₂ : Option ℕ) :
    embedWeight m w₁ o₁ * embedWeight m w₂ o₂ =
      embedWeight m (w₁ * w₂) (addMiss o₁ o₂) := by
  cases o₁ with
  | none =>
      cases o₂ <;> ext k <;> simp [embedWeight]
  | some a =>
      cases o₂ with
      | none =>
          ext k <;> simp [embedWeight]
      | some b =>
          ext k
          · simp [embedWeight]
          · simp only [PairTrunc.mul_coeff, embedWeight_coeff_some, addMiss_some]
            by_cases hkab : k.val = a + b
            · have ha_lt : a < m + 1 := by omega
              have hb_lt : b < m + 1 := by omega
              let i₀ : Fin (m + 1) := ⟨a, ha_lt⟩
              let j₀ : Fin (m + 1) := ⟨b, hb_lt⟩
              have houter : ∀ i : Fin (m + 1),
                  (∑ j : Fin (m + 1),
                    if i.val + j.val = k.val then
                      (if i.val = a then w₁ else 0) * (if j.val = b then w₂ else 0)
                    else 0) =
                  if i = i₀ then w₁ * w₂ else 0 := by
                intro i
                by_cases hi : i = i₀
                · subst hi
                  have hinner : ∀ j : Fin (m + 1),
                      (if i₀.val + j.val = k.val then
                        (if i₀.val = a then w₁ else 0) * (if j.val = b then w₂ else 0)
                      else 0) =
                      if j = j₀ then w₁ * w₂ else 0 := by
                    intro j
                    by_cases hj : j = j₀
                    · subst hj; simp [i₀, j₀, hkab]
                    · have hne : j.val ≠ b := fun hv => hj (Fin.ext hv)
                      simp [hj, hne]
                  simp_rw [hinner]
                  rw [Finset.sum_ite_eq' Finset.univ j₀]
                  simp
                · have hne : i.val ≠ a := fun hv => hi (Fin.ext hv)
                  simp [hi, hne]
              simp_rw [houter]
              rw [Finset.sum_ite_eq' Finset.univ i₀]
              simp [hkab]
            · have hzero : ∀ i j : Fin (m + 1),
                  (if i.val + j.val = k.val then
                    (if i.val = a then w₁ else 0) * (if j.val = b then w₂ else 0)
                  else 0) = 0 := by
                intro i j
                by_cases hi : i.val = a
                · by_cases hj : j.val = b
                  · have hne : i.val + j.val ≠ k.val := by omega
                    simp [hne]
                  · simp [hj]
                · simp [hi]
              simp_rw [hzero]
              simp [hkab]

theorem prod_scalar {ι : Type*} (s : Finset ι) (ψ : ι → R) :
    ∏ f ∈ s, scalar m (ψ f) = scalar m (∏ f ∈ s, ψ f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      ext k <;> simp [scalar, embedWeight]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ih]
      unfold scalar
      rw [embedWeight_mul, addMiss_zero_left]

theorem prod_missIndicator {ι : Type*} (s : Finset ι) (legMiss : ι → Option ℕ) :
    ∏ ℓ ∈ s, missIndicator (R := R) m (legMiss ℓ) =
      missIndicator (R := R) m (sumMiss s legMiss) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      ext k <;> simp [missIndicator, embedWeight]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, sumMiss_insert ha, ih]
      unfold missIndicator
      rw [embedWeight_mul, one_mul]

/-- **Weight-once factor-product identity (`weight_once_factor_product`):**
Multiplying potential factors via `scalar` and distinct leg indicators via unit-weight
`missIndicator` includes the joint assignment weight `∏ f ∈ F, ψ f` **exactly once**
(independent of `|L|`) while accumulating `sumMiss L legMiss` across all legs. -/
theorem weight_once_factor_product {F L : Type*} (sF : Finset F) (sL : Finset L)
    (ψ : F → R) (legMiss : L → Option ℕ) :
    (∏ f ∈ sF, scalar m (ψ f)) * (∏ ℓ ∈ sL, missIndicator (R := R) m (legMiss ℓ)) =
      embedWeight m (∏ f ∈ sF, ψ f) (sumMiss sL legMiss) := by
  rw [prod_scalar, prod_missIndicator]
  unfold scalar missIndicator
  rw [embedWeight_mul, mul_one, addMiss_zero_left]

end EmbedProps

/-! ## 3. Exact coupled `m-MISS` partition and mass conservation -/

/-- Full joint `PairTrunc ℝ m` partition over finite assignment space `Ω` with potential
factors `ψ : F → Ω → ℝ` (weight included once per assignment `ω`) and distinct legs
`legMiss : L → Ω → Option ℕ`. -/
def coupledPartition {Ω F L : Type*} [Fintype Ω] [Fintype F] [Fintype L]
    (m : ℕ) (ψ : F → Ω → ℝ) (legMiss : L → Ω → Option ℕ) : PairTrunc ℝ m :=
  ∑ ω : Ω, (∏ f : F, scalar m (ψ f ω)) * (∏ ℓ : L, missIndicator (R := ℝ) m (legMiss ℓ ω))

/-- Total weight of assignments with known total miss count strictly above `m`. -/
def aboveMMass {Ω F L : Type*} [Fintype Ω] [Fintype F] [Fintype L]
    (m : ℕ) (ψ : F → Ω → ℝ) (legMiss : L → Ω → Option ℕ) : ℝ :=
  ∑ ω : Ω,
    match sumMiss Finset.univ (fun ℓ => legMiss ℓ ω) with
    | some d => if m < d then ∏ f : F, ψ f ω else 0
    | none => 0

/-- Total weight of assignments with missing / unmapped total miss status (`none`). -/
def missingMass {Ω F L : Type*} [Fintype Ω] [Fintype F] [Fintype L]
    (ψ : F → Ω → ℝ) (legMiss : L → Ω → Option ℕ) : ℝ :=
  ∑ ω : Ω,
    if sumMiss Finset.univ (fun ℓ => legMiss ℓ ω) = none then ∏ f : F, ψ f ω else 0

theorem coupledPartition_eq_sum_embed {Ω F L : Type*} [Fintype Ω] [Fintype F] [Fintype L]
    (m : ℕ) (ψ : F → Ω → ℝ) (legMiss : L → Ω → Option ℕ) :
    coupledPartition m ψ legMiss =
      ∑ ω : Ω, embedWeight m (∏ f : F, ψ f ω) (sumMiss Finset.univ (fun ℓ => legMiss ℓ ω)) := by
  unfold coupledPartition
  apply Finset.sum_congr rfl; intro ω _
  exact weight_once_factor_product Finset.univ Finset.univ (fun f => ψ f ω) (fun ℓ => legMiss ℓ ω)

/-- `.tot` recovers the exact full untruncated normalizer `∑ ω, ∏ f, ψ f ω`, including all
mass with misses `> m` and all mass with missing misses `none`. -/
theorem coupledPartition_tot {Ω F L : Type*} [Fintype Ω] [Fintype F] [Fintype L]
    (m : ℕ) (ψ : F → Ω → ℝ) (legMiss : L → Ω → Option ℕ) :
    (coupledPartition m ψ legMiss).tot = ∑ ω : Ω, ∏ f : F, ψ f ω := by
  rw [coupledPartition_eq_sum_embed, PairTrunc.sum_tot]
  apply Finset.sum_congr rfl; intro ω _
  exact embedWeight_tot _ _

/-- `.coeff k` equals the exact unnormalized weight of assignments whose total miss count is
known to equal `some k.val`. -/
theorem coupledPartition_coeff {Ω F L : Type*} [Fintype Ω] [Fintype F] [Fintype L]
    (m : ℕ) (ψ : F → Ω → ℝ) (legMiss : L → Ω → Option ℕ) (k : Fin (m + 1)) :
    (coupledPartition m ψ legMiss).coeff k =
      ∑ ω : Ω,
        if sumMiss Finset.univ (fun ℓ => legMiss ℓ ω) = some k.val then
          ∏ f : F, ψ f ω
        else 0 := by
  rw [coupledPartition_eq_sum_embed, PairTrunc.sum_coeff]
  apply Finset.sum_congr rfl; intro ω _
  cases h : sumMiss Finset.univ (fun ℓ => legMiss ℓ ω) with
  | none => simp
  | some d =>
      simp only [embedWeight_coeff_some, Option.some.injEq]
      by_cases hdk : d = k.val
      · subst hdk; simp
      · have hne : k.val ≠ d := Ne.symm hdk
        simp [hdk, hne]

/-- `sumTrunc` equals the exact unnormalized weight of assignments with known total miss count
`≤ m` (strictly excluding both `> m` and `none`). -/
theorem coupledPartition_sumTrunc {Ω F L : Type*} [Fintype Ω] [Fintype F] [Fintype L]
    (m : ℕ) (ψ : F → Ω → ℝ) (legMiss : L → Ω → Option ℕ) :
    PairTrunc.sumTrunc (coupledPartition m ψ legMiss) =
      ∑ ω : Ω,
        match sumMiss Finset.univ (fun ℓ => legMiss ℓ ω) with
        | some d => if d ≤ m then ∏ f : F, ψ f ω else 0
        | none => 0 := by
  rw [coupledPartition_eq_sum_embed, PairTrunc.sum_sumTrunc]
  apply Finset.sum_congr rfl; intro ω _
  cases h : sumMiss Finset.univ (fun ℓ => legMiss ℓ ω) with
  | none => simp
  | some d => exact embedWeight_sumTrunc_some _ d

/-- **Exact three-way mass decomposition (`coupledPartition_mass_decomposition`):**
The full normalizer `Z.tot` decomposes identically into three disjoint buckets:
`sumTrunc Z` (known `≤ m` misses) + `aboveMMass` (known `> m` misses) + `missingMass` (`none`). -/
theorem coupledPartition_mass_decomposition {Ω F L : Type*} [Fintype Ω] [Fintype F] [Fintype L]
    (m : ℕ) (ψ : F → Ω → ℝ) (legMiss : L → Ω → Option ℕ) :
    PairTrunc.sumTrunc (coupledPartition m ψ legMiss) +
        aboveMMass m ψ legMiss +
        missingMass ψ legMiss =
      (coupledPartition m ψ legMiss).tot := by
  rw [coupledPartition_sumTrunc, coupledPartition_tot]
  unfold aboveMMass missingMass
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro ω _
  cases h : sumMiss Finset.univ (fun ℓ => legMiss ℓ ω) with
  | none => simp
  | some d =>
      by_cases hdm : d ≤ m
      · have hnot : ¬ m < d := by omega
        simp [hdm, hnot]
      · have hgt : m < d := by omega
        simp [hdm, hgt]

/-- **Exact coupled `m-MISS` probability bounds (`coupledPartition_prob_bounds`):**
Under nonnegative assignment weights and positive normalizer `0 < Z.tot`, the exact ratio
`sumTrunc Z / Z.tot` lies in `[0, 1]` and equals the exact normalized probability of known
`≤ m`-miss assignments. -/
theorem coupledPartition_prob_bounds {Ω F L : Type*} [Fintype Ω] [Fintype F] [Fintype L]
    (m : ℕ) (ψ : F → Ω → ℝ) (legMiss : L → Ω → Option ℕ)
    (hW_nn : ∀ ω : Ω, 0 ≤ ∏ f : F, ψ f ω)
    (hZ_pos : 0 < (coupledPartition m ψ legMiss).tot) :
    0 ≤ PairTrunc.sumTrunc (coupledPartition m ψ legMiss) / (coupledPartition m ψ legMiss).tot ∧
      PairTrunc.sumTrunc (coupledPartition m ψ legMiss) / (coupledPartition m ψ legMiss).tot ≤ 1 := by
  have htrunc_nn : 0 ≤ PairTrunc.sumTrunc (coupledPartition m ψ legMiss) := by
    rw [coupledPartition_sumTrunc]
    apply Finset.sum_nonneg; intro ω _
    cases sumMiss Finset.univ (fun ℓ => legMiss ℓ ω) with
    | none => exact le_refl 0
    | some d => dsimp only; split_ifs <;> [exact hW_nn ω; exact le_refl 0]
  have habove_nn : 0 ≤ aboveMMass m ψ legMiss := by
    unfold aboveMMass
    apply Finset.sum_nonneg; intro ω _
    cases sumMiss Finset.univ (fun ℓ => legMiss ℓ ω) with
    | none => exact le_refl 0
    | some d => dsimp only; split_ifs <;> [exact hW_nn ω; exact le_refl 0]
  have hmiss_nn : 0 ≤ missingMass ψ legMiss := by
    unfold missingMass
    apply Finset.sum_nonneg; intro ω _
    split_ifs <;> [exact hW_nn ω; exact le_refl 0]
  have hdecomp := coupledPartition_mass_decomposition m ψ legMiss
  constructor
  · exact div_nonneg htrunc_nn (le_of_lt hZ_pos)
  · rw [div_le_one hZ_pos]
    linarith

/-- **Conservative-vs-optimistic missing-outcome bracket (`missing_optimistic_bracket`):**
Replacing `none` legs by `some 0` (`fun ℓ ω => some ((legMiss ℓ ω).getD 0)`) leaves the
normalizer `.tot` unchanged and increases `sumTrunc` by at least `0` and at most
`missingMass ψ legMiss`. -/
theorem missing_optimistic_bracket {Ω F L : Type*} [Fintype Ω] [Fintype F] [Fintype L]
    (m : ℕ) (ψ : F → Ω → ℝ) (legMiss : L → Ω → Option ℕ)
    (hW_nn : ∀ ω : Ω, 0 ≤ ∏ f : F, ψ f ω) :
    let optLeg : L → Ω → Option ℕ := fun ℓ ω => some ((legMiss ℓ ω).getD 0)
    (coupledPartition m ψ optLeg).tot = (coupledPartition m ψ legMiss).tot ∧
      PairTrunc.sumTrunc (coupledPartition m ψ legMiss) ≤
        PairTrunc.sumTrunc (coupledPartition m ψ optLeg) ∧
      PairTrunc.sumTrunc (coupledPartition m ψ optLeg) ≤
        PairTrunc.sumTrunc (coupledPartition m ψ legMiss) + missingMass ψ legMiss := by
  intro optLeg
  refine ⟨?_, ?_, ?_⟩
  · rw [coupledPartition_tot, coupledPartition_tot]
  · rw [coupledPartition_sumTrunc, coupledPartition_sumTrunc]
    apply Finset.sum_le_sum; intro ω _
    cases h : sumMiss Finset.univ (fun ℓ => legMiss ℓ ω) with
    | none =>
        cases sumMiss Finset.univ (fun ℓ => optLeg ℓ ω) with
        | none => exact le_refl 0
        | some d => dsimp only; split_ifs <;> [exact hW_nn ω; exact le_refl 0]
    | some d =>
        have hopt : sumMiss Finset.univ (fun ℓ => optLeg ℓ ω) = some d := by
          obtain ⟨hall, hsum⟩ := (sumMiss_eq_some_iff Finset.univ (fun ℓ => legMiss ℓ ω) d).mp h
          rw [sumMiss_eq_some_iff]
          refine ⟨fun ℓ _ => by simp [optLeg], ?_⟩
          simpa [optLeg] using hsum
        rw [hopt]
  · rw [coupledPartition_sumTrunc, coupledPartition_sumTrunc]
    unfold missingMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro ω _
    cases h : sumMiss Finset.univ (fun ℓ => legMiss ℓ ω) with
    | none =>
        simp only [↓reduceIte, zero_add]
        cases sumMiss Finset.univ (fun ℓ => optLeg ℓ ω) with
        | none => exact hW_nn ω
        | some d => dsimp only; split_ifs <;> [exact le_refl _; exact hW_nn ω]
    | some d =>
        have hopt : sumMiss Finset.univ (fun ℓ => optLeg ℓ ω) = some d := by
          obtain ⟨hall, hsum⟩ := (sumMiss_eq_some_iff Finset.univ (fun ℓ => legMiss ℓ ω) d).mp h
          rw [sumMiss_eq_some_iff]
          refine ⟨fun ℓ _ => by simp [optLeg], ?_⟩
          simpa [optLeg] using hsum
        rw [hopt]
        simp

/-! ## 4. Preservation under sum/product variable elimination with shared variables -/

/-- **General single-step sum-product elimination (`var_elim_step_preserves`):**
In `PairTrunc R m`, eliminating a variable block `E` while retaining shared separator
variables `S` preserves the exact pair-semiring partition (both `.tot` and every `.coeff k`)
whenever inactive factors depend only on `S` and active factors depend on `(E, S)`. -/
theorem var_elim_step_preserves {R E S F_inact F_act : Type*}
    [CommSemiring R] [Fintype E] [Fintype S] [Fintype F_inact] [Fintype F_act]
    (m : ℕ)
    (Φ_inact : F_inact → S → PairTrunc R m)
    (Φ_act : F_act → E → S → PairTrunc R m) :
    let msg : S → PairTrunc R m := fun s => ∑ e : E, ∏ f : F_act, Φ_act f e s
    (∑ s : S, ∑ e : E, (∏ g : F_inact, Φ_inact g s) * (∏ f : F_act, Φ_act f e s)) =
      ∑ s : S, (∏ g : F_inact, Φ_inact g s) * msg s := by
  intro msg
  apply Finset.sum_congr rfl; intro s _
  rw [← Finset.mul_sum]

/-- **Coupled shared-variable elimination preserves exact `m-MISS` and normalizer
(`coupled_shared_var_elim_exact`):**
Over joint assignment space `E × S` with shared separator variables `S`, partitioning
potential factors into `(F_inact, F_act)` (each appearing once) and distinct legs into
`(L_inact, L_act)` (each appearing once) and eliminating `E` via the pair-semiring message
`elimMsg s` reproduces `coupledPartition` over `E × S` identically (same `.tot`, same
`.coeff k`, same `sumTrunc`). -/
theorem coupled_shared_var_elim_exact {E S F_inact F_act L_inact L_act : Type*}
    [Fintype E] [Fintype S] [Fintype F_inact] [Fintype F_act] [Fintype L_inact] [Fintype L_act]
    (m : ℕ)
    (ψ_inact : F_inact → S → ℝ) (ψ_act : F_act → E → S → ℝ)
    (leg_inact : L_inact → S → Option ℕ) (leg_act : L_act → E → S → Option ℕ) :
    let ψ_all : F_inact ⊕ F_act → (E × S) → ℝ := fun f ω =>
      Sum.elim (fun g => ψ_inact g ω.2) (fun h => ψ_act h ω.1 ω.2) f
    let leg_all : L_inact ⊕ L_act → (E × S) → Option ℕ := fun ℓ ω =>
      Sum.elim (fun g => leg_inact g ω.2) (fun h => leg_act h ω.1 ω.2) ℓ
    let elimMsg : S → PairTrunc ℝ m := fun s =>
      ∑ e : E, (∏ f : F_act, scalar m (ψ_act f e s)) *
        (∏ ℓ : L_act, missIndicator (R := ℝ) m (leg_act ℓ e s))
    coupledPartition m ψ_all leg_all =
      ∑ s : S, ((∏ g : F_inact, scalar m (ψ_inact g s)) *
        (∏ ℓ : L_inact, missIndicator (R := ℝ) m (leg_inact ℓ s))) * elimMsg s := by
  intro ψ_all leg_all elimMsg
  unfold coupledPartition
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl; intro s _
  have hrow : ∀ e : E,
      (∏ f : F_inact ⊕ F_act, scalar m (ψ_all f (e, s))) *
        (∏ ℓ : L_inact ⊕ L_act, missIndicator (R := ℝ) m (leg_all ℓ (e, s))) =
      ((∏ g : F_inact, scalar m (ψ_inact g s)) *
        (∏ ℓ : L_inact, missIndicator (R := ℝ) m (leg_inact ℓ s))) *
      ((∏ f : F_act, scalar m (ψ_act f e s)) *
        (∏ ℓ : L_act, missIndicator (R := ℝ) m (leg_act ℓ e s))) := by
    intro e
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    dsimp only [ψ_all, leg_all, Sum.elim_inl, Sum.elim_inr]
    ring
  simp_rw [hrow]
  rw [← Finset.mul_sum]

/-- **Two-stage tree elimination across a shared middle variable `Y`
(`chain_shared_var_elim_exact`):**
On a 3-variable coupled chain `(X, Y, Z)` where clique `(X, Y)` and clique `(Y, Z)` share `Y`,
with one potential factor per clique (`ψXY`, `ψYZ`) and one leg per variable (`legX`, `legY`,
`legZ` — crucially attaching `legY` ONCE at the separator `Y`, NOT in both cliques), eliminating
`X` into `msgX(Y)` and `Z` into `msgZ(Y)` reproduces the full joint `PairTrunc ℝ m` sum
identically. -/
theorem chain_shared_var_elim_exact {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (m : ℕ)
    (ψXY : X → Y → ℝ) (ψYZ : Y → Z → ℝ)
    (legX : X → Option ℕ) (legY : Y → Option ℕ) (legZ : Z → Option ℕ) :
    let msgX : Y → PairTrunc ℝ m := fun y =>
      ∑ x : X, scalar m (ψXY x y) * missIndicator (R := ℝ) m (legX x)
    let msgZ : Y → PairTrunc ℝ m := fun y =>
      ∑ z : Z, scalar m (ψYZ y z) * missIndicator (R := ℝ) m (legZ z)
    (∑ x : X, ∑ y : Y, ∑ z : Z,
      scalar m (ψXY x y) * scalar m (ψYZ y z) *
        missIndicator (R := ℝ) m (legX x) *
        missIndicator (R := ℝ) m (legY y) *
        missIndicator (R := ℝ) m (legZ z)) =
      ∑ y : Y, missIndicator (R := ℝ) m (legY y) * msgX y * msgZ y := by
  intro msgX msgZ
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  have h1 : (∑ x : X, ∑ z : Z,
      scalar m (ψXY x y) * scalar m (ψYZ y z) *
        missIndicator (R := ℝ) m (legX x) *
        missIndicator (R := ℝ) m (legY y) *
        missIndicator (R := ℝ) m (legZ z)) =
      ∑ x : X,
        (missIndicator (R := ℝ) m (legY y) *
          (scalar m (ψXY x y) * missIndicator (R := ℝ) m (legX x))) * msgZ y := by
    apply Finset.sum_congr rfl; intro x _
    have hinner : ∀ z : Z,
        scalar m (ψXY x y) * scalar m (ψYZ y z) *
          missIndicator (R := ℝ) m (legX x) *
          missIndicator (R := ℝ) m (legY y) *
          missIndicator (R := ℝ) m (legZ z) =
        (missIndicator (R := ℝ) m (legY y) *
          (scalar m (ψXY x y) * missIndicator (R := ℝ) m (legX x))) *
        (scalar m (ψYZ y z) * missIndicator (R := ℝ) m (legZ z)) := by
      intro z; ring
    simp_rw [hinner]
    rw [← Finset.mul_sum]
  rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]

/-! ## 5. Concrete adverse & necessity controls -/

/-- **Control 1 (`missing_distinct_from_zero_miss_control`):**
Missing miss status (`none`) is strictly distinct from known zero misses (`some 0`):
on any positive weight `w > 0`, `embedWeight m w none` has `.tot = w` and `sumTrunc = 0`,
whereas `embedWeight m w (some 0)` has `.tot = w` and `sumTrunc = w`; multiplying a known hit
by a missing leg still yields `sumTrunc = 0` while retaining the full weight `w₁ * w₂` in
`.tot`. -/
theorem missing_distinct_from_zero_miss_control (m : ℕ) {w w₁ w₂ : ℝ} (hw : 0 < w) :
    embedWeight m w none ≠ embedWeight m w (some 0) ∧
      (embedWeight m w none).tot = w ∧
      PairTrunc.sumTrunc (embedWeight m w none) = 0 ∧
      (embedWeight m w (some 0)).tot = w ∧
      PairTrunc.sumTrunc (embedWeight m w (some 0)) = w ∧
      (embedWeight m w₁ (some 0) * embedWeight m w₂ none).tot = w₁ * w₂ ∧
      PairTrunc.sumTrunc (embedWeight m w₁ (some 0) * embedWeight m w₂ none) = 0 := by
  refine ⟨?_, rfl, embedWeight_sumTrunc_none w, rfl, ?_, ?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun x : PairTrunc ℝ m => x.coeff ⟨0, Nat.zero_lt_succ m⟩) heq
    simp [embedWeight] at h0
    linarith
  · rw [embedWeight_sumTrunc_some]; simp
  · rw [embedWeight_mul, addMiss_none_right, embedWeight_tot]
  · rw [embedWeight_mul, addMiss_none_right, embedWeight_sumTrunc_none]

/-- **Control 2 (`mass_above_m_remains_in_normalizer_control`):**
In a 3-state coupled `0-MISS` (`m = 0`) model with weights `(1, 1, 2)` and miss counts
`(0, 1, 2)`:
- `sumTrunc Z = 1`, `aboveMMass = 3`, `missingMass = 0`, and full normalizer `Z.tot = 4`;
- true `0-MISS` probability is `1 / 4`, whereas dropping `> m` mass from the normalizer
  yields `1 ≠ 1 / 4` (and dropping only the `2`-miss state yields `1 / 2 ≠ 1 / 4`). -/
theorem mass_above_m_remains_in_normalizer_control :
    let ψ : Fin 1 → Fin 3 → ℝ := fun _ ω =>
      match ω.val with | 0 => 1 | 1 => 1 | _ => 2
    let legMiss : Fin 1 → Fin 3 → Option ℕ := fun _ ω => some ω.val
    let Z := coupledPartition 0 ψ legMiss
    PairTrunc.sumTrunc Z = 1 ∧
      aboveMMass 0 ψ legMiss = 3 ∧
      missingMass ψ legMiss = 0 ∧
      Z.tot = 4 ∧
      PairTrunc.sumTrunc Z / Z.tot = (1 : ℝ) / 4 ∧
      PairTrunc.sumTrunc Z / (Z.tot - 2) ≠ PairTrunc.sumTrunc Z / Z.tot := by
  intro ψ legMiss Z
  have hsum : PairTrunc.sumTrunc Z = 1 := by
    rw [coupledPartition_sumTrunc]
    simp [ψ, legMiss, sumMiss]
  have habove : aboveMMass 0 ψ legMiss = 3 := by
    unfold aboveMMass
    simp [Fin.sum_univ_three, ψ, legMiss, sumMiss]
    norm_num
  have hmiss : missingMass ψ legMiss = 0 := by
    unfold missingMass
    simp [legMiss, sumMiss]
  have htot : Z.tot = 4 := by
    rw [coupledPartition_tot]
    simp [Fin.sum_univ_three, ψ]
    norm_num
  refine ⟨hsum, habove, hmiss, htot, ?_, ?_⟩
  · rw [hsum, htot]
  · rw [hsum, htot]; norm_num

/-- **Control 3 (`repeated_leg_adverse_control`):**
On a `1-MISS` (`m = 1`) 2-leg combo with deterministic assignment where leg `A` misses
(`some 1`) and leg `B` hits (`some 0`) with weight `1`:
- Single-attachment product (`scalar 1 * miss A * miss B`): `tot = 1`, `sumTrunc = 1`
  (exact `1-MISS` probability = `1`).
- Repeated-leg bug (attaching `miss A` twice across two overlapping cliques sharing `A`):
  `tot = 1`, `sumTrunc = 0` (bogus probability `0 ≠ 1` because `1 + 1 = 2 > 1` overflows
  truncation!). -/
theorem repeated_leg_adverse_control :
    let correct : PairTrunc ℝ 1 :=
      scalar 1 (1 : ℝ) * missIndicator 1 (some 1) * missIndicator 1 (some 0)
    let repeated : PairTrunc ℝ 1 :=
      scalar 1 (1 : ℝ) * missIndicator 1 (some 1) * missIndicator 1 (some 1) *
        missIndicator 1 (some 0)
    correct.tot = 1 ∧ PairTrunc.sumTrunc correct = 1 ∧
      repeated.tot = 1 ∧ PairTrunc.sumTrunc repeated = 0 ∧
      PairTrunc.sumTrunc repeated / repeated.tot ≠ PairTrunc.sumTrunc correct / correct.tot := by
  intro correct repeated
  have hc : correct = embedWeight 1 (1 : ℝ) (some 1) := by
    dsimp only [correct, scalar, missIndicator]
    rw [embedWeight_mul, embedWeight_mul]
    simp [addMiss]
  have hr : repeated = embedWeight 1 (1 : ℝ) (some 2) := by
    dsimp only [repeated, scalar, missIndicator]
    rw [embedWeight_mul, embedWeight_mul, embedWeight_mul]
    simp [addMiss]
  have hct : correct.tot = 1 := by rw [hc]; rfl
  have hcs : PairTrunc.sumTrunc correct = 1 := by
    rw [hc, embedWeight_sumTrunc_some]; simp
  have hrt : repeated.tot = 1 := by rw [hr]; rfl
  have hrs : PairTrunc.sumTrunc repeated = 0 := by
    rw [hr, embedWeight_sumTrunc_some]; simp
  refine ⟨hct, hcs, hrt, hrs, ?_⟩
  rw [hct, hcs, hrt, hrs]
  norm_num

/-- **Control 4 (`weight_per_incident_leg_adverse_control`):**
On a coupled 2-leg `0-MISS` (`m = 0`) model with two states `ω₀` (weight `1/4`, legs `(0, 0)`)
and `ω₁` (weight `3/4`, legs `(1, 0)`):
- Correct weight-once encoding gives `tot = 1`, `sumTrunc = 1/4`, exact probability **`1/4`**.
- Buggy per-incident-leg weighting (embedding the full joint weight `W(ω)` into *both* legs,
  squaring `W(ω)`) gives `tot = 10/16`, `sumTrunc = 1/16`, bogus probability **`1/10 ≠ 1/4`**. -/
theorem weight_per_incident_leg_adverse_control :
    let W : Fin 2 → ℝ := fun ω => if ω.val = 0 then (1 : ℝ) / 4 else (3 : ℝ) / 4
    let leg1 : Fin 2 → Option ℕ := fun ω => if ω.val = 0 then some 0 else some 1
    let leg2 : Fin 2 → Option ℕ := fun _ => some 0
    let zOnce : PairTrunc ℝ 0 :=
      ∑ ω : Fin 2, scalar 0 (W ω) * missIndicator 0 (leg1 ω) * missIndicator 0 (leg2 ω)
    let zPerLeg : PairTrunc ℝ 0 :=
      ∑ ω : Fin 2, embedWeight 0 (W ω) (leg1 ω) * embedWeight 0 (W ω) (leg2 ω)
    zOnce.tot = 1 ∧ PairTrunc.sumTrunc zOnce = (1 : ℝ) / 4 ∧
      PairTrunc.sumTrunc zOnce / zOnce.tot = (1 : ℝ) / 4 ∧
      zPerLeg.tot = (10 : ℝ) / 16 ∧ PairTrunc.sumTrunc zPerLeg = (1 : ℝ) / 16 ∧
      PairTrunc.sumTrunc zPerLeg / zPerLeg.tot = (1 : ℝ) / 10 ∧
      PairTrunc.sumTrunc zPerLeg / zPerLeg.tot ≠ PairTrunc.sumTrunc zOnce / zOnce.tot := by
  intro W leg1 leg2 zOnce zPerLeg
  have hOnce_eq : zOnce =
      embedWeight 0 ((1 : ℝ) / 4) (some 0) + embedWeight 0 ((3 : ℝ) / 4) (some 1) := by
    dsimp only [zOnce, scalar, missIndicator]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, W, leg1, leg2]
    rw [embedWeight_mul, embedWeight_mul, embedWeight_mul, embedWeight_mul]
    simp [addMiss]
  have hPerLeg_eq : zPerLeg =
      embedWeight 0 (((1 : ℝ) / 4) * ((1 : ℝ) / 4)) (some 0) +
      embedWeight 0 (((3 : ℝ) / 4) * ((3 : ℝ) / 4)) (some 1) := by
    dsimp only [zPerLeg]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, W, leg1, leg2]
    rw [embedWeight_mul, embedWeight_mul]
    simp [addMiss]
  have ho_t : zOnce.tot = 1 := by
    rw [hOnce_eq, PairTrunc.add_tot, embedWeight_tot, embedWeight_tot]; norm_num
  have ho_s : PairTrunc.sumTrunc zOnce = (1 : ℝ) / 4 := by
    rw [hOnce_eq]
    have hadd : PairTrunc.sumTrunc
        (embedWeight 0 ((1 : ℝ) / 4) (some 0) + embedWeight 0 ((3 : ℝ) / 4) (some 1)) =
        PairTrunc.sumTrunc (embedWeight 0 ((1 : ℝ) / 4) (some 0)) +
        PairTrunc.sumTrunc (embedWeight 0 ((3 : ℝ) / 4) (some 1)) := by
      unfold PairTrunc.sumTrunc; rw [← Finset.sum_add_distrib]; rfl
    rw [hadd, embedWeight_sumTrunc_some, embedWeight_sumTrunc_some]
    norm_num
  have hp_t : zPerLeg.tot = (10 : ℝ) / 16 := by
    rw [hPerLeg_eq, PairTrunc.add_tot, embedWeight_tot, embedWeight_tot]; norm_num
  have hp_s : PairTrunc.sumTrunc zPerLeg = (1 : ℝ) / 16 := by
    rw [hPerLeg_eq]
    have hadd : PairTrunc.sumTrunc
        (embedWeight 0 (((1 : ℝ) / 4) * ((1 : ℝ) / 4)) (some 0) +
          embedWeight 0 (((3 : ℝ) / 4) * ((3 : ℝ) / 4)) (some 1)) =
        PairTrunc.sumTrunc (embedWeight 0 (((1 : ℝ) / 4) * ((1 : ℝ) / 4)) (some 0)) +
        PairTrunc.sumTrunc (embedWeight 0 (((3 : ℝ) / 4) * ((3 : ℝ) / 4)) (some 1)) := by
      unfold PairTrunc.sumTrunc; rw [← Finset.sum_add_distrib]; rfl
    rw [hadd, embedWeight_sumTrunc_some, embedWeight_sumTrunc_some]
    norm_num
  refine ⟨ho_t, ho_s, ?_, hp_t, hp_s, ?_, ?_⟩
  · rw [ho_s, ho_t]; norm_num
  · rw [hp_s, hp_t]; norm_num
  · rw [ho_s, ho_t, hp_s, hp_t]; norm_num

/-! ## 6. High-treewidth TRW convex dual upper bound & variational lower bound -/

/-- Direct Jensen inequality for `Real.exp` over any finite convex combination, proved purely
from `Real.add_one_le_exp`. -/
theorem exp_convex_sum_le {T : Type*} [Fintype T] (ρ a : T → ℝ)
    (hρ_nn : ∀ t, 0 ≤ ρ t) (hρ_sum : (∑ t : T, ρ t) = 1) :
    Real.exp (∑ t : T, ρ t * a t) ≤ ∑ t : T, ρ t * Real.exp (a t) := by
  let μ : ℝ := ∑ t : T, ρ t * a t
  have hpoint : ∀ t : T, ρ t * (1 + (a t - μ)) ≤ ρ t * Real.exp (a t - μ) :=
    fun t => mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (a t - μ)]) (hρ_nn t)
  have hsum : (∑ t : T, ρ t * (1 + (a t - μ))) ≤ ∑ t : T, ρ t * Real.exp (a t - μ) :=
    Finset.sum_le_sum fun t _ => hpoint t
  have hlhs : (∑ t : T, ρ t * (1 + (a t - μ))) = 1 := by
    have hsplit : ∀ t : T, ρ t * (1 + (a t - μ)) = ρ t + ρ t * a t - ρ t * μ := by
      intro t; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hρ_sum]
    dsimp only [μ]
    ring
  have hrhs : (∑ t : T, ρ t * Real.exp (a t - μ)) =
      (∑ t : T, ρ t * Real.exp (a t)) / Real.exp μ := by
    have hterm : ∀ t : T, ρ t * Real.exp (a t - μ) = (ρ t * Real.exp (a t)) / Real.exp μ := by
      intro t; rw [Real.exp_sub]; ring
    simp_rw [hterm, ← Finset.sum_div]
  rw [hlhs, hrhs, le_div_iff₀ (Real.exp_pos μ), one_mul] at hsum
  exact hsum

/-- **Tree-Reweighted (TRW) convex dual upper bound on any subset log-partition
(`trw_log_partition_upper_bound`):**
For ANY nonempty finite event set `S ⊆ Ω` (specializing immediately to BOTH the full normalizer
`S = univ` and the coupled `≤ m`-miss event `S = {ω | totalMiss ω ≤ m}`), any convex mixture
`ρ : T → ℝ` (`ρ t ≥ 0`, `∑ t, ρ t = 1`), and any decomposition `E_tot ω = ∑ t, ρ t * E t ω`
into tractable low-treewidth subgraphs `t : T`:
  `log (∑ ω ∈ S, exp (E_tot ω)) ≤ ∑ t, ρ t * log (∑ ω ∈ S, exp (E t ω))`. -/
theorem trw_log_partition_upper_bound {Ω T : Type*} [Fintype T]
    (S : Finset Ω) (hS_ne : S.Nonempty)
    (ρ : T → ℝ) (hρ_nn : ∀ t, 0 ≤ ρ t) (hρ_sum : (∑ t : T, ρ t) = 1)
    (E : T → Ω → ℝ) (E_tot : Ω → ℝ)
    (hdecomp : ∀ ω ∈ S, E_tot ω = ∑ t : T, ρ t * E t ω) :
    Real.log (∑ ω ∈ S, Real.exp (E_tot ω)) ≤
      ∑ t : T, ρ t * Real.log (∑ ω ∈ S, Real.exp (E t ω)) := by
  let Z : T → ℝ := fun t => ∑ ω ∈ S, Real.exp (E t ω)
  have hZ_pos : ∀ t : T, 0 < Z t := fun t =>
    Finset.sum_pos (fun ω _ => Real.exp_pos (E t ω)) hS_ne
  let Z_tot : ℝ := ∑ ω ∈ S, Real.exp (E_tot ω)
  have hZtot_pos : 0 < Z_tot :=
    Finset.sum_pos (fun ω _ => Real.exp_pos (E_tot ω)) hS_ne
  let B : ℝ := ∑ t : T, ρ t * Real.log (Z t)
  have hpoint : ∀ ω ∈ S,
      Real.exp (E_tot ω - B) ≤ ∑ t : T, ρ t * (Real.exp (E t ω) / Z t) := by
    intro ω hω
    have hexp_eq : E_tot ω - B = ∑ t : T, ρ t * (E t ω - Real.log (Z t)) := by
      rw [hdecomp ω hω]
      dsimp only [B]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro t _; ring
    rw [hexp_eq]
    have hjen := exp_convex_sum_le ρ (fun t => E t ω - Real.log (Z t)) hρ_nn hρ_sum
    have hterm : ∀ t : T, Real.exp (E t ω - Real.log (Z t)) = Real.exp (E t ω) / Z t := by
      intro t
      rw [Real.exp_sub, Real.exp_log (hZ_pos t)]
    simp_rw [hterm] at hjen
    exact hjen
  have hsum_le : (∑ ω ∈ S, Real.exp (E_tot ω - B)) ≤ 1 := by
    calc
      ∑ ω ∈ S, Real.exp (E_tot ω - B)
          ≤ ∑ ω ∈ S, ∑ t : T, ρ t * (Real.exp (E t ω) / Z t) :=
            Finset.sum_le_sum fun ω hω => hpoint ω hω
      _ = ∑ t : T, ∑ ω ∈ S, ρ t * (Real.exp (E t ω) / Z t) := Finset.sum_comm
      _ = ∑ t : T, ρ t * (Z t / Z t) := by
            apply Finset.sum_congr rfl; intro t _
            rw [← Finset.mul_sum, ← Finset.sum_div]
      _ = ∑ t : T, ρ t := by
            apply Finset.sum_congr rfl; intro t _
            rw [div_self (ne_of_gt (hZ_pos t)), mul_one]
      _ = 1 := hρ_sum
  have hscaled : (∑ ω ∈ S, Real.exp (E_tot ω - B)) = Z_tot / Real.exp B := by
    have hterm : ∀ ω : Ω, Real.exp (E_tot ω - B) = Real.exp (E_tot ω) / Real.exp B :=
      fun ω => Real.exp_sub _ _
    simp_rw [hterm, ← Finset.sum_div]
    rfl
  rw [hscaled, div_le_one (Real.exp_pos B)] at hsum_le
  have hlog := Real.log_le_log hZtot_pos hsum_le
  rwa [Real.log_exp] at hlog

/-- **Gibbs / variational lower bound on any subset log-partition
(`variational_log_partition_lower_bound`):**
For ANY positive trial distribution `q` on `S` (`q ω > 0`, `∑ ω ∈ S, q ω = 1`):
  `∑ ω ∈ S, q ω * (E ω - log (q ω)) ≤ log (∑ ω ∈ S, exp (E ω))`. -/
theorem variational_log_partition_lower_bound {Ω : Type*}
    (S : Finset Ω) (hS_ne : S.Nonempty)
    (E q : Ω → ℝ)
    (hq_pos : ∀ ω ∈ S, 0 < q ω)
    (hq_sum : (∑ ω ∈ S, q ω) = 1) :
    (∑ ω ∈ S, q ω * (E ω - Real.log (q ω))) ≤ Real.log (∑ ω ∈ S, Real.exp (E ω)) := by
  let Z : ℝ := ∑ ω ∈ S, Real.exp (E ω)
  have hZ_pos : 0 < Z := Finset.sum_pos (fun ω _ => Real.exp_pos (E ω)) hS_ne
  have hpoint : ∀ ω ∈ S,
      q ω * (E ω - Real.log (q ω) - Real.log Z) ≤ Real.exp (E ω) / Z - q ω := by
    intro ω hω
    have hle := Real.add_one_le_exp (E ω - Real.log (q ω) - Real.log Z)
    have hexp : Real.exp (E ω - Real.log (q ω) - Real.log Z) =
        Real.exp (E ω) / (q ω * Z) := by
      rw [Real.exp_sub, Real.exp_sub, Real.exp_log (hq_pos ω hω), Real.exp_log hZ_pos, div_div]
    rw [hexp] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (hq_pos ω hω))
    have hq_ne : q ω ≠ 0 := ne_of_gt (hq_pos ω hω)
    have hZ_ne : Z ≠ 0 := ne_of_gt hZ_pos
    have hrhs : q ω * (Real.exp (E ω) / (q ω * Z)) = Real.exp (E ω) / Z := by
      field_simp [hq_ne, hZ_ne]
    rw [hrhs] at hmul
    linarith
  have hsum : (∑ ω ∈ S, q ω * (E ω - Real.log (q ω) - Real.log Z)) ≤
      ∑ ω ∈ S, (Real.exp (E ω) / Z - q ω) := Finset.sum_le_sum hpoint
  have hrhs0 : (∑ ω ∈ S, (Real.exp (E ω) / Z - q ω)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, div_self (ne_of_gt hZ_pos), hq_sum, sub_self]
  have hlhs : (∑ ω ∈ S, q ω * (E ω - Real.log (q ω) - Real.log Z)) =
      (∑ ω ∈ S, q ω * (E ω - Real.log (q ω))) - Real.log Z := by
    have hsplit : ∀ ω : Ω,
        q ω * (E ω - Real.log (q ω) - Real.log Z) =
          q ω * (E ω - Real.log (q ω)) - q ω * Real.log Z := fun ω => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul]
  rw [hlhs, hrhs0] at hsum
  linarith

/-- **Certified probability bracket from TRW upper and variational lower log-partition bounds
(`trw_variational_prob_bracket`):**
When high treewidth precludes exact variable elimination on the full graph, combining
tractable variational lower bounds `(L_num, L_den)` and tractable TRW upper bounds
`(U_num, U_den)` on `log (sumTrunc Z)` and `log Z_tot` certifies an exact probability interval
`[exp (L_num - U_den), exp (U_num - L_den)]` enclosing `sumTrunc Z / Z_tot`. -/
theorem trw_variational_prob_bracket {num den L_num U_num L_den U_den : ℝ}
    (hnum_pos : 0 < num) (hden_pos : 0 < den)
    (hL_num : L_num ≤ Real.log num) (hU_num : Real.log num ≤ U_num)
    (hL_den : L_den ≤ Real.log den) (hU_den : Real.log den ≤ U_den) :
    Real.exp (L_num - U_den) ≤ num / den ∧ num / den ≤ Real.exp (U_num - L_den) := by
  have hratio : num / den = Real.exp (Real.log num - Real.log den) := by
    rw [Real.exp_sub, Real.exp_log hnum_pos, Real.exp_log hden_pos]
  rw [hratio]
  constructor
  · exact Real.exp_le_exp.mpr (by linarith)
  · exact Real.exp_le_exp.mpr (by linarith)

/-- **TRW upper bounds applied directly to `coupledPartition` normalizer and `sumTrunc`
(`trw_coupled_partition_upper_bounds`):**
For any finite coupled log-linear model `E_tot ω = ∑ t, ρ t * E t ω` over tractable subgraphs
`t : T` (`ρ t ≥ 0`, `∑ t, ρ t = 1`), the TRW mixture bounds BOTH `log Z_tot.tot` (untruncated
normalizer) AND `log (sumTrunc Z_tot)` (known `≤ m`-miss unnormalized mass) from above using
each subgraph's exact `PairTrunc ℝ m` partition `Z_tree t`. -/
theorem trw_coupled_partition_upper_bounds {Ω L T : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype L] [Fintype T]
    (m : ℕ) (legMiss : L → Ω → Option ℕ)
    (ρ : T → ℝ) (hρ_nn : ∀ t, 0 ≤ ρ t) (hρ_sum : (∑ t : T, ρ t) = 1)
    (E : T → Ω → ℝ) (E_tot : Ω → ℝ)
    (hdecomp : ∀ ω : Ω, E_tot ω = ∑ t : T, ρ t * E t ω)
    (hHit : ∃ ω : Ω, ∃ d ≤ m, sumMiss Finset.univ (fun ℓ => legMiss ℓ ω) = some d) :
    let Z_tot := coupledPartition m (fun (_ : Fin 1) ω => Real.exp (E_tot ω)) legMiss
    let Z_tree : T → PairTrunc ℝ m :=
      fun t => coupledPartition m (fun (_ : Fin 1) ω => Real.exp (E t ω)) legMiss
    Real.log Z_tot.tot ≤ ∑ t : T, ρ t * Real.log (Z_tree t).tot ∧
      Real.log (PairTrunc.sumTrunc Z_tot) ≤
        ∑ t : T, ρ t * Real.log (PairTrunc.sumTrunc (Z_tree t)) := by
  classical
  intro Z_tot Z_tree
  obtain ⟨ω₀, d₀, hd₀_le, hω₀⟩ := hHit
  have huniv_ne : (Finset.univ : Finset Ω).Nonempty := ⟨ω₀, Finset.mem_univ ω₀⟩
  let S_le : Finset Ω :=
    Finset.univ.filter (fun ω => ∃ d ≤ m, sumMiss Finset.univ (fun ℓ => legMiss ℓ ω) = some d)
  have hSle_ne : S_le.Nonempty :=
    ⟨ω₀, Finset.mem_filter.mpr ⟨Finset.mem_univ ω₀, d₀, hd₀_le, hω₀⟩⟩
  have htot_eq : ∀ f : Ω → ℝ,
      (coupledPartition m (fun (_ : Fin 1) ω => Real.exp (f ω)) legMiss).tot =
        ∑ ω ∈ (Finset.univ : Finset Ω), Real.exp (f ω) := by
    intro f
    rw [coupledPartition_tot]
    simp
  have htrunc_eq : ∀ f : Ω → ℝ,
      PairTrunc.sumTrunc (coupledPartition m (fun (_ : Fin 1) ω => Real.exp (f ω)) legMiss) =
        ∑ ω ∈ S_le, Real.exp (f ω) := by
    intro f
    rw [coupledPartition_sumTrunc, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro ω _
    cases h : sumMiss Finset.univ (fun ℓ => legMiss ℓ ω) with
    | none => simp
    | some d =>
        by_cases hdm : d ≤ m
        · simp [hdm]
        · simp [hdm]
  constructor
  · dsimp only [Z_tot, Z_tree]
    simp_rw [htot_eq]
    exact trw_log_partition_upper_bound Finset.univ huniv_ne ρ hρ_nn hρ_sum E E_tot
      (fun ω _ => hdecomp ω)
  · dsimp only [Z_tot, Z_tree]
    simp_rw [htrunc_eq]
    exact trw_log_partition_upper_bound S_le hSle_ne ρ hρ_nn hρ_sum E E_tot
      (fun ω _ => hdecomp ω)

end SemArb.World.PairSemiring
