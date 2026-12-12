import SemArb.World.ContinuationReserve
import SemArb.World.LiquidityRepresentation

/-!
# Fixed-width outward-rounded barrier envelopes for execution admission

This module connects fixed-width, checked integer-scaled arithmetic to exact rational
continuation reserves (`SemArb.World.ContinuationReserve`) and shared executable resource
capacity (`SemArb.World.LiquidityRepresentation`).

Three layers compose without widening the trusted arithmetic surface:

1. **Symmetric checked `ℤ`-scaled outward enclosures.** Every representable value satisfies
   `InRange limit z` (`|z| ≤ limit`), excluding asymmetric two's-complement `MIN` so negation
   is exact. Division by a positive natural denominator `d` uses unsigned quotient plus a
   remainder-nonzero increment (avoiding both `n + d - 1` overflow and signed-remainder
   truncation conventions) and proves *both* sides of the rounding inequalities, pinning the
   exact floor and ceiling rather than allowing vacuous wide intervals. Every checked operation
   validates `0 < scale`, input representability, every intermediate temporary against its
   declared width (`wideLimit`), and output representability, returning `none` on any overflow
   so overflow can never certify admission.

2. **Joint barrier admission and atomic finite chains.** A compiled `PoolBarrier` compares a
   conservative lower bound on free headroom above `max(existingReserve, postCancelFloor)`
   against a conservative nonnegative upper bound on added worst-case reserve. Applying
   `cashPath_funded` and `cashPath_maintenance_funded` establishes solvency and maintenance
   coverage across every reachable prefix on the joint post-act transition relation, without
   allowing a negative incremental debit to fabricate headroom from an unconfirmed release.
   A finite chain of checked decrements over one pre-state preserves joint pool solvency (via
   a proved joint-interleaving reserve lemma) and shared-resource `WithinCapacity`, with no
   partial consumption on refusal. A two-actor stale-snapshot counterexample proves atomic
   consumption is load-bearing; binding to actual wire order payloads remains a Rust obligation.

3. **Uncertain cancellation and delayed postings.** A general prefix-inclusion theorem proves
   a cancel request cannot reduce required reserves (even when the request itself may increase
   risk via fees or lost offsets). A concrete four-phase lifecycle control illustrates exact
   reserve retention on zero-cost cancel request, insolvency from premature release, delayed
   postings arriving *after* cancel confirmation (reusing `fixed_lot_delayed_step`,
   `cumulative_cap_shrink_step`, and `release_funded`), and safe integer-floored release of
   nonnegative slack above remaining pending obligations.
-/

set_option autoImplicit false

namespace SemArb.World.BarrierEnvelope

open scoped BigOperators
open SemArb.World.ContinuationReserve
open SemArb.World.LiquidityRepresentation

/-! ## 1. Symmetric representability and exact two-sided outward division -/

/-- Symmetric signed representability: sign plus unsigned magnitude bounded by `limit`.
Excludes asymmetric two's-complement `MIN` so negation is exact and closed. -/
def InRange (limit : ℕ) (z : ℤ) : Prop :=
  -(limit : ℤ) ≤ z ∧ z ≤ (limit : ℤ)

instance (limit : ℕ) (z : ℤ) : Decidable (InRange limit z) :=
  inferInstanceAs (Decidable (-(limit : ℤ) ≤ z ∧ z ≤ (limit : ℤ)))

theorem inRange_iff_natAbs (limit : ℕ) (z : ℤ) :
    InRange limit z ↔ z.natAbs ≤ limit := by
  unfold InRange
  omega

theorem inRange_neg {limit : ℕ} {z : ℤ} (h : InRange limit z) :
    InRange limit (-z) := by
  unfold InRange at h ⊢
  omega

theorem inRange_mono {l₁ l₂ : ℕ} {z : ℤ} (hl : l₁ ≤ l₂) (h : InRange l₁ z) :
    InRange l₂ z := by
  unfold InRange at h ⊢
  omega

/-- Checked representability guard: returns `none` on overflow. -/
def checkInt (limit : ℕ) (z : ℤ) : Option ℤ :=
  if InRange limit z then some z else none

theorem checkInt_eq_some_iff (limit : ℕ) (z y : ℤ) :
    checkInt limit z = some y ↔ y = z ∧ InRange limit z := by
  unfold checkInt
  split_ifs with h
  · constructor
    · intro heq; injection heq with heq; exact ⟨heq.symm, h⟩
    · rintro ⟨rfl, _⟩; rfl
  · constructor
    · intro heq; cases heq
    · rintro ⟨_, hz⟩; exact False.elim (h hz)

theorem checkInt_none_of_not_inRange {limit : ℕ} {z : ℤ} (h : ¬ InRange limit z) :
    checkInt limit z = none := by
  unfold checkInt
  simp [h]

/-- Unsigned floor quotient. -/
def natDivFloor (m d : ℕ) : ℕ :=
  m / d

/-- Unsigned ceiling quotient via quotient plus unsigned remainder-nonzero increment.
Avoids `m + d - 1` addition overflow. -/
def natDivCeil (m d : ℕ) : ℕ :=
  m / d + if m % d = 0 then 0 else 1

theorem natDivFloor_bounds (m : ℕ) {d : ℕ} (hd : 0 < d) :
    natDivFloor m d * d ≤ m ∧ m < (natDivFloor m d + 1) * d := by
  unfold natDivFloor
  have hdiv : m / d * d + m % d = m := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod m d
  have hmod : m % d < d := Nat.mod_lt m hd
  constructor
  · omega
  · rw [Nat.add_mul, Nat.one_mul]
    omega

theorem natDivCeil_bounds (m : ℕ) {d : ℕ} (hd : 0 < d) :
    ((natDivCeil m d : ℤ) - 1) * (d : ℤ) < (m : ℤ) ∧
      (m : ℤ) ≤ (natDivCeil m d : ℤ) * (d : ℤ) := by
  unfold natDivCeil
  have hdivN : m / d * d + m % d = m := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod m d
  have hdiv : (m / d : ℕ) * (d : ℤ) + (m % d : ℕ) = (m : ℤ) := by
    exact_mod_cast hdivN
  have hmod_lt : (m % d : ℕ) < (d : ℤ) := by exact_mod_cast Nat.mod_lt m hd
  have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  split_ifs with hr
  · have hrz : ((m % d : ℕ) : ℤ) = 0 := by exact_mod_cast hr
    rw [Nat.add_zero]
    constructor <;> nlinarith
  · have hr_pos : (0 : ℤ) < ((m % d : ℕ) : ℤ) := by
      exact_mod_cast Nat.pos_of_ne_zero hr
    rw [Nat.cast_add, Nat.cast_one]
    constructor <;> nlinarith

/-- Signed exact floor division by a positive natural denominator, defined strictly from
sign plus unsigned division/remainder (zero dependence on signed remainder truncation). -/
def floorDivPos (n : ℤ) (d : ℕ) : ℤ :=
  if 0 ≤ n then (natDivFloor n.natAbs d : ℤ) else -(natDivCeil n.natAbs d : ℤ)

/-- Signed exact ceiling division by a positive natural denominator, defined strictly from
sign plus unsigned division/remainder. -/
def ceilDivPos (n : ℤ) (d : ℕ) : ℤ :=
  if 0 ≤ n then (natDivCeil n.natAbs d : ℤ) else -(natDivFloor n.natAbs d : ℤ)

/-- Both sides of the floor inequality hold, uniquely pinning `floorDivPos`. -/
theorem floorDivPos_tight (n : ℤ) {d : ℕ} (hd : 0 < d) :
    floorDivPos n d * (d : ℤ) ≤ n ∧ n < (floorDivPos n d + 1) * (d : ℤ) := by
  unfold floorDivPos
  split_ifs with hn
  · have habs : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn
    obtain ⟨h1, h2⟩ := natDivFloor_bounds n.natAbs hd
    have h1' : (natDivFloor n.natAbs d : ℤ) * (d : ℤ) ≤ (n.natAbs : ℤ) := by exact_mod_cast h1
    have h2' : (n.natAbs : ℤ) < ((natDivFloor n.natAbs d : ℤ) + 1) * (d : ℤ) := by
      exact_mod_cast h2
    rw [habs] at h1' h2'
    exact ⟨h1', h2'⟩
  · have hneg : n < 0 := lt_of_not_ge hn
    have habs : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
    obtain ⟨h1, h2⟩ := natDivCeil_bounds n.natAbs hd
    rw [habs] at h1 h2
    constructor <;> linarith

/-- Both sides of the ceiling inequality hold, uniquely pinning `ceilDivPos`. -/
theorem ceilDivPos_tight (n : ℤ) {d : ℕ} (hd : 0 < d) :
    (ceilDivPos n d - 1) * (d : ℤ) < n ∧ n ≤ ceilDivPos n d * (d : ℤ) := by
  unfold ceilDivPos
  split_ifs with hn
  · have habs : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn
    obtain ⟨h1, h2⟩ := natDivCeil_bounds n.natAbs hd
    rw [habs] at h1 h2
    exact ⟨h1, h2⟩
  · have hneg : n < 0 := lt_of_not_ge hn
    have habs : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
    obtain ⟨h1, h2⟩ := natDivFloor_bounds n.natAbs hd
    have h1' : (natDivFloor n.natAbs d : ℤ) * (d : ℤ) ≤ (n.natAbs : ℤ) := by exact_mod_cast h1
    have h2' : (n.natAbs : ℤ) < ((natDivFloor n.natAbs d : ℤ) + 1) * (d : ℤ) := by
      exact_mod_cast h2
    rw [habs] at h1' h2'
    constructor <;> linarith

theorem floorDivPos_unique {n q : ℤ} {d : ℕ} (hd : 0 < d)
    (h1 : q * (d : ℤ) ≤ n) (h2 : n < (q + 1) * (d : ℤ)) :
    q = floorDivPos n d := by
  obtain ⟨hf1, hf2⟩ := floorDivPos_tight n hd
  have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hq1 : q < floorDivPos n d + 1 :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 hf2) (le_of_lt hd_pos)
  have hq2 : floorDivPos n d < q + 1 :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt hf1 h2) (le_of_lt hd_pos)
  omega

theorem ceilDivPos_unique {n q : ℤ} {d : ℕ} (hd : 0 < d)
    (h1 : (q - 1) * (d : ℤ) < n) (h2 : n ≤ q * (d : ℤ)) :
    q = ceilDivPos n d := by
  obtain ⟨hc1, hc2⟩ := ceilDivPos_tight n hd
  have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hq1 : q - 1 < ceilDivPos n d :=
    lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 hc2) (le_of_lt hd_pos)
  have hq2 : ceilDivPos n d - 1 < q :=
    lt_of_mul_lt_mul_right (lt_of_lt_of_le hc1 h2) (le_of_lt hd_pos)
  omega

theorem floorDivPos_le_ceilDivPos (n : ℤ) {d : ℕ} (hd : 0 < d) :
    floorDivPos n d ≤ ceilDivPos n d := by
  obtain ⟨hf1, _⟩ := floorDivPos_tight n hd
  obtain ⟨_, hc2⟩ := ceilDivPos_tight n hd
  have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  exact le_of_mul_le_mul_right (le_trans hf1 hc2) hd_pos

theorem floorDivPos_mono {n₁ n₂ : ℤ} {d : ℕ} (hd : 0 < d) (h : n₁ ≤ n₂) :
    floorDivPos n₁ d ≤ floorDivPos n₂ d := by
  obtain ⟨hf1, _⟩ := floorDivPos_tight n₁ hd
  obtain ⟨_, hf2⟩ := floorDivPos_tight n₂ hd
  have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have : floorDivPos n₁ d < floorDivPos n₂ d + 1 :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt (le_trans hf1 h) hf2) (le_of_lt hd_pos)
  omega

theorem ceilDivPos_mono {n₁ n₂ : ℤ} {d : ℕ} (hd : 0 < d) (h : n₁ ≤ n₂) :
    ceilDivPos n₁ d ≤ ceilDivPos n₂ d := by
  obtain ⟨hc1, _⟩ := ceilDivPos_tight n₁ hd
  obtain ⟨_, hc2⟩ := ceilDivPos_tight n₂ hd
  have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have : ceilDivPos n₁ d - 1 < ceilDivPos n₂ d :=
    lt_of_mul_lt_mul_right (lt_of_lt_of_le (lt_of_lt_of_le hc1 h) hc2) (le_of_lt hd_pos)
  omega

theorem floorDivPos_rat_le (n : ℤ) {d : ℕ} (hd : 0 < d) :
    (floorDivPos n d : ℚ) ≤ (n : ℚ) / (d : ℚ) := by
  have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  rw [le_div_iff₀ hdq]
  exact_mod_cast (floorDivPos_tight n hd).1

theorem rat_le_ceilDivPos (n : ℤ) {d : ℕ} (hd : 0 < d) :
    (n : ℚ) / (d : ℚ) ≤ (ceilDivPos n d : ℚ) := by
  have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdq]
  exact_mod_cast (ceilDivPos_tight n hd).2

/-! ## 2. Checked `ℤ`-scaled outward rational intervals (`ScaledBox`) -/

/-- An integer-scaled closed rational interval `[lo / scale, hi / scale]`. -/
structure ScaledBox (scale : ℕ) where
  lo : ℤ
  hi : ℤ
  le : lo ≤ hi
  deriving DecidableEq

def ScaledBox.loQ {s : ℕ} (b : ScaledBox s) : ℚ :=
  (b.lo : ℚ) / (s : ℚ)

def ScaledBox.hiQ {s : ℕ} (b : ScaledBox s) : ℚ :=
  (b.hi : ℚ) / (s : ℚ)

/-- Rational containment inside `[b.lo / s, b.hi / s]` with positive scale. -/
def ScaledBox.Contains {s : ℕ} (b : ScaledBox s) (x : ℚ) : Prop :=
  0 < s ∧ b.loQ ≤ x ∧ x ≤ b.hiQ

/-- Both endpoints of a box satisfy symmetric representability. -/
def BoxInRange (limit : ℕ) {s : ℕ} (b : ScaledBox s) : Prop :=
  InRange limit b.lo ∧ InRange limit b.hi

instance (limit : ℕ) {s : ℕ} (b : ScaledBox s) : Decidable (BoxInRange limit b) :=
  inferInstanceAs (Decidable (InRange limit b.lo ∧ InRange limit b.hi))

/-- Helper: build a representable box when `0 < s`, `s ≤ limit`, both endpoints fit `limit`,
and `lo ≤ hi`. -/
def mkCheckedBox (limit s : ℕ) (lo hi : ℤ) : Option (ScaledBox s) :=
  if h : 0 < s ∧ s ≤ limit ∧ InRange limit lo ∧ InRange limit hi ∧ lo ≤ hi then
    some ⟨lo, hi, h.2.2.2.2⟩
  else
    none

theorem mkCheckedBox_eq_some_iff (limit s : ℕ) (lo hi : ℤ) (c : ScaledBox s) :
    mkCheckedBox limit s lo hi = some c ↔
      0 < s ∧ s ≤ limit ∧ InRange limit lo ∧ InRange limit hi ∧
        ∃ hle : lo ≤ hi, c = ⟨lo, hi, hle⟩ := by
  unfold mkCheckedBox
  split_ifs with h
  · constructor
    · intro heq; injection heq with heq
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, heq.symm⟩
    · rintro ⟨_, _, _, _, _, rfl⟩; rfl
  · constructor
    · intro heq; cases heq
    · rintro ⟨h1, h2, h3, h4, h5, _⟩; exact False.elim (h ⟨h1, h2, h3, h4, h5⟩)

/-- Checked exact integer-scaled constant `[z / s, z / s]`. -/
def checkedConst (limit s : ℕ) (z : ℤ) : Option (ScaledBox s) :=
  mkCheckedBox limit s z z

/-- Checked negation of a scaled box. -/
def checkedNeg (limit : ℕ) {s : ℕ} (a : ScaledBox s) : Option (ScaledBox s) :=
  if 0 < s ∧ s ≤ limit ∧ BoxInRange limit a then
    mkCheckedBox limit s (-a.hi) (-a.lo)
  else
    none

/-- Checked addition of two scaled boxes; validates scale, inputs, and sums against `limit`. -/
def checkedAdd (limit : ℕ) {s : ℕ} (a b : ScaledBox s) : Option (ScaledBox s) :=
  if 0 < s ∧ s ≤ limit ∧ BoxInRange limit a ∧ BoxInRange limit b then
    mkCheckedBox limit s (a.lo + b.lo) (a.hi + b.hi)
  else
    none

/-- Checked subtraction of two scaled boxes; validates scale, inputs, and differences. -/
def checkedSub (limit : ℕ) {s : ℕ} (a b : ScaledBox s) : Option (ScaledBox s) :=
  if 0 < s ∧ s ≤ limit ∧ BoxInRange limit a ∧ BoxInRange limit b then
    mkCheckedBox limit s (a.lo - b.hi) (a.hi - b.lo)
  else
    none

/-- Checked outward multiplication of two scaled boxes.
Every raw corner product `a_end * b_end` must fit `wideLimit`; scale, inputs, and rescaled
outputs must fit `limit`. -/
def checkedMul (limit wideLimit : ℕ) {s : ℕ} (a b : ScaledBox s) : Option (ScaledBox s) :=
  if 0 < s ∧ s ≤ limit ∧ BoxInRange limit a ∧ BoxInRange limit b then
    let p1 := a.lo * b.lo
    let p2 := a.lo * b.hi
    let p3 := a.hi * b.lo
    let p4 := a.hi * b.hi
    if InRange wideLimit p1 ∧ InRange wideLimit p2 ∧ InRange wideLimit p3 ∧ InRange wideLimit p4 then
      let pMin := min (min p1 p2) (min p3 p4)
      let pMax := max (max p1 p2) (max p3 p4)
      mkCheckedBox limit s (floorDivPos pMin s) (ceilDivPos pMax s)
    else
      none
  else
    none

/-- Checked outward division of two scaled boxes.
Rejects any zero-straddling divisor (`b.lo ≤ 0 ≤ b.hi`). Normalizes negative divisors by
negating both operands (exact under symmetric `InRange`). Every scaled numerator temporary
`n_end * scale` must fit `wideLimit`; scale, inputs, and outputs must fit `limit`. -/
def checkedDiv (limit wideLimit : ℕ) {s : ℕ} (a b : ScaledBox s) : Option (ScaledBox s) :=
  if 0 < s ∧ s ≤ limit ∧ BoxInRange limit a ∧ BoxInRange limit b then
    if 0 < b.lo then
      let nLo := a.lo * (s : ℤ)
      let nHi := a.hi * (s : ℤ)
      if InRange wideLimit nLo ∧ InRange wideLimit nHi then
        let dLo := b.lo.natAbs
        let dHi := b.hi.natAbs
        let qLo := min (floorDivPos nLo dLo) (floorDivPos nLo dHi)
        let qHi := max (ceilDivPos nHi dLo) (ceilDivPos nHi dHi)
        mkCheckedBox limit s qLo qHi
      else
        none
    else if b.hi < 0 then
      let nLo := (-a.hi) * (s : ℤ)
      let nHi := (-a.lo) * (s : ℤ)
      if InRange wideLimit nLo ∧ InRange wideLimit nHi then
        let dLo := (-b.hi).natAbs
        let dHi := (-b.lo).natAbs
        let qLo := min (floorDivPos nLo dLo) (floorDivPos nLo dHi)
        let qHi := max (ceilDivPos nHi dLo) (ceilDivPos nHi dHi)
        mkCheckedBox limit s qLo qHi
      else
        none
    else
      none
  else
    none

theorem checkedNeg_sound {limit s : ℕ} {a c : ScaledBox s} {x : ℚ}
    (hres : checkedNeg limit a = some c) (hx : a.Contains x) :
    0 < s ∧ s ≤ limit ∧ BoxInRange limit a ∧ BoxInRange limit c ∧ c.Contains (-x) := by
  unfold checkedNeg at hres
  split_ifs at hres with hpre
  · rw [mkCheckedBox_eq_some_iff] at hres
    rcases hres with ⟨hs, hsl, hlo, hhi, _, rfl⟩
    unfold ScaledBox.Contains ScaledBox.loQ ScaledBox.hiQ at hx ⊢
    refine ⟨hs, hsl, hpre.2.2, ⟨hlo, hhi⟩, hs, ?_, ?_⟩
    · push_cast
      rw [neg_div]
      linarith [hx.2.2]
    · push_cast
      rw [neg_div]
      linarith [hx.2.1]

theorem checkedAdd_sound {limit s : ℕ} {a b c : ScaledBox s} {x y : ℚ}
    (hres : checkedAdd limit a b = some c) (hx : a.Contains x) (hy : b.Contains y) :
    0 < s ∧ s ≤ limit ∧ BoxInRange limit a ∧ BoxInRange limit b ∧
      BoxInRange limit c ∧ c.Contains (x + y) := by
  unfold checkedAdd at hres
  split_ifs at hres with hpre
  · rw [mkCheckedBox_eq_some_iff] at hres
    rcases hres with ⟨hs, hsl, hlo, hhi, _, rfl⟩
    unfold ScaledBox.Contains ScaledBox.loQ ScaledBox.hiQ at hx hy ⊢
    refine ⟨hs, hsl, hpre.2.2.1, hpre.2.2.2, ⟨hlo, hhi⟩, hs, ?_, ?_⟩
    · push_cast
      rw [add_div]
      linarith [hx.2.1, hy.2.1]
    · push_cast
      rw [add_div]
      linarith [hx.2.2, hy.2.2]

theorem checkedSub_sound {limit s : ℕ} {a b c : ScaledBox s} {x y : ℚ}
    (hres : checkedSub limit a b = some c) (hx : a.Contains x) (hy : b.Contains y) :
    0 < s ∧ s ≤ limit ∧ BoxInRange limit a ∧ BoxInRange limit b ∧
      BoxInRange limit c ∧ c.Contains (x - y) := by
  unfold checkedSub at hres
  split_ifs at hres with hpre
  · rw [mkCheckedBox_eq_some_iff] at hres
    rcases hres with ⟨hs, hsl, hlo, hhi, _, rfl⟩
    unfold ScaledBox.Contains ScaledBox.loQ ScaledBox.hiQ at hx hy ⊢
    refine ⟨hs, hsl, hpre.2.2.1, hpre.2.2.2, ⟨hlo, hhi⟩, hs, ?_, ?_⟩
    · push_cast
      rw [sub_div]
      linarith [hx.2.1, hy.2.2]
    · push_cast
      rw [sub_div]
      linarith [hx.2.2, hy.2.1]

/-- Bilinear product bounds on a closed rectangle `[u₁, u₂] × [v₁, v₂]`. -/
private theorem mul_in_corners {u₁ u₂ v₁ v₂ x y : ℚ}
    (hx1 : u₁ ≤ x) (hx2 : x ≤ u₂) (hy1 : v₁ ≤ y) (hy2 : y ≤ v₂) :
    min (min (u₁ * v₁) (u₁ * v₂)) (min (u₂ * v₁) (u₂ * v₂)) ≤ x * y ∧
      x * y ≤ max (max (u₁ * v₁) (u₁ * v₂)) (max (u₂ * v₁) (u₂ * v₂)) := by
  have hx_lo : min (u₁ * y) (u₂ * y) ≤ x * y := by
    by_cases hy : 0 ≤ y
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx1 hy)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hy))
  have hx_hi : x * y ≤ max (u₁ * y) (u₂ * y) := by
    by_cases hy : 0 ≤ y
    · exact le_trans (mul_le_mul_of_nonneg_right hx2 hy) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hy)) (le_max_left _ _)
  have hu1_lo : min (u₁ * v₁) (u₁ * v₂) ≤ u₁ * y := by
    by_cases hu : 0 ≤ u₁
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy1 hu)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy2 (le_of_not_ge hu))
  have hu2_lo : min (u₂ * v₁) (u₂ * v₂) ≤ u₂ * y := by
    by_cases hu : 0 ≤ u₂
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy1 hu)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy2 (le_of_not_ge hu))
  have hu1_hi : u₁ * y ≤ max (u₁ * v₁) (u₁ * v₂) := by
    by_cases hu : 0 ≤ u₁
    · exact le_trans (mul_le_mul_of_nonneg_left hy2 hu) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge hu)) (le_max_left _ _)
  have hu2_hi : u₂ * y ≤ max (u₂ * v₁) (u₂ * v₂) := by
    by_cases hu : 0 ≤ u₂
    · exact le_trans (mul_le_mul_of_nonneg_left hy2 hu) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge hu)) (le_max_left _ _)
  constructor
  · exact le_trans (min_le_min hu1_lo hu2_lo) hx_lo
  · exact le_trans hx_hi (max_le_max hu1_hi hu2_hi)

theorem checkedMul_sound {limit wideLimit s : ℕ} {a b c : ScaledBox s} {x y : ℚ}
    (hres : checkedMul limit wideLimit a b = some c) (hx : a.Contains x) (hy : b.Contains y) :
    0 < s ∧ s ≤ limit ∧ BoxInRange limit a ∧ BoxInRange limit b ∧
      BoxInRange limit c ∧
      InRange wideLimit (a.lo * b.lo) ∧ InRange wideLimit (a.lo * b.hi) ∧
      InRange wideLimit (a.hi * b.lo) ∧ InRange wideLimit (a.hi * b.hi) ∧
      c.Contains (x * y) := by
  unfold checkedMul at hres
  dsimp only at hres
  split_ifs at hres with hpre hwide
  · rw [mkCheckedBox_eq_some_iff] at hres
    rcases hres with ⟨hs, hsl, hlo, hhi, _, rfl⟩
    refine ⟨hs, hsl, hpre.2.2.1, hpre.2.2.2, ⟨hlo, hhi⟩,
      hwide.1, hwide.2.1, hwide.2.2.1, hwide.2.2.2, hs, ?_, ?_⟩
    · have hsq : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hs
      have hxs1 : (a.lo : ℚ) ≤ x * (s : ℚ) := (div_le_iff₀ hsq).mp hx.2.1
      have hxs2 : x * (s : ℚ) ≤ (a.hi : ℚ) := (le_div_iff₀ hsq).mp hx.2.2
      have hys1 : (b.lo : ℚ) ≤ y * (s : ℚ) := (div_le_iff₀ hsq).mp hy.2.1
      have hys2 : y * (s : ℚ) ≤ (b.hi : ℚ) := (le_div_iff₀ hsq).mp hy.2.2
      have hcor := (mul_in_corners hxs1 hxs2 hys1 hys2).1
      have hfl := floorDivPos_rat_le
        (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))) hs
      unfold ScaledBox.loQ
      rw [div_le_iff₀ hsq]
      have hprod : ((min (min (a.lo * b.lo) (a.lo * b.hi))
          (min (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℚ) / (s : ℚ) ≤ x * y * (s : ℚ) := by
        rw [div_le_iff₀ hsq]
        have hcast : ((min (min (a.lo * b.lo) (a.lo * b.hi))
            (min (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℚ) =
            min (min ((a.lo : ℚ) * b.lo) ((a.lo : ℚ) * b.hi))
                (min ((a.hi : ℚ) * b.lo) ((a.hi : ℚ) * b.hi)) := by
          push_cast; rfl
        rw [hcast]
        calc
          _ ≤ (x * (s : ℚ)) * (y * (s : ℚ)) := hcor
          _ = x * y * (s : ℚ) * (s : ℚ) := by ring
      exact le_trans hfl hprod
    · have hsq : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hs
      have hxs1 : (a.lo : ℚ) ≤ x * (s : ℚ) := (div_le_iff₀ hsq).mp hx.2.1
      have hxs2 : x * (s : ℚ) ≤ (a.hi : ℚ) := (le_div_iff₀ hsq).mp hx.2.2
      have hys1 : (b.lo : ℚ) ≤ y * (s : ℚ) := (div_le_iff₀ hsq).mp hy.2.1
      have hys2 : y * (s : ℚ) ≤ (b.hi : ℚ) := (le_div_iff₀ hsq).mp hy.2.2
      have hcor := (mul_in_corners hxs1 hxs2 hys1 hys2).2
      have hcl := rat_le_ceilDivPos
        (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))) hs
      unfold ScaledBox.hiQ
      rw [le_div_iff₀ hsq]
      have hprod : x * y * (s : ℚ) ≤ ((max (max (a.lo * b.lo) (a.lo * b.hi))
          (max (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℚ) / (s : ℚ) := by
        rw [le_div_iff₀ hsq]
        have hcast : ((max (max (a.lo * b.lo) (a.lo * b.hi))
            (max (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℚ) =
            max (max ((a.lo : ℚ) * b.lo) ((a.lo : ℚ) * b.hi))
                (max ((a.hi : ℚ) * b.lo) ((a.hi : ℚ) * b.hi)) := by
          push_cast; rfl
        rw [hcast]
        calc
          x * y * (s : ℚ) * (s : ℚ) = (x * (s : ℚ)) * (y * (s : ℚ)) := by ring
          _ ≤ _ := hcor
      exact le_trans hprod hcl

/-- Helper for division with strictly positive denominator bounds `0 < dLo ≤ y*s ≤ dHi`. -/
private theorem div_pos_enclosure {s dLo dHi : ℕ} {aLo aHi : ℤ} {x y : ℚ}
    (hs : 0 < s) (hdLo : 0 < dLo) (hdHi : 0 < dHi)
    (hx1 : (aLo : ℚ) / s ≤ x) (hx2 : x ≤ (aHi : ℚ) / s)
    (hy1 : (dLo : ℚ) / s ≤ y) (hy2 : y ≤ (dHi : ℚ) / s) :
    0 < y ∧
      (min (floorDivPos (aLo * s) dLo) (floorDivPos (aLo * s) dHi) : ℚ) / s ≤ x / y ∧
      x / y ≤ (max (ceilDivPos (aHi * s) dLo) (ceilDivPos (aHi * s) dHi) : ℚ) / s := by
  have hsq : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hs
  have hdLoq : (0 : ℚ) < (dLo : ℚ) := by exact_mod_cast hdLo
  have hdHiq : (0 : ℚ) < (dHi : ℚ) := by exact_mod_cast hdHi
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hdLoq hsq) hy1
  have hxs1 : (aLo : ℚ) ≤ x * s := (div_le_iff₀ hsq).mp hx1
  have hxs2 : x * s ≤ (aHi : ℚ) := (le_div_iff₀ hsq).mp hx2
  have hys1 : (dLo : ℚ) ≤ y * s := (div_le_iff₀ hsq).mp hy1
  have hys2 : y * s ≤ (dHi : ℚ) := (le_div_iff₀ hsq).mp hy2
  have hys_pos : 0 < y * s := mul_pos hy_pos hsq
  refine ⟨hy_pos, ?_, ?_⟩
  · rw [div_le_iff₀ hsq]
    have hfl_lo := floorDivPos_rat_le (aLo * (s : ℤ)) hdLo
    have hfl_hi := floorDivPos_rat_le (aLo * (s : ℤ)) hdHi
    push_cast at hfl_lo hfl_hi ⊢
    by_cases ha : (0 : ℚ) ≤ (aLo : ℚ)
    · have h1 : (aLo : ℚ) * s / dHi ≤ (aLo : ℚ) * s / (y * s) :=
        div_le_div_of_nonneg_left (mul_nonneg ha (le_of_lt hsq)) hys_pos hys2
      have h2 : (aLo : ℚ) * s / (y * s) ≤ (x * s) * s / (y * s) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hxs1 (le_of_lt hsq)) (le_of_lt hys_pos)
      have h3 : (x * s) * s / (y * s) = x / y * s := by
        field_simp [ne_of_gt hsq, ne_of_gt hy_pos]
      exact le_trans (min_le_right _ _) (le_trans hfl_hi (le_trans h1 (by rw [← h3]; exact h2)))
    · have ha_neg : (aLo : ℚ) * s ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) (le_of_lt hsq)
      have h1 : (aLo : ℚ) * s / dLo ≤ (aLo : ℚ) * s / (y * s) := by
        have hinv : (1 : ℚ) / (y * s) ≤ 1 / dLo :=
          one_div_le_one_div_of_le hdLoq hys1
        calc
          (aLo : ℚ) * s / dLo = ((aLo : ℚ) * s) * (1 / dLo) := by ring
          _ ≤ ((aLo : ℚ) * s) * (1 / (y * s)) := mul_le_mul_of_nonpos_left hinv ha_neg
          _ = (aLo : ℚ) * s / (y * s) := by ring
      have h2 : (aLo : ℚ) * s / (y * s) ≤ (x * s) * s / (y * s) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hxs1 (le_of_lt hsq)) (le_of_lt hys_pos)
      have h3 : (x * s) * s / (y * s) = x / y * s := by
        field_simp [ne_of_gt hsq, ne_of_gt hy_pos]
      exact le_trans (min_le_left _ _) (le_trans hfl_lo (le_trans h1 (by rw [← h3]; exact h2)))
  · rw [le_div_iff₀ hsq]
    have hcl_lo := rat_le_ceilDivPos (aHi * (s : ℤ)) hdLo
    have hcl_hi := rat_le_ceilDivPos (aHi * (s : ℤ)) hdHi
    push_cast at hcl_lo hcl_hi ⊢
    by_cases ha : (0 : ℚ) ≤ (aHi : ℚ)
    · have h1 : (x * s) * s / (y * s) ≤ (aHi : ℚ) * s / (y * s) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hxs2 (le_of_lt hsq)) (le_of_lt hys_pos)
      have h2 : (aHi : ℚ) * s / (y * s) ≤ (aHi : ℚ) * s / dLo :=
        div_le_div_of_nonneg_left (mul_nonneg ha (le_of_lt hsq)) hdLoq hys1
      have h3 : (x * s) * s / (y * s) = x / y * s := by
        field_simp [ne_of_gt hsq, ne_of_gt hy_pos]
      exact le_trans (by rw [← h3]; exact h1) (le_trans h2 (le_trans hcl_lo (le_max_left _ _)))
    · have ha_neg : (aHi : ℚ) * s ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) (le_of_lt hsq)
      have h1 : (x * s) * s / (y * s) ≤ (aHi : ℚ) * s / (y * s) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hxs2 (le_of_lt hsq)) (le_of_lt hys_pos)
      have h2 : (aHi : ℚ) * s / (y * s) ≤ (aHi : ℚ) * s / dHi := by
        have hinv : (1 : ℚ) / dHi ≤ 1 / (y * s) :=
          one_div_le_one_div_of_le hys_pos hys2
        calc
          (aHi : ℚ) * s / (y * s) = ((aHi : ℚ) * s) * (1 / (y * s)) := by ring
          _ ≤ ((aHi : ℚ) * s) * (1 / dHi) := mul_le_mul_of_nonpos_left hinv ha_neg
          _ = (aHi : ℚ) * s / dHi := by ring
      have h3 : (x * s) * s / (y * s) = x / y * s := by
        field_simp [ne_of_gt hsq, ne_of_gt hy_pos]
      exact le_trans (by rw [← h3]; exact h1) (le_trans h2 (le_trans hcl_hi (le_max_right _ _)))

theorem checkedDiv_sound {limit wideLimit s : ℕ} {a b c : ScaledBox s} {x y : ℚ}
    (hres : checkedDiv limit wideLimit a b = some c) (hx : a.Contains x) (hy : b.Contains y) :
    0 < s ∧ s ≤ limit ∧ BoxInRange limit a ∧ BoxInRange limit b ∧
      BoxInRange limit c ∧ y ≠ 0 ∧ c.Contains (x / y) := by
  unfold checkedDiv at hres
  dsimp only at hres
  unfold ScaledBox.Contains ScaledBox.loQ ScaledBox.hiQ at hx hy
  by_cases hpre : 0 < s ∧ s ≤ limit ∧ BoxInRange limit a ∧ BoxInRange limit b
  · simp [hpre] at hres
    by_cases hpos : 0 < b.lo
    · simp [hpos] at hres
      by_cases hwideP : InRange wideLimit (a.lo * ↑s) ∧ InRange wideLimit (a.hi * ↑s)
      · simp [hwideP] at hres
        rw [mkCheckedBox_eq_some_iff] at hres
        rcases hres with ⟨hs, hsl, hlo, hhi, _, rfl⟩
        have hdLo : 0 < b.lo.natAbs := Int.natAbs_pos.mpr (ne_of_gt hpos)
        have hbhi_pos : 0 < b.hi := lt_of_lt_of_le hpos b.le
        have hdHi : 0 < b.hi.natAbs := Int.natAbs_pos.mpr (ne_of_gt hbhi_pos)
        have hblo_eq : (b.lo.natAbs : ℚ) = (b.lo : ℚ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_lt hpos)]
        have hbhi_eq : (b.hi.natAbs : ℚ) = (b.hi : ℚ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_lt hbhi_pos)]
        have hy1 : (b.lo.natAbs : ℚ) / s ≤ y := by rw [hblo_eq]; exact hy.2.1
        have hy2 : y ≤ (b.hi.natAbs : ℚ) / s := by rw [hbhi_eq]; exact hy.2.2
        obtain ⟨hy_pos, h1, h2⟩ := div_pos_enclosure hs hdLo hdHi hx.2.1 hx.2.2 hy1 hy2
        refine ⟨hs, hsl, hpre.2.2.1, hpre.2.2.2, ⟨hlo, hhi⟩, ne_of_gt hy_pos, hs, ?_, ?_⟩
        · unfold ScaledBox.loQ; push_cast; exact h1
        · unfold ScaledBox.hiQ; push_cast; exact h2
      · simp [hwideP] at hres
    · simp [hpos] at hres
      by_cases hneg : b.hi < 0
      · simp [hneg] at hres
        by_cases hwideN : InRange wideLimit (-(a.hi * ↑s)) ∧ InRange wideLimit (-(a.lo * ↑s))
        · simp [hwideN] at hres
          rw [mkCheckedBox_eq_some_iff] at hres
          rcases hres with ⟨hs, hsl, hlo, hhi, _, rfl⟩
          have hnbhi_pos : 0 < -b.hi := by omega
          have hnblo_pos : 0 < -b.lo := by have := b.le; omega
          have hdLo : 0 < (-b.hi).natAbs := Int.natAbs_pos.mpr (ne_of_gt hnbhi_pos)
          have hdHi : 0 < (-b.lo).natAbs := Int.natAbs_pos.mpr (ne_of_gt hnblo_pos)
          have h1eq : ((-b.hi).natAbs : ℚ) = -(b.hi : ℚ) := by
            rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_lt hnbhi_pos)]; push_cast; rfl
          have h2eq : ((-b.lo).natAbs : ℚ) = -(b.lo : ℚ) := by
            rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_lt hnblo_pos)]; push_cast; rfl
          have hnx1 : ((-a.hi : ℤ) : ℚ) / s ≤ -x := by
            push_cast; rw [neg_div]; linarith [hx.2.2]
          have hnx2 : -x ≤ ((-a.lo : ℤ) : ℚ) / s := by
            push_cast; rw [neg_div]; linarith [hx.2.1]
          have hny1 : ((-b.hi).natAbs : ℚ) / s ≤ -y := by
            rw [h1eq, neg_div]; linarith [hy.2.2]
          have hny2 : -y ≤ ((-b.lo).natAbs : ℚ) / s := by
            rw [h2eq, neg_div]; linarith [hy.2.1]
          obtain ⟨hny_pos, h1, h2⟩ := div_pos_enclosure hs hdLo hdHi hnx1 hnx2 hny1 hny2
          have hdiv_eq : (-x) / (-y) = x / y := neg_div_neg_eq x y
          rw [hdiv_eq] at h1 h2
          have hneg_aHi : (-a.hi) * (s : ℤ) = -(a.hi * (s : ℤ)) := neg_mul a.hi (s : ℤ)
          have hneg_aLo : (-a.lo) * (s : ℤ) = -(a.lo * (s : ℤ)) := neg_mul a.lo (s : ℤ)
          rw [hneg_aHi, Int.natAbs_neg, Int.natAbs_neg] at h1
          rw [hneg_aLo, Int.natAbs_neg, Int.natAbs_neg] at h2
          refine ⟨hs, hsl, hpre.2.2.1, hpre.2.2.2, ⟨hlo, hhi⟩, by linarith, hs, ?_, ?_⟩
          · unfold ScaledBox.loQ; push_cast; exact h1
          · unfold ScaledBox.hiQ; push_cast; exact h2
        · simp [hwideN] at hres
      · simp [hneg] at hres
  · simp [hpre] at hres

/-! ### Arithmetic overflow and negative-nonmultiple controls -/

/-- Representable result (`20` fits in `127`) with overflowing same-width intermediate
(`20 * 10 = 200 > 127`) is strictly refused when `wideLimit = 127`, and admitted only when
the wider intermediate bound (`wideLimit = 1000`) accommodates `200`. -/
theorem overflowing_intermediate_rejected :
    let a : ScaledBox 10 := ⟨20, 20, le_rfl⟩
    let b : ScaledBox 10 := ⟨10, 10, le_rfl⟩
    checkedMul 127 127 a b = none ∧
      checkedMul 127 1000 a b = some ⟨20, 20, le_rfl⟩ := by
  decide

/-- Exact outward rounding on a negative nonmultiple: `-7 / 3` encloses tightly in `[-3, -2]`. -/
theorem negative_nonmultiple_rounding :
    floorDivPos (-7) 3 = -3 ∧ ceilDivPos (-7) 3 = -2 ∧
      checkedMul 127 1000 (s := 3) ⟨-7, -7, le_rfl⟩ ⟨1, 1, le_rfl⟩ =
        some ⟨-3, -2, by omega⟩ := by
  decide

/-- Wrapping modular addition falsely admits an unaffordable debit even when EVERY input
fits signed 8-bit `InRange 127`: `freeCash = 120`, `d1 = 100`, `d2 = 100` all lie in
`[-127, 127]`, true debit `200 > 120`, yet signed 8-bit wrapping gives `-56 ≤ 120`,
whereas `checkedAdd` refuses overflow. -/
theorem wrapping_overflow_falsely_admits :
    let freeCash : ℤ := 120
    let d1 : ℤ := 100
    let d2 : ℤ := 100
    let wrappedSum : ℤ := ((d1 + d2 + 128) % 256) - 128
    InRange 127 freeCash ∧ InRange 127 d1 ∧ InRange 127 d2 ∧
      d1 + d2 = 200 ∧ freeCash < d1 + d2 ∧
      wrappedSum = -56 ∧ wrappedSum ≤ freeCash ∧
      checkedAdd 127 (s := 1) ⟨d1, d1, le_rfl⟩ ⟨d2, d2, le_rfl⟩ = none := by
  decide

/-! ## 3. Plane-1 joint barrier admission, atomic chains, and shared capacity -/

/-- A pre-compiled fixed-width pool admission check.
`freeLo p` lower-bounds available headroom `cash p - max(existingReserve p, postCancelFloor p)`.
`addedHi p` upper-bounds the nonnegative incremental reserve required by the candidate act. -/
structure PoolBarrier (s limit : ℕ) (P : Type*) where
  freeLo : P → ℤ
  addedHi : P → ℤ
  inRange : ∀ p, InRange limit (freeLo p) ∧ InRange limit (addedHi p)

/-- Pure fixed-width admission test: positive representable scale, nonnegative added reserve
(forbidding unconfirmed negative debits from fabricating headroom), and `addedHi ≤ freeLo`. -/
def PoolBarrier.admits {s limit : ℕ} {P : Type*} (b : PoolBarrier s limit P) : Prop :=
  0 < s ∧ s ≤ limit ∧ ∀ p, 0 ≤ b.addedHi p ∧ b.addedHi p ≤ b.freeLo p

/-- **Single-act Plane-1 barrier soundness (`barrier_admits_all_prefixes`).**
Binds `existingReserve p = oldRes s0 p` explicitly, allows coupled cancel-relief via
`max (oldRes s0 p) (postCancelFloor p) + added p`, and invokes both `cashPath_funded` and
`cashPath_maintenance_funded` on one joint post-act `Reserve`. -/
theorem barrier_admits_all_prefixes {S P : Type*} {s limit : ℕ}
    {edgeAfter : S → Cash P → S → Prop} {oldRes postRes maintenance : S → Cash P}
    {s0 : S} {cash postCancelFloor added : Cash P}
    (b : PoolBarrier s limit P)
    (hadmit : b.admits)
    (hpost : Reserve edgeAfter postRes)
    (hm_nn : ∀ st p, 0 ≤ maintenance st p)
    (hm_cov : ∀ st p, maintenance st p ≤ postRes st p)
    (hfree : ∀ p, (b.freeLo p : ℚ) / s ≤ cash p - max (oldRes s0 p) (postCancelFloor p))
    (hadded_nn : ∀ p, 0 ≤ added p)
    (hadded_hi : ∀ p, added p ≤ (b.addedHi p : ℚ) / s)
    (hjoint : ∀ p, postRes s0 p ≤ max (oldRes s0 p) (postCancelFloor p) + added p)
    {t : S} {d : Cash P} (hpath : CashPath edgeAfter s0 t d) :
    ∀ p, postRes t p ≤ cash p - d p ∧ maintenance t p ≤ cash p - d p ∧ 0 ≤ cash p - d p := by
  have hsq : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hadmit.1
  have hcovered : ∀ p, postRes s0 p ≤ cash p := by
    intro p
    have h1 : (b.addedHi p : ℚ) / s ≤ (b.freeLo p : ℚ) / s :=
      div_le_div_of_nonneg_right (by exact_mod_cast (hadmit.2.2 p).2) (le_of_lt hsq)
    have h2 := hfree p
    have h3 := hadded_hi p
    have h4 := hjoint p
    have _ := hadded_nn p
    linarith
  intro p
  have hf := cashPath_funded hpost hcovered hpath p
  have hm := cashPath_maintenance_funded hpost maintenance hm_nn hm_cov hcovered hpath p
  exact ⟨hf.1, hm.1, hm.2⟩

/-- A pre-compiled fixed-width shared-capacity check over physical resources `R`. -/
structure CapacityBarrier (s limit : ℕ) (R : Type*) where
  remCapLo : R → ℤ
  useHi : R → ℤ
  inRange : ∀ r, InRange limit (remCapLo r) ∧ InRange limit (useHi r)

def CapacityBarrier.admits {s limit : ℕ} {R : Type*} (c : CapacityBarrier s limit R) : Prop :=
  0 < s ∧ s ≤ limit ∧ ∀ r, 0 ≤ c.useHi r ∧ c.useHi r ≤ c.remCapLo r

/-- Checked integer decrement used for atomic sequential headroom consumption. -/
def checkedDec (limit : ℕ) (avail req : ℤ) : Option ℤ :=
  if 0 ≤ req ∧ req ≤ avail ∧ InRange limit avail ∧ InRange limit req then
    checkInt limit (avail - req)
  else
    none

theorem checkedDec_eq_some_iff (limit : ℕ) (avail req rem : ℤ) :
    checkedDec limit avail req = some rem ↔
      0 ≤ req ∧ req ≤ avail ∧ InRange limit avail ∧ InRange limit req ∧
        rem = avail - req ∧ InRange limit rem := by
  unfold checkedDec
  split_ifs with h
  · rw [checkInt_eq_some_iff]
    constructor
    · rintro ⟨rfl, hrem⟩; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, rfl, hrem⟩
    · rintro ⟨_, _, _, _, rfl, hrem⟩; exact ⟨rfl, hrem⟩
  · constructor
    · intro heq; cases heq
    · rintro ⟨h1, h2, h3, h4, _, _⟩; exact False.elim (h ⟨h1, h2, h3, h4⟩)

/-- One step of a *serial* finite atomic admission chain over segregated pools `P` and shared
resources `R`. Either the candidate act passes every pool and resource checked decrement
(advancing headroom atomically and appending to `admitted`), or it is refused with zero
partial consumption.

**Runtime boundary:** This inductive relation establishes soundness of a *serialized* sequence
of checked decrements over one pre-state. Linearizing concurrent callers onto this serial
order (via lock/CAS/single custody owner) and binding `actDebit`/`actUse` to the actual wire
order payloads remain Rust-side runtime obligations. -/
inductive AtomicChain {P R Act : Type*} (limit : ℕ)
    (actDebit : Act → P → ℤ) (actUse : Act → R → ℤ) :
    (P → ℤ) → (R → ℤ) → List Act → (P → ℤ) → (R → ℤ) → List Act → Prop
  | nil (f : P → ℤ) (c : R → ℤ) :
      AtomicChain limit actDebit actUse f c [] f c []
  | admit {f f' fEnd : P → ℤ} {c c' cEnd : R → ℤ} {a : Act} {rest adm : List Act}
      (hf : ∀ p, checkedDec limit (f p) (actDebit a p) = some (f' p))
      (hc : ∀ r, checkedDec limit (c r) (actUse a r) = some (c' r))
      (htail : AtomicChain limit actDebit actUse f' c' rest fEnd cEnd adm) :
      AtomicChain limit actDebit actUse f c (a :: rest) fEnd cEnd (a :: adm)
  | refuse {f fEnd : P → ℤ} {c cEnd : R → ℤ} {a : Act} {rest adm : List Act}
      (hfail : (∃ p, checkedDec limit (f p) (actDebit a p) = none) ∨
        (∃ r, checkedDec limit (c r) (actUse a r) = none))
      (htail : AtomicChain limit actDebit actUse f c rest fEnd cEnd adm) :
      AtomicChain limit actDebit actUse f c (a :: rest) fEnd cEnd adm

/-- Every admitted act in an `AtomicChain` has nonnegative integer debit and resource use,
and their sums fit inside the initial headroom with exact conservation `init = sum + final`. -/
theorem atomicChain_totals {P R Act : Type*} {limit : ℕ}
    {actDebit : Act → P → ℤ} {actUse : Act → R → ℤ}
    {f0 fEnd : P → ℤ} {c0 cEnd : R → ℤ} {offered admitted : List Act}
    (hchain : AtomicChain limit actDebit actUse f0 c0 offered fEnd cEnd admitted) :
    (∀ a ∈ admitted, (∀ p, 0 ≤ actDebit a p) ∧ (∀ r, 0 ≤ actUse a r)) ∧
      (∀ p, ((admitted.map (fun a => actDebit a p)).sum) + fEnd p = f0 p) ∧
      (∀ r, ((admitted.map (fun a => actUse a r)).sum) + cEnd r = c0 r) := by
  induction hchain with
  | nil f c =>
      refine ⟨fun _ h => by simp at h, fun _ => by simp, fun _ => by simp⟩
  | @admit f f' fEnd c c' cEnd a rest adm hf hc _ ih =>
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨fun p => ((checkedDec_eq_some_iff _ _ _ _).mp (hf p)).1,
            fun r => ((checkedDec_eq_some_iff _ _ _ _).mp (hc r)).1⟩
        · exact ih.1 x hx
      · intro p
        have hstep := ((checkedDec_eq_some_iff _ _ _ _).mp (hf p)).2.2.2.2.1
        have htail := ih.2.1 p
        simp only [List.map_cons, List.sum_cons]
        linarith
      · intro r
        have hstep := ((checkedDec_eq_some_iff _ _ _ _).mp (hc r)).2.2.2.2.1
        have htail := ih.2.2 r
        simp only [List.map_cons, List.sum_cons]
        linarith
  | refuse _ _ ih =>
      exact ih

/-- Final headroom stays nonnegative whenever initial headroom is nonnegative (so total
admitted debits and resource uses never exceed initial headroom). -/
theorem atomicChain_bounds {P R Act : Type*} {limit : ℕ}
    {actDebit : Act → P → ℤ} {actUse : Act → R → ℤ}
    {f0 fEnd : P → ℤ} {c0 cEnd : R → ℤ} {offered admitted : List Act}
    (hf0 : ∀ p, 0 ≤ f0 p) (hc0 : ∀ r, 0 ≤ c0 r)
    (hchain : AtomicChain limit actDebit actUse f0 c0 offered fEnd cEnd admitted) :
    (∀ p, 0 ≤ fEnd p ∧ ((admitted.map (fun a => actDebit a p)).sum) ≤ f0 p) ∧
      (∀ r, 0 ≤ cEnd r ∧ ((admitted.map (fun a => actUse a r)).sum) ≤ c0 r) := by
  have hnonneg : ∀ (f0' fEnd' : P → ℤ) (c0' cEnd' : R → ℤ) (off adm : List Act),
      (∀ p, 0 ≤ f0' p) → (∀ r, 0 ≤ c0' r) →
      AtomicChain limit actDebit actUse f0' c0' off fEnd' cEnd' adm →
      (∀ p, 0 ≤ fEnd' p) ∧ (∀ r, 0 ≤ cEnd' r) := by
    intro f0' fEnd' c0' cEnd' off adm hfn hcn hc'
    induction hc' with
    | nil f c => exact ⟨hfn, hcn⟩
    | @admit f f' fEnd c c' cEnd a rest adm hf hc _ ih =>
        apply ih
        · intro p
          have h := (checkedDec_eq_some_iff _ _ _ _).mp (hf p)
          linarith [h.2.1, h.2.2.2.2.1]
        · intro r
          have h := (checkedDec_eq_some_iff _ _ _ _).mp (hc r)
          linarith [h.2.1, h.2.2.2.2.1]
    | refuse _ _ ih => exact ih hfn hcn
  obtain ⟨hfEnd, hcEnd⟩ := hnonneg f0 fEnd c0 cEnd offered admitted hf0 hc0 hchain
  obtain ⟨_, hsumF, hsumC⟩ := atomicChain_totals hchain
  refine ⟨fun p => ⟨hfEnd p, ?_⟩, fun r => ⟨hcEnd r, ?_⟩⟩
  · linarith [hsumF p, hfEnd p]
  · linarith [hsumC r, hcEnd r]

/-- **Joint interleaving reserve composition (`joint_interleaving_reserve`).**
If each component `i` in `components` carries a nonnegative reserve on its own transition
relation, and the joint interleaving relation moves one component at a time (leaving all
other components' states unchanged and posting that component's signed debit), then the
sum of component reserves is a `Reserve` on the *joint* interleaving relation. -/
def InterleavedEdge {I : Type*} [DecidableEq I] {State : I → Type*} {P : Type*}
    (components : List I)
    (compEdge : ∀ i, State i → Cash P → State i → Prop)
    (s : ∀ i, State i) (d : Cash P) (t : ∀ i, State i) : Prop :=
  ∃ i ∈ components, compEdge i (s i) d (t i) ∧ ∀ j, j ≠ i → t j = s j

theorem joint_interleaving_reserve {I : Type*} [DecidableEq I] {State : I → Type*} {P : Type*}
    (components : List I) (hnodup : components.Nodup)
    (compEdge : ∀ i, State i → Cash P → State i → Prop)
    (compRes : ∀ i, State i → Cash P)
    (hres : ∀ i ∈ components, Reserve (compEdge i) (compRes i)) :
    Reserve (InterleavedEdge components compEdge)
      (fun s p => (components.map fun i => compRes i (s i) p).sum) where
  nonneg := by
    intro s p
    apply List.sum_nonneg
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    exact (hres i hi).nonneg (s i) p
  step := by
    intro s d t ⟨i, hi, hedge, hother⟩ p
    have hlocal : d p + compRes i (t i) p ≤ compRes i (s i) p :=
      (hres i hi).step (s i) d (t i) hedge p
    have hsum_step : ∀ (xs : List I), xs.Nodup → i ∈ xs →
        d p + (xs.map fun j => compRes j (t j) p).sum ≤
          (xs.map fun j => compRes j (s j) p).sum := by
      intro xs hnd hmem
      induction xs with
      | nil => simp at hmem
      | cons hd tl ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hmem with rfl | htl
          · have htl_eq : (tl.map fun j => compRes j (t j) p) =
                (tl.map fun j => compRes j (s j) p) := by
              apply List.map_congr_left
              intro j hj
              have hne : j ≠ i := fun heq => hnd.1 (heq ▸ hj)
              rw [hother j hne]
            rw [htl_eq]
            linarith
          · have hne : hd ≠ i := fun heq => hnd.1 (heq ▸ htl)
            rw [hother hd hne]
            have hrest := ih hnd.2 htl
            linarith
    exact hsum_step components hnodup hi

private theorem list_map_div_sum {α : Type*} (xs : List α) (f : α → ℤ) (s : ℕ) :
    (xs.map fun a => (f a : ℚ) / s).sum = ((xs.map f).sum : ℚ) / s := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      push_cast
      ring

private theorem list_map_mul_sum {α : Type*} (xs : List α) (c : ℚ) (f : α → ℚ) :
    c * (xs.map f).sum = (xs.map fun a => c * f a).sum := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, ih]

private theorem finset_sum_list_sum {α β : Type*} [Fintype β] (xs : List α) (f : α → β → ℚ) :
    (∑ b : β, (xs.map fun a => f a b).sum) = (xs.map fun a => ∑ b : β, f a b).sum := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private theorem list_map_sum_le {α : Type*} (xs : List α) (f g : α → ℚ)
    (h : ∀ a ∈ xs, f a ≤ g a) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := h a (List.mem_cons_self ..)
      have htl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      linarith

/-- **Complete finite-chain soundness (`chain_admits_all_prefixes_and_capacity`).**
An arbitrary *serial* finite atomic chain over one pre-state `(freeLo0, remCapLo0)` guarantees:
1. Joint cash and maintenance solvency across every reachable prefix on the joint post-chain
   transition relation `jointEdge` — taking `hjoint_res : Reserve jointEdge jointRes` directly
   so correlated multi-act fills are covered (independent interleavings discharge `hjoint_res`
   via `joint_interleaving_reserve`), and
2. `WithinCapacity` for aggregated nonnegative quote uses across every shared resource `R`.
Linearizing concurrent callers into `AtomicChain` and binding debits/uses to wire payloads
remain Rust-side obligations. -/
theorem chain_admits_all_prefixes_and_capacity
    {S P Quote Resource Act : Type*} [Fintype Quote] [Fintype Resource] [DecidableEq Resource]
    {s limit : ℕ}
    {jointEdge : S → Cash P → S → Prop} {oldRes jointRes maintenance : S → Cash P}
    {s0 : S} {cash : Cash P}
    {m : Representation Quote Resource} {capacity : Resource → ℚ}
    {existingPlan : Quote → ℚ} {actPlan : Act → Quote → ℚ}
    {actDebit : Act → P → ℤ} {actUse : Act → Resource → ℤ}
    {f0 fEnd : P → ℤ} {c0 cEnd : Resource → ℤ} {offered admitted : List Act}
    (hs : 0 < s)
    (hf0_nn : ∀ p, 0 ≤ f0 p) (hc0_nn : ∀ r, 0 ≤ c0 r)
    (hchain : AtomicChain limit actDebit actUse f0 c0 offered fEnd cEnd admitted)
    (hjoint_res : Reserve jointEdge jointRes)
    (hm_nn : ∀ st p, 0 ≤ maintenance st p)
    (hm_cov : ∀ st p, maintenance st p ≤ jointRes st p)
    (hfree0 : ∀ p, (f0 p : ℚ) / s ≤ cash p - oldRes s0 p)
    (hjoint_init : ∀ p, jointRes s0 p ≤
      oldRes s0 p + ((admitted.map fun a => (actDebit a p : ℚ) / s).sum))
    (hexist_nn : ∀ q, 0 ≤ existingPlan q)
    (hact_nn : ∀ a ∈ admitted, ∀ q, 0 ≤ actPlan a q)
    (hrem0 : ∀ r, (c0 r : ℚ) / s ≤ capacity r - aggregate m existingPlan r)
    (huse_hi : ∀ a ∈ admitted, ∀ r, aggregate m (actPlan a) r ≤ (actUse a r : ℚ) / s) :
    (∀ t d, CashPath jointEdge s0 t d →
        ∀ p, jointRes t p ≤ cash p - d p ∧ maintenance t p ≤ cash p - d p ∧ 0 ≤ cash p - d p) ∧
      WithinCapacity m capacity
        (fun q => existingPlan q + (admitted.map fun a => actPlan a q).sum) := by
  have hsq : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hs
  obtain ⟨hFb, hCb⟩ := atomicChain_bounds hf0_nn hc0_nn hchain
  constructor
  · have hcovered : ∀ p, jointRes s0 p ≤ cash p := by
      intro p
      have hsum_cast := list_map_div_sum admitted (fun a => actDebit a p) s
      have hle_f0 : (((admitted.map fun a => actDebit a p).sum : ℤ) : ℚ) / s ≤ (f0 p : ℚ) / s :=
        div_le_div_of_nonneg_right (by exact_mod_cast (hFb p).2) (le_of_lt hsq)
      linarith [hjoint_init p, hfree0 p, hsum_cast, hle_f0]
    intro t d hpath p
    have hf := cashPath_funded hjoint_res hcovered hpath p
    have hm := cashPath_maintenance_funded hjoint_res maintenance hm_nn hm_cov hcovered hpath p
    exact ⟨hf.1, hm.1, hm.2⟩
  · refine ⟨?_, ?_⟩
    · intro q
      have hsum_nn : 0 ≤ (admitted.map fun a => actPlan a q).sum := by
        apply List.sum_nonneg
        intro x hx
        rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
        exact hact_nn a ha q
      linarith [hexist_nn q]
    · intro r
      have hagg_add : aggregate m
          (fun q => existingPlan q + (admitted.map fun a => actPlan a q).sum) r =
          aggregate m existingPlan r +
            (admitted.map fun a => aggregate m (actPlan a) r).sum := by
        unfold aggregate
        have hsplit : ∀ q : Quote,
            (if m.resource q = r then
              m.units q * (existingPlan q + (admitted.map fun a => actPlan a q).sum)
            else 0) =
            (if m.resource q = r then m.units q * existingPlan q else 0) +
            (admitted.map fun a =>
              if m.resource q = r then m.units q * actPlan a q else 0).sum := by
          intro q
          split_ifs with hr
          · rw [mul_add, list_map_mul_sum]
          · simp
        simp_rw [hsplit, Finset.sum_add_distrib]
        congr 1
        exact finset_sum_list_sum admitted
          (fun a q => if m.resource q = r then m.units q * actPlan a q else 0)
      have hsum_le : (admitted.map fun a => aggregate m (actPlan a) r).sum ≤
          (((admitted.map fun a => actUse a r).sum : ℤ) : ℚ) / s := by
        rw [← list_map_div_sum admitted (fun a => actUse a r) s]
        exact list_map_sum_le admitted
          (fun a => aggregate m (actPlan a) r)
          (fun a => (actUse a r : ℚ) / s)
          (fun a ha => huse_hi a ha r)
      have hle_c0 : (((admitted.map fun a => actUse a r).sum : ℤ) : ℚ) / s ≤ (c0 r : ℚ) / s :=
        div_le_div_of_nonneg_right (by exact_mod_cast (hCb r).2) (le_of_lt hsq)
      rw [hagg_add]
      linarith [hrem0 r, hsum_le, hle_c0]

/-- **Two-actor stale-snapshot counterexample (`stale_snapshot_double_spend`).**
With free headroom `1`, two actors checking independently against the same un-decremented
snapshot both pass `1 ≤ 1`, yet their joint debit `1 + 1 = 2` drives cash strictly negative. -/
theorem stale_snapshot_double_spend :
    let free0 : ℤ := 1
    let req1 : ℤ := 1
    let req2 : ℤ := 1
    checkedDec 100 free0 req1 = some 0 ∧
      checkedDec 100 free0 req2 = some 0 ∧
      free0 - (req1 + req2) < 0 ∧
      checkedDec 100 0 req2 = none := by
  decide

/-! ## 4. Uncertain cancellation, delayed postings after confirmation, and safe release -/

/-- **General no-release law via prefix inclusion (`no_release_of_prefix_inclusion`).**
Whenever a cancel-request state preserves every debit prefix attainable before the request
(including the case where the request itself adds fees or loses an offset), the exact least
required reserve cannot decrease. -/
theorem no_release_of_prefix_inclusion {S P : Type*}
    {nextBefore nextAfter : Successors S P} {n : ℕ} {sBefore sAfter : S} {p : P}
    (hinc : ∀ t d, Within nextBefore n sBefore t d → ∃ t', Within nextAfter n sAfter t' d) :
    finiteReserve nextBefore n sBefore p ≤ finiteReserve nextAfter n sAfter p := by
  apply (finiteReserve_le_iff nextBefore n sBefore p _).mpr
  intro t d hp
  obtain ⟨t', hp'⟩ := hinc t d hp
  exact (finiteReserve_le_iff nextAfter n sAfter p _).mp le_rfl t' d hp'

/-! ### Concrete four-phase order-lifecycle control (illustrative control, not universal model) -/

/-- Concrete four-phase control tracking remaining executable lots and unposted pending debit. -/
inductive OrderPhase where
  | working (remaining : ℕ) (pending : ℚ)
  | cancelRequested (remaining : ℕ) (pending : ℚ)
  | confirmedCancelled (pending : ℚ)
  | settled

/-- One-lot transition tree for the concrete control.
In both `working 1 0` and `cancelRequested 1 0`, the same immediate fill (posting `debit` or
entering `pending`) is attainable, and confirmation is zero-cost; `confirmedCancelled pending`
stops *new* fills but can still post any unposted `pending` debit from a pre-cancel fill. -/
def cancelControlNext (debit : ℚ) : Successors OrderPhase Unit
  | .working rem pending =>
      if rem = 1 ∧ pending = 0 then
        [(.settled, fun _ => debit),
         (.confirmedCancelled debit, fun _ => 0),
         (.cancelRequested 1 0, fun _ => 0)]
      else []
  | .cancelRequested rem pending =>
      if rem = 1 ∧ pending = 0 then
        [(.settled, fun _ => debit),
         (.confirmedCancelled debit, fun _ => 0),
         (.confirmedCancelled 0, fun _ => 0)]
      else []
  | .confirmedCancelled pending =>
      if pending = 0 then [(.settled, fun _ => 0)]
      else [(.settled, fun _ => pending)]
  | .settled => []

/-- In the zero-cost immediate-fill control, requesting cancel leaves the exact horizon-1
reserve unchanged (zero reserve release on a cancel request alone). -/
theorem cancel_request_reserve_unchanged (debit : ℚ) (hpos : 0 ≤ debit) :
    finiteReserve (cancelControlNext debit) 1 (.cancelRequested 1 0) () = debit ∧
      finiteReserve (cancelControlNext debit) 1 (.working 1 0) () = debit := by
  constructor
  · simp [finiteReserve, cancelControlNext, peak, max_eq_left hpos]
  · simp [finiteReserve, cancelControlNext, peak, max_eq_left hpos]

/-- Releasing reserve on `cancelRequested` admits a second order whose debit interleaved with
a late fill on the first order drives cash strictly negative. -/
theorem premature_cancel_release_insolvent :
    ∃ t d, Within (cancelControlNext 5) 1 (.cancelRequested 1 0) t d ∧
      (5 : ℚ) - 5 - d () < 0 := by
  apply finiteReserve_insufficient (cancelControlNext 5) 1 (.cancelRequested 1 0) () (5 - 5)
  rw [(cancel_request_reserve_unchanged 5 (by norm_num)).1]
  norm_num

/-- **Delayed pre-cancel fill after cancel confirmation (`pre_cancel_fill_posted_after_confirmation`).**
Even after `confirmedCancelled 5` stops new execution, a pre-cancel fill sitting in `pending = 5`
still posts `5`; releasing all `5` upon confirmation causes insolvency. -/
theorem pre_cancel_fill_posted_after_confirmation :
    finiteReserve (cancelControlNext 5) 1 (.confirmedCancelled 5) () = 5 ∧
      ∃ t d, Within (cancelControlNext 5) 1 (.confirmedCancelled 5) t d ∧
        (5 : ℚ) - 5 - d () < 0 := by
  have hres : finiteReserve (cancelControlNext 5) 1 (.confirmedCancelled 5) () = 5 := by
    norm_num [finiteReserve, cancelControlNext, peak]
  refine ⟨hres, ?_⟩
  apply finiteReserve_insufficient (cancelControlNext 5) 1 (.confirmedCancelled 5) () (5 - 5)
  rw [hres]
  norm_num

/-- Reusing `ContinuationReserve.fixed_lot_delayed_step`: a pre-cancel fill moves its debit
into `pending`, and subsequent cancel confirmation stops future lots (`remaining' = 0`) while
retaining `pending` in the remaining reserve. -/
theorem delayed_fill_then_confirm_reserve (remaining filled : ℕ)
    (atomic pending incurred posted : ℚ) (hfill : filled ≤ remaining)
    (hincurred : incurred ≤ (filled : ℚ) * atomic) (hatomic : 0 ≤ atomic) :
    posted + (pending + incurred - posted) ≤ (remaining : ℚ) * atomic + pending := by
  have hstep := fixed_lot_delayed_step remaining filled atomic pending incurred posted hfill hincurred
  have hrem_nn : 0 ≤ ((remaining - filled : ℕ) : ℚ) * atomic :=
    mul_nonneg (Nat.cast_nonneg _) hatomic
  linarith

/-- Reusing `ContinuationReserve.cumulative_cap_shrink_step`: a confirmed cancel shrinks the
cumulative cap from `cap` to `cap'` (which STILL covers executed-but-unposted `paid'`), so
remaining reserve `max 0 (cap' - paid')` retains all unposted obligations. -/
theorem confirmed_cancel_cap_shrink (cap cap' paid paid' : ℚ)
    (hcap : cap' ≤ cap) (hpaid : paid ≤ cap) (hpaid' : paid' ≤ cap') :
    (paid' - paid) + max 0 (cap' - paid') ≤ max 0 (cap - paid) :=
  cumulative_cap_shrink_step cap cap' paid paid' hcap hpaid hpaid'

/-- **Safe integer-floored slack release (`confirmed_cancel_releases_enclosure`).**
Floors *only* nonnegative rational slack `num p / den p` onto the fixed-width `1 / s` grid
via `floorDivPos (num p * s) (den p)` (requiring `0 ≤ num p`, `0 < den p`, `0 < s`), and
applies `ContinuationReserve.release_funded` so every subsequent delayed posting stays funded. -/
theorem confirmed_cancel_releases_enclosure {S P : Type*} {s : ℕ}
    {edge : S → Cash P → S → Prop} {r : S → Cash P}
    (hr : Reserve edge r) (st : S) (cash posted : Cash P)
    (slackNum : P → ℤ) (slackDen : P → ℕ) (hs : 0 < s)
    (hden : ∀ p, 0 < slackDen p)
    (hslack_nn : ∀ p, 0 ≤ slackNum p)
    (hslack_le : ∀ p, (slackNum p : ℚ) / (slackDen p : ℚ) ≤ cash p - posted p - r st p)
    {t : S} {later : Cash P} (hpath : CashPath edge st t later) :
    let released : Cash P := fun p => (floorDivPos (slackNum p * (s : ℤ)) (slackDen p) : ℚ) / s
    (∀ p, 0 ≤ released p) ∧
      ∀ p, r t p ≤ cash p - posted p - released p - later p ∧
        0 ≤ cash p - posted p - released p - later p := by
  intro released
  have hsq : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hs
  have hfl_nn : ∀ p, (0 : ℚ) ≤ (floorDivPos (slackNum p * (s : ℤ)) (slackDen p) : ℚ) := by
    intro p
    have hprod_nn : 0 ≤ slackNum p * (s : ℤ) := mul_nonneg (hslack_nn p) (Int.natCast_nonneg s)
    unfold floorDivPos natDivFloor
    simp only [hprod_nn, ↓reduceIte]
    exact Nat.cast_nonneg _
  refine ⟨fun p => div_nonneg (hfl_nn p) (le_of_lt hsq), ?_⟩
  apply release_funded hr st cash posted released _ hpath
  intro p
  have hfl := floorDivPos_rat_le (slackNum p * (s : ℤ)) (hden p)
  have hrel : released p ≤ (slackNum p : ℚ) / (slackDen p : ℚ) := by
    show (floorDivPos (slackNum p * (s : ℤ)) (slackDen p) : ℚ) / (s : ℚ) ≤
      (slackNum p : ℚ) / (slackDen p : ℚ)
    rw [div_le_iff₀ hsq]
    have hcast : ((slackNum p * (s : ℤ) : ℤ) : ℚ) / (slackDen p : ℚ) =
        (slackNum p : ℚ) / (slackDen p : ℚ) * (s : ℚ) := by
      push_cast
      ring
    rw [← hcast]
    exact hfl
  exact le_trans hrel (hslack_le p)

/-- **Corollary (`zero_future_debit_full_release`).**
When remaining reserve is zero (all pre-cancel fills and fees posted; zero future debit),
any nonnegative integer-floored amount up to `cash - posted` can be released safely. -/
theorem zero_future_debit_full_release {S P : Type*} {s : ℕ}
    {edge : S → Cash P → S → Prop} {r : S → Cash P}
    (hr : Reserve edge r) (st : S) (cash posted : Cash P)
    (hzero : ∀ p, r st p = 0)
    (slackNum : P → ℤ) (slackDen : P → ℕ) (hs : 0 < s)
    (hden : ∀ p, 0 < slackDen p)
    (hslack_nn : ∀ p, 0 ≤ slackNum p)
    (hslack_le : ∀ p, (slackNum p : ℚ) / (slackDen p : ℚ) ≤ cash p - posted p)
    {t : S} {later : Cash P} (hpath : CashPath edge st t later) :
    let released : Cash P := fun p => (floorDivPos (slackNum p * (s : ℤ)) (slackDen p) : ℚ) / s
    (∀ p, 0 ≤ released p) ∧
      ∀ p, r t p ≤ cash p - posted p - released p - later p ∧
        0 ≤ cash p - posted p - released p - later p := by
  apply confirmed_cancel_releases_enclosure hr st cash posted slackNum slackDen hs hden hslack_nn _ hpath
  intro p
  rw [hzero p, sub_zero]
  exact hslack_le p

/-- Checked fixed-width release ticks: floors nonnegative rational slack `slackNum / slackDen`
onto the `1 / s` grid while guarding scale, numerator, denominator, the wide intermediate
product `slackNum * s`, and the returned release ticks. Any overflow returns `none` and
cannot certify a release. -/
def checkedReleaseTicks (limit wideLimit s : ℕ) (slackNum : ℤ) (slackDen : ℕ) : Option ℤ :=
  if 0 < s ∧ s ≤ limit ∧ 0 < slackDen ∧ slackDen ≤ limit ∧
      0 ≤ slackNum ∧ InRange limit slackNum then
    let prod := slackNum * (s : ℤ)
    if InRange wideLimit prod then
      checkInt limit (floorDivPos prod slackDen)
    else
      none
  else
    none

theorem checkedReleaseTicks_sound {limit wideLimit s : ℕ}
    {slackNum ticks : ℤ} {slackDen : ℕ}
    (hres : checkedReleaseTicks limit wideLimit s slackNum slackDen = some ticks) :
    0 < s ∧ s ≤ limit ∧ 0 < slackDen ∧ slackDen ≤ limit ∧
      0 ≤ slackNum ∧ InRange limit slackNum ∧
      InRange wideLimit (slackNum * (s : ℤ)) ∧
      0 ≤ ticks ∧ InRange limit ticks ∧
      ticks = floorDivPos (slackNum * (s : ℤ)) slackDen ∧
      (ticks : ℚ) / (s : ℚ) ≤ (slackNum : ℚ) / (slackDen : ℚ) := by
  unfold checkedReleaseTicks at hres
  dsimp only at hres
  by_cases hpre : 0 < s ∧ s ≤ limit ∧ 0 < slackDen ∧ slackDen ≤ limit ∧
      0 ≤ slackNum ∧ InRange limit slackNum
  · simp [hpre] at hres
    by_cases hwide : InRange wideLimit (slackNum * (s : ℤ))
    · simp [hwide] at hres
      rw [checkInt_eq_some_iff] at hres
      rcases hres with ⟨rfl, hrange⟩
      have hs : 0 < s := hpre.1
      have hsq : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hs
      have hden : 0 < slackDen := hpre.2.2.1
      have hnum_nn : 0 ≤ slackNum := hpre.2.2.2.2.1
      have hprod_nn : 0 ≤ slackNum * (s : ℤ) := mul_nonneg hnum_nn (Int.natCast_nonneg s)
      have hticks_nn : 0 ≤ floorDivPos (slackNum * (s : ℤ)) slackDen := by
        unfold floorDivPos natDivFloor
        simp only [hprod_nn, ↓reduceIte]
        exact Int.natCast_nonneg _
      have hfl := floorDivPos_rat_le (slackNum * (s : ℤ)) hden
      have hle : (floorDivPos (slackNum * (s : ℤ)) slackDen : ℚ) / (s : ℚ) ≤
          (slackNum : ℚ) / (slackDen : ℚ) := by
        rw [div_le_iff₀ hsq]
        have hcast : ((slackNum * (s : ℤ) : ℤ) : ℚ) / (slackDen : ℚ) =
            (slackNum : ℚ) / (slackDen : ℚ) * (s : ℚ) := by
          push_cast; ring
        rw [← hcast]
        exact hfl
      exact ⟨hs, hpre.2.1, hden, hpre.2.2.2.1, hnum_nn, hpre.2.2.2.2.2,
        hwide, hticks_nn, hrange, rfl, hle⟩
    · simp [hwide] at hres
  · simp [hpre] at hres

/-- **Checked fixed-width release corollary (`checked_release_funded`).**
When every pool's checked release calculation succeeds without overflow (`checkedReleaseTicks`),
the resulting fixed-width release leaves every subsequent delayed posting funded. -/
theorem checked_release_funded {S P : Type*} {limit wideLimit s : ℕ}
    {edge : S → Cash P → S → Prop} {r : S → Cash P}
    (hr : Reserve edge r) (st : S) (cash posted : Cash P)
    (slackNum ticks : P → ℤ) (slackDen : P → ℕ)
    (hchecked : ∀ p, checkedReleaseTicks limit wideLimit s (slackNum p) (slackDen p) = some (ticks p))
    (hslack_le : ∀ p, (slackNum p : ℚ) / (slackDen p : ℚ) ≤ cash p - posted p - r st p)
    {t : S} {later : Cash P} (hpath : CashPath edge st t later) :
    let released : Cash P := fun p => (ticks p : ℚ) / (s : ℚ)
    (∀ p, 0 ≤ ticks p ∧ InRange limit (ticks p) ∧ 0 ≤ released p) ∧
      ∀ p, r t p ≤ cash p - posted p - released p - later p ∧
        0 ≤ cash p - posted p - released p - later p := by
  intro released
  have hsound : ∀ p, 0 < s ∧ 0 ≤ ticks p ∧ InRange limit (ticks p) ∧
      released p ≤ (slackNum p : ℚ) / (slackDen p : ℚ) := by
    intro p
    have h := checkedReleaseTicks_sound (hchecked p)
    exact ⟨h.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩
  refine ⟨fun p => ?_, ?_⟩
  · obtain ⟨hs, hnn, hrg, _⟩ := hsound p
    have hsq : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hs
    exact ⟨hnn, hrg, div_nonneg (by exact_mod_cast hnn) (le_of_lt hsq)⟩
  · apply release_funded hr st cash posted released _ hpath
    intro p
    exact le_trans (hsound p).2.2.2 (hslack_le p)

/-- **Checked-release intermediate overflow control (`checked_release_intermediate_overflow_rejected`).**
For `limit = 127`, `s = 10`, `slackNum = 20`, `slackDen = 10`, the released ticks `20` fit
`InRange 127`, yet the intermediate `slackNum * s = 200` overflows same-width `wideLimit = 127`
and is strictly refused (`none`); widening `wideLimit = 1000` admits `some 20`. -/
theorem checked_release_intermediate_overflow_rejected :
    checkedReleaseTicks 127 127 10 20 10 = none ∧
      checkedReleaseTicks 127 1000 10 20 10 = some 20 := by
  decide

end SemArb.World.BarrierEnvelope
