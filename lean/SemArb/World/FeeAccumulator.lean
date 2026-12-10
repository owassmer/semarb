import SemArb.World.Amount

/-!
# Cash debit under an order fee accumulator

The transition rounds each trade fee up, rounds the signed cash change down, and returns whole
balance quanta from the order's accumulated rounding fees, subject to the current fill's gross-fee
cap. Revenue may be negative (an opening debit) or positive (a closing credit).

If reference principal debits lie on the balance grid and actual signed principal debits are no
larger, total cash debit is bounded by reference principal plus one balance-rounded sum of trade
fees. Actual revenues need not lie on that grid. The induction invariant subtracts cumulative
principal improvement from the accumulator; the accumulator alone need not stay below one quantum.

These are mathematical statements about the specified transition, independent of a Rust
implementation or any particular quadratic raw-fee formula.
-/

namespace SemArb.World.FeeAccumulator

/-- An amount is an integer multiple of a balance quantum. -/
def OnGrid (q : Quantum) (x : ℚ) : Prop := ∃ k : ℤ, x = (k : ℚ) * q.val

theorem onGrid_zero (q : Quantum) : OnGrid q 0 := ⟨0, by simp⟩

theorem OnGrid.add {q : Quantum} {x y : ℚ} (hx : OnGrid q x) (hy : OnGrid q y) :
    OnGrid q (x + y) := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  refine ⟨i + j, ?_⟩
  push_cast
  ring

theorem OnGrid.neg {q : Quantum} {x : ℚ} (hx : OnGrid q x) : OnGrid q (-x) := by
  obtain ⟨i, rfl⟩ := hx
  refine ⟨-i, ?_⟩
  push_cast
  ring

theorem OnGrid.sub {q : Quantum} {x y : ℚ} (hx : OnGrid q x) (hy : OnGrid q y) :
    OnGrid q (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem onGrid_round (q : Quantum) (mode : Rounding) (x : ℚ) :
    OnGrid q (mode.apply q x) :=
  ⟨mode.steps (x / q.val), mul_comm _ _⟩

theorem onGrid_sum {ι : Type*} (q : Quantum) (f : ι → ℚ) (xs : List ι)
    (h : ∀ x ∈ xs, OnGrid q (f x)) : OnGrid q (xs.map f).sum := by
  induction xs with
  | nil => exact onGrid_zero q
  | cons x xs ih =>
    exact (h x (by simp)).add (ih fun y hy => h y (by simp [hy]))

/-- A grid amount below an amount also lies below its downward rounding. -/
theorem OnGrid.le_roundDown {q : Quantum} {x y : ℚ} (hx : OnGrid q x) (hxy : x ≤ y) :
    x ≤ Rounding.down.apply q y := by
  obtain ⟨k, rfl⟩ := hx
  have hk : k ≤ ⌊y / q.val⌋ := Int.le_floor.mpr ((le_div_iff₀ q.pos).mpr hxy)
  have hk' : (k : ℚ) ≤ (⌊y / q.val⌋ : ℤ) := by exact_mod_cast hk
  simpa only [Rounding.apply, Rounding.steps, mul_comm q.val] using
    mul_le_mul_of_nonneg_right hk' q.pos.le

/-- Upward rounding is the least grid amount at least as large as its argument. -/
theorem OnGrid.roundUp_le {q : Quantum} {x y : ℚ} (hy : OnGrid q y) (hxy : x ≤ y) :
    Rounding.up.apply q x ≤ y := by
  obtain ⟨k, rfl⟩ := hy
  have hk : ⌈x / q.val⌉ ≤ k := Int.ceil_le.mpr ((div_le_iff₀ q.pos).mpr hxy)
  have hk' : (⌈x / q.val⌉ : ℤ) ≤ (k : ℚ) := by exact_mod_cast hk
  simpa only [Rounding.apply, Rounding.steps, mul_comm q.val] using
    mul_le_mul_of_nonneg_right hk' q.pos.le

/-- A grid value strictly below `x + quantum` cannot exceed the ceiling of `x`. -/
theorem OnGrid.le_roundUp_of_lt_add {q : Quantum} {x y : ℚ} (hx : OnGrid q x)
    (hxy : x < y + q.val) : x ≤ Rounding.up.apply q y := by
  obtain ⟨k, rfl⟩ := hx
  have hc := Rounding.up_covers q y
  simp only [Rounding.apply, Rounding.steps] at hc ⊢
  have hmul : (k : ℚ) * q.val < (((⌈y / q.val⌉ : ℤ) : ℚ) + 1) * q.val := by
    nlinarith
  have hrat : (k : ℚ) < ((⌈y / q.val⌉ : ℤ) : ℚ) + 1 :=
    lt_of_mul_lt_mul_right hmul q.pos.le
  have hint : k < ⌈y / q.val⌉ + 1 := by exact_mod_cast hrat
  have hle : k ≤ ⌈y / q.val⌉ := by omega
  have hcast : (k : ℚ) ≤ (⌈y / q.val⌉ : ℤ) := by exact_mod_cast hle
  simpa only [mul_comm q.val] using mul_le_mul_of_nonneg_right hcast q.pos.le

theorem roundDown_nonneg (q : Quantum) {x : ℚ} (hx : 0 ≤ x) :
    0 ≤ Rounding.down.apply q x := (onGrid_zero q).le_roundDown hx

theorem roundDown_remainder_lt (q : Quantum) (x : ℚ) :
    x - Rounding.down.apply q x < q.val := by
  have h := Int.lt_floor_add_one (x / q.val)
  have hmul := (div_lt_iff₀ q.pos).mp h
  simp only [Rounding.apply, Rounding.steps]
  nlinarith

theorem roundUp_lt_add (q : Quantum) (x : ℚ) :
    Rounding.up.apply q x < x + q.val := by
  have h := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (x / q.val)) q.pos
  have hx : x / q.val * q.val = x := div_mul_cancel₀ x (ne_of_gt q.pos)
  simp only [Rounding.apply, Rounding.steps]
  nlinarith

theorem sum_roundUp_le {ι : Type*} (q : Quantum) (f : ι → ℚ) (xs : List ι) :
    (xs.map fun x => Rounding.up.apply q (f x)).sum ≤
      (xs.map f).sum + (xs.length : ℚ) * q.val := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := (roundUp_lt_add q (f x)).le
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Signed cash change before the rounding-fee rebate. -/
def alignedChange (balancePrecision : Quantum) (revenue tradeFee : ℚ) : ℚ :=
  Rounding.down.apply balancePrecision (revenue - tradeFee)

/-- The part removed by balance alignment and retained in the order accumulator. -/
def roundingFee (balancePrecision : Quantum) (revenue tradeFee : ℚ) : ℚ :=
  revenue - tradeFee - alignedChange balancePrecision revenue tradeFee

/-- Whole balance quanta returned from the accumulator, capped by this fill's gross fee. -/
def rebate (balancePrecision : Quantum) (acc revenue tradeFee : ℚ) : ℚ :=
  min (Rounding.down.apply balancePrecision
        (acc + roundingFee balancePrecision revenue tradeFee))
      (Rounding.down.apply balancePrecision
        (tradeFee + roundingFee balancePrecision revenue tradeFee))

/-- One published signed-revenue transition: `(next accumulator, net cash debit)`. -/
def step (tradeQuantum balancePrecision : Quantum) (acc revenue rawFee : ℚ) : ℚ × ℚ :=
  let tradeFee := Rounding.up.apply tradeQuantum rawFee
  let returned := rebate balancePrecision acc revenue tradeFee
  (acc + roundingFee balancePrecision revenue tradeFee - returned,
    -(alignedChange balancePrecision revenue tradeFee + returned))

/-- Run the transitions from a supplied accumulator, summing their signed cash debits. -/
def runFrom (tradeQuantum balancePrecision : Quantum) (acc : ℚ) :
    List (ℚ × ℚ) → ℚ × ℚ
  | [] => (acc, 0)
  | f :: fills =>
      let next := step tradeQuantum balancePrecision acc f.1 f.2
      let rest := runFrom tradeQuantum balancePrecision next.1 fills
      (rest.1, next.2 + rest.2)

/-- An order starts with no accumulated rounding fees. Input pairs are `(revenue, raw fee)`. -/
def run (tradeQuantum balancePrecision : Quantum) (fills : List (ℚ × ℚ)) : ℚ × ℚ :=
  runFrom tradeQuantum balancePrecision 0 fills

theorem roundingFee_nonneg (q : Quantum) (revenue tradeFee : ℚ) :
    0 ≤ roundingFee q revenue tradeFee := by
  have h := Rounding.down_within q (revenue - tradeFee)
  simp only [roundingFee, alignedChange]
  linarith

theorem roundingFee_lt (q : Quantum) (revenue tradeFee : ℚ) :
    roundingFee q revenue tradeFee < q.val :=
  roundDown_remainder_lt q (revenue - tradeFee)

theorem rebate_onGrid (q : Quantum) (acc revenue tradeFee : ℚ) :
    OnGrid q (rebate q acc revenue tradeFee) := by
  unfold rebate
  by_cases h : Rounding.down.apply q (acc + roundingFee q revenue tradeFee) ≤
      Rounding.down.apply q (tradeFee + roundingFee q revenue tradeFee)
  · rw [min_eq_left h]
    exact onGrid_round q .down _
  · rw [min_eq_right (le_of_not_ge h)]
    exact onGrid_round q .down _

theorem rebate_nonneg (q : Quantum) (acc revenue tradeFee : ℚ)
    (hacc : 0 ≤ acc) (hfee : 0 ≤ tradeFee) : 0 ≤ rebate q acc revenue tradeFee := by
  apply le_min
  · exact roundDown_nonneg q (add_nonneg hacc (roundingFee_nonneg q revenue tradeFee))
  · exact roundDown_nonneg q (add_nonneg hfee (roundingFee_nonneg q revenue tradeFee))

theorem step_debit_onGrid (tq bp : Quantum) (acc revenue rawFee : ℚ) :
    OnGrid bp (step tq bp acc revenue rawFee).2 := by
  exact ((onGrid_round bp .down _).add (rebate_onGrid bp acc revenue _)).neg

theorem step_accumulator_nonneg (tq bp : Quantum) (acc revenue rawFee : ℚ) :
    0 ≤ (step tq bp acc revenue rawFee).1 := by
  have hm := min_le_left
    (Rounding.down.apply bp (acc + roundingFee bp revenue (Rounding.up.apply tq rawFee)))
    (Rounding.down.apply bp
      (Rounding.up.apply tq rawFee + roundingFee bp revenue (Rounding.up.apply tq rawFee)))
  have hf := Rounding.down_within bp
    (acc + roundingFee bp revenue (Rounding.up.apply tq rawFee))
  simp only [step, rebate]
  linarith

/-- Each debit is principal plus trade fee plus the change in the accumulator. -/
theorem step_debit_eq (tq bp : Quantum) (acc revenue rawFee : ℚ) :
    (step tq bp acc revenue rawFee).2 =
      -revenue + Rounding.up.apply tq rawFee +
        (step tq bp acc revenue rawFee).1 - acc := by
  simp only [step, roundingFee]
  ring

/-- Without any principal-grid premise, each fill costs at most one quantum of each rounding. -/
theorem step_debit_le (tq bp : Quantum) (acc referenceDebit revenue rawFee : ℚ)
    (hacc : 0 ≤ acc) (hrevenue : -referenceDebit ≤ revenue) (hfee : 0 ≤ rawFee) :
    (step tq bp acc revenue rawFee).2 ≤ referenceDebit + rawFee + tq.val + bp.val := by
  have ht0 := le_trans hfee (Rounding.up_covers tq rawFee)
  have ht := roundUp_lt_add tq rawFee
  have hr := roundingFee_lt bp revenue (Rounding.up.apply tq rawFee)
  have hb := rebate_nonneg bp acc revenue (Rounding.up.apply tq rawFee) hacc ht0
  simp only [roundingFee] at hr
  simp only [step]
  linarith

/-- Principal improvement absorbs any accumulator growth caused by off-grid actual revenue. -/
theorem step_accumulator_sub_improvement_lt (tq bp : Quantum)
    (acc improvement referenceDebit revenue rawFee : ℚ)
    (himprovement : 0 ≤ improvement) (hacc : acc - improvement < bp.val)
    (hprincipal : OnGrid bp referenceDebit) (hrevenue : -referenceDebit ≤ revenue)
    (hfee : 0 ≤ rawFee) :
    (step tq bp acc revenue rawFee).1 -
      (improvement + (referenceDebit + revenue)) < bp.val := by
  let t := Rounding.up.apply tq rawFee
  let c := alignedChange bp revenue t
  let r := roundingFee bp revenue t
  have ht : 0 ≤ t := le_trans hfee (Rounding.up_covers tq rawFee)
  have hdelta : 0 ≤ referenceDebit + revenue := by linarith
  have hc : OnGrid bp c := onGrid_round bp .down _
  have hround : acc + r - Rounding.down.apply bp (acc + r) < bp.val :=
    roundDown_remainder_lt bp (acc + r)
  by_cases hcap : Rounding.down.apply bp (acc + r) ≤ Rounding.down.apply bp (t + r)
  · change acc + r - min (Rounding.down.apply bp (acc + r))
      (Rounding.down.apply bp (t + r)) - _ < bp.val
    rw [min_eq_left hcap]
    linarith
  · have hlower : -referenceDebit - c ≤ t + r := by
      dsimp [r, c, roundingFee]
      linarith
    have hfloor := (hprincipal.neg.sub hc).le_roundDown hlower
    change acc + r - min (Rounding.down.apply bp (acc + r))
      (Rounding.down.apply bp (t + r)) - _ < bp.val
    rw [min_eq_right (le_of_not_ge hcap)]
    dsimp [r, c, roundingFee] at hfloor ⊢
    linarith

theorem runFrom_debit_onGrid (tq bp : Quantum) (acc : ℚ) (fills : List (ℚ × ℚ)) :
    OnGrid bp (runFrom tq bp acc fills).2 := by
  induction fills generalizing acc with
  | nil => exact onGrid_zero bp
  | cons f fs ih =>
    exact (step_debit_onGrid tq bp acc f.1 f.2).add (ih _)

/-- Accumulator changes telescope over any finite sequence, with arbitrary signed revenues. -/
theorem runFrom_debit_eq (tq bp : Quantum) (acc : ℚ) (fills : List (ℚ × ℚ)) :
    (runFrom tq bp acc fills).2 =
      (fills.map fun f => -f.1 + Rounding.up.apply tq f.2).sum +
        (runFrom tq bp acc fills).1 - acc := by
  induction fills generalizing acc with
  | nil => simp [runFrom]
  | cons f fs ih =>
    simp only [runFrom, List.map_cons, List.sum_cons]
    rw [ih, step_debit_eq]
    ring

/-- The per-fill rounding bound sums over the actual stateful transition, without grid premises. -/
theorem runFrom_debit_le_grid_free {ι : Type*} (tq bp : Quantum)
    (revenue rawFee referenceDebit : ι → ℚ) (fills : List ι) (acc : ℚ)
    (hacc : 0 ≤ acc)
    (hfill : ∀ f ∈ fills, 0 ≤ rawFee f ∧ -referenceDebit f ≤ revenue f) :
    (runFrom tq bp acc (fills.map fun f => (revenue f, rawFee f))).2 ≤
      (fills.map fun f => referenceDebit f + rawFee f).sum +
        (fills.length : ℚ) * (tq.val + bp.val) := by
  induction fills generalizing acc with
  | nil => simp [runFrom]
  | cons f fs ih =>
    have hf := hfill f (by simp)
    have hs := step_debit_le tq bp acc (referenceDebit f) (revenue f) (rawFee f)
      hacc hf.2 hf.1
    have hr := ih (step tq bp acc (revenue f) (rawFee f)).1
      (step_accumulator_nonneg tq bp acc (revenue f) (rawFee f))
      (fun x hx => hfill x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      runFrom]
    nlinarith

/-- The existing per-fill balance-rounding fallback applies to arbitrary signed revenues. -/
theorem run_debit_le_grid_free {ι : Type*} (tq bp : Quantum)
    (revenue rawFee referenceDebit : ι → ℚ) (fills : List ι)
    (hfill : ∀ f ∈ fills, 0 ≤ rawFee f ∧ -referenceDebit f ≤ revenue f) :
    (run tq bp (fills.map fun f => (revenue f, rawFee f))).2 ≤
      (fills.map fun f => referenceDebit f + rawFee f).sum +
        (fills.length : ℚ) * (tq.val + bp.val) :=
  runFrom_debit_le_grid_free tq bp revenue rawFee referenceDebit fills 0 (le_refl 0) hfill

private theorem runFrom_accumulator_invariant {ι : Type*} (tq bp : Quantum)
    (revenue rawFee referenceDebit : ι → ℚ) (fills : List ι) (acc improvement : ℚ)
    (hacc0 : 0 ≤ acc) (himprovement : 0 ≤ improvement)
    (hacc : acc - improvement < bp.val)
    (hfill : ∀ f ∈ fills, 0 ≤ rawFee f ∧ -referenceDebit f ≤ revenue f ∧
      OnGrid bp (referenceDebit f)) :
    0 ≤ (runFrom tq bp acc (fills.map fun f => (revenue f, rawFee f))).1 ∧
    (runFrom tq bp acc (fills.map fun f => (revenue f, rawFee f))).1 -
      (improvement + (fills.map fun f => referenceDebit f + revenue f).sum) < bp.val := by
  induction fills generalizing acc improvement with
  | nil => simpa [runFrom] using And.intro hacc0 hacc
  | cons f fs ih =>
    have hf := hfill f (by simp)
    have hnext := step_accumulator_sub_improvement_lt tq bp acc improvement
      (referenceDebit f) (revenue f) (rawFee f) himprovement hacc hf.2.2 hf.2.1 hf.1
    have himprovement' : 0 ≤ improvement + (referenceDebit f + revenue f) := by
      linarith [hf.2.1]
    have hrest := ih (step tq bp acc (revenue f) (rawFee f)).1
      (improvement + (referenceDebit f + revenue f))
      (step_accumulator_nonneg tq bp acc (revenue f) (rawFee f))
      himprovement' hnext (fun x hx => hfill x (by simp [hx]))
    simpa only [List.map_cons, List.sum_cons, runFrom, add_assoc] using hrest

/-- The order accumulator minus cumulative reference-principal improvement stays below `β`. -/
theorem run_accumulator_invariant {ι : Type*} (tq bp : Quantum)
    (revenue rawFee referenceDebit : ι → ℚ) (fills : List ι)
    (hfill : ∀ f ∈ fills, 0 ≤ rawFee f ∧ -referenceDebit f ≤ revenue f ∧
      OnGrid bp (referenceDebit f)) :
    0 ≤ (run tq bp (fills.map fun f => (revenue f, rawFee f))).1 ∧
    (run tq bp (fills.map fun f => (revenue f, rawFee f))).1 -
      (fills.map fun f => referenceDebit f + revenue f).sum < bp.val := by
  simpa [run] using runFrom_accumulator_invariant tq bp revenue rawFee referenceDebit
    fills 0 0 (le_refl 0) (le_refl 0) (by simpa using bp.pos) hfill

/-- Telescoping with an independently chosen reference debit for each fill. -/
theorem run_debit_reference_eq {ι : Type*} (tq bp : Quantum)
    (revenue rawFee referenceDebit : ι → ℚ) (fills : List ι) :
    (run tq bp (fills.map fun f => (revenue f, rawFee f))).2 -
      (fills.map referenceDebit).sum =
    (fills.map fun f => Rounding.up.apply tq (rawFee f)).sum +
      (run tq bp (fills.map fun f => (revenue f, rawFee f))).1 -
      (fills.map fun f => referenceDebit f + revenue f).sum := by
  have hs : (fills.map fun f => -revenue f + Rounding.up.apply tq (rawFee f)).sum +
      (fills.map fun f => referenceDebit f + revenue f).sum =
      (fills.map referenceDebit).sum +
      (fills.map fun f => Rounding.up.apply tq (rawFee f)).sum := by
    induction fills with
    | nil => simp
    | cons f fs ih =>
      simp only [List.map_cons, List.sum_cons]
      linarith
  have ht := runFrom_debit_eq tq bp 0 (fills.map fun f => (revenue f, rawFee f))
  simp only [List.map_map, Function.comp_def, sub_zero] at ht
  change (runFrom tq bp 0 _).2 - _ = _ + (runFrom tq bp 0 _).1 - _
  linarith

/-- A shared accumulator is bounded by grid reference principal and one rounded trade-fee sum.
Actual revenue is required only to dominate the reference revenue; it need not be on-grid.
Applying this theorem to a prefix gives its bound with the same order-zero initial accumulator. -/
theorem run_debit_le {ι : Type*} (tq bp : Quantum)
    (revenue rawFee referenceDebit : ι → ℚ) (fills : List ι)
    (hfill : ∀ f ∈ fills, 0 ≤ rawFee f ∧ -referenceDebit f ≤ revenue f ∧
      OnGrid bp (referenceDebit f)) :
    (run tq bp (fills.map fun f => (revenue f, rawFee f))).2 ≤
      (fills.map referenceDebit).sum + Rounding.up.apply bp
        (fills.map fun f => Rounding.up.apply tq (rawFee f)).sum := by
  have hi := (run_accumulator_invariant tq bp revenue rawFee referenceDebit fills hfill).2
  have he := run_debit_reference_eq tq bp revenue rawFee referenceDebit fills
  have hg := (runFrom_debit_onGrid tq bp 0
    (fills.map fun f => (revenue f, rawFee f))).sub
    (onGrid_sum bp referenceDebit fills fun f hf => (hfill f hf).2.2)
  have hlt : (run tq bp (fills.map fun f => (revenue f, rawFee f))).2 -
      (fills.map referenceDebit).sum <
      (fills.map fun f => Rounding.up.apply tq (rawFee f)).sum + bp.val := by
    linarith
  have h := hg.le_roundUp_of_lt_add hlt
  change (run tq bp _).2 - _ ≤ _ at h
  linarith

/-- On-grid reference principal needs only one balance quantum for the entire order. -/
theorem run_debit_le_with_rounding_slack {ι : Type*} (tq bp : Quantum)
    (revenue rawFee referenceDebit : ι → ℚ) (fills : List ι)
    (hfill : ∀ f ∈ fills, 0 ≤ rawFee f ∧ -referenceDebit f ≤ revenue f ∧
      OnGrid bp (referenceDebit f)) :
    (run tq bp (fills.map fun f => (revenue f, rawFee f))).2 ≤
      (fills.map fun f => referenceDebit f + rawFee f).sum +
        (fills.length : ℚ) * tq.val + bp.val := by
  have h := run_debit_le tq bp revenue rawFee referenceDebit fills hfill
  have ht := sum_roundUp_le tq rawFee fills
  have hb := (roundUp_lt_add bp
    (fills.map fun f => Rounding.up.apply tq (rawFee f)).sum).le
  rw [List.sum_map_add]
  linarith

/-- Every execution prefix obeys the same order-accumulator bound. -/
theorem run_prefix_debit_le {ι : Type*} (tq bp : Quantum)
    (revenue rawFee referenceDebit : ι → ℚ) (fills : List ι) (n : ℕ)
    (hfill : ∀ f ∈ fills, 0 ≤ rawFee f ∧ -referenceDebit f ≤ revenue f ∧
      OnGrid bp (referenceDebit f)) :
    (run tq bp ((fills.take n).map fun f => (revenue f, rawFee f))).2 ≤
      ((fills.take n).map referenceDebit).sum + Rounding.up.apply bp
        ((fills.take n).map fun f => Rounding.up.apply tq (rawFee f)).sum :=
  run_debit_le tq bp revenue rawFee referenceDebit (fills.take n)
    (fun f hf => hfill f (List.mem_of_mem_take hf))

/-- With exact grid principal, the dominance bound is an identity, for arbitrary raw fees. -/
theorem run_debit_eq {ι : Type*} (tq bp : Quantum)
    (revenue rawFee : ι → ℚ) (fills : List ι)
    (hfill : ∀ f ∈ fills, 0 ≤ rawFee f ∧ OnGrid bp (-revenue f)) :
    (run tq bp (fills.map fun f => (revenue f, rawFee f))).2 =
      (fills.map fun f => -revenue f).sum + Rounding.up.apply bp
        (fills.map fun f => Rounding.up.apply tq (rawFee f)).sum := by
  have hf : ∀ f ∈ fills, 0 ≤ rawFee f ∧ -(-revenue f) ≤ revenue f ∧
      OnGrid bp (-revenue f) := by
    intro f h
    exact ⟨(hfill f h).1, by simp, (hfill f h).2⟩
  have hu := run_debit_le tq bp revenue rawFee (fun f => -revenue f) fills hf
  have ha := (run_accumulator_invariant tq bp revenue rawFee (fun f => -revenue f)
    fills hf).1
  have he := run_debit_reference_eq tq bp revenue rawFee (fun f => -revenue f) fills
  have hz : (fills.map fun f => -revenue f + revenue f).sum = 0 := by simp
  rw [hz, sub_zero] at he
  have hg := (runFrom_debit_onGrid tq bp 0
    (fills.map fun f => (revenue f, rawFee f))).sub
    (onGrid_sum bp (fun f => -revenue f) fills fun f h => (hfill f h).2)
  have hl : (fills.map fun f => Rounding.up.apply tq (rawFee f)).sum ≤
      (run tq bp (fills.map fun f => (revenue f, rawFee f))).2 -
        (fills.map fun f => -revenue f).sum := by
    linarith
  have h := hg.roundUp_le hl
  change _ ≤ (run tq bp _).2 - _ at h
  linarith

end SemArb.World.FeeAccumulator
