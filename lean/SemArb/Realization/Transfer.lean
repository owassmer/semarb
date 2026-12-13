import SemArb.Realization.OrderDebit
import SemArb.Realization.StructuralEquality

/-!
# Conversion on a native lot lattice

A lot exchanges a fixed amount of one unit for a fixed amount of a
second. At each step the preceding credit must already be available.
Forward projection takes the greatest affordable count. Backward
projection takes the least count that will fund the next obligation.
The dual certificate covers every closed walk, of any length.
-/

set_option autoImplicit false

namespace SemArb.Realization.Transfer

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact SemArb.Realization.Numbers
open SemArb.Realization.Funding SemArb.Realization.StructuralEquality
open exact.funding.transfer

structure WF (c : Conversion) : Prop where
  first : QWF c.lots.first
  last : QWF c.lots.last
  spend : PosQWF c.spend
  receive : PosQWF c.receive

def width (c : Conversion) : Nat :=
  qLimbs c.lots.first + qLimbs c.lots.last + posQLimbs c.spend + posQLimbs c.receive

def Fits (range : funding.LotRange) (lots : ℚ) : Prop :=
  absQ range.first ≤ lots ∧ lots ≤ absQ range.last ∧ ∃ n : ℤ, lots = n

def Valid (c : Conversion) : Prop :=
  0 < absQ c.lots.first ∧ Fits c.lots (absQ c.lots.first) ∧ Fits c.lots (absQ c.lots.last)

theorem contains_spec (range : funding.LotRange) (lots : num.Q)
    (hf : QWF range.first) (hl : QWF range.last) (hq : QWF lots)
    (hcap : 2 * (qLimbs range.first + qLimbs range.last + qLimbs lots) + 4 < Usize.max) :
    funding.LotRange.contains range lots ⦃ b => b = true ↔ Fits range (absQ lots) ⦄ := by
  unfold funding.LotRange.contains Fits
  apply WP.spec_bind (funding_le_q_spec range.first lots hf hq (by omega))
  intro low hlo
  by_cases l : low = true
  · rw [ite_eq_left l]
    apply WP.spec_bind (funding_le_q_spec lots range.last hq hl (by omega))
    intro high hhi
    by_cases h : high = true
    · rw [ite_eq_left h]
      apply WP.spec_bind (q_floored_spec lots hq (by omega))
      rintro fl ⟨_, _, part, _⟩
      refine spec_mono (funding_on_whole_spec fl.part) ?_
      intro b whole
      simp only [whole, hlo.mp l, hhi.mp h, true_and]
      constructor
      · intro hw
        rw [hw] at part
        exact ⟨⌊absQ lots⌋, sub_eq_zero.mp part⟩
      · rintro ⟨n, hn⟩
        rw [hn, Int.floor_intCast, sub_self] at part
        cases hp : fl.part with
        | Whole => rfl
        | UnderHalf | Half | OverHalf =>
          rw [hp] at part
          simp only [PartSpec] at part
          linarith
    · rw [ite_eq_right h, spec_ok]
      simp [mt hhi.mpr h]
  · rw [ite_eq_right l, spec_ok]
    simp [mt hlo.mpr l]

theorem valid_spec (c : Conversion) (wf : WF c)
    (cap : 4 * width c + 4 < Usize.max) :
    Conversion.valid c ⦃ b => b = true ↔ Valid c ⦄ := by
  unfold width at cap
  unfold Conversion.valid Valid
  apply WP.spec_bind (q_is_positive_spec c.lots.first wf.first)
  intro pos hp
  by_cases p : pos = true
  · rw [ite_eq_left p]
    apply WP.spec_bind (contains_spec c.lots c.lots.first wf.first wf.last wf.first (by omega))
    intro lo hl
    by_cases l : lo = true
    · rw [ite_eq_left l]
      simp only [hp.mp p, hl.mp l, true_and]
      exact contains_spec c.lots c.lots.last wf.first wf.last wf.last (by omega)
    · rw [ite_eq_right l, spec_ok]
      simp [mt hl.mpr l]
  · rw [ite_eq_right p, spec_ok]
    simp [mt hp.mpr p]

def Posts (c : Conversion) (n : ℚ) (m : Movement) : Prop :=
  Valid c ∧ Fits c.lots n ∧ QWF m.lots ∧ absQ m.lots = n ∧
    QWF m.paid ∧ absQ m.paid = n * absPosQ c.spend ∧
    QWF m.delivered ∧ absQ m.delivered = n * absPosQ c.receive

def At (c : Conversion) (n : ℚ) : opt.Opt Movement → Prop
  | .None => ¬(Valid c ∧ Fits c.lots n)
  | .Some m => Posts c n m

theorem at_spec (c : Conversion) (lots : num.Q) (wf : WF c) (hq : QWF lots)
    (cap : 4 * (width c + qLimbs lots) + 4 < Usize.max) :
    Conversion.at c lots ⦃ r => At c (absQ lots) r ⦄ := by
  unfold Conversion.at
  apply WP.spec_bind (valid_spec c wf (by omega))
  unfold width at cap
  intro valid hv
  by_cases v : valid = true
  · rw [ite_eq_left v]
    apply WP.spec_bind (contains_spec c.lots lots wf.first wf.last hq (by omega))
    intro fits hf
    by_cases f : fits = true
    · rw [ite_eq_left f, q_clone_eq, ok_bind]
      apply WP.spec_bind (posQ_to_q_spec c.spend wf.spend)
      rintro cost ⟨ec, hc, sc⟩
      apply WP.spec_bind (q_mul_spec lots cost hq hc (by omega))
      rintro debit ⟨ed, hd, _⟩
      apply WP.spec_bind (posQ_to_q_spec c.receive wf.receive)
      rintro income ⟨ei, hi, si⟩
      apply WP.spec_bind (q_mul_spec lots income hq hi (by omega))
      rintro credit ⟨ek, hk, _⟩
      rw [spec_ok]
      exact ⟨hv.mp v, hf.mp f, hq, rfl, hd, by rw [← ec]; exact ed,
        hk, by rw [← ei]; exact ek⟩
    · rw [ite_eq_right f, spec_ok]
      exact fun h => f (hf.mpr h.2)
  · rw [ite_eq_right v, spec_ok]
    exact fun h => v (hv.mpr h.1)

def forward (c : Conversion) (cash : ℚ) : ℚ :=
  min (⌊cash / absPosQ c.spend⌋ : ℤ) (absQ c.lots.last)

def backward (c : Conversion) (target : ℚ) : ℚ :=
  max (⌈target / absPosQ c.receive⌉ : ℤ) (absQ c.lots.first)

theorem through_spec (c : Conversion) (cash : num.Q) (wf : WF c) (hq : QWF cash)
    (cap : 8 * (width c + qLimbs cash) + 32 < Usize.max) :
    Conversion.through c cash ⦃ r => At c (forward c (absQ cash)) r ⦄ := by
  unfold width at cap
  unfold Conversion.through
  apply WP.spec_bind (q_over_spec cash .Pos c.spend hq wf.spend (by omega))
  rintro n ⟨en, hn, sn⟩
  apply WP.spec_bind posQ_one_spec
  rintro one ⟨ho, eo, so⟩
  apply WP.spec_bind (rounding_apply_spec .Down one n ho hn (by omega))
  rintro k ⟨ek, hk, sk⟩
  apply WP.spec_bind (q_min_spec k c.lots.last hk wf.last (by omega))
  rintro q ⟨eq, hq', sq⟩
  have value : absQ q = forward c (absQ cash) := by
    simp only [eq, ek, absRounding, absQuantum, SemArb.World.Rounding.apply,
      SemArb.World.Rounding.steps, eo, en, absSignQ, one_mul, div_one, forward]
  rw [← value]
  exact at_spec c q wf hq' (by unfold width; omega)

theorem require_spec (c : Conversion) (target : num.Q) (wf : WF c) (hq : QWF target)
    (cap : 8 * (width c + qLimbs target) + 32 < Usize.max) :
    Conversion.require c target ⦃ r =>
      if absQ target < 0 then r = .None else At c (backward c (absQ target)) r ⦄ := by
  unfold width at cap
  unfold Conversion.require
  apply WP.spec_bind (q_is_negative_spec target hq)
  intro neg hn
  by_cases h : neg = true
  · rw [ite_eq_left h, spec_ok, ite_eq_left (hn.mp h)]
  rw [ite_eq_right h]
  apply WP.spec_bind (q_over_spec target .Pos c.receive hq wf.receive (by omega))
  rintro n ⟨en, wfN, sn⟩
  apply WP.spec_bind posQ_one_spec
  rintro one ⟨ho, eo, so⟩
  apply WP.spec_bind (rounding_apply_spec .Up one n ho wfN (by omega))
  rintro k ⟨ek, hk, sk⟩
  apply WP.spec_bind (q_max_spec k c.lots.first hk wf.first (by omega))
  rintro q ⟨eq, hq', sq⟩
  have value : absQ q = backward c (absQ target) := by
    simp only [eq, ek, absRounding, absQuantum, SemArb.World.Rounding.apply,
      SemArb.World.Rounding.steps, eo, en, absSignQ, one_mul, div_one, backward]
  simp only [mt hn.mpr h, ↓reduceIte, ← value]
  exact at_spec c q wf hq' (by unfold width; omega)

/-- The interval, with both endpoints included, answers every pair
of a predecessor budget and a successor requirement exactly. -/
theorem feasible_iff (c : Conversion) (wf : WF c) (cash target : ℚ) (n : ℤ) :
    (Fits c.lots n ∧ (n : ℚ) * absPosQ c.spend ≤ cash ∧
      target ≤ (n : ℚ) * absPosQ c.receive) ↔
    (backward c target ≤ n ∧ (n : ℚ) ≤ forward c cash) := by
  have whole : ∃ k : ℤ, (n : ℚ) = k := ⟨n, rfl⟩
  simp only [Fits, whole, forward, backward, le_min_iff, max_le_iff,
    Int.cast_le, Int.le_floor, Int.ceil_le, le_div_iff₀ (absPosQ_pos c.spend wf.spend),
    div_le_iff₀ (absPosQ_pos c.receive wf.receive)]
  tauto

def strictUpper (c : Conversion) (cash : ℚ) : ℚ :=
  min ((⌈cash / absPosQ c.spend⌉ : ℤ) - (1 : ℚ)) (absQ c.lots.last)

def strictLower (c : Conversion) (target : ℚ) : ℚ :=
  max ((⌊target / absPosQ c.receive⌋ : ℤ) + (1 : ℚ)) (absQ c.lots.first)

theorem below_spec (c : Conversion) (cash : num.Q) (wf : WF c) (hq : QWF cash)
    (cap : 16 * (width c + qLimbs cash) + 64 < Usize.max) :
    Conversion.below c cash ⦃ r => At c (strictUpper c (absQ cash)) r ⦄ := by
  unfold width at cap
  unfold Conversion.below
  apply WP.spec_bind (q_over_spec cash .Pos c.spend hq wf.spend (by omega))
  rintro n ⟨en, hn, sn⟩
  apply WP.spec_bind posQ_one_spec
  rintro one ⟨ho, eo, so⟩
  apply WP.spec_bind (rounding_apply_spec .Up one n ho hn (by omega))
  rintro k ⟨ek, hk, sk⟩
  apply WP.spec_bind q_one_spec
  rintro unit ⟨eu, hu, su⟩
  apply WP.spec_bind (q_sub_spec k unit hk hu (by omega))
  rintro count ⟨ec, hc, sc⟩
  apply WP.spec_bind (q_min_spec count c.lots.last hc wf.last (by omega))
  rintro q ⟨eq, hq', sq⟩
  have value : absQ q = strictUpper c (absQ cash) := by
    simp only [eq, ec, eu, ek, absRounding, absQuantum, SemArb.World.Rounding.apply,
      SemArb.World.Rounding.steps, eo, en, absSignQ, one_mul, div_one, strictUpper]
  rw [← value]
  exact at_spec c q wf hq' (by unfold width; omega)

theorem above_spec (c : Conversion) (target : num.Q) (wf : WF c) (hq : QWF target)
    (cap : 16 * (width c + qLimbs target) + 64 < Usize.max) :
    Conversion.above c target ⦃ r =>
      if absQ target < 0 then r = .None else At c (strictLower c (absQ target)) r ⦄ := by
  unfold width at cap
  unfold Conversion.above
  apply WP.spec_bind (q_is_negative_spec target hq)
  intro neg hn
  by_cases h : neg = true
  · rw [ite_eq_left h, spec_ok, ite_eq_left (hn.mp h)]
  rw [ite_eq_right h]
  apply WP.spec_bind (q_over_spec target .Pos c.receive hq wf.receive (by omega))
  rintro n ⟨en, wfN, sn⟩
  apply WP.spec_bind posQ_one_spec
  rintro one ⟨ho, eo, so⟩
  apply WP.spec_bind (rounding_apply_spec .Down one n ho wfN (by omega))
  rintro k ⟨ek, hk, sk⟩
  apply WP.spec_bind q_one_spec
  rintro unit ⟨eu, hu, su⟩
  apply WP.spec_bind (q_add_spec k unit hk hu (by omega))
  rintro count ⟨ec, hc, sc⟩
  apply WP.spec_bind (q_max_spec count c.lots.first hc wf.first (by omega))
  rintro q ⟨eq, hq', sq⟩
  have value : absQ q = strictLower c (absQ target) := by
    simp only [eq, ec, eu, ek, absRounding, absQuantum, SemArb.World.Rounding.apply,
      SemArb.World.Rounding.steps, eo, en, absSignQ, one_mul, div_one, strictLower]
  simp only [mt hn.mpr h, ↓reduceIte, ← value]
  exact at_spec c q wf hq' (by unfold width; omega)

/-- At a right limit exact equality on a fee-sensitive transfer fails,
even if rounding the charge to a displayed decimal would leave a tie. -/
theorem strict_feasible_iff (c : Conversion) (wf : WF c) (cash target : ℚ) (n : ℤ) :
    (Fits c.lots n ∧ (n : ℚ) * absPosQ c.spend < cash ∧
      target < (n : ℚ) * absPosQ c.receive) ↔
    (strictLower c target ≤ n ∧ (n : ℚ) ≤ strictUpper c cash) := by
  have whole : ∃ k : ℤ, (n : ℚ) = k := ⟨n, rfl⟩
  have hi (x : ℚ) : (n : ℚ) ≤ (⌈x⌉ : ℤ) - (1 : ℚ) ↔ (n : ℚ) < x := by
    rw [le_sub_iff_add_le, ← Int.cast_one (R := ℚ), ← Int.cast_add, Int.cast_le,
      Int.add_one_le_iff, Int.lt_ceil]
  have lo (x : ℚ) : (⌊x⌋ : ℤ) + (1 : ℚ) ≤ n ↔ x < (n : ℚ) := by
    rw [← Int.cast_one (R := ℚ), ← Int.cast_add, Int.cast_le, Int.add_one_le_iff,
      Int.floor_lt]
  simp only [Fits, whole, strictUpper, strictLower, le_min_iff, max_le_iff, hi, lo,
    lt_div_iff₀ (absPosQ_pos c.spend wf.spend), div_lt_iff₀ (absPosQ_pos c.receive wf.receive)]
  tauto

private theorem movement_eq_spec (a b : Movement) :
    Movement.Insts.CoreCmpPartialEqMovement.eq a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold Movement.Insts.CoreCmpPartialEqMovement.eq
  apply WP.spec_bind (q_eq_spec a.lots b.lots)
  intro same hs
  by_cases l : same = true
  · rw [ite_eq_left l]
    apply WP.spec_bind (q_eq_spec a.paid b.paid)
    intro paid hp
    by_cases p : paid = true
    · rw [ite_eq_left p]
      refine spec_mono (q_eq_spec a.delivered b.delivered) ?_
      intro result hr
      rw [hr]
      have hl := hs.mp l
      have he := hp.mp p
      cases a
      cases b
      simp_all
    · rw [ite_eq_right p, spec_ok]
      exact iff_of_false Bool.false_ne_true (fun h => p (hp.mpr (congrArg Movement.paid h)))
  · rw [ite_eq_right l, spec_ok]
    exact iff_of_false Bool.false_ne_true (fun h => l (hs.mpr (congrArg Movement.lots h)))

theorem within_spec (c : Conversion) (cash target : num.Q) (m : Movement)
    (r : opt.Opt Movement) (h : Conversion.at c m.lots = ok r)
    (hc : QWF cash) (ht : QWF target) (hp : QWF m.paid) (hd : QWF m.delivered)
    (cap : 2 * (qLimbs cash + qLimbs target + qLimbs m.paid + qLimbs m.delivered)
      + 4 < Usize.max) :
    Conversion.within c cash m target ⦃ b => b = true ↔
      absQ m.paid ≤ absQ cash ∧ absQ target ≤ absQ m.delivered ∧ r = .Some m ⦄ := by
  unfold Conversion.within
  apply WP.spec_bind (funding_le_q_spec m.paid cash hp hc (by omega))
  intro paid okPaid
  by_cases p : paid = true
  · rw [ite_eq_left p]
    apply WP.spec_bind (funding_le_q_spec target m.delivered ht hd (by omega))
    intro funded okFunded
    by_cases f : funded = true
    · rw [ite_eq_left f, h, ok_bind]
      cases r with
      | None => simp [spec_ok]
      | Some actual =>
        simp only [okPaid.mp p, okFunded.mp f, true_and, opt.Opt.Some.injEq]
        exact movement_eq_spec actual m
    · rw [ite_eq_right f, spec_ok]
      simp [mt okFunded.mpr f]
  · rw [ite_eq_right p, spec_ok]
    simp [mt okPaid.mpr p]

def factor (side : schema.Side) (f : ℚ) : ℚ :=
  match side with
  | .Buy => 1 + f
  | .Sell => 1 - f

def Charged (c : Conversion) (side : schema.Side) (f : ℚ) : opt.Opt Conversion → Prop
  | .None => f < 0 ∨ factor side f ≤ 0
  | .Some x => 0 ≤ f ∧ 0 < factor side f ∧ WF x ∧ x.lots = c.lots ∧
    match side with
    | .Buy => absPosQ x.spend = absPosQ c.spend * (1 + f) ∧ x.receive = c.receive
    | .Sell => x.spend = c.spend ∧ absPosQ x.receive = absPosQ c.receive * (1 - f)

private theorem coefficient_spec (side : schema.Side) (r : num.Q) (hr : QWF r)
    (cap : 2 * qLimbs r + 8 < Usize.max) :
    (match side with
      | .Buy => do let one ← num.Q.one; num.Q.add one r
      | .Sell => do let one ← num.Q.one; num.Q.sub one r)
    ⦃ t => absQ t = factor side (absQ r) ∧ QWF t ∧ qLimbs t ≤ qLimbs r + 2 ⦄ := by
  cases side
  · apply WP.spec_bind q_one_spec
    rintro one ⟨eo, ho, so⟩
    refine spec_mono (q_add_spec one r ho hr (by omega)) ?_
    rintro t ⟨et, ht, st⟩
    exact ⟨by rw [et, eo]; rfl, ht, by omega⟩
  · apply WP.spec_bind q_one_spec
    rintro one ⟨eo, ho, so⟩
    refine spec_mono (q_sub_spec one r ho hr (by omega)) ?_
    rintro t ⟨et, ht, st⟩
    exact ⟨by rw [et, eo]; rfl, ht, by omega⟩

private theorem clone_range (range : funding.LotRange) :
    funding.LotRange.Insts.CoreCloneClone.clone range = ok range := by
  simp [funding.LotRange.Insts.CoreCloneClone.clone, q_clone_eq]

theorem charged_spec (c : Conversion) (side : schema.Side) (r : num.Q)
    (wf : WF c) (hr : QWF r) (cap : 4 * (width c + qLimbs r) + 16 < Usize.max) :
    Conversion.charged c side r ⦃ x => Charged c side (absQ r) x ⦄ := by
  unfold width at cap
  unfold Conversion.charged
  apply WP.spec_bind (q_is_negative_spec r hr)
  intro neg hn
  by_cases h : neg = true
  · rw [ite_eq_left h, spec_ok]
    exact Or.inl (hn.mp h)
  rw [ite_eq_right h]
  have nonneg := le_of_not_gt (mt hn.mpr h)
  apply WP.spec_bind (coefficient_spec side r hr (by omega))
  rintro t ⟨et, ht, st⟩
  cases t with
  | Zero =>
    rw [spec_ok]
    exact Or.inr (le_of_eq et.symm)
  | Of sign size =>
    have pos := absPosQ_pos size ht
    change posQLimbs size ≤ _ at st
    cases sign with
    | Neg =>
      rw [spec_ok]
      change -1 * absPosQ size = factor side (absQ r) at et
      exact Or.inr (by linarith)
    | Pos =>
      change 1 * absPosQ size = factor side (absQ r) at et
      rw [one_mul] at et
      have positive := et ▸ pos
      cases side with
      | Buy =>
        have pair :
            (do let a ← num.PosQ.times c.spend size
                let b ← num.PosQ.Insts.CoreCloneClone.clone c.receive
                ok (a, b)) ⦃ z => PosQWF z.1 ∧
                  absPosQ z.1 = absPosQ c.spend * (1 + absQ r) ∧ z.2 = c.receive ⦄ := by
          apply WP.spec_bind (posQ_times_spec c.spend size wf.spend ht (by omega))
          rintro q ⟨hq, eq, _⟩
          rw [posQ_clone_eq, ok_bind, spec_ok]
          exact ⟨hq, by simpa only [et, factor] using eq, rfl⟩
        apply WP.spec_bind pair
        rintro ⟨a,b⟩ ⟨ha, ea, hb⟩
        change b = c.receive at hb
        subst b
        change (do
          let lr ← funding.LotRange.Insts.CoreCloneClone.clone c.lots
          ok (opt.Opt.Some ({ spend := a, receive := c.receive, lots := lr } : Conversion)))
          ⦃ x => Charged c .Buy (absQ r) x ⦄
        rw [clone_range, ok_bind, spec_ok]
        exact ⟨nonneg, positive, ⟨wf.first, wf.last, ha, wf.receive⟩, rfl, ea, rfl⟩
      | Sell =>
        have pair :
            (do let a ← num.PosQ.Insts.CoreCloneClone.clone c.spend
                let b ← num.PosQ.times c.receive size
                ok (a, b)) ⦃ z => z.1 = c.spend ∧ PosQWF z.2 ∧
                  absPosQ z.2 = absPosQ c.receive * (1 - absQ r) ⦄ := by
          rw [posQ_clone_eq, ok_bind]
          apply WP.spec_bind (posQ_times_spec c.receive size wf.receive ht (by omega))
          rintro q ⟨hq, eq, _⟩
          rw [spec_ok]
          exact ⟨rfl, hq, by simpa only [et, factor] using eq⟩
        apply WP.spec_bind pair
        rintro ⟨a,b⟩ ⟨ha, hb, eb⟩
        change a = c.spend at ha
        subst a
        change (do
          let lr ← funding.LotRange.Insts.CoreCloneClone.clone c.lots
          ok (opt.Opt.Some ({ spend := c.spend, receive := b, lots := lr } : Conversion)))
          ⦃ x => Charged c .Sell (absQ r) x ⦄
        rw [clone_range, ok_bind, spec_ok]
        exact ⟨nonneg, positive, ⟨wf.first, wf.last, wf.spend, hb⟩, rfl, rfl, eb⟩

variable {V : Type}

/-- Concatenation of edges satisfying the checked dual inequalities.
The vertex can include its custodian. Repeated vertices and shared
resources are allowed in this relaxation. -/
inductive Walk (p : V → ℚ) (P : ℚ) (k : ℕ) : V → V → ℚ → ℕ → Prop
  | stay (u : V) : Walk p P k u u 1 0
  | step {u v w : V} {r R : ℚ} {n : ℕ}
      (nonneg : 0 ≤ r) (edge : p u * r ^ k ≤ P * p v)
      (tail : Walk p P k v w R n) : Walk p P k u w (r * R) (n + 1)

theorem walk_bound {p : V → ℚ} {P : ℚ} {k n : ℕ} {u v : V} {R : ℚ}
    (hP : 0 ≤ P) (walk : Walk p P k u v R n) :
    0 ≤ R ∧ p u * R ^ k ≤ P ^ n * p v := by
  induction walk with
  | stay u => simp
  | @step u v w r R n nonneg edge _ ih =>
    refine ⟨mul_nonneg nonneg ih.1, ?_⟩
    calc
      p u * (r * R) ^ k = (p u * r ^ k) * R ^ k := by rw [mul_pow, mul_assoc]
      _ ≤ (P * p v) * R ^ k := mul_le_mul_of_nonneg_right edge (pow_nonneg ih.1 _)
      _ = P * (p v * R ^ k) := mul_assoc _ _ _
      _ ≤ P * (P ^ n * p w) := mul_le_mul_of_nonneg_left ih.2 hP
      _ = P ^ (n + 1) * p w := by rw [pow_succ]; ring

theorem circuit_bound {p : V → ℚ} {P : ℚ} {k n : ℕ} {u : V} {R : ℚ}
    (hP : 0 ≤ P) (hu : 0 < p u) (walk : Walk p P k u u R n) :
    R ^ k ≤ P ^ n := by
  have bound := (walk_bound hP walk).2
  rw [mul_comm (p u)] at bound
  exact le_of_mul_le_mul_right bound hu

variable {E : Type} [DecidableEq E]

/-- The two directions of a physical book can share the same key.
Consuming that key twice would invalidate the dual bound. -/
inductive Route (price : V → ℚ) (d : E → ℚ) : V → V → ℚ → Finset E → Prop
  | done (v : V) : Route price d v v 1 ∅
  | step {u v w : V} {e : E} {r R : ℚ} {s : Finset E}
      (nonneg : 0 ≤ r) (edge : r * price v ≤ d e * price u)
      (fresh : e ∉ s) (tail : Route price d v w R s) :
      Route price d u w (r * R) (insert e s)

theorem route_bound {price : V → ℚ} {d : E → ℚ} {u v : V} {R : ℚ} {s : Finset E}
    (hd : ∀ e, 1 ≤ d e) (route : Route price d u v R s) :
    R * price v ≤ (∏ e ∈ s, d e) * price u := by
  induction route with
  | done _ => simp
  | @step u v w e r R s nonneg edge fresh _ ih =>
    have hprod : 0 ≤ ∏ j ∈ s, d j := Finset.prod_nonneg (fun j _ => le_trans zero_le_one (hd j))
    rw [Finset.prod_insert fresh]
    calc
      r * R * price w = r * (R * price w) := by ring
      _ ≤ r * ((∏ j ∈ s, d j) * price v) := mul_le_mul_of_nonneg_left ih nonneg
      _ = (∏ j ∈ s, d j) * (r * price v) := by ring
      _ ≤ (∏ j ∈ s, d j) * (d e * price u) := mul_le_mul_of_nonneg_left edge hprod
      _ = d e * (∏ j ∈ s, d j) * price u := by ring

theorem suffix_bound {price : V → ℚ} {d : E → ℚ} {u v : V} {R : ℚ}
    {s remaining : Finset E} (hd : ∀ e, 1 ≤ d e) (hu : 0 ≤ price u) (hv : price v = 1)
    (route : Route price d u v R s) (cover : s ⊆ remaining) :
    R ≤ (∏ e ∈ remaining, d e) * price u := by
  have h := route_bound hd route
  rw [hv, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod_of_subset_of_one_le₀ cover
      (fun i _ => le_trans zero_le_one (hd i)) (fun i _ _ => hd i)) hu)

end SemArb.Realization.Transfer
