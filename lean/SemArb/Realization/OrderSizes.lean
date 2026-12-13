import SemArb.Realization.Numbers

/-!
# Complete native order-size ranges

Lot, order quantity and depth share one native unit. Quote size uses
both the multiplier and the order's own limit. Both inequalities are
closed on each side and apply to submitted orders, independently of how
they may fill.
-/

set_option autoImplicit false
namespace SemArb.Realization.OrderSizes

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact SemArb.Realization.Numbers

def Below (b : opt.Opt num.Q) (x : ℚ) : Prop :=
  match b with
  | .None => True
  | .Some y => x ≤ absQ y

def BoundWF : opt.Opt num.Q → Prop
  | .None => True
  | .Some y => QWF y

def limbs : opt.Opt num.Q → Nat
  | .None => 0
  | .Some y => qLimbs y

private theorem cap_lots_spec (previous : num.Q) (b : opt.Opt num.Q) (u : num.PosQ)
    (hp : QWF previous) (hb : BoundWF b) (hu : PosQWF u)
    (h : 2 * (qLimbs previous + limbs b + posQLimbs u) + 2 < Usize.max) :
    funding.cap_lots previous b u ⦃ q =>
      QWF q ∧ qLimbs q ≤ max (qLimbs previous) (limbs b + posQLimbs u) ∧
      ∀ x : ℚ, x ≤ absQ q ↔ x ≤ absQ previous ∧ Below b (x * absPosQ u) ⦄ := by
  unfold funding.cap_lots
  cases b with
  | None =>
    rw [q_clone_eq, spec_ok]
    exact ⟨hp, le_max_left _ _, by simp [Below]⟩
  | Some y =>
    simp only [limbs] at h ⊢
    apply WP.spec_bind (q_over_spec y .Pos u hb hu (by omega))
    rintro n ⟨en, hn, sn⟩
    refine spec_mono (q_min_spec previous n hp hn (by omega)) ?_
    rintro q ⟨eq, hq, sq⟩
    refine ⟨hq, by omega, ?_⟩
    intro x
    simp only [Below, eq, le_min_iff, en, absSignQ, one_mul, le_div_iff₀ (absPosQ_pos u hu)]

structure LimitsWF (s : funding.SizeLimits) : Prop where
  base : QWF s.base_minimum
  quote : QWF s.quote_minimum
  highBase : BoundWF s.base_maximum
  highQuote : BoundWF s.quote_maximum

def width (s : funding.SizeLimits) : Nat :=
  qLimbs s.base_minimum + qLimbs s.quote_minimum + limbs s.base_maximum + limbs s.quote_maximum

def Feasible (s : funding.SizeLimits) (lot units price depth : ℚ) (n : ℤ) : Prop :=
  let quote := lot * units * price
  ((1 ≤ (n : ℚ) ∧ absQ s.base_minimum ≤ n * lot) ∧ absQ s.quote_minimum ≤ n * quote) ∧
  (((n : ℚ) * lot ≤ depth ∧ Below s.base_maximum (n * lot)) ∧
    Below s.quote_maximum (n * quote))

/-- Two directions matter. Every admitted size is legal, and every legal
    positive order on the grid is present, even if the interval is empty. -/
theorem order_lots_spec (s : funding.SizeLimits) (lot units price : num.PosQ) (depth : num.Q)
    (hs : LimitsWF s) (hl : PosQWF lot) (hu : PosQWF units) (hp : PosQWF price)
    (hd : QWF depth)
    (cap : 4 * (width s + posQLimbs lot + posQLimbs units + posQLimbs price + qLimbs depth)
      + 16 < Usize.max) :
    funding.order_lots s lot units price depth ⦃ range =>
      QWF range.first ∧ QWF range.last ∧ ∀ n : ℤ,
        (absQ range.first ≤ n ∧ (n : ℚ) ≤ absQ range.last) ↔
        Feasible s (absPosQ lot) (absPosQ units) (absPosQ price) (absQ depth) n ⦄ := by
  unfold width at cap
  unfold funding.order_lots
  apply WP.spec_bind (posQ_times_spec lot units hl hu (by omega))
  rintro base ⟨hb, eb, sb⟩
  apply WP.spec_bind (posQ_times_spec base price hb hp (by omega))
  rintro quote ⟨hq, eq, sq⟩
  apply WP.spec_bind q_one_spec
  rintro one ⟨eo, ho, so⟩
  apply WP.spec_bind (q_over_spec s.base_minimum .Pos lot hs.base hl (by omega))
  rintro lowBase ⟨elb, hlb, slb⟩
  apply WP.spec_bind (q_max_spec one lowBase ho hlb (by omega))
  rintro minBase ⟨emb, hmb, smb⟩
  apply WP.spec_bind (q_over_spec s.quote_minimum .Pos quote hs.quote hq (by omega))
  rintro lowQuote ⟨elq, hlq, slq⟩
  apply WP.spec_bind (q_max_spec minBase lowQuote hmb hlq (by omega))
  rintro lo ⟨elo, hlo, slo⟩
  apply WP.spec_bind (q_over_spec depth .Pos lot hd hl (by omega))
  rintro lots ⟨ed, h, sd⟩
  apply WP.spec_bind (cap_lots_spec lots s.base_maximum lot h hs.highBase hl (by omega))
  rintro b ⟨wf, lim, bound⟩
  apply WP.spec_bind (cap_lots_spec b s.quote_maximum quote wf hs.highQuote hq (by omega))
  rintro hi ⟨hhi, shi, upper⟩
  apply WP.spec_bind posQ_one_spec
  rintro unit ⟨hw, ew, sw⟩
  apply WP.spec_bind (rounding_apply_spec .Up unit lo hw hlo (by omega))
  rintro first ⟨ef, hf, _⟩
  apply WP.spec_bind (rounding_apply_spec .Down unit hi hw hhi (by omega))
  rintro last ⟨el, hl', _⟩
  rw [spec_ok]
  refine ⟨hf, hl', ?_⟩
  intro n
  change (absQ first ≤ (n : ℚ) ∧ (n : ℚ) ≤ absQ last) ↔ _
  simp only [ef, el, absRounding, absQuantum, SemArb.World.Rounding.apply,
    SemArb.World.Rounding.steps, ew, div_one, one_mul, Int.cast_le, Int.ceil_le,
    Int.le_floor, elo, emb, eo, elb, elq, absSignQ, max_le_iff, upper, bound, ed,
    div_le_iff₀ (absPosQ_pos lot hl), div_le_iff₀ (absPosQ_pos quote hq),
    le_div_iff₀ (absPosQ_pos lot hl)]
  rw [eq, eb]
  rfl

end SemArb.Realization.OrderSizes
