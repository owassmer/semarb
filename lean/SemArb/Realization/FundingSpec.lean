import SemArb.Realization.Numbers
import SemArb.World.BinaryFeeBounds
import SemArb.World.FeeAccumulator

/-!
# Realization.FundingSpec: Canonical mathematical specifications for binary order funding & fees

Defines every economic quantity **once** (`quadRawSum`, `alignedDebitSum`, `takerRates`,
`VenueCashOutBounded`, `OrderSupported`, `OrderDebitLimbsOk`, `EvalCumulativeLimbsOk`), proves pure
rounding/outlay/tier-coverage/interleaving lemmas, and records the exact precision witness
(`pmus_ten_at_half_precision`) independently of the Aeneas WP refinement loops.
-/

set_option autoImplicit false

namespace SemArb
namespace Realization
namespace Funding

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact SemArb.Realization.Numbers
open SemArb.World

/-! ## 1. Pure mathematical rounding & binary outlay helper lemmas -/

/-- Worst-case upward rounding slack above raw value `x` for each rounding mode. -/
def roundingSlack (mode : SemArb.World.Rounding) (q : SemArb.World.Quantum) : ℚ :=
  match mode with
  | .down => 0
  | .up => q.val
  | .halfUp => q.val / 2
  | .halfEven => q.val / 2

theorem rounding_steps_mono (mode : SemArb.World.Rounding) {x y : ℚ} (hxy : x ≤ y) :
    mode.steps x ≤ mode.steps y := by
  cases mode with
  | down => exact Int.floor_mono hxy
  | up => exact Int.ceil_mono hxy
  | halfUp => exact Int.floor_mono (by linarith)
  | halfEven =>
    unfold SemArb.World.Rounding.steps
    have hfl : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono hxy
    have hx_lo : ((⌊x⌋ : ℤ) : ℚ) ≤ x := Int.floor_le x
    have hx_hi : x < ((⌊x⌋ : ℤ) : ℚ) + 1 := Int.lt_floor_add_one x
    have hy_lo : ((⌊y⌋ : ℤ) : ℚ) ≤ y := Int.floor_le y
    have hy_hi : y < ((⌊y⌋ : ℤ) : ℚ) + 1 := Int.lt_floor_add_one y
    by_cases heq : ⌊x⌋ = ⌊y⌋
    · rw [heq]
      have hfrac : x - ((⌊y⌋ : ℤ) : ℚ) ≤ y - ((⌊y⌋ : ℤ) : ℚ) := by linarith
      split_ifs <;> linarith
    · have hlt : ⌊x⌋ + 1 ≤ ⌊y⌋ := by omega
      have h1 : (if x - ((⌊x⌋ : ℤ) : ℚ) < 1 / 2 then ⌊x⌋
          else if 1 / 2 < x - ((⌊x⌋ : ℤ) : ℚ) then ⌊x⌋ + 1
          else if ⌊x⌋ % 2 = 0 then ⌊x⌋ else ⌊x⌋ + 1) ≤ ⌊x⌋ + 1 := by split_ifs <;> omega
      have h2 : ⌊y⌋ ≤ (if y - ((⌊y⌋ : ℤ) : ℚ) < 1 / 2 then ⌊y⌋
          else if 1 / 2 < y - ((⌊y⌋ : ℤ) : ℚ) then ⌊y⌋ + 1
          else if ⌊y⌋ % 2 = 0 then ⌊y⌋ else ⌊y⌋ + 1) := by split_ifs <;> omega
      exact le_trans h1 (le_trans hlt h2)

theorem rounding_apply_mono (mode : SemArb.World.Rounding) (q : SemArb.World.Quantum)
    {x y : ℚ} (hxy : x ≤ y) :
    mode.apply q x ≤ mode.apply q y := by
  unfold SemArb.World.Rounding.apply
  have hdiv : x / q.val ≤ y / q.val := div_le_div_of_nonneg_right hxy (le_of_lt q.pos)
  have hst : ((mode.steps (x / q.val) : ℤ) : ℚ) ≤ ((mode.steps (y / q.val) : ℤ) : ℚ) := by
    exact_mod_cast rounding_steps_mono mode hdiv
  exact mul_le_mul_of_nonneg_left hst (le_of_lt q.pos)

theorem rounding_apply_zero (mode : SemArb.World.Rounding) (q : SemArb.World.Quantum) :
    mode.apply q 0 = 0 := by
  unfold SemArb.World.Rounding.apply SemArb.World.Rounding.steps
  cases mode with
  | down | up | halfEven => simp
  | halfUp => simp; norm_num

theorem rounding_apply_nonneg (mode : SemArb.World.Rounding) (q : SemArb.World.Quantum)
    {x : ℚ} (hx : 0 ≤ x) : 0 ≤ mode.apply q x := by
  rw [← rounding_apply_zero mode q]
  exact rounding_apply_mono mode q hx

theorem rounding_apply_is_multiple (mode : SemArb.World.Rounding) (q : SemArb.World.Quantum)
    (x : ℚ) : ∃ k : ℤ, mode.apply q x = (k : ℚ) * q.val :=
  ⟨mode.steps (x / q.val), by unfold SemArb.World.Rounding.apply; ring⟩

theorem rounding_apply_le_add_slack (mode : SemArb.World.Rounding) (q : SemArb.World.Quantum)
    (x : ℚ) : mode.apply q x ≤ x + roundingSlack mode q := by
  have hq : 0 < q.val := q.pos
  have hne : q.val ≠ 0 := ne_of_gt hq
  cases mode with
  | down =>
    simpa [roundingSlack] using SemArb.World.Rounding.down_within q x
  | up =>
    unfold SemArb.World.Rounding.apply SemArb.World.Rounding.steps roundingSlack
    have hlt : ((⌈x / q.val⌉ : ℤ) : ℚ) < x / q.val + 1 := Int.ceil_lt_add_one (x / q.val)
    have hmul : q.val * ((⌈x / q.val⌉ : ℤ) : ℚ) < q.val * (x / q.val + 1) :=
      mul_lt_mul_of_pos_left hlt hq
    have heq : q.val * (x / q.val + 1) = x + q.val := by field_simp
    linarith
  | halfUp =>
    unfold SemArb.World.Rounding.apply SemArb.World.Rounding.steps roundingSlack
    have hle : ((⌊x / q.val + 1 / 2⌋ : ℤ) : ℚ) ≤ x / q.val + 1 / 2 := Int.floor_le _
    have hmul : q.val * ((⌊x / q.val + 1 / 2⌋ : ℤ) : ℚ) ≤ q.val * (x / q.val + 1 / 2) :=
      mul_le_mul_of_nonneg_left hle (le_of_lt hq)
    have heq : q.val * (x / q.val + 1 / 2) = x + q.val / 2 := by field_simp
    linarith
  | halfEven =>
    unfold SemArb.World.Rounding.apply SemArb.World.Rounding.steps roundingSlack
    set t := x / q.val
    have hfl : ((⌊t⌋ : ℤ) : ℚ) ≤ t := Int.floor_le t
    have hst : ((if t - ((⌊t⌋ : ℤ) : ℚ) < 1 / 2 then ⌊t⌋
        else if 1 / 2 < t - ((⌊t⌋ : ℤ) : ℚ) then ⌊t⌋ + 1
        else if ⌊t⌋ % 2 = 0 then ⌊t⌋
        else ⌊t⌋ + 1 : ℤ) : ℚ) ≤ t + 1 / 2 := by
      split_ifs with h1 h2 h3
      · linarith
      · push_cast; linarith
      · linarith
      · push_cast; linarith
    have hmul := mul_le_mul_of_nonneg_left hst (le_of_lt hq)
    have heq : q.val * (t + 1 / 2) = x + q.val / 2 := by
      dsimp only [t]; field_simp
    linarith

theorem roundUp_lt_add_quantum (q : SemArb.World.Quantum) (x : ℚ) :
    SemArb.World.Rounding.up.apply q x < x + q.val := by
  unfold SemArb.World.Rounding.apply SemArb.World.Rounding.steps
  have hq : 0 < q.val := q.pos
  have hne : q.val ≠ 0 := ne_of_gt hq
  have hlt : ((⌈x / q.val⌉ : ℤ) : ℚ) < x / q.val + 1 := Int.ceil_lt_add_one (x / q.val)
  have hmul : q.val * ((⌈x / q.val⌉ : ℤ) : ℚ) < q.val * (x / q.val + 1) :=
    mul_lt_mul_of_pos_left hlt hq
  have heq : q.val * (x / q.val + 1) = x + q.val := by field_simp
  linarith

theorem roundUp_self_of_int_mul (q : SemArb.World.Quantum) (k : ℤ) :
    SemArb.World.Rounding.up.apply q ((k : ℚ) * q.val) = (k : ℚ) * q.val := by
  unfold SemArb.World.Rounding.apply SemArb.World.Rounding.steps
  have hne : q.val ≠ 0 := ne_of_gt q.pos
  rw [mul_div_cancel_right₀ _ hne, Int.ceil_intCast, mul_comm]

theorem roundUp_add_int_mul (q : SemArb.World.Quantum) (x : ℚ) (k : ℤ) :
    SemArb.World.Rounding.up.apply q (x + (k : ℚ) * q.val) =
      SemArb.World.Rounding.up.apply q x + (k : ℚ) * q.val := by
  unfold SemArb.World.Rounding.apply SemArb.World.Rounding.steps
  have hne : q.val ≠ 0 := ne_of_gt q.pos
  have hdiv : (x + (k : ℚ) * q.val) / q.val = x / q.val + (k : ℤ) := by
    rw [add_div, mul_div_cancel_right₀ _ hne]
  rw [hdiv, Int.ceil_add_intCast]
  push_cast
  ring

theorem roundDown_add_int_mul (q : SemArb.World.Quantum) (x : ℚ) (k : ℤ) :
    SemArb.World.Rounding.down.apply q (x + (k : ℚ) * q.val) =
      SemArb.World.Rounding.down.apply q x + (k : ℚ) * q.val := by
  unfold SemArb.World.Rounding.apply SemArb.World.Rounding.steps
  have hne : q.val ≠ 0 := ne_of_gt q.pos
  have hdiv : (x + (k : ℚ) * q.val) / q.val = x / q.val + (k : ℤ) := by
    rw [add_div, mul_div_cancel_right₀ _ hne]
  rw [hdiv, Int.floor_add_intCast]
  push_cast
  ring

theorem sub_roundDown_lt_quantum (q : SemArb.World.Quantum) (x : ℚ) :
    x - SemArb.World.Rounding.down.apply q x < q.val := by
  unfold SemArb.World.Rounding.apply SemArb.World.Rounding.steps
  have hq : 0 < q.val := q.pos
  have hne : q.val ≠ 0 := ne_of_gt hq
  have hlt : x / q.val < ((⌊x / q.val⌋ : ℤ) : ℚ) + 1 := Int.lt_floor_add_one (x / q.val)
  have hmul : q.val * (x / q.val) < q.val * (((⌊x / q.val⌋ : ℤ) : ℚ) + 1) :=
    mul_lt_mul_of_pos_left hlt hq
  have hcancel : q.val * (x / q.val) = x := mul_div_cancel₀ x hne
  linarith

theorem int_mul_le_roundUp_of_lt_add (q : SemArb.World.Quantum) (k : ℤ) (T : ℚ)
    (hlt : (k : ℚ) * q.val < T + q.val) :
    (k : ℚ) * q.val ≤ SemArb.World.Rounding.up.apply q T := by
  unfold SemArb.World.Rounding.apply SemArb.World.Rounding.steps
  have hq : 0 < q.val := q.pos
  have hdiv : (k : ℚ) < T / q.val + 1 := by
    have h1 : ((k : ℚ) * q.val) / q.val < (T + q.val) / q.val :=
      div_lt_div_of_pos_right hlt hq
    rw [mul_div_cancel_right₀ _ (ne_of_gt hq), add_div, div_self (ne_of_gt hq)] at h1
    exact h1
  have hle_ceil : k ≤ ⌈T / q.val⌉ := by
    by_contra hgt
    push_neg at hgt
    have h1 : ⌈T / q.val⌉ + 1 ≤ k := by omega
    have h2 : ((⌈T / q.val⌉ : ℤ) : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast h1
    have h3 : T / q.val ≤ ((⌈T / q.val⌉ : ℤ) : ℚ) := Int.le_ceil _
    linarith
  have hcast : (k : ℚ) ≤ ((⌈T / q.val⌉ : ℤ) : ℚ) := by exact_mod_cast hle_ceil
  calc (k : ℚ) * q.val = q.val * (k : ℚ) := mul_comm _ _
    _ ≤ q.val * ((⌈T / q.val⌉ : ℤ) : ℚ) := mul_le_mul_of_nonneg_left hcast (le_of_lt hq)

/-! ### Generalized `F > 0` binary unit outlay & combined principal-plus-fee monotonicity -/

/-- Exact binary unit principal outlay for YES price `p` under full collateral `F`. -/
def binaryUnitOutlay (side : schema.Side) (F p : ℚ) : ℚ :=
  match side with
  | .Buy => p
  | .Sell => F - p

/-- Abbreviation aliasing `SemArb.World.quadraticRawFeeForPayout` in `(rate, q, p, F)` order. -/
abbrev quadRaw (rate q p F : ℚ) : ℚ :=
  SemArb.World.quadraticRawFeeForPayout F rate p q

theorem quadRaw_nonneg {rate q p F : ℚ} (hr : 0 ≤ rate) (hq : 0 ≤ q)
    (hp0 : 0 ≤ p) (hpF : p ≤ F) (hF : 0 < F) : 0 ≤ quadRaw rate q p F :=
  SemArb.World.quadraticRawFeeForPayout_nonneg hF hr hq hp0 hpF

theorem binaryUnitOutlay_nonneg (side : schema.Side) {F p : ℚ} (hp0 : 0 ≤ p) (hpF : p ≤ F) :
    0 ≤ binaryUnitOutlay side F p := by
  cases side <;> simp only [binaryUnitOutlay] <;> linarith

theorem binaryUnitOutlay_mono (side : schema.Side) {F p L : ℚ}
    (himp : match side with | .Buy => p ≤ L | .Sell => L ≤ p) :
    binaryUnitOutlay side F p ≤ binaryUnitOutlay side F L := by
  cases side <;> simp only [binaryUnitOutlay] at * <;> linarith

/-- Price improvement never increases `principal + raw quadratic fee` for any `0 ≤ θ_i ≤ θ ≤ 1`
and any full payout `F > 0` (delegating directly to `SemArb.World.BinaryFeeBounds`). -/
theorem binary_quad_combined_mono (side : schema.Side) {θi θ q p L F : ℚ}
    (hF : 0 < F) (hθ0 : 0 ≤ θi) (hθle : θi ≤ θ) (hθ1 : θ ≤ 1)
    (hq : 0 ≤ q) (hp0 : 0 ≤ p) (hpF : p ≤ F) (hL0 : 0 ≤ L) (hLF : L ≤ F)
    (himp : match side with | .Buy => p ≤ L | .Sell => L ≤ p) :
    q * binaryUnitOutlay side F p + quadRaw θi q p F ≤
      q * binaryUnitOutlay side F L + quadRaw θ q L F := by
  have hθ_nn : 0 ≤ θ := le_trans hθ0 hθle
  cases side with
  | Buy =>
    exact SemArb.World.buy_outlay_plus_raw_fee_le_for_payout hF ⟨hθ_nn, hθ1⟩ hq hp0 himp hLF ⟨hθ0, hθle⟩
  | Sell =>
    exact SemArb.World.sell_outlay_plus_raw_fee_le_for_payout hF ⟨hθ_nn, hθ1⟩ hq hL0 himp hpF ⟨hθ0, hθle⟩

theorem sell_notional_combined_mono {r q p L F : ℚ}
    (hr1 : r ≤ 1) (hq : 0 ≤ q) (himp : L ≤ p) :
    q * (F - p) + r * q * p ≤ q * (F - L) + r * q * L := by
  have h1 : 0 ≤ q * (p - L) := mul_nonneg hq (sub_nonneg.mpr himp)
  have h2 : 0 ≤ (1 - r) * (q * (p - L)) := mul_nonneg (by linarith) h1
  linarith

/-! ## 2. Complete, self-contained definitions (zero omitted predicates) -/

/-- Canonical numeric representation well-formedness for `OrderSpec` (zero economic assumptions). -/
def OrderSpecWF (o : funding.OrderSpec) : Prop :=
  QWF o.quantity ∧ QWF o.limit ∧ PosQWF o.least_fill ∧ PosQWF o.price_tick

/-- Canonical numeric representation well-formedness for `FeeTier`. -/
def FeeTierWF (t : fees.FeeTier) : Prop :=
  QWF t.rate ∧ match t.upper_notional with | .None => True | .Some u => QWF u

/-- Canonical numeric representation well-formedness for `FeeRounding`. -/
def FeeRoundingWF (r : fees.FeeRounding) : Prop :=
  PosQWF r.quantum

/-- Canonical numeric representation well-formedness for `FeeComponent`. -/
def FeeComponentWF : fees.FeeComponent → Prop
  | .Zero => True
  | .PerContract r _ qm => QWF r ∧ PosQWF qm
  | .Notional r _ qm => QWF r ∧ PosQWF qm
  | .Quadratic r _ qm => QWF r ∧ PosQWF qm
  | .FlatTicket fee => QWF fee
  | .MinTicketPerContract r mf _ qm => QWF r ∧ QWF mf ∧ PosQWF qm
  | .MinTicketNotional r mf _ qm => QWF r ∧ QWF mf ∧ PosQWF qm
  | .TieredNotional tiers _ qm => (∀ t ∈ tiers.val, FeeTierWF t) ∧ PosQWF qm
  | .CarryFinancing rp per _ qm => QWF rp ∧ QWF per ∧ PosQWF qm

/-- Canonical numeric representation well-formedness for `FeeSchedule` (zero financial assumptions). -/
def FeeScheduleWF : fees.FeeSchedule → Prop
  | .Zero => True
  | .PerContract r _ qm => QWF r ∧ PosQWF qm
  | .Notional r _ qm => QWF r ∧ PosQWF qm
  | .Quadratic r _ qm => QWF r ∧ PosQWF qm
  | .QuadraticCumulative r _ qm reb => QWF r ∧ PosQWF qm ∧ QWF reb
  | .QuadraticAccumulator r tq bp => QWF r ∧ PosQWF tq ∧ PosQWF bp
  | .FlatTicket fee => QWF fee
  | .MinTicketPerContract r mf _ qm => QWF r ∧ QWF mf ∧ PosQWF qm
  | .MinTicketNotional r mf _ qm => QWF r ∧ QWF mf ∧ PosQWF qm
  | .TieredNotional tiers _ qm => (∀ t ∈ tiers.val, FeeTierWF t) ∧ PosQWF qm
  | .CarryFinancing rp per _ qm => QWF rp ∧ QWF per ∧ PosQWF qm
  | .Composite parts outer =>
      (∀ p ∈ parts.val, FeeComponentWF p) ∧
      match outer with
      | .None => True
      | .Some fr => FeeRoundingWF fr

/-- Canonical numeric representation well-formedness for `FillTerm`. -/
def FillTermWF (f : fees.FillTerm) : Prop :=
  QWF f.qty ∧ QWF f.yes_price ∧ QWF f.outlay_price

def feeTierLimbs (t : fees.FeeTier) : Nat :=
  max (qLimbs t.rate) (match t.upper_notional with | .None => 0 | .Some u => qLimbs u)

def feeComponentLimbs : fees.FeeComponent → Nat
  | .Zero => 1
  | .PerContract r _ qm => max (qLimbs r) (posQLimbs qm)
  | .Notional r _ qm => max (qLimbs r) (posQLimbs qm)
  | .Quadratic r _ qm => max (qLimbs r) (posQLimbs qm)
  | .FlatTicket fee => qLimbs fee
  | .MinTicketPerContract r mf _ qm => max (max (qLimbs r) (qLimbs mf)) (posQLimbs qm)
  | .MinTicketNotional r mf _ qm => max (max (qLimbs r) (qLimbs mf)) (posQLimbs qm)
  | .TieredNotional tiers _ qm =>
      max (tiers.val.foldl (fun a t => max a (feeTierLimbs t)) 0) (posQLimbs qm)
  | .CarryFinancing rp per _ qm => max (max (qLimbs rp) (qLimbs per)) (posQLimbs qm)

def feeScheduleLimbs : fees.FeeSchedule → Nat
  | .Zero => 1
  | .PerContract r _ qm => max (qLimbs r) (posQLimbs qm)
  | .Notional r _ qm => max (qLimbs r) (posQLimbs qm)
  | .Quadratic r _ qm => max (qLimbs r) (posQLimbs qm)
  | .QuadraticCumulative r _ qm reb => max (max (qLimbs r) (posQLimbs qm)) (qLimbs reb)
  | .QuadraticAccumulator r tq bp => max (qLimbs r) (max (posQLimbs tq) (posQLimbs bp))
  | .FlatTicket fee => qLimbs fee
  | .MinTicketPerContract r mf _ qm => max (max (qLimbs r) (qLimbs mf)) (posQLimbs qm)
  | .MinTicketNotional r mf _ qm => max (max (qLimbs r) (qLimbs mf)) (posQLimbs qm)
  | .TieredNotional tiers _ qm =>
      max (tiers.val.foldl (fun a t => max a (feeTierLimbs t)) 0) (posQLimbs qm)
  | .CarryFinancing rp per _ qm => max (max (qLimbs rp) (qLimbs per)) (posQLimbs qm)
  | .Composite parts outer =>
      max (parts.val.foldl (fun a p => max a (feeComponentLimbs p)) 0)
        (match outer with | .None => 0 | .Some fr => posQLimbs fr.quantum)

def tierLenOk : fees.FeeSchedule → Prop
  | .TieredNotional tiers _ _ => tiers.val.length < Usize.max
  | _ => True

def optQWF : opt.Opt num.Q → Prop
  | .None => True
  | .Some q => QWF q

def optPairCap : opt.Opt num.Q → opt.Opt num.Q → Prop
  | .Some a, .Some b => 2 * (qLimbs a + qLimbs b) + 4 < Usize.max
  | _, _ => True

/-- Explicit numeric `Usize.max` non-overflow headroom for `binary_order_debit`
(pure resource bound; hides zero financial claims or success conditions). -/
def OrderDebitLimbsOk (o : funding.OrderSpec) (fp : num.Q)
    (schedules : Slice fees.FeeSchedule) (grid : num.PosQ) : Prop :=
  ∃ B : Nat,
    64 * B + 128 < Usize.max ∧
    schedules.val.length < Usize.max ∧
    qLimbs o.quantity ≤ B ∧ qLimbs o.limit ≤ B ∧
    posQLimbs o.least_fill ≤ B ∧ posQLimbs o.price_tick ≤ B ∧
    qLimbs fp ≤ B ∧ posQLimbs grid ≤ B ∧
    (∀ s ∈ schedules.val, feeScheduleLimbs s ≤ B ∧ tierLenOk s)

/-- Explicit linear numeric `Usize.max` resource bound for `eval_cumulative_cap_order_fees`
accounting for cumulative raw-fee sums across `fills.val.length` fills. -/
def EvalCumulativeLimbsOk (rate : num.Q) (quantum : num.PosQ)
    (fills : Slice fees.FillTerm) (fp : num.Q) : Prop :=
  ∃ B : Nat,
    fills.val.length < Usize.max ∧
    qLimbs rate ≤ B ∧ posQLimbs quantum ≤ B ∧ qLimbs fp ≤ B ∧
    (∀ f ∈ fills.val, qLimbs f.qty ≤ B ∧ qLimbs f.yes_price ≤ B) ∧
    (fills.val.length + 2) * (48 * B + 96) < Usize.max

/-- First matching tier rate in `tiers` for a fill's notional `q * p`, returning `none`
when `notional` exceeds every finite tier (never silently mapping uncovered notionals to zero). -/
def firstTierRate : List fees.FeeTier → ℚ → Option ℚ
  | [], _ => none
  | t :: ts, notional =>
      match t.upper_notional with
      | .Some up => if notional ≤ absQ up then some (absQ t.rate) else firstTierRate ts notional
      | .None => some (absQ t.rate)

/-- The 8 per-fill-assessed `FeeSchedule` constructors (excluding order-level `FlatTicket`,
`QuadraticCumulative`, and `QuadraticAccumulator`). -/
def IsPerFillSchedule : fees.FeeSchedule → Prop
  | .Zero
  | .PerContract _ _ _
  | .Notional _ _ _
  | .Quadratic _ _ _
  | .MinTicketPerContract _ _ _ _
  | .MinTicketNotional _ _ _ _
  | .TieredNotional _ _ _
  | .CarryFinancing _ _ _ _ => True
  | .FlatTicket _ | .QuadraticCumulative _ _ _ _ | .QuadraticAccumulator _ _ _
  | .Composite _ _ => False

/-- Exact per-fill fee over `ℚ` and `SemArb.World.Rounding`, preserving `none` whenever a
`TieredNotional` notional falls outside every declared tier (or when invoked on an order-level
schedule). Zero calls into `exact.fees.*`. -/
def venuePerFillFee (s : fees.FeeSchedule) (hs : FeeScheduleWF s) (q p F : ℚ) : Option ℚ :=
  match s with
  | .Zero => some 0
  | .PerContract r m qm => some ((absRounding m).apply (absQuantum qm hs.2) (absQ r * q))
  | .Notional r m qm => some ((absRounding m).apply (absQuantum qm hs.2) (absQ r * q * p))
  | .Quadratic r m qm =>
      some ((absRounding m).apply (absQuantum qm hs.2) (quadRaw (absQ r) q p F))
  | .MinTicketPerContract r mf m qm =>
      some (if q = 0 then 0 else max (absQ mf) ((absRounding m).apply (absQuantum qm hs.2.2) (absQ r * q)))
  | .MinTicketNotional r mf m qm =>
      some (if q = 0 then 0 else max (absQ mf) ((absRounding m).apply (absQuantum qm hs.2.2) (absQ r * q * p)))
  | .TieredNotional tiers m qm =>
      (firstTierRate tiers.val (q * p)).map fun r =>
        (absRounding m).apply (absQuantum qm hs.2) (r * (q * p))
  | .CarryFinancing rp per m qm =>
      some ((absRounding m).apply (absQuantum qm hs.2.2) ((absQ rp * absQ per) * q * p))
  | .FlatTicket _ | .QuadraticCumulative _ _ _ _ | .QuadraticAccumulator _ _ _
  | .Composite _ _ => none

/-- Admissible partial or complete fill prefix on the venue's lot and tick grids at prices
at or better than `order.limit`. Zero whole-contract, on-tick-limit, or fee-grid assumptions. -/
def AdmissibleFills (o : funding.OrderSpec) (F : ℚ) (fills : List (ℕ × ℚ)) : Prop :=
  ((fills.map Prod.fst).sum : ℚ) * absPosQ o.least_fill ≤ absQ o.quantity ∧
  ∀ f ∈ fills,
    1 ≤ f.1 ∧
    (∃ t : ℕ, f.2 = (t : ℚ) * absPosQ o.price_tick) ∧
    0 ≤ f.2 ∧ f.2 ≤ F ∧
    match o.side with
    | .Buy => f.2 ≤ absQ o.limit
    | .Sell => absQ o.limit ≤ f.2


/-- Total exact quadratic raw fee across fill-rate pairs `(fills, rates)`. -/
def quadRawSum (leastFill F : ℚ) (fills : List (ℕ × ℚ)) (rates : List ℚ) : ℚ :=
  ((List.zip fills rates).map fun item =>
    quadRaw item.2 ((item.1.1 : ℚ) * leastFill) item.1.2 F).sum

/-- Total balance-grid-aligned cash debit across fill-charge pairs `(fills, charges)`. -/
def alignedDebitSum (side : schema.Side) (leastFill F : ℚ)
    (grid : SemArb.World.Quantum) (fills : List (ℕ × ℚ)) (charges : List ℚ) : ℚ :=
  ((List.zip fills charges).map fun item =>
    SemArb.World.Rounding.up.apply grid
      (((item.1.1 : ℚ) * leastFill) * binaryUnitOutlay side F item.1.2 + item.2)).sum

/-- Per-fill effective rate vector (`rate` on taker fills, `0` on maker fills). -/
def takerRates (rate : ℚ) (xs : List (Bool × (ℕ × ℚ))) : List ℚ :=
  xs.map fun x => if x.1 then rate else 0

/-- Exact venue cash-out bound relation by actual assessment scope:
- `QuadraticAccumulator`: shared order accumulator over arbitrary per-fill rates `0 ≤ θ_i ≤ rate`
  and signed revenues `rev_i ≥ -q_i * u(p_i)` (covering collateralized opens AND closing sales,
  with **zero** grid assumption on actual `rev_i`).
- `QuadraticCumulative`: published global prefix cap over arbitrary per-fill rates `0 ≤ θ_i ≤ rate`
  and integer-`quantum` fee postings `c_i` with `∑ c_i ≤ R_mode(quantum, quadRawSum ...)`.
- `FlatTicket`: assessed ONCE per non-empty order (`c_i ∈ {0, fee}`, `∑ c_i ≤ fee` if non-empty, `0` if empty).
- Per-fill 8 variants: for any defined per-fill charges `charges` (`Forall₂` against `venuePerFillFee = some c`),
  `alignedDebitSum ... ≤ bound` (preserving undefinedness of uncovered `TieredNotional` fills). -/
def VenueCashOutBounded (s : fees.FeeSchedule) (hs : FeeScheduleWF s)
    (side : schema.Side) (leastFill F : ℚ)
    (grid : SemArb.World.Quantum) (fills : List (ℕ × ℚ)) (bound : ℚ) : Prop :=
  match s, hs with
  | .QuadraticAccumulator rate tq bp, hs =>
      ∀ (rates revs : List ℚ),
        rates.length = fills.length → revs.length = fills.length →
        (∀ r ∈ rates, 0 ≤ r ∧ r ≤ absQ rate) →
        (∀ p ∈ List.zip fills revs,
          -(((p.1.1 : ℚ) * leastFill) * binaryUnitOutlay side F p.1.2) ≤ p.2) →
        let steps := (List.zip (List.zip fills rates) revs).map fun item =>
          (item.2, quadRaw item.1.2 ((item.1.1.1 : ℚ) * leastFill) item.1.1.2 F)
        (SemArb.World.FeeAccumulator.run (absQuantum tq hs.2.1) (absQuantum bp hs.2.2) steps).2 ≤ bound
  | .QuadraticCumulative rate mode qm _reb, hs =>
      ∀ (rates posted : List ℚ),
        rates.length = fills.length → posted.length = fills.length →
        (∀ r ∈ rates, 0 ≤ r ∧ r ≤ absQ rate) →
        (∀ c ∈ posted, ∃ k : ℤ, c = (k : ℚ) * absPosQ qm) →
        posted.sum ≤ (absRounding mode).apply (absQuantum qm hs.2.1) (quadRawSum leastFill F fills rates) →
        alignedDebitSum side leastFill F grid fills posted ≤ bound
  | .FlatTicket fee, _ =>
      ∀ posted : List ℚ,
        posted.length = fills.length →
        (∀ c ∈ posted, c = 0 ∨ c = absQ fee) →
        posted.sum ≤ (if fills.isEmpty then 0 else absQ fee) →
        alignedDebitSum side leastFill F grid fills posted ≤ bound
  | s, hs =>
      ∀ charges : List ℚ,
        List.Forall₂ (fun (f : ℕ × ℚ) (c : ℚ) =>
          venuePerFillFee s hs ((f.1 : ℚ) * leastFill) f.2 F = some c) fills charges →
        alignedDebitSum side leastFill F grid fills charges ≤ bound

theorem VenueCashOutBounded.mono {s : fees.FeeSchedule} {hs : FeeScheduleWF s}
    {side : schema.Side} {leastFill F : ℚ} {grid : SemArb.World.Quantum}
    {fills : List (ℕ × ℚ)} {b1 b2 : ℚ}
    (h : VenueCashOutBounded s hs side leastFill F grid fills b1) (hle : b1 ≤ b2) :
    VenueCashOutBounded s hs side leastFill F grid fills b2 := by
  cases s with
  | QuadraticAccumulator _ _ _ =>
    intro a b c d e f; exact le_trans (h a b c d e f) hle
  | QuadraticCumulative _ _ _ _ =>
    intro a b c d e f g; exact le_trans (h a b c d e f g) hle
  | FlatTicket _ =>
    intro a b c d; exact le_trans (h a b c d) hle
  | Zero | PerContract _ _ _ | Notional _ _ _ | Quadratic _ _ _
  | MinTicketPerContract _ _ _ _ | MinTicketNotional _ _ _ _
  | TieredNotional _ _ _ | CarryFinancing _ _ _ _ | Composite _ _ =>
    intro a b; exact le_trans (h a b) hle

/-- Structural validity of a `TieredNotional` tier list matching `max_tiered_rate`:
non-empty, non-negative rates, strictly positive non-decreasing finite upper bounds, and `None`
only at the final position. -/
def ValidTiersFrom (prev : ℚ) : List fees.FeeTier → Prop
  | [] => True
  | t :: ts =>
      0 ≤ absQ t.rate ∧
      match t.upper_notional with
      | .None => ts = []
      | .Some up => prev ≤ absQ up ∧ 0 < absQ up ∧ ValidTiersFrom (absQ up) ts

def ValidTiers (tiers : List fees.FeeTier) : Prop :=
  tiers ≠ [] ∧ ValidTiersFrom 0 tiers

/-- Explicit economic tier-coverage predicate guaranteeing `firstTierRate` returns `some r`
on every admissible fill of an order with quantity `Q_ord`, limit `L`, and payout `F`:
either the final tier is unbounded (`None`), or the final finite upper bound covers the order's
maximum possible fill notional (`Q_ord * L` for buys, `Q_ord * F` for sells). -/
def TierCoverageOk (side : schema.Side) (Q_ord L F : ℚ) (tiers : List fees.FeeTier) : Prop :=
  ∃ t ∈ tiers,
    match t.upper_notional with
    | .None => True
    | .Some up =>
        match side with
        | .Buy => Q_ord * L ≤ absQ up
        | .Sell => Q_ord * F ≤ absQ up

/-- Explicit financial support domain on which `schedule_order_debit` admits a `FeeSchedule`
(matching every runtime guard in `rust/exact/src/funding.rs`). -/
def ScheduleSupported (side : schema.Side) : fees.FeeSchedule → Prop
  | .Zero => True
  | .FlatTicket fee => 0 ≤ absQ fee
  | .PerContract r m _ => 0 ≤ absQ r ∧ m = .Up
  | .MinTicketPerContract r mf m _ => 0 ≤ absQ r ∧ 0 ≤ absQ mf ∧ m = .Up
  | .Notional r m _ =>
      0 ≤ absQ r ∧ m = .Up ∧ (side = .Sell → absQ r ≤ 1)
  | .MinTicketNotional r mf m _ =>
      0 ≤ absQ r ∧ 0 ≤ absQ mf ∧ m = .Up ∧ (side = .Sell → absQ r ≤ 1)
  | .Quadratic r m _ =>
      0 ≤ absQ r ∧ absQ r ≤ 1 ∧ m = .Up
  | .QuadraticCumulative r _ _ reb =>
      0 ≤ absQ r ∧ absQ r ≤ 1 ∧ 0 ≤ absQ reb ∧ absQ reb ≤ 1
  | .QuadraticAccumulator r _ _ =>
      0 ≤ absQ r ∧ absQ r ≤ 1
  | .TieredNotional tiers m _ =>
      ValidTiers tiers.val ∧ m = .Up ∧ (side = .Sell → ∀ t ∈ tiers.val, absQ t.rate ≤ 1)
  | .CarryFinancing rp per m _ =>
      0 ≤ absQ rp ∧ 0 ≤ absQ per ∧ m = .Up ∧ (side = .Sell → absQ rp * absQ per ≤ 1)
  | .Composite _ _ => False

/-- Explicit financial admission domain for `binary_order_debit` (zero whole-contract,
on-tick-limit, or fee-grid restriction). -/
def OrderSupported (o : funding.OrderSpec) (fp : num.Q) (schedules : Slice fees.FeeSchedule) : Prop :=
  schedules.val ≠ [] ∧
  0 < absQ fp ∧
  0 ≤ absQ o.limit ∧ absQ o.limit ≤ absQ fp ∧
  (∃ N : ℕ, absQ o.quantity = (N : ℚ) * absPosQ o.least_fill) ∧
  ∀ s ∈ schedules.val, ScheduleSupported o.side s

/-! ### Tier coverage lemma (independent of `binary_order_debit`) -/

theorem firstTierRate_mem {tiers : List fees.FeeTier} {notional r : ℚ}
    (h : firstTierRate tiers notional = some r) :
    ∃ t ∈ tiers, absQ t.rate = r := by
  induction tiers with
  | nil => simp [firstTierRate] at h
  | cons t ts ih =>
    unfold firstTierRate at h
    cases hu : t.upper_notional with
    | None =>
      rw [hu] at h
      exact ⟨t, List.mem_cons_self .., Option.some.inj h⟩
    | Some up =>
      rw [hu] at h
      dsimp only at h
      by_cases hle : notional ≤ absQ up
      · rw [if_pos hle] at h
        exact ⟨t, List.mem_cons_self .., Option.some.inj h⟩
      · rw [if_neg hle] at h
        obtain ⟨t', ht', hr'⟩ := ih h
        exact ⟨t', List.mem_cons_of_mem t ht', hr'⟩

theorem firstTierRate_isSome_of_exists {tiers : List fees.FeeTier} {notional : ℚ}
    (hex : ∃ t ∈ tiers, match t.upper_notional with | .None => True | .Some up => notional ≤ absQ up) :
    (firstTierRate tiers notional).isSome = true := by
  induction tiers with
  | nil =>
    obtain ⟨_, hmem, _⟩ := hex; cases hmem
  | cons t ts ih =>
    unfold firstTierRate
    cases hu : t.upper_notional with
    | None => simp
    | Some up =>
      by_cases hle : notional ≤ absQ up
      · simp [hle]
      · simp only [hle, ↓reduceIte]
        apply ih
        obtain ⟨t', ht', hcov⟩ := hex
        rcases List.mem_cons.mp ht' with rfl | htail
        · rw [hu] at hcov; exact absurd hcov hle
        · exact ⟨t', htail, hcov⟩

/-- Whenever `TierCoverageOk` holds for an order, `venuePerFillFee` is defined (`some c`)
on every admissible fill of that order. -/
theorem tiered_fill_fee_defined_of_coverage
    (o : funding.OrderSpec) (F : ℚ) (tiers : alloc.vec.Vec fees.FeeTier)
    (m : amount.Rounding) (qm : num.PosQ)
    (hs : FeeScheduleWF (.TieredNotional tiers m qm))
    (hord : OrderSpecWF o) (hF : 0 < F)
    (hcov : TierCoverageOk o.side (absQ o.quantity) (absQ o.limit) F tiers.val)
    (fills : List (ℕ × ℚ)) (hadm : AdmissibleFills o F fills) :
    ∀ f ∈ fills,
      (venuePerFillFee (.TieredNotional tiers m qm) hs ((f.1 : ℚ) * absPosQ o.least_fill) f.2 F).isSome = true := by
  intro f hf
  have hq_le : (f.1 : ℚ) * absPosQ o.least_fill ≤ absQ o.quantity := by
    have hmem : f.1 ∈ fills.map Prod.fst := List.mem_map.mpr ⟨f, hf, rfl⟩
    have hle_nat : f.1 ≤ (fills.map Prod.fst).sum := List.le_sum_of_mem hmem
    have hle_q : (f.1 : ℚ) ≤ ((fills.map Prod.fst).sum : ℚ) := by exact_mod_cast hle_nat
    have hpos : 0 < absPosQ o.least_fill := absPosQ_pos o.least_fill hord.2.2.1
    exact le_trans (mul_le_mul_of_nonneg_right hle_q (le_of_lt hpos)) hadm.1
  obtain ⟨_, _, hp0, hpF, himp⟩ := hadm.2 f hf
  have hq_nn : 0 ≤ (f.1 : ℚ) * absPosQ o.least_fill :=
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt (absPosQ_pos o.least_fill hord.2.2.1))
  have hnotional :
      ((f.1 : ℚ) * absPosQ o.least_fill) * f.2 ≤
        match o.side with | .Buy => absQ o.quantity * absQ o.limit | .Sell => absQ o.quantity * F := by
    cases hside : o.side with
    | Buy =>
      rw [hside] at himp
      have hL0 : 0 ≤ absQ o.limit := le_trans hp0 himp
      exact mul_le_mul hq_le himp hp0 (le_trans hq_nn hq_le)
    | Sell =>
      exact mul_le_mul hq_le hpF hp0 (le_trans hq_nn hq_le)
  unfold venuePerFillFee
  have hsome : (firstTierRate tiers.val (((f.1 : ℚ) * absPosQ o.least_fill) * f.2)).isSome = true := by
    apply firstTierRate_isSome_of_exists
    obtain ⟨t, ht, htcov⟩ := hcov
    refine ⟨t, ht, ?_⟩
    cases hu : t.upper_notional with
    | None => trivial
    | Some up =>
      rw [hu] at htcov; dsimp only at htcov
      cases hside : o.side <;> rw [hside] at hnotional htcov <;> exact le_trans hnotional htcov
  rw [Option.isSome_map]
  exact hsome

/-! ## 3. PMUS taker/maker interleaving, bridge helpers & precision witness -/

/-- Interleave zero fee postings at maker positions (`false`) while consuming taker fee postings
in order at taker positions (`true`). -/
def interleaveMakerZeroFees {α : Type} : List (Bool × α) → List ℚ → List ℚ
  | [], _ => []
  | (false, _) :: rest, tfees => 0 :: interleaveMakerZeroFees rest tfees
  | (true, _) :: rest, [] => 0 :: interleaveMakerZeroFees rest []
  | (true, _) :: rest, c :: cs => c :: interleaveMakerZeroFees rest cs

theorem interleaveMakerZeroFees_length {α : Type}
    (all : List (Bool × α)) (tfees : List ℚ) :
    (interleaveMakerZeroFees all tfees).length = all.length := by
  induction all generalizing tfees with
  | nil => simp [interleaveMakerZeroFees]
  | cons x xs ih =>
    rcases x with ⟨b, a⟩
    cases b with
    | false => simp [interleaveMakerZeroFees, ih]
    | true => cases tfees <;> simp [interleaveMakerZeroFees, ih]

theorem interleaveMakerZeroFees_take_sum {α : Type}
    (all : List (Bool × α)) (tfees : List ℚ) (j : Nat) :
    ((interleaveMakerZeroFees all tfees).take j).sum =
      (tfees.take ((all.take j).filter Prod.fst).length).sum := by
  induction all generalizing tfees j with
  | nil => simp [interleaveMakerZeroFees]
  | cons x xs ih =>
    cases j with
    | zero => simp
    | succ j =>
      rcases x with ⟨b, a⟩
      cases b with
      | false =>
        simp only [interleaveMakerZeroFees, List.take_succ_cons, List.sum_cons, zero_add,
          List.filter_cons, Bool.false_eq_true, ↓reduceIte]
        exact ih tfees j
      | true =>
        cases tfees with
        | nil =>
          simp only [interleaveMakerZeroFees, List.take_succ_cons, List.sum_cons, zero_add,
            List.take_nil, List.sum_nil]
          have := ih [] j
          simpa using this
        | cons c cs =>
          simp only [interleaveMakerZeroFees, List.take_succ_cons, List.sum_cons,
            List.filter_cons, ↓reduceIte, List.length_cons]
          rw [ih cs j]

theorem interleaveMakerZeroFees_mem {α : Type}
    (all : List (Bool × α)) (tfees : List ℚ) (c : ℚ)
    (hc : c ∈ interleaveMakerZeroFees all tfees) :
    c = 0 ∨ c ∈ tfees := by
  induction all generalizing tfees with
  | nil => simp [interleaveMakerZeroFees] at hc
  | cons x xs ih =>
    rcases x with ⟨b, a⟩
    cases b with
    | false =>
      simp only [interleaveMakerZeroFees, List.mem_cons] at hc
      rcases hc with rfl | htail
      · exact Or.inl rfl
      · exact ih tfees htail
    | true =>
      cases tfees with
      | nil =>
        simp only [interleaveMakerZeroFees, List.mem_cons] at hc
        rcases hc with rfl | htail
        · exact Or.inl rfl
        · exact ih [] htail
      | cons c0 cs =>
        simp only [interleaveMakerZeroFees, List.mem_cons] at hc
        rcases hc with rfl | htail
        · exact Or.inr (List.mem_cons_self ..)
        · rcases ih cs htail with h0 | hm
          · exact Or.inl h0
          · exact Or.inr (List.mem_cons_of_mem c0 hm)

theorem filter_taker_raw_sum_eq (rate ℓ F : ℚ)
    (all : List (Bool × (ℕ × ℚ))) (j : Nat) :
    quadRawSum ℓ F ((all.take j).map Prod.snd) (takerRates rate (all.take j)) =
      (((all.take j).filter Prod.fst).map fun x =>
        quadRaw rate ((x.2.1 : ℚ) * ℓ) x.2.2 F).sum := by
  unfold quadRawSum takerRates
  generalize all.take j = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨b, f⟩
    cases b with
    | false =>
      simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, Bool.false_eq_true, ↓reduceIte,
        List.filter_cons, quadRaw, SemArb.World.quadraticRawFeeForPayout, zero_mul, zero_div, zero_add]
      exact ih
    | true =>
      simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, ↓reduceIte, List.filter_cons]
      rw [ih]

/-- **PMUS mixed taker + zero-fee maker interleaving lemma (`pmus_mixed_taker_maker_interleave_bounded`):**
Inserting zero-fee maker fills at arbitrary positions around a taker subsequence whose postings
obey the cumulative prefix cap preserves the exact global cumulative cap at **every prefix `j`**,
using `takerRates rate (all.take j)` and the shared canonical `quadRawSum`. -/
theorem pmus_mixed_taker_maker_interleave_bounded
    (mode : SemArb.World.Rounding) (qm : SemArb.World.Quantum)
    (rate ℓ F : ℚ) (all : List (Bool × (ℕ × ℚ))) (takerFees : List ℚ)
    (_htlen : takerFees.length = (all.filter Prod.fst).length)
    (htmul : ∀ c ∈ takerFees, ∃ k : ℤ, c = (k : ℚ) * qm.val)
    (htcap : ∀ j : Nat, j ≤ (all.filter Prod.fst).length →
      (takerFees.take j).sum ≤
        mode.apply qm ((((all.filter Prod.fst).take j).map fun x =>
          quadRaw rate ((x.2.1 : ℚ) * ℓ) x.2.2 F).sum)) :
    let allFees := interleaveMakerZeroFees all takerFees
    allFees.length = all.length ∧
    (∀ c ∈ allFees, ∃ k : ℤ, c = (k : ℚ) * qm.val) ∧
    ∀ j : Nat, j ≤ all.length →
      (allFees.take j).sum ≤
        mode.apply qm (quadRawSum ℓ F ((all.take j).map Prod.snd) (takerRates rate (all.take j))) := by
  have hfilter_take : ∀ (xs : List (Bool × (ℕ × ℚ))) (j : Nat),
      (xs.take j).filter Prod.fst = (xs.filter Prod.fst).take ((xs.take j).filter Prod.fst).length := by
    intro xs
    induction xs with
    | nil => intro j; simp
    | cons x xs ih =>
      intro j
      cases j with
      | zero => simp
      | succ j =>
        rcases x with ⟨b, f⟩
        cases b with
        | false =>
          simp only [List.take_succ_cons, List.filter_cons, Bool.false_eq_true, ↓reduceIte]
          exact ih j
        | true =>
          simp only [List.take_succ_cons, List.filter_cons, ↓reduceIte, List.length_cons]
          exact congrArg (List.cons (true, f)) (ih j)
  refine ⟨interleaveMakerZeroFees_length all takerFees, ?_, ?_⟩
  · intro c hc
    rcases interleaveMakerZeroFees_mem all takerFees c hc with rfl | hm
    · exact ⟨0, by simp⟩
    · exact htmul c hm
  · intro j _hj
    rw [interleaveMakerZeroFees_take_sum, filter_taker_raw_sum_eq]
    conv_rhs => rw [hfilter_take all j]
    apply htcap
    have h1 : ∀ (ys : List (Bool × (ℕ × ℚ))) (k : Nat),
        ((ys.take k).filter Prod.fst).length ≤ (ys.filter Prod.fst).length := by
      intro ys; induction ys with
      | nil => intro _; simp
      | cons y ys ihy =>
        intro k; cases k with
        | zero => simp
        | succ k =>
          rcases y with ⟨b, _⟩
          cases b <;> simp [List.take_succ_cons] <;> exact ihy k
    exact h1 all j

theorem quadRaw_sum_eq_of_forall2 (rate ℓ F : ℚ)
    (fts : List fees.FillTerm) (xs : List (Bool × (ℕ × ℚ)))
    (h : List.Forall₂ (fun (ft : fees.FillTerm) (x : Bool × (ℕ × ℚ)) =>
      absQ ft.qty = (x.2.1 : ℚ) * ℓ ∧ absQ ft.yes_price = x.2.2) fts xs) :
    (fts.map fun f => quadRaw rate (absQ f.qty) (absQ f.yes_price) F).sum =
      (xs.map fun x => quadRaw rate ((x.2.1 : ℚ) * ℓ) x.2.2 F).sum := by
  induction h with
  | nil => simp
  | cons hhd _ ih => simp only [List.map_cons, List.sum_cons, hhd.1, hhd.2, ih]

theorem admissibleFills_take (order : funding.OrderSpec) (hord : OrderSpecWF order)
    (F : ℚ) (all : List (Bool × (ℕ × ℚ))) (j : Nat)
    (hadm : AdmissibleFills order F (all.map Prod.snd)) :
    AdmissibleFills order F ((all.take j).map Prod.snd) := by
  refine ⟨?_, ?_⟩
  · have h1 : ∀ (ys : List (ℕ × ℚ)) (k : Nat), ((ys.take k).map Prod.fst).sum ≤ (ys.map Prod.fst).sum := by
      intro ys; induction ys with
      | nil => intro _; simp
      | cons y ys ihy =>
        intro k; cases k with
        | zero => simp
        | succ k => simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; linarith [ihy k]
    have hle_sum : (((all.take j).map Prod.snd).map Prod.fst).sum ≤ ((all.map Prod.snd).map Prod.fst).sum := by
      simpa [List.map_take] using h1 (all.map Prod.snd) j
    have hcast : ((((all.take j).map Prod.snd).map Prod.fst).sum : ℚ) ≤
        (((all.map Prod.snd).map Prod.fst).sum : ℚ) := by exact_mod_cast hle_sum
    exact le_trans (mul_le_mul_of_nonneg_right hcast (le_of_lt (absPosQ_pos order.least_fill hord.2.2.1))) hadm.1
  · intro f hf
    rw [List.map_take] at hf
    exact hadm.2 f (List.mem_of_mem_take hf)

theorem forall2_take {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (k : Nat) : List.Forall₂ R (xs.take k) (ys.take k) := by
  induction h generalizing k with
  | nil => simp
  | cons hxy _ ih =>
    cases k with
    | zero => simp
    | succ k => simp only [List.take_succ_cons]; exact List.Forall₂.cons hxy (ih k)

theorem post_of_eq_ok {α : Type} {m : Result α} {v : α} {P : α → Prop}
    (hm : m ⦃ r => P r ⦄) (heq : m = ok v) : P v := by
  rw [heq, spec_ok] at hm; exact hm

theorem venueCashOut_quadCum_apply
    {rate reb : num.Q} {mode : amount.Rounding} {quantum : num.PosQ}
    {hs : FeeScheduleWF (.QuadraticCumulative rate mode quantum reb)}
    {side : schema.Side} {leastFill F : ℚ} {grid : SemArb.World.Quantum}
    {fills : List (ℕ × ℚ)} {bound : ℚ}
    (hvc : VenueCashOutBounded (.QuadraticCumulative rate mode quantum reb) hs side leastFill F grid fills bound)
    (hqm : PosQWF quantum)
    (rates posted : List ℚ)
    (hrlen : rates.length = fills.length) (hplen : posted.length = fills.length)
    (hrts : ∀ r ∈ rates, 0 ≤ r ∧ r ≤ absQ rate)
    (hpmul : ∀ c ∈ posted, ∃ k : ℤ, c = (k : ℚ) * absPosQ quantum)
    (hcap : posted.sum ≤ (absRounding mode).apply (absQuantum quantum hqm) (quadRawSum leastFill F fills rates)) :
    alignedDebitSum side leastFill F grid fills posted ≤ bound := by
  have hqeq : absQuantum quantum hs.2.1 = absQuantum quantum hqm := rfl
  exact hvc rates posted hrlen hplen hrts hpmul (by rw [hqeq]; exact hcap)

/-- **7. Precision witness (`pmus_ten_at_half_precision`, strictly separated from soundness):**
For PMUS `10 @ $0.50` (`θ = 0.0695`, `α = $0.01`, `g = $0.0001`), the gate formula reserves
`$5.1788` while the exact attainable global-cap maximum is `$5.17` (`$0.0088` excess). -/
theorem pmus_ten_at_half_precision :
    let qm : SemArb.World.Quantum := ⟨1 / 100, by norm_num⟩
    let grid : SemArb.World.Quantum := ⟨1 / 10000, by norm_num⟩
    let raw : ℚ := quadRaw (695 / 10000) 10 (1 / 2) 1
    let gateBound : ℚ := SemArb.World.Rounding.up.apply grid (10 * (1 / 2) + raw + roundingSlack .halfEven qm)
    let exactMax : ℚ := 10 * (1 / 2) + SemArb.World.Rounding.halfEven.apply qm raw
    raw = 17375 / 100000 ∧
    gateBound = 51788 / 10000 ∧
    exactMax = 517 / 100 ∧
    gateBound - exactMax = 88 / 10000 := by
  have hraw : quadRaw (695 / 10000) 10 (1 / 2) 1 = 17375 / 100000 := by
    unfold quadRaw SemArb.World.quadraticRawFeeForPayout; norm_num
  have hceil : SemArb.World.Rounding.up.apply ⟨1 / 10000, by norm_num⟩
      (10 * (1 / 2) + (17375 / 100000) + (1 / 100) / 2) = 51788 / 10000 := by
    unfold SemArb.World.Rounding.apply SemArb.World.Rounding.steps
    have hdiv : (10 * (1 / 2 : ℚ) + 17375 / 100000 + (1 / 100) / 2) / (1 / 10000) = 517875 / 10 := by norm_num
    rw [hdiv]
    have hc : ⌈(517875 / 10 : ℚ)⌉ = 51788 := by rw [Int.ceil_eq_iff]; norm_num
    rw [hc]; norm_num
  have hhe : SemArb.World.Rounding.halfEven.apply ⟨1 / 100, by norm_num⟩ (17375 / 100000) = 17 / 100 := by
    unfold SemArb.World.Rounding.apply SemArb.World.Rounding.steps
    have hdiv : (17375 / 100000 : ℚ) / (1 / 100) = 17375 / 1000 := by norm_num
    rw [hdiv]
    have hfl : ⌊(17375 / 1000 : ℚ)⌋ = 17 := by rw [Int.floor_eq_iff]; norm_num
    rw [hfl]
    norm_num
  refine ⟨hraw, ?_, ?_, ?_⟩
  · dsimp only [roundingSlack]; rw [hraw]; exact hceil
  · rw [hraw, hhe]; norm_num
  · dsimp only [roundingSlack]; rw [hraw, hceil, hhe]; norm_num


end Funding
end Realization
end SemArb
