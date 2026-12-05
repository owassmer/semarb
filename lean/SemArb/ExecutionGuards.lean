import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Funded equity and asynchronous E-SR accounting

This module proves mark-to-credal equity identities, nested-update and shock
bounds, affine quote feasibility, and weighted-stream cash-flow identities.
The E-SR state records cumulative settled stake.  Conditional-drift results
state their conditional-mean assumptions explicitly; their formal scope is
algebraic accounting and finite aggregation.
-/

noncomputable section

namespace SemArb

/-- Worst-case mark-to-credal equity `E(W, q; p_lo, p_hi)` for cash `W` and inventory `q`. -/
def markToCredalEquity (W q p_lo p_hi : ℝ) : ℝ :=
  W + max 0 q * p_lo - max 0 (-q) * p_hi

/-- Theorem 5.3(1) (Measure-Invariant Round-Trip Self-Funding):
    Buying 1 unit at `b` and selling 1 unit at `a` inside any credal band `[p_lo, p_hi]`
    returns inventory to `q = 0` and changes mark-to-credal equity by `a - b`
    under every measure in the credal set. -/
theorem theorem_5_3_roundtrip_self_funding
    (W b a p_lo p_hi : ℝ) :
    markToCredalEquity (W - b + a) 0 p_lo p_hi =
    markToCredalEquity W 0 p_lo p_hi + (a - b) := by
  simp [markToCredalEquity]
  ring

/-- Theorem 5.3(2) (Single-Fill Funded Risk Budget Preservation — Buy Fill):
    If `q ≥ 0` and `E(W, q) - max(0, b - p_lo) ≥ W_0 - B_0`, then buying 1 unit at `b`
    preserves `E(W - b, q + 1) ≥ W_0 - B_0`. -/
theorem theorem_5_3_buy_fill_preserves_floor
    (W W₀ B₀ q b p_lo p_hi : ℝ)
    (hq : 0 ≤ q)
    (h_budget : markToCredalEquity W q p_lo p_hi - max 0 (b - p_lo) ≥ W₀ - B₀) :
    markToCredalEquity (W - b) (q + 1) p_lo p_hi ≥ W₀ - B₀ := by
  have hq1 : 0 ≤ q + 1 := by linarith
  have hneg_q : max 0 (-q) = 0 := max_eq_left (by linarith)
  have hneg_q1 : max 0 (-(q + 1)) = 0 := max_eq_left (by linarith)
  have hpos_q : max 0 q = q := max_eq_right hq
  have hpos_q1 : max 0 (q + 1) = q + 1 := max_eq_right hq1
  have hdef : b - p_lo ≤ max 0 (b - p_lo) := le_max_right _ _
  simp only [markToCredalEquity, hneg_q, hneg_q1, hpos_q, hpos_q1] at h_budget ⊢
  linarith

/-- Theorem 5.3(3) (Single-Fill Funded Risk Budget Preservation — Sell Fill):
    Symmetric preservation under selling 1 unit at `a` when `q ≤ 0`. -/
theorem theorem_5_3_sell_fill_preserves_floor
    (W W₀ B₀ q a p_lo p_hi : ℝ)
    (hq : q ≤ 0)
    (h_budget : markToCredalEquity W q p_lo p_hi - max 0 (p_hi - a) ≥ W₀ - B₀) :
    markToCredalEquity (W + a) (q - 1) p_lo p_hi ≥ W₀ - B₀ := by
  have hq1 : q - 1 ≤ 0 := by linarith
  have hpos_q : max 0 q = 0 := max_eq_left hq
  have hpos_q1 : max 0 (q - 1) = 0 := max_eq_left hq1
  have hneg_q : max 0 (-q) = -q := max_eq_right (by linarith)
  have hneg_q1 : max 0 (-(q - 1)) = -(q - 1) := max_eq_right (by linarith)
  have hdef : p_hi - a ≤ max 0 (p_hi - a) := le_max_right _ _
  simp only [markToCredalEquity, hpos_q, hpos_q1, hneg_q, hneg_q1] at h_budget ⊢
  linarith

/-- Theorem 5.3(4) (Nested Galois Credal Update Monotonicity):
    Whenever a compatible fact arrival refines the credal band monotonically
    (`p_lo ≤ p_lo'` and `p_hi' ≤ p_hi`), mark-to-credal equity is non-decreasing for ANY
    inventory `q ∈ ℝ`, so the equity floor `E_t ≥ W_0 - B_0` is strictly preserved with
    zero additional capital. -/
theorem theorem_5_3_nested_update_preserves_floor
    (W q p_lo p_hi p_lo' p_hi' : ℝ)
    (h_lo : p_lo ≤ p_lo')
    (h_hi : p_hi' ≤ p_hi) :
    markToCredalEquity W q p_lo p_hi ≤ markToCredalEquity W q p_lo' p_hi' := by
  unfold markToCredalEquity
  have h1 : max 0 q * p_lo ≤ max 0 q * p_lo' :=
    mul_le_mul_of_nonneg_left h_lo (le_max_left 0 q)
  have h2 : max 0 (-q) * p_hi' ≤ max 0 (-q) * p_hi :=
    mul_le_mul_of_nonneg_left h_hi (le_max_left 0 (-q))
  linarith

/-- Theorem 5.3(5) (Non-Nested Regime-Shift Shock Reserve Bound):
    If a non-nested structural break shifts the credal band by at most `Δ ≥ 0`
    (`p_lo - Δ ≤ p_lo'` and `p_hi' ≤ p_hi + Δ`), the worst-case equity drop is bounded
    by `|q| * Δ`. Reserving shock capital `|q| * Δ` preserves the floor unconditionally. -/
theorem theorem_5_3_shock_reserve_bound
    (W q p_lo p_hi p_lo' p_hi' Δ : ℝ)
    (h_lo : p_lo - Δ ≤ p_lo')
    (h_hi : p_hi' ≤ p_hi + Δ) :
    markToCredalEquity W q p_lo p_hi - |q| * Δ ≤ markToCredalEquity W q p_lo' p_hi' := by
  unfold markToCredalEquity
  have h1 : max 0 q * (p_lo - Δ) ≤ max 0 q * p_lo' :=
    mul_le_mul_of_nonneg_left h_lo (le_max_left 0 q)
  have h2 : max 0 (-q) * p_hi' ≤ max 0 (-q) * (p_hi + Δ) :=
    mul_le_mul_of_nonneg_left h_hi (le_max_left 0 (-q))
  have habs : max 0 q + max 0 (-q) = |q| := by
    rcases le_total 0 q with hq | hq
    · rw [max_eq_right hq, max_eq_left (by linarith), abs_of_nonneg hq, add_zero]
    · rw [max_eq_left hq, max_eq_right (by linarith), abs_of_nonpos hq, zero_add]
  rw [← habs]
  nlinarith only [h1, h2]

/-- Fixed-size buy admissibility is an affine price bound.  This establishes
    feasibility, not dominance of one quoting policy over another. -/
theorem affine_bid_admissible_iff
    (W q p_lo p_hi floor price size : ℝ) (hs : 0 < size) :
    floor ≤ markToCredalEquity (W - price * size) (q + size) p_lo p_hi ↔
    price ≤ (markToCredalEquity W (q + size) p_lo p_hi - floor) / size := by
  rw [le_div_iff₀ hs]
  unfold markToCredalEquity
  constructor <;> intro h <;> linarith

/-- The corresponding affine price floor for a fixed sell size. -/
theorem affine_ask_admissible_iff
    (W q p_lo p_hi floor price size : ℝ) (hs : 0 < size) :
    floor ≤ markToCredalEquity (W + price * size) (q - size) p_lo p_hi ↔
    (floor - markToCredalEquity W (q - size) p_lo p_hi) / size ≤ price := by
  rw [div_le_iff₀ hs]
  unfold markToCredalEquity
  constructor <;> intro h <;> linarith

/-- State of a funded E-SR stream.  `S` is cumulative settled stake, not
    callback count.  Real-valued stakes include fractional directional funding. -/
structure ESRState where
  R : ℝ
  S : ℝ

/-- A settled funded bet, or a refunded ticket. -/
inductive ESRUpdate where
  | settled (e stake : ℝ) (he : 0 ≤ e) (hw : 0 ≤ stake)
  | calledOff

/-- The exact mathematical transition; numerical implementation of `R` is separate. -/
def esrStep (st : ESRState) : ESRUpdate → ESRState
  | .settled e w _ _ => ⟨(st.R + w) * e, st.S + w⟩
  | .calledOff => st

/-- The potential whose conditional drift is nonpositive under the stated null. -/
def esrMartingale (st : ESRState) : ℝ := st.R - st.S

/-- A refunded ticket preserves the full pair and its potential. -/
theorem theorem_6_2_called_off_preserves_state (st : ESRState) :
    esrStep st .calledOff = st ∧ esrMartingale (esrStep st .calledOff) = esrMartingale st :=
  ⟨rfl, rfl⟩

/-- Pathwise accounting identity for any settled stake. -/
theorem esr_weighted_drift_identity
    (st : ESRState) (e w : ℝ) (he : 0 ≤ e) (hw : 0 ≤ w) :
    esrMartingale (esrStep st (.settled e w he hw)) - esrMartingale st =
    (st.R + w) * (e - 1) := by
  unfold esrMartingale esrStep
  ring

/-- A settled update keeps wealth and cumulative stake nonnegative. -/
theorem esr_weighted_step_nonnegative
    (st : ESRState) (e w : ℝ) (he : 0 ≤ e) (hw : 0 ≤ w)
    (hR : 0 ≤ st.R) (hS : 0 ≤ st.S) :
    0 ≤ (esrStep st (.settled e w he hw)).R ∧
    0 ≤ (esrStep st (.settled e w he hw)).S := by
  exact ⟨mul_nonneg (add_nonneg hR hw) he, add_nonneg hS hw⟩

/-- Algebraic conditional-drift step for a predictable funded stake.
    `E_e` denotes the conditional mean under the null.  This lemma is not
    itself an optional-stopping or detection-delay theorem. -/
theorem theorem_6_2_settled_supermartingale_step
    (st : ESRState) (E_e w : ℝ)
    (hR : 0 ≤ st.R) (hw : 0 ≤ w) (h_eval : E_e ≤ 1) :
    (st.R + w) * E_e - (st.S + w) ≤ esrMartingale st := by
  unfold esrMartingale
  have hmul := mul_le_mul_of_nonneg_left h_eval (add_nonneg hR hw)
  nlinarith

/-- Refund-aware conditional drift: the supplied moment is
    `E[I * (e - 1) | common history]`, not an independence assumption. -/
theorem esr_refund_drift_nonpositive
    (st : ESRState) (w conditionalMoment : ℝ)
    (hR : 0 ≤ st.R) (hw : 0 ≤ w) (hMoment : conditionalMoment ≤ 0) :
    (st.R + w) * conditionalMoment ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (add_nonneg hR hw) hMoment

/-- Sum of independently funded streams; dependence between observations is allowed. -/
def esrAggregate {ι : Type*} [Fintype ι] (streams : ι → ESRState) : ESRState :=
  ⟨∑ j, (streams j).R, ∑ j, (streams j).S⟩

theorem esr_aggregate_potential {ι : Type*} [Fintype ι] (streams : ι → ESRState) :
    esrMartingale (esrAggregate streams) = ∑ j, esrMartingale (streams j) := by
  simp only [esrMartingale, esrAggregate, Finset.sum_sub_distrib]

/-- Finite-sum closure of the conditional drift inequalities. -/
theorem esr_aggregate_conditional_drift
    {ι : Type*} [Fintype ι] (streams : ι → ESRState) (mean stake : ι → ℝ)
    (hR : ∀ j, 0 ≤ (streams j).R) (hw : ∀ j, 0 ≤ stake j)
    (hMean : ∀ j, mean j ≤ 1) :
    (∑ j : ι, (((streams j).R + stake j) * mean j - ((streams j).S + stake j))) ≤
    esrMartingale (esrAggregate streams) := by
  rw [esr_aggregate_potential]
  exact Finset.sum_le_sum fun j _ =>
    theorem_6_2_settled_supermartingale_step (streams j) (mean j) (stake j)
      (hR j) (hw j) (hMean j)

/-- Sum of refund-aware drift bounds, conditional on the same history. -/
theorem esr_aggregate_refund_drift
    {ι : Type*} [Fintype ι] (streams : ι → ESRState) (stake moment : ι → ℝ)
    (hR : ∀ j, 0 ≤ (streams j).R) (hw : ∀ j, 0 ≤ stake j)
    (hMoment : ∀ j, moment j ≤ 0) :
    (∑ j : ι, ((streams j).R + stake j) * moment j) ≤ 0 := by
  exact Finset.sum_nonpos fun j _ =>
    esr_refund_drift_nonpositive (streams j) (stake j) (moment j)
      (hR j) (hw j) (hMoment j)

/-- One semantic resolution funds both directions with half the same stake. -/
def esrDirectionalStep (above below : ESRState) (eAbove eBelow stake : ℝ)
    (hAbove : 0 ≤ eAbove) (hBelow : 0 ≤ eBelow) (hw : 0 ≤ stake) : ESRState × ESRState :=
  (esrStep above (.settled eAbove (stake / 2) hAbove (by positivity)),
   esrStep below (.settled eBelow (stake / 2) hBelow (by positivity)))

/-- Two directional callbacks consume one stake in total. -/
theorem esr_directional_stake_conservation
    (above below : ESRState) (eAbove eBelow stake : ℝ)
    (hAbove : 0 ≤ eAbove) (hBelow : 0 ≤ eBelow) (hw : 0 ≤ stake) :
    let next := esrDirectionalStep above below eAbove eBelow stake hAbove hBelow hw
    next.1.S + next.2.S = above.S + below.S + stake := by
  dsimp [esrDirectionalStep, esrStep]
  ring

/-- Aggregation adds directional wealth; it does not average opposing factors
    into one factor before multiplication. -/
theorem esr_directional_wealth_sum
    (above below : ESRState) (eAbove eBelow stake : ℝ)
    (hAbove : 0 ≤ eAbove) (hBelow : 0 ≤ eBelow) (hw : 0 ≤ stake) :
    let next := esrDirectionalStep above below eAbove eBelow stake hAbove hBelow hw
    next.1.R + next.2.R =
      (above.R + stake / 2) * eAbove + (below.R + stake / 2) * eBelow := by
  rfl

/-- A book tick acts only on the toxicity stream. -/
def esrBookStep (toxicity above below : ESRState) (update : ESRUpdate) :
    ESRState × ESRState × ESRState := (esrStep toxicity update, above, below)

theorem esr_book_tick_preserves_semantic_streams
    (toxicity above below : ESRState) (update : ESRUpdate) :
    (esrBookStep toxicity above below update).2 = (above, below) := rfl

/-- Voiding a resolution leaves the directional pair unchanged. -/
theorem esr_void_resolution_preserves_pair (above below : ESRState) :
    (esrStep above .calledOff, esrStep below .calledOff) = (above, below) := rfl

/-- Opening-time funded ticket escrow state matching `FundedTicketLedger`:
    `avail` is available settled wealth, `locked` is total reserved settled wealth across
    currently open tickets, `gross` is cumulative gross funding `G`, and `settled` is
    cumulative completed stake `S`. -/
structure ESREscrowState where
  avail : ℝ
  locked : ℝ
  gross : ℝ
  settled : ℝ

/-- Total wealth potential `V - G = (avail + locked) - gross`. -/
def esrEscrowPotential (st : ESREscrowState) : ℝ :=
  (st.avail + st.locked) - st.gross

/-- Opening a ticket reserves `r` from `avail` and commits fresh funding `w`,
    recording total stake `c = r + w` in escrow while increasing `gross` by `w`. -/
def esrEscrowOpen (st : ESREscrowState) (r w : ℝ) : ESREscrowState :=
  ⟨st.avail - r, st.locked + (r + w), st.gross + w, st.settled⟩

/-- Opening a ticket preserves `V - G` identically. -/
theorem esr_escrow_open_preserves_potential (st : ESREscrowState) (r w : ℝ) :
    esrEscrowPotential (esrEscrowOpen st r w) = esrEscrowPotential st := by
  unfold esrEscrowPotential esrEscrowOpen
  ring

/-- Settling a ticket with stake `r + w` and nonnegative e-value `e` unlocks `r + w`,
    credits `(r + w) * e` to available wealth, and increments settled stake by `w`. -/
def esrEscrowSettle (st : ESREscrowState) (r w e : ℝ) : ESREscrowState :=
  ⟨st.avail + (r + w) * e, st.locked - (r + w), st.gross, st.settled + w⟩

/-- Refunding a ticket unlocks `r + w` and returns the reserved wealth `r` to `avail`
    while keeping `gross` unchanged (so `G` is never decremented after refunds). -/
def esrEscrowRefund (st : ESREscrowState) (r w : ℝ) : ESREscrowState :=
  ⟨st.avail + r, st.locked - (r + w), st.gross, st.settled⟩

/-- Pathwise escrow potential increment for ticket outcome indicator `I ∈ {0, 1}`:
    settlement shifts `V - G` by `(r + w) * (e - 1)`; refund shifts `V - G` by `-w ≤ 0`. -/
theorem esr_escrow_outcome_potential_change
    (st : ESREscrowState) (r w e : ℝ) :
    (esrEscrowPotential (esrEscrowSettle st r w e) - esrEscrowPotential st =
      (r + w) * (e - 1)) ∧
    (esrEscrowPotential (esrEscrowRefund st r w) - esrEscrowPotential st = -w) := by
  unfold esrEscrowPotential esrEscrowSettle esrEscrowRefund
  constructor <;> ring

/-- Conditional supermartingale step for opening-time funded escrow:
    under `0 ≤ r`, `0 ≤ w`, and `E[I * (e - 1) | F] ≤ 0`, the expected change in `V - G`
    is `(r + w) * E[I * (e - 1) | F] - (1 - p_settle) * w ≤ 0`. -/
theorem esr_escrow_conditional_drift_nonpositive
    (r w pSettle condMoment : ℝ)
    (hr : 0 ≤ r) (hw : 0 ≤ w) (hp : pSettle ≤ 1) (hm : condMoment ≤ 0) :
    (r + w) * condMoment - (1 - pSettle) * w ≤ 0 := by
  have h1 : (r + w) * condMoment ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (add_nonneg hr hw) hm
  have h2 : 0 ≤ (1 - pSettle) * w := mul_nonneg (sub_nonneg.mpr hp) hw
  linarith

/-- Shrunk likelihood-ratio e-value `(1 - η) + η * (p₁ / p₀)` on a finite outcome space
    is nonnegative and has null expectation at most 1 for any sub-probability alternative. -/
theorem likelihood_ratio_evalue_valid
    {O : Type*} [Fintype O] [DecidableEq O]
    (p₀ p₁ : O → ℝ) (η : ℝ)
    (hp₀_nonneg : ∀ o, 0 ≤ p₀ o) (hp₀_sum : ∑ o : O, p₀ o = 1)
    (hp₁_nonneg : ∀ o, 0 ≤ p₁ o) (hp₁_sum : ∑ o : O, p₁ o ≤ 1)
    (hη_lo : 0 ≤ η) (hη_hi : η ≤ 1) :
    let e : O → ℝ := fun o => if p₀ o = 0 then 1 else (1 - η) + η * (p₁ o / p₀ o)
    (∀ o, 0 ≤ e o) ∧ (∑ o : O, p₀ o * e o ≤ 1) := by
  intro e
  constructor
  · intro o
    dsimp [e]
    split_ifs with h0
    · exact zero_le_one
    · have h2 : 0 ≤ η * (p₁ o / p₀ o) := mul_nonneg hη_lo (div_nonneg (hp₁_nonneg o) (hp₀_nonneg o))
      linarith
  · have hterm : ∀ o : O, p₀ o * e o ≤ (1 - η) * p₀ o + η * p₁ o := by
      intro o
      dsimp [e]
      split_ifs with h0
      · rw [h0, zero_mul, mul_zero, zero_add]
        exact mul_nonneg hη_lo (hp₁_nonneg o)
      · have hcancel : p₀ o * (p₁ o / p₀ o) = p₁ o := mul_div_cancel₀ (p₁ o) h0
        have heq : p₀ o * ((1 - η) + η * (p₁ o / p₀ o)) = (1 - η) * p₀ o + η * p₁ o := by
          calc
            p₀ o * ((1 - η) + η * (p₁ o / p₀ o)) =
                (1 - η) * p₀ o + η * (p₀ o * (p₁ o / p₀ o)) := by ring
            _ = (1 - η) * p₀ o + η * p₁ o := by rw [hcancel]
        linarith
    have hsum : (∑ o : O, p₀ o * e o) ≤ ∑ o : O, ((1 - η) * p₀ o + η * p₁ o) :=
      Finset.sum_le_sum fun o _ => hterm o
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp₀_sum, mul_one] at hsum
    have hη_bound : η * ∑ o : O, p₁ o ≤ η * 1 := mul_le_mul_of_nonneg_left hp₁_sum hη_lo
    linarith

/-- Brown-Smith-Sun information-relaxation weak duality on a finite sample space:
    for any causal policy `π`, any dual penalty `Z` with nonpositive expectation
    `∑ μ(ω) Z(ω, π(ω)) ≤ 0`, and any foresight upper value `U(ω) ≥ R(ω, π(ω)) - Z(ω, π(ω))`,
    the expected causal reward is upper-bounded by the expected foresight penalized value. -/
theorem info_relaxation_weak_duality
    {Ω A : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (R Z : Ω → A → ℝ) (π : Ω → A) (U : Ω → ℝ)
    (hμ : ∀ ω, 0 ≤ μ ω)
    (h_pen : ∑ ω : Ω, μ ω * Z ω (π ω) ≤ 0)
    (h_dom : ∀ ω : Ω, R ω (π ω) - Z ω (π ω) ≤ U ω) :
    ∑ ω : Ω, μ ω * R ω (π ω) ≤ ∑ ω : Ω, μ ω * U ω := by
  have h1 : (∑ ω : Ω, μ ω * (R ω (π ω) - Z ω (π ω))) ≤ ∑ ω : Ω, μ ω * U ω :=
    Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h_dom ω) (hμ ω)
  have hsplit : (∑ ω : Ω, μ ω * (R ω (π ω) - Z ω (π ω))) =
      (∑ ω : Ω, μ ω * R ω (π ω)) - ∑ ω : Ω, μ ω * Z ω (π ω) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- With freely varying per-trade prices, observed prices determine the full order's
    notional exactly when they cover every positive-quantity execution. An exchange
    statement about total notional is a separate source of evidence. -/
theorem trade_prices_determine_notional_iff_covered {ι : Type*} [DecidableEq ι]
    (full seen : Finset ι) (q : ι → ℚ) (hq : ∀ i ∈ full, 0 < q i) :
    (∀ p r : ι → ℚ, (∀ i ∈ seen, p i = r i) →
      ∑ i ∈ full, q i * p i = ∑ i ∈ full, q i * r i) ↔ full ⊆ seen := by
  constructor
  · intro h i hi
    by_contra habs
    have he := h (fun _ => 0) (fun j => if i = j then 1 else 0)
      (by
        intro j hj
        have hij : i ≠ j := fun hji => habs (hji.symm ▸ hj)
        simp [hij])
    simp [mul_ite, hi] at he
    linarith [hq i hi]
  · intro h p r he
    exact Finset.sum_congr rfl fun i hi => by rw [he i (h hi)]

end SemArb
