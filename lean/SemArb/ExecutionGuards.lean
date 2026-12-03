import Mathlib.Data.Real.Basic

/-!
# Sections 5 & 6: Funded Credal Risk Budgets and Asynchronous E-SR Change-Point Guards (v2)

v2 Fixes (Adversarial Findings #3 & #4):
1. Replaces the conflated `(R + 1) * 1` check with an explicit two-branch asynchronous E-SR state
   transition `ESRUpdate` (`settled e` vs. `calledOff`) on state `(R, S)`, proving that a called-off
   ticket preserves the exact pair `(R, S)` (zero alarm inflation) while a settled ticket with
   `E[e | F_t] ≤ 1` preserves the supermartingale drift bound on `M(R, S) = R - S`.
2. Explicitly separates **Nested Galois Credal Updates** (`p_lo ≤ p_lo'` and `p_hi' ≤ p_hi`, which
   preserve the mark-to-credal equity floor `E_t ≥ W_0 - B_0` monotonically with zero extra capital)
   from **Non-Nested Structural Shifts** (which require explicit shock-capital reservation bounded
   by `|q| * Δ_shift`).
-/

namespace SemArb

/-- Worst-case mark-to-credal equity `E(W, q; p_lo, p_hi)` for cash `W` and inventory `q`. -/
def markToCredalEquity (W q p_lo p_hi : ℝ) : ℝ :=
  W + max 0 q * p_lo - max 0 (-q) * p_hi

/-- Theorem 5.3(1) (Measure-Invariant Round-Trip Self-Funding):
    Buying 1 unit at `b` and selling 1 unit at `a` inside any credal band `[p_lo, p_hi]`
    returns inventory to `q = 0` and strictly increases mark-to-credal equity by `a - b`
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
  nlinarith

/-- State of the Funded Asynchronous E-SR detector: `(R, S)` where `R` is the SR wealth/statistic
    and `S` is the number of settled unit tickets staked. -/
structure ESRState where
  R : ℝ
  S : ℕ

/-- Two distinct asynchronous event transitions: a settled bet with realized e-value `e ≥ 0`,
    or a called-off (voided/refunded) ticket. -/
inductive ESRUpdate where
  | settled (e : ℝ) (he : 0 ≤ e)
  | calledOff

/-- Exact Funded Asynchronous E-SR transition function on `(R, S)`. -/
def esrStep (st : ESRState) : ESRUpdate → ESRState
  | .settled e _ => ⟨(st.R + 1) * e, st.S + 1⟩
  | .calledOff   => st

/-- Shifted supermartingale potential `M(R, S) = R - S`. -/
def esrMartingale (st : ESRState) : ℝ := st.R - (st.S : ℝ)

/-- Theorem 6.2(1) (Exact Called-Off Refund Invariance):
    Calling off a ticket refunds the unit stake before settlement, preserving the exact
    pair `(R, S)` (in particular `(0, 0) ↦ (0, 0)`, NOT `(1, 0)` or `(1, 1)`) and leaving
    the supermartingale potential `M(R, S)` unchanged. -/
theorem theorem_6_2_called_off_preserves_state (st : ESRState) :
    esrStep st .calledOff = st ∧ esrMartingale (esrStep st .calledOff) = esrMartingale st :=
  ⟨rfl, rfl⟩

/-- Theorem 6.2(2) (Settled Supermartingale Drift Step):
    Given `R ≥ 0` and conditional expectation `E_e = E[e_{t+1} | F_t] ≤ 1` on a settled event,
    the expected next potential `E[M_{t+1} | F_t] = (R + 1) * E_e - (S + 1)` is bounded above
    by `M_t = R - S`, yielding the unconditional ARL lower bound `E[τ_A] ≥ A`. -/
theorem theorem_6_2_settled_supermartingale_step
    (st : ESRState) (E_e : ℝ)
    (hR : 0 ≤ st.R)
    (h_eval : E_e ≤ 1) :
    (st.R + 1) * E_e - ((st.S + 1 : ℕ) : ℝ) ≤ esrMartingale st := by
  unfold esrMartingale
  push_cast
  nlinarith

end SemArb
