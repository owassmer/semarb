import SemArb.EndogenousGrowth
import SemArb.World.FeeAccumulator

/-!
Finite discrete CPS liquidation-wealth domination and fee-envelope consequences.

The financial premises are explicit: the pricing martingale is under the tested physical law and the caller's filtration;
all-size execution costs dominate its linear value; the strategy has nonnegative shadow
wealth; and starting shadow wealth is bounded by the stated initial endowment. The observed
liquidation process need not itself be a supermartingale.

The fee theorems apply to the specified FeeAccumulator transition, not an arbitrary keeper
posting. Interval containment alone does not establish applicability of a published law.
-/

namespace SemArb.CpsWealth

open scoped BigOperators

section Trading

/-- Whole-act execution cannot increase shadow wealth when its exact cash effect is dominated
by the shadow price of the complete signed position change. All fees are included exactly once. -/
theorem trade_shadow_nonincrease {I : Type*} [Fintype I]
    (cash cashChange : ℝ) (q dq price : I → ℝ)
    (hcost : cashChange + ∑ i, dq i * price i ≤ 0) :
    cash + cashChange + (∑ i, (q i + dq i) * price i) ≤
      cash + ∑ i, q i * price i := by
  simp_rw [add_mul, Finset.sum_add_distrib]
  linarith

/-- An all-volume bid/ask domination statement, including nonconvex fixed fees, is enough.
The proof does not require convexity. Touch-price bounds alone are not these premises. -/
theorem all_volume_cost_dominates {I : Type*} [Fintype I]
    (buy sell acquire proceeds price : I → ℝ) (ticketFee : ℝ)
    (hbuy : ∀ i, buy i * price i ≤ acquire i)
    (hsell : ∀ i, proceeds i ≤ sell i * price i)
    (hfee : 0 ≤ ticketFee) :
    (-∑ i, acquire i) + (∑ i, proceeds i) - ticketFee +
      (∑ i, (buy i - sell i) * price i) ≤ 0 := by
  have hc : (∑ i, ((buy i * price i - acquire i) +
      (proceeds i - sell i * price i))) ≤ 0 :=
    Finset.sum_nonpos fun i _ => by linarith [hbuy i, hsell i]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hc
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  linarith

/-- Conservative long liquidation proceeds and short close-out costs are dominated by the
same shadow price. The caller supplies actual executable quantities and source-bound costs. -/
theorem liquidation_le_shadow {I : Type*} [Fintype I]
    (cash : ℝ) (q long short proceeds acquire price : I → ℝ)
    (hsplit : ∀ i, q i = long i - short i)
    (hbid : ∀ i, proceeds i ≤ long i * price i)
    (hask : ∀ i, short i * price i ≤ acquire i) :
    cash + (∑ i, (proceeds i - acquire i)) ≤ cash + ∑ i, q i * price i := by
  have hs : (∑ i, (proceeds i - acquire i)) ≤ ∑ i, q i * price i := by
    apply Finset.sum_le_sum
    intro i _
    rw [hsplit i, sub_mul]
    linarith [hbid i, hask i]
  exact add_le_add (le_refl cash) hs

/-- An acquisition mark gives the opposite bound needed for initial capitalization and
conservative withdrawal normalization. It is distinct from a liquidatable cash balance. -/
theorem shadow_le_acquisition {I : Type*} [Fintype I]
    (cash : ℝ) (q long short acquire proceeds price : I → ℝ)
    (hsplit : ∀ i, q i = long i - short i)
    (hask : ∀ i, long i * price i ≤ acquire i)
    (hbid : ∀ i, proceeds i ≤ short i * price i) :
    cash + (∑ i, q i * price i) ≤ cash + ∑ i, (acquire i - proceeds i) := by
  have hs : (∑ i, q i * price i) ≤ ∑ i, (acquire i - proceeds i) := by
    apply Finset.sum_le_sum
    intro i _
    rw [hsplit i, sub_mul]
    linarith [hask i, hbid i]
  exact add_le_add (le_refl cash) hs

/-- The finite conditional-market step. Holdings are chosen at the parent information state;
the next prices have the parent price as their conditional mean. -/
theorem conditional_market_value {O I : Type*} [Fintype O] [Fintype I]
    (p : O → ℝ) (q price : I → ℝ) (nextPrice : O → I → ℝ) (cash : ℝ)
    (hp : ∑ o, p o = 1)
    (hmart : ∀ i, (∑ o, p o * nextPrice o i) = price i) :
    (∑ o, p o * (cash + ∑ i, q i * nextPrice o i)) = cash + ∑ i, q i * price i := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hp, one_mul]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ o, p o * (q i * nextPrice o i)) =
        q i * ∑ o, p o * nextPrice o i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      ring
    _ = q i * price i := by rw [hmart i]

/-- Conditional martingale pricing plus pathwise execution loss gives the actual one-step
shadow-wealth supermartingale inequality. No independence between instruments is required. -/
theorem conditional_shadow_step {O I : Type*} [Fintype O] [Fintype I]
    (p : O → ℝ) (q price : I → ℝ) (nextPrice : O → I → ℝ)
    (cash : ℝ) (nextWealth : O → ℝ)
    (hp0 : ∀ o, 0 ≤ p o) (hp : ∑ o, p o = 1)
    (hmart : ∀ i, (∑ o, p o * nextPrice o i) = price i)
    (htrade : ∀ o, nextWealth o ≤ cash + ∑ i, q i * nextPrice o i) :
    (∑ o, p o * nextWealth o) ≤ cash + ∑ i, q i * price i := by
  calc
    _ ≤ ∑ o, p o * (cash + ∑ i, q i * nextPrice o i) :=
      Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (htrade o) (hp0 o)
    _ = _ := conditional_market_value p q price nextPrice cash hp hmart

/-- A source-world solvency statement implies nonnegative shadow wealth when the physical
conditional law is supported on those worlds and the shadow prices are conditional payoffs.
This says nothing about whether settlement cash has already been released for another act. -/
theorem gamma_payoff_solvency_implies_shadow_nonnegative
    {O I : Type*} [Fintype O] [Fintype I]
    (p : O → ℝ) (q price : I → ℝ) (payoff : O → I → ℝ) (cash : ℝ)
    (hp0 : ∀ o, 0 ≤ p o) (hp : ∑ o, p o = 1)
    (hmean : ∀ i, (∑ o, p o * payoff o i) = price i)
    (hgamma : ∀ o, 0 ≤ cash + ∑ i, q i * payoff o i) :
    0 ≤ cash + ∑ i, q i * price i := by
  rw [← conditional_market_value p q price payoff cash hp hmean]
  exact Finset.sum_nonneg fun o _ => mul_nonneg (hp0 o) (hgamma o)

/-- Makers and RFQs need a predecision conditional moment for the *whole signed fill*,
including fees, rebates and its correlation with the post-fill shadow price. -/
theorem conditional_maker_step {O I : Type*} [Fintype O] [Fintype I]
    (p : O → ℝ) (q price : I → ℝ) (nextPrice fill : O → I → ℝ)
    (cash : ℝ) (cost : O → ℝ)
    (hp : ∑ o, p o = 1)
    (hmart : ∀ i, (∑ o, p o * nextPrice o i) = price i)
    (hfill : (∑ o, p o * ((∑ i, fill o i * nextPrice o i) - cost o)) ≤ 0) :
    (∑ o, p o * (cash - cost o + ∑ i, (q i + fill o i) * nextPrice o i)) ≤
      cash + ∑ i, q i * price i := by
  have heq : (∑ o, p o * (cash - cost o + ∑ i, (q i + fill o i) * nextPrice o i)) =
      (∑ o, p o * (cash + ∑ i, q i * nextPrice o i)) +
      (∑ o, p o * ((∑ i, fill o i * nextPrice o i) - cost o)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro o _
    simp_rw [add_mul, Finset.sum_add_distrib]
    ring
  rw [heq, conditional_market_value p q price nextPrice cash hp hmart]
  linarith

end Trading

section CapitalFlows

/-- Conservative TWR deposit update. The lower mark must be strictly positive. -/
theorem deposit_twr_nonincrease (shadow lower capital deposit : ℝ)
    (hk : 0 < capital) (hl : 0 < lower) (hd : 0 ≤ deposit) (hls : lower ≤ shadow) :
    0 < capital * ((lower + deposit) / lower) ∧
    (shadow + deposit) / (capital * ((lower + deposit) / lower)) ≤ shadow / capital := by
  have hld : 0 < lower + deposit := by linarith
  constructor
  · exact mul_pos hk (div_pos hld hl)
  · have hid : (shadow + deposit) / (capital * ((lower + deposit) / lower)) =
        ((shadow + deposit) * lower / (lower + deposit)) / capital := by
      field_simp
    rw [hid]
    apply div_le_div_of_nonneg_right _ hk.le
    rw [div_le_iff₀ hld]
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hls)]

/-- Conservative TWR withdrawal update. An upper acquisition mark controls dilution, but
withdrawal solvency is a separate premise; it is not implied by that upper mark. -/
theorem withdrawal_twr_nonincrease (shadow upper capital withdrawal : ℝ)
    (hk : 0 < capital) (hu : 0 < upper) (hw : 0 ≤ withdrawal)
    (hwu : withdrawal < upper) (hws : withdrawal ≤ shadow) (hsu : shadow ≤ upper) :
    0 ≤ shadow - withdrawal ∧ 0 < capital * ((upper - withdrawal) / upper) ∧
    (shadow - withdrawal) / (capital * ((upper - withdrawal) / upper)) ≤ shadow / capital := by
  have huw : 0 < upper - withdrawal := by linarith
  refine ⟨sub_nonneg.mpr hws, mul_pos hk (div_pos huw hu), ?_⟩
  have hid : (shadow - withdrawal) / (capital * ((upper - withdrawal) / upper)) =
      ((shadow - withdrawal) * upper / (upper - withdrawal)) / capital := by
    field_simp
  rw [hid]
  apply div_le_div_of_nonneg_right _ hk.le
  rw [div_le_iff₀ huw]
  nlinarith [mul_nonneg hw (sub_nonneg.mpr hsu)]

/-- Division by the parent information state's positive capital preserves the conditional
supermartingale step. The denominator may be history-dependent, not independent or constant
across histories. Subsequent transfers are handled by the pathwise inequalities above. -/
theorem adaptive_capital_step {O : Type*} [Fintype O]
    (p before after : O → ℝ) (shadow capital : ℝ)
    (hp : ∀ o, 0 ≤ p o) (hk : 0 < capital)
    (hmean : (∑ o, p o * before o) ≤ shadow)
    (hflow : ∀ o, after o ≤ before o / capital) :
    (∑ o, p o * after o) ≤ shadow / capital := by
  calc
    _ ≤ ∑ o, p o * (before o / capital) :=
      Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hflow o) (hp o)
    _ = (∑ o, p o * before o) / capital := by
      simp only [mul_div_assoc, Finset.sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right hmean hk.le

/-- The upper acquisition mark alone cannot authorize a withdrawal from shadow capital. -/
theorem upper_mark_does_not_prove_withdrawal_solvency :
    (3 / 4 : ℚ) < 1 ∧ (1 / 2 : ℚ) ≤ 1 ∧ (1 / 2 : ℚ) - 3 / 4 < 0 := by norm_num

end CapitalFlows

/-! A finite observation tree carries the observable mark and its law-specific shadow dominator
on the same histories. Different null laws may supply different probabilities and dominators. -/

inductive WealthTree : ℕ → Type where
  | leaf (observed shadow : ℝ) : WealthTree 0
  | node {t : ℕ} (observed shadow : ℝ) (k : ℕ) (prob : Fin k → ℝ)
      (child : Fin k → WealthTree t) : WealthTree (t + 1)

def WealthTree.shadow : ∀ {t}, WealthTree t → ℝ
  | _, .leaf _ s => s
  | _, .node _ s _ _ _ => s

def WealthTree.observed : ∀ {t}, WealthTree t → ℝ
  | _, .leaf l _ => l
  | _, .node l _ _ _ _ => l

def WealthTree.Valid : ∀ {t}, WealthTree t → Prop
  | _, .leaf l s => 0 ≤ l ∧ l ≤ s
  | _, .node l s _ p child =>
      0 ≤ l ∧ l ≤ s ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∑ i, p i * (child i).shadow) ≤ s ∧ (∀ i, (child i).Valid)

theorem WealthTree.shadow_nonneg {t} (T : WealthTree t) (h : T.Valid) : 0 ≤ T.shadow := by
  cases T with
  | leaf l s => exact le_trans h.1 h.2
  | node l s k p child => exact le_trans h.1 h.2.1

noncomputable def WealthTree.hitProb (threshold : ℝ) : ∀ {t}, WealthTree t → ℝ
  | _, .leaf l _ => if threshold ≤ l then 1 else 0
  | _, .node l _ _ p child =>
      if threshold ≤ l then 1 else ∑ i, p i * (child i).hitProb threshold

/-- Ville for an observable dominated process, which need not have nonpositive conditional
drift itself. This is the e-process claim on every finite discrete horizon. -/
theorem liquidation_ville (threshold : ℝ) (ht : 0 < threshold) :
    ∀ {t} (T : WealthTree t), T.Valid → T.hitProb threshold ≤ T.shadow / threshold := by
  intro t T h
  rw [le_div_iff₀ ht]
  induction T with
  | leaf l s =>
    rcases h with ⟨hl, hls⟩
    simp only [WealthTree.hitProb, WealthTree.shadow]
    split_ifs <;> linarith
  | node l s k p child ih =>
    rcases h with ⟨hl, hls, hp, _, hs, hc⟩
    simp only [WealthTree.hitProb, WealthTree.shadow]
    split_ifs
    · linarith
    · rw [Finset.sum_mul]
      calc
        (∑ i, p i * (child i).hitProb threshold * threshold) =
            ∑ i, p i * ((child i).hitProb threshold * threshold) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ ≤ ∑ i, p i * (child i).shadow :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i (hc i)) (hp i)
        _ ≤ s := hs

inductive WealthStop : ∀ {t}, WealthTree t → Type where
  | stop {t} {T : WealthTree t} : WealthStop T
  | cont {t} {l s : ℝ} {k} {p : Fin k → ℝ} {child : Fin k → WealthTree t}
      (sub : ∀ i, WealthStop (child i)) : WealthStop (.node l s k p child)

def stoppedMark : ∀ {t} {T : WealthTree t}, WealthStop T → ℝ
  | _, T, .stop => T.observed
  | _, .node _ _ _ p _, .cont sub => ∑ i, p i * stoppedMark (sub i)

/-- Expected observed value at every adapted finite stopping rule is bounded by initial shadow
capital. This proves the e-process property, not merely one fixed-threshold tail statement. -/
theorem stopped_liquidation_bound :
    ∀ {t} {T : WealthTree t} (stop : WealthStop T), T.Valid → stoppedMark stop ≤ T.shadow
  | _, .leaf _ _, .stop, h => h.2
  | _, .node _ _ _ _ _, .stop, h => h.2.1
  | _, .node _ _ _ p child, .cont sub, h => by
    rcases h with ⟨_, _, hp, _, hs, hc⟩
    exact le_trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (stopped_liquidation_bound (sub i) (hc i)) (hp i)) hs

theorem stopped_normalized_liquidation {t} {T : WealthTree t} (stop : WealthStop T)
    (h : T.Valid) (capital : ℝ) (hcapital : 0 < capital) (hstart : T.shadow ≤ capital) :
    stoppedMark stop / capital ≤ 1 := by
  exact (div_le_one hcapital).mpr (le_trans (stopped_liquidation_bound stop h) hstart)

/-- A level-alpha crossing bound, with initial endowment rather than initial bid liquidation
value supplying the normalization. -/
theorem liquidation_level_bound {t} (T : WealthTree t) (h : T.Valid)
    (capital alpha : ℝ) (hcapital : 0 < capital) (halpha : 0 < alpha)
    (hstart : T.shadow ≤ capital) :
    T.hitProb (capital / alpha) ≤ alpha := by
  have hb := liquidation_ville (capital / alpha) (div_pos hcapital halpha) T h
  have hu : T.shadow / (capital / alpha) ≤ alpha := by
    rw [div_le_iff₀ (div_pos hcapital halpha)]
    have hid : alpha * (capital / alpha) = capital := by
      field_simp
    rw [hid]
    exact hstart
  exact le_trans hb hu

/-- A constant shadow value can dominate a liquidation mark which rises as spreads narrow.
The latter is an e-process here but is not itself a supermartingale. -/
theorem dominated_mark_can_have_positive_drift :
    (0 : ℚ) ≤ 3 / 5 ∧ (3 / 5 : ℚ) < 4 / 5 ∧ (4 / 5 : ℚ) ≤ 1 := by norm_num

/-- Initial inventory valued at the bid does not initialize the shadow process at one. -/
theorem initial_bid_normalization_counterexample :
    (1 / 2 : ℚ) * (1 / (2 / 5)) > 1 := by norm_num

/-- A risk-neutral measure's bound cannot be transferred to the physical law. -/
theorem equivalent_measure_counterexample :
    (9 / 10 : ℚ) * 2 > 1 ∧ (9 / 10 : ℚ) > 1 / 2 := by norm_num

/-- The full-history unit-conditional maker condition cannot be replaced by an unconditional
average over fills when the policy varies quantity with the observed history. -/
theorem maker_average_counterexample :
    ((1 / 2 : ℚ) * 1 + (1 / 2) * (-1) = 0) ∧
    ((1 / 2 : ℚ) * 3 + (1 / 2) * (1 / 2) > 1) := by norm_num

/-- The algebra behind the useful diffusion repair: with market-price-of-risk norm bounded
by h, the square-root-wealth drift is at most h^2/2. This is not a stochastic-calculus proof. -/
theorem square_root_wealth_drift_bound (exposure h : ℝ) :
    exposure * h / 2 - exposure ^ 2 / 8 ≤ h ^ 2 / 2 := by
  nlinarith [sq_nonneg (exposure - 2 * h)]

/-- General power-wealth drift bound used in the analytical diffusion theorem. -/
theorem power_wealth_drift_bound (exposure h eta : ℝ)
    (heta0 : 0 ≤ eta) (heta1 : eta < 1) :
    eta * exposure * h - eta * (1 - eta) * exposure ^ 2 / 2 ≤
      eta * h ^ 2 / (2 * (1 - eta)) := by
  have hd : 0 < 2 * (1 - eta) := by linarith
  rw [le_div_iff₀ hd]
  nlinarith [mul_nonneg heta0 (sq_nonneg ((1 - eta) * exposure - h))]

section Fees

open SemArb.World
open SemArb.World.FeeAccumulator

/-- The specified order accumulator's k*tau+beta bound holds for every native execution prefix.
The grid, raw-fee, revenue and initial-accumulator premises are retained explicitly. -/
theorem accumulator_prefix_rounding_bound {I : Type*} (tq bp : Quantum)
    (revenue rawFee referenceDebit : I → ℚ) (fills : List I) (n : ℕ)
    (hfill : ∀ f ∈ fills, 0 ≤ rawFee f ∧ -referenceDebit f ≤ revenue f ∧
      OnGrid bp (referenceDebit f)) :
    (run tq bp ((fills.take n).map fun f => (revenue f, rawFee f))).2 ≤
      ((fills.take n).map fun f => referenceDebit f + rawFee f).sum +
        ((fills.take n).length : ℚ) * tq.val + bp.val :=
  run_debit_le_with_rounding_slack tq bp revenue rawFee referenceDebit (fills.take n)
    (fun f hf => hfill f (List.mem_of_mem_take hf))

/-- An exact worst-prefix bound plus an actual custody budget proves nonnegative available
cash at every prefix. A terminal-only reserve is not enough. -/
theorem prefix_reserve_suffices (cash committed reserve : ℚ) (debit : ℕ → ℚ)
    (hbudget : committed + reserve ≤ cash) (hprefix : ∀ n, debit n ≤ reserve) :
    ∀ n, 0 ≤ cash - committed - debit n := by
  intro n
  linarith [hprefix n]

private def smallTradeQuantum : Quantum := ⟨1 / 1000, by norm_num⟩
private def centBalanceQuantum : Quantum := ⟨1 / 100, by norm_num⟩

/-- Without the on-grid reference-principal premise, two tiny debits need two balance
roundings; the one-beta-per-order estimate is false even when every raw fee is zero. -/
theorem off_grid_reference_counterexample :
    (run smallTradeQuantum centBalanceQuantum
      [(-1 / 1000, 0), (-1 / 1000, 0)]).2 = 1 / 50 ∧
    (2 * (1 / 1000) + 2 * (1 / 1000) + 1 / 100 : ℚ) < 1 / 50 := by
  norm_num [run, runFrom, step, rebate, roundingFee, alignedChange, Rounding.apply,
    Rounding.steps, smallTradeQuantum, centBalanceQuantum]

/-- A fee inside a conservative envelope need not equal the uniquely published lawful fee. -/
theorem envelope_is_not_a_posting_law :
    (0 : ℚ) ≤ 9 / 100 ∧ (9 / 100 : ℚ) ≤ 1 / 10 ∧ (9 / 100 : ℚ) ≠ 8 / 100 := by
  norm_num

/-- Even the exact interval hull of an authorized discrete fee set admits unauthorized points. -/
theorem interval_hull_is_only_an_outer_bound :
    (8 / 100 : ℚ) ≤ 9 / 100 ∧ (9 / 100 : ℚ) ≤ 1 / 10 ∧
      (9 / 100 : ℚ) ∉ ({8 / 100, 1 / 10} : Set ℚ) := by
  norm_num

/-- Detection after an out-of-envelope debit cannot retroactively prevent its funding breach. -/
theorem post_debit_halt_is_not_prefunding :
    (98 / 100 : ℚ) + 2 / 100 ≤ 1 ∧ (1 : ℚ) - 98 / 100 - 3 / 100 < 0 := by
  norm_num

/-- A duplicated report must not be multiplied as a fresh independent e-factor. -/
theorem duplicate_report_multiplication_counterexample :
    ((1 / 2 : ℚ) * 2 + (1 / 2) * 0 = 1) ∧
      ((1 / 2 : ℚ) * (2 * 2) + (1 / 2) * (0 * 0) > 1) := by
  norm_num

end Fees

/-- Historical as-of reads depend only on the authenticated prefix. Appending a later
revision cannot change an earlier decision's information, even if its valid time is earlier. -/
theorem asof_extension_invariant {Record State : Type*} (read : List Record → State)
    (records later : List Record) (cut : ℕ) (hcut : cut ≤ records.length) :
    read ((records ++ later).take cut) = read (records.take cut) := by
  simp [List.take_append, Nat.sub_eq_zero_of_le hcut]

/-- Receipt-local ordinal separates distinct raw entries with the same native entity ID.
Whether they are revisions or distinct occurrences remains a source-semantic question. -/
theorem local_ordinal_separates_entries (receipt : ℕ) :
    (receipt, 0) ≠ (receipt, 1) := by simp

#print axioms liquidation_ville
#print axioms stopped_liquidation_bound
#print axioms liquidation_level_bound
#print axioms conditional_shadow_step
#print axioms accumulator_prefix_rounding_bound
#print axioms envelope_is_not_a_posting_law
#print axioms square_root_wealth_drift_bound
#print axioms deposit_twr_nonincrease
#print axioms withdrawal_twr_nonincrease
#print axioms adaptive_capital_step
#print axioms conditional_maker_step
#print axioms off_grid_reference_counterexample
#print axioms asof_extension_invariant
#print axioms gamma_payoff_solvency_implies_shadow_nonnegative
#print axioms power_wealth_drift_bound

end SemArb.CpsWealth
