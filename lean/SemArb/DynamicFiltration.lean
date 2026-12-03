import SemArb.NormativeClash

/-!
# Wave 3A Formal Soundness: Dated Calendar Funding, Executable Venue Subsets, and Dynamic Filtration Duality

Formally proves four core theorems underlying Wave 3A:

1. `dated_calendar_funded_npv_sound`: Exact multi-date calendar-arbitrage funding
   under 100% zero-yield collateral (`scenario-ledger` Stage 11 §5.2): when
   `E₁ ⇒ E₂` settle at `T₁ < T₂` with state-contingent reinvestment `R(ω) > 0`
   bounded below by `R_min > 0` strictly on `E₂ = false` states, holding `1` late
   YES and `1 / R_min` early NO guarantees terminal payoff `≥ 1` in every world `ω`,
   so `c_NO1 / R_min + c_YES2 < d02` certifies strictly positive funded NPV.
2. `executable_subset_monotone`: Restricting trading to an executable venue mask
   `execMask : Fin n → Bool` (enforcing `w_i = 0` on non-executable signal venues
   such as `PM_INTL_SIGNAL`) preserves soundness and yields primal arbitrage value
   `≤` the unrestricted market value.
3. `dynamic_filtration_weak_duality`: Weak duality for finite fact-collapse
   filtrations (Dynamic Credal FTAP): for any `F`-adapted strategy `(θ₀, θ₁)` and
   any martingale probability law `Q ∈ Δ(Ω)`, worst-case adapted profit is bounded
   above by the root conjugate plus the `Q`-weighted sum of atom conjugates.
4. `dynamic_dominates_static`: Static buy-and-hold arbitrage value in `EReal` is
   always `≤` dynamic filtration arbitrage value whenever zero recourse trading is
   admissible at zero cost (`C₁ a 0 = 0`).

All proofs compile with zero `sorry`s.
-/

namespace SemArb

open scoped BigOperators

section DynamicFiltration

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]
variable {n : ℕ}

omit [Fintype Ω] [Nonempty Ω] in
/-- Theorem 3A.1 (Dated Calendar-Arbitrage Funded NPV Soundness):
    Under 100% zero-yield collateral on `E₁ ⇒ E₂` with state-contingent reinvestment
    `R(ω) > 0` and `R_min > 0` lower-bounding `R(ω)` ONLY over `E₂(ω) = false` states,
    holding `1` late YES (`E₂`) and `1 / R_min` early NO (`!E₁`) guarantees terminal
    payoff `≥ 1` in every world `ω`, certifying strictly positive funded NPV whenever
    `c_NO1 / R_min + c_YES2 < d02`. -/
theorem dated_calendar_funded_npv_sound
    (E₁ E₂ : Ω → Bool)
    (h_imp : ∀ ω, E₁ ω = true → E₂ ω = true)
    (R : Ω → ℝ) (hR_pos : ∀ ω, 0 < R ω)
    (R_min : ℝ) (hR_min_pos : 0 < R_min)
    (hR_bound : ∀ ω, E₂ ω = false → R_min ≤ R ω)
    (c_NO1 c_YES2 d02 : ℝ) (hd02_pos : 0 < d02)
    (h_edge : c_NO1 / R_min + c_YES2 < d02) :
    ∀ ω : Ω,
      let pay : ℝ :=
        (if E₁ ω = false then (1 / R_min) * R ω else 0) +
        (if E₂ ω = true then (1 : ℝ) else 0)
      1 ≤ pay ∧ 0 < d02 * pay - (c_NO1 / R_min + c_YES2) := by
  intro ω pay
  have hpay_ge_one : (1 : ℝ) ≤ pay := by
    dsimp only [pay]
    cases h2 : E₂ ω
    · -- E₂ ω = false => E₁ ω must be false by h_imp
      have h1 : E₁ ω = false := by
        cases h1' : E₁ ω
        · rfl
        · exfalso
          have := h_imp ω h1'
          rw [h2] at this
          exact Bool.noConfusion this
      simp only [h1, ite_true, Bool.false_eq_true, ite_false, add_zero]
      have hrb : R_min ≤ R ω := hR_bound ω h2
      have hdiv : (1 : ℝ) ≤ R ω / R_min := (one_le_div hR_min_pos).mpr hrb
      simpa [one_div, div_eq_mul_inv, mul_comm] using hdiv
    · -- E₂ ω = true => second term is 1 and first term is ≥ 0
      simp only [ite_true]
      have hfirst : 0 ≤ if E₁ ω = false then (1 / R_min) * R ω else 0 := by
        split_ifs
        · exact mul_nonneg (div_nonneg zero_le_one hR_min_pos.le) (hR_pos ω).le
        · exact le_rfl
      linarith
  have hnpv : 0 < d02 * pay - (c_NO1 / R_min + c_YES2) := by
    have hmul : d02 ≤ d02 * pay := by
      simpa using mul_le_mul_of_nonneg_left hpay_ge_one hd02_pos.le
    exact sub_pos.mpr (lt_of_lt_of_le h_edge hmul)
  exact ⟨hpay_ge_one, hnpv⟩

/-- Executable-only portfolio domain enforcing `w_i = 0` on non-executable signal venues. -/
def execDom (domC : Set (Fin n → ℝ)) (execMask : Fin n → Bool) : Set (Fin n → ℝ) :=
  { w | w ∈ domC ∧ ∀ i : Fin n, execMask i = false → w i = 0 }

/-- Theorem 3A.2 (Executable-Venue Restriction Monotonicity & Soundness):
    Enforcing `w_i = 0` on non-executable venues (such as `PM_INTL_SIGNAL`) can only
    lower primal arbitrage value while preserving exact world-by-world riskless profit
    for any certified portfolio inside `execDom`. -/
theorem executable_subset_monotone
    (specs : Fin n → ContractSpec Ω)
    (domC : Set (Fin n → ℝ)) (C : (Fin n → ℝ) → ℝ)
    (execMask : Fin n → Bool) :
    primalClashArbEReal specs (execDom domC execMask) C ≤
      primalClashArbEReal specs domC C ∧
    (∀ (w : Fin n → ℝ) (v_LB : ℝ),
      w ∈ execDom domC execMask →
      (∀ ω : Ω, v_LB ≤ advPayoff specs w ω) →
      0 < v_LB - C w →
      (∀ i, execMask i = false → w i = 0) ∧
      (∀ ω : Ω, 0 < advPayoff specs w ω - C w)) := by
  refine ⟨?_, ?_⟩
  · unfold primalClashArbEReal
    refine sSup_le ?_
    rintro _ ⟨w, hw, rfl⟩
    exact le_sSup ⟨w, hw.1, rfl⟩
  · intro w v_LB hw h_lb h_pos
    exact ⟨hw.2, fun ω => by linarith [h_lb ω]⟩

/-- Terminal net profit of a 2-stage `F`-adapted strategy `(θ₀, θ₁)` in world `ω`. -/
noncomputable def adaptedWorldProfit
    {ι : Type*}
    (atom : Ω → ι)
    (Y : Ω → Fin n → ℝ)
    (C₀ : (Fin n → ℝ) → ℝ)
    (C₁ : ι → (Fin n → ℝ) → ℝ)
    (θ₀ : Fin n → ℝ)
    (θ₁ : ι → Fin n → ℝ)
    (ω : Ω) : ℝ :=
  (∑ i : Fin n, (θ₀ i + θ₁ (atom ω) i) * Y ω i) - C₀ θ₀ - C₁ (atom ω) (θ₁ (atom ω))

/-- Extended-real optimal dynamic filtration arbitrage value over `F`-adapted strategies. -/
noncomputable def primalDynamicArbEReal
    {ι : Type*}
    (atom : Ω → ι)
    (Y : Ω → Fin n → ℝ)
    (domC₀ : Set (Fin n → ℝ)) (C₀ : (Fin n → ℝ) → ℝ)
    (domC₁ : ι → Set (Fin n → ℝ)) (C₁ : ι → (Fin n → ℝ) → ℝ) : EReal :=
  sSup { v : EReal |
    ∃ (θ₀ : Fin n → ℝ) (θ₁ : ι → Fin n → ℝ),
      θ₀ ∈ domC₀ ∧ (∀ a, θ₁ a ∈ domC₁ a) ∧
      v = ((Finset.inf' Finset.univ Finset.univ_nonempty
            (fun ω => adaptedWorldProfit atom Y C₀ C₁ θ₀ θ₁ ω) : ℝ) : EReal) }

/-- Static buy-and-hold arbitrage value for crisp payoffs `Y` under root cost `(domC₀, C₀)`. -/
noncomputable def primalStaticCrispEReal
    (Y : Ω → Fin n → ℝ)
    (domC₀ : Set (Fin n → ℝ)) (C₀ : (Fin n → ℝ) → ℝ) : EReal :=
  sSup { v : EReal |
    ∃ (θ₀ : Fin n → ℝ),
      θ₀ ∈ domC₀ ∧
      v = ((Finset.inf' Finset.univ Finset.univ_nonempty
            (fun ω => (∑ i : Fin n, θ₀ i * Y ω i) - C₀ θ₀) : ℝ) : EReal) }

omit [Nonempty Ω] in
/-- Theorem 3A.3 (Dynamic Filtration Weak Duality / Dynamic Credal FTAP):
    For any finite fact-collapse partition `atom : Ω → ι`, any `F`-adapted strategy
    `(θ₀, θ₁)`, and any global martingale probability law `Q ∈ Δ(Ω)` with root
    expectation `p₀` and atom-weighted expectations `m_A(a)`, any certified worst-case
    adapted profit `v` is bounded above by the sum of the root conjugate upper bound
    and the `Q`-weighted atom conjugate upper bounds. -/
theorem dynamic_filtration_weak_duality
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (atom : Ω → ι)
    (Y : Ω → Fin n → ℝ)
    (C₀ : (Fin n → ℝ) → ℝ)
    (C₁ : ι → (Fin n → ℝ) → ℝ)
    (θ₀ : Fin n → ℝ)
    (θ₁ : ι → Fin n → ℝ)
    (Q : Ω → ℝ)
    (hQ_nonneg : ∀ ω, 0 ≤ Q ω)
    (hQ_sum : ∑ ω : Ω, Q ω = 1)
    (v : ℝ)
    (hv : ∀ ω : Ω, v ≤ adaptedWorldProfit atom Y C₀ C₁ θ₀ θ₁ ω)
    (U₀ : ℝ)
    (hU₀ : (∑ i : Fin n, θ₀ i * (∑ ω : Ω, Q ω * Y ω i)) - C₀ θ₀ ≤ U₀)
    (U₁ : ι → ℝ)
    (hU₁ : ∀ a : ι,
      let A := Finset.univ.filter (fun ω : Ω => atom ω = a)
      (∑ i : Fin n, θ₁ a i * (∑ ω ∈ A, Q ω * Y ω i)) -
        (∑ ω ∈ A, Q ω) * C₁ a (θ₁ a) ≤ U₁ a) :
    v ≤ U₀ + ∑ a : ι, U₁ a := by
  -- Step 1: Average v <= adaptedWorldProfit over Q.
  have havg : v ≤ ∑ ω : Ω, Q ω * adaptedWorldProfit atom Y C₀ C₁ θ₀ θ₁ ω := by
    calc
      v = v * 1 := (mul_one v).symm
      _ = v * (∑ ω : Ω, Q ω) := by rw [hQ_sum]
      _ = ∑ ω : Ω, Q ω * v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => mul_comm _ _
      _ ≤ ∑ ω : Ω, Q ω * adaptedWorldProfit atom Y C₀ C₁ θ₀ θ₁ ω :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hv ω) (hQ_nonneg ω)
  -- Step 2: Split Q-expectation into root part and atom-grouped recourse part.
  have hsplit :
      (∑ ω : Ω, Q ω * adaptedWorldProfit atom Y C₀ C₁ θ₀ θ₁ ω) =
      ((∑ i : Fin n, θ₀ i * (∑ ω : Ω, Q ω * Y ω i)) - C₀ θ₀) +
      ∑ a : ι,
        ((∑ i : Fin n, θ₁ a i * (∑ ω ∈ Finset.univ.filter (fun ω : Ω => atom ω = a), Q ω * Y ω i)) -
         (∑ ω ∈ Finset.univ.filter (fun ω : Ω => atom ω = a), Q ω) * C₁ a (θ₁ a)) := by
    have h1 :
        (∑ ω : Ω, Q ω * adaptedWorldProfit atom Y C₀ C₁ θ₀ θ₁ ω) =
        (∑ ω : Ω, Q ω * (∑ i : Fin n, θ₀ i * Y ω i)) -
        (∑ ω : Ω, Q ω * C₀ θ₀) +
        (∑ ω : Ω, Q ω * ((∑ i : Fin n, θ₁ (atom ω) i * Y ω i) - C₁ (atom ω) (θ₁ (atom ω)))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      unfold adaptedWorldProfit
      have hadd :
          (∑ i : Fin n, (θ₀ i + θ₁ (atom ω) i) * Y ω i) =
          (∑ i : Fin n, θ₀ i * Y ω i) + (∑ i : Fin n, θ₁ (atom ω) i * Y ω i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => add_mul _ _ _
      rw [hadd]
      ring
    have hroot_pay :
        (∑ ω : Ω, Q ω * (∑ i : Fin n, θ₀ i * Y ω i)) =
        ∑ i : Fin n, θ₀ i * (∑ ω : Ω, Q ω * Y ω i) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun ω _ => by ring
    have hroot_cost : (∑ ω : Ω, Q ω * C₀ θ₀) = C₀ θ₀ := by
      rw [← Finset.sum_mul, hQ_sum, one_mul]
    have hrec_fiber :
        (∑ ω : Ω, Q ω * ((∑ i : Fin n, θ₁ (atom ω) i * Y ω i) - C₁ (atom ω) (θ₁ (atom ω)))) =
        ∑ a : ι,
          ∑ ω ∈ Finset.univ.filter (fun ω : Ω => atom ω = a),
            Q ω * ((∑ i : Fin n, θ₁ a i * Y ω i) - C₁ a (θ₁ a)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := atom) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun ω hω => ?_
      have ha : atom ω = a := (Finset.mem_filter.mp hω).2
      rw [ha]
    have hrec_atom :
        ∀ a : ι,
          (∑ ω ∈ Finset.univ.filter (fun ω : Ω => atom ω = a),
            Q ω * ((∑ i : Fin n, θ₁ a i * Y ω i) - C₁ a (θ₁ a))) =
          (∑ i : Fin n, θ₁ a i * (∑ ω ∈ Finset.univ.filter (fun ω : Ω => atom ω = a), Q ω * Y ω i)) -
          (∑ ω ∈ Finset.univ.filter (fun ω : Ω => atom ω = a), Q ω) * C₁ a (θ₁ a) := by
      intro a
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun ω _ => by ring
      · rw [← Finset.sum_mul]
    rw [h1, hroot_pay, hroot_cost, hrec_fiber]
    congr 1
    refine Finset.sum_congr rfl fun a _ => hrec_atom a
  have hsum_rec :
      (∑ a : ι,
        ((∑ i : Fin n, θ₁ a i * (∑ ω ∈ Finset.univ.filter (fun ω : Ω => atom ω = a), Q ω * Y ω i)) -
         (∑ ω ∈ Finset.univ.filter (fun ω : Ω => atom ω = a), Q ω) * C₁ a (θ₁ a))) ≤
      ∑ a : ι, U₁ a :=
    Finset.sum_le_sum fun a _ => hU₁ a
  linarith

/-- Theorem 3A.4 (Dynamic Filtration Dominates Static Buy-and-Hold):
    Whenever zero recourse trading `0 ∈ domC₁ a` with `C₁ a 0 = 0` is admissible at
    every filtration atom `a`, the dynamic filtration arbitrage value in `EReal` is
    always at least the static buy-and-hold arbitrage value. -/
theorem dynamic_dominates_static
    {ι : Type*}
    (atom : Ω → ι)
    (Y : Ω → Fin n → ℝ)
    (domC₀ : Set (Fin n → ℝ)) (C₀ : (Fin n → ℝ) → ℝ)
    (domC₁ : ι → Set (Fin n → ℝ)) (C₁ : ι → (Fin n → ℝ) → ℝ)
    (h0_mem : ∀ a : ι, (0 : Fin n → ℝ) ∈ domC₁ a)
    (h0_cost : ∀ a : ι, C₁ a 0 = 0) :
    primalStaticCrispEReal Y domC₀ C₀ ≤
      primalDynamicArbEReal atom Y domC₀ C₀ domC₁ C₁ := by
  unfold primalStaticCrispEReal primalDynamicArbEReal
  refine sSup_le ?_
  rintro _ ⟨θ₀, hθ₀, rfl⟩
  refine le_sSup ?_
  refine ⟨θ₀, (fun _ => 0), hθ₀, h0_mem, ?_⟩
  congr 2
  ext ω
  simp [adaptedWorldProfit, h0_cost]

end DynamicFiltration

end SemArb
