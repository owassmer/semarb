import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.EReal.Inv
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import SemArb.Epistemic

/-!
# Normative-clash arbitrage before settlement collapse

World payoff boxes generate the normative credal polytope.  Portfolio support
is attained at the appropriate endpoint of each world interval.  Execution
costs have an explicit effective domain, and optimization values use `EReal`
so an unbounded value is infinity.

The support identity, weak duality, general Fenchel strong duality in `EReal`,
fractional-hedge bounds, and anytime profit certificate are proved below with
zero `sorry`s.
-/

namespace SemArb

open scoped BigOperators

section MultiContract

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]
variable {n : ℕ}

/-- Compiled contract specification `(R_i, ρ_i, δ_i)` over finite factual worlds `Ω`. -/
structure ContractSpec (Ω : Type*) where
  rule : Ω → N4
  disputeMap : VenueDisputeMap
  disputeBand : PayoutInterval

/-- World-level lower and upper payout endpoints `[y_lo(ω), y_hi(ω)]` for contract `c`. -/
noncomputable def contractWorldBounds (c : ContractSpec Ω) (ω : Ω) : ℝ × ℝ :=
  match c.disputeMap.eval (c.rule ω) with
  | .T => (1, 1)
  | .F => (0, 0)
  | .disp => (c.disputeBand.lo, c.disputeBand.hi)

/-- Adversarial worst-case payoff `Π_underline(w; ω)` of portfolio `w : Fin n → ℝ` in world `ω`. -/
noncomputable def advPayoff (specs : Fin n → ContractSpec Ω) (w : Fin n → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin n,
    (max 0 (w i) * (contractWorldBounds (specs i) ω).1 -
      max 0 (-w i) * (contractWorldBounds (specs i) ω).2)

/-- World payout box `I(ω) ⊆ ℝ^n`. -/
def worldPayoffBox (specs : Fin n → ContractSpec Ω) (ω : Ω) : Set (Fin n → ℝ) :=
  { y | ∀ i : Fin n,
      (contractWorldBounds (specs i) ω).1 ≤ y i ∧
      y i ≤ (contractWorldBounds (specs i) ω).2 }

/-- Pre-collapse Normative Credal Pricing Polytope `P_N = conv(⋃_ω I(ω))`. -/
def normativeCredalPolytope (specs : Fin n → ContractSpec Ω) : Set (Fin n → ℝ) :=
  convexHull ℝ (⋃ ω : Ω, worldPayoffBox specs ω)

/-- Extended-real Fenchel conjugate `C*(p) = sup_{w ∈ domC} (⟨p, w⟩ - C(w)) ∈ EReal`.
    Unlike `Real.sSup`, any unbounded-above conjugate evaluates to `⊤` (+∞), never `0`. -/
noncomputable def fenchelConjugateEReal
    (domC : Set (Fin n → ℝ)) (C : (Fin n → ℝ) → ℝ) (p : Fin n → ℝ) : EReal :=
  sSup { v : EReal | ∃ w ∈ domC, v = (((∑ i, p i * w i) - C w : ℝ) : EReal) }

/-- Extended-real primal arbitrage value `V_arb = sup_{w ∈ domC} (min_ω Π_underline(w; ω) - C(w)) ∈ EReal`. -/
noncomputable def primalClashArbEReal
    (specs : Fin n → ContractSpec Ω)
    (domC : Set (Fin n → ℝ)) (C : (Fin n → ℝ) → ℝ) : EReal :=
  sSup { v : EReal | ∃ w ∈ domC,
    v = ((Finset.inf' Finset.univ Finset.univ_nonempty (fun ω => advPayoff specs w ω) - C w : ℝ) : EReal) }

/-- Extended-real dual value `inf_{p ∈ P_N} C*(p) ∈ EReal`. -/
noncomputable def dualClashArbEReal
    (specs : Fin n → ContractSpec Ω)
    (domC : Set (Fin n → ℝ)) (C : (Fin n → ℝ) → ℝ) : EReal :=
  sInf { v : EReal | ∃ p ∈ normativeCredalPolytope specs, v = fenchelConjugateEReal domC C p }

omit [Fintype Ω] [Nonempty Ω] in
lemma contractWorldBounds_le (c : ContractSpec Ω) (ω : Ω) :
    (contractWorldBounds c ω).1 ≤ (contractWorldBounds c ω).2 := by
  cases h : c.disputeMap.eval (c.rule ω) <;>
    simp [contractWorldBounds, h, c.disputeBand.h_le]

/-- Coordinatewise minimizing endpoint of a world's payoff box. -/
noncomputable def worldWorstPayout
    (specs : Fin n → ContractSpec Ω) (w : Fin n → ℝ) (ω : Ω) : Fin n → ℝ :=
  fun i => if 0 ≤ w i then (contractWorldBounds (specs i) ω).1
    else (contractWorldBounds (specs i) ω).2

omit [Fintype Ω] [Nonempty Ω] in
lemma worldWorstPayout_mem
    (specs : Fin n → ContractSpec Ω) (w : Fin n → ℝ) (ω : Ω) :
    worldWorstPayout specs w ω ∈ worldPayoffBox specs ω := by
  intro i
  by_cases h : 0 ≤ w i
  · exact ⟨by simp [worldWorstPayout, h],
      by simpa [worldWorstPayout, h] using contractWorldBounds_le (specs i) ω⟩
  · exact ⟨by simpa [worldWorstPayout, h] using contractWorldBounds_le (specs i) ω,
      by simp [worldWorstPayout, h]⟩

omit [Fintype Ω] [Nonempty Ω] in
lemma dot_worldWorstPayout
    (specs : Fin n → ContractSpec Ω) (w : Fin n → ℝ) (ω : Ω) :
    (∑ i, w i * worldWorstPayout specs w ω i) = advPayoff specs w ω := by
  unfold advPayoff
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : 0 ≤ w i
  · simp [worldWorstPayout, h, max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
  · have hw : w i ≤ 0 := le_of_not_ge h
    simp [worldWorstPayout, h, max_eq_left hw, max_eq_right (neg_nonneg.mpr hw)]

omit [Fintype Ω] [Nonempty Ω] in
lemma advPayoff_le_dot
    (specs : Fin n → ContractSpec Ω) (w : Fin n → ℝ) (ω : Ω)
    (p : Fin n → ℝ) (hp : p ∈ worldPayoffBox specs ω) :
    advPayoff specs w ω ≤ ∑ i, w i * p i := by
  unfold advPayoff
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : 0 ≤ w i
  · simp only [max_eq_right h, max_eq_left (neg_nonpos.mpr h), zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left (hp i).1 h
  · have hw : w i ≤ 0 := le_of_not_ge h
    simp only [max_eq_left hw, max_eq_right (neg_nonneg.mpr hw), zero_mul,
      zero_sub, neg_mul, neg_neg]
    exact mul_le_mul_of_nonpos_left (hp i).2 hw

/-- Lemma 10.4 (Support Function of `P_N`):
    `inf_{p ∈ P_N} ⟨w, p⟩ = min_{ω ∈ Ω} Π_underline(w; ω)`. -/
lemma lemma_10_4_support_function
    (specs : Fin n → ContractSpec Ω) (w : Fin n → ℝ) :
    IsGLB { v : ℝ | ∃ p ∈ normativeCredalPolytope specs, v = ∑ i, w i * p i }
          (Finset.inf' Finset.univ Finset.univ_nonempty (fun ω => advPayoff specs w ω)) := by
  classical
  let a := Finset.inf' Finset.univ Finset.univ_nonempty (fun ω => advPayoff specs w ω)
  have hlinear : IsLinearMap ℝ (fun p : Fin n → ℝ => ∑ i, w i * p i) := by
    constructor
    · intro p q
      simp [mul_add, Finset.sum_add_distrib]
    · intro c p
      simp [Finset.mul_sum, mul_left_comm]
  have h_union : (⋃ ω : Ω, worldPayoffBox specs ω) ⊆
      {p : Fin n → ℝ | a ≤ ∑ i, w i * p i} := by
    intro p hp
    rcases Set.mem_iUnion.mp hp with ⟨ω, hp⟩
    exact (Finset.inf'_le _ (Finset.mem_univ ω)).trans (advPayoff_le_dot specs w ω p hp)
  refine ⟨?_, ?_⟩
  · rintro v ⟨p, hp, rfl⟩
    exact convexHull_min h_union (convex_halfSpace_ge hlinear a) hp
  · intro b hb
    apply Finset.le_inf' Finset.univ_nonempty (fun ω => advPayoff specs w ω)
    intro ω _
    apply hb
    refine ⟨worldWorstPayout specs w ω, ?_, (dot_worldWorstPayout specs w ω).symm⟩
    exact subset_convexHull ℝ _
      (Set.mem_iUnion.mpr ⟨ω, worldWorstPayout_mem specs w ω⟩)

/-- Theorem 10.5(a) (Unconditional Weak Duality in `EReal` — proved directly from Lemma 10.4):
    `primalClashArbEReal ≤ dualClashArbEReal` for every domain `domC` and cost `C`. -/
theorem theorem_10_5_weak_duality
    (specs : Fin n → ContractSpec Ω)
    (domC : Set (Fin n → ℝ)) (C : (Fin n → ℝ) → ℝ) :
    primalClashArbEReal specs domC C ≤ dualClashArbEReal specs domC C := by
  unfold primalClashArbEReal dualClashArbEReal
  refine sSup_le ?_
  rintro _ ⟨w, hw, rfl⟩
  refine le_sInf ?_
  rintro _ ⟨p, hp, rfl⟩
  have hglb := lemma_10_4_support_function specs w
  have hle_real :
      Finset.inf' Finset.univ Finset.univ_nonempty (fun ω => advPayoff specs w ω) - C w ≤
      (∑ i, p i * w i) - C w := by
    have hmem : (∑ i, w i * p i) ∈ { v : ℝ | ∃ q ∈ normativeCredalPolytope specs, v = ∑ i, w i * q i } :=
      ⟨p, hp, rfl⟩
    have h1 := hglb.1 hmem
    have hcomm : (∑ i, w i * p i) = (∑ i, p i * w i) :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    linarith
  have hle_ereal :
      ((Finset.inf' Finset.univ Finset.univ_nonempty (fun ω => advPayoff specs w ω) - C w : ℝ) : EReal) ≤
      (((∑ i, p i * w i) - C w : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr hle_real
  exact le_trans hle_ereal (le_sSup ⟨w, hw, rfl⟩)

omit [Fintype Ω] [Nonempty Ω] in
private lemma worldBox_subset_convexHull_corners
    (specs : Fin n → ContractSpec Ω) (ω : Ω) :
    worldPayoffBox specs ω ⊆
      convexHull ℝ
        (Set.range fun pair : Ω × (Fin n → Bool) =>
          fun i : Fin n =>
            if pair.2 i then (contractWorldBounds (specs i) pair.1).1
            else (contractWorldBounds (specs i) pair.1).2) := by
  classical
  intro p hp
  let a : Fin n → ℝ := fun i => (contractWorldBounds (specs i) ω).1
  let b : Fin n → ℝ := fun i => (contractWorldBounds (specs i) ω).2
  let corner : (Fin n → Bool) → (Fin n → ℝ) := fun bits i => if bits i then a i else b i
  let lam : Fin n → ℝ := fun i =>
    if a i = b i then 1 else (b i - p i) / (b i - a i)
  have hlam_nonneg : ∀ i, 0 ≤ lam i := by
    intro i
    dsimp [lam]
    split_ifs with h
    · exact zero_le_one
    · have hle : a i ≤ b i := contractWorldBounds_le (specs i) ω
      have hlt : a i < b i := lt_of_le_of_ne hle h
      exact div_nonneg (sub_nonneg.mpr (hp i).2) (sub_pos.mpr hlt).le
  have hlam_le_one : ∀ i, lam i ≤ 1 := by
    intro i
    dsimp [lam]
    split_ifs with h
    · exact le_rfl
    · have hle : a i ≤ b i := contractWorldBounds_le (specs i) ω
      have hlt : a i < b i := lt_of_le_of_ne hle h
      rw [div_le_one (sub_pos.mpr hlt)]
      linarith [(hp i).1]
  have hlam_comb : ∀ i, lam i * a i + (1 - lam i) * b i = p i := by
    intro i
    dsimp [lam]
    split_ifs with h
    · have hpa : p i = a i := le_antisymm (h ▸ (hp i).2) (hp i).1
      linarith
    · have hne : b i - a i ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      field_simp [hne]
      ring
  let wgt : (Fin n → Bool) → ℝ := fun bits =>
    ∏ i : Fin n, if bits i then lam i else 1 - lam i
  have hwgt_nonneg : ∀ bits, 0 ≤ wgt bits := fun bits =>
    Finset.prod_nonneg fun i _ => by
      split_ifs
      · exact hlam_nonneg i
      · linarith [hlam_le_one i]
  have hprod_sum :
      ∀ (f : Fin n → Bool → ℝ),
        (∑ bits : Fin n → Bool, ∏ i : Fin n, f i (bits i)) =
        ∏ i : Fin n, (f i true + f i false) := by
    intro f
    have h1 := Fintype.prod_sum (fun i (b : Bool) => f i b)
    simpa [Fintype.sum_bool] using h1.symm
  have hwgt_sum : (∑ bits : Fin n → Bool, wgt bits) = 1 := by
    have h := hprod_sum (fun i b => if b then lam i else 1 - lam i)
    simpa [wgt] using h
  have hcomb : (∑ bits : Fin n → Bool, wgt bits • corner bits) = p := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ bits : Fin n → Bool,
        wgt bits * corner bits j =
        ∏ i : Fin n,
          (if i = j then
            (if bits i then lam i else 1 - lam i) * (if bits i then a i else b i)
          else
            (if bits i then lam i else 1 - lam i)) := by
      intro bits
      dsimp [wgt, corner]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [↓reduceIte]
      rw [mul_right_comm]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [hne]
    simp_rw [hterm]
    rw [hprod_sum (fun i bit =>
      if i = j then
        (if bit then lam i else 1 - lam i) * (if bit then a i else b i)
      else
        (if bit then lam i else 1 - lam i))]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hrest :
        (∏ i ∈ Finset.univ.erase j,
          ((if i = j then lam i * a i else lam i) +
           (if i = j then (1 - lam i) * b i else 1 - lam i))) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [hne]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [hrest, mul_one, hlam_comb j]
  have hmem_cm : Finset.univ.centerMass wgt corner ∈
      convexHull ℝ
        (Set.range fun pair : Ω × (Fin n → Bool) =>
          fun i : Fin n =>
            if pair.2 i then (contractWorldBounds (specs i) pair.1).1
            else (contractWorldBounds (specs i) pair.1).2) := by
    refine Finset.centerMass_mem_convexHull _ (fun bits _ => hwgt_nonneg bits)
      (by rw [hwgt_sum]; exact zero_lt_one) ?_
    intro bits _
    exact ⟨(ω, bits), rfl⟩
  have hcm_eq : Finset.univ.centerMass wgt corner = p := by
    simp [Finset.centerMass, hwgt_sum, hcomb]
  rwa [hcm_eq] at hmem_cm

omit [Nonempty Ω] in
private lemma isClosed_normativeCredalPolytope
    (specs : Fin n → ContractSpec Ω) :
    IsClosed (normativeCredalPolytope specs) := by
  let corners : Set (Fin n → ℝ) :=
    Set.range fun pair : Ω × (Fin n → Bool) =>
      fun i : Fin n =>
        if pair.2 i then (contractWorldBounds (specs i) pair.1).1
        else (contractWorldBounds (specs i) pair.1).2
  have heq : normativeCredalPolytope specs = convexHull ℝ corners := by
    refine Set.Subset.antisymm ?_ ?_
    · refine convexHull_min ?_ (convex_convexHull ℝ corners)
      rintro p hp
      rcases Set.mem_iUnion.mp hp with ⟨ω, hω⟩
      exact worldBox_subset_convexHull_corners specs ω hω
    · refine convexHull_mono ?_
      rintro _ ⟨⟨ω, bits⟩, rfl⟩
      refine Set.mem_iUnion.mpr ⟨ω, ?_⟩
      intro i
      by_cases h : bits i
      · simp [h, contractWorldBounds_le (specs i) ω]
      · simp [h, contractWorldBounds_le (specs i) ω]
  rw [heq]
  exact (Set.finite_range _).isClosed_convexHull ℝ

private def singleCoord (i : Fin n) : Fin n → ℝ :=
  fun j => if j = i then 1 else 0

private lemma clm_pi_apply
    (f : (Fin n → ℝ) →L[ℝ] ℝ) (q : Fin n → ℝ) :
    f q = ∑ i : Fin n, f (singleCoord i) * q i := by
  have hq : q = ∑ i : Fin n, q i • singleCoord i := by
    ext i
    simp [Finset.sum_apply, singleCoord]
  conv_lhs => rw [hq]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma clm_prod_pi_apply
    (f : ((Fin n → ℝ) × ℝ) →L[ℝ] ℝ) (w : Fin n → ℝ) (t : ℝ) :
    f (w, t) = (∑ i : Fin n, f (singleCoord i, 0) * w i) + f (0, 1) * t := by
  have hdecomp : ((w, t) : (Fin n → ℝ) × ℝ) =
      (∑ i : Fin n, w i • ((singleCoord i, 0) : (Fin n → ℝ) × ℝ)) +
      t • ((0, 1) : (Fin n → ℝ) × ℝ) := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, add_zero]
      ext i
      simp [Finset.sum_apply, singleCoord]
    · simp [Prod.snd_sum]
  conv_lhs => rw [hdecomp]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  · exact mul_comm _ _

private lemma continuous_finset_inf'
    {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.inf' hs (fun i => f i x)) := by
  classical
  refine Finset.Nonempty.cons_induction ?_ ?_ hs hf
  · intro i hi
    simpa using hi i (Finset.mem_singleton_self i)
  · intro a t ha ht ih hcont
    have ha_cont : Continuous (f a) := hcont a (Finset.mem_cons_self a t)
    have ht_cont : Continuous (fun x => t.inf' ht (fun i => f i x)) :=
      ih fun i hi => hcont i (Finset.mem_cons_of_mem hi)
    have heq : (fun x => (Finset.cons a t ha).inf' (Finset.cons_nonempty ha) (fun i => f i x)) =
        fun x => min (f a x) (t.inf' ht (fun i => f i x)) := by
      ext x
      exact Finset.inf'_cons (f := fun i => f i x) ht
    rw [heq]
    exact ha_cont.min ht_cont

/-- Theorem 10.5(b) (Unconditional Strong Duality in `EReal`):
    For any proper, closed, convex execution cost `(domC, C)` with `0 ∈ domC` and `C 0 = 0`,
    `sup_{w ∈ domC} (min_ω Π_underline(w; ω) - C(w)) = inf_{p ∈ P_N} C*(p)` in `EReal`.
    Handles both finite optima (including `C(w) = max(0, (w - 1)/2)` where `C*(3/4) = ⊤`)
    and unbounded arbitrage (`⊤ = ⊤`). -/
theorem theorem_10_5_clash_superhedging_duality
    (specs : Fin n → ContractSpec Ω)
    (domC : Set (Fin n → ℝ))
    (C : (Fin n → ℝ) → ℝ)
    (_hdom_closed : IsClosed domC)
    (hdom_zero : (0 : Fin n → ℝ) ∈ domC)
    (hC_conv : ConvexOn ℝ domC C)
    (_hC_lsc : LowerSemicontinuousOn C domC)
    (hC_zero : C 0 = 0) :
    primalClashArbEReal specs domC C = dualClashArbEReal specs domC C := by
  classical
  refine le_antisymm (theorem_10_5_weak_duality specs domC C) ?_
  let g : (Fin n → ℝ) → ℝ :=
    fun w => Finset.inf' Finset.univ Finset.univ_nonempty (fun ω => advPayoff specs w ω)
  have hg_zero : g 0 = 0 := by
    have h0 : ∀ ω : Ω, advPayoff specs 0 ω = 0 := fun ω => by simp [advPayoff]
    simp [g, h0]
  have hprimal_nonneg : (0 : EReal) ≤ primalClashArbEReal specs domC C := by
    refine le_sSup ⟨0, hdom_zero, ?_⟩
    change (0 : EReal) = ((g 0 - C 0 : ℝ) : EReal)
    simp [hg_zero, hC_zero]
  suffices hstep : ∀ r : ℝ, primalClashArbEReal specs domC C < (r : EReal) →
      dualClashArbEReal specs domC C ≤ (r : EReal) by
    by_cases htop : primalClashArbEReal specs domC C = ⊤
    · rw [htop]; exact le_top
    have hbot : primalClashArbEReal specs domC C ≠ ⊥ := by
      intro h
      have h0 : (0 : EReal) ≤ ⊥ := h ▸ hprimal_nonneg
      exact absurd h0 (by decide)
    let v : ℝ := (primalClashArbEReal specs domC C).toReal
    have hp : primalClashArbEReal specs domC C = (v : EReal) := (EReal.coe_toReal htop hbot).symm
    by_contra hlt
    have hgt : (v : EReal) < dualClashArbEReal specs domC C := lt_of_not_ge (hp ▸ hlt)
    by_cases hdtop : dualClashArbEReal specs domC C = ⊤
    · have hle := hstep (v + 1) (by rw [hp, EReal.coe_lt_coe_iff]; linarith)
      rw [hdtop] at hle
      exact absurd hle (not_le_of_gt (EReal.coe_lt_top (v + 1)))
    have hdbot : dualClashArbEReal specs domC C ≠ ⊥ := by
      intro h
      rw [h] at hgt
      exact not_lt_bot hgt
    let d : ℝ := (dualClashArbEReal specs domC C).toReal
    have hd : dualClashArbEReal specs domC C = (d : EReal) := (EReal.coe_toReal hdtop hdbot).symm
    rw [hd, EReal.coe_lt_coe_iff] at hgt
    have hle := hstep ((v + d) / 2) (by rw [hp, EReal.coe_lt_coe_iff]; linarith)
    rw [hd, EReal.coe_le_coe_iff] at hle
    linarith
  intro r hr
  have hprimal_lt : ∀ w ∈ domC, g w - C w < r := by
    intro w hw
    have hmem : ((g w - C w : ℝ) : EReal) ≤ primalClashArbEReal specs domC C :=
      le_sSup ⟨w, hw, rfl⟩
    exact EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt hmem hr)
  have hr_pos : 0 < r := by
    have h0 := hprimal_lt 0 hdom_zero
    linarith [hg_zero, hC_zero]
  have hg_cont : Continuous g := by
    refine continuous_finset_inf' Finset.univ Finset.univ_nonempty _ fun ω _ => ?_
    refine continuous_finsetSum _ fun i _ => ?_
    have h1 : Continuous (fun w : Fin n → ℝ => max 0 (w i) * (contractWorldBounds (specs i) ω).1) :=
      (continuous_const.max (continuous_apply i)).fun_mul continuous_const
    have h2 : Continuous (fun w : Fin n → ℝ => max 0 (-w i) * (contractWorldBounds (specs i) ω).2) :=
      (continuous_const.max (continuous_apply i).neg).fun_mul continuous_const
    exact h1.sub h2
  have hg_conc : ∀ (w₁ w₂ : Fin n → ℝ) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      a * g w₁ + b * g w₂ ≤ g (a • w₁ + b • w₂) := by
    intro w₁ w₂ a b ha hb _
    apply Finset.le_inf' Finset.univ_nonempty
    intro ω _
    let p := worldWorstPayout specs (a • w₁ + b • w₂) ω
    have hp_mem : p ∈ worldPayoffBox specs ω := worldWorstPayout_mem specs (a • w₁ + b • w₂) ω
    have h1 : g w₁ ≤ ∑ i, w₁ i * p i :=
      (Finset.inf'_le (fun ω' => advPayoff specs w₁ ω') (Finset.mem_univ ω)).trans
        (advPayoff_le_dot specs w₁ ω p hp_mem)
    have h2 : g w₂ ≤ ∑ i, w₂ i * p i :=
      (Finset.inf'_le (fun ω' => advPayoff specs w₂ ω') (Finset.mem_univ ω)).trans
        (advPayoff_le_dot specs w₂ ω p hp_mem)
    have hcomb : a * (∑ i, w₁ i * p i) + b * (∑ i, w₂ i * p i) =
        ∑ i, (a • w₁ + b • w₂) i * p i := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    calc
      a * g w₁ + b * g w₂ ≤ a * (∑ i, w₁ i * p i) + b * (∑ i, w₂ i * p i) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      _ = ∑ i, (a • w₁ + b • w₂) i * p i := hcomb
      _ = advPayoff specs (a • w₁ + b • w₂) ω := dot_worldWorstPayout specs (a • w₁ + b • w₂) ω
  have hg_poshom : ∀ (t : ℝ), 0 ≤ t → ∀ w : Fin n → ℝ, g (t • w) = t * g w := by
    intro t ht w
    have hadv : ∀ ω : Ω, advPayoff specs (t • w) ω = t * advPayoff specs w ω := by
      intro ω
      unfold advPayoff
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpos : max 0 (t * w i) = t * max 0 (w i) := by
        simpa [mul_zero] using (mul_max_of_nonneg (0 : ℝ) (w i) ht).symm
      have hneg : max 0 (-(t * w i)) = t * max 0 (-w i) := by
        have h1 : -(t * w i) = t * (-w i) := by ring
        rw [h1]
        simpa [mul_zero] using (mul_max_of_nonneg (0 : ℝ) (-w i) ht).symm
      simp only [Pi.smul_apply, smul_eq_mul, hpos, hneg]
      ring
    refine le_antisymm ?_ ?_
    · obtain ⟨ω₀, _, hω₀⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun ω => advPayoff specs w ω)
      calc
        g (t • w) ≤ advPayoff specs (t • w) ω₀ :=
          Finset.inf'_le (fun ω => advPayoff specs (t • w) ω) (Finset.mem_univ ω₀)
        _ = t * advPayoff specs w ω₀ := hadv ω₀
        _ = t * g w := by rw [← hω₀]
    · apply Finset.le_inf' Finset.univ_nonempty
      intro ω _
      rw [hadv ω]
      exact mul_le_mul_of_nonneg_left
        (Finset.inf'_le (fun ω' => advPayoff specs w ω') (Finset.mem_univ ω)) ht
  let U : Set ((Fin n → ℝ) × ℝ) := { x | x.2 < g x.1 - r }
  let E : Set ((Fin n → ℝ) × ℝ) := { x | x.1 ∈ domC ∧ C x.1 ≤ x.2 }
  have hU_open : IsOpen U :=
    isOpen_lt continuous_snd ((hg_cont.comp continuous_fst).sub continuous_const)
  have hU_conv : Convex ℝ U := by
    rintro ⟨w₁, t₁⟩ ht₁ ⟨w₂, t₂⟩ ht₂ a b ha hb hab
    change a * t₁ + b * t₂ < g (a • w₁ + b • w₂) - r
    have hlt_comb : a * t₁ + b * t₂ < a * (g w₁ - r) + b * (g w₂ - r) := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        simpa [U] using ht₂
      · have h1 : a * t₁ < a * (g w₁ - r) := mul_lt_mul_of_pos_left ht₁ ha_pos
        have h2 : b * t₂ ≤ b * (g w₂ - r) := mul_le_mul_of_nonneg_left (le_of_lt ht₂) hb
        linarith
    have hconc := hg_conc w₁ w₂ a b ha hb hab
    have hr_eq : a * (g w₁ - r) + b * (g w₂ - r) = (a * g w₁ + b * g w₂) - r := by
      calc
        a * (g w₁ - r) + b * (g w₂ - r) = (a * g w₁ + b * g w₂) - (a + b) * r := by ring
        _ = (a * g w₁ + b * g w₂) - r := by rw [hab, one_mul]
    linarith
  have hE_conv : Convex ℝ E := by
    rintro ⟨w₁, t₁⟩ ⟨hw₁, ht₁⟩ ⟨w₂, t₂⟩ ⟨hw₂, ht₂⟩ a b ha hb hab
    refine ⟨hC_conv.1 hw₁ hw₂ ha hb hab, ?_⟩
    have hconv := hC_conv.2 hw₁ hw₂ ha hb hab
    have h1 : a * C w₁ ≤ a * t₁ := mul_le_mul_of_nonneg_left ht₁ ha
    have h2 : b * C w₂ ≤ b * t₂ := mul_le_mul_of_nonneg_left ht₂ hb
    simp only [smul_eq_mul] at hconv
    change C (a • w₁ + b • w₂) ≤ a * t₁ + b * t₂
    linarith
  have h_disj : Disjoint U E := by
    rw [Set.disjoint_left]
    rintro ⟨w, t⟩ hU ⟨hw, htE⟩
    have hlt := hprimal_lt w hw
    change t < g w - r at hU
    linarith
  obtain ⟨f, c, hfU, hfE⟩ := geometric_hahn_banach_open hU_conv hU_open hE_conv h_disj
  let a : Fin n → ℝ := fun i => f (singleCoord i, 0)
  let α : ℝ := f (0, 1)
  have hf_eq : ∀ (w : Fin n → ℝ) (t : ℝ), f (w, t) = (∑ i, a i * w i) + α * t :=
    fun w t => clm_prod_pi_apply f w t
  have hc_nonpos : c ≤ 0 := by
    have h0E : ((0, 0) : (Fin n → ℝ) × ℝ) ∈ E := ⟨hdom_zero, by simp [hC_zero]⟩
    have h := hfE _ h0E
    simpa [hf_eq] using h
  have hα_pos : 0 < α := by
    have h0U : ((0, -r - 1) : (Fin n → ℝ) × ℝ) ∈ U := by
      change -r - 1 < g 0 - r
      linarith [hg_zero]
    have h := hfU _ h0U
    rw [hf_eq] at h
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at h
    nlinarith
  let p : Fin n → ℝ := fun i => -(a i) / α
  let c' : ℝ := c / α
  have hfenchel_le : fenchelConjugateEReal domC C p ≤ ((-c' : ℝ) : EReal) := by
    unfold fenchelConjugateEReal
    refine sSup_le ?_
    rintro _ ⟨w, hw, rfl⟩
    apply EReal.coe_le_coe_iff.mpr
    have hEw : (w, C w) ∈ E := ⟨hw, le_rfl⟩
    have h := hfE _ hEw
    rw [hf_eq] at h
    have hsum : ∑ i : Fin n, p i * w i = -(∑ i : Fin n, a i * w i) / α := by
      simp only [p, neg_div, neg_mul, Finset.sum_neg_distrib, div_eq_mul_inv,
        Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, neg_div]
    dsimp [c']
    have hdiv : c / α ≤ (∑ i : Fin n, a i * w i) / α + C w := by
      rw [div_le_iff₀ hα_pos, add_mul, div_mul_cancel₀ _ (ne_of_gt hα_pos)]
      linarith
    linarith
  have hgap : ∀ w : Fin n → ℝ, g w - (∑ i : Fin n, p i * w i) ≤ c' + r := by
    intro w
    by_contra hlt
    push_neg at hlt
    let ε : ℝ := (g w - (∑ i : Fin n, p i * w i) - (c' + r)) / 2
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    have hmemU : (w, g w - r - ε) ∈ U := by
      change g w - r - ε < g w - r
      linarith
    have h := hfU _ hmemU
    rw [hf_eq] at h
    have ha_sum : (∑ i : Fin n, a i * w i) = -α * (∑ i : Fin n, p i * w i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [p]
      field_simp [ne_of_gt hα_pos]
    rw [ha_sum] at h
    have hmul : α * (g w - (∑ i : Fin n, p i * w i) - r - ε) < α * c' := by
      have hc_eq : α * c' = c := by dsimp [c']; field_simp [ne_of_gt hα_pos]
      linarith
    have hcancel : g w - (∑ i : Fin n, p i * w i) - r - ε < c' :=
      lt_of_mul_lt_mul_left hmul hα_pos.le
    dsimp [ε] at hcancel
    linarith
  have hnegc'_le_r : -c' ≤ r := by
    have h0 := hgap 0
    simp only [hg_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero] at h0
    linarith
  have hg_le_dot : ∀ w : Fin n → ℝ, g w ≤ ∑ i : Fin n, w i * p i := by
    intro w
    have hcomm : (∑ i : Fin n, w i * p i) = ∑ i : Fin n, p i * w i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm]
    by_contra hlt
    push_neg at hlt
    let δ : ℝ := g w - ∑ i : Fin n, p i * w i
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    let t : ℝ := (c' + r + 1) / δ
    have ht_pos : 0 < t := div_pos (by linarith) hδ_pos
    have hscaled := hgap (t • w)
    rw [hg_poshom t ht_pos.le w] at hscaled
    have hsum_t : (∑ i : Fin n, p i * (t • w) i) = t * (∑ i : Fin n, p i * w i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply, smul_eq_mul]; ring
    rw [hsum_t] at hscaled
    have htδ : t * δ = c' + r + 1 := by
      dsimp [t]
      field_simp [ne_of_gt hδ_pos]
    have hprod : t * g w - t * (∑ i : Fin n, p i * w i) = t * δ := by dsimp [δ]; ring
    linarith
  have hp_mem : p ∈ normativeCredalPolytope specs := by
    by_contra hp_not
    obtain ⟨h, u, hpu, hpoly⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ _) (isClosed_normativeCredalPolytope specs) hp_not
    let w : Fin n → ℝ := fun i => h (singleCoord i)
    have hh_eq : ∀ q : Fin n → ℝ, h q = ∑ i : Fin n, w i * q i :=
      fun q => clm_pi_apply h q
    have hu_le_g : u ≤ g w := by
      apply (lemma_10_4_support_function specs w).2
      rintro _ ⟨q, hq, rfl⟩
      rw [← hh_eq q]
      exact le_of_lt (hpoly q hq)
    have hp_lt_u : (∑ i : Fin n, w i * p i) < u := by rwa [← hh_eq p]
    linarith [hg_le_dot w]
  exact le_trans (sInf_le ⟨p, hp_mem, rfl⟩)
    (le_trans hfenchel_le (EReal.coe_le_coe_iff.mpr hnegc'_le_r))

/-- Theorem 10.6 (Fractional Clash Arbitrage Certification — Lower Facet):
    Under the two-venue clash structure where Venue 1 is clash-free and Venue 2 pays in `[δ_lo, δ_hi]`
    on `K_rule`, whenever `a₂ < δ_lo * b₁`, the portfolio `w = (-δ_lo, +1)` achieves strictly
    positive guaranteed profit `δ_lo * b₁ - a₂ > 0` in every clean and clash world. -/
theorem theorem_10_6_lower_facet_fractional_hedge
    (δ : PayoutInterval) (b₁ a₂ : ℝ)
    (_h_edge : a₂ < δ.lo * b₁)
    (y₁ y₂ : ℝ)
    (h_world :
      (y₁ = 0 ∧ y₂ = 0) ∨
      (y₁ = 1 ∧ y₂ = 1) ∨
      (y₁ = 1 ∧ δ.lo ≤ y₂ ∧ y₂ ≤ δ.hi) ∨
      (y₁ = 0 ∧ δ.lo ≤ y₂ ∧ y₂ ≤ δ.hi)) :
    (-δ.lo * y₁ + 1 * y₂) + (δ.lo * b₁ - a₂) ≥ δ.lo * b₁ - a₂ := by
  rcases h_world with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hlo, _⟩ | ⟨rfl, hlo, _⟩
  · linarith
  · linarith [δ.h_le, δ.h_hi]
  · linarith
  · linarith [δ.h_lo]

/-- Theorem 10.6 (Fractional Clash Arbitrage Certification — Upper Facet):
    Whenever `b₂ > δ_hi + (1 - δ_hi) * a₁`, the portfolio `w = (+(1 - δ_hi), -1)` achieves
    guaranteed profit `≥ b₂ - δ_hi - (1 - δ_hi) * a₁ > 0` in every clean and clash world. -/
theorem theorem_10_6_upper_facet_fractional_hedge
    (δ : PayoutInterval) (a₁ b₂ : ℝ)
    (y₁ y₂ : ℝ)
    (h_world :
      (y₁ = 0 ∧ y₂ = 0) ∨
      (y₁ = 1 ∧ y₂ = 1) ∨
      (y₁ = 1 ∧ δ.lo ≤ y₂ ∧ y₂ ≤ δ.hi) ∨
      (y₁ = 0 ∧ δ.lo ≤ y₂ ∧ y₂ ≤ δ.hi)) :
    ((1 - δ.hi) * y₁ - y₂) + (b₂ - (1 - δ.hi) * a₁) ≥ b₂ - δ.hi - (1 - δ.hi) * a₁ := by
  rcases h_world with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _, hhi⟩ | ⟨rfl, _, hhi⟩
  · linarith [δ.h_lo, δ.h_le]
  · linarith
  · linarith [δ.h_hi]
  · linarith

/-- A strict lower-facet price violation pays positive profit in every listed world. -/
theorem lower_facet_profit_positive
    (δ : PayoutInterval) (b₁ a₂ y₁ y₂ : ℝ)
    (h_edge : a₂ < δ.lo * b₁)
    (h_world :
      (y₁ = 0 ∧ y₂ = 0) ∨
      (y₁ = 1 ∧ y₂ = 1) ∨
      (y₁ = 1 ∧ δ.lo ≤ y₂ ∧ y₂ ≤ δ.hi) ∨
      (y₁ = 0 ∧ δ.lo ≤ y₂ ∧ y₂ ≤ δ.hi)) :
    0 < (-δ.lo * y₁ + y₂) + (δ.lo * b₁ - a₂) := by
  have hbound := theorem_10_6_lower_facet_fractional_hedge δ b₁ a₂ h_edge y₁ y₂ h_world
  linarith

/-- A strict upper-facet price violation pays positive profit in every listed world. -/
theorem upper_facet_profit_positive
    (δ : PayoutInterval) (a₁ b₂ y₁ y₂ : ℝ)
    (h_edge : δ.hi + (1 - δ.hi) * a₁ < b₂)
    (h_world :
      (y₁ = 0 ∧ y₂ = 0) ∨
      (y₁ = 1 ∧ y₂ = 1) ∨
      (y₁ = 1 ∧ δ.lo ≤ y₂ ∧ y₂ ≤ δ.hi) ∨
      (y₁ = 0 ∧ δ.lo ≤ y₂ ∧ y₂ ≤ δ.hi)) :
    0 < ((1 - δ.hi) * y₁ - y₂) + (b₂ - (1 - δ.hi) * a₁) := by
  have hbound := theorem_10_6_upper_facet_fractional_hedge δ a₁ b₂ y₁ y₂ h_world
  linarith

omit [Fintype Ω] [Nonempty Ω] in
/-- Theorem 10.8(3) (Any-Time Soundness Under Latency-Budgeted Pricing):
    Any valid lower bound `v_LB ≤ min_ω Π_underline(w; ω)` with `v_LB - C(w) > 0` certifies
    strictly positive profit in every world `ω ∈ Ω`. -/
theorem theorem_10_8_anytime_soundness
    (specs : Fin n → ContractSpec Ω)
    (C : (Fin n → ℝ) → ℝ)
    (w : Fin n → ℝ) (v_LB : ℝ)
    (h_lb : ∀ ω : Ω, v_LB ≤ advPayoff specs w ω)
    (h_pos : 0 < v_LB - C w) :
    ∀ ω : Ω, 0 < advPayoff specs w ω - C w := by
  intro ω
  linarith [h_lb ω]

/-- Soundness of simultaneous Primal-Dual Bracket `L <= V_arb <= U(p)`:
    any feasible portfolio `w ∈ domC` with certified payoff lower bound `v_LB`,
    paired with any finite simplex mixture of globally admissible world-box
    realizations `p = ∑ α_j y_j`, lies in `P_N` and brackets `primalClashArbEReal`. -/
theorem primal_dual_bracket_sound
    {ι : Type*} [Fintype ι]
    (specs : Fin n → ContractSpec Ω)
    (domC : Set (Fin n → ℝ)) (C : (Fin n → ℝ) → ℝ)
    (w : Fin n → ℝ) (hw : w ∈ domC) (v_LB : ℝ)
    (h_lb : ∀ ω : Ω, v_LB ≤ advPayoff specs w ω)
    (α : ι → ℝ) (ω_sup : ι → Ω) (y : ι → Fin n → ℝ)
    (hα_nonneg : ∀ j, 0 ≤ α j)
    (hα_sum : ∑ j : ι, α j = 1)
    (hy_box : ∀ j, y j ∈ worldPayoffBox specs (ω_sup j)) :
    let p : Fin n → ℝ := fun i => ∑ j : ι, α j * y j i
    p ∈ normativeCredalPolytope specs ∧
    ((v_LB - C w : ℝ) : EReal) ≤ primalClashArbEReal specs domC C ∧
    primalClashArbEReal specs domC C ≤ fenchelConjugateEReal domC C p := by
  intro p
  have hp_cm : p = Finset.univ.centerMass α y := by
    ext i
    simp [p, Finset.centerMass, hα_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hp_mem : p ∈ normativeCredalPolytope specs := by
    rw [hp_cm]
    refine Finset.centerMass_mem_convexHull _ (fun j _ => hα_nonneg j)
      (by rw [hα_sum]; exact zero_lt_one) ?_
    intro j _
    exact Set.mem_iUnion.mpr ⟨ω_sup j, hy_box j⟩
  have h_inf_ge : v_LB ≤ Finset.inf' Finset.univ Finset.univ_nonempty (fun ω => advPayoff specs w ω) :=
    Finset.le_inf' Finset.univ_nonempty (fun ω => advPayoff specs w ω) (fun ω _ => h_lb ω)
  have h_lower : ((v_LB - C w : ℝ) : EReal) ≤ primalClashArbEReal specs domC C :=
    le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) (le_sSup ⟨w, hw, rfl⟩)
  have h_upper : primalClashArbEReal specs domC C ≤ fenchelConjugateEReal domC C p :=
    le_trans (theorem_10_5_weak_duality specs domC C) (sInf_le ⟨p, hp_mem, rfl⟩)
  exact ⟨hp_mem, h_lower, h_upper⟩

end MultiContract

/-- Replacing a region by every value of one coordinate preserves its world coverage. -/
theorem branch_partition_preserves_coverage {World Symbol : Type*}
    (region : Set World) (coordinate : World → Symbol) :
    (⋃ symbol : Symbol, {w : World | w ∈ region ∧ coordinate w = symbol}) = region := by
  ext w
  constructor
  · intro hw
    obtain ⟨_, hregion, _⟩ := Set.mem_iUnion.mp hw
    exact hregion
  · intro hw
    exact Set.mem_iUnion.mpr ⟨coordinate w, hw, rfl⟩

/-- A bound checked in every region of a covering partition holds in every admissible world. -/
theorem pricing_lower_bound_of_cover {World Leaf : Type*}
    (admissible : Set World) (region : Leaf → Set World) (price : World → ℝ) (lower : ℝ)
    (cover : admissible ⊆ ⋃ leaf, region leaf)
    (localBound : ∀ leaf w, w ∈ region leaf → lower ≤ price w) :
    ∀ w ∈ admissible, lower ≤ price w := by
  intro w hw
  obtain ⟨leaf, hleaf⟩ := Set.mem_iUnion.mp (cover hw)
  exact localBound leaf w hleaf

/-- Joining the selected clique tables expresses their conjunction on the same world. -/
theorem merged_clique_world_iff {World Clique : Type*}
    (rowAdmitted : Clique → World → Prop) (merged : Set Clique) (w : World) :
    (∀ c, rowAdmitted c w) ↔
    (∀ c ∈ merged, rowAdmitted c w) ∧ (∀ c ∉ merged, rowAdmitted c w) := by
  constructor
  · intro h
    exact ⟨fun c _ => h c, fun c _ => h c⟩
  · intro ⟨inside, outside⟩ c
    by_cases hc : c ∈ merged
    · exact inside c hc
    · exact outside c hc

/-- The old clique objectives contribute exactly once after joining a disjoint region. -/
theorem merged_clique_objective_eq {Clique : Type*} [DecidableEq Clique]
    (kept merged : Finset Clique) (cost : Clique → ℝ) (disjoint : Disjoint kept merged) :
    ∑ c ∈ kept ∪ merged, cost c = (∑ c ∈ kept, cost c) + (∑ c ∈ merged, cost c) :=
  Finset.sum_union disjoint

end SemArb
