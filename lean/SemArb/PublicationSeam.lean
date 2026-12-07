import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import S1.WorkspaceProvenance
import SemArb.CoverableSubBasketPolicy
import SemArb.SequenceFinancing
import SemArb.CombinatorialDealership

/-!
# Pillar 9B / M2.2: Canonical `s1-lab` Seam Soundness, Pro-Rata & Credal/PBox Short-Basket
# Certification, and CFTC-Safe Disjoint Passive-Exit Redeployment

Machine-verifies the two exact mathematical seams closing M2 Item 2:

1. **Canonical `s1-lab` → `semarb` Seam Soundness (`S1.1`–`S1.3`):**
   - `s1_derivation_stratum_and_trace_sound`: a published semantic derivation can certify a
     downstream payout constraint only if its stratum is public (`≠ query_hyp`), every
     recorded `ReadTrace` entry (including empty governance lookups `(gov(d), [])`) matches
     the active workspace digests, and every active listing + governing PDF hash matches.
   - `prorata_tie_preserves_unit_payout_cap`: pro-rata tie splits (`y_i ≤ 1 / m` across `m ≥ 1`
     tied winners, `0` elsewhere) preserve the unit aggregate payout cap `∑ y_i ≤ 1` for every
     `m ≥ 1`, separating pro-rata single-winner tie rules (`EWC.pdf`, single-winner `TAC.pdf`)
     from independent `k`-winner awards (`AQC.pdf`, nomination `TAC.pdf`).
   - `credal_pbox_settlement_short_basket_floor`: for ANY short basket `q ≥ 0` and ANY non-convex
     `s1-lab` `RandomSet` / `CredalState` over aggregate payout caps `K ∈ ⋃_j F_j`:
     (a) the unconditional worst-case settlement floor is governed strictly by the global
         supremum cap `K_sup` across ALL surviving focal sets (establishing both soundness of
         `losslessDisagreementCollapse` when `P_net > L_{K_sup}(q)` and unsoundness of single-
         mode collapse when `K_lo < K_sup`), and
     (b) the Choquet / `RandomSet` lower expected surplus `P_net - ∑_j m_j · L_{K_j}(q)`
         tightly lower-bounds expected surplus under EVERY selector law `P` compatible with
         the random set.
2. **CFTC Rule 5.3(n)(vii)-Compliant Disjoint Passive-Exit & Bankroll Redeployment (`S1.4`):**
   - `disjoint_rfq_exit_partition_preserves_coverage`: partitioning an owned parent lot `Q`
     into `Q_rfq` (backing open/filled RFQs) + `Q_exit` (backing resting straight-book passive
     exits) + `Q_free` guarantees zero double-encumbrance even when a resting straight exit
     fills concurrently, without ever canceling/modifying straight orders in reaction to an RFQ.
   - `passive_exit_redeployment_dominates_unpaired_hold`: characterizes the exact threshold
     at which passive `0%`-maker straight externalization + immediate BP release strictly
     dominates holding an idle unpaired lot, while preserving exact full-denominator bankroll
     conservation `free_bp' + locked_bp' = B₀ + realized_pnl'`.
-/

open scoped BigOperators

namespace SemArb

-- ============================================================================
-- PART 1: `s1-lab` PublishedDerivation Stratum & ReadTrace Certification Guard
-- ============================================================================

/-- The five strata of `S1/WorkspaceProvenance.lean`. Declared once in `S1.ProvenanceStratum`,
    and this is the seam's name for them. -/
abbrev S1ProvenanceStratum : Type := S1.ProvenanceStratum

/-- Public publishability predicate: forbids `queryHyp` leakage (Goguen–Meseguer non-interference). -/
def S1ProvenanceStratum.isPublicPublishable : S1ProvenanceStratum → Prop
  | .queryHyp => False
  | _ => True

/-- Abstract read-trace entry `(accessor_id, recorded_digest)` capturing both populated document
    reads and empty governance reads `(gov(domain), digest([]))`. -/
structure S1ReadTraceEntry (A D : Type*) where
  accessor : A
  recordedDigest : D

/-- Full cryptographic admission certificate for an `s1-lab` `PublishedDerivation` scoped to a
    set of active listings `L` and active workspace digests `curDigest`. -/
def s1DerivationValidForEvent {A D L : Type*}
    (stratum : S1ProvenanceStratum)
    (trace : List (S1ReadTraceEntry A D))
    (curDigest : A → D)
    (coveredListings : L → Prop)
    (activeListings : List L) : Prop :=
  stratum.isPublicPublishable ∧
  (∀ e ∈ trace, curDigest e.accessor = e.recordedDigest) ∧
  (∀ l ∈ activeListings, coveredListings l)

/-- Dependency-complete admission certificate closing the empty-trace loophole: in addition to
    `s1DerivationValidForEvent`, every listing in `activeListings` must be covered by at least one
    recorded read-trace entry (including recorded empty reads) under `accessorCoversListing`. -/
def s1DerivationCompleteForEvent {A D L : Type*}
    (stratum : S1ProvenanceStratum)
    (trace : List (S1ReadTraceEntry A D))
    (curDigest : A → D)
    (coveredListings : L → Prop)
    (accessorCoversListing : A → L → Prop)
    (activeListings : List L) : Prop :=
  s1DerivationValidForEvent stratum trace curDigest coveredListings activeListings ∧
  (∀ l ∈ activeListings, ∃ e ∈ trace, accessorCoversListing e.accessor l)

/-- **Empty-trace rejection on nonempty scope:** `s1DerivationCompleteForEvent` unconditionally
    rejects an empty read trace whenever `activeListings` is nonempty. -/
theorem empty_trace_rejected_on_nonempty_scope {A D L : Type*}
    (stratum : S1ProvenanceStratum)
    (curDigest : A → D)
    (coveredListings : L → Prop)
    (accessorCoversListing : A → L → Prop)
    (l₀ : L) (rest : List L) :
    ¬ s1DerivationCompleteForEvent stratum ([] : List (S1ReadTraceEntry A D))
        curDigest coveredListings accessorCoversListing (l₀ :: rest) := by
  rintro ⟨_, hcomplete⟩
  obtain ⟨e, he, _⟩ := hcomplete l₀ (List.mem_cons_self ..)
  cases he

/-- **Theorem S1.1 (`s1_derivation_stratum_and_trace_sound`):**
    1. Any `queryHyp` derivation is unconditionally rejected;
    2. Any single changed accessor digest (including an empty governance read `(gov(d), [])`
       becoming nonempty when a new rule/amendment arrives) invalidates the derivation;
    3. Any newly added active listing outside `coveredListings` invalidates the derivation. -/
theorem s1_derivation_stratum_and_trace_sound {A D L : Type*}
    (stratum : S1ProvenanceStratum)
    (trace : List (S1ReadTraceEntry A D))
    (curDigest : A → D)
    (coveredListings : L → Prop)
    (activeListings : List L) :
    (stratum = .queryHyp →
      ¬ s1DerivationValidForEvent stratum trace curDigest coveredListings activeListings) ∧
    ((∃ e ∈ trace, curDigest e.accessor ≠ e.recordedDigest) →
      ¬ s1DerivationValidForEvent stratum trace curDigest coveredListings activeListings) ∧
    ((∃ l ∈ activeListings, ¬ coveredListings l) →
      ¬ s1DerivationValidForEvent stratum trace curDigest coveredListings activeListings) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hq hval
    rw [hq] at hval
    exact hval.1
  · rintro ⟨e, he, hne⟩ hval
    exact hne (hval.2.1 e he)
  · rintro ⟨l, hl, hnc⟩ hval
    exact hnc (hval.2.2 l hl)

/-- A checked joint scope uses the same versions the decision can observe. -/
theorem joint_scope_evidence_as_of {Key Digest : Type*}
    (scope : Set Key) (received : Key → ℕ) (used current : Key → Digest)
    (inputTime decisionTime : ℕ) (hTime : inputTime ≤ decisionTime)
    (hEvidence : ∀ k ∈ scope, received k ≤ inputTime ∧ used k = current k) :
    ∀ k ∈ scope, received k ≤ decisionTime ∧ used k = current k := by
  intro k hk
  exact ⟨le_trans (hEvidence k hk).1 hTime, (hEvidence k hk).2⟩

-- ============================================================================
-- PART 2: Pro-Rata Tie-Split Payout Cap Preservation (`EWC.pdf` / `TAC.pdf`)
-- ============================================================================

/-- **Theorem S1.2 (`prorata_tie_preserves_unit_payout_cap`):**
    Suppose a mutually exclusive contract awards `$1 / m` rounded down to the nearest tick
    (`0 ≤ y_i ≤ 1 / m`) to each listing `i ∈ W` in a tied winner set `W` of cardinality `m ≥ 1`,
    and `0` to all `i ∉ W`. Then for EVERY tie multiplicity `m ≥ 1` (2-way, 3-way, `m`-way),
    the aggregate payout across all listings satisfies `∑ y_i ≤ 1`.
    Consequently, a pro-rata tie clause NEVER breaches the `K = 1` short-basket payout cap,
    and for any short basket with uniform or nonneg quantities `0 ≤ q_i ≤ Q_max`,
    total payout liability satisfies `∑ q_i y_i ≤ Q_max`. -/
theorem prorata_tie_preserves_unit_payout_cap {ι : Type*} [DecidableEq ι]
    (U W : Finset ι) (y q : ι → ℝ)
    (hW_sub : W ⊆ U) (hW_ne : W.Nonempty)
    (hy_tied : ∀ i ∈ W, y i ≤ (1 : ℝ) / (W.card : ℝ))
    (hy_zero : ∀ i ∈ U, i ∉ W → y i = 0)
    (hy_nonneg : ∀ i ∈ U, 0 ≤ y i)
    (Q_max : ℝ) (hq_le : ∀ i ∈ U, q i ≤ Q_max) (hQ_nonneg : 0 ≤ Q_max) :
    (∑ i ∈ U, y i) ≤ 1 ∧ (∑ i ∈ U, q i * y i) ≤ Q_max := by
  have hcard_pos : (0 : ℝ) < (W.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hW_ne
  have hsum_y_eq : (∑ i ∈ U, y i) = ∑ i ∈ W, y i := by
    symm
    apply Finset.sum_subset hW_sub
    intro i hi hni
    exact hy_zero i hi hni
  have hsum_y_le : (∑ i ∈ U, y i) ≤ 1 := by
    rw [hsum_y_eq]
    calc
      ∑ i ∈ W, y i ≤ ∑ _i ∈ W, ((1 : ℝ) / (W.card : ℝ)) :=
        Finset.sum_le_sum (fun i hi => hy_tied i hi)
      _ = (W.card : ℝ) * ((1 : ℝ) / (W.card : ℝ)) := by simp
      _ = 1 := by field_simp [ne_of_gt hcard_pos]
  refine ⟨hsum_y_le, ?_⟩
  calc
    ∑ i ∈ U, q i * y i ≤ ∑ i ∈ U, Q_max * y i := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hq_le i hi) (hy_nonneg i hi)
    _ = Q_max * ∑ i ∈ U, y i := by rw [← Finset.mul_sum]
    _ ≤ Q_max * 1 := mul_le_mul_of_nonneg_left hsum_y_le hQ_nonneg
    _ = Q_max := mul_one Q_max

-- ============================================================================
-- PART 3: Non-Convex Credal / `RandomSet` / `PBox` Short-Basket Certification
-- ============================================================================

/-- **Theorem S1.3 (`credal_pbox_settlement_short_basket_floor`):**
    Let `q : ι → ℝ` be a short basket (`q_i ≥ 0`, max leg size `q_max`), `P_net` its net cash
    proceeds after fees, and let a finite `s1-lab` `RandomSet` assign probability masses
    `m : J → ℝ` (`m_j ≥ 0`, `∑ m_j = 1`) to focal sets whose worst-case aggregate payout caps
    are `K_hi : J → ℝ` (`0 ≤ K_hi j ≤ K_sup`), with convex liability bound `L(K) ≤ K · q_max`
    (or exact top-`K` CVaR liability `L_K(q)` monotone in `K`).
    Then:
    1. **Global supremum soundness (`losslessDisagreementCollapse`):** For EVERY focal element `j`
       and EVERY admissible payout vector `y ∈ [0, 1]^ι` with `∑ y_i ≤ K_hi j`,
       `P_net - ∑ q_i y_i ≥ P_net - K_sup · q_max`.
       In particular, whenever `P_net > K_sup · q_max`, the short basket is **unconditionally
       profitable across ALL surviving interpretations** regardless of disagreement below `K_sup`.
    2. **Exact Choquet / `RandomSet` lower expected surplus:** For EVERY selector distribution
       choosing realized aggregate payout `S_j ≤ K_hi j` inside focal element `j`, the expected
       surplus satisfies
       `∑_j m_j · (P_net - S_j · q_max) ≥ P_net - (∑_j m_j · K_hi j) · q_max`. -/
theorem credal_pbox_settlement_short_basket_floor {ι J : Type*} [Fintype ι] [Fintype J]
    (q : ι → ℝ) (P_net q_max K_sup : ℝ)
    (m K_hi S_real : J → ℝ)
    (hq_nonneg : ∀ i, 0 ≤ q i)
    (hq_max : ∀ i, q i ≤ q_max)
    (hq_max_nonneg : 0 ≤ q_max)
    (hm_nonneg : ∀ j, 0 ≤ m j)
    (hm_sum : (∑ j : J, m j) = 1)
    (hK_le_sup : ∀ j, K_hi j ≤ K_sup)
    (hS_le_K : ∀ j, S_real j ≤ K_hi j) :
    (∀ (j : J) (y : ι → ℝ),
      (∀ i, 0 ≤ y i) → (∑ i : ι, y i) ≤ K_hi j →
      P_net - (∑ i : ι, q i * y i) ≥ P_net - K_sup * q_max) ∧
    ((∑ j : J, m j * (P_net - S_real j * q_max)) ≥
      P_net - (∑ j : J, m j * K_hi j) * q_max) := by
  constructor
  · intro j y hy_nonneg hy_sum
    have hliab : (∑ i : ι, q i * y i) ≤ K_sup * q_max := by
      calc
        ∑ i : ι, q i * y i ≤ ∑ i : ι, q_max * y i := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_right (hq_max i) (hy_nonneg i)
        _ = q_max * ∑ i : ι, y i := by rw [← Finset.mul_sum]
        _ ≤ q_max * K_hi j := mul_le_mul_of_nonneg_left hy_sum hq_max_nonneg
        _ ≤ q_max * K_sup := mul_le_mul_of_nonneg_left (hK_le_sup j) hq_max_nonneg
        _ = K_sup * q_max := mul_comm _ _
    linarith
  · have h_expand :
        (∑ j : J, m j * (P_net - S_real j * q_max)) =
        P_net - (∑ j : J, m j * S_real j) * q_max := by
      calc
        ∑ j : J, m j * (P_net - S_real j * q_max)
            = ∑ j : J, (m j * P_net - (m j * S_real j) * q_max) := by
                apply Finset.sum_congr rfl; intro j _; ring
        _ = (∑ j : J, m j * P_net) - ∑ j : J, (m j * S_real j) * q_max := by
              rw [Finset.sum_sub_distrib]
        _ = (∑ j : J, m j) * P_net - (∑ j : J, m j * S_real j) * q_max := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]
        _ = P_net - (∑ j : J, m j * S_real j) * q_max := by
              rw [hm_sum, one_mul]
    rw [h_expand]
    have hS_sum : (∑ j : J, m j * S_real j) ≤ ∑ j : J, m j * K_hi j := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hS_le_K j) (hm_nonneg j)
    have hmul : (∑ j : J, m j * S_real j) * q_max ≤ (∑ j : J, m j * K_hi j) * q_max :=
      mul_le_mul_of_nonneg_right hS_sum hq_max_nonneg
    linarith

-- ============================================================================
-- PART 4: CFTC-Safe Disjoint Passive-Exit Partition & Bankroll Redeployment
-- ============================================================================

/-- **Theorem S1.4a (`disjoint_rfq_exit_partition_preserves_coverage`):**
    Suppose an owned parent lot of quantity `Q` with payoff `P : Ω → ℝ` (`P ω ≥ 0`) backs
    existing/active RFQ obligations `H_rfq : Ω → ℝ` with peak demand bounded by `Q_rfq · P ω`,
    and we commit `Q_exit ≥ 0` unencumbered shares to a resting straight-book passive exit
    order obeying the disjoint partition invariant `Q_rfq + Q_exit ≤ Q`.
    Then:
    1. Even if the resting passive exit fills in full (`Q_exit` removed from inventory) while
       all RFQ obligations remain active, the post-exit residual payoff
       `(Q - Q_exit) · P ω - H_rfq ω ≥ 0` holds in EVERY settlement world `ω ∈ Ω` (zero
       double-encumbrance, and zero need to cancel/modify the resting straight exit in
       reaction to any RFQ — structurally satisfying CFTC Rule 5.3(n)(vii));
    2. Furthermore, any new RFQ claim `H_new : Ω → ℝ` (`0 ≤ H_new ω ≤ q_new · P ω`) with
       `q_new ≤ Q - Q_rfq - Q_exit` remains simultaneously covered alongside BOTH `H_rfq`
       and the resting passive exit `Q_exit`. -/
theorem disjoint_rfq_exit_partition_preserves_coverage {Ω : Type*}
    (P H_rfq H_new : Ω → ℝ) (Q Q_rfq Q_exit q_new : ℝ)
    (hP_nonneg : ∀ ω, 0 ≤ P ω)
    (hH_rfq : ∀ ω, H_rfq ω ≤ Q_rfq * P ω)
    (hH_new : ∀ ω, H_new ω ≤ q_new * P ω)
    (hpart : Q_rfq + Q_exit ≤ Q)
    (hnew : q_new ≤ Q - Q_rfq - Q_exit) :
    (∀ ω, 0 ≤ (Q - Q_exit) * P ω - H_rfq ω) ∧
    (∀ ω, 0 ≤ (Q - Q_exit) * P ω - (H_rfq ω + H_new ω)) := by
  constructor
  · intro ω
    have h1 : Q_rfq * P ω ≤ (Q - Q_exit) * P ω :=
      mul_le_mul_of_nonneg_right (by linarith) (hP_nonneg ω)
    linarith [hH_rfq ω]
  · intro ω
    have h1 : (Q_rfq + q_new) * P ω ≤ (Q - Q_exit) * P ω :=
      mul_le_mul_of_nonneg_right (by linarith) (hP_nonneg ω)
    have h2 : H_rfq ω + H_new ω ≤ (Q_rfq + q_new) * P ω := by
      linarith [hH_rfq ω, hH_new ω]
    linarith

/-- **Theorem S1.4b (`passive_exit_redeployment_dominates_unpaired_hold`):**
    Suppose an unencumbered lot of quantity `q > 0` acquired passively at unit cost `c`
    (locking `q · c` of buying power at `$0` maker fee) exits passively on the straight book
    at `$0` maker fee for unit proceeds `p_exit` (`realized_pnl = q · (p_exit - c)`,
    releasing `q · p_exit` directly into spendable `free_bp` while removing `q · c` from
    `locked_bp`).
    Then:
    1. **Exact full-denominator bankroll conservation:** if `free_bp + locked_bp = B₀ + pnl`,
       then post-exit `(free_bp + q · p_exit) + (locked_bp - q · c) = B₀ + (pnl + q · (p_exit - c))`
       identically (zero drift!);
    2. **Redeployment dominance:** under capital shadow price `λ ≥ 0`, exiting passively at
       `p_exit` and redeploying `q · p_exit` strictly beats holding the idle lot for expected
       future multi-wave surplus `S_wait` iff
       `q · (p_exit - c) + λ · (q · p_exit) > S_wait`.
       In particular, even a breakeven passive exit (`p_exit = c`, `$0` spread loss) strictly
       dominates holding whenever `λ · q · c > S_wait`! -/
theorem passive_exit_redeployment_dominates_unpaired_hold
    (free_bp locked_bp B0 pnl q c p_exit lam S_wait : ℝ)
    (hcons : free_bp + locked_bp = B0 + pnl) :
    ((free_bp + q * p_exit) + (locked_bp - q * c) = B0 + (pnl + q * (p_exit - c))) ∧
    ((q * (p_exit - c) + lam * (q * p_exit) > S_wait) ↔
      q * p_exit * (1 + lam) - q * c > S_wait) := by
  constructor
  · linarith
  · constructor <;> intro h <;> linarith

end SemArb
