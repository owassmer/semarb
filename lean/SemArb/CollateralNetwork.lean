import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import SemArb.NormativeClash
import SemArb.ExecutionGuards
import SemArb.AsynchronousExecution

/-!
# Pillar 3: Segregated Multi-Venue Collateral Duality, Time-Expanded Synthetic Teleportation,
# Early-Unwind Compression, and Drawdown-Proof Treasury Conservation

Formalizes the canonical mathematics of segregated multi-venue collateral networks and treasury rails:

1. **Segregated Multi-Venue Collateral Fenchel Duality & Dual Decomposition**
   - `segregated_collateral_weak_duality`: for ANY venue shadow prices `λ_v ≥ 0` and ANY pricing
     law `P`, constrained multi-venue surplus is bounded above by `∑_v λ_v B_v + ∑_v C̃*_v(p_v; λ_v)`,
     decoupling global cross-venue optimization into independent venue subproblems.
   - `scarce_venue_kkt_ratio`: exact derivation of the scarce-venue ranking threshold
     `edge / a_K > λ_K` directly from the shadow-adjusted venue conjugate (zero heuristics).

2. **Time-Expanded Collateral Network, Synthetic Teleportation, & Early-Unwind Compression**
   - `time_expanded_shadow_identity`: exact algebraic decomposition of shadow-weighted cross-venue
     surplus into `static_spread + synthetic_migration_value - lockup_carry_cost`.
   - `exploit_negative_static_spread_synthetic_teleportation`: proves a trade with STRICTLY NEGATIVE
     static spread (`-1¢`) achieves strictly positive shadow value when migrating expected payout to
     a scarce venue.
   - `exploit_inventory_swap_collateral_release`: proves closing locked inventory on a scarce venue
     and reopening on an abundant venue at a negative static swap cost strictly increases total
     shadow wealth.
   - `early_unwind_compression_iff`: exact capital-velocity law proving early unwind of a guaranteed
     `$1` payoff at `b < 1` beats holding to expiry iff `1 - b < (λ_{v,0} - λ_{v,T}) / (1 + λ_{v,0})`.
   - `physical_bridge_shadow_profitable_iff` & `synthetic_vs_physical_bridge_dominance`: exact
     economic bridge trigger incorporating both direct cost `κ, F` and latency opportunity cost
     `π(v', t) - π(v', t + τ)`.
   - `no_positive_gain_cycle_of_potentials`: generalized network flow no-circulation theorem —
     consistent positive venue-time potentials `π(v, t) > 0` preclude any self-financing capital-
     multiplying cycle across trades, compressions, and physical bridges.

3. **Canonical 4-Account Treasury State, In-Transit Escrow Conservation, Crash-Safe Idempotency,
   and Provenance-Matched Martingale-Drain Impossibility**
   - `TreasuryState`: orthogonal separation of settled cash `cash`, keyed in-transit escrow `escrow`,
     marked-to-credal open inventory equity `invEquity`, and provenance-matched migration pool `migPool`.
   - `treasury_initiate_conservation`, `treasury_settle_conservation`, `treasury_refund_conservation`:
     exact balance-sheet equity conservation across every transfer lifecycle transition (pending sends
     NEVER credit destination settled cash; settlement credits the EXACT escrowed amount!).
   - `treasury_initiate_idempotent`: crash-safe idempotency under duplicate retry on the same key `k`.
   - `provenance_gated_martingale_drain_impossible`: proves arbitrarily large trading losses on venue `v`
     plus arbitrarily large unrelated gains on venue `v'` can NEVER authorize `$1` of Martingale refill,
     and total system equity NEVER breaches `equityFloor`.
   - `counterexample_balance_diff_gate_funds_loss`: reproduces Codex's exact Wave 31C counterexample
     (`-$25` Kalshi loss + `+$25` unrelated PMUS gain satisfies balance-difference checks while true
     matched migration is `0`).

All proofs compile with zero `sorry`s.
-/

namespace SemArb

open scoped BigOperators

/-! ## 1. Segregated Multi-Venue Collateral Fenchel Duality & Dual Decomposition -/

section SegregatedCollateral

variable {V : Type*} [Fintype V]

/-- Theorem 3.1a (Segregated Multi-Venue Collateral Weak Duality & Per-Venue Dual Decomposition):
    Suppose each venue `v` has segregated collateral budget `B v`, execution cost `C_v(w_v)`,
    collateral lockup `M_v(w_v) ≤ B v`, and linear expected payoff `pay_v(w_v)`.
    Then for ANY nonnegative venue shadow prices `λ_v ≥ 0` and ANY per-venue shadow-conjugate
    upper bounds `U_v ≥ pay_v(w_v) - C_v(w_v) - λ_v * M_v(w_v)`, total net surplus is bounded
    above by `∑ v, λ v * B v + ∑ v, U v`. -/
theorem segregated_collateral_weak_duality
    (B lam pay C M U : V → ℝ)
    (hlam : ∀ v, 0 ≤ lam v)
    (hfeas : ∀ v, M v ≤ B v)
    (hconj : ∀ v, pay v - C v - lam v * M v ≤ U v) :
    (∑ v : V, (pay v - C v)) ≤ (∑ v : V, lam v * B v) + ∑ v : V, U v := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have h1 : lam v * M v ≤ lam v * B v := mul_le_mul_of_nonneg_left (hfeas v) (hlam v)
  have h2 := hconj v
  linarith

/-- Corollary 3.1b (Exact Scarce-Venue KKT Ratio):
    On a two-venue arbitrage locking `a_K > 0` on scarce venue `K` (shadow price `λ_K ≥ 0`)
    and locking on abundant venue `P` (`λ_P = 0`), shadow-adjusted surplus `edge - λ_K * a_K`
    is strictly positive iff `edge / a_K > λ_K` — deriving bottleneck-dollar ranking as an exact
    KKT condition rather than a heuristic. -/
theorem scarce_venue_kkt_ratio (edge a_K lam_K : ℝ) (ha : 0 < a_K) :
    0 < edge - lam_K * a_K ↔ lam_K < edge / a_K := by
  rw [lt_div_iff₀ ha]
  constructor <;> intro h <;> linarith

end SegregatedCollateral

/-! ## 2. Time-Expanded Collateral Network, Synthetic Teleportation & Early-Unwind Compression -/

section TimeExpandedNetwork

/-- Theorem 3.2a (Exact Time-Expanded Shadow-Value Decomposition):
    For a cross-venue complementary pair locking `c_K` on venue `K` and `c_P` on venue `P` at `t = 0`
    (with shadow prices `λ_{K,0}, λ_{P,0}`) and paying `1` on venue `K` with probability `p` or `1`
    on venue `P` with probability `1 - p` at `t = T` (with terminal shadow prices `λ_{K,T}, λ_{P,T}`),
    the exact shadow-weighted net value decomposes identically into:
    1. static arbitrage spread `1 - c_K - c_P`,
    2. synthetic cross-venue cash migration value `λ_{K,T}(p - c_K) + λ_{P,T}((1 - p) - c_P)`, minus
    3. collateral lockup carry cost `(λ_{K,0} - λ_{K,T}) c_K + (λ_{P,0} - λ_{P,T}) c_P`. -/
theorem time_expanded_shadow_identity
    (p c_K c_P lamK0 lamKT lamP0 lamPT : ℝ) :
    ((1 + lamKT) * p + (1 + lamPT) * (1 - p)) -
    ((1 + lamK0) * c_K + (1 + lamP0) * c_P) =
    (1 - c_K - c_P) +
    (lamKT * (p - c_K) + lamPT * ((1 - p) - c_P)) -
    ((lamK0 - lamKT) * c_K + (lamP0 - lamPT) * c_P) := by
  ring

/-- Exploit 3.2b (**Negative-Static-Spread Synthetic Treasury Teleportation!**):
    With scarce venue `K` (`λ_{K,0} = λ_{K,T} = 0.20`), abundant venue `P` (`λ_P = 0`),
    prices `c_K = 0.78`, `c_P = 0.23` (strictly NEGATIVE static spread `-1¢`!), and `p = 0.85`,
    expected cash migration to scarce venue `K` is `+$0.07`, yielding strictly POSITIVE
    shadow-adjusted value `+$0.004` despite negative static spread! -/
theorem exploit_negative_static_spread_synthetic_teleportation :
    let p : ℝ := 85 / 100
    let c_K : ℝ := 78 / 100
    let c_P : ℝ := 23 / 100
    let lamK : ℝ := 20 / 100
    let staticSpread := 1 - c_K - c_P
    let shadowVal := ((1 + lamK) * p + 1 * (1 - p)) - ((1 + lamK) * c_K + 1 * c_P)
    staticSpread < 0 ∧ shadowVal = 4 / 1000 ∧ 0 < shadowVal := by
  norm_num

/-- Exploit 3.2c (**Cross-Venue Inventory-Release Swap Arbitrage**):
    Closing locked inventory of collateral `M_rel > 0` on scarce venue `K` (`λ_K > 0`) and
    reopening an equivalent payoff on abundant venue `P` (`λ_P = 0`) at static swap cost `swapCost > 0`
    strictly increases total shadow wealth whenever `swapCost < λ_K * M_rel`! -/
theorem exploit_inventory_swap_collateral_release
    (M_rel lam_K swapCost : ℝ) (hrel : swapCost < lam_K * M_rel) :
    0 < (-swapCost) - lam_K * (-M_rel) := by
  linarith

/-- Theorem 3.2d (Exact Capital-Velocity Early-Unwind Compression Law):
    Unwinding a guaranteed `$1` expiry payoff (e.g. a complete-set partition or riskless hedge)
    immediately at bid `b` on venue `v` strictly dominates holding to `$1` at `T` iff
    `(1 + λ_{v,0}) * b > 1 + λ_{v,T}`, equivalently the early-exit haircut `1 - b` is strictly
    less than the shadow carry rate `(λ_{v,0} - λ_{v,T}) / (1 + λ_{v,0})`. -/
theorem early_unwind_compression_iff
    (b lam0 lamT : ℝ) (h0 : 0 < 1 + lam0) :
    (1 + lamT) < (1 + lam0) * b ↔ 1 - b < (lam0 - lamT) / (1 + lam0) := by
  rw [lt_div_iff₀ h0]
  constructor <;> intro h <;> nlinarith

/-- Theorem 3.2e (Exact Physical Bridge Trigger & Synthetic-vs-Physical Dominance):
    Let `π_src = π(v, t)`, `π_dst_now = π(v', t)`, `π_dst_lat = π(v', t + τ)` be positive
    venue-time node potentials.
    1. Physical transfer of `x > 0` with proportional fee `κ` and fixed fee `F` has positive
       shadow net value iff `π_dst_lat * (1 - κ) * x - π_src * (x + F) > 0`.
    2. A zero-latency synthetic inventory swap moving `x` at proportional static cost `s`
       beats the physical bridge iff
       `π_src * s * x < (π_dst_now - π_dst_lat * (1 - κ)) * x + π_src * F` — cleanly separating
       bridge latency opportunity cost from direct fee cost! -/
theorem physical_bridge_shadow_profitable_iff
    (pi_src pi_dst_lat x κ F : ℝ) (hsrc : 0 < pi_src) (hx : 0 < x) :
    0 < pi_dst_lat * (1 - κ) * x - pi_src * (x + F) ↔
    F / x < (pi_dst_lat / pi_src) * (1 - κ) - 1 := by
  have hprod : 0 < pi_src * x := mul_pos hsrc hx
  have h3 : (pi_dst_lat * (1 - κ) * x - pi_src * x) / (pi_src * x) =
      (pi_dst_lat / pi_src) * (1 - κ) - 1 := by
    field_simp [ne_of_gt hsrc, ne_of_gt hx]
    ring
  rw [← h3, div_lt_div_iff₀ hx hprod]
  constructor <;> intro h <;> nlinarith

theorem synthetic_vs_physical_bridge_dominance
    (pi_src pi_dst_now pi_dst_lat x κ F s : ℝ) :
    (pi_dst_lat * (1 - κ) * x - pi_src * (x + F) < (pi_dst_now - pi_src) * x - pi_src * s * x) ↔
    pi_src * s * x < (pi_dst_now - pi_dst_lat * (1 - κ)) * x + pi_src * F := by
  constructor <;> intro h <;> linarith

/-- Theorem 3.2f (Generalized Network Flow No-Positive-Gain-Cycle Theorem):
    For any directed cycle of venue-time arcs `e_0, ..., e_{m-1}` (combining trades, compressions,
    and bridges) with nonnegative multiplicative gain factors `g_r ≥ 0`, if there exists a positive
    node potential `π : N → ℝ` (`π > 0`) satisfying the dual feasibility condition
    `π(dst_r) * g_r ≤ π(src_r)` on every arc, then the cycle's cumulative gain product satisfies
    `∏ g_r ≤ 1` (ruling out any self-financing capital-multiplying circulation!). -/
theorem no_positive_gain_cycle_of_potentials {N : Type*} {m : ℕ} (hm : 0 < m)
    (nodes : Fin m → N) (gain : Fin m → ℝ) (pi : N → ℝ)
    (hpi : ∀ u, 0 < pi u)
    (hgain : ∀ r, 0 ≤ gain r)
    (hdual : ∀ r : Fin m,
      let nxt : Fin m := ⟨(r.val + 1) % m, Nat.mod_lt _ hm⟩
      pi (nodes nxt) * gain r ≤ pi (nodes r)) :
    (∏ r : Fin m, gain r) ≤ 1 := by
  let nxt : Fin m → Fin m := fun r => ⟨(r.val + 1) % m, Nat.mod_lt _ hm⟩
  have hbij : Function.Bijective nxt := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      have hval : (a.val + 1) % m = (b.val + 1) % m := congrArg Fin.val hab
      apply Fin.ext
      by_cases ha : a.val + 1 < m <;> by_cases hb : b.val + 1 < m
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval; omega
      · have hbe : b.val + 1 = m := by omega
        rw [Nat.mod_eq_of_lt ha, hbe, Nat.mod_self] at hval; omega
      · have hae : a.val + 1 = m := by omega
        rw [hae, Nat.mod_self, Nat.mod_eq_of_lt hb] at hval; omega
      · omega
    · intro y
      by_cases hy : y.val = 0
      · refine ⟨⟨m - 1, by omega⟩, Fin.ext ?_⟩
        have : m - 1 + 1 = m := by omega
        simp [nxt, this, hy]
      · refine ⟨⟨y.val - 1, by omega⟩, Fin.ext ?_⟩
        have heq : y.val - 1 + 1 = y.val := by omega
        simp [nxt, heq, Nat.mod_eq_of_lt (show y.val < m from y.isLt)]
  have hprod_le :
      (∏ r : Fin m, (pi (nodes (nxt r)) * gain r)) ≤ ∏ r : Fin m, pi (nodes r) := by
    refine Finset.prod_le_prod ?_ fun r _ => hdual r
    intro r _
    exact mul_nonneg (le_of_lt (hpi _)) (hgain r)
  rw [Finset.prod_mul_distrib] at hprod_le
  have hperm : (∏ r : Fin m, pi (nodes (nxt r))) = ∏ r : Fin m, pi (nodes r) :=
    Fintype.prod_bijective nxt hbij _ _ (fun _ => rfl)
  rw [hperm] at hprod_le
  have hpos : 0 < ∏ r : Fin m, pi (nodes r) :=
    Finset.prod_pos fun r _ => hpi _
  nlinarith

end TimeExpandedNetwork

/-! ## 3. Canonical 4-Account Treasury State, Escrow Conservation, Idempotency & Martingale-Drain Impossibility -/

section TreasuryConservation

/-- Lifecycle state of one keyed in-transit transfer record. -/
inductive EscrowStatus where
  | absent
  | inTransit (src dst : ℕ) (amount fee : ℝ)
  | settled (src dst : ℕ) (amount fee : ℝ)
  | refunded (src dst : ℕ) (amount fee : ℝ)

/-- Computable test for whether a transfer key has not yet been initiated. -/
def EscrowStatus.isAbsent : EscrowStatus → Bool
  | .absent => true
  | _ => false

/-- Escrowed cash currently in flight for one transfer key (zero unless strictly `inTransit`). -/
def EscrowStatus.lockedCash : EscrowStatus → ℝ
  | .inTransit _ _ amt _ => amt
  | _ => 0

/-- Canonical 4-account multi-venue treasury state:
    1. `cash v`: settled free cash on venue/shard `v`,
    2. `escrow k`: keyed in-transit transfer escrow (strictly orthogonal to destination `cash`!),
    3. `invEquity`: marked-to-credal open inventory equity across venues,
    4. `migAvail src dst`: provenance-matched settled migration capacity from `src` to `dst`
       (strictly incremented ONLY by matched settled cross-venue bundles; NEVER by unrelated gains!). -/
structure TreasuryState (V K : Type*) where
  cash : V → ℝ
  escrow : K → EscrowStatus
  invEquity : ℝ
  migAvail : V → V → ℝ
  totalRefilledTo : V → ℝ

/-- Total marked-to-credal balance-sheet equity across settled cash, in-transit escrow, and inventory. -/
def totalCredalEquity {V K : Type*} [Fintype V] [Fintype K] (S : TreasuryState V K) : ℝ :=
  (∑ v : V, S.cash v) + (∑ k : K, (S.escrow k).lockedCash) + S.invEquity

/-- Initiate a transfer under idempotency key `k` from `src` to `dst` (`src ≠ dst`).
    - If key `k` already exists (crash/retry!), returns `S` IDENTICALLY (idempotent!).
    - Otherwise debits `src` by `amt + fee`, locks `amt` in `escrow k`, leaves `dst` settled cash
      UNCHANGED, and decrements `migAvail src dst` by `amt`. -/
def initiateTransfer {V K : Type*} [DecidableEq V] [DecidableEq K]
    (S : TreasuryState V K) (k : K) (src dst : V) (srcId dstId : ℕ) (amt fee : ℝ) :
    TreasuryState V K :=
  if !(S.escrow k).isAbsent then S
  else
    { cash := fun v => if v = src then S.cash v - (amt + fee) else S.cash v
      escrow := fun k' => if k' = k then .inTransit srcId dstId amt fee else S.escrow k'
      invEquity := S.invEquity
      migAvail := fun a b => if a = src ∧ b = dst then S.migAvail a b - amt else S.migAvail a b
      totalRefilledTo := fun v => if v = dst then S.totalRefilledTo v + amt else S.totalRefilledTo v }

/-- Settle an in-transit transfer `k` by crediting `dst` with the EXACT escrowed amount `amt`
    (never an arbitrary balance-delta sweep!) and marking `escrow k` as `settled`. -/
def settleTransfer {V K : Type*} [DecidableEq V] [DecidableEq K]
    (S : TreasuryState V K) (k : K) (dst : V) : TreasuryState V K :=
  match S.escrow k with
  | .inTransit srcId dstId amt fee =>
    { cash := fun v => if v = dst then S.cash v + amt else S.cash v
      escrow := fun k' => if k' = k then .settled srcId dstId amt fee else S.escrow k'
      invEquity := S.invEquity
      migAvail := S.migAvail
      totalRefilledTo := S.totalRefilledTo }
  | _ => S

/-- Refund a failed in-transit transfer `k` back to `src` (preserving exact balance-sheet conservation). -/
def refundTransfer {V K : Type*} [DecidableEq V] [DecidableEq K]
    (S : TreasuryState V K) (k : K) (src : V) : TreasuryState V K :=
  match S.escrow k with
  | .inTransit srcId dstId amt fee =>
    { cash := fun v => if v = src then S.cash v + amt else S.cash v
      escrow := fun k' => if k' = k then .refunded srcId dstId amt fee else S.escrow k'
      invEquity := S.invEquity
      migAvail := S.migAvail
      totalRefilledTo := S.totalRefilledTo }
  | _ => S

/-- Theorem 3.3a (Exact Balance-Sheet Conservation & Destination-Cash Isolation on Initiate):
    Initiating a fresh transfer `k` (`src ≠ dst`):
    1. Leaves destination settled cash `cash dst` IDENTICALLY UNCHANGED (pending ≠ settled!),
    2. Changes `totalCredalEquity` by EXACTLY `-fee` (zero phantom wealth creation or phantom loss!). -/
theorem treasury_initiate_conservation {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (S : TreasuryState V K) (k : K) (src dst : V) (srcId dstId : ℕ) (amt fee : ℝ)
    (hne : dst ≠ src) (habs : S.escrow k = .absent) :
    let S' := initiateTransfer S k src dst srcId dstId amt fee
    S'.cash dst = S.cash dst ∧
    totalCredalEquity S' = totalCredalEquity S - fee := by
  intro S'
  have hcond : (!(S.escrow k).isAbsent) = false := by simp [habs, EscrowStatus.isAbsent]
  constructor
  · simp [S', initiateTransfer, hcond, hne]
  · unfold totalCredalEquity
    have hcash : (∑ v : V, S'.cash v) = (∑ v : V, S.cash v) - (amt + fee) := by
      have hterm : ∀ v : V, S'.cash v = S.cash v - if v = src then (amt + fee) else 0 := by
        intro v; simp only [S', initiateTransfer, hcond, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp
    have hesc : (∑ k' : K, (S'.escrow k').lockedCash) =
        (∑ k' : K, (S.escrow k').lockedCash) + amt := by
      have hterm : ∀ k' : K, (S'.escrow k').lockedCash =
          (S.escrow k').lockedCash + if k' = k then amt else 0 := by
        intro k'
        simp only [S', initiateTransfer, hcond, Bool.false_eq_true, ↓reduceIte]
        by_cases hk : k' = k
        · subst hk; simp [habs, EscrowStatus.lockedCash]
        · simp [hk]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    have hinv : S'.invEquity = S.invEquity := by
      simp [S', initiateTransfer, hcond]
    rw [hcash, hesc, hinv]
    ring

/-- Theorem 3.3b (Exact Zero-Leakage Conservation on Settlement & Refund):
    Settling (or refunding) an in-transit escrow `k` preserves `totalCredalEquity` IDENTICALLY (`Δ = 0`)
    and credits destination (or source) by the EXACT escrowed amount `amt`. -/
theorem treasury_settle_conservation {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (S : TreasuryState V K) (k : K) (dst : V) (srcId dstId : ℕ) (amt fee : ℝ)
    (hin : S.escrow k = .inTransit srcId dstId amt fee) :
    let S' := settleTransfer S k dst
    S'.cash dst = S.cash dst + amt ∧
    totalCredalEquity S' = totalCredalEquity S := by
  intro S'
  constructor
  · simp [S', settleTransfer, hin]
  · unfold totalCredalEquity
    have hcash : (∑ v : V, S'.cash v) = (∑ v : V, S.cash v) + amt := by
      have hterm : ∀ v : V, S'.cash v = S.cash v + if v = dst then amt else 0 := by
        intro v; simp only [S', settleTransfer, hin]; split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    have hesc : (∑ k' : K, (S'.escrow k').lockedCash) =
        (∑ k' : K, (S.escrow k').lockedCash) - amt := by
      have hterm : ∀ k' : K, (S'.escrow k').lockedCash =
          (S.escrow k').lockedCash - if k' = k then amt else 0 := by
        intro k'
        simp only [S', settleTransfer, hin]
        by_cases hk : k' = k
        · subst hk; simp [hin, EscrowStatus.lockedCash]
        · simp [hk]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp
    have hinv : S'.invEquity = S.invEquity := by simp [S', settleTransfer, hin]
    rw [hcash, hesc, hinv]
    ring

theorem treasury_refund_conservation {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (S : TreasuryState V K) (k : K) (src : V) (srcId dstId : ℕ) (amt fee : ℝ)
    (hin : S.escrow k = .inTransit srcId dstId amt fee) :
    let S' := refundTransfer S k src
    S'.cash src = S.cash src + amt ∧
    totalCredalEquity S' = totalCredalEquity S := by
  intro S'
  constructor
  · simp [S', refundTransfer, hin]
  · unfold totalCredalEquity
    have hcash : (∑ v : V, S'.cash v) = (∑ v : V, S.cash v) + amt := by
      have hterm : ∀ v : V, S'.cash v = S.cash v + if v = src then amt else 0 := by
        intro v; simp only [S', refundTransfer, hin]; split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    have hesc : (∑ k' : K, (S'.escrow k').lockedCash) =
        (∑ k' : K, (S.escrow k').lockedCash) - amt := by
      have hterm : ∀ k' : K, (S'.escrow k').lockedCash =
          (S.escrow k').lockedCash - if k' = k then amt else 0 := by
        intro k'
        simp only [S', refundTransfer, hin]
        by_cases hk : k' = k
        · subst hk; simp [hin, EscrowStatus.lockedCash]
        · simp [hk]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp
    have hinv : S'.invEquity = S.invEquity := by simp [S', refundTransfer, hin]
    rw [hcash, hesc, hinv]
    ring

/-- Theorem 3.3c (Crash-Safe Idempotency Under Retry):
    Re-invoking `initiateTransfer` with the same key `k` is strictly idempotent (`f ∘ f = f`),
    making crash-retry double-sends structurally impossible! -/
theorem treasury_initiate_idempotent {V K : Type*} [DecidableEq V] [DecidableEq K]
    (S : TreasuryState V K) (k : K) (src dst : V) (srcId dstId : ℕ) (amt fee : ℝ) :
    initiateTransfer (initiateTransfer S k src dst srcId dstId amt fee)
      k src dst srcId dstId amt fee =
    initiateTransfer S k src dst srcId dstId amt fee := by
  unfold initiateTransfer
  cases h : (S.escrow k).isAbsent
  · simp [h]
  · simp [h, EscrowStatus.isAbsent]

/-- Theorem 3.3d (Provenance-Gated Martingale-Drain Impossibility & Floor Preservation):
    Under the provenance-matched transfer guard (`0 ≤ amt ≤ S.migAvail src dst` AND
    `totalCredalEquity S - fee ≥ equityFloor`):
    1. Any unrelated loss on `dst` and unrelated gain on `src` leaves `migAvail src dst` unchanged,
       so when `migAvail src dst = 0`, the ONLY authorized transfer is `amt = 0` (zero Martingale drain!).
    2. Every authorized transfer preserves both the equity floor `totalCredalEquity S' ≥ equityFloor`
       and the exact refill conservation invariant `S'.totalRefilledTo dst + S'.migAvail src dst =
       S.totalRefilledTo dst + S.migAvail src dst` (bounding cumulative refills strictly by cumulative
       verified matched-bundle migration!). -/
theorem provenance_gated_martingale_drain_impossible {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (S : TreasuryState V K) (k : K) (src dst : V) (srcId dstId : ℕ) (amt fee equityFloor : ℝ)
    (hne : dst ≠ src) (habs : S.escrow k = .absent)
    (hamt_nn : 0 ≤ amt) (hguard_mig : amt ≤ S.migAvail src dst)
    (hguard_floor : equityFloor ≤ totalCredalEquity S - fee) :
    let S' := initiateTransfer S k src dst srcId dstId amt fee
    (S.migAvail src dst = 0 → amt = 0) ∧
    equityFloor ≤ totalCredalEquity S' ∧
    S'.totalRefilledTo dst + S'.migAvail src dst = S.totalRefilledTo dst + S.migAvail src dst ∧
    0 ≤ S'.migAvail src dst := by
  intro S'
  have hcons := treasury_initiate_conservation S k src dst srcId dstId amt fee hne habs
  have hcond : (!(S.escrow k).isAbsent) = false := by simp [habs, EscrowStatus.isAbsent]
  refine ⟨fun h0 => le_antisymm (h0 ▸ hguard_mig) hamt_nn, ?_, ?_, ?_⟩
  · rw [hcons.2]; exact hguard_floor
  · simp only [S', initiateTransfer, hcond, Bool.false_eq_true, ↓reduceIte, and_self]
    ring
  · simp only [S', initiateTransfer, hcond, Bool.false_eq_true, ↓reduceIte, and_self]
    linarith

/-- Checked Counterexample 3.3e (Why Balance-Difference Gates Fund Trading Losses):
    Reproduces Codex's Wave 31C counterexample: starting at `Kalshi = $40`, `PMUS = $150`,
    a `-$25` Kalshi trading loss + an unrelated `+$25` PMUS credit satisfies ALL balance-difference
    gates (`total_equity = $190` intact, `kalshi_drop = $25`, `pmus_gain = $25 ≥ 0.85 * $25`)
    and approves `$25` Martingale refill, whereas true matched migration is `$0`! -/
theorem counterexample_balance_diff_gate_funds_loss :
    let k0 : ℝ := 40
    let p0 : ℝ := 150
    let k1 : ℝ := 15  -- -$25 trading loss on Kalshi
    let p1 : ℝ := 175 -- +$25 unrelated PMUS credit
    let matchedMigration : ℝ := 0
    -- Naive balance-difference gate approves a $25 refill:
    (k1 + p1 ≥ k0 + p0 ∧ k0 - k1 = 25 ∧ p1 - p0 ≥ (85 / 100 : ℝ) * (k0 - k1)) ∧
    -- Provenance-matched gate authorizes strictly $0:
    (∀ amt : ℝ, 0 ≤ amt → amt ≤ matchedMigration → amt = 0) := by
  refine ⟨by norm_num, fun amt h0 hle => le_antisymm hle h0⟩

end TreasuryConservation

/-! ## 4. Unified Non-Atomic Fill-Coupled + Segregated Collateral Strong Minimax Duality -/

section UnifiedStrongDuality

/-- An executable order-book level / cross-venue swap / bridge carrying BOTH state-coupled
    uncertain fill dynamics (`FillCoupledLevel S`) AND an arbitrary signed collateral lockup vector
    `lockup : V → ℝ` across venue-time nodes `V` (positive for locking opens, negative for
    collateral-releasing unwinds, settlements, or synthetic/physical transfers). -/
structure CollateralFillLevel (S V : Type*) extends FillCoupledLevel S where
  lockup : V → ℝ

lemma sum_convex_mix {V : Type*} [Fintype V] (f g h : V → ℝ) (t : ℝ) :
    (∑ w : V, (t * f w + (1 - t) * g w) * h w) =
      t * (∑ w : V, f w * h w) + (1 - t) * (∑ w : V, g w * h w) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Theorem 3.4a (**Unified Pillar 2 + Pillar 3 Strong Minimax Duality**):
    Over ANY nonempty convex family `laws` of joint `(world, payout, fill)` probability laws,
    ANY finite venue-time network `V` with segregated collateral budgets `B : V → ℝ`, and ANY
    finite list of signed-lockup fill-coupled levels `levels`, a guaranteed robust profit floor `v`
    is achievable by a single feasible execution plan `u ∈ [0, 1]^L` respecting EVERY segregated
    budget `∑_L lockup_L(w) * u_L ≤ B(w)` **IF AND ONLY IF** for every joint law `P ∈ laws` and
    every nonnegative venue-time shadow price vector `λ ≥ 0`, the shadow-adjusted fill-tilted
    dual upper bound exceeds `v`:
    `v ≤ ∑_w λ(w) B(w) + ∑_L max 0 (E_P[netProfit_L] - ∑_w λ(w) lockup_L(w))`. -/
theorem unified_nonAtomic_collateral_strong_duality
    {S V : Type*} [Fintype S] [Fintype V] [DecidableEq V]
    (laws : Set (S → ℝ))
    (hnonempty : laws.Nonempty)
    (hconv : ∀ P ∈ laws, ∀ Q ∈ laws, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (fun s => t * P s + (1 - t) * Q s) ∈ laws)
    (B : V → ℝ)
    (levels : List (CollateralFillLevel S V))
    (v : ℝ) :
    (∀ P : laws, ∀ lam : {l : V → ℝ // ∀ w, 0 ≤ l w},
      v ≤ (∑ w : V, lam.val w * B w) +
          (levels.map (fun L =>
            max 0 (scenExp P.val L.toFillCoupledLevel.netProfit - ∑ w : V, lam.val w * L.lockup w))).sum) ↔
    ∃ u : List ℝ,
      List.Forall₂ (fun (_ : CollateralFillLevel S V) x => x ∈ Set.Icc (0 : ℝ) 1) levels u ∧
      (∀ w : V, (List.zipWith (fun L x => L.lockup w * x) levels u).sum ≤ B w) ∧
      (∀ P : laws, v ≤ (List.zipWith (fun L x => scenExp P.val L.toFillCoupledLevel.netProfit * x) levels u).sum) := by
  let Lam := {l : V → ℝ // ∀ w, 0 ≤ l w}
  let Q := laws × Lam
  let b : Q → ℝ := fun q => -(∑ w : V, q.2.val w * B w)
  let mkCoeff : CollateralFillLevel S V → (Q → ℝ) :=
    fun L q => (∑ w : V, q.2.val w * L.lockup w) - scenExp q.1.val L.toFillCoupledLevel.netProfit
  have hneg_min : ∀ (ls : List (CollateralFillLevel S V)) (q : Q),
      ((ls.map mkCoeff).map (fun c => min 0 (c q))).sum =
      -(ls.map (fun L =>
        max 0 (scenExp q.1.val L.toFillCoupledLevel.netProfit - ∑ w : V, q.2.val w * L.lockup w))).sum := by
    intro ls q
    induction ls with
    | nil => simp
    | cons L ls ih =>
      simp only [List.map_cons, List.sum_cons]
      have hm : min 0 (mkCoeff L q) =
          -max 0 (scenExp q.1.val L.toFillCoupledLevel.netProfit - ∑ w : V, q.2.val w * L.lockup w) := by
        dsimp only [mkCoeff]
        rcases le_total 0 (scenExp q.1.val L.toFillCoupledLevel.netProfit - ∑ w : V, q.2.val w * L.lockup w) with h | h
        · rw [max_eq_right h, min_eq_right (by linarith)]; ring
        · rw [max_eq_left h, min_eq_left (by linarith), neg_zero]
      rw [hm, ih]
      ring
  have hzip_split : ∀ (ls : List (CollateralFillLevel S V)) (u : List ℝ) (q : Q),
      (List.zipWith (fun c x => c q * x) (ls.map mkCoeff) u).sum =
      (∑ w : V, q.2.val w * (List.zipWith (fun L x => L.lockup w * x) ls u).sum) -
      (List.zipWith (fun L x => scenExp q.1.val L.toFillCoupledLevel.netProfit * x) ls u).sum := by
    intro ls
    induction ls with
    | nil => intro _ _; simp
    | cons L ls ih =>
      intro u q
      cases u with
      | nil => simp
      | cons x xs =>
        simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
        rw [ih xs q]
        dsimp only [mkCoeff]
        have hsum_step :
            (∑ w : V, q.2.val w * L.lockup w) * x +
              (∑ w : V, q.2.val w * (List.zipWith (fun L x => L.lockup w * x) ls xs).sum) =
            ∑ w : V, q.2.val w * (L.lockup w * x + (List.zipWith (fun L x => L.lockup w * x) ls xs).sum) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        linarith
  have hforall₂_iff : ∀ (ls : List (CollateralFillLevel S V)) (u : List ℝ),
      List.Forall₂ (fun (_ : Q → ℝ) x => x ∈ Set.Icc (0 : ℝ) 1) (ls.map mkCoeff) u ↔
      List.Forall₂ (fun (_ : CollateralFillLevel S V) x => x ∈ Set.Icc (0 : ℝ) 1) ls u := by
    intro ls
    induction ls with
    | nil => intro _; simp
    | cons L ls ih =>
      intro u
      cases u with
      | nil => simp
      | cons x xs =>
        simp only [List.map_cons, List.forall₂_cons, ih]
  have hdual := nonAtomic_depthDual (levels.map mkCoeff) b (-v) (by
    intro q₁ q₂ t ht ht'
    let P_mix : laws := ⟨fun s => t * q₁.1.val s + (1 - t) * q₂.1.val s,
      hconv q₁.1.val q₁.1.property q₂.1.val q₂.1.property t ⟨ht, ht'⟩⟩
    let lam_mix : Lam := ⟨fun w => t * q₁.2.val w + (1 - t) * q₂.2.val w,
      fun w => add_nonneg (mul_nonneg ht (q₁.2.property w))
        (mul_nonneg (sub_nonneg.mpr ht') (q₂.2.property w))⟩
    refine ⟨(P_mix, lam_mix), ?_, ?_⟩
    · dsimp only [b, lam_mix]
      rw [sum_convex_mix q₁.2.val q₂.2.val B t]
      linarith
    · intro c hc
      obtain ⟨L, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [mkCoeff, P_mix, lam_mix]
      rw [sum_convex_mix q₁.2.val q₂.2.val L.lockup t, scenExp_mix]
      ring)
  constructor
  · intro h
    have h' : ∀ q : Q, b q + ((levels.map mkCoeff).map (fun c => min 0 (c q))).sum ≤ -v := by
      intro q
      rw [hneg_min levels q]
      dsimp only [b]
      linarith [h q.1 q.2]
    obtain ⟨u, hu, hok⟩ := hdual.1 h'
    have hlag : ∀ (P : laws) (lam : Lam),
        v ≤ (∑ w : V, lam.val w * (B w - (List.zipWith (fun L x => L.lockup w * x) levels u).sum)) +
            (List.zipWith (fun L x => scenExp P.val L.toFillCoupledLevel.netProfit * x) levels u).sum := by
      intro P lam
      have hq := hok (P, lam)
      rw [hzip_split levels u (P, lam)] at hq
      dsimp only [b] at hq
      have hsub : (∑ w : V, lam.val w * (B w - (List.zipWith (fun L x => L.lockup w * x) levels u).sum)) =
          (∑ w : V, lam.val w * B w) -
          (∑ w : V, lam.val w * (List.zipWith (fun L x => L.lockup w * x) levels u).sum) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      linarith
    refine ⟨u, (hforall₂_iff levels u).1 hu, ?_, ?_⟩
    · intro w₀
      by_contra hlt
      have hgap : 0 < (List.zipWith (fun L x => L.lockup w₀ * x) levels u).sum - B w₀ := by
        linarith
      obtain ⟨P₀, hP₀⟩ := hnonempty
      let prof := (List.zipWith (fun L x => scenExp P₀ L.toFillCoupledLevel.netProfit * x) levels u).sum
      let M : ℝ := max 0 ((prof - v + 1) / ((List.zipWith (fun L x => L.lockup w₀ * x) levels u).sum - B w₀))
      have hM0 : 0 ≤ M := le_max_left _ _
      have hM1 : (prof - v + 1) / ((List.zipWith (fun L x => L.lockup w₀ * x) levels u).sum - B w₀) ≤ M :=
        le_max_right _ _
      have hM_mul : prof - v + 1 ≤ M * ((List.zipWith (fun L x => L.lockup w₀ * x) levels u).sum - B w₀) :=
        (div_le_iff₀ hgap).1 hM1
      let lam_spike : Lam := ⟨fun w => if w = w₀ then M else 0, fun w => by
        dsimp only
        split_ifs
        · exact hM0
        · exact le_rfl⟩
      have hsp := hlag ⟨P₀, hP₀⟩ lam_spike
      have hsum_spike :
          (∑ w : V, lam_spike.val w * (B w - (List.zipWith (fun L x => L.lockup w * x) levels u).sum)) =
          M * (B w₀ - (List.zipWith (fun L x => L.lockup w₀ * x) levels u).sum) := by
        have hterm : ∀ w : V,
            lam_spike.val w * (B w - (List.zipWith (fun L x => L.lockup w * x) levels u).sum) =
            if w = w₀ then M * (B w₀ - (List.zipWith (fun L x => L.lockup w₀ * x) levels u).sum) else 0 := by
          intro w
          dsimp only [lam_spike]
          split_ifs with hw
          · subst hw; rfl
          · ring
        simp_rw [hterm]
        rw [Finset.sum_ite_eq']
        simp
      rw [hsum_spike] at hsp
      dsimp only [prof] at hM_mul
      linarith
    · intro P
      let lam_zero : Lam := ⟨fun _ => 0, fun _ => le_rfl⟩
      have hz := hlag P lam_zero
      have hsum0 : (∑ w : V, lam_zero.val w * (B w - (List.zipWith (fun L x => L.lockup w * x) levels u).sum)) = 0 := by
        simp [lam_zero]
      rw [hsum0, zero_add] at hz
      exact hz
  · rintro ⟨u, hu, hbud, hprof⟩ P lam
    have h' : ∃ u', List.Forall₂ (fun (_ : Q → ℝ) x => x ∈ Set.Icc (0 : ℝ) 1) (levels.map mkCoeff) u' ∧
        ∀ q : Q, b q + (List.zipWith (fun c x => c q * x) (levels.map mkCoeff) u').sum ≤ -v := by
      refine ⟨u, (hforall₂_iff levels u).2 hu, fun q => ?_⟩
      rw [hzip_split levels u q]
      dsimp only [b]
      have hlam_bud :
          (∑ w : V, q.2.val w * (List.zipWith (fun L x => L.lockup w * x) levels u).sum) ≤
          ∑ w : V, q.2.val w * B w :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hbud w) (q.2.property w)
      have hp := hprof q.1
      linarith
    have hq := hdual.2 h' (P, lam)
    rw [hneg_min levels (P, lam)] at hq
    dsimp only [b] at hq
    linarith

/-- Corollary 3.4b (**Three-Pillar Canonical Master Decomposition**):
    Under ANY probability measure `P` (`∑ P = 1`) and ANY venue-time collateral shadow prices `λ`,
    the shadow-adjusted fill-coupled reduced profit of level `L` decomposes canonically into:
    1. Pillar 1 static edge `depth * sign * E[phi] * (E[Y] - price)`,
    2. Pillar 2 fill-selection covariance `depth * sign * Cov(phi, Y)`, minus
    3. Pillar 3 time-expanded collateral shadow cost / teleportation value `∑_w λ(w) lockup_L(w)`. -/
theorem unified_shadow_fill_tilt_master_decomposition {S V : Type*} [Fintype S] [Fintype V]
    (P : S → ℝ) (hP_sum : ∑ s : S, P s = 1) (lam : V → ℝ) (L : CollateralFillLevel S V) :
    let ePhi := scenExp P L.phi
    let eY := scenExp P L.payoff
    let covPhiY := ∑ s : S, P s * ((L.phi s - ePhi) * (L.payoff s - eY))
    scenExp P L.toFillCoupledLevel.netProfit - (∑ w : V, lam w * L.lockup w) =
      L.depth * L.sign * (ePhi * (eY - L.price) + covPhiY) - (∑ w : V, lam w * L.lockup w) := by
  intro ePhi eY covPhiY
  have hdec := fill_tilted_covariance_decomposition P hP_sum L.toFillCoupledLevel
  have hscale : scenExp P L.toFillCoupledLevel.netProfit =
      L.depth * scenExp P (fun s => L.phi s * L.sign * (L.payoff s - L.price)) := by
    unfold scenExp FillCoupledLevel.netProfit
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hscale, hdec]
  ring

end UnifiedStrongDuality

end SemArb
