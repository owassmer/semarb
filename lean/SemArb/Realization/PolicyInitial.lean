import SemArb.Realization.Numbers
import SemArb.Realization.LinearKernel
import SemArb.Realization.PolicyIdentityScans
import Mathlib.Data.Fintype.Card

/-!
# Initial policy capital and current native pools

The current native pool table is independent of the proposed policy. Admission preserves
its identities and units, and uses one positive capital scale for every pool. Native-balance
coordinates fix that scale to one. This is correspondence, not a solvency assertion: selected
native plans separately pass the funding and current-liquidity checkers.
-/

set_option autoImplicit false

namespace SemArb.Realization.PolicyInitial

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.PolicyCertificate

def poolAt (state : policy_certificate.PolicyState) (i : Nat) : policy_certificate.PolicyPool :=
  state.pools.val.getD i { pool_id := 0#u64, unit_id := 0#u64, opening_cash := .Zero, numeraire_rate := .Zero }

def stateAt (model : policy_certificate.PolicyModel) (i : Nat) : policy_certificate.PolicyState :=
  model.states.val.getD i { information_class := 0#u64, pools := alloc.vec.Vec.new _ }

def sourceAt (pools : Slice certificate.CertPoolBalance) (i : Nat) :
    certificate.CertPoolBalance :=
  pools.val.getD i { pool_id := 0#u64, cash := .Zero, existing_encumbrance := .Zero }

def unitAt (units : Slice Std.U64) (i : Nat) : Std.U64 := units.val.getD i 0#u64

/-- The first occurrence is specified independently as an index and its strict prefix. -/
def NativeIndex (pools : Slice certificate.CertPoolBalance) (id : Std.U64) (i : Nat) : Prop :=
  i < pools.val.length ∧ (sourceAt pools i).pool_id = id ∧
    ∀ j, j < i → (sourceAt pools j).pool_id ≠ id

def PoolAtScale (state : policy_certificate.PolicyState)
    (pools : Slice certificate.CertPoolBalance) (units : Slice Std.U64)
    (scale : ℚ) (i : Nat) : Prop :=
  0 ≤ absQ (poolAt state i).opening_cash ∧
  (∀ j, j < i → (poolAt state j).pool_id ≠ (poolAt state i).pool_id) ∧
  ∃ j, NativeIndex pools (poolAt state i).pool_id j ∧
    (poolAt state i).unit_id = unitAt units j ∧
    absQ (sourceAt pools j).cash = absQ (poolAt state i).opening_cash * scale

def PoolsAtScale (state : policy_certificate.PolicyState)
    (pools : Slice certificate.CertPoolBalance) (units : Slice Std.U64) (scale : ℚ) : Prop :=
  ∀ i, i < state.pools.val.length → PoolAtScale state pools units scale i

def CashScaleSpec (pool : Std.U64) (cash opening scale : ℚ) :
    certificate.Verdict Unit → Prop
  | .Established _ => 0 ≤ opening ∧ cash = opening * scale
  | .Refuted kind loc violation => 0 ≤ opening ∧ kind = .CashResidual ∧
      loc = .Pool pool ∧ QWF violation ∧ absQ violation = |cash - opening * scale| ∧
      0 < absQ violation
  | .Rejected reason => reason = .NegativeQuantity ∧ opening < 0

/-- The arithmetic comparison has a positive, exact-residual, or negative-opening outcome;
neither its equality nor a successful verdict is an assumption. -/
theorem check_cash_scale_spec (pool : Std.U64) (cash opening scale : num.Q)
    (hc : QWF cash) (ho : QWF opening) (hs : QWF scale)
    (hcap : 2 * (qLimbs cash + qLimbs opening + qLimbs scale) + 4 < Usize.max) :
    policy_initial.check_cash_scale pool cash opening scale ⦃ result =>
      CashScaleSpec pool (absQ cash) (absQ opening) (absQ scale) result ⦄ := by
  unfold policy_initial.check_cash_scale
  apply WP.spec_bind (q_is_negative_spec opening ho)
  intro negative hnegative
  by_cases hn : negative = true
  · rw [ite_eq_left hn, spec_ok]
    exact ⟨rfl, hnegative.mp hn⟩
  · rw [ite_eq_right hn]
    have hnonnegative : 0 ≤ absQ opening := le_of_not_gt (fun h => hn (hnegative.mpr h))
    apply WP.spec_bind (q_mul_spec opening scale ho hs (by omega))
    intro product ⟨hp, hpwf, hpl⟩
    apply WP.spec_bind (q_sub_spec cash product hc hpwf (by omega))
    intro discrepancy ⟨hd, hdwf, _⟩
    apply WP.spec_bind (q_is_zero_spec discrepancy hdwf)
    intro zero hzero
    by_cases hz : zero = true
    · rw [ite_eq_left hz, spec_ok]
      exact ⟨hnonnegative, sub_eq_zero.mp (by simpa [hd, hp] using hzero.mp hz)⟩
    · rw [ite_eq_right hz]
      apply WP.spec_bind (q_abs_spec discrepancy hdwf)
      intro violation ⟨hv, hvwf, _⟩
      rw [spec_ok]
      have hne : absQ discrepancy ≠ 0 := fun h => hz (hzero.mpr h)
      exact ⟨hnonnegative, rfl, rfl, hvwf, by simpa [hd, hp] using hv,
        by rw [hv]; exact abs_pos.mpr hne⟩

def PositiveScaleSpec (cash opening : ℚ) (limbs : Nat) : certificate.Verdict num.Q → Prop
  | .Established scale => QWF scale ∧ 0 < absQ scale ∧
      absQ scale = cash / opening ∧ qLimbs scale ≤ limbs
  | .Refuted _ _ _ => False
  | .Rejected reason => reason = .PolicyScalingUnestablished ∧ ¬ 0 < cash / opening

theorem positive_scale_spec (cash : num.Q) (opening : num.PosQ)
    (hc : QWF cash) (ho : PosQWF opening)
    (hcap : 2 * (qLimbs cash + posQLimbs opening) + 2 < Usize.max) :
    policy_initial.positive_scale cash opening ⦃ result =>
      PositiveScaleSpec (absQ cash) (absPosQ opening)
        (qLimbs cash + posQLimbs opening) result ⦄ := by
  unfold policy_initial.positive_scale
  apply WP.spec_bind (q_over_spec cash .Pos opening hc ho hcap)
  intro scale ⟨hv, hwf, hl⟩
  have hv' : absQ scale = absQ cash / absPosQ opening := by simpa [absSignQ] using hv
  apply WP.spec_bind (q_is_positive_spec scale hwf)
  intro positive hpositive
  by_cases hp : positive = true
  · rw [ite_eq_left hp, spec_ok]
    exact ⟨hwf, hpositive.mp hp, hv', hl⟩
  · rw [ite_eq_right hp, spec_ok]
    exact ⟨rfl, fun h => hp (hpositive.mpr (by simpa [hv'] using h))⟩

theorem native_index_unique (pools : Slice certificate.CertPoolBalance) (id : Std.U64)
    (i j : Nat) (hi : NativeIndex pools id i) (hj : NativeIndex pools id j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hj.2.2 i h hi.2.1)
  · exact h
  · exact False.elim (hi.2.2 j h hj.2.1)

theorem pool_at_scale_native (state : policy_certificate.PolicyState)
    (pools : Slice certificate.CertPoolBalance) (units : Slice Std.U64)
    (scale : ℚ) (i j : Nat) (hmatch : PoolAtScale state pools units scale i)
    (hindex : NativeIndex pools (poolAt state i).pool_id j) :
    (poolAt state i).unit_id = unitAt units j ∧
      absQ (sourceAt pools j).cash = absQ (poolAt state i).opening_cash * scale := by
  obtain ⟨k, hk, hu, hc⟩ := hmatch.2.2
  have heq := native_index_unique pools (poolAt state i).pool_id k j hk hindex
  simpa only [heq] using And.intro hu hc

theorem native_pool_spec (pools : Slice certificate.CertPoolBalance) (id : Std.U64)
    (hlen : pools.val.length < Usize.max) :
    policy_initial.native_pool pools id ⦃ result =>
      match result with
      | .Some i => NativeIndex pools id i.val
      | .None => ∀ i, i < pools.val.length → (sourceAt pools i).pool_id ≠ id ⦄ := by
  unfold policy_initial.native_pool policy_initial.native_pool_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => pools.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ pools.val.length ∧
      ∀ j, j < i.val → (sourceAt pools j).pool_id ≠ id)
  · intro i ⟨hile, hprior⟩
    unfold policy_initial.native_pool_loop.body
    by_cases hlt : i < Slice.len pools
    · rw [ite_eq_left hlt]
      have hi : i.val < pools.val.length := by simpa [Slice.len] using hlt
      have hsource : sourceAt pools i.val = pools.val[i.val]'hi := by
        unfold sourceAt; rw [List.getD_eq_getElem _ _ hi]
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec pools i (by simpa [Slice.length] using hi))]
      simp only [ok_bind]
      by_cases heq : (pools.val[i.val]'hi).pool_id = id
      · rw [ite_eq_left heq, spec_ok]
        exact ⟨hi, by simpa [hsource] using heq, hprior⟩
      · rw [ite_eq_right heq]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hn
        have hnv : next.val = i.val + 1 := by simpa using hn
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj
        by_cases hji : j < i.val
        · exact hprior j hji
        · have hji : j = i.val := by omega
          subst j
          simpa [hsource] using heq
    · rw [ite_eq_right hlt, spec_ok]
      have hi : i.val = pools.val.length := by
        have : ¬ i.val < pools.val.length := by simpa [Slice.len] using hlt
        omega
      simpa [hi] using hprior
  · simp

theorem repeated_pool_spec (state : policy_certificate.PolicyState) (pool : Std.Usize)
    (hp : pool.val < state.pools.val.length) (hlen : state.pools.val.length < Usize.max) :
    policy_initial.repeated_pool state pool ⦃ duplicate =>
      duplicate = true ↔ ∃ j, j < pool.val ∧
        (poolAt state j).pool_id = (poolAt state pool.val).pool_id ⦄ := by
  unfold policy_initial.repeated_pool policy_initial.repeated_pool_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => pool.val - i.val)
    (inv := fun i : Std.Usize => i.val ≤ pool.val ∧
      ∀ j, j < i.val → (poolAt state j).pool_id ≠ (poolAt state pool.val).pool_id)
  · intro i ⟨hile, hprior⟩
    unfold policy_initial.repeated_pool_loop.body
    by_cases hlt : i < pool
    · rw [ite_eq_left hlt]
      have hi : i.val < pool.val := hlt
      have hil : i.val < state.pools.val.length := by omega
      have hpool : poolAt state pool.val = state.pools.val[pool.val]'hp := by
        unfold poolAt; rw [List.getD_eq_getElem _ _ hp]
      have hcurrent : poolAt state i.val = state.pools.val[i.val]'hil := by
        unfold poolAt; rw [List.getD_eq_getElem _ _ hil]
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec state.pools i hil)]
      simp only [ok_bind]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec state.pools pool hp)]
      simp only [ok_bind]
      by_cases heq : (state.pools.val[i.val]'hil).pool_id = (state.pools.val[pool.val]'hp).pool_id
      · rw [ite_eq_left heq, spec_ok]
        exact ⟨fun _ => ⟨i.val, hi, by simpa [hcurrent, hpool] using heq⟩, fun _ => rfl⟩
      · rw [ite_eq_right heq]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hn
        have hnv : next.val = i.val + 1 := by simpa using hn
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj
        by_cases hji : j < i.val
        · exact hprior j hji
        · have hji : j = i.val := by omega
          subst j
          simpa [hcurrent, hpool] using heq
    · rw [ite_eq_right hlt, spec_ok]
      have hi : i.val = pool.val := by have : ¬ i.val < pool.val := hlt; omega
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨j, hj, heq⟩
      exact hprior j (by omega) heq
  · simp

def CashResidual (state : policy_certificate.PolicyState)
    (pools : Slice certificate.CertPoolBalance) (scale : ℚ)
    (loc : certificate.WitnessLoc) (violation : num.Q) : Prop :=
  ∃ i j, i < state.pools.val.length ∧ NativeIndex pools (poolAt state i).pool_id j ∧
    loc = .Pool (poolAt state i).pool_id ∧ QWF violation ∧ 0 < absQ violation ∧
    absQ violation = |absQ (sourceAt pools j).cash - absQ (poolAt state i).opening_cash * scale|

def PoolsScaleSpec (state : policy_certificate.PolicyState)
    (pools : Slice certificate.CertPoolBalance) (units : Slice Std.U64) (scale : ℚ) :
    certificate.Verdict Unit → Prop
  | .Established _ => PoolsAtScale state pools units scale
  | .Refuted kind loc violation => ¬ PoolsAtScale state pools units scale ∧
      kind = .CashResidual ∧ CashResidual state pools scale loc violation
  | .Rejected _ => ¬ PoolsAtScale state pools units scale

theorem check_pools_at_scale_spec (state : policy_certificate.PolicyState)
    (pools : Slice certificate.CertPoolBalance) (units : Slice Std.U64)
    (scale : num.Q) (B : Nat)
    (hwf : ∀ p ∈ state.pools.val, QWF p.opening_cash ∧ qLimbs p.opening_cash ≤ B)
    (hnative : ∀ p ∈ pools.val, QWF p.cash ∧ qLimbs p.cash ≤ B)
    (hs : QWF scale) (hsl : qLimbs scale ≤ 2 * B + 1)
    (hstate : state.pools.val.length < Usize.max) (hsource : pools.val.length < Usize.max)
    (hunits : units.val.length = pools.val.length) (hcap : 8 * B + 6 < Usize.max) :
    policy_initial.check_pools_at_scale state pools units scale ⦃ result =>
      PoolsScaleSpec state pools units (absQ scale) result ⦄ := by
  unfold policy_initial.check_pools_at_scale policy_initial.check_pools_at_scale_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => state.pools.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ state.pools.val.length ∧
      ∀ j, j < i.val → PoolAtScale state pools units (absQ scale) j)
  · intro i ⟨hile, hprior⟩
    unfold policy_initial.check_pools_at_scale_loop.body
    by_cases hlt : i < alloc.vec.Vec.len state.pools
    · rw [ite_eq_left hlt]
      have hi : i.val < state.pools.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have hpool : poolAt state i.val = state.pools.val[i.val]'hi := by
        unfold poolAt; rw [List.getD_eq_getElem _ _ hi]
      apply WP.spec_bind (repeated_pool_spec state i hi hstate)
      intro duplicate hduplicate
      by_cases hd : duplicate = true
      · rw [ite_eq_left hd, spec_ok]
        intro hall
        obtain ⟨j, hj, heq⟩ := hduplicate.mp hd
        exact (hall i.val hi).2.1 j hj heq
      · rw [ite_eq_right hd]
        have hdistinct : ∀ j, j < i.val →
            (poolAt state j).pool_id ≠ (poolAt state i.val).pool_id := by
          intro j hj heq; exact hd (hduplicate.mpr ⟨j, hj, heq⟩)
        simp only [alloc.vec.Vec.index_slice_index]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec state.pools i hi)]
        simp only [ok_bind]
        apply WP.spec_bind (native_pool_spec pools (state.pools.val[i.val]'hi).pool_id hsource)
        intro found hfound
        cases found with
        | None =>
          rw [spec_ok]
          intro hall
          obtain ⟨j, hj, _, _⟩ := (hall i.val hi).2.2
          exact hfound j hj.1 (by simpa [hpool] using hj.2.1)
        | Some j =>
          dsimp only
          have hj : j.val < pools.val.length := hfound.1
          have hju : j.val < units.val.length := by omega
          have hsourceAt : sourceAt pools j.val = pools.val[j.val]'hj := by
            unfold sourceAt; rw [List.getD_eq_getElem _ _ hj]
          have hunitAt : unitAt units j.val = units.val[j.val]'hju := by
            unfold unitAt; rw [List.getD_eq_getElem _ _ hju]
          have hindex : NativeIndex pools (poolAt state i.val).pool_id j.val := by
            simpa [hpool] using hfound
          rw [eq_ok_of_spec_eq (Slice.index_usize_spec units j (by simpa [Slice.length] using hju))]
          simp only [ok_bind]
          by_cases hu : (state.pools.val[i.val]'hi).unit_id = (units.val[j.val]'hju)
          · simp only [hu, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            rw [eq_ok_of_spec_eq (Slice.index_usize_spec pools j (by simpa [Slice.length] using hj))]
            simp only [ok_bind]
            have hpwf := hwf _ (List.getElem_mem hi)
            have hnwf := hnative _ (List.getElem_mem hj)
            apply WP.spec_bind (check_cash_scale_spec (state.pools.val[i.val]'hi).pool_id
              (pools.val[j.val]'hj).cash (state.pools.val[i.val]'hi).opening_cash scale
              hnwf.1 hpwf.1 hs (by omega))
            intro checked hchecked
            cases checked with
            | Established value =>
              dsimp only
              apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
              intro next hn
              have hnv : next.val = i.val + 1 := by simpa using hn
              rw [spec_ok]
              refine ⟨⟨by omega, ?_⟩, by omega⟩
              intro k hk
              by_cases hki : k < i.val
              · exact hprior k hki
              · have hki : k = i.val := by omega
                subst k
                refine ⟨by simpa [hpool] using hchecked.1, hdistinct, j.val, hindex, ?_, ?_⟩
                · simpa [hpool, hunitAt] using hu
                · simpa [hpool, hsourceAt] using hchecked.2
            | Refuted kind loc violation =>
              rw [spec_ok]
              obtain ⟨_, hk, hl, hvwf, hv, hvpos⟩ := hchecked
              refine ⟨?_, hk, i.val, j.val, hi, hindex, ?_, hvwf, hvpos, ?_⟩
              · intro hall
                have hm := (pool_at_scale_native state pools units (absQ scale)
                  i.val j.val (hall i.val hi) hindex).2
                have hm' : absQ (pools.val[j.val]'hj).cash =
                    absQ (state.pools.val[i.val]'hi).opening_cash * absQ scale :=
                  by simpa [hpool, hsourceAt] using hm
                have hvzero : absQ violation = 0 := by
                  simpa [hm'] using hv
                linarith
              · simpa [hpool] using hl
              · simpa [hpool, hsourceAt] using hv
            | Rejected reason =>
              rw [spec_ok]
              intro hall
              exact (not_lt_of_ge (hall i.val hi).1) (by simpa [hpool] using hchecked.2)
          · have hne : ((state.pools.val[i.val]'hi).unit_id != (units.val[j.val]'hju)) = true :=
              by simpa only [bne_iff_ne] using hu
            rw [ite_eq_left hne, spec_ok]
            intro hall
            have hmatch := (pool_at_scale_native state pools units (absQ scale)
              i.val j.val (hall i.val hi) hindex).1
            exact hu (by simpa [hpool, hunitAt] using hmatch)
    · rw [ite_eq_right hlt, spec_ok]
      have hi : i.val = state.pools.val.length := by
        have : ¬ i.val < state.pools.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [PoolsScaleSpec, PoolsAtScale, hi] using hprior
  · simp

def ChooseScaleSpec (state : policy_certificate.PolicyState)
    (pools : Slice certificate.CertPoolBalance) (units : Slice Std.U64) (B : Nat) :
    certificate.Verdict num.Q → Prop
  | .Established scale => QWF scale ∧ 0 < absQ scale ∧ qLimbs scale ≤ 2 * B + 1 ∧
      ∀ factor, 0 < factor → PoolsAtScale state pools units factor →
        PoolsAtScale state pools units (absQ scale)
  | .Refuted _ _ _ => False
  | .Rejected _ => ¬ ∃ factor, 0 < factor ∧ PoolsAtScale state pools units factor

/-- Selecting the first positive opening balance does not choose a different scale per pool.
Every possible valid common scale survives as the same correspondence at the selected scale.
If every opening balance is zero, identity uses one; no positive log wealth is asserted. -/
theorem choose_scale_spec (state : policy_certificate.PolicyState)
    (pools : Slice certificate.CertPoolBalance) (units : Slice Std.U64) (B : Nat)
    (hwf : ∀ p ∈ state.pools.val, QWF p.opening_cash ∧ qLimbs p.opening_cash ≤ B)
    (hnative : ∀ p ∈ pools.val, QWF p.cash ∧ qLimbs p.cash ≤ B)
    (hstate : state.pools.val.length < Usize.max) (hsource : pools.val.length < Usize.max)
    (hcap : 8 * B + 6 < Usize.max) :
    policy_initial.choose_scale state pools ⦃ result =>
      ChooseScaleSpec state pools units B result ⦄ := by
  unfold policy_initial.choose_scale policy_initial.choose_scale_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => state.pools.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ state.pools.val.length ∧
      ∀ j, j < i.val → absQ (poolAt state j).opening_cash = 0)
  · intro i ⟨hile, hprior⟩
    unfold policy_initial.choose_scale_loop.body
    by_cases hlt : i < alloc.vec.Vec.len state.pools
    · rw [ite_eq_left hlt]
      have hi : i.val < state.pools.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have hpool : poolAt state i.val = state.pools.val[i.val]'hi := by
        unfold poolAt; rw [List.getD_eq_getElem _ _ hi]
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec state.pools i hi)]
      simp only [ok_bind]
      apply WP.spec_bind (native_pool_spec pools (state.pools.val[i.val]'hi).pool_id hsource)
      intro found hfound
      cases found with
      | None =>
        rw [spec_ok]
        rintro ⟨factor, _, hall⟩
        obtain ⟨j, hj, _, _⟩ := (hall i.val hi).2.2
        exact hfound j hj.1 (by simpa [hpool] using hj.2.1)
      | Some j =>
        dsimp only
        have hj : j.val < pools.val.length := hfound.1
        have hsourceAt : sourceAt pools j.val = pools.val[j.val]'hj := by
          unfold sourceAt; rw [List.getD_eq_getElem _ _ hj]
        have hindex : NativeIndex pools (poolAt state i.val).pool_id j.val := by
          simpa [hpool] using hfound
        have hpwf := hwf _ (List.getElem_mem hi)
        cases hopen : (state.pools.val[i.val]'hi).opening_cash with
        | Zero =>
          dsimp only
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro next hn
          have hnv : next.val = i.val + 1 := by simpa using hn
          rw [spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro k hk
          by_cases hki : k < i.val
          · exact hprior k hki
          · have hki : k = i.val := by omega
            subst k
            simp [hpool, hopen, absQ]
        | Of sign opening =>
          have howf : PosQWF opening := by simpa [hopen, QWF] using hpwf.1
          have hol : posQLimbs opening ≤ B := by simpa [hopen, qLimbs] using hpwf.2
          cases sign with
          | Neg =>
            rw [spec_ok]
            rintro ⟨factor, _, hall⟩
            have hnonnegative := (hall i.val hi).1
            have hpositive := absPosQ_pos opening howf
            simp only [hpool, hopen, absQ, absSignQ] at hnonnegative
            linarith
          | Pos =>
            dsimp only
            rw [eq_ok_of_spec_eq (Slice.index_usize_spec pools j (by simpa [Slice.length] using hj))]
            simp only [ok_bind]
            have hnwf := hnative _ (List.getElem_mem hj)
            apply WP.spec_bind (positive_scale_spec (pools.val[j.val]'hj).cash opening
              hnwf.1 howf (by omega))
            intro result hresult
            rw [spec_ok]
            have hratio : ∀ factor, PoolsAtScale state pools units factor →
                absQ (pools.val[j.val]'hj).cash / absPosQ opening = factor := by
              intro factor hall
              have hcash := (pool_at_scale_native state pools units factor i.val j.val
                (hall i.val hi) hindex).2
              have hcash' : absQ (pools.val[j.val]'hj).cash = absPosQ opening * factor := by
                simpa [hpool, hsourceAt, hopen, absQ, absSignQ] using hcash
              rw [hcash']
              field_simp [absPosQ_ne_zero opening howf]
            cases result with
            | Established scale =>
              obtain ⟨hswf, hspos, hs, hsl⟩ := hresult
              refine ⟨hswf, hspos, by omega, ?_⟩
              intro factor _ hall
              have heq : absQ scale = factor := hs.trans (hratio factor hall)
              simpa only [heq] using hall
            | Refuted kind loc violation => exact False.elim hresult
            | Rejected reason =>
              rintro ⟨factor, hf, hall⟩
              exact hresult.2 (by simpa only [hratio factor hall] using hf)
    · rw [ite_eq_right hlt]
      have hi : i.val = state.pools.val.length := by
        have : ¬ i.val < state.pools.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      apply WP.spec_bind q_one_spec
      intro scale ⟨hs, hswf, hsl⟩
      rw [spec_ok]
      refine ⟨hswf, by rw [hs]; norm_num, by omega, ?_⟩
      intro factor _ hall j hj
      obtain ⟨hnonnegative, hdistinct, k, hk, hu, hc⟩ := hall j hj
      refine ⟨hnonnegative, hdistinct, k, hk, hu, ?_⟩
      have hzero := hprior j (by omega)
      simpa only [hzero, zero_mul] using hc
  · simp

/-- Every modeled pool names one distinct current native pool in the same unit, and all
balances use the same positive scale. Matching table sizes prohibit omitting a native pool. -/
def InitialMatches (model : policy_certificate.PolicyModel) (initial : Nat)
    (pools : Slice certificate.CertPoolBalance) (units : Slice Std.U64) (scale : ℚ) : Prop :=
  initial < model.states.val.length ∧ units.val.length = pools.val.length ∧
  (stateAt model initial).pools.val.length = pools.val.length ∧
  0 < scale ∧ (model.coordinates = .NativeBalances → scale = 1) ∧
  PoolsAtScale (stateAt model initial) pools units scale

/-- The accepted mapping is onto the actual native table as well as injective. Equal counts
cannot disguise a missing native pool by duplicating another modeled pool. -/
theorem InitialMatches.covers_source (model : policy_certificate.PolicyModel) (initial : Nat)
    (pools : Slice certificate.CertPoolBalance) (units : Slice Std.U64) (scale : ℚ)
    (hmatch : InitialMatches model initial pools units scale) (j : Nat)
    (hj : j < pools.val.length) :
    ∃ i, i < (stateAt model initial).pools.val.length ∧
      (poolAt (stateAt model initial) i).pool_id = (sourceAt pools j).pool_id ∧
      (poolAt (stateAt model initial) i).unit_id = unitAt units j ∧
      absQ (sourceAt pools j).cash =
        absQ (poolAt (stateAt model initial) i).opening_cash * scale := by
  classical
  let state := stateAt model initial
  have hsize : state.pools.val.length = pools.val.length := hmatch.2.2.1
  have hm (i : Fin pools.val.length) : PoolAtScale state pools units scale i.val :=
    hmatch.2.2.2.2.2 i.val (by change i.val < state.pools.val.length; rw [hsize]; exact i.isLt)
  let nativeIndex (i : Fin pools.val.length) : Fin pools.val.length :=
    ⟨Classical.choose (hm i).2.2, (Classical.choose_spec (hm i).2.2).1.1⟩
  have hindex (i : Fin pools.val.length) :
      NativeIndex pools (poolAt state i.val).pool_id (nativeIndex i).val :=
    (Classical.choose_spec (hm i).2.2).1
  have hinjective : Function.Injective nativeIndex := by
    intro i k heq
    have hvalue : (nativeIndex i).val = (nativeIndex k).val := congrArg Fin.val heq
    have hid : (poolAt state i.val).pool_id = (poolAt state k.val).pool_id := by
      have hleft := (hindex i).2.1
      rw [hvalue] at hleft
      exact hleft.symm.trans (hindex k).2.1
    apply Fin.ext
    rcases lt_trichotomy i.val k.val with hlt | hequal | hgt
    · exact False.elim ((hm k).2.1 i.val hlt hid)
    · exact hequal
    · exact False.elim ((hm i).2.1 k.val hgt hid.symm)
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinjective ⟨j, hj⟩
  have hvalue : (nativeIndex i).val = j := congrArg Fin.val hi
  have hmapped := pool_at_scale_native state pools units scale i.val (nativeIndex i).val
    (hm i) (hindex i)
  refine ⟨i.val, ?_, ?_, ?_, ?_⟩
  · change i.val < state.pools.val.length
    rw [hsize]
    exact i.isLt
  · simpa only [hvalue] using (hindex i).2.1.symm
  · simpa only [hvalue] using hmapped.1
  · simpa only [hvalue] using hmapped.2

def InitialSpec (model : policy_certificate.PolicyModel) (initial : Nat)
    (pools : Slice certificate.CertPoolBalance) (units : Slice Std.U64) (B : Nat) :
    certificate.Verdict num.Q → Prop
  | .Established scale => QWF scale ∧ InitialMatches model initial pools units (absQ scale) ∧
      qLimbs scale ≤ 2 * B + 1
  | .Refuted kind loc violation => (¬ ∃ scale, InitialMatches model initial pools units scale) ∧
      kind = .CashResidual ∧ ∃ scale, 0 < scale ∧
        (model.coordinates = .NativeBalances → scale = 1) ∧
        CashResidual (stateAt model initial) pools scale loc violation
  | .Rejected _ => ¬ ∃ scale, InitialMatches model initial pools units scale

/-- The actual extracted entry point computes identity, currency and common capital-scale
correspondence. Its assumptions concern representation and machine capacity, not admission. -/
theorem check_policy_initial_state_spec (model : policy_certificate.PolicyModel)
    (initial : Std.Usize) (pools : Slice certificate.CertPoolBalance)
    (units : Slice Std.U64) (B : Nat)
    (hstates : ∀ state ∈ model.states.val, state.pools.val.length < Usize.max ∧
      ∀ p ∈ state.pools.val, QWF p.opening_cash ∧ qLimbs p.opening_cash ≤ B)
    (hnative : ∀ p ∈ pools.val, QWF p.cash ∧ qLimbs p.cash ≤ B)
    (hsource : pools.val.length < Usize.max) (hcap : 8 * B + 6 < Usize.max) :
    policy_initial.check_policy_initial_state model initial pools units ⦃ result =>
      InitialSpec model initial.val pools units B result ⦄ := by
  unfold policy_initial.check_policy_initial_state
  by_cases hout : initial >= alloc.vec.Vec.len model.states
  · rw [ite_eq_left hout, spec_ok]
    rintro ⟨scale, hmatch⟩
    have hge : model.states.val.length ≤ initial.val := by simpa [alloc.vec.Vec.len] using hout
    have hlt := hmatch.1
    omega
  · rw [ite_eq_right hout]
    have hi : initial.val < model.states.val.length := by
      have : ¬ model.states.val.length ≤ initial.val := by simpa [alloc.vec.Vec.len] using hout
      omega
    by_cases hunit : Slice.len pools = Slice.len units
    · have hunitFalse : ¬ (Slice.len pools != Slice.len units) = true := by
        simpa only [bne_iff_ne] using not_not_intro hunit
      rw [ite_eq_right hunitFalse]
      have hunits : units.val.length = pools.val.length := by
        simpa [Slice.len] using (congrArg UScalar.val hunit).symm
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.states initial hi)]
      simp only [ok_bind]
      let state := model.states.val[initial.val]'hi
      have hstateAt : stateAt model initial.val = state := by
        unfold stateAt; rw [List.getD_eq_getElem _ _ hi]
      have hstate := hstates state (List.getElem_mem hi)
      by_cases hsize : alloc.vec.Vec.len state.pools = Slice.len pools
      · have hsizeFalse : ¬ (alloc.vec.Vec.len (model.states.val[initial.val]'hi).pools != Slice.len pools) = true := by
          simpa only [bne_iff_ne] using not_not_intro hsize
        rw [ite_eq_right hsizeFalse]
        have hsizev : state.pools.val.length = pools.val.length := by
          simpa [alloc.vec.Vec.len, Slice.len] using congrArg UScalar.val hsize
        have hclaim : ∀ factor, InitialMatches model initial.val pools units factor ↔
            0 < factor ∧ (model.coordinates = .NativeBalances → factor = 1) ∧
              PoolsAtScale state pools units factor := by
          intro factor
          simp only [InitialMatches, hi, hunits, hstateAt, hsizev, true_and]
        cases hcoordinates : model.coordinates with
        | CapitalNormalized =>
          dsimp only
          apply WP.spec_bind (choose_scale_spec state pools units B hstate.2 hnative
            hstate.1 hsource hcap)
          intro selected hselected
          cases selected with
          | Established scale =>
            obtain ⟨hswf, hspos, hsl, hcompatible⟩ := hselected
            apply WP.spec_bind (check_pools_at_scale_spec state pools units scale B hstate.2
              hnative hswf hsl hstate.1 hsource hunits hcap)
            intro checked hchecked
            cases checked with
            | Established value =>
              rw [spec_ok]
              refine ⟨hswf, (hclaim _).mpr ⟨hspos, ?_, hchecked⟩, hsl⟩
              simp [hcoordinates]
            | Refuted kind loc violation =>
              rw [spec_ok]
              refine ⟨?_, hchecked.2.1, absQ scale, hspos, ?_, ?_⟩
              · rintro ⟨factor, hmatch⟩
                have hf := (hclaim factor).mp hmatch
                exact hchecked.1 (hcompatible factor hf.1 hf.2.2)
              · simp [hcoordinates]
              · simpa only [hstateAt] using hchecked.2.2
            | Rejected reason =>
              rw [spec_ok]
              rintro ⟨factor, hmatch⟩
              have hf := (hclaim factor).mp hmatch
              exact hchecked (hcompatible factor hf.1 hf.2.2)
          | Refuted kind loc violation => exact False.elim hselected
          | Rejected reason =>
            rw [spec_ok]
            rintro ⟨factor, hmatch⟩
            have hf := (hclaim factor).mp hmatch
            exact hselected ⟨factor, hf.1, hf.2.2⟩
        | NativeBalances =>
          dsimp only
          apply WP.spec_bind q_one_spec
          intro scale ⟨hsv, hswf, hsl⟩
          apply WP.spec_bind (check_pools_at_scale_spec state pools units scale B hstate.2
            hnative hswf (by omega) hstate.1 hsource hunits hcap)
          intro checked hchecked
          cases checked with
          | Established value =>
            rw [spec_ok]
            exact ⟨hswf, (hclaim _).mpr ⟨by rw [hsv]; norm_num, fun _ => hsv, hchecked⟩,
              by omega⟩
          | Refuted kind loc violation =>
            rw [spec_ok]
            refine ⟨?_, hchecked.2.1, absQ scale, by rw [hsv]; norm_num, fun _ => hsv, ?_⟩
            · rintro ⟨factor, hmatch⟩
              have hf := (hclaim factor).mp hmatch
              have heq : factor = absQ scale := (hf.2.1 hcoordinates).trans hsv.symm
              exact hchecked.1 (by simpa only [heq] using hf.2.2)
            · simpa only [hstateAt] using hchecked.2.2
          | Rejected reason =>
            rw [spec_ok]
            rintro ⟨factor, hmatch⟩
            have hf := (hclaim factor).mp hmatch
            have heq : factor = absQ scale := (hf.2.1 hcoordinates).trans hsv.symm
            exact hchecked (by simpa only [heq] using hf.2.2)
      · have hne : (alloc.vec.Vec.len (model.states.val[initial.val]'hi).pools != Slice.len pools) = true :=
          by simpa only [bne_iff_ne] using hsize
        rw [ite_eq_left hne, spec_ok]
        rintro ⟨factor, hmatch⟩
        have hn := hmatch.2.2.1
        have hsizev : state.pools.val.length = pools.val.length := by simpa [hstateAt] using hn
        exact hsize (by apply UScalar.eq_of_val_eq; simpa [alloc.vec.Vec.len, Slice.len] using hsizev)
    · have hne : (Slice.len pools != Slice.len units) = true := by simpa only [bne_iff_ne] using hunit
      rw [ite_eq_left hne, spec_ok]
      rintro ⟨factor, hmatch⟩
      exact hunit (by apply UScalar.eq_of_val_eq; simpa [Slice.len] using hmatch.2.1.symm)

/-- Admission is equivalent to the existence of a single common positive scale. Swapping a
unit, omitting a pool, duplicating an identity or choosing a scale per pool cannot pass. -/
theorem check_policy_initial_state_iff (model : policy_certificate.PolicyModel)
    (initial : Std.Usize) (pools : Slice certificate.CertPoolBalance)
    (units : Slice Std.U64) (B : Nat)
    (hstates : ∀ state ∈ model.states.val, state.pools.val.length < Usize.max ∧
      ∀ p ∈ state.pools.val, QWF p.opening_cash ∧ qLimbs p.opening_cash ≤ B)
    (hnative : ∀ p ∈ pools.val, QWF p.cash ∧ qLimbs p.cash ≤ B)
    (hsource : pools.val.length < Usize.max) (hcap : 8 * B + 6 < Usize.max) :
    (∃ checked, policy_initial.check_policy_initial_state model initial pools units =
      ok (.Established checked)) ↔ ∃ scale, InitialMatches model initial.val pools units scale := by
  obtain ⟨result, hresult, hspec⟩ := exists_ok_of_spec
    (check_policy_initial_state_spec model initial pools units B hstates hnative hsource hcap)
  constructor
  · rintro ⟨checked, hchecked⟩
    have heq : result = .Established checked := by simpa using hresult.symm.trans hchecked
    subst result
    exact ⟨absQ checked, hspec.2.1⟩
  · intro hmatch
    cases result with
    | Established checked => exact ⟨checked, hresult⟩
    | Refuted kind loc violation => exact False.elim (hspec.1 hmatch)
    | Rejected reason => exact False.elim (hspec hmatch)

end SemArb.Realization.PolicyInitial
