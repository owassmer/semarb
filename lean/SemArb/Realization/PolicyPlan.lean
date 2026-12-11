import SemArb.Realization.PoolFunding
import SemArb.Realization.LiquidityAdmission

/-!
# Selected-plan native funding and liquidity

The extracted wrappers collect every leg of the selected plan in source order.
Repeated pool or route identities are preserved for the shared exact checker to
aggregate. Alternative randomized plans do not enter this collection.
-/

set_option autoImplicit false

namespace SemArb.Realization.PolicyPlan

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers
open SemArb.Realization.PoolFunding

def planDebits (plan : policy_binding.PolicyPlanBinding) : List certificate.CertPoolEntry :=
  plan.legs.val.flatMap (fun leg => leg.pool_debits.val)

def planUses (plan : policy_binding.PolicyPlanBinding) : List liquidity.RouteUse :=
  plan.legs.val.flatMap (fun leg => leg.route_uses.val)

private def appendBlockBody {α : Type} (block : alloc.vec.Vec α)
    (output : alloc.vec.Vec α) (i : Std.Usize) :
    Result (ControlFlow (alloc.vec.Vec α × Std.Usize) (alloc.vec.Vec α)) := do
  if i < alloc.vec.Vec.len block then
    let value ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) block i
    let next ← alloc.vec.Vec.push output value
    let i1 ← i + 1#usize
    ok (ControlFlow.cont (next, i1))
  else ok (ControlFlow.done output)

private theorem appendBlock_spec {α : Type} (block initial : alloc.vec.Vec α)
    (hcap : initial.val.length + block.val.length < Usize.max) :
    loop (fun s : alloc.vec.Vec α × Std.Usize => appendBlockBody block s.1 s.2)
      (initial, 0#usize) ⦃ output => output.val = initial.val ++ block.val ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec α × Std.Usize => block.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec α × Std.Usize =>
      s.2.val ≤ block.val.length ∧ s.1.val = initial.val ++ block.val.take s.2.val)
  · rintro ⟨output, i⟩ ⟨hile, houtput⟩
    dsimp only at *
    unfold appendBlockBody
    by_cases hlt : i < alloc.vec.Vec.len block
    · rw [ite_eq_left hlt]
      have hi : i.val < block.val.length := by simpa [alloc.vec.Vec.len] using hlt
      rw [alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec block i hi)]
      simp only [ok_bind]
      have houtputlen : output.val.length = initial.val.length + i.val := by
        simp [houtput, List.length_take, Nat.min_eq_left hile]
      apply WP.spec_bind (alloc.vec.Vec.push_spec output _ (by omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro i1 hi1
      have hi1v : i1.val = i.val + 1 := by simpa using hi1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hnext, houtput, hi1v, List.take_succ_eq_append_getElem hi, List.append_assoc]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = block.val.length := by
        have : ¬i.val < block.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa [hend] using houtput
  · simp

private theorem pool_entry_clone_eq (entry : certificate.CertPoolEntry) :
    certificate.CertPoolEntry.Insts.CoreCloneClone.clone entry = ok entry := by
  simp [certificate.CertPoolEntry.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneU64.clone, Std.lift, q_clone_eq]

private theorem route_use_clone_eq (use : liquidity.RouteUse) :
    liquidity.RouteUse.Insts.CoreCloneClone.clone use = ok use := by
  simp [liquidity.RouteUse.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneU64.clone, Std.lift, q_clone_eq]

theorem collect_plan_debit_leg_spec (legs : alloc.vec.Vec policy_binding.PolicyPlanLeg)
    (initial : alloc.vec.Vec certificate.CertPoolEntry) (leg : Std.Usize)
    (hit : leg.val < legs.val.length)
    (hcap : initial.val.length + (legs.val[leg.val]'hit).pool_debits.val.length < Usize.max) :
    policy_binding.check_policy_plan_funding_loop0_loop0 legs initial leg 0#usize ⦃ output =>
      output.val = initial.val ++ (legs.val[leg.val]'hit).pool_debits.val ⦄ := by
  unfold policy_binding.check_policy_plan_funding_loop0_loop0
  have hbody :
      (fun s : alloc.vec.Vec certificate.CertPoolEntry × Std.Usize =>
        policy_binding.check_policy_plan_funding_loop0_loop0.body legs leg s.1 s.2) =
      (fun s : alloc.vec.Vec certificate.CertPoolEntry × Std.Usize =>
        appendBlockBody (legs.val[leg.val]'hit).pool_debits s.1 s.2) := by
    funext s
    unfold policy_binding.check_policy_plan_funding_loop0_loop0.body appendBlockBody
    rw [alloc.vec.Vec.index_slice_index,
      eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec legs leg hit)]
    simp only [ok_bind, pool_entry_clone_eq]
  rw [hbody]
  exact appendBlock_spec _ initial hcap

theorem collect_plan_use_leg_spec (legs : alloc.vec.Vec policy_binding.PolicyPlanLeg)
    (initial : alloc.vec.Vec liquidity.RouteUse) (leg : Std.Usize)
    (hit : leg.val < legs.val.length)
    (hcap : initial.val.length + (legs.val[leg.val]'hit).route_uses.val.length < Usize.max) :
    policy_binding.check_policy_plan_liquidity_loop0_loop0 legs initial leg 0#usize ⦃ output =>
      output.val = initial.val ++ (legs.val[leg.val]'hit).route_uses.val ⦄ := by
  unfold policy_binding.check_policy_plan_liquidity_loop0_loop0
  have hbody :
      (fun s : alloc.vec.Vec liquidity.RouteUse × Std.Usize =>
        policy_binding.check_policy_plan_liquidity_loop0_loop0.body legs leg s.1 s.2) =
      (fun s : alloc.vec.Vec liquidity.RouteUse × Std.Usize =>
        appendBlockBody (legs.val[leg.val]'hit).route_uses s.1 s.2) := by
    funext s
    unfold policy_binding.check_policy_plan_liquidity_loop0_loop0.body appendBlockBody
    rw [alloc.vec.Vec.index_slice_index,
      eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec legs leg hit)]
    simp only [ok_bind, route_use_clone_eq]
  rw [hbody]
  exact appendBlock_spec _ initial hcap

private theorem flatMap_take_length_le {α β : Type} (items : List α) (f : α → List β) (n : Nat) :
    ((items.take n).flatMap f).length ≤ (items.flatMap f).length := by
  have hsplit : items.flatMap f = (items.take n).flatMap f ++ (items.drop n).flatMap f := by
    rw [← List.flatMap_append, List.take_append_drop]
  rw [hsplit, List.length_append]
  omega

theorem collect_plan_debits_spec (plan : policy_binding.PolicyPlanBinding)
    (hlegs : plan.legs.val.length < Usize.max) (hcap : (planDebits plan).length < Usize.max) :
    policy_binding.check_policy_plan_funding_loop0 plan (alloc.vec.Vec.new _) 0#usize ⦃ output =>
      output.val = planDebits plan ⦄ := by
  unfold policy_binding.check_policy_plan_funding_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec certificate.CertPoolEntry × Std.Usize => plan.legs.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec certificate.CertPoolEntry × Std.Usize =>
      s.2.val ≤ plan.legs.val.length ∧
      s.1.val = (plan.legs.val.take s.2.val).flatMap (fun leg => leg.pool_debits.val))
  · rintro ⟨output, leg⟩ ⟨hle, houtput⟩
    dsimp only at *
    unfold policy_binding.check_policy_plan_funding_loop0.body
    by_cases hlt : leg < alloc.vec.Vec.len plan.legs
    · rw [ite_eq_left hlt]
      have hi : leg.val < plan.legs.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have hprefix : (plan.legs.val.take (leg.val + 1)).flatMap (fun item => item.pool_debits.val) =
          output.val ++ (plan.legs.val[leg.val]'hi).pool_debits.val := by
        rw [List.take_succ_eq_append_getElem hi, List.flatMap_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, houtput]
      have hp := flatMap_take_length_le plan.legs.val (fun item => item.pool_debits.val) (leg.val + 1)
      rw [hprefix, List.length_append] at hp
      have hspace : output.val.length + (plan.legs.val[leg.val]'hi).pool_debits.val.length < Usize.max :=
        lt_of_le_of_lt hp hcap
      apply WP.spec_bind (collect_plan_debit_leg_spec plan.legs output leg hi hspace)
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := leg) (y := 1#usize) (by simp; omega))
      intro leg1 hleg1
      have hleg1v : leg1.val = leg.val + 1 := by simpa using hleg1
      rw [spec_ok]
      dsimp only
      exact ⟨⟨by omega, by rw [hleg1v, hprefix, hnext]⟩, by omega⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hend : leg.val = plan.legs.val.length := by
        have : ¬leg.val < plan.legs.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa [hend, planDebits] using houtput
  · simp [alloc.vec.Vec.new]

theorem collect_plan_uses_spec (plan : policy_binding.PolicyPlanBinding)
    (hlegs : plan.legs.val.length < Usize.max) (hcap : (planUses plan).length < Usize.max) :
    policy_binding.check_policy_plan_liquidity_loop0 plan (alloc.vec.Vec.new _) 0#usize ⦃ output =>
      output.val = planUses plan ⦄ := by
  unfold policy_binding.check_policy_plan_liquidity_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec liquidity.RouteUse × Std.Usize => plan.legs.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec liquidity.RouteUse × Std.Usize =>
      s.2.val ≤ plan.legs.val.length ∧
      s.1.val = (plan.legs.val.take s.2.val).flatMap (fun leg => leg.route_uses.val))
  · rintro ⟨output, leg⟩ ⟨hle, houtput⟩
    dsimp only at *
    unfold policy_binding.check_policy_plan_liquidity_loop0.body
    by_cases hlt : leg < alloc.vec.Vec.len plan.legs
    · rw [ite_eq_left hlt]
      have hi : leg.val < plan.legs.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have hprefix : (plan.legs.val.take (leg.val + 1)).flatMap (fun item => item.route_uses.val) =
          output.val ++ (plan.legs.val[leg.val]'hi).route_uses.val := by
        rw [List.take_succ_eq_append_getElem hi, List.flatMap_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, houtput]
      have hp := flatMap_take_length_le plan.legs.val (fun item => item.route_uses.val) (leg.val + 1)
      rw [hprefix, List.length_append] at hp
      have hspace : output.val.length + (plan.legs.val[leg.val]'hi).route_uses.val.length < Usize.max :=
        lt_of_le_of_lt hp hcap
      apply WP.spec_bind (collect_plan_use_leg_spec plan.legs output leg hi hspace)
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := leg) (y := 1#usize) (by simp; omega))
      intro leg1 hleg1
      have hleg1v : leg1.val = leg.val + 1 := by simpa using hleg1
      rw [spec_ok]
      dsimp only
      exact ⟨⟨by omega, by rw [hleg1v, hprefix, hnext]⟩, by omega⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hend : leg.val = plan.legs.val.length := by
        have : ¬leg.val < plan.legs.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa [hend, planUses] using houtput
  · simp [alloc.vec.Vec.new]

def debitSlice (plan : policy_binding.PolicyPlanBinding) (hcap : (planDebits plan).length ≤ Usize.max) :
    Slice certificate.CertPoolEntry := Slice.from (planDebits plan) hcap

def useSlice (plan : policy_binding.PolicyPlanBinding) (hcap : (planUses plan).length ≤ Usize.max) :
    Slice liquidity.RouteUse := Slice.from (planUses plan) hcap

def emptyFloors : Slice certificate.CertPoolEntry := Slice.from [] (by simp)

/-- The wrapper is exactly the native funding checker on every selected leg's debit. -/
theorem check_policy_plan_funding_eq (plan : policy_binding.PolicyPlanBinding)
    (pools : Slice certificate.CertPoolBalance)
    (hlegs : plan.legs.val.length < Usize.max) (hcap : (planDebits plan).length < Usize.max) :
    policy_binding.check_policy_plan_funding plan pools =
      certificate.check_pool_funding pools (debitSlice plan hcap.le) emptyFloors := by
  unfold policy_binding.check_policy_plan_funding
  obtain ⟨proposed, hproposed, hvalues⟩ := exists_ok_of_spec (collect_plan_debits_spec plan hlegs hcap)
  rw [hproposed]
  simp only [ok_bind]
  have hs : alloc.vec.Vec.deref proposed = debitSlice plan hcap.le := by
    apply (Slice.eq_iff _ _).mpr
    simpa [alloc.vec.Vec.deref, debitSlice] using hvalues
  rw [hs]
  have hempty : (Std.Array.empty certificate.CertPoolEntry).to_slice = emptyFloors := by
    apply (Slice.eq_iff _ _).mpr
    simp [Std.Array.to_slice, Std.Array.empty, emptyFloors]
  simp only [Std.lift, ok_bind, hempty]

/-- Repeated route IDs remain in the combined input to the shared-liquidity checker. -/
theorem check_policy_plan_liquidity_eq (plan : policy_binding.PolicyPlanBinding)
    (resources : Slice liquidity.ResourceCapacity) (routes : Slice liquidity.RouteCapacity)
    (reserved : Slice liquidity.RouteUse)
    (hlegs : plan.legs.val.length < Usize.max) (hcap : (planUses plan).length < Usize.max) :
    policy_binding.check_policy_plan_liquidity plan resources routes reserved =
      liquidity.check_shared_liquidity resources routes reserved (useSlice plan hcap.le) := by
  unfold policy_binding.check_policy_plan_liquidity
  obtain ⟨proposed, hproposed, hvalues⟩ := exists_ok_of_spec (collect_plan_uses_spec plan hlegs hcap)
  rw [hproposed]
  simp only [ok_bind]
  have hs : alloc.vec.Vec.deref proposed = useSlice plan hcap.le := by
    apply (Slice.eq_iff _ _).mpr
    simpa [alloc.vec.Vec.deref, useSlice] using hvalues
  rw [hs]

theorem check_policy_plan_funding_spec (plan : policy_binding.PolicyPlanBinding)
    (pools : Slice certificate.CertPoolBalance) (B : Nat)
    (hlegs : plan.legs.val.length < Usize.max) (hcap : (planDebits plan).length < Usize.max)
    (hresources : FundingResources pools (debitSlice plan hcap.le) emptyFloors B) :
    policy_binding.check_policy_plan_funding plan pools ⦃ verdict =>
      FundingVerdict pools.val (planDebits plan) [] verdict ⦄ := by
  rw [check_policy_plan_funding_eq plan pools hlegs hcap]
  simpa only [debitSlice, emptyFloors, Slice.from_val] using
    check_pool_funding_spec pools (debitSlice plan hcap.le) emptyFloors B hresources

theorem check_policy_plan_funding_iff (plan : policy_binding.PolicyPlanBinding)
    (pools : Slice certificate.CertPoolBalance) (B : Nat)
    (hlegs : plan.legs.val.length < Usize.max) (hcap : (planDebits plan).length < Usize.max)
    (hresources : FundingResources pools (debitSlice plan hcap.le) emptyFloors B) :
    policy_binding.check_policy_plan_funding plan pools ⦃ verdict =>
      (∃ value, verdict = .Established value) ↔ FundingAdmissible pools.val (planDebits plan) [] ⦄ := by
  refine spec_mono (check_policy_plan_funding_spec plan pools B hlegs hcap hresources) ?_
  intro verdict h
  exact funding_verdict_iff _ _ _ verdict h

theorem check_policy_plan_liquidity_spec (plan : policy_binding.PolicyPlanBinding)
    (resources : Slice liquidity.ResourceCapacity) (routes : Slice liquidity.RouteCapacity)
    (reserved : Slice liquidity.RouteUse) (B : Nat)
    (hlegs : plan.legs.val.length < Usize.max) (hcap : (planUses plan).length < Usize.max)
    (hdomain : Liquidity.InputDomain resources routes reserved (useSlice plan hcap.le) B) :
    policy_binding.check_policy_plan_liquidity plan resources routes reserved ⦃ verdict =>
      Liquidity.Accepted (Liquidity.AdmissionResult resources routes reserved (useSlice plan hcap.le) B) verdict ⦄ := by
  rw [check_policy_plan_liquidity_eq plan resources routes reserved hlegs hcap]
  exact Liquidity.check_shared_liquidity_spec resources routes reserved (useSlice plan hcap.le) B hdomain

end SemArb.Realization.PolicyPlan
