import SemArb.Realization.LiquidityIdentity

/-! The checked finite inventory realizes the world's shared-resource capacity model.

Native route decisions remain separate coordinates. This composition needs no assertion that
their fees, permissions, intermediate cash flows or execution probabilities are interchangeable.
-/

set_option autoImplicit false

namespace SemArb.Realization.Liquidity

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers
open scoped BigOperators

theorem routeQuantity_nonnegative (routes : Slice liquidity.RouteCapacity)
    (uses : Slice liquidity.RouteUse) (route : Std.U64) (huses : UsesResolve routes uses) :
    0 ≤ routeQuantity uses route := by
  unfold routeQuantity routePrefix
  apply Finset.sum_nonneg
  intro i hi
  have hi' : i < uses.val.length := Finset.mem_range.mp hi
  rw [useAt, List.getD_eq_getElem _ _ hi']
  split_ifs
  · exact (huses _ (List.getElem_mem hi')).1
  · exact le_rfl

def representation (resources : Slice liquidity.ResourceCapacity)
    (routes : Slice liquidity.RouteCapacity) (h : RouteInventory resources routes) :
    SemArb.World.LiquidityRepresentation.Representation (Fin routes.val.length) Std.U64 where
  resource := fun q => (routeAt routes q.val).resource_id
  units := fun q => absQ (routeAt routes q.val).units
  units_pos := by
    intro q
    rw [routeAt, List.getD_eq_getElem _ _ q.isLt]
    exact (h.2 _ (List.getElem_mem q.isLt)).2.2.2.2.2.1

theorem resourceQuantity_eq_aggregate (resources : Slice liquidity.ResourceCapacity)
    (routes : Slice liquidity.RouteCapacity) (reserved proposed : Slice liquidity.RouteUse)
    (h : RouteInventory resources routes) (resource : Std.U64) :
    resourceQuantity routes reserved proposed resource =
      SemArb.World.LiquidityRepresentation.aggregate (representation resources routes h)
        (fun q => nativeQuantity reserved proposed (routeAt routes q.val).id) resource := by
  unfold resourceQuantity resourcePrefix SemArb.World.LiquidityRepresentation.aggregate representation
  exact (Fin.sum_univ_eq_sum_range
    (fun i => if (routeAt routes i).resource_id = resource then
      absQ (routeAt routes i).units * nativeQuantity reserved proposed (routeAt routes i).id
      else 0) routes.val.length).symm

/-- One source-bound capacity constrains the sum over *all* native representations and
outstanding reservations. The capacity function merely names the accepted finite inventory's
coordinates; unused names may be assigned any nonnegative capacity. -/
theorem admission_within_capacity (resources : Slice liquidity.ResourceCapacity)
    (routes : Slice liquidity.RouteCapacity) (reserved proposed : Slice liquidity.RouteUse)
    (h : AdmissionClaim resources routes reserved proposed)
    (capacity : Std.U64 → ℚ) (hcapacity : ∀ resource ∈ resources.val,
      capacity resource.id = absQ resource.capacity)
    (hnonnegative : ∀ resource, 0 ≤ capacity resource) :
    SemArb.World.LiquidityRepresentation.WithinCapacity (representation resources routes h.2.1) capacity
      (fun q => nativeQuantity reserved proposed (routeAt routes q.val).id) := by
  constructor
  · intro q
    exact add_nonneg
      (routeQuantity_nonnegative routes reserved _ h.2.2.1)
      (routeQuantity_nonnegative routes proposed _ h.2.2.2.1)
  · intro resource
    rw [← resourceQuantity_eq_aggregate resources routes reserved proposed h.2.1 resource]
    by_cases hex : ∃ observed ∈ resources.val, observed.id = resource
    · obtain ⟨observed, hmem, hid⟩ := hex
      rw [← hid, hcapacity observed hmem]
      exact h.2.2.2.2.2 observed hmem
    · have hzero : resourceQuantity routes reserved proposed resource = 0 := by
        unfold resourceQuantity resourcePrefix
        apply Finset.sum_eq_zero
        intro i hi
        have hi' : i < routes.val.length := Finset.mem_range.mp hi
        have hr := h.2.1.2 _ (List.getElem_mem hi')
        have hb := hr.2.2.2.2.1
        obtain ⟨observed, hmem, hid, _⟩ := hb
        have hne : (routeAt routes i).resource_id ≠ resource := by
          rw [routeAt, List.getD_eq_getElem _ _ hi']
          intro heq
          exact hex ⟨observed, hmem, hid.trans heq⟩
        simp only [hne, ite_false]
      rw [hzero]
      exact hnonnegative resource

end SemArb.Realization.Liquidity
