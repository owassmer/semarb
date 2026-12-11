import SemArb.Realization.LiquiditySemantics
import SemArb.Realization.GrowthLinear

/-! Acceptance of the actual extracted shared-liquidity verifier.

The hypotheses below concern canonical rational representation, machine indices and arithmetic
storage. Distinct identities, exact source-observation bindings, positive conversions, resolved
nonnegative uses and every capacity inequality are conclusions of executable admission.
-/

set_option autoImplicit false

namespace SemArb.Realization.Liquidity

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.GrowthLinear

def resourceLimbBound (routes : Slice liquidity.RouteCapacity)
    (reserved proposed : Slice liquidity.RouteUse) (B : Nat) : Nat :=
  routes.val.length * (termLimbBound reserved proposed B + 1)

structure InputDomain (resources : Slice liquidity.ResourceCapacity)
    (routes : Slice liquidity.RouteCapacity) (reserved proposed : Slice liquidity.RouteUse)
    (B : Nat) : Prop where
  resources_length : resources.val.length < Usize.max
  routes_length : routes.val.length < Usize.max
  resources_wf : ∀ resource ∈ resources.val,
    QWF resource.capacity ∧ qLimbs resource.capacity ≤ B
  routes_wf : ∀ route ∈ routes.val,
    (QWF route.units ∧ qLimbs route.units ≤ B) ∧
      (QWF route.capacity ∧ qLimbs route.capacity ≤ B)
  reserved_wf : UsesWF reserved B
  proposed_wf : UsesWF proposed B
  reserved_resources : UseResources reserved B
  proposed_resources : UseResources proposed B
  arithmetic : 2 * ((routes.val.length + 1) * (termLimbBound reserved proposed B + 1) +
    termLimbBound reserved proposed B + B + 2) + 4 < Usize.max

theorem native_arithmetic_bound (resources : Slice liquidity.ResourceCapacity)
    (routes : Slice liquidity.RouteCapacity) (reserved proposed : Slice liquidity.RouteUse)
    (B : Nat) (h : InputDomain resources routes reserved proposed B) :
    2 * (nativeLimbBound reserved proposed B + B) + 4 < Usize.max := by
  have hc := h.arithmetic
  dsimp only [termLimbBound] at hc
  omega

theorem resource_arithmetic_bound (resources : Slice liquidity.ResourceCapacity)
    (routes : Slice liquidity.RouteCapacity) (reserved proposed : Slice liquidity.RouteUse)
    (B : Nat) (h : InputDomain resources routes reserved proposed B) :
    2 * (resourceLimbBound routes reserved proposed B + B) + 4 < Usize.max := by
  have hc := h.arithmetic
  have hm : routes.val.length * (termLimbBound reserved proposed B + 1) ≤
      (routes.val.length + 1) * (termLimbBound reserved proposed B + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  dsimp only [resourceLimbBound]
  omega

def RouteResult (routes : Slice liquidity.RouteCapacity)
    (reserved proposed : Slice liquidity.RouteUse) (B : Nat) (values : alloc.vec.Vec num.Q) : Prop :=
  RouteCapacities routes reserved proposed ∧
    VectorResult values routes.val.length
      (fun i => nativeQuantity reserved proposed (routeAt routes i).id)
      (nativeLimbBound reserved proposed B)

def ResourceResult (resources : Slice liquidity.ResourceCapacity)
    (routes : Slice liquidity.RouteCapacity) (reserved proposed : Slice liquidity.RouteUse)
    (B : Nat) (values : alloc.vec.Vec num.Q) : Prop :=
  ResourceCapacities resources routes reserved proposed ∧
    VectorResult values resources.val.length
      (fun i => resourceQuantity routes reserved proposed (resourceAt resources i).id)
      (resourceLimbBound routes reserved proposed B)

theorem check_route_capacities_spec (resources : Slice liquidity.ResourceCapacity)
    (routes : Slice liquidity.RouteCapacity) (reserved proposed : Slice liquidity.RouteUse)
    (B : Nat) (h : InputDomain resources routes reserved proposed B) :
    liquidity.check_route_capacities routes reserved proposed ⦃ verdict =>
      Accepted (RouteResult routes reserved proposed B) verdict ⦄ := by
  have hc := native_arithmetic_bound resources routes reserved proposed B h
  unfold liquidity.check_route_capacities liquidity.check_route_capacities_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec num.Q × Std.Usize => routes.val.length - st.2.val)
    (inv := fun st : alloc.vec.Vec num.Q × Std.Usize =>
      st.2.val ≤ routes.val.length ∧
      VectorResult st.1 st.2.val
        (fun i => nativeQuantity reserved proposed (routeAt routes i).id)
        (nativeLimbBound reserved proposed B) ∧
      ∀ (j : Nat) (hj : j < routes.val.length), j < st.2.val →
        nativeQuantity reserved proposed (routes.val[j]'hj).id ≤ absQ (routes.val[j]'hj).capacity)
  · rintro ⟨values, i⟩ ⟨hile, hvalues, hprefix⟩
    dsimp only at *
    unfold liquidity.check_route_capacities_loop.body
    by_cases hi : i < Slice.len routes
    · rw [ite_eq_left hi]
      have hir : i.val < routes.val.length := by simpa [Slice.len] using hi
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec routes i (by simpa [Slice.length] using hir))]
      simp only [ok_bind]
      apply WP.spec_bind (route_quantity_spec reserved (routes.val[i.val]'hir).id B
        h.reserved_wf h.reserved_resources)
      intro existing ⟨he, hewf, hel⟩
      apply WP.spec_bind (route_quantity_spec proposed (routes.val[i.val]'hir).id B
        h.proposed_wf h.proposed_resources)
      intro additional ⟨ha, hawf, hal⟩
      have hc' := hc
      dsimp only [nativeLimbBound] at hc'
      apply WP.spec_bind (q_add_spec existing additional hewf hawf (by omega))
      intro used ⟨hu, huwf, hul⟩
      have hul' : qLimbs used ≤ nativeLimbBound reserved proposed B := by
        dsimp only [nativeLimbBound]; omega
      have huv : absQ used = nativeQuantity reserved proposed (routes.val[i.val]'hir).id := by
        simpa only [nativeQuantity, he, ha] using hu
      have hw := (h.routes_wf _ (List.getElem_mem hir)).2
      apply WP.spec_bind (q_compare_spec used (routes.val[i.val]'hir).capacity huwf hw.1 (by omega))
      intro comparison hcomparison
      cases comparison with
      | Greater =>
        dsimp only
        apply WP.spec_bind (q_sub_spec used (routes.val[i.val]'hir).capacity huwf hw.1 (by omega))
        intro violation _
        rw [spec_ok]; trivial
      | Less =>
        dsimp only
        have hle : nativeQuantity reserved proposed (routes.val[i.val]'hir).id ≤
            absQ (routes.val[i.val]'hir).capacity := by
          rw [← huv]; exact le_of_lt hcomparison
        have hvlen := hvalues.1
        apply WP.spec_bind (alloc.vec.Vec.push_spec values used (by have := h.routes_length; omega))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by have := h.routes_length; simp; omega))
        intro j hj
        have hjv : j.val = i.val + 1 := by simpa using hj
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [hjv]
          apply vectorResult_append values next used i.val _ _ hvalues hnext huwf hul'
          simpa only [routeAt, List.getD_eq_getElem _ _ hir] using huv
        · intro k hk hkj
          by_cases hki : k < i.val
          · exact hprefix k hk hki
          · have hkeq : k = i.val := by omega
            subst k
            exact hle
      | Equal =>
        dsimp only
        have hle : nativeQuantity reserved proposed (routes.val[i.val]'hir).id ≤
            absQ (routes.val[i.val]'hir).capacity := by
          rw [← huv]; exact le_of_eq hcomparison
        have hvlen := hvalues.1
        apply WP.spec_bind (alloc.vec.Vec.push_spec values used (by have := h.routes_length; omega))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by have := h.routes_length; simp; omega))
        intro j hj
        have hjv : j.val = i.val + 1 := by simpa using hj
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [hjv]
          apply vectorResult_append values next used i.val _ _ hvalues hnext huwf hul'
          simpa only [routeAt, List.getD_eq_getElem _ _ hir] using huv
        · intro k hk hkj
          by_cases hki : k < i.val
          · exact hprefix k hk hki
          · have hkeq : k = i.val := by omega
            subst k
            exact hle
    · rw [ite_eq_right hi, spec_ok]
      have hieq : i.val = routes.val.length := by
        have : ¬ i.val < routes.val.length := by simpa [Slice.len] using hi
        omega
      constructor
      · intro route hmem
        obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
        subst route
        exact hprefix j hj (by omega)
      · simpa only [hieq] using hvalues
  · exact ⟨by simp, vectorResult_empty _ _, by simp⟩

theorem check_resource_capacities_spec (resources : Slice liquidity.ResourceCapacity)
    (routes : Slice liquidity.RouteCapacity) (reserved proposed : Slice liquidity.RouteUse)
    (B : Nat) (h : InputDomain resources routes reserved proposed B) :
    liquidity.check_resource_capacities resources routes reserved proposed ⦃ verdict =>
      Accepted (ResourceResult resources routes reserved proposed B) verdict ⦄ := by
  have hc := resource_arithmetic_bound resources routes reserved proposed B h
  unfold liquidity.check_resource_capacities liquidity.check_resource_capacities_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec num.Q × Std.Usize => resources.val.length - st.2.val)
    (inv := fun st : alloc.vec.Vec num.Q × Std.Usize =>
      st.2.val ≤ resources.val.length ∧
      VectorResult st.1 st.2.val
        (fun i => resourceQuantity routes reserved proposed (resourceAt resources i).id)
        (resourceLimbBound routes reserved proposed B) ∧
      ∀ (j : Nat) (hj : j < resources.val.length), j < st.2.val →
        resourceQuantity routes reserved proposed (resources.val[j]'hj).id ≤
          absQ (resources.val[j]'hj).capacity)
  · rintro ⟨values, i⟩ ⟨hile, hvalues, hprefix⟩
    dsimp only at *
    unfold liquidity.check_resource_capacities_loop.body
    by_cases hi : i < Slice.len resources
    · rw [ite_eq_left hi]
      have hir : i.val < resources.val.length := by simpa [Slice.len] using hi
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec resources i (by simpa [Slice.length] using hir))]
      simp only [ok_bind]
      apply WP.spec_bind (resource_quantity_spec routes reserved proposed (resources.val[i.val]'hir).id B
        (fun route hmem => (h.routes_wf route hmem).1) h.reserved_wf h.proposed_wf
        h.reserved_resources h.proposed_resources h.routes_length h.arithmetic)
      intro used ⟨hu, huwf, hul⟩
      have hul' : qLimbs used ≤ resourceLimbBound routes reserved proposed B := hul
      have hw := h.resources_wf _ (List.getElem_mem hir)
      apply WP.spec_bind (q_compare_spec used (resources.val[i.val]'hir).capacity huwf hw.1 (by omega))
      intro comparison hcomparison
      cases comparison with
      | Greater =>
        dsimp only
        apply WP.spec_bind (q_sub_spec used (resources.val[i.val]'hir).capacity huwf hw.1 (by omega))
        intro violation _
        rw [spec_ok]; trivial
      | Less =>
        dsimp only
        have hle : resourceQuantity routes reserved proposed (resources.val[i.val]'hir).id ≤
            absQ (resources.val[i.val]'hir).capacity := by
          rw [← hu]; exact le_of_lt hcomparison
        have hvlen := hvalues.1
        apply WP.spec_bind (alloc.vec.Vec.push_spec values used (by have := h.resources_length; omega))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by have := h.resources_length; simp; omega))
        intro j hj
        have hjv : j.val = i.val + 1 := by simpa using hj
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [hjv]
          apply vectorResult_append values next used i.val _ _ hvalues hnext huwf hul'
          simpa only [resourceAt, List.getD_eq_getElem _ _ hir] using hu
        · intro k hk hkj
          by_cases hki : k < i.val
          · exact hprefix k hk hki
          · have hkeq : k = i.val := by omega
            subst k
            exact hle
      | Equal =>
        dsimp only
        have hle : resourceQuantity routes reserved proposed (resources.val[i.val]'hir).id ≤
            absQ (resources.val[i.val]'hir).capacity := by
          rw [← hu]; exact le_of_eq hcomparison
        have hvlen := hvalues.1
        apply WP.spec_bind (alloc.vec.Vec.push_spec values used (by have := h.resources_length; omega))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by have := h.resources_length; simp; omega))
        intro j hj
        have hjv : j.val = i.val + 1 := by simpa using hj
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [hjv]
          apply vectorResult_append values next used i.val _ _ hvalues hnext huwf hul'
          simpa only [resourceAt, List.getD_eq_getElem _ _ hir] using hu
        · intro k hk hkj
          by_cases hki : k < i.val
          · exact hprefix k hk hki
          · have hkeq : k = i.val := by omega
            subst k
            exact hle
    · rw [ite_eq_right hi, spec_ok]
      have hieq : i.val = resources.val.length := by
        have : ¬ i.val < resources.val.length := by simpa [Slice.len] using hi
        omega
      constructor
      · intro resource hmem
        obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
        subst resource
        exact hprefix j hj (by omega)
      · simpa only [hieq] using hvalues
  · exact ⟨by simp, vectorResult_empty _ _, by simp⟩

def AdmissionResult (resources : Slice liquidity.ResourceCapacity)
    (routes : Slice liquidity.RouteCapacity) (reserved proposed : Slice liquidity.RouteUse)
    (B : Nat) (checked : liquidity.LiquidityAdmission) : Prop :=
  AdmissionClaim resources routes reserved proposed ∧
    RouteResult routes reserved proposed B checked.route_used ∧
    ResourceResult resources routes reserved proposed B checked.resource_used

/-- Successful machine admission establishes the complete source-bound inventory, exact native
and converted totals, and both capacity systems across reserved and proposed uses together. -/
theorem check_shared_liquidity_spec (resources : Slice liquidity.ResourceCapacity)
    (routes : Slice liquidity.RouteCapacity) (reserved proposed : Slice liquidity.RouteUse)
    (B : Nat) (h : InputDomain resources routes reserved proposed B) :
    liquidity.check_shared_liquidity resources routes reserved proposed ⦃ verdict =>
      Accepted (AdmissionResult resources routes reserved proposed B) verdict ⦄ := by
  unfold liquidity.check_shared_liquidity
  apply WP.spec_bind (check_resource_inventory_spec resources h.resources_length
    (fun resource hmem => (h.resources_wf resource hmem).1))
  intro resource_verdict hresources
  cases resource_verdict with
  | Refuted _ _ _ | Rejected _ => simp [Accepted]
  | Established _ =>
    dsimp only
    apply WP.spec_bind (check_route_inventory_spec resources routes h.resources_length h.routes_length
      (fun route hmem => ⟨(h.routes_wf route hmem).1.1, (h.routes_wf route hmem).2.1⟩))
    intro route_verdict hroutes
    cases route_verdict with
    | Refuted _ _ _ | Rejected _ => simp [Accepted]
    | Established _ =>
      dsimp only
      apply WP.spec_bind (uses_resolve_spec routes reserved h.routes_length h.reserved_resources.1
        (fun use hmem => (h.reserved_wf use hmem).1))
      intro reserved_ok hreserved
      by_cases hr : reserved_ok = true
      · rw [ite_eq_left hr]
        apply WP.spec_bind (uses_resolve_spec routes proposed h.routes_length h.proposed_resources.1
          (fun use hmem => (h.proposed_wf use hmem).1))
        intro proposed_ok hproposed
        by_cases hp : proposed_ok = true
        · rw [ite_eq_left hp]
          apply WP.spec_bind (check_route_capacities_spec resources routes reserved proposed B h)
          intro route_capacity hroutecap
          cases route_capacity with
          | Refuted _ _ _ | Rejected _ => simp [Accepted]
          | Established route_used =>
            dsimp only
            apply WP.spec_bind (check_resource_capacities_spec resources routes reserved proposed B h)
            intro resource_capacity hresourcecap
            cases resource_capacity with
            | Refuted _ _ _ | Rejected _ => simp [Accepted]
            | Established resource_used =>
              rw [spec_ok]
              exact ⟨⟨hresources, hroutes, hreserved hr, hproposed hp,
                hroutecap.1, hresourcecap.1⟩, hroutecap, hresourcecap⟩
        · rw [ite_eq_right hp, spec_ok]; trivial
      · rw [ite_eq_right hr, spec_ok]; trivial

/-- Direct composition from success of the extracted Rust checker to the world's capacity
predicate. No cash equivalence, route substitution or synchronized independent venues is assumed. -/
theorem check_shared_liquidity_establishes_world_capacity
    (resources : Slice liquidity.ResourceCapacity) (routes : Slice liquidity.RouteCapacity)
    (reserved proposed : Slice liquidity.RouteUse) (B : Nat)
    (h : InputDomain resources routes reserved proposed B) (checked : liquidity.LiquidityAdmission)
    (hchecked : liquidity.check_shared_liquidity resources routes reserved proposed =
      ok (.Established checked))
    (capacity : Std.U64 → ℚ) (hcapacity : ∀ resource ∈ resources.val,
      capacity resource.id = absQ resource.capacity)
    (hnonnegative : ∀ resource, 0 ≤ capacity resource) :
    ∃ accepted : AdmissionClaim resources routes reserved proposed,
      SemArb.World.LiquidityRepresentation.WithinCapacity
        (representation resources routes accepted.2.1) capacity
        (fun q => nativeQuantity reserved proposed (routeAt routes q.val).id) := by
  have hs := check_shared_liquidity_spec resources routes reserved proposed B h
  rw [hchecked, spec_ok] at hs
  exact ⟨hs.1, admission_within_capacity resources routes reserved proposed hs.1
    capacity hcapacity hnonnegative⟩

/-- A duplicated display cannot license oversubscribing its underlying resource, even when
every native route individually has enough depth. Existing reservations participate in the
same inequality, so splitting the proposal across semantic scopes does not evade it. -/
theorem oversubscribed_resource_not_established
    (resources : Slice liquidity.ResourceCapacity) (routes : Slice liquidity.RouteCapacity)
    (reserved proposed : Slice liquidity.RouteUse) (B : Nat)
    (h : InputDomain resources routes reserved proposed B) (checked : liquidity.LiquidityAdmission)
    (resource : liquidity.ResourceCapacity) (hmem : resource ∈ resources.val)
    (hover : absQ resource.capacity < resourceQuantity routes reserved proposed resource.id) :
    liquidity.check_shared_liquidity resources routes reserved proposed ≠
      ok (.Established checked) := by
  intro hchecked
  have hs := check_shared_liquidity_spec resources routes reserved proposed B h
  rw [hchecked, spec_ok] at hs
  exact (not_lt_of_ge (hs.1.2.2.2.2.2 resource hmem)) hover

/-- An alternative lacking the authoritative source observation cannot be smuggled into an
otherwise numerically feasible inventory, including when its proposed quantity is zero. -/
theorem unbound_route_not_established
    (resources : Slice liquidity.ResourceCapacity) (routes : Slice liquidity.RouteCapacity)
    (reserved proposed : Slice liquidity.RouteUse) (B : Nat)
    (h : InputDomain resources routes reserved proposed B) (checked : liquidity.LiquidityAdmission)
    (route : liquidity.RouteCapacity) (hmem : route ∈ routes.val)
    (hunbound : ¬ ResourceBinding resources route) :
    liquidity.check_shared_liquidity resources routes reserved proposed ≠
      ok (.Established checked) := by
  intro hchecked
  have hs := check_shared_liquidity_spec resources routes reserved proposed B h
  rw [hchecked, spec_ok] at hs
  exact hunbound (hs.1.2.1.2 route hmem).2.2.2.2.1

end SemArb.Realization.Liquidity
