import SemArb.Realization.LiquiditySums

/-! Identity and observation checks in the extracted liquidity inventory. -/

set_option autoImplicit false

namespace SemArb.Realization.Liquidity

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers

def Accepted {T : Type} (claim : T → Prop) : certificate.Verdict T → Prop
  | .Established checked => claim checked
  | .Rejected _ | .Refuted _ _ _ => True

def UniqueBefore {α : Type} (values : Slice α) (identity : α → Std.U64) (index : Nat) : Prop :=
  ∀ (i : Nat) (hi : i < values.val.length) (hindex : index < values.val.length),
    i < index → identity (values.val[i]'hi) ≠ identity (values.val[index]'hindex)

def DistinctIdentities {α : Type} (values : Slice α) (identity : α → Std.U64) : Prop :=
  ∀ index, index < values.val.length → UniqueBefore values identity index

private def newIdentityBody {α : Type} (values : Slice α) (identity : α → Std.U64)
    (index i : Std.Usize) : Result (ControlFlow Std.Usize Bool) := do
  if i < index then
    let earlier ← Slice.index_usize values i
    let current ← Slice.index_usize values index
    if identity earlier = identity current then ok (.done false)
    else
      let next ← i + 1#usize
      ok (.cont next)
  else ok (.done true)

private def newIdentity {α : Type} (values : Slice α) (identity : α → Std.U64)
    (index : Std.Usize) : Result Bool := loop (newIdentityBody values identity index) 0#usize

private theorem newIdentity_spec {α : Type} (values : Slice α) (identity : α → Std.U64)
    (index : Std.Usize) (hindex : index.val < values.val.length)
    (hlen : values.val.length < Usize.max) :
    newIdentity values identity index ⦃ accepted =>
      accepted = true ↔ UniqueBefore values identity index.val ⦄ := by
  unfold newIdentity
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => index.val - i.val)
    (inv := fun i : Std.Usize => i.val ≤ index.val ∧
      ∀ (j : Nat) (hj : j < values.val.length), j < i.val →
        identity (values.val[j]'hj) ≠ identity (values.val[index.val]'hindex))
  · intro i ⟨hile, hprefix⟩
    unfold newIdentityBody
    by_cases hi : i < index
    · rw [ite_eq_left hi]
      have hiv : i.val < index.val := by simpa using hi
      have hik : i.val < values.val.length := by omega
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec values i (by simpa [Slice.length] using hik)),
        eq_ok_of_spec_eq (Slice.index_usize_spec values index (by simpa [Slice.length] using hindex))]
      simp only [ok_bind]
      by_cases heq : identity (values.val[i.val]'hik) = identity (values.val[index.val]'hindex)
      · rw [ite_eq_left heq, spec_ok]
        simp only [Bool.false_eq_true, false_iff]
        exact fun h => h i.val hik hindex hiv heq
      · rw [ite_eq_right heq]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hn : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj hjnext
        by_cases hjold : j < i.val
        · exact hprefix j hj hjold
        · have hji : j = i.val := by omega
          subst j
          exact heq
    · rw [ite_eq_right hi, spec_ok]
      have hieq : i.val = index.val := by
        have : ¬ i.val < index.val := by simpa using hi
        omega
      constructor
      · intro _ j hj _ hjindex
        exact hprefix j hj (by omega)
      · intro _; rfl
  · simp

theorem resource_is_new_spec (resources : Slice liquidity.ResourceCapacity) (index : Std.Usize)
    (hindex : index.val < resources.val.length) (hlen : resources.val.length < Usize.max) :
    liquidity.resource_is_new resources index ⦃ accepted =>
      accepted = true ↔ UniqueBefore resources (·.id) index.val ⦄ := by
  unfold liquidity.resource_is_new liquidity.resource_is_new_loop
  change newIdentity resources (·.id) index ⦃ accepted =>
    accepted = true ↔ UniqueBefore resources (·.id) index.val ⦄
  exact newIdentity_spec resources (·.id) index hindex hlen

theorem route_is_new_spec (routes : Slice liquidity.RouteCapacity) (index : Std.Usize)
    (hindex : index.val < routes.val.length) (hlen : routes.val.length < Usize.max) :
    liquidity.route_is_new routes index ⦃ accepted =>
      accepted = true ↔ UniqueBefore routes (·.id) index.val ⦄ := by
  unfold liquidity.route_is_new liquidity.route_is_new_loop
  change newIdentity routes (·.id) index ⦃ accepted =>
    accepted = true ↔ UniqueBefore routes (·.id) index.val ⦄
  exact newIdentity_spec routes (·.id) index hindex hlen

def ResourceBinding (resources : Slice liquidity.ResourceCapacity)
    (route : liquidity.RouteCapacity) : Prop :=
  ∃ resource ∈ resources.val,
    resource.id = route.resource_id ∧ resource.source = route.source ∧
      resource.observation = route.observation

def UsesResolve (routes : Slice liquidity.RouteCapacity) (uses : Slice liquidity.RouteUse) : Prop :=
  ∀ use ∈ uses.val,
    0 ≤ absQ use.quantity ∧ ∃ route ∈ routes.val, route.id = use.route_id

def ResourceValid (resource : liquidity.ResourceCapacity) : Prop :=
  resource.id ≠ 0#u64 ∧ resource.source ≠ 0#u64 ∧ resource.observation ≠ 0#u64 ∧
    0 ≤ absQ resource.capacity

def RouteValid (resources : Slice liquidity.ResourceCapacity)
    (route : liquidity.RouteCapacity) : Prop :=
  route.id ≠ 0#u64 ∧ route.resource_id ≠ 0#u64 ∧ route.source ≠ 0#u64 ∧
    route.observation ≠ 0#u64 ∧ ResourceBinding resources route ∧
    0 < absQ route.units ∧ 0 ≤ absQ route.capacity

def ResourceInventory (resources : Slice liquidity.ResourceCapacity) : Prop :=
  DistinctIdentities resources (·.id) ∧ ∀ resource ∈ resources.val, ResourceValid resource

def RouteInventory (resources : Slice liquidity.ResourceCapacity)
    (routes : Slice liquidity.RouteCapacity) : Prop :=
  DistinctIdentities routes (·.id) ∧ ∀ route ∈ routes.val, RouteValid resources route

def RouteCapacities (routes : Slice liquidity.RouteCapacity)
    (reserved proposed : Slice liquidity.RouteUse) : Prop :=
  ∀ route ∈ routes.val, nativeQuantity reserved proposed route.id ≤ absQ route.capacity

def ResourceCapacities (resources : Slice liquidity.ResourceCapacity)
    (routes : Slice liquidity.RouteCapacity) (reserved proposed : Slice liquidity.RouteUse) : Prop :=
  ∀ resource ∈ resources.val,
    resourceQuantity routes reserved proposed resource.id ≤ absQ resource.capacity

def AdmissionClaim (resources : Slice liquidity.ResourceCapacity)
    (routes : Slice liquidity.RouteCapacity) (reserved proposed : Slice liquidity.RouteUse) : Prop :=
  ResourceInventory resources ∧ RouteInventory resources routes ∧
    UsesResolve routes reserved ∧ UsesResolve routes proposed ∧
    RouteCapacities routes reserved proposed ∧ ResourceCapacities resources routes reserved proposed

theorem resource_binding_spec (resources : Slice liquidity.ResourceCapacity)
    (route : liquidity.RouteCapacity) (hlen : resources.val.length < Usize.max) :
    liquidity.resource_binding resources route ⦃ accepted =>
      accepted = true → ResourceBinding resources route ⦄ := by
  unfold liquidity.resource_binding liquidity.resource_binding_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => resources.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ resources.val.length)
  · intro i hile
    unfold liquidity.resource_binding_loop.body
    by_cases hi : i < Slice.len resources
    · rw [ite_eq_left hi]
      have hir : i.val < resources.val.length := by simpa [Slice.len] using hi
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec resources i
        (by simpa [Slice.length] using hir))]
      simp only [ok_bind]
      by_cases hid : (resources.val[i.val]'hir).id = route.resource_id
      · rw [ite_eq_left hid]
        by_cases hs : (resources.val[i.val]'hir).source = route.source
        · rw [ite_eq_left hs, spec_ok]
          intro hobservation
          exact ⟨_, List.getElem_mem hir, hid, hs, by simpa using hobservation⟩
        · rw [ite_eq_right hs, spec_ok]; simp
      · rw [ite_eq_right hid]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hn : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        exact ⟨by omega, by omega⟩
    · rw [ite_eq_right hi, spec_ok]; simp
  · simp

theorem route_present_spec (routes : Slice liquidity.RouteCapacity) (route : Std.U64)
    (hlen : routes.val.length < Usize.max) :
    liquidity.route_present routes route ⦃ accepted =>
      accepted = true → ∃ native ∈ routes.val, native.id = route ⦄ := by
  unfold liquidity.route_present liquidity.route_present_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => routes.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ routes.val.length)
  · intro i hile
    unfold liquidity.route_present_loop.body
    by_cases hi : i < Slice.len routes
    · rw [ite_eq_left hi]
      have hir : i.val < routes.val.length := by simpa [Slice.len] using hi
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec routes i
        (by simpa [Slice.length] using hir))]
      simp only [ok_bind]
      by_cases hid : (routes.val[i.val]'hir).id = route
      · rw [ite_eq_left hid, spec_ok]
        exact fun _ => ⟨_, List.getElem_mem hir, hid⟩
      · rw [ite_eq_right hid]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hn : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        exact ⟨by omega, by omega⟩
    · rw [ite_eq_right hi, spec_ok]; simp
  · simp

theorem uses_resolve_spec (routes : Slice liquidity.RouteCapacity) (uses : Slice liquidity.RouteUse)
    (hrlen : routes.val.length < Usize.max) (hulen : uses.val.length < Usize.max)
    (hwf : ∀ use ∈ uses.val, QWF use.quantity) :
    liquidity.uses_resolve routes uses ⦃ accepted =>
      accepted = true → UsesResolve routes uses ⦄ := by
  unfold liquidity.uses_resolve liquidity.uses_resolve_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => uses.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ uses.val.length ∧
      ∀ (j : Nat) (hj : j < uses.val.length), j < i.val →
        0 ≤ absQ (uses.val[j]'hj).quantity ∧
          ∃ route ∈ routes.val, route.id = (uses.val[j]'hj).route_id)
  · intro i ⟨hile, hprefix⟩
    unfold liquidity.uses_resolve_loop.body
    by_cases hi : i < Slice.len uses
    · rw [ite_eq_left hi]
      have hiu : i.val < uses.val.length := by simpa [Slice.len] using hi
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec uses i (by simpa [Slice.length] using hiu))]
      simp only [ok_bind]
      apply WP.spec_bind (q_is_negative_spec _ (hwf _ (List.getElem_mem hiu)))
      intro negative hnegative
      by_cases hn : negative = true
      · rw [ite_eq_left hn, spec_ok]; simp
      · rw [ite_eq_right hn]
        apply WP.spec_bind (route_present_spec routes (uses.val[i.val]'hiu).route_id hrlen)
        intro present hpresent
        by_cases hp : present = true
        · rw [ite_eq_left hp]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hnv : next.val = i.val + 1 := by simpa using hnext
          rw [spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro j hj hjn
          by_cases hji : j < i.val
          · exact hprefix j hj hji
          · have hjeq : j = i.val := by omega
            subst j
            exact ⟨le_of_not_gt (fun h => hn (hnegative.mpr h)), hpresent hp⟩
        · rw [ite_eq_right hp, spec_ok]; simp
    · rw [ite_eq_right hi, spec_ok]
      have hieq : i.val = uses.val.length := by
        have : ¬ i.val < uses.val.length := by simpa [Slice.len] using hi
        omega
      intro _ use hmem
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
      subst use
      exact hprefix j hj (by omega)
  · simp

theorem check_resource_inventory_spec (resources : Slice liquidity.ResourceCapacity)
    (hlen : resources.val.length < Usize.max)
    (hwf : ∀ resource ∈ resources.val, QWF resource.capacity) :
    liquidity.check_resource_inventory resources ⦃ verdict =>
      Accepted (fun _ => ResourceInventory resources) verdict ⦄ := by
  unfold liquidity.check_resource_inventory liquidity.check_resource_inventory_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => resources.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ resources.val.length ∧
      ∀ (j : Nat) (hj : j < resources.val.length), j < i.val →
        UniqueBefore resources (·.id) j ∧ ResourceValid (resources.val[j]'hj))
  · intro i ⟨hile, hprefix⟩
    unfold liquidity.check_resource_inventory_loop.body
    by_cases hi : i < Slice.len resources
    · rw [ite_eq_left hi]
      have hir : i.val < resources.val.length := by simpa [Slice.len] using hi
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec resources i (by simpa [Slice.length] using hir))]
      simp only [ok_bind]
      by_cases hid : (resources.val[i.val]'hir).id = 0#u64
      · rw [ite_eq_left hid, spec_ok]; trivial
      · rw [ite_eq_right hid]
        by_cases hs : (resources.val[i.val]'hir).source = 0#u64
        · rw [ite_eq_left hs, spec_ok]; trivial
        · rw [ite_eq_right hs]
          by_cases ho : (resources.val[i.val]'hir).observation = 0#u64
          · rw [ite_eq_left ho, spec_ok]; trivial
          · rw [ite_eq_right ho]
            apply WP.spec_bind (resource_is_new_spec resources i hir hlen)
            intro fresh hfresh
            by_cases hf : fresh = true
            · rw [ite_eq_left hf]
              apply WP.spec_bind (q_is_negative_spec _ (hwf _ (List.getElem_mem hir)))
              intro negative hnegative
              by_cases hn : negative = true
              · rw [ite_eq_left hn, spec_ok]; trivial
              · rw [ite_eq_right hn]
                apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
                intro next hnext
                have hnv : next.val = i.val + 1 := by simpa using hnext
                rw [spec_ok]
                refine ⟨⟨by omega, ?_⟩, by omega⟩
                intro j hj hjn
                by_cases hji : j < i.val
                · exact hprefix j hj hji
                · have hjeq : j = i.val := by omega
                  subst j
                  exact ⟨hfresh.mp hf, hid, hs, ho, le_of_not_gt (fun h => hn (hnegative.mpr h))⟩
            · rw [ite_eq_right hf, spec_ok]; trivial
    · rw [ite_eq_right hi, spec_ok]
      have hieq : i.val = resources.val.length := by
        have : ¬ i.val < resources.val.length := by simpa [Slice.len] using hi
        omega
      constructor
      · intro j hj
        exact (hprefix j hj (by omega)).1
      · intro resource hmem
        obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
        subst resource
        exact (hprefix j hj (by omega)).2
  · simp

theorem check_route_inventory_spec (resources : Slice liquidity.ResourceCapacity)
    (routes : Slice liquidity.RouteCapacity)
    (hslen : resources.val.length < Usize.max) (hrlen : routes.val.length < Usize.max)
    (hwf : ∀ route ∈ routes.val, QWF route.units ∧ QWF route.capacity) :
    liquidity.check_route_inventory resources routes ⦃ verdict =>
      Accepted (fun _ => RouteInventory resources routes) verdict ⦄ := by
  unfold liquidity.check_route_inventory liquidity.check_route_inventory_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => routes.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ routes.val.length ∧
      ∀ (j : Nat) (hj : j < routes.val.length), j < i.val →
        UniqueBefore routes (·.id) j ∧ RouteValid resources (routes.val[j]'hj))
  · intro i ⟨hile, hprefix⟩
    unfold liquidity.check_route_inventory_loop.body
    by_cases hi : i < Slice.len routes
    · rw [ite_eq_left hi]
      have hir : i.val < routes.val.length := by simpa [Slice.len] using hi
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec routes i (by simpa [Slice.length] using hir))]
      simp only [ok_bind]
      by_cases hid : (routes.val[i.val]'hir).id = 0#u64
      · rw [ite_eq_left hid, spec_ok]; trivial
      · rw [ite_eq_right hid]
        by_cases hr : (routes.val[i.val]'hir).resource_id = 0#u64
        · rw [ite_eq_left hr, spec_ok]; trivial
        · rw [ite_eq_right hr]
          by_cases hs : (routes.val[i.val]'hir).source = 0#u64
          · rw [ite_eq_left hs, spec_ok]; trivial
          · rw [ite_eq_right hs]
            by_cases ho : (routes.val[i.val]'hir).observation = 0#u64
            · rw [ite_eq_left ho, spec_ok]; trivial
            · rw [ite_eq_right ho]
              apply WP.spec_bind (route_is_new_spec routes i hir hrlen)
              intro fresh hfresh
              by_cases hf : fresh = true
              · rw [ite_eq_left hf]
                apply WP.spec_bind (resource_binding_spec resources (routes.val[i.val]'hir) hslen)
                intro bound hbound
                by_cases hb : bound = true
                · rw [ite_eq_left hb]
                  have hw := hwf _ (List.getElem_mem hir)
                  apply WP.spec_bind (q_is_positive_spec _ hw.1)
                  intro positive hpositive
                  by_cases hp : positive = true
                  · rw [ite_eq_left hp]
                    apply WP.spec_bind (q_is_negative_spec _ hw.2)
                    intro negative hnegative
                    by_cases hn : negative = true
                    · rw [ite_eq_left hn, spec_ok]; trivial
                    · rw [ite_eq_right hn]
                      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
                      intro next hnext
                      have hnv : next.val = i.val + 1 := by simpa using hnext
                      rw [spec_ok]
                      refine ⟨⟨by omega, ?_⟩, by omega⟩
                      intro j hj hjn
                      by_cases hji : j < i.val
                      · exact hprefix j hj hji
                      · have hjeq : j = i.val := by omega
                        subst j
                        exact ⟨hfresh.mp hf, hid, hr, hs, ho, hbound hb,
                          hpositive.mp hp, le_of_not_gt (fun h => hn (hnegative.mpr h))⟩
                  · rw [ite_eq_right hp, spec_ok]; trivial
                · rw [ite_eq_right hb, spec_ok]; trivial
              · rw [ite_eq_right hf, spec_ok]; trivial
    · rw [ite_eq_right hi, spec_ok]
      have hieq : i.val = routes.val.length := by
        have : ¬ i.val < routes.val.length := by simpa [Slice.len] using hi
        omega
      constructor
      · intro j hj
        exact (hprefix j hj (by omega)).1
      · intro route hmem
        obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
        subst route
        exact (hprefix j hj (by omega)).2
  · simp

end SemArb.Realization.Liquidity
