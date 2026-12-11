import SemArb.Realization.Numbers
import SemArb.World.LiquidityRepresentation

/-! The extracted shared-liquidity arithmetic, in native route and underlying resource units.

`route_quantity` adds every appearance of a route, including appearances in distinct scopes.
`resource_quantity` adds the reserved and proposed native quantities, changes units once, and
sums over all representations of the same resource. Source fidelity and native execution
economics are separate premises; neither is inferred from this finite-sum identity.
-/

set_option autoImplicit false

namespace SemArb.Realization.Liquidity

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers
open scoped BigOperators

def useAt (uses : Slice liquidity.RouteUse) (i : Nat) : liquidity.RouteUse :=
  uses.val.getD i { route_id := 0#u64, quantity := .Zero }

def routeAt (routes : Slice liquidity.RouteCapacity) (i : Nat) : liquidity.RouteCapacity :=
  routes.val.getD i {
    id := 0#u64, resource_id := 0#u64, source := 0#u64, observation := 0#u64,
    units := .Zero, capacity := .Zero }

def resourceAt (resources : Slice liquidity.ResourceCapacity) (i : Nat) :
    liquidity.ResourceCapacity :=
  resources.val.getD i { id := 0#u64, source := 0#u64, observation := 0#u64, capacity := .Zero }

def routePrefix (uses : Slice liquidity.RouteUse) (route : Std.U64) (n : Nat) : ℚ :=
  ∑ i ∈ Finset.range n,
    if (useAt uses i).route_id = route then absQ (useAt uses i).quantity else 0

def routeQuantity (uses : Slice liquidity.RouteUse) (route : Std.U64) : ℚ :=
  routePrefix uses route uses.val.length

def nativeQuantity (reserved proposed : Slice liquidity.RouteUse) (route : Std.U64) : ℚ :=
  routeQuantity reserved route + routeQuantity proposed route

def resourcePrefix (routes : Slice liquidity.RouteCapacity)
    (reserved proposed : Slice liquidity.RouteUse) (resource : Std.U64) (n : Nat) : ℚ :=
  ∑ i ∈ Finset.range n,
    if (routeAt routes i).resource_id = resource then
      absQ (routeAt routes i).units * nativeQuantity reserved proposed (routeAt routes i).id
    else 0

def resourceQuantity (routes : Slice liquidity.RouteCapacity)
    (reserved proposed : Slice liquidity.RouteUse) (resource : Std.U64) : ℚ :=
  resourcePrefix routes reserved proposed resource routes.val.length

def UsesWF (uses : Slice liquidity.RouteUse) (B : Nat) : Prop :=
  ∀ use ∈ uses.val, QWF use.quantity ∧ qLimbs use.quantity ≤ B

def UseResources (uses : Slice liquidity.RouteUse) (B : Nat) : Prop :=
  uses.val.length < Usize.max ∧
    2 * ((uses.val.length + 1) * (B + 1)) + 4 < Usize.max

def nativeLimbBound (reserved proposed : Slice liquidity.RouteUse) (B : Nat) : Nat :=
  reserved.val.length * (B + 1) + proposed.val.length * (B + 1) + 1

def termLimbBound (reserved proposed : Slice liquidity.RouteUse) (B : Nat) : Nat :=
  B + nativeLimbBound reserved proposed B

theorem route_quantity_spec (uses : Slice liquidity.RouteUse) (route : Std.U64) (B : Nat)
    (hwf : UsesWF uses B) (hresources : UseResources uses B) :
    liquidity.route_quantity uses route ⦃ total =>
      absQ total = routeQuantity uses route ∧ QWF total ∧
        qLimbs total ≤ uses.val.length * (B + 1) ⦄ := by
  obtain ⟨hlen, hcap⟩ := hresources
  unfold liquidity.route_quantity
  apply WP.spec_bind q_zero_spec
  intro zero ⟨hz, hzwf, hzlimbs⟩
  unfold liquidity.route_quantity_loop
  apply loop.spec_decr_nat
    (measure := fun st : num.Q × Std.Usize => uses.val.length - st.2.val)
    (inv := fun st : num.Q × Std.Usize =>
      st.2.val ≤ uses.val.length ∧ QWF st.1 ∧
      absQ st.1 = routePrefix uses route st.2.val ∧
      qLimbs st.1 ≤ st.2.val * (B + 1))
  · rintro ⟨total, i⟩ ⟨hile, htwf, ht, htl⟩
    dsimp only at *
    unfold liquidity.route_quantity_loop.body
    by_cases hi : i < Slice.len uses
    · rw [ite_eq_left hi]
      have hit : i.val < uses.val.length := by simpa [Slice.len] using hi
      have hidx := eq_ok_of_spec_eq (Slice.index_usize_spec uses i
        (by simpa [Slice.length] using hit))
      rw [hidx]; simp only [ok_bind]
      have hat : useAt uses i.val = uses.val[i.val]'hit := List.getD_eq_getElem _ _ hit
      by_cases hid : (uses.val[i.val]'hit).route_id = route
      · rw [ite_eq_left hid]
        have hw := hwf _ (List.getElem_mem hit)
        have hm : (i.val + 1) * (B + 1) ≤ (uses.val.length + 1) * (B + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have hm' : (i.val + 1) * (B + 1) = i.val * (B + 1) + B + 1 := by ring
        apply WP.spec_bind (q_add_spec total (uses.val[i.val]'hit).quantity htwf hw.1 (by omega))
        intro next ⟨hn, hnwf, hnl⟩
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro j hj
        have hjv : j.val = i.val + 1 := by simpa using hj
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, hnwf, ?_, by rw [hjv]; omega⟩, by omega⟩
        rw [hjv, routePrefix, Finset.sum_range_succ]
        simpa only [routePrefix, hat, hid, ite_true] using hn.trans (congrArg₂ (· + ·) ht rfl)
      · rw [ite_eq_right hid]; simp only [ok_bind]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro j hj
        have hjv : j.val = i.val + 1 := by simpa using hj
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, htwf, ?_, ?_⟩, by omega⟩
        · rw [hjv, routePrefix, Finset.sum_range_succ]
          simpa only [hat, hid, ite_false, add_zero, routePrefix] using ht
        · rw [hjv, Nat.add_mul, Nat.one_mul]; omega
    · rw [ite_eq_right hi, spec_ok]
      have hieq : i.val = uses.val.length := by
        have : ¬ i.val < uses.val.length := by simpa [Slice.len] using hi
        omega
      exact ⟨by simpa [routeQuantity, hieq] using ht, htwf, by simpa [hieq] using htl⟩
  · exact ⟨by simp, hzwf, by simp [routePrefix, hz], by simp [hzlimbs]⟩

theorem resource_quantity_spec (routes : Slice liquidity.RouteCapacity)
    (reserved proposed : Slice liquidity.RouteUse) (resource : Std.U64) (B : Nat)
    (hroutes : ∀ route ∈ routes.val, QWF route.units ∧ qLimbs route.units ≤ B)
    (hreserved : UsesWF reserved B) (hproposed : UsesWF proposed B)
    (hrresources : UseResources reserved B) (hpresources : UseResources proposed B)
    (hlen : routes.val.length < Usize.max)
    (hcap : 2 * ((routes.val.length + 1) * (termLimbBound reserved proposed B + 1) +
        termLimbBound reserved proposed B + B + 2) + 4 < Usize.max) :
    liquidity.resource_quantity routes reserved proposed resource ⦃ total =>
      absQ total = resourceQuantity routes reserved proposed resource ∧ QWF total ∧
        qLimbs total ≤ routes.val.length * (termLimbBound reserved proposed B + 1) ⦄ := by
  unfold liquidity.resource_quantity
  apply WP.spec_bind q_zero_spec
  intro zero ⟨hz, hzwf, hzlimbs⟩
  unfold liquidity.resource_quantity_loop
  apply loop.spec_decr_nat
    (measure := fun st : num.Q × Std.Usize => routes.val.length - st.2.val)
    (inv := fun st : num.Q × Std.Usize =>
      st.2.val ≤ routes.val.length ∧ QWF st.1 ∧
      absQ st.1 = resourcePrefix routes reserved proposed resource st.2.val ∧
      qLimbs st.1 ≤ st.2.val * (termLimbBound reserved proposed B + 1))
  · rintro ⟨total, i⟩ ⟨hile, htwf, ht, htl⟩
    dsimp only at *
    unfold liquidity.resource_quantity_loop.body
    by_cases hi : i < Slice.len routes
    · rw [ite_eq_left hi]
      have hit : i.val < routes.val.length := by simpa [Slice.len] using hi
      have hidx := eq_ok_of_spec_eq (Slice.index_usize_spec routes i
        (by simpa [Slice.length] using hit))
      rw [hidx]; simp only [ok_bind]
      have hat : routeAt routes i.val = routes.val[i.val]'hit := List.getD_eq_getElem _ _ hit
      by_cases hid : (routes.val[i.val]'hit).resource_id = resource
      · rw [ite_eq_left hid]; simp only [Aeneas.Std.bind_assoc]
        apply WP.spec_bind (route_quantity_spec reserved (routes.val[i.val]'hit).id B
          hreserved hrresources)
        intro existing ⟨he, hewf, hel⟩
        apply WP.spec_bind (route_quantity_spec proposed (routes.val[i.val]'hit).id B
          hproposed hpresources)
        intro additional ⟨ha, hawf, hal⟩
        have hw := hroutes _ (List.getElem_mem hit)
        have hncap : 2 * (qLimbs existing + qLimbs additional) + 4 < Usize.max := by
          dsimp only [termLimbBound, nativeLimbBound] at hcap
          omega
        apply WP.spec_bind (q_add_spec existing additional hewf hawf hncap)
        intro native ⟨hn, hnwf, hnl⟩
        have hml : qLimbs (routes.val[i.val]'hit).units + qLimbs native ≤
            termLimbBound reserved proposed B := by
          dsimp only [termLimbBound, nativeLimbBound]; omega
        apply WP.spec_bind (q_mul_spec (routes.val[i.val]'hit).units native hw.1 hnwf (by omega))
        intro product ⟨hm, hmwf, hmlimbs⟩
        have hb : i.val * (termLimbBound reserved proposed B + 1) ≤
            (routes.val.length + 1) * (termLimbBound reserved proposed B + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        apply WP.spec_bind (q_add_spec total product htwf hmwf (by omega))
        intro next ⟨hnext, hnextwf, hnextl⟩
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro j hj
        have hjv : j.val = i.val + 1 := by simpa using hj
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, hnextwf, ?_, ?_⟩, by omega⟩
        · rw [hjv, resourcePrefix, Finset.sum_range_succ]
          simpa only [resourcePrefix, nativeQuantity, hat, hid, ite_true, hn, he, ha, hm, ht]
            using hnext
        · rw [hjv, Nat.add_mul, Nat.one_mul]; omega
      · rw [ite_eq_right hid]; simp only [ok_bind]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro j hj
        have hjv : j.val = i.val + 1 := by simpa using hj
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, htwf, ?_, ?_⟩, by omega⟩
        · rw [hjv, resourcePrefix, Finset.sum_range_succ]
          simpa only [hat, hid, ite_false, add_zero, resourcePrefix] using ht
        · rw [hjv, Nat.add_mul, Nat.one_mul]; omega
    · rw [ite_eq_right hi, spec_ok]
      have hieq : i.val = routes.val.length := by
        have : ¬ i.val < routes.val.length := by simpa [Slice.len] using hi
        omega
      exact ⟨by simpa [resourceQuantity, hieq] using ht, htwf, by simpa [hieq] using htl⟩
  · exact ⟨by simp, hzwf, by simp [resourcePrefix, hz], by simp [hzlimbs]⟩

end SemArb.Realization.Liquidity
