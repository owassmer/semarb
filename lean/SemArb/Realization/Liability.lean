import SemArb.Realization.Numbers

/-!
# Funding components under directed recourse

A vertex is a keeper pool at one evidence cut. A directed edge means that
using the source pool also requires coverage of the destination. The
checker consumes an authenticated graph, including possible recourse when
segregation has no warrant. It accepts exactly covered, closed subsets.
-/

set_option autoImplicit false
namespace SemArb.Realization.Liability

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact SemArb.Realization.Numbers

def Marked (mask : Slice Bool) (i : Nat) : Prop :=
  mask.val[i]? = some true

def Covered (included covered : Slice Bool) : Prop :=
  included.val.length = covered.val.length ∧
  ∀ i, i < included.val.length → Marked included i → Marked covered i

def ValidEdge (included : Slice Bool) (edge : conservation.LiabilityEdge) : Prop :=
  edge.pool.val < included.val.length ∧ edge.liable.val < included.val.length ∧
  (Marked included edge.pool.val → Marked included edge.liable.val)

def Closed (included covered : Slice Bool) (edges : Slice conservation.LiabilityEdge) : Prop :=
  Covered included covered ∧ ∀ edge ∈ edges.val, ValidEdge included edge

private theorem advance {P : Nat → Prop} {i : Nat}
    (h : ∀ j, j < i → P j) (hi : P i) : ∀ j, j < i + 1 → P j := by
  intro j hj
  by_cases he : j = i
  · exact he.symm ▸ hi
  · exact h j (by omega)

private theorem flag (s : Slice Bool) (i : Std.Usize) (h : i.val < s.val.length) :
    Marked s i.val ↔ s.val[i.val]'h = true := by
  simp [Marked, List.getElem?_eq_getElem h]

theorem covered_pools_spec (included covered : Slice Bool) :
    conservation.covered_pools included covered ⦃ b => b = true ↔ Covered included covered ⦄ := by
  unfold conservation.covered_pools Covered
  by_cases hlen : Slice.len included = Slice.len covered
  · have he : included.val.length = covered.val.length := by
      simpa [Slice.len] using congrArg UScalar.val hlen
    have hcap : included.val.length ≤ Usize.max := included.length_ineq
    simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, he.symm, true_and]
    unfold conservation.covered_pools_loop
    apply loop.spec_decr_nat
      (measure := fun i : Std.Usize => included.val.length - i.val)
      (inv := fun i : Std.Usize => i.val ≤ included.val.length ∧
        ∀ k, k < i.val → Marked included k → Marked covered k)
    · intro i ⟨hi, prior⟩
      unfold conservation.covered_pools_loop.body
      by_cases hlt : i < Slice.len included
      · rw [ite_eq_left hlt]
        have il : i.val < included.val.length := by simpa [Slice.len] using hlt
        have ic : i.val < covered.val.length := by omega
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec included i il)]
        simp only [ok_bind]
        by_cases usePool : included.val[i.val]'il = true
        case' pos =>
          rw [ite_eq_left usePool, eq_ok_of_spec_eq (Slice.index_usize_spec covered i ic)]
          simp only [ok_bind]
          by_cases good : covered.val[i.val]'ic = true
          case neg =>
            rw [ite_eq_right good, spec_ok]
            simp only [Bool.false_eq_true, false_iff]
            exact fun h => good ((flag covered i ic).mp
              (h _ il ((flag included i il).mpr usePool)))
          rw [ite_eq_left good]
        case' neg => rw [ite_eq_right usePool]
        all_goals
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro next hn
          have nv : next.val = i.val + 1 := by simpa using hn
          rw [spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          rw [nv]
          apply advance prior
          rw [flag included i il, flag covered i ic]
          grind
      · rw [ite_eq_right hlt, spec_ok]
        have last : i.val = included.val.length := by
          have : ¬ i.val < included.val.length := by simpa [Slice.len] using hlt
          omega
        exact ⟨fun _ => last ▸ prior, fun _ => rfl⟩
    · simp
  · have hn : included.val.length ≠ covered.val.length := fun h =>
      hlen (UScalar.eq_of_val_eq (by simpa [Slice.len] using h))
    simp [hlen, hn]

private def CheckAt (included : Slice Bool) (edges : Slice conservation.LiabilityEdge)
    (j : Nat) : Prop :=
  ∀ e, edges.val[j]? = some e → ValidEdge included e

private theorem edges_spec (included : Slice Bool) (edges : Slice conservation.LiabilityEdge) :
    conservation.liability_closed_loop included edges 0#usize ⦃ b =>
      b = true ↔ ∀ e ∈ edges.val, ValidEdge included e ⦄ := by
  have hcap : edges.val.length ≤ Usize.max := edges.length_ineq
  unfold conservation.liability_closed_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => edges.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ edges.val.length ∧
      ∀ j, j < i.val → CheckAt included edges j)
  · intro i ⟨hi, prior⟩
    unfold conservation.liability_closed_loop.body
    by_cases hlt : i < Slice.len edges
    · rw [ite_eq_left hlt]
      have il : i.val < edges.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec edges i il)]
      simp only [ok_bind]
      let e := edges.val[i.val]'il
      have fail (hn : ¬ ValidEdge included e) :
          ¬ ∀ edge ∈ edges.val, ValidEdge included edge :=
        fun hall => hn (hall _ (List.getElem_mem il))
      by_cases first : e.pool ≥ Slice.len included
      · rw [ite_eq_left first, spec_ok]
        simp only [Bool.false_eq_true, false_iff]
        exact fail (fun h => (not_lt_of_ge (show e.pool.val ≥ included.val.length from
          by simpa [Slice.len] using first)) h.1)
      rw [ite_eq_right first]
      by_cases second : e.liable ≥ Slice.len included
      · rw [ite_eq_left second, spec_ok]
        simp only [Bool.false_eq_true, false_iff]
        exact fail (fun h => (not_lt_of_ge (show e.liable.val ≥ included.val.length from
          by simpa [Slice.len] using second)) h.2.1)
      rw [ite_eq_right second]
      have a : e.pool.val < included.val.length := by simpa [Slice.len] using lt_of_not_ge first
      have b : e.liable.val < included.val.length := by simpa [Slice.len] using lt_of_not_ge second
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec included e.pool a)]
      simp only [ok_bind]
      by_cases selected : included.val[e.pool.val]'a = true
      case' pos =>
        rw [ite_eq_left selected, eq_ok_of_spec_eq (Slice.index_usize_spec included e.liable b)]
        simp only [ok_bind]
        by_cases liable : included.val[e.liable.val]'b = true
        case neg =>
          rw [ite_eq_right liable, spec_ok]
          simp only [Bool.false_eq_true, false_iff]
          exact fail (fun h => liable ((flag included e.liable b).mp
            (h.2.2 ((flag included e.pool a).mpr selected))))
        rw [ite_eq_left liable]
      case' neg => rw [ite_eq_right selected]
      all_goals
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hn
        have nv : next.val = i.val + 1 := by simpa using hn
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [nv]
        apply advance prior
        intro other ho
        have eq : other = e := (Option.some.inj
          ((List.getElem?_eq_getElem il).symm.trans ho)).symm
        rw [eq]
        refine ⟨a, b, ?_⟩
        rw [flag included e.pool a, flag included e.liable b]
        grind
    · rw [ite_eq_right hlt, spec_ok]
      have last : i.val = edges.val.length := by
        have : ¬ i.val < edges.val.length := by simpa [Slice.len] using hlt
        omega
      refine ⟨?_, fun _ => rfl⟩
      intro _ e he
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
      exact prior k (by omega) _ (List.getElem?_eq_getElem hk)
  · simp

theorem liability_closed_spec (included covered : Slice Bool) (edges : Slice conservation.LiabilityEdge) :
    conservation.liability_closed included covered edges ⦃ b =>
      b = true ↔ Closed included covered edges ⦄ := by
  unfold conservation.liability_closed Closed
  apply WP.spec_bind (covered_pools_spec included covered)
  intro b hb
  by_cases h : b = true
  · rw [ite_eq_left h, and_iff_right (hb.mp h)]
    exact edges_spec included edges
  · rw [ite_eq_right h, spec_ok]
    simp [mt hb.mpr h]

/-- Recourse can revisit a vertex. No path length or acyclicity premise is needed. -/
inductive Reaches (edges : Slice conservation.LiabilityEdge) (start : Nat) : Nat → Prop
  | here : Reaches edges start start
  | step (e : conservation.LiabilityEdge) (he : e ∈ edges.val)
      (prior : Reaches edges start e.pool.val) : Reaches edges start e.liable.val

theorem Closed.reachable_covered {included covered : Slice Bool}
    {edges : Slice conservation.LiabilityEdge} {start dest : Nat}
    (h : Closed included covered edges) (active : Marked included start)
    (path : Reaches edges start dest) : Marked included dest ∧ Marked covered dest := by
  have member : Marked included dest := by
    induction path with
    | here => exact active
    | step e he _ ih => exact (h.2 e he).2.2 ih
  have index : dest < included.val.length := by
    by_contra! ho
    unfold Marked at member
    rw [List.getElem?_eq_none ho] at member
    contradiction
  exact ⟨member, h.1.2 dest index member⟩

end SemArb.Realization.Liability
