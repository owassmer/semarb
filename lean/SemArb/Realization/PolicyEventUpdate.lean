import SemArb.Realization.PolicyEvent

/-! Refinement of the actual source-event substitution and retained posting increments. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace SemArb.Realization.PolicyEventUpdate

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyEvent
open scoped BigOperators

def IdentityVector (output : alloc.vec.Vec Expression) (count : Nat) : Prop :=
  output.val.length = count ∧ InputsWF output.val ∧
    (∀ (coordinate : Std.Usize) (hc : coordinate.val < output.val.length),
      output.val[coordinate.val]'hc = .Input coordinate) ∧
    ∀ B, ∀ expression ∈ output.val, expressionCost B expression = B + 1

theorem identity_substitution_spec (dimension : Std.Usize) (hdim : dimension.val < Usize.max) :
    policy_invariant.event_update_loop0 dimension (alloc.vec.Vec.new Expression) 0#usize
      ⦃ output => IdentityVector output dimension.val ⦄ := by
  unfold policy_invariant.event_update_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Expression × Std.Usize => dimension.val - s.2.val)
    (inv := fun s : alloc.vec.Vec Expression × Std.Usize => s.2.val ≤ dimension.val ∧ IdentityVector s.1 s.2.val)
  · rintro ⟨current, i⟩ ⟨hile, hcurrent⟩
    dsimp only at *
    unfold policy_invariant.event_update_loop0.body
    by_cases hlt : i < dimension
    · rw [ite_eq_left hlt]
      have hi : i.val < dimension.val := hlt
      apply WP.spec_bind (alloc.vec.Vec.push_spec current (.Input i) (by have := hcurrent.1; omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro i1 hi1
      have hi1v : i1.val = i.val + 1 := by simpa using hi1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_, ?_, ?_, ?_⟩, by omega⟩
      · simp [hnext, hcurrent.1, hi1v]
      · intro expression hmember
        rw [hnext] at hmember
        rcases List.mem_append.mp hmember with hbefore | hlast
        · exact hcurrent.2.1 expression hbefore
        · simp only [List.mem_singleton] at hlast
          subst expression
          trivial
      · intro coordinate hc
        have hcn : coordinate.val < i.val + 1 := by simpa [hnext, hcurrent.1] using hc
        by_cases heq : coordinate.val = i.val
        · have hci : coordinate = i := UScalar.eq_of_val_eq heq
          subst coordinate
          have hlast : next.val[i.val]'hc = .Input i := by simp [hnext, ← hcurrent.1]
          exact hlast
        · have hbefore : coordinate.val < current.val.length := by have := hcurrent.1; omega
          have hsame : next.val[coordinate.val]'hc = current.val[coordinate.val]'hbefore := by
            simp [hnext, List.getElem_append_left hbefore]
          rw [hsame]
          exact hcurrent.2.2.1 coordinate hbefore
      · intro B expression hmember
        rw [hnext] at hmember
        rcases List.mem_append.mp hmember with hbefore | hlast
        · exact hcurrent.2.2.2 B expression hbefore
        · simp only [List.mem_singleton] at hlast
          subst expression
          rfl
    · rw [ite_eq_right hlt, spec_ok]
      have hnot : ¬i.val < dimension.val := hlt
      have hend : i.val = dimension.val := by omega
      simpa only [hend] using hcurrent
  · simp [IdentityVector, InputsWF]

def inputSourceCost (B : Nat) (inputs : List Expression) : Nat :=
  ∑ j ∈ Finset.range inputs.length, expressionCost B (inputs.getD j (.Const .Zero))

theorem input_cost_le (B : Nat) (inputs : List Expression) (input : Expression)
    (hinput : input ∈ inputs) : expressionCost B input ≤ inputSourceCost B inputs + 1 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hinput
  have hle := Finset.single_le_sum (f := fun j => expressionCost B (inputs.getD j (.Const .Zero)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
  rw [List.getD_eq_getElem _ _ hj] at hle
  exact le_trans hle (Nat.le_succ _)

def postingSourceCost (B : Nat) (source : policy_operator.SymbolicPosting) : Nat :=
  expressionCost B source.occurs +
    expressionCost (inputSourceCost B source.inputs.val) source.term.expression + 3

theorem posting_source_cost (B : Nat) (source : policy_operator.SymbolicPosting) (output : Expression)
    (hposting : posting source = some output) : expressionCost B output ≤ postingSourceCost B source := by
  unfold posting at hposting
  split at hposting
  next hlen =>
    simp only [Option.map_eq_some_iff] at hposting
    rcases hposting with ⟨value, hvalue, rfl⟩
    have hcost := PolicySubstitution.substitute_cost source.term.expression source.inputs.val value B
      (inputSourceCost B source.inputs.val) (input_cost_le B source.inputs.val) hvalue
    simp only [expressionCost, qLimbs, postingSourceCost]
    omega
  next hlen => simp at hposting

def postingCostAt (B : Nat) (path : policy_operator.SymbolicPath) (j : Nat) : Nat :=
  if hj : j < path.postings.val.length then postingSourceCost B (path.postings.val[j]'hj) else 0

def deltaSourceCost (B : Nat) (path : policy_operator.SymbolicPath) (count : Nat) : Nat :=
  expressionCost B (.Const .Zero) + Finset.sum (Finset.range count) (fun j => postingCostAt B path j + 1)

def DeltaResult (path : policy_operator.SymbolicPath) (hwf : PathWF path) (count : Nat)
    (delta : Expression) : Prop :=
  Represents delta (nativeIncrement path hwf count) ∧
    ∀ B, expressionCost B delta ≤ deltaSourceCost B path count

theorem delta_zero (path : policy_operator.SymbolicPath) (hwf : PathWF path) :
    DeltaResult path hwf 0 (.Const .Zero) := by
  refine ⟨⟨by trivial, ?_⟩, ?_⟩
  · intro env
    simp [nativeIncrement, absScalarExpr, SemArb.World.ScalarExpr.eval, absQ]
  · intro B
    simp [deltaSourceCost]

theorem delta_extend (path : policy_operator.SymbolicPath) (hwf : PathWF path)
    (count : Nat) (hc : count < path.postings.val.length) (delta term : Expression)
    (hd : DeltaResult path hwf count delta)
    (ht : posting (path.postings.val[count]'hc) = some term) :
    DeltaResult path hwf (count + 1) (.Add delta term) := by
  have hs := posting_semantics _ (hwf.2 _ (List.getElem_mem hc)) term ht
  refine ⟨represents_congr _ _ _ (represents_add _ _ _ _ hd.1 hs.2) ?_, ?_⟩
  · intro env
    exact (nativeIncrement_succ path hwf count hc env).symm
  · intro B
    have hbefore := hd.2 B
    have hterm := posting_source_cost B _ term ht
    simp only [expressionCost]
    simp only [deltaSourceCost, Finset.sum_range_succ, postingCostAt, dite_eq_left hc] at *
    omega

/-- The extracted posting fold preserves occurrence predicates and evaluates all source
inputs in one original environment. The storage bound is derived from the source AST. -/
theorem event_delta_spec (path : policy_operator.SymbolicPath) (hwf : PathWF path)
    (hlen : path.postings.val.length < Usize.max) :
    policy_invariant.event_update_loop1_loop0 true path.postings (.Const .Zero) 0#usize
      ⦃ result => result.1 = true → DeltaResult path hwf path.postings.val.length result.2 ⦄ := by
  unfold policy_invariant.event_update_loop1_loop0
  apply loop.spec_decr_nat
    (measure := fun s : Bool × Expression × Std.Usize => path.postings.val.length - s.2.2.val)
    (inv := fun s : Bool × Expression × Std.Usize => s.2.2.val ≤ path.postings.val.length ∧
      (s.1 = true → DeltaResult path hwf s.2.2.val s.2.1))
  · rintro ⟨valid, delta, j⟩ ⟨hjle, hdelta⟩
    dsimp only at *
    unfold policy_invariant.event_update_loop1_loop0.body
    by_cases hlt : j < alloc.vec.Vec.len path.postings
    · rw [ite_eq_left hlt]
      have hj : j.val < path.postings.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [alloc.vec.Vec.index_slice_index,
          eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec path.postings j hj)]
        simp only [ok_bind]
        apply WP.spec_bind (posting_expression_spec _ (hwf.2 _ (List.getElem_mem hj)))
        intro result hresult
        cases result with
        | None =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by simp; omega))
          intro j1 hj1
          have hj1v : j1.val = j.val + 1 := by simpa using hj1
          rw [spec_ok]
          dsimp only
          exact ⟨⟨by omega, by simp⟩, by omega⟩
        | Some term =>
          simp only [add_expression_eq, ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by simp; omega))
          intro j1 hj1
          have hj1v : j1.val = j.val + 1 := by simpa using hj1
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro _
          simpa only [hj1v] using delta_extend path hwf j.val hj delta term (hdelta rfl) hresult.2.2
    · rw [ite_eq_right hlt, spec_ok]
      have hend : j.val = path.postings.val.length := by
        have : ¬j.val < path.postings.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend] using hdelta
  · exact ⟨by simp, fun _ => delta_zero path hwf⟩

def sourceDeltaCostAt (B : Nat) (transition : policy_operator.SymbolicTransition) (j : Nat) : Nat :=
  if hj : j < transition.coordinates.val.length then
    let path := transition.coordinates.val[j]'hj
    deltaSourceCost B path path.postings.val.length
  else 0

def updateSourceCost (B : Nat) (transition : policy_operator.SymbolicTransition) (count : Nat) : Nat :=
  B + 1 + Finset.sum (Finset.range count) (fun j => sourceDeltaCostAt B transition j + 1)

theorem updateSourceCost_succ (B : Nat) (transition : policy_operator.SymbolicTransition) (count : Nat) :
    updateSourceCost B transition (count + 1) =
      updateSourceCost B transition count + sourceDeltaCostAt B transition count + 1 := by
  simp only [updateSourceCost, Finset.sum_range_succ]
  omega

def SubstitutionsThrough (dimension : Std.Usize) (updated : List Std.Usize)
    (transition : policy_operator.SymbolicTransition) (hwf : TransitionWF transition)
    (count : Nat) (output : alloc.vec.Vec Expression) : Prop :=
  output.val.length = dimension.val ∧ InputsWF output.val ∧
    (∀ (coordinate : Std.Usize) (hc : coordinate.val < output.val.length),
      Represents (output.val[coordinate.val]'hc) (fun env => nativeNext updated transition hwf count env coordinate)) ∧
    ∀ B, ∀ expression ∈ output.val, expressionCost B expression ≤ updateSourceCost B transition count

theorem identity_substitutions (dimension : Std.Usize) (updated : List Std.Usize)
    (transition : policy_operator.SymbolicTransition) (hwf : TransitionWF transition)
    (output : alloc.vec.Vec Expression) (hidentity : IdentityVector output dimension.val) :
    SubstitutionsThrough dimension updated transition hwf 0 output := by
  refine ⟨hidentity.1, hidentity.2.1, ?_, ?_⟩
  · intro coordinate hc
    rw [hidentity.2.2.1 coordinate hc]
    refine ⟨by trivial, ?_⟩
    intro env
    exact (nativeNext_zero updated transition hwf env coordinate).symm
  · intro B expression hmember
    rw [hidentity.2.2.2 B expression hmember]
    simp [updateSourceCost]

theorem member_set {T : Type} (values : List T) (index : Nat) (added value : T)
    (hmember : value ∈ values.set index added) : value = added ∨ value ∈ values := by
  induction values generalizing index with
  | nil => simp at hmember
  | cons first rest ih =>
    cases index with
    | zero =>
      have h : value = added ∨ value ∈ rest := by simpa using hmember
      rcases h with heq | hrest
      · exact Or.inl heq
      · exact Or.inr (List.mem_cons_of_mem _ hrest)
    | succ index =>
      have h : value = first ∨ value ∈ rest.set index added := by simpa using hmember
      rcases h with heq | hrest
      · exact Or.inr (by simp [heq])
      · rcases ih index hrest with hadded | hbefore
        · exact Or.inl hadded
        · exact Or.inr (List.mem_cons_of_mem _ hbefore)

/-- Updating a coordinate uses its original source opening and original posting increment,
not the partially constructed successor environment. -/
theorem substitutions_extend (dimension : Std.Usize) (updated : Slice Std.Usize)
    (transition : policy_operator.SymbolicTransition) (hwf : TransitionWF transition)
    (hs : StatePrefix dimension updated updated.val.length) (count : Nat)
    (hc : count < updated.val.length) (hp : count < transition.coordinates.val.length)
    (coordinate : Std.Usize) (hcoordinate : updated.val.getD count 0#usize = coordinate)
    (output : alloc.vec.Vec Expression) (delta : Expression)
    (houtput : SubstitutionsThrough dimension updated.val transition hwf count output)
    (hdelta : DeltaResult (transition.coordinates.val[count]'hp) (hwf _ (List.getElem_mem hp))
      (transition.coordinates.val[count]'hp).postings.val.length delta) :
    SubstitutionsThrough dimension updated.val transition hwf (count + 1)
      (output.set coordinate (.Add (.Input coordinate) delta)) := by
  have hcoord : coordinate.val < dimension.val := by
    have hlt : coordinate < dimension := by simpa only [hcoordinate] using (hs count hc).1
    exact hlt
  have hidx : coordinate.val < output.val.length := by rw [houtput.1]; exact hcoord
  have hnewwf : ScalarExprWF (.Add (.Input coordinate) delta) := ⟨by trivial, hdelta.1.1⟩
  have hdelta' : Represents delta (nativeIncrementAt transition hwf count) :=
    represents_congr _ _ _ hdelta.1 (by intro env; simp [nativeIncrementAt, hp])
  refine ⟨by simpa [alloc.vec.Vec.set_val_eq] using houtput.1, ?_, ?_, ?_⟩
  · intro expression hmember
    simp only [alloc.vec.Vec.set_val_eq] at hmember
    rcases member_set output.val coordinate.val (.Add (.Input coordinate) delta) expression hmember with heq | hbefore
    · simpa only [heq] using hnewwf
    · exact houtput.2.1 expression hbefore
  · intro index hi
    have hib : index.val < output.val.length := by simpa [alloc.vec.Vec.set_val_eq] using hi
    by_cases heq : index = coordinate
    · subst index
      have hvalue : (output.set coordinate (.Add (.Input coordinate) delta)).val[coordinate.val]'hi =
          .Add (.Input coordinate) delta := by simp [alloc.vec.Vec.set_val_eq]
      rw [hvalue]
      apply represents_congr _ _ _ (represents_add (.Input coordinate) delta
        (fun env => env coordinate) (nativeIncrementAt transition hwf count)
        ⟨by trivial, fun _ => rfl⟩ hdelta')
      intro env
      rw [nativeNext_succ, hcoordinate, ite_eq_left rfl]
      have hbefore := nativeNext_before dimension updated transition hwf hs count hc env
      rw [hcoordinate] at hbefore
      rw [hbefore]
    · have hnev : coordinate.val ≠ index.val := fun hv => heq (UScalar.eq_of_val_eq hv.symm)
      have hvalue : (output.set coordinate (.Add (.Input coordinate) delta)).val[index.val]'hi =
          output.val[index.val]'hib := by simp [alloc.vec.Vec.set_val_eq, hnev]
      rw [hvalue]
      apply represents_congr _ _ _ (houtput.2.2.1 index hib)
      intro env
      rw [nativeNext_succ, hcoordinate, ite_eq_right (Ne.symm heq), add_zero]
  · intro B expression hmember
    simp only [alloc.vec.Vec.set_val_eq] at hmember
    rcases member_set output.val coordinate.val (.Add (.Input coordinate) delta) expression hmember with heq | hbefore
    · subst expression
      have hdeltaCost := hdelta.2 B
      have hbase : B + 1 ≤ updateSourceCost B transition count := by unfold updateSourceCost; omega
      rw [updateSourceCost_succ]
      simp only [sourceDeltaCostAt, dite_eq_left hp]
      simp only [expressionCost]
      omega
    · have hold := houtput.2.2.2 B expression hbefore
      rw [updateSourceCost_succ]
      omega

def IncrementsThrough (dimension : Std.Usize) (updated : List Std.Usize)
    (transition : policy_operator.SymbolicTransition) (hwf : TransitionWF transition)
    (count : Nat) (increments : alloc.vec.Vec policy_invariant.StateIncrement) : Prop :=
  increments.val.length = count ∧ ∀ (j : Nat) (hj : j < increments.val.length),
    ∃ hp : j < transition.coordinates.val.length,
      (increments.val[j]'hj).coordinate = updated.getD j 0#usize ∧
      (transition.coordinates.val[j]'hp).opening = .Input (increments.val[j]'hj).coordinate ∧
      DeltaResult (transition.coordinates.val[j]'hp) (hwf _ (List.getElem_mem hp))
        (transition.coordinates.val[j]'hp).postings.val.length (increments.val[j]'hj).delta ∧
      ExpressionInDimension dimension (increments.val[j]'hj).delta

theorem increments_append (dimension : Std.Usize) (updated : List Std.Usize)
    (transition : policy_operator.SymbolicTransition) (hwf : TransitionWF transition)
    (count : Nat) (hp : count < transition.coordinates.val.length)
    (coordinate : Std.Usize) (delta : Expression)
    (hcoordinate : coordinate = updated.getD count 0#usize)
    (hopening : (transition.coordinates.val[count]'hp).opening = .Input coordinate)
    (hdelta : DeltaResult (transition.coordinates.val[count]'hp) (hwf _ (List.getElem_mem hp))
      (transition.coordinates.val[count]'hp).postings.val.length delta)
    (hdimension : ExpressionInDimension dimension delta)
    (before after : alloc.vec.Vec policy_invariant.StateIncrement)
    (hbefore : IncrementsThrough dimension updated transition hwf count before)
    (hafter : after.val = before.val ++ [⟨coordinate, delta⟩]) :
    IncrementsThrough dimension updated transition hwf (count + 1) after := by
  refine ⟨by simp [hafter, hbefore.1], ?_⟩
  intro j hj
  have hjn : j < count + 1 := by simpa [hafter, hbefore.1] using hj
  by_cases heq : j = count
  · subst j
    have hlast : after.val[count]'hj = ⟨coordinate, delta⟩ := by simp [hafter, ← hbefore.1]
    rw [hlast]
    exact ⟨hp, hcoordinate, hopening, hdelta, hdimension⟩
  · have hjb : j < before.val.length := by have := hbefore.1; omega
    have hsame : after.val[j]'hj = before.val[j]'hjb := by simp [hafter, List.getElem_append_left hjb]
    rw [hsame]
    exact hbefore.2 j hjb

theorem event_update_loop_spec (dimension : Std.Usize) (updated : Slice Std.Usize)
    (transition : policy_operator.SymbolicTransition) (hwf : TransitionWF transition)
    (hshape : transition.coordinates.val.length = updated.val.length)
    (hs : StatePrefix dimension updated updated.val.length)
    (hulen : updated.val.length < Usize.max)
    (hpaths : ∀ path ∈ transition.coordinates.val, path.postings.val.length < Usize.max)
    (initial : alloc.vec.Vec Expression) (hidentity : IdentityVector initial dimension.val) :
    policy_invariant.event_update_loop1 dimension updated transition.coordinates initial 0#usize
      (alloc.vec.Vec.new policy_invariant.StateIncrement) true ⦃ result => result.2.2 = true →
        SubstitutionsThrough dimension updated.val transition hwf updated.val.length result.1 ∧
        IncrementsThrough dimension updated.val transition hwf updated.val.length result.2.1 ⦄ := by
  unfold policy_invariant.event_update_loop1
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Expression × Std.Usize × alloc.vec.Vec policy_invariant.StateIncrement × Bool =>
      updated.val.length - s.2.1.val)
    (inv := fun s : alloc.vec.Vec Expression × Std.Usize × alloc.vec.Vec policy_invariant.StateIncrement × Bool =>
      s.2.1.val ≤ updated.val.length ∧ (s.2.2.2 = true →
        SubstitutionsThrough dimension updated.val transition hwf s.2.1.val s.1 ∧
        IncrementsThrough dimension updated.val transition hwf s.2.1.val s.2.2.1))
  · rintro ⟨substitution, i, increments, valid⟩ ⟨hile, hprevious⟩
    dsimp only at *
    unfold policy_invariant.event_update_loop1.body
    by_cases hlt : i < Slice.len updated
    · rw [ite_eq_left hlt]
      have hi : i.val < updated.val.length := by simpa [Slice.len] using hlt
      have hip : i.val < transition.coordinates.val.length := by omega
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        have hsubstitution := (hprevious rfl).1
        have hincrements := (hprevious rfl).2
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec updated i hi)]
        simp only [ok_bind]
        rw [alloc.vec.Vec.index_slice_index,
          eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec transition.coordinates i hip)]
        simp only [ok_bind]
        let coordinate := updated.val[i.val]'hi
        let path := transition.coordinates.val[i.val]'hip
        have hcoord : updated.val.getD i.val 0#usize = coordinate := by
          change updated.val.getD i.val 0#usize = updated.val[i.val]'hi
          rw [List.getD_eq_getElem _ _ hi]
        have hcoordBound : coordinate.val < dimension.val := by
          have hlt : coordinate < dimension := by simpa only [hcoord] using (hs i.val hi).1
          exact hlt
        have hindex : coordinate.val < substitution.val.length := by rw [hsubstitution.1]; exact hcoordBound
        apply WP.spec_bind (StructuralEquality.scalar_expr_eq_spec path.opening (.Input coordinate))
        intro openingMatches hmatches
        cases openingMatches with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro i1 hi1
          have hi1v : i1.val = i.val + 1 := by simpa using hi1
          rw [spec_ok]
          dsimp only
          exact ⟨⟨by omega, by simp⟩, by omega⟩
        | true =>
          simp only [↓reduceIte, num.Q.zero, constant_expression_eq, ok_bind]
          apply WP.spec_bind (event_delta_spec path (hwf _ (List.getElem_mem hip))
            (hpaths _ (List.getElem_mem hip)))
          rintro ⟨validDelta, delta⟩ hdelta
          apply WP.spec_bind (expression_in_dimension_spec delta dimension)
          intro bounded hbounded
          rw [add_expression_eq, vector_index_mut_eq substitution coordinate hindex]
          simp only [ok_bind]
          apply WP.spec_bind (alloc.vec.Vec.push_spec increments ⟨coordinate, delta⟩
            (by have := hincrements.1; omega))
          intro nextIncrements hnextIncrements
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro i1 hi1
          have hi1v : i1.val = i.val + 1 := by simpa using hi1
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro hvalid
          simp only [Bool.and_eq_true] at hvalid
          rcases hvalid with ⟨hvalidDelta, hbound⟩
          have hopening : path.opening = .Input coordinate := hmatches.mp rfl
          refine ⟨?_, ?_⟩
          · rw [hopening]
            simpa only [hi1v] using substitutions_extend dimension updated transition hwf hs i.val hi hip
              coordinate hcoord substitution delta hsubstitution (hdelta hvalidDelta)
          · simpa only [hi1v] using increments_append dimension updated.val transition hwf i.val hip
              coordinate delta hcoord.symm hopening (hdelta hvalidDelta) (hbounded.mp hbound)
              increments nextIncrements hincrements hnextIncrements
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = updated.val.length := by
        have : ¬i.val < updated.val.length := by simpa [Slice.len] using hlt
        omega
      simpa only [hend] using hprevious
  · refine ⟨by simp, ?_⟩
    intro _
    exact ⟨identity_substitutions dimension updated.val transition hwf initial hidentity,
      by simp [IncrementsThrough]⟩

def EventUpdateResult (dimension : Std.Usize) (updated : Slice Std.Usize)
    (transition : policy_operator.SymbolicTransition) (hwf : TransitionWF transition) :
    opt.Opt policy_invariant.EventUpdate → Prop
  | .None => True
  | .Some output => transition.coordinates.val.length = updated.val.length ∧
      StatePrefix dimension updated updated.val.length ∧
      SubstitutionsThrough dimension updated.val transition hwf updated.val.length output.substitution ∧
      IncrementsThrough dimension updated.val transition hwf updated.val.length output.increments

/-- The actual Rust constructor preserves all original native postings, coordinate
identities and their one shared source environment. No successor is supplied by a witness. -/
theorem event_update_spec (dimension : Std.Usize) (updated : Slice Std.Usize)
    (transition : policy_operator.SymbolicTransition) (hwf : TransitionWF transition)
    (hdim : dimension.val < Usize.max) (hulen : updated.val.length < Usize.max)
    (hpaths : ∀ path ∈ transition.coordinates.val, path.postings.val.length < Usize.max) :
    policy_invariant.event_update dimension updated transition ⦃ result =>
      EventUpdateResult dimension updated transition hwf result ⦄ := by
  unfold policy_invariant.event_update
  by_cases hbad : alloc.vec.Vec.len transition.coordinates != Slice.len updated
  · simp [hbad, EventUpdateResult]
  · rw [ite_eq_right hbad]
    have hshape : transition.coordinates.val.length = updated.val.length := by
      simpa [alloc.vec.Vec.len, Slice.len] using hbad
    apply WP.spec_bind (state_indices_valid_spec dimension updated hulen)
    intro valid hvalid
    cases valid with
    | false => simp [EventUpdateResult]
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (identity_substitution_spec dimension hdim)
      intro identity hidentity
      apply WP.spec_bind (event_update_loop_spec dimension updated transition hwf hshape (hvalid.mp rfl)
        hulen hpaths identity hidentity)
      rintro ⟨substitution, increments, accepted⟩ haccepted
      cases accepted with
      | false => simp [EventUpdateResult]
      | true =>
        simp only [Aeneas.Std.uncurry, ↓reduceIte, spec_ok, EventUpdateResult]
        exact ⟨hshape, hvalid.mp rfl, haccepted rfl⟩

theorem substitution_environment (dimension : Std.Usize) (updated : List Std.Usize)
    (transition : policy_operator.SymbolicTransition) (hwf : TransitionWF transition)
    (count : Nat) (substitution : alloc.vec.Vec Expression)
    (hsub : SubstitutionsThrough dimension updated transition hwf count substitution)
    (env : Std.Usize → ℚ) (coordinate : Std.Usize) (hc : coordinate.val < dimension.val) :
    inputEnv substitution.val hsub.2.1 env coordinate = nativeNext updated transition hwf count env coordinate := by
  have hi : coordinate.val < substitution.val.length := by rw [hsub.1]; exact hc
  simp only [inputEnv, dite_eq_left hi]
  exact (hsub.2.2.1 coordinate hi).2 env

end SemArb.Realization.PolicyEventUpdate
