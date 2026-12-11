import SemArb.Realization.PolicyProgramResources
import SemArb.Realization.PolicyMapAggregateSupport

/-! Control admission proves the source-selected conditions under the other original
premises. Removing a condition from this proof obligation does not change the native
event, its bounds, its map, or its continuing growth law. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace SemArb.Realization.PolicyMapControl

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyProgram SemArb.Realization.PolicyProgramResources
open SemArb.Realization.PolicyProgramVerification SemArb.Realization.PolicySourceConstraints
open SemArb.Realization.PolicyState SemArb.Realization.PolicyStateCost
open SemArb.Realization.PolicyMapResources SemArb.Realization.PolicyMapControlLayout
open SemArb.Realization.PolicyMapAggregateSupport SemArb.Realization.PolicyMapSupport

def controlSourceStart (program : policy_invariant.InvariantProgram)
    (witness : policy_map_program.MapInvariantWitness) : Nat :=
  program.premises.val.length + witness.global.invariants.val.length + 1

def ControlIndicesWithin (source : List Expression) (conditions : List Std.Usize) : Prop :=
  ∀ index ∈ conditions, index.val < source.length

def RemovedControl (start finish index : Nat) (conditions : List Std.Usize) : Prop :=
  start ≤ index ∧ index < finish ∧ ∃ condition ∈ conditions, index - start = condition.val

/-- The retained list contains exactly the original premises outside the selected
control positions. Its size and representation follow the original list. -/
structure RetainedControlPremises (state : List Std.Usize)
    (original : List policy_invariant.StateConstraint) (start finish : Nat)
    (conditions : List Std.Usize) (count : Nat)
    (retained : alloc.vec.Vec policy_invariant.StateConstraint) : Prop where
  length : retained.val.length ≤ count
  members : ∀ premise ∈ retained.val, premise ∈ original
  holds : ∀ env, ConstraintsHold state retained.val env ↔
    ∀ index, index < count → ¬RemovedControl start finish index conditions →
      0 ≤ constraintValue state (formAt original index) env

theorem retained_control_empty (state : List Std.Usize)
    (original : List policy_invariant.StateConstraint) (start finish : Nat)
    (conditions : List Std.Usize) :
    RetainedControlPremises state original start finish conditions 0
      (alloc.vec.Vec.new policy_invariant.StateConstraint) := by
  refine ⟨by simp, by simp, ?_⟩
  intro env
  simp [ConstraintsHold]

theorem retained_control_skip (state : List Std.Usize)
    (original : List policy_invariant.StateConstraint) (start finish count : Nat)
    (conditions : List Std.Usize) (retained : alloc.vec.Vec policy_invariant.StateConstraint)
    (prior : RetainedControlPremises state original start finish conditions count retained)
    (removed : RemovedControl start finish count conditions) :
    RetainedControlPremises state original start finish conditions (count + 1) retained := by
  refine ⟨by have := prior.length; omega, prior.members, ?_⟩
  intro env
  rw [prior.holds env]
  constructor
  · intro before index inside kept
    have earlier : index < count := by
      by_contra h
      have same : index = count := by omega
      exact kept (by simpa only [same] using removed)
    exact before index earlier kept
  · intro after index inside kept
    exact after index (by omega) kept

theorem retained_control_append (state : List Std.Usize)
    (original : List policy_invariant.StateConstraint) (start finish count : Nat)
    (conditions : List Std.Usize) (retained next : alloc.vec.Vec policy_invariant.StateConstraint)
    (inside : count < original.length)
    (prior : RetainedControlPremises state original start finish conditions count retained)
    (kept : ¬RemovedControl start finish count conditions)
    (appended : next.val = retained.val ++ [original[count]'inside]) :
    RetainedControlPremises state original start finish conditions (count + 1) next := by
  refine ⟨by rw [appended, List.length_append, List.length_singleton]; have := prior.length; omega,
    ?_, ?_⟩
  · intro premise member
    rw [appended] at member
    rcases List.mem_append.mp member with old | added
    · exact prior.members premise old
    · simp only [List.mem_singleton] at added
      subst premise
      exact List.getElem_mem inside
  · intro env
    rw [appended, constraints_hold_append, prior.holds env]
    simp only [ConstraintsHold, List.mem_singleton, forall_eq]
    constructor
    · rintro ⟨before, current⟩ index upper retainedIndex
      by_cases last : index = count
      · simpa only [last, formAt, List.getD_eq_getElem _ _ inside] using current
      · exact before index (by omega) retainedIndex
    · intro after
      refine ⟨fun index upper retainedIndex => after index (by omega) retainedIndex, ?_⟩
      simpa only [formAt, List.getD_eq_getElem _ _ inside] using after count (by omega) kept

def controlArgument (source : List Expression) (conditions : List Std.Usize) (index : Nat) : Expression :=
  sourceAt source (conditions.getD index 0#usize).val

def ControlsHold (source : List Expression) (conditions : List Std.Usize) (env : Std.Usize → ℚ) : Prop :=
  ∀ index, index < conditions.length → 0 ≤ expressionValue (controlArgument source conditions index) env

structure ControlTargets (state : List Std.Usize) (source : List Expression)
    (conditions : List Std.Usize) (B C count : Nat)
    (targets : alloc.vec.Vec policy_invariant.StateConstraint) : Prop where
  length : targets.val.length = count
  representation : ∀ target ∈ targets.val, ConstraintResources target B
  cost : ∀ target ∈ targets.val, expressionCost B target.remainder ≤ C
  value : ∀ index, index < count → ∀ env,
    constraintValue state (formAt targets.val index) env =
      expressionValue (controlArgument source conditions index) env

theorem control_targets_empty (state : List Std.Usize) (source : List Expression)
    (conditions : List Std.Usize) (B C : Nat) :
    ControlTargets state source conditions B C 0 (alloc.vec.Vec.new policy_invariant.StateConstraint) := by
  refine ⟨by simp, by simp, by simp, ?_⟩
  intro index inside
  omega

theorem control_targets_append (state : List Std.Usize) (source : List Expression)
    (conditions : List Std.Usize) (B C count : Nat)
    (before after : alloc.vec.Vec policy_invariant.StateConstraint)
    (target : policy_invariant.StateConstraint)
    (prior : ControlTargets state source conditions B C count before)
    (representation : ConstraintResources target B)
    (cost : expressionCost B target.remainder ≤ C)
    (meaning : ∀ env, constraintValue state target env =
      expressionValue (controlArgument source conditions count) env)
    (appended : after.val = before.val ++ [target]) :
    ControlTargets state source conditions B C (count + 1) after := by
  refine ⟨by simp only [appended, List.length_append, List.length_singleton, prior.length], ?_, ?_, ?_⟩
  · intro form member
    rw [appended] at member
    rcases List.mem_append.mp member with old | current
    · exact prior.representation form old
    · simp only [List.mem_singleton] at current
      simpa only [current] using representation
  · intro form member
    rw [appended] at member
    rcases List.mem_append.mp member with old | current
    · exact prior.cost form old
    · simp only [List.mem_singleton] at current
      simpa only [current] using cost
  · intro index inside env
    by_cases last : index = count
    · subst index
      simpa [formAt, appended, List.getD_append_right, prior.length] using meaning env
    · have earlier : index < before.val.length := by have := prior.length; omega
      have same : formAt after.val index = formAt before.val index := by
        unfold formAt
        rw [appended, List.getD_append _ _ _ _ earlier]
      rw [same]
      exact prior.value index (by omega) env

theorem control_targets_hold (state : List Std.Usize) (source : List Expression)
    (conditions : List Std.Usize) (B C : Nat)
    (targets : alloc.vec.Vec policy_invariant.StateConstraint)
    (meaning : ControlTargets state source conditions B C conditions.length targets)
    (env : Std.Usize → ℚ) (holds : ConstraintsHold state targets.val env) :
    ControlsHold source conditions env := by
  intro index inside
  have targetInside : index < targets.val.length := by have := meaning.length; omega
  have member : formAt targets.val index ∈ targets.val := by
    unfold formAt
    rw [List.getD_eq_getElem _ _ targetInside]
    exact List.getElem_mem targetInside
  have nonnegative := holds _ member
  rwa [meaning.value index inside env] at nonnegative

theorem control_duplicate_scan_spec (conditions : Slice Std.Usize) (index : Std.Usize)
    (valid : Bool) (inside : index.val < conditions.val.length)
    (conditionLength : conditions.val.length < Usize.max) :
    policy_map_program.map_control_claims_loop0_loop0 conditions index valid 0#usize ⦃ result =>
      result = true → valid = true ⦄ := by
  unfold policy_map_program.map_control_claims_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun s : Bool × Std.Usize => index.val - s.2.val)
    (inv := fun s : Bool × Std.Usize => s.2.val ≤ index.val ∧ (s.1 = true → valid = true))
  · rintro ⟨current, earlier⟩ ⟨before, origin⟩
    dsimp only at *
    unfold policy_map_program.map_control_claims_loop0_loop0.body
    by_cases scan : earlier < index
    · rw [ite_eq_left scan]
      have earlierValue : earlier.val < index.val := scan
      cases current with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec conditions earlier (by omega)), ok_bind,
          eq_ok_of_spec_eq (Slice.index_usize_spec conditions index inside), ok_bind]
        apply WP.spec_bind (Usize.add_spec (x := earlier) (y := 1#usize) (by simp; omega))
        intro next hnext
        have nextValue : next.val = earlier.val + 1 := by simpa using hnext
        rw [spec_ok]
        dsimp only
        exact ⟨⟨by omega, fun _ => origin rfl⟩, by omega⟩
    · rw [ite_eq_right scan, spec_ok]
      exact origin
  · exact ⟨by simp, fun h => h⟩

theorem control_indices_spec (conditions : Slice Std.Usize)
    (source : alloc.vec.Vec Expression) (conditionLength : conditions.val.length < Usize.max) :
    policy_map_program.map_control_claims_loop0 conditions source 0#usize true ⦃ result =>
      result = true → ControlIndicesWithin source.val conditions.val ⦄ := by
  unfold policy_map_program.map_control_claims_loop0
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool => conditions.val.length - s.1.val)
    (inv := fun s : Std.Usize × Bool => s.1.val ≤ conditions.val.length ∧
      (s.2 = true → ControlIndicesWithin source.val (conditions.val.take s.1.val)))
  · rintro ⟨index, valid⟩ ⟨before, through⟩
    dsimp only at *
    unfold policy_map_program.map_control_claims_loop0.body
    by_cases scan : index < Slice.len conditions
    · rw [ite_eq_left scan]
      have inside : index.val < conditions.val.length := by simpa [Slice.len] using scan
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec conditions index inside), ok_bind]
        apply WP.spec_bind (control_duplicate_scan_spec conditions index
          (decide ((conditions.val[index.val]'inside) < alloc.vec.Vec.len source)) inside conditionLength)
        intro checked hchecked
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro next hnext
        have nextValue : next.val = index.val + 1 := by simpa using hnext
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro accepted
        have current : (conditions.val[index.val]'inside).val < source.val.length := by
          simpa only [decide_eq_true_eq, alloc.vec.Vec.len] using hchecked accepted
        rw [nextValue, List.take_succ_eq_append_getElem inside]
        intro selected member
        rcases List.mem_append.mp member with earlier | latest
        · exact through rfl selected earlier
        · simpa only [List.mem_singleton.mp latest] using current
    · rw [ite_eq_right scan, spec_ok]
      have finished : index.val = conditions.val.length := by
        have : ¬index.val < conditions.val.length := by simpa [Slice.len] using scan
        omega
      simpa only [finished, List.take_length] using through
  · exact ⟨by simp, by simp [ControlIndicesWithin]⟩

theorem control_membership_spec (conditions : Slice Std.Usize) (index start : Std.Usize)
    (sourceStart : start.val ≤ index.val) (conditionLength : conditions.val.length < Usize.max) :
    policy_map_program.map_control_claims_loop1_loop0 conditions index start false 0#usize ⦃ removed =>
      removed = true ↔ ∃ condition ∈ conditions.val, index.val - start.val = condition.val ⦄ := by
  unfold policy_map_program.map_control_claims_loop1_loop0
  apply loop.spec_decr_nat
    (measure := fun s : Bool × Std.Usize => conditions.val.length - s.2.val)
    (inv := fun s : Bool × Std.Usize => s.2.val ≤ conditions.val.length ∧
      (s.1 = true ↔ ∃ condition ∈ conditions.val.take s.2.val,
        index.val - start.val = condition.val))
  · rintro ⟨removed, selected⟩ ⟨before, found⟩
    dsimp only at *
    unfold policy_map_program.map_control_claims_loop1_loop0.body
    by_cases scan : selected < Slice.len conditions
    · rw [ite_eq_left scan]
      have inside : selected.val < conditions.val.length := by simpa [Slice.len] using scan
      apply WP.spec_bind (Usize.sub_spec (x := index) (y := start) sourceStart)
      intro offset hoffset
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec conditions selected inside), ok_bind]
      apply WP.spec_bind (Usize.add_spec (x := selected) (y := 1#usize) (by simp; omega))
      intro next hnext
      have nextValue : next.val = selected.val + 1 := by simpa using hnext
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [nextValue, List.take_succ_eq_append_getElem inside]
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_append, List.mem_singleton,
        exists_prop, or_and_right, exists_or, exists_eq_left, found]
      apply or_congr Iff.rfl
      constructor
      · intro equal
        simpa only [equal] using hoffset.symm
      · intro equal
        apply UScalar.eq_of_val_eq
        exact hoffset.trans equal
    · rw [ite_eq_right scan, spec_ok]
      have finished : selected.val = conditions.val.length := by
        have : ¬selected.val < conditions.val.length := by simpa [Slice.len] using scan
        omega
      simpa only [finished, List.take_length] using found
  · simp

theorem retain_control_premises_spec (state : List Std.Usize) (conditions : Slice Std.Usize)
    (original : alloc.vec.Vec policy_invariant.StateConstraint) (start finish : Std.Usize)
    (conditionLength : conditions.val.length < Usize.max)
    (premiseLength : original.val.length < Usize.max) :
    policy_map_program.map_control_claims_loop1 conditions 0#usize original start finish
      (alloc.vec.Vec.new policy_invariant.StateConstraint) ⦃ retained =>
        RetainedControlPremises state original.val start.val finish.val conditions.val
          original.val.length retained ⦄ := by
  unfold policy_map_program.map_control_claims_loop1
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × alloc.vec.Vec policy_invariant.StateConstraint =>
      original.val.length - s.1.val)
    (inv := fun s : Std.Usize × alloc.vec.Vec policy_invariant.StateConstraint =>
      s.1.val ≤ original.val.length ∧
      RetainedControlPremises state original.val start.val finish.val conditions.val s.1.val s.2)
  · rintro ⟨index, retained⟩ ⟨before, prior⟩
    dsimp only at *
    unfold policy_map_program.map_control_claims_loop1.body
    by_cases scan : index < alloc.vec.Vec.len original
    · rw [ite_eq_left scan]
      have inside : index.val < original.val.length := by simpa [alloc.vec.Vec.len] using scan
      have push (kept : ¬RemovedControl start.val finish.val index.val conditions.val) :
          (do let row ← alloc.vec.Vec.index
                (core.slice.index.SliceIndexUsizeSlice policy_invariant.StateConstraint) original index
              let copied ← policy_invariant.StateConstraint.Insts.CoreCloneClone.clone row
              alloc.vec.Vec.push retained copied) ⦃ next =>
                RetainedControlPremises state original.val start.val finish.val conditions.val
                  (index.val + 1) next ⦄ := by
        rw [alloc.vec.Vec.index_slice_index,
          eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec original index inside)]
        simp only [ok_bind, constraint_clone_eq]
        apply spec_mono (alloc.vec.Vec.push_spec retained (original.val[index.val]'inside)
          (by have := prior.length; omega))
        intro next appended
        exact retained_control_append state original.val start.val finish.val index.val conditions.val
          retained next inside prior kept appended
      by_cases afterStart : index >= start
      · rw [ite_eq_left afterStart]
        have lower : start.val ≤ index.val := afterStart
        by_cases beforeEnd : index < finish
        · rw [ite_eq_left beforeEnd]
          have upper : index.val < finish.val := beforeEnd
          apply WP.spec_bind (control_membership_spec conditions index start lower conditionLength)
          intro removed member
          cases removed with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            apply WP.spec_bind (push (by
              intro excluded
              have : false = true := member.mpr excluded.2.2
              contradiction))
            intro next hnext
            apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
            intro advanced hadvanced
            have advancedValue : advanced.val = index.val + 1 := by simpa using hadvanced
            rw [spec_ok]
            dsimp only
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            simpa only [advancedValue] using hnext
          | true =>
            simp only [↓reduceIte, ok_bind]
            have hnext := retained_control_skip state original.val start.val finish.val index.val
              conditions.val retained prior ⟨lower, upper, member.mp rfl⟩
            apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
            intro advanced hadvanced
            have advancedValue : advanced.val = index.val + 1 := by simpa using hadvanced
            rw [spec_ok]
            dsimp only
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            simpa only [advancedValue] using hnext
        · rw [ite_eq_right beforeEnd]
          apply WP.spec_bind (push (by
            intro excluded
            exact beforeEnd excluded.2.1))
          intro next hnext
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
          intro advanced hadvanced
          have advancedValue : advanced.val = index.val + 1 := by simpa using hadvanced
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          simpa only [advancedValue] using hnext
      · rw [ite_eq_right afterStart]
        apply WP.spec_bind (push (by
          intro excluded
          exact afterStart excluded.1))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro advanced hadvanced
        have advancedValue : advanced.val = index.val + 1 := by simpa using hadvanced
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        simpa only [advancedValue] using hnext
    · rw [ite_eq_right scan, spec_ok]
      have finished : index.val = original.val.length := by
        have : ¬index.val < original.val.length := by simpa [alloc.vec.Vec.len] using scan
        omega
      simpa only [finished] using prior
  · exact ⟨by simp, retained_control_empty state original.val start.val finish.val conditions.val⟩

theorem control_targets_spec (state : alloc.vec.Vec Std.Usize) (conditions : Slice Std.Usize)
    (source : alloc.vec.Vec Expression) (B C : Nat)
    (indices : ControlIndicesWithin source.val conditions.val)
    (sourceWF : InputsWF source.val)
    (formSize : ∀ expression ∈ source.val, formLimbCap expression ≤ B)
    (remainderSize : ∀ expression ∈ source.val, remainderCost B expression ≤ C)
    (stateLength : state.val.length < Usize.max)
    (conditionLength : conditions.val.length < Usize.max)
    (capacity : 2 * (B + 1) + 4 < Usize.max) :
    policy_map_program.map_control_claims_loop2 conditions source 0#usize state
      (alloc.vec.Vec.new policy_invariant.StateConstraint) ⦃ targets =>
        ControlTargets state.val source.val conditions.val B C conditions.val.length targets ⦄ := by
  unfold policy_map_program.map_control_claims_loop2
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × alloc.vec.Vec policy_invariant.StateConstraint =>
      conditions.val.length - s.1.val)
    (inv := fun s : Std.Usize × alloc.vec.Vec policy_invariant.StateConstraint =>
      s.1.val ≤ conditions.val.length ∧
      ControlTargets state.val source.val conditions.val B C s.1.val s.2)
  · rintro ⟨index, targets⟩ ⟨before, prior⟩
    dsimp only at *
    unfold policy_map_program.map_control_claims_loop2.body
    by_cases scan : index < Slice.len conditions
    · rw [ite_eq_left scan]
      have inside : index.val < conditions.val.length := by simpa [Slice.len] using scan
      have selected := indices (conditions.val[index.val]'inside) (List.getElem_mem inside)
      have member := List.getElem_mem selected
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec conditions index inside), ok_bind,
        alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec source (conditions.val[index.val]'inside) selected), ok_bind]
      apply WP.spec_bind (state_form_storage_spec state.deref
        (source.val[(conditions.val[index.val]'inside).val]'selected) B (sourceWF _ member)
        stateLength (by have := formSize _ member; omega))
      intro target htarget
      have form := formRep_mono state.val _ _ B target htarget.1 (formSize _ member)
      apply WP.spec_bind (alloc.vec.Vec.push_spec targets target (by have := prior.length; omega))
      intro appended happended
      have next := control_targets_append state.val source.val conditions.val B C index.val
        targets appended target prior form.2.1 (le_trans htarget.2 (remainderSize _ member))
        (by intro env; simpa only [controlArgument, sourceAt, List.getD_eq_getElem _ _ inside,
          List.getD_eq_getElem _ _ selected] using form.2.2 env) happended
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro advanced hadvanced
      have advancedValue : advanced.val = index.val + 1 := by simpa using hadvanced
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      simpa only [advancedValue] using next
    · rw [ite_eq_right scan, spec_ok]
      have finished : index.val = conditions.val.length := by
        have : ¬index.val < conditions.val.length := by simpa [Slice.len] using scan
        omega
      simpa only [finished] using prior
  · exact ⟨by simp, control_targets_empty state.val source.val conditions.val B C⟩

theorem checked_control_targets (group : policy_map.MapClaimGroup)
    (source : List Expression) (conditions : List Std.Usize) (B C : Nat)
    (targets : ControlTargets group.state.val source conditions B C conditions.length group.claims.targets)
    (checked : GroupThrough group.state.deref group.claims group.claims.targets.val.length)
    (env : Std.Usize → ℚ) (box : PolicyInterval.BoxContains group.claims.bounds.deref env)
    (premises : ConstraintsHold group.state.val group.claims.premises.val env) :
    ControlsHold source conditions env := by
  apply control_targets_hold group.state.val source conditions B C group.claims.targets targets env
  intro target member
  obtain ⟨index, inside, rfl⟩ := List.mem_iff_getElem.mp member
  apply checked index inside inside env box
  intro premise premiseInside
  apply premises
  unfold constraintAt
  rw [List.getD_eq_getElem _ _ premiseInside]
  exact List.getElem_mem premiseInside

structure ControlBudget (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (conditions : Slice Std.Usize) (proofs : Slice policy_invariant.ImplicationProof)
    (B C D L A E : Nat) : Prop where
  global : GlobalAggregateBudget program maps witness source native B C D L A E
  proof_resources : ∀ proof ∈ proofs.val, ImplicationProofResources B proof
  group : GroupBudget program.state.val.length conditions.val.length
    (globalAggregatePremiseBound program maps witness source L A) program.bounds.val.length
    proofs.val.length B C proofs.val

structure ControlClaimOrigin (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (wf : TransitionWF source.transition)
    (maintenance : ∀ cash ∈ source.cash.val, InputsWF cash.required.deref.val)
    (conditions : List Std.Usize) (B C A : Nat) (group : policy_map.MapClaimGroup) : Prop where
  state : group.state = program.state
  bounds : group.claims.bounds = program.bounds
  indices : ControlIndicesWithin source.transition.constraints.val conditions
  targets : ControlTargets program.state.val source.transition.constraints.val conditions B C conditions.length group.claims.targets
  retained : ∃ original : policy_map.MapClaimGroup,
    AggregateGlobalOrigin program maps witness source native wf maintenance B C A original ∧
    RetainedControlPremises program.state.val original.claims.premises.val
      (controlSourceStart program witness)
      (controlSourceStart program witness + source.transition.constraints.val.length)
      conditions original.claims.premises.val.length group.claims.premises

def UnselectedConditionsHold (source : List Expression) (conditions : List Std.Usize)
    (env : Std.Usize → ℚ) : Prop :=
  ∀ index, index < source.length →
    (∀ selected ∈ conditions, index ≠ selected.val) → 0 ≤ expressionValue (sourceAt source index) env

/-- The premise excludes every designated control guard simultaneously. Original
base state, current invariant, actual map correspondence and the remaining source
conditions are the only financial assumptions. -/
def ControlAdmissible (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (conditions : List Std.Usize) : Prop :=
  ∀ env, PolicyInterval.BoxContains program.bounds.deref env →
    ConstraintsHold program.state.val program.premises.val env →
    ConstraintsHold program.state.val (invariantList program witness.global) env →
    JointLookupConditions program maps witness native env →
    JointAggregateConditions program maps witness native env →
    UnselectedConditionsHold source.transition.constraints.val conditions env →
    ControlsHold source.transition.constraints.val conditions env

theorem retained_control_premises_hold (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (wf : TransitionWF source.transition)
    (maintenance : ∀ cash ∈ source.cash.val, InputsWF cash.required.deref.val)
    (conditions : List Std.Usize) (B C A : Nat) (group : policy_map.MapClaimGroup)
    (origin : ControlClaimOrigin program maps witness source native wf maintenance conditions B C A group)
    (env : Std.Usize → ℚ)
    (base : ConstraintsHold program.state.val program.premises.val env)
    (invariant : ConstraintsHold program.state.val (invariantList program witness.global) env)
    (lookup : JointLookupConditions program maps witness native env)
    (aggregates : JointAggregateConditions program maps witness native env)
    (unselected : UnselectedConditionsHold source.transition.constraints.val conditions env) :
    ConstraintsHold program.state.val group.claims.premises.val env := by
  obtain ⟨original, originalMeaning, retained⟩ := origin.retained
  apply (retained.holds env).mpr
  intro index inside kept
  by_cases sourceRange : controlSourceStart program witness ≤ index ∧
      index < controlSourceStart program witness + source.transition.constraints.val.length
  · have sourceIndex : index - controlSourceStart program witness < source.transition.constraints.val.length := by omega
    have sourceNotSelected : ∀ selected ∈ conditions, index - controlSourceStart program witness ≠ selected.val := by
      intro selected member equal
      exact kept ⟨sourceRange.1, sourceRange.2, selected, member, equal⟩
    have nonnegative := unselected _ sourceIndex sourceNotSelected
    have meaning := aggregate_global_original_condition_value program maps witness source native wf maintenance B C A
      original originalMeaning (index - controlSourceStart program witness) sourceIndex env
    have position : sourceStart program witness.global + (index - controlSourceStart program witness) = index := by
      change controlSourceStart program witness + (index - controlSourceStart program witness) = index
      omega
    rw [position] at meaning
    rw [meaning]
    exact nonnegative
  · apply aggregate_global_other_premise_nonnegative program maps witness source native wf maintenance B C A original
      originalMeaning env base invariant lookup aggregates index inside
    change index < controlSourceStart program witness ∨
      controlSourceStart program witness + source.transition.constraints.val.length ≤ index
    omega

theorem control_admissible_of_checked (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (wf : TransitionWF source.transition)
    (maintenance : ∀ cash ∈ source.cash.val, InputsWF cash.required.deref.val)
    (conditions : List Std.Usize) (B C A : Nat) (group : policy_map.MapClaimGroup)
    (origin : ControlClaimOrigin program maps witness source native wf maintenance conditions B C A group)
    (checked : GroupThrough group.state.deref group.claims group.claims.targets.val.length) :
    ControlAdmissible program maps witness source native conditions := by
  intro env box base invariant lookup aggregates unselected
  have premises := retained_control_premises_hold program maps witness source native wf maintenance conditions B C A group
    origin env base invariant lookup aggregates unselected
  apply checked_control_targets group source.transition.constraints.val conditions B C
    (by simpa only [origin.state] using origin.targets) checked env
    (by simpa only [origin.bounds] using box)
  simpa only [origin.state] using premises

def controlClaimGroup (original : policy_map.MapClaimGroup)
    (targets premises : alloc.vec.Vec policy_invariant.StateConstraint) : policy_map.MapClaimGroup :=
  { original with claims := { original.claims with targets := targets, premises := premises } }

theorem control_group_resources (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (conditions : Slice Std.Usize) (proofs : Slice policy_invariant.ImplicationProof)
    (B C D L A E : Nat) (budget : ControlBudget program maps witness source native conditions proofs B C D L A E)
    (original : policy_map.MapClaimGroup) (originalState : original.state = program.state)
    (originalBounds : original.claims.bounds = program.bounds)
    (originalCount : original.claims.premises.val.length ≤ globalAggregatePremiseBound program maps witness source L A)
    (originalResources : GroupResources original.state.deref original.claims witness.global.proofs.deref B C)
    (targets premises : alloc.vec.Vec policy_invariant.StateConstraint)
    (targetMeaning : ControlTargets program.state.val source.transition.constraints.val conditions.val
      B C conditions.val.length targets)
    (retained : RetainedControlPremises program.state.val original.claims.premises.val
      (controlSourceStart program witness) (controlSourceStart program witness + source.transition.constraints.val.length)
      conditions.val original.claims.premises.val.length premises) :
    GroupResources (controlClaimGroup original targets premises).state.deref
      (controlClaimGroup original targets premises).claims proofs B C := by
  apply group_resources_of_budget original.state.deref
    { original.claims with targets := targets, premises := premises } proofs
    program.state.val.length conditions.val.length (globalAggregatePremiseBound program maps witness source L A)
    program.bounds.val.length proofs.val.length B C budget.group
  · exact fun row member => ⟨targetMeaning.representation row member, targetMeaning.cost row member⟩
  · intro row member
    have originalMember := retained.members row member
    exact ⟨originalResources.premises row originalMember, originalResources.premise_cost row originalMember⟩
  · exact originalResources.bounds
  · exact budget.proof_resources
  · simp only [alloc.vec.Vec.deref, Slice.from_val, originalState, le_refl]
  · exact le_of_eq targetMeaning.length
  · exact le_trans retained.length originalCount
  · exact le_of_eq (congrArg (fun bounds => bounds.val.length) originalBounds)
  · exact Nat.le_refl _

theorem map_control_claims_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (event : Std.Usize) (eventInside : event.val < program.events.val.length)
    (nativeInside : event.val < maps.events.val.length)
    (conditions : Slice Std.Usize) (proofs : Slice policy_invariant.ImplicationProof)
    (B C D L A E : Nat)
    (budget : ControlBudget program maps witness (program.events.val[event.val]'eventInside)
      (maps.events.val[event.val]'nativeInside) conditions proofs B C D L A E) :
    policy_map_program.map_control_claims program maps witness event conditions ⦃ result => match result with
      | .None => True
      | .Some group => GroupResources group.state.deref group.claims proofs B C ∧
        ControlClaimOrigin program maps witness (program.events.val[event.val]'eventInside)
          (maps.events.val[event.val]'nativeInside) budget.global.base.transition budget.global.base.maintenance
          conditions.val B C A group ⦄ := by
  let source := program.events.val[event.val]'eventInside
  have inside : ¬event >= program.events.len := by simpa [alloc.vec.Vec.len] using not_le.mpr eventInside
  have sourceCapacity := budget.global.base.original.premise_length
  unfold eventPremiseCount at sourceCapacity
  unfold policy_map_program.map_control_claims
  rw [ite_eq_right inside]
  apply WP.spec_bind (core.slice.Slice.is_empty_spec conditions)
  intro empty hempty
  cases empty with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [alloc.vec.Vec.index_slice_index,
      eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec program.events event eventInside), ok_bind]
    apply WP.spec_bind (control_indices_spec conditions source.transition.constraints budget.group.target_length)
    intro valid hvalid
    cases valid with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      have indices := hvalid rfl
      apply WP.spec_bind (map_global_event_with_aggregates_spec program maps witness event eventInside nativeInside
        B C D L A E budget.global)
      intro original originalMeaning
      cases original with
      | None => simp
      | Some original =>
        apply WP.spec_bind (Usize.add_spec (x := program.premises.len) (y := witness.global.invariants.len)
          (by simp only [alloc.vec.Vec.len]; omega))
        intro preceding hpreceding
        have precedingValue : preceding.val = program.premises.val.length + witness.global.invariants.val.length := by
          simpa only [alloc.vec.Vec.len] using hpreceding
        apply WP.spec_bind (Usize.add_spec (x := preceding) (y := 1#usize) (by simp; omega))
        intro start hstart
        have startValue : start.val = controlSourceStart program witness := by
          simpa only [controlSourceStart, precedingValue] using hstart
        apply WP.spec_bind (Usize.add_spec (x := start) (y := source.transition.constraints.len)
          (by simp only [alloc.vec.Vec.len, startValue, controlSourceStart]; omega))
        intro finish hfinish
        have finishValue : finish.val = controlSourceStart program witness + source.transition.constraints.val.length := by
          simpa only [alloc.vec.Vec.len, startValue] using hfinish
        by_cases exceeds : finish > original.claims.premises.len
        · simp [exceeds]
        · rw [ite_eq_right exceeds]
          apply WP.spec_bind (retain_control_premises_spec program.state.val conditions original.claims.premises
            start finish budget.group.target_length originalMeaning.1.1.premise_length)
          intro retained retainedMeaning
          have retainedOrigin : RetainedControlPremises program.state.val original.claims.premises.val
              (controlSourceStart program witness) (controlSourceStart program witness + source.transition.constraints.val.length)
              conditions.val original.claims.premises.val.length retained := by
            simpa only [startValue, finishValue] using retainedMeaning
          apply WP.spec_bind (control_targets_spec original.state conditions source.transition.constraints B C indices
            budget.global.base.original.source_conditions budget.global.base.original.source_form_bound
            budget.global.base.original.source_condition_cost originalMeaning.1.1.state_length budget.group.target_length
            (by have := budget.group.coefficient_capacity; have := budget.group.coefficient_bound; omega))
          intro targets targetMeaning
          have targetsOrigin : ControlTargets program.state.val source.transition.constraints.val conditions.val
              B C conditions.val.length targets := by
            simpa only [originalMeaning.1.2.2.1] using targetMeaning
          rw [spec_ok]
          refine ⟨control_group_resources program maps witness source _ conditions proofs B C D L A E budget
            original originalMeaning.1.2.2.1 originalMeaning.1.2.2.2 originalMeaning.1.2.1 originalMeaning.1.1
            targets retained targetsOrigin retainedOrigin,
            originalMeaning.1.2.2.1, originalMeaning.1.2.2.2, indices, targetsOrigin,
            original, originalMeaning.2, retainedOrigin⟩

/-- An established result proves every selected source condition in the original
box after all selected guards have been removed. The proof stream is consumed
exactly; source-independent aggregate facts are earned from the native map. -/
theorem check_map_control_admissibility_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (event : Std.Usize) (eventInside : event.val < program.events.val.length)
    (nativeInside : event.val < maps.events.val.length)
    (conditions : Slice Std.Usize) (proofs : Slice policy_invariant.ImplicationProof)
    (B C D L A E : Nat)
    (budget : ControlBudget program maps witness (program.events.val[event.val]'eventInside)
      (maps.events.val[event.val]'nativeInside) conditions proofs B C D L A E) :
    policy_map_program.check_map_control_admissibility program maps witness event conditions proofs ⦃ verdict =>
      match verdict with
      | .Established _ => ControlAdmissible program maps witness (program.events.val[event.val]'eventInside)
          (maps.events.val[event.val]'nativeInside) conditions.val ∧ proofs.val.length = conditions.val.length
      | .Rejected _ | .Refuted _ _ _ => True ⦄ := by
  unfold policy_map_program.check_map_control_admissibility
  apply WP.spec_bind (map_control_claims_spec program maps witness event eventInside nativeInside conditions proofs B C D L A E budget)
  intro constructed established
  cases constructed with
  | None => simp
  | Some group =>
    apply WP.spec_bind (check_claim_group_spec group.state.deref group.claims proofs 0#usize B C established.1)
    intro checked hchecked
    cases checked with
    | Rejected reason => simp
    | Refuted kind location violation => simp
    | Established next =>
      by_cases complete : next = Slice.len proofs
      · rw [ite_eq_left complete, spec_ok]
        refine ⟨control_admissible_of_checked program maps witness _ _ budget.global.base.transition
          budget.global.base.maintenance conditions.val B C A group established.2 hchecked.2.2, ?_⟩
        have count := hchecked.1
        have targets := established.2.targets.length
        have consumed : proofs.val.length = group.claims.targets.val.length := by
          simpa only [complete, Slice.len, Nat.zero_add] using count
        exact consumed.trans targets
      · simp [complete]

end SemArb.Realization.PolicyMapControl
