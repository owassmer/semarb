import SemArb.Realization.PolicyMapSupport
import SemArb.Realization.PolicyMapFrame
import SemArb.Realization.PolicyGrowthResources

/-! Joint-map claim storage is derived from the original expressions, native map
declarations and proof syntax. Bounds on syntax and machine representation impose no
bound on the values of the source state or on future native keys. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000

namespace SemArb.Realization.PolicyMapResources

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyInvariant
open SemArb.Realization.PolicyInvariantProgram SemArb.Realization.PolicyProgramResources
open SemArb.Realization.PolicyState SemArb.Realization.PolicyStateCost
open SemArb.Realization.PolicyGrowthResources SemArb.Realization.PolicyMapClaims
open SemArb.Realization.PolicyMapSupport SemArb.Realization.PolicyMapStorage
open SemArb.Realization.PolicyMapEventClaims SemArb.Realization.PolicyMapSuccessor
open SemArb.Realization.PolicyMapLookup SemArb.Realization.PolicyMapCoordinates

theorem state_form_source_storage_spec (state : Slice Std.Usize) (expression : Expression)
    (B C : Nat) (hwf : ScalarExprWF expression) (hstate : state.val.length < Usize.max)
    (hform : formLimbCap expression ≤ B) (hcost : remainderCost B expression ≤ C)
    (hcapacity : 2 * (B + 1) + 4 < Usize.max) :
    policy_state.state_form state expression ⦃ ConstraintStorage B C ⦄ := by
  apply spec_mono (state_form_storage_spec state expression B hwf hstate (by omega))
  intro form hformResult
  exact ⟨(formRep_mono state.val (expressionValue expression) (formLimbCap expression) B
    form hformResult.1 hform).2.1, le_trans hformResult.2 hcost⟩

theorem state_form_syntax_storage_spec (state : Slice Std.Usize) (expression : Expression)
    (B C D : Nat) (hwf : ScalarExprWF expression) (hstate : state.val.length < Usize.max)
    (hsyntax : expressionCost 0 expression ≤ D) (hform : D ≤ B)
    (hcost : 3 * (B + 1) * D ≤ C) (hcapacity : 2 * (B + 1) + 4 < Usize.max) :
    policy_state.state_form state expression ⦃ ConstraintStorage B C ⦄ := by
  apply state_form_source_storage_spec state expression B C hwf hstate
    (le_trans (form_cap_from_syntax expression) (le_trans hsyntax hform))
    (le_trans (remainder_cost_from_syntax expression B)
      (le_trans (Nat.mul_le_mul_left (3 * (B + 1)) hsyntax) hcost)) hcapacity

/-- The common predicate appender retains every normalized row's representation,
including rows appended by default-cell initial claims. -/
theorem append_predicates_storage_spec (state : Slice Std.Usize)
    (original : alloc.vec.Vec policy_invariant.StateConstraint) (expressions : Slice Expression)
    (B C : Nat) (hstate : state.val.length < Usize.max)
    (hcapacity : original.val.length + expressions.val.length < Usize.max)
    (horiginal : ConstraintsStorage B C original.val) (hwf : InputsWF expressions.val)
    (hform : ∀ expression ∈ expressions.val, formLimbCap expression ≤ B)
    (hcost : ∀ expression ∈ expressions.val, remainderCost B expression ≤ C)
    (harithmetic : 2 * (B + 1) + 4 < Usize.max) :
    policy_map.append_predicates state original expressions ⦃ output =>
      output.val.length = original.val.length + expressions.val.length ∧
      ConstraintsStorage B C output.val ⦄ := by
  unfold policy_map.append_predicates policy_map.append_predicates_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize =>
      expressions.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize =>
      s.2.val ≤ expressions.val.length ∧ s.1.val.length = original.val.length + s.2.val ∧
      ConstraintsStorage B C s.1.val)
  · rintro ⟨output, index⟩ ⟨hile, hlength, hbefore⟩
    dsimp only at *
    unfold policy_map.append_predicates_loop.body
    by_cases hlt : index < Slice.len expressions
    · rw [ite_eq_left hlt]
      have hi : index.val < expressions.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec expressions index hi), ok_bind]
      apply WP.spec_bind (state_form_source_storage_spec state (expressions.val[index.val]'hi) B C
        (hwf _ (List.getElem_mem hi)) hstate (hform _ (List.getElem_mem hi))
        (hcost _ (List.getElem_mem hi)) harithmetic)
      intro form hformResult
      apply WP.spec_bind (alloc.vec.Vec.push_spec output form (by omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro index1 hindex1
      have hv : index1.val = index.val + 1 := by simpa using hindex1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · simp only [hnext, List.length_append, List.length_cons, List.length_nil, hlength, hv,
          Nat.add_assoc, Nat.zero_add]
      · rw [hnext]
        exact constraints_storage_append B C output.val [form] hbefore
          (by intro row hrow; simpa only [List.mem_singleton.mp hrow] using hformResult)
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = expressions.val.length := by
        have : ¬index.val < expressions.val.length := by simpa [Slice.len] using hlt
        omega
      exact ⟨by simpa only [hend] using hlength, hbefore⟩
  · exact ⟨by simp, by simp, horiginal⟩

structure AppendedStorage (original : policy_map.MapClaimGroup) (count B C : Nat)
    (output : policy_map.MapClaimGroup) : Prop where
  state : output.state = original.state
  bounds : output.claims.bounds = original.claims.bounds
  targets : output.claims.targets = original.claims.targets
  count_eq : output.claims.premises.val.length = original.claims.premises.val.length + count
  premises : ConstraintsStorage B C output.claims.premises.val

theorem append_expressions_storage_spec (group : policy_map.MapClaimGroup) (expressions : Slice Expression)
    (B C : Nat) (hstate : group.state.val.length < Usize.max)
    (hcapacity : group.claims.premises.val.length + expressions.val.length < Usize.max)
    (horiginal : ConstraintsStorage B C group.claims.premises.val) (hwf : InputsWF expressions.val)
    (hform : ∀ expression ∈ expressions.val, formLimbCap expression ≤ B)
    (hcost : ∀ expression ∈ expressions.val, remainderCost B expression ≤ C)
    (harithmetic : 2 * (B + 1) + 4 < Usize.max) :
    policy_map_program.append_expressions group expressions
      ⦃ AppendedStorage group expressions.val.length B C ⦄ := by
  unfold policy_map_program.append_expressions policy_map_program.append_expressions_loop
  apply loop.spec_decr_nat
    (measure := fun s : policy_map.MapClaimGroup × Std.Usize => expressions.val.length - s.2.val)
    (inv := fun s : policy_map.MapClaimGroup × Std.Usize => s.2.val ≤ expressions.val.length ∧
      AppendedStorage group s.2.val B C s.1)
  · rintro ⟨current, index⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map_program.append_expressions_loop.body
    by_cases hlt : index < Slice.len expressions
    · rw [ite_eq_left hlt]
      have hi : index.val < expressions.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec expressions index hi), ok_bind]
      apply WP.spec_bind (state_form_source_storage_spec (alloc.vec.Vec.deref current.state)
        (expressions.val[index.val]'hi) B C (hwf _ (List.getElem_mem hi))
        (by simpa [alloc.vec.Vec.deref, hbefore.state] using hstate)
        (hform _ (List.getElem_mem hi)) (hcost _ (List.getElem_mem hi)) harithmetic)
      intro form hformResult
      apply WP.spec_bind (alloc.vec.Vec.push_spec current.claims.premises form (by
        have := hbefore.count_eq
        omega))
      intro premises hpremises
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro index1 hindex1
      have hv : index1.val = index.val + 1 := by simpa using hindex1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, hbefore.state, hbefore.bounds, hbefore.targets, ?_, ?_⟩, by omega⟩
      · simp only [hpremises, List.length_append, List.length_cons, List.length_nil, hbefore.count_eq, hv,
          Nat.add_assoc, Nat.zero_add]
      · rw [hpremises]
        exact constraints_storage_append B C current.claims.premises.val [form] hbefore.premises
          (by intro row hrow; simpa only [List.mem_singleton.mp hrow] using hformResult)
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = expressions.val.length := by
        have : ¬index.val < expressions.val.length := by simpa [Slice.len] using hlt
        omega
      simpa only [hend] using hbefore
  · exact ⟨by simp, rfl, rfl, rfl, by simp, horiginal⟩

theorem lifted_constraint_storage (old new B C : Nat)
    (original lifted : policy_invariant.StateConstraint)
    (hlifted : LiftedConstraint old new original lifted)
    (horiginal : ConstraintStorage B C original) : ConstraintStorage B C lifted := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro q hq
    simp only [alloc.vec.Vec.deref, Slice.from_val] at hq
    rw [hlifted.2.1] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact horiginal.1.1 q (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hq)
    · have heq : q = num.Q.Zero := (List.mem_replicate.mp hq).2
      subst q
      simp [QWF, qLimbs]
  · simpa only [hlifted.2.2] using horiginal.1.2
  · simpa only [hlifted.2.2] using horiginal.2

theorem lifted_constraints_storage (old new B C : Nat)
    (original lifted : List policy_invariant.StateConstraint)
    (hlifted : List.Forall₂ (LiftedConstraint old new) original lifted)
    (horiginal : ConstraintsStorage B C original) : ConstraintsStorage B C lifted := by
  induction hlifted with
  | nil => simp [ConstraintsStorage]
  | @cons left right lefts rights hrow hrows ih =>
    intro row hrowmem
    rcases List.mem_cons.mp hrowmem with hhead | htail
    · subst row
      exact lifted_constraint_storage old new B C left right hrow (horiginal left (by simp))
    · exact ih (fun row hmem => horiginal row (List.mem_cons_of_mem _ hmem)) row htail

theorem normalized_row_storage (state : List Std.Usize) (expression : Expression)
    (form : policy_invariant.StateConstraint) (B C D : Nat)
    (hform : FormRep state (expressionValue expression) (formLimbCap expression) form)
    (hcost : expressionCost 0 form.remainder ≤ remainderCost 0 expression)
    (hsource : expressionCost 0 expression ≤ D) (hcoefficient : D ≤ B)
    (hremainder : 3 * (B + 1) * D ≤ C) : ConstraintStorage B C form := by
  refine ⟨(formRep_mono state (expressionValue expression) (formLimbCap expression) B form
    hform (le_trans (form_cap_from_syntax expression) (le_trans hsource hcoefficient))).2.1, ?_⟩
  have hf := expression_cost_from_syntax form.remainder B
  have he := remainder_cost_from_syntax expression 0
  nlinarith

theorem equality_forms_storage (state : List Std.Usize) (expression : Expression)
    (positive negative : policy_invariant.StateConstraint) (B C D : Nat)
    (forms : PolicyMapSubstitution.EqualityForms state expression 0 positive negative)
    (hsource : expressionCost 0 expression ≤ D) (hcoefficient : D + 1 ≤ B)
    (hremainder : (B + 1) * (3 * D + 3) ≤ C) : ConstraintsStorage B C [positive, negative] := by
  have hform : formLimbCap expression ≤ D := le_trans (form_cap_from_syntax expression) hsource
  have hpositive : ConstraintStorage B C positive := by
    apply normalized_row_storage state expression positive B C D forms.1 forms.2.1 hsource (by omega)
    nlinarith
  have hnegative : ConstraintStorage B C negative := by
    refine ⟨(formRep_mono state (fun env => -expressionValue expression env) (formLimbCap expression + 1)
      B negative forms.2.2.1 (by omega)).2.1, ?_⟩
    have hc := expression_cost_from_syntax negative.remainder B
    have he := remainder_cost_from_syntax expression 0
    have hn := forms.2.2.2
    nlinarith
  intro row hrow
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl
  · exact hpositive
  · exact hnegative

theorem event_target_row_storage (state : List Std.Usize) (program : policy_invariant.InvariantProgram)
    (source : policy_invariant.InvariantEvent) (hwf : TransitionWF source.transition)
    (schema : policy_map.MapSchema) (accesses : List policy_map.MapAccess)
    (selected : opt.Opt Std.Usize) (predicate : Expression) (target : policy_invariant.StateConstraint)
    (B C D : Nat) (hrow : TargetRow state program source hwf schema accesses selected predicate target)
    (hsource : eventPredicateCost 0 source accesses selected predicate ≤ D) (hcoefficient : D ≤ B)
    (hremainder : 3 * (B + 1) * D ≤ C) : ConstraintStorage B C target := by
  obtain ⟨_, expression, _hmeaning, hcost, hform, hremainderCost⟩ := hrow
  exact normalized_row_storage state expression target B C D hform hremainderCost
    (le_trans hcost hsource) hcoefficient hremainder

theorem residual_cost_counts_mono (states states' premises premises' B C : Nat)
    (hs : states ≤ states') (hp : premises ≤ premises') :
    residualCost states premises B C ≤ residualCost states' premises' B C := by
  have hinner : B + premises * (2 * B + 1) + B + 4 ≤
      B + premises' * (2 * B + 1) + B + 4 := by
    have := Nat.mul_le_mul_right (2 * B + 1) hp
    omega
  have hstate := Nat.mul_le_mul hs hinner
  have hpremise := Nat.mul_le_mul_right (B + C + 4) hp
  unfold residualCost
  omega

theorem normalization_storage_mono (left right : Nat) (h : left ≤ right) :
    PolicyNormalization.normalizationStorage left ≤ PolicyNormalization.normalizationStorage right := by
  have hs := Nat.mul_self_le_mul_self (Nat.add_le_add_right h 1)
  unfold PolicyNormalization.normalizationStorage
  simp only [pow_two]
  omega

/-- Counts and arithmetic capacity of original source/witness syntax. The claim
constructor separately proves that every generated vector fits these counts. -/
structure GroupBudget (states targets premises bounds proofCount B C : Nat)
    (proofs : List policy_invariant.ImplicationProof) : Prop where
  state_length : states < Usize.max
  target_length : targets < Usize.max
  premise_length : premises < Usize.max
  bounds_length : bounds < Usize.max
  proof_length : proofCount < Usize.max
  coefficient_bound : 1 ≤ B
  expression_bound : 2 * B + 6 ≤ C
  coefficient_capacity : 2 * (B + premises * (2 * B + 1) + 2 * B) + 4 < Usize.max
  expression_capacity : PolicyNormalization.normalizationStorage (residualCost states premises B C) < Usize.max
  proof_capacity : ∀ proof ∈ proofs, ImplicationCapacity states premises B C proof

theorem group_resources_of_budget (state : Slice Std.Usize) (claims : policy_invariant.InvariantClaimGroup)
    (proofs : Slice policy_invariant.ImplicationProof) (S T P N F B C : Nat)
    (budget : GroupBudget S T P N F B C proofs.val)
    (htargets : ConstraintsStorage B C claims.targets.val)
    (hpremises : ConstraintsStorage B C claims.premises.val)
    (hbounds : PolicyInterval.BoundsRepresentation claims.bounds.deref B)
    (hproofs : ∀ proof ∈ proofs.val, ImplicationProofResources B proof)
    (hs : state.val.length ≤ S) (ht : claims.targets.val.length ≤ T)
    (hp : claims.premises.val.length ≤ P) (hn : claims.bounds.val.length ≤ N)
    (hf : proofs.val.length ≤ F) : GroupResources state claims proofs B C := by
  refine ⟨fun target h => (htargets target h).1, fun premise h => (hpremises premise h).1,
    fun target h => (htargets target h).2, fun premise h => (hpremises premise h).2,
    hbounds, hproofs, lt_of_le_of_lt hs budget.state_length, lt_of_le_of_lt ht budget.target_length,
    lt_of_le_of_lt hp budget.premise_length, lt_of_le_of_lt hn budget.bounds_length,
    lt_of_le_of_lt hf budget.proof_length, budget.coefficient_bound, budget.expression_bound, ?_, ?_, ?_⟩
  · have := Nat.mul_le_mul_right (2 * B + 1) hp
    have := budget.coefficient_capacity
    omega
  · exact lt_of_le_of_lt (normalization_storage_mono _ _
      (residual_cost_counts_mono _ _ _ _ B C hs hp)) budget.expression_capacity
  · intro proof member
    exact implication_capacity_mono S P state.val.length claims.premises.val.length B C C proof proof
      (budget.proof_capacity proof member) hs (Nat.add_le_add_right hp _) (Nat.le_refl _)

theorem support_origin_state (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_map_program.MapEvent) (original output : policy_map.MapClaimGroup)
    (origin : MapSupportOrigin program maps witness source original output) : output.state = original.state := by
  induction origin with
  | start => rfl
  | append _ _ _ _ _ _ _ _ appended ih => exact appended.state.trans ih

theorem support_origin_storage (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_map_program.MapEvent) (original output : policy_map.MapClaimGroup)
    (origin : MapSupportOrigin program maps witness source original output) (B C D : Nat)
    (horiginal : ConstraintsStorage B C original.claims.premises.val)
    (hstate : original.state.val.length < Usize.max)
    (hsource : ∀ (index : Nat) (hi : index < maps.maps.val.length),
      LookupSourceStorage program (maps.maps.val[index]'hi).schema
        (accessesAt source index) (predicatesAt witness index) D)
    (hcount : ∀ (index : Nat) (_hi : index < maps.maps.val.length),
      lookupCount (accessesAt source index).val (predicatesAt witness index).val < Usize.max)
    (hcoefficient : D ≤ B) (hremainder : 3 * (B + 1) * D ≤ C)
    (harithmetic : 2 * (B + 1) + 4 < Usize.max) :
    output.claims.premises.val.length < Usize.max → ConstraintsStorage B C output.claims.premises.val := by
  induction origin with
  | start => intro _; exact horiginal
  | append before after index hi expressions previous lookupRun appendRun appended ih =>
    intro hlength
    have hbeforeLength : before.claims.premises.val.length < Usize.max := by
      have := appended.count
      omega
    have hr := hsource index hi
    have hlookup := conjoin_spec _ _ _
      (map_lookup_constraints_spec program (maps.maps.val[index]'hi).schema
        (accessesAt source index) (predicatesAt witness index)
        hr.predicate_representation hr.keys hr.shapes hr.dimension hr.template_length
        hr.access_length hr.predicate_length (hcount index hi))
      (map_lookup_cost_spec program (maps.maps.val[index]'hi).schema
        (accessesAt source index) (predicatesAt witness index) 0 D
        hr.predicate_representation hr.keys hr.shapes hr.dimension hr.template_length
        hr.access_length hr.predicate_length (hcount index hi) hr.alias_cost hr.lookup_cost)
    rw [lookupRun, spec_ok] at hlookup
    have hforms : ∀ expression ∈ expressions.deref.val, formLimbCap expression ≤ B := by
      intro expression he
      have hc := hlookup.2 expression (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using he)
      exact le_trans (form_cap_from_syntax expression) (le_trans hc hcoefficient)
    have hcosts : ∀ expression ∈ expressions.deref.val, remainderCost B expression ≤ C := by
      intro expression he
      have hc := hlookup.2 expression (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using he)
      exact le_trans (remainder_cost_from_syntax expression B)
        (le_trans (Nat.mul_le_mul_left (3 * (B + 1)) hc) hremainder)
    have hchecked := append_expressions_storage_spec before expressions.deref B C
      (by simpa only [support_origin_state program maps witness source original before previous] using hstate)
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val, ← appended.count] using hlength)
      (ih hbeforeLength) (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hlookup.1.2.1)
      hforms hcosts harithmetic
    rw [appendRun, spec_ok] at hchecked
    exact hchecked.premises

theorem append_map_support_resources_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (event : Std.Usize) (hevent : event.val < maps.events.val.length) («omit» : opt.Opt Std.Usize)
    (group : policy_map.MapClaimGroup) (proofs : Slice policy_invariant.ImplicationProof)
    (B C D L S T P N F : Nat)
    (original : GroupResources group.state.deref group.claims proofs B C)
    (hstate : group.state.val.length ≤ S) (htargets : group.claims.targets.val.length ≤ T)
    (hpremises : group.claims.premises.val.length ≤ P) (hbounds : group.claims.bounds.val.length ≤ N)
    (hproofs : proofs.val.length ≤ F)
    (budget : GroupBudget S T (P + maps.maps.val.length * L) N F B C proofs.val)
    (hmaplen : maps.maps.val.length < Usize.max)
    (haccesses : (maps.events.val[event.val]'hevent).accesses.val.length = maps.maps.val.length)
    (hpredicates : witness.predicates.val.length = maps.maps.val.length)
    (hsource : ∀ (index : Nat) (hi : index < maps.maps.val.length),
      LookupSourceStorage program (maps.maps.val[index]'hi).schema
        (accessesAt (maps.events.val[event.val]'hevent) index) (predicatesAt witness index) D)
    (hcount : ∀ (index : Nat) (_hi : index < maps.maps.val.length),
      lookupCount (accessesAt (maps.events.val[event.val]'hevent) index).val
        (predicatesAt witness index).val ≤ L)
    (hcoefficient : D ≤ B) (hremainder : 3 * (B + 1) * D ≤ C) :
    policy_map_program.append_map_support program maps witness event «omit» group ⦃ result =>
      GroupResources result.2.state.deref result.2.claims proofs B C ∧
      result.2.claims.premises.val.length ≤ P + maps.maps.val.length * L ∧
      JointSupportEstablished program maps witness (maps.events.val[event.val]'hevent) group result.2 ⦄ := by
  apply spec_mono (append_map_support_spec program maps witness event hevent «omit» group L D hmaplen
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using original.state_length)
    haccesses hpredicates hsource hcount (by have := budget.premise_length; omega))
  intro result hresult
  have htotal : result.2.claims.premises.val.length ≤ P + maps.maps.val.length * L := by
    have := hresult.1
    omega
  have hlookupCount : ∀ (index : Nat) (hi : index < maps.maps.val.length),
      lookupCount (accessesAt (maps.events.val[event.val]'hevent) index).val
        (predicatesAt witness index).val < Usize.max := by
    intro index hi
    have hc := hcount index hi
    have hl : L ≤ maps.maps.val.length * L := by
      have := Nat.mul_le_mul_right L (show 1 ≤ maps.maps.val.length by omega)
      simpa only [Nat.one_mul] using this
    have := budget.premise_length
    omega
  have hp := support_origin_storage program maps witness (maps.events.val[event.val]'hevent)
    group result.2 hresult.2.origin B C D
    (fun row hrow => ⟨original.premises row hrow, original.premise_cost row hrow⟩)
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using original.state_length)
    hsource hlookupCount hcoefficient hremainder
    (by have := budget.coefficient_bound; have := budget.coefficient_capacity; omega)
    (lt_of_le_of_lt htotal budget.premise_length)
  refine ⟨?_, htotal, hresult.2⟩
  apply group_resources_of_budget result.2.state.deref result.2.claims proofs
    S T (P + maps.maps.val.length * L) N F B C budget
    (by simpa only [hresult.2.targets] using
      (show ConstraintsStorage B C group.claims.targets.val from fun row hrow =>
        ⟨original.targets row hrow, original.target_cost row hrow⟩)) hp
    (by simpa only [hresult.2.bounds] using original.bounds) original.proof_resources
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val, hresult.2.state] using hstate)
    (by simpa only [hresult.2.targets] using htargets) htotal
    (by simpa only [hresult.2.bounds] using hbounds) hproofs

end SemArb.Realization.PolicyMapResources
