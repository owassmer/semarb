import SemArb.Realization.PolicyMapSubstitution
import SemArb.Realization.PolicyInvariantProgram

/-! Shared claim wrappers preserve source state, premises and bounds. An aggregate
equality replaces its target list with the two actual inequality signs. -/

set_option autoImplicit false

namespace SemArb.Realization.PolicyMapProgramClaims

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyMapSubstitution SemArb.Realization.PolicyState

theorem global_group_eq (program : policy_invariant.InvariantProgram)
    (claims : policy_invariant.InvariantClaimGroup) :
    policy_map_program.global_group program claims = ok ⟨program.state, claims⟩ := by
  simp only [policy_map_program.global_group,
    vector_clone_eq core.clone.CloneUsize program.state (fun _ _ => rfl), ok_bind]

theorem global_group_spec (program : policy_invariant.InvariantProgram)
    (claims : policy_invariant.InvariantClaimGroup) :
    policy_map_program.global_group program claims
      ⦃ group => group.state = program.state ∧ group.claims = claims ⦄ := by
  rw [global_group_eq, spec_ok]
  exact ⟨rfl, rfl⟩

theorem append_expression_spec (target : alloc.vec.Vec Expression) (expression : Expression)
    (hcapacity : target.val.length < Usize.max) :
    policy_map_program.append_expression target expression
      ⦃ output => output.val = target.val ++ [expression] ⦄ := by
  exact alloc.vec.Vec.push_spec target expression hcapacity

structure EqualityTargetsEstablished (original : policy_map.MapClaimGroup) (expression : Expression)
    (B : Nat) (output : policy_map.MapClaimGroup) : Prop where
  state : output.state = original.state
  premises : output.claims.premises = original.claims.premises
  bounds : output.claims.bounds = original.claims.bounds
  forms : ∃ positive negative, output.claims.targets.val = [positive, negative] ∧
    EqualityForms original.state.val expression B positive negative

theorem equality_targets_spec (group : policy_map.MapClaimGroup) (expression : Expression) (B : Nat)
    (he : ScalarExprWF expression) (hlen : group.state.val.length < Usize.max)
    (hcap : 2 * (formLimbCap expression + 2) + 4 < Usize.max) :
    policy_map_program.equality_targets group expression
      ⦃ EqualityTargetsEstablished group expression B ⦄ := by
  have equal : policy_map_program.equality_targets group expression = (do
      let targets ← policy_map.append_equality (alloc.vec.Vec.deref group.state)
        (alloc.vec.Vec.new policy_invariant.StateConstraint) expression
      ok { group with claims := { group.claims with targets := targets } }) := by
    simp only [policy_map_program.equality_targets, policy_map.append_equality, Aeneas.Std.bind_assoc]
  rw [equal]
  apply WP.spec_bind (append_equality_spec (alloc.vec.Vec.deref group.state)
    (alloc.vec.Vec.new policy_invariant.StateConstraint) expression B he
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hlen)
    (by change 0 + 2 < Usize.max; omega) hcap)
  rintro targets ⟨positive, negative, ht, hforms⟩
  rw [spec_ok]
  exact ⟨rfl, rfl, rfl, positive, negative, by simpa using ht,
    by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hforms⟩

theorem equality_targets_count (group : policy_map.MapClaimGroup) (expression : Expression) (B : Nat)
    (output : policy_map.MapClaimGroup) (established : EqualityTargetsEstablished group expression B output) :
    output.claims.targets.val.length = 2 := by
  obtain ⟨positive, negative, ht, _⟩ := established.forms
  simp only [ht, List.length_cons, List.length_nil]

theorem equality_targets_hold_iff (group : policy_map.MapClaimGroup) (expression : Expression) (B : Nat)
    (output : policy_map.MapClaimGroup) (established : EqualityTargetsEstablished group expression B output)
    (env : Std.Usize → ℚ) : ConstraintsHold output.state.val output.claims.targets.val env ↔
      expressionValue expression env = 0 := by
  obtain ⟨positive, negative, ht, hforms⟩ := established.forms
  simp only [established.state, ht, ConstraintsHold, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  exact equality_forms_iff group.state.val expression B positive negative hforms env

end SemArb.Realization.PolicyMapProgramClaims
