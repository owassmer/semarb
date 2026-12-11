import SemArb.Realization.PolicyMapJointResources
import SemArb.Realization.PolicyMapSemantics

/-! A joint cell proof may use every map's original lookup instances. Its implication
is applied with all of those premises, and only its unchanged target is transferred to
the native-cell meaning. No proof is moved to a weaker premise set. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyMapJointSemantics

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyInvariant
open SemArb.Realization.PolicyInvariantProgram SemArb.Realization.PolicyProgramVerification
open SemArb.Realization.PolicyMapSubstitution SemArb.Realization.PolicyMapCoordinates
open SemArb.Realization.PolicyMapSuccessor SemArb.Realization.PolicyMapClaims
open SemArb.Realization.PolicyMapLookup SemArb.Realization.PolicyMapSemantics
open SemArb.Realization.PolicyMapEventClaims SemArb.Realization.PolicyMapSupport
open SemArb.Realization.PolicyMapJointResources SemArb.Realization.PolicyMapFrame

theorem supported_group_targets (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_map_program.MapEvent) (base output : policy_map.MapClaimGroup)
    (appended : JointSupportEstablished program maps witness source base output)
    (checked : GroupThrough output.state.deref output.claims output.claims.targets.val.length)
    (env : Std.Usize → ℚ) (box : PolicyInterval.BoxContains base.claims.bounds.deref env)
    (premises : ConstraintsHold base.state.val base.claims.premises.val env)
    (lookups : JointLookupConditions program maps witness source env) :
    ConstraintsHold base.state.val base.claims.targets.val env := by
  have holds := map_group_holds output checked env
    (by simpa only [appended.bounds] using box)
    (by simpa only [appended.state] using appended.premises env premises lookups)
  simpa only [appended.state, appended.targets] using holds

theorem joint_cell_established (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (event map : Std.Usize) (hevent : event.val < program.events.val.length)
    (hnative : event.val < maps.events.val.length) (hmap : map.val < maps.maps.val.length)
    (wf : TransitionWF (program.events.val[event.val]'hevent).transition)
    (selected : opt.Opt Std.Usize) (group : policy_map.MapClaimGroup)
    (origin : CellEventOrigin program maps witness event map hevent hnative hmap wf selected group)
    (checked : GroupThrough group.state.deref group.claims group.claims.targets.val.length)
    (env : Std.Usize → ℚ) (box : PolicyInterval.BoxContains program.bounds.deref env)
    (support : SourceSupport program witness.global (program.events.val[event.val]'hevent) env)
    (lookups : JointLookupConditions program maps witness (maps.events.val[event.val]'hnative) env)
    (outside : UnequalSupport (maps.maps.val[map.val]'hmap).schema
      (accessesAt (maps.events.val[event.val]'hnative) map.val).val
      (predicatesAt witness map.val).val selected env) :
    ExpressionsHold (predicatesAt witness map.val).val
      (eventEnvironment program.dimension (program.events.val[event.val]'hevent) wf
        (maps.maps.val[map.val]'hmap).schema (accessesAt (maps.events.val[event.val]'hnative) map.val).val
        selected env) := by
  obtain ⟨base, _executed, meaning, _appended, supportMeaning⟩ := origin
  apply (meaning.targets env).mp
  exact supported_group_targets program maps witness _ base group supportMeaning checked env
    (by simpa only [meaning.bounds] using box)
    (meaning.premises env support (lookups map.val hmap) outside) lookups

theorem joint_frame_established (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (event map : Std.Usize) (hevent : event.val < program.events.val.length)
    (hnative : event.val < maps.events.val.length) (hmap : map.val < maps.maps.val.length)
    (wf : TransitionWF (program.events.val[event.val]'hevent).transition)
    (aggregate : policy_map.MapAggregate) (group : policy_map.MapClaimGroup)
    (origin : JointFrameOrigin program maps witness event map hevent hnative hmap wf aggregate group)
    (checked : GroupThrough group.state.deref group.claims group.claims.targets.val.length)
    (env : Std.Usize → ℚ) (box : PolicyInterval.BoxContains program.bounds.deref env)
    (support : SourceSupport program witness.global (program.events.val[event.val]'hevent) env)
    (lookups : JointLookupConditions program maps witness (maps.events.val[event.val]'hnative) env)
    (outside : UnequalSupport (maps.maps.val[map.val]'hmap).schema
      (accessesAt (maps.events.val[event.val]'hnative) map.val).val
      (predicatesAt witness map.val).val .None env) :
    expressionValue aggregate.contribution
      (nativeEnvironment program.dimension (program.events.val[event.val]'hevent) wf env) =
      expressionValue aggregate.contribution env := by
  obtain ⟨base, _executed, meaning, _appended, supportMeaning⟩ := origin
  apply (meaning.targets env).mp
  exact supported_group_targets program maps witness _ base group supportMeaning checked env
    (by simpa only [meaning.bounds] using box)
    (meaning.premises env support (lookups map.val hmap) outside) lookups

end SemArb.Realization.PolicyMapJointSemantics
