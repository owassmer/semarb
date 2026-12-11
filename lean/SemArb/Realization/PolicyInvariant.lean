import SemArb.Realization.PolicyInvariantBase
import SemArb.Realization.PolicyNormalization
import SemArb.Realization.PolicyConditionClaims

/-! Verification of every original joint-source implication, with exact affine
normalization inside each source-supported proof region. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyInvariant

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.LinearKernel SemArb.Realization.GrowthLinear SemArb.Realization.Sparse
open SemArb.Realization.PolicyCondition SemArb.Realization.PolicyConditionClaims
open scoped BigOperators

def conditionDepth : policy_invariant.ImplicationProof → Nat
  | .Region _ => 0
  | .Split _ _ lower upper => max (conditionDepth lower) (conditionDepth upper)
  | .Bounds _ _ lower upper child => max (max (conditionDepth lower) (conditionDepth upper)) (conditionDepth child)
  | .Condition _ _ whenLe otherwise => 1 + max (conditionDepth whenLe) (conditionDepth otherwise)

def proofGuardCost (B : Nat) : policy_invariant.ImplicationProof → Nat
  | .Region _ => 0
  | .Split _ _ lower upper => max (proofGuardCost B lower) (proofGuardCost B upper)
  | .Bounds _ _ lower upper child => max (max (proofGuardCost B lower) (proofGuardCost B upper)) (proofGuardCost B child)
  | .Condition left right whenLe otherwise =>
      max (max (PolicyStateCost.remainderCost B (.Add right (.Neg left)))
          (PolicyStateCost.remainderCost B (.Add left (.Neg right))))
        (max (proofGuardCost B whenLe) (proofGuardCost B otherwise))

/-- Capacity of the finite proof representation, including its added halfspace
premises. Neither this count nor this limb budget restricts a financial coordinate. -/
def ImplicationCapacity (stateCount premiseCount B C : Nat) (proof : policy_invariant.ImplicationProof) : Prop :=
  2 * (B + (premiseCount + conditionDepth proof) * (2 * B + 1) + 2 * B) + 4 < Usize.max ∧
  PolicyNormalization.normalizationStorage
    (residualCost stateCount (premiseCount + conditionDepth proof) B (max C (proofGuardCost B proof))) < Usize.max

theorem implication_capacity_mono (states premises nextStates nextPremises B C nextC : Nat)
    (proof next : policy_invariant.ImplicationProof)
    (capacity : ImplicationCapacity states premises B C proof)
    (stateCount : nextStates ≤ states)
    (premiseCount : nextPremises + conditionDepth next ≤ premises + conditionDepth proof)
    (expressionBound : max nextC (proofGuardCost B next) ≤ max C (proofGuardCost B proof)) :
    ImplicationCapacity nextStates nextPremises B nextC next := by
  refine ⟨lt_of_le_of_lt ?_ capacity.1, lt_of_le_of_lt ?_ capacity.2⟩
  · exact Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.mul_le_mul_right (2 * B + 1) premiseCount) B) (2 * B))) 4
  · unfold PolicyNormalization.normalizationStorage residualCost
    gcongr

theorem implication_capacity_base (states premises B C : Nat) (proof : policy_invariant.ImplicationProof)
    (capacity : ImplicationCapacity states premises B C proof) :
    2 * (B + premises * (2 * B + 1) + 2 * B) + 4 < Usize.max ∧
    PolicyNormalization.normalizationStorage (residualCost states premises B C) < Usize.max := by
  have base := implication_capacity_mono states premises states premises B C C proof (.Region (alloc.vec.Vec.new num.Q))
    capacity (Nat.le_refl _) (by simp [conditionDepth]) (by simp [proofGuardCost])
  simpa [ImplicationCapacity, conditionDepth, proofGuardCost] using base

def ImplicationProofResources (B : Nat) : policy_invariant.ImplicationProof → Prop
  | .Region multipliers => SliceWF (alloc.vec.Vec.deref multipliers) B
  | .Split _ point lower upper => QWF point ∧ qLimbs point ≤ B ∧
      ImplicationProofResources B lower ∧ ImplicationProofResources B upper
  | .Bounds _ interval lower upper child => PolicyInterval.IntervalRepresentation interval B ∧
      ImplicationProofResources B lower ∧ ImplicationProofResources B upper ∧
      ImplicationProofResources B child
  | .Condition left right whenLe otherwise => ScalarExprWF left ∧ ScalarExprWF right ∧
      PolicyState.formLimbCap (.Add right (.Neg left)) ≤ B ∧
      PolicyState.formLimbCap (.Add left (.Neg right)) ≤ B ∧
      ImplicationProofResources B whenLe ∧ ImplicationProofResources B otherwise

def ImplicationStatement (state : Slice Std.Usize) (target : policy_invariant.StateConstraint)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound) : Prop :=
  ∀ env, PolicyInterval.BoxContains bounds env →
    (∀ j, j < premises.val.length → 0 ≤ constraintValue state.val (constraintAt premises j) env) →
    0 ≤ constraintValue state.val target env

def ImplicationResult (state : Slice Std.Usize) (target : policy_invariant.StateConstraint)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound) :
    certificate.Verdict Unit → Prop
  | .Established _ => ImplicationStatement state target premises bounds
  | .Refuted _ _ _ | .Rejected _ => True

theorem conditioned_implication_resources (state : Slice Std.Usize)
    (target : policy_invariant.StateConstraint) (premises : Slice policy_invariant.StateConstraint)
    (bounds : Slice Bound) (left right : Expression) (whenLe : Bool) (B C D : Nat)
    (child : policy_invariant.Implication)
    (established : ConditionedImplication state target premises bounds left right whenLe B child)
    (ht : ConstraintResources target B) (hp : ∀ premise ∈ premises.val, ConstraintResources premise B)
    (htcost : expressionCost B target.remainder ≤ C)
    (hpcost : ∀ premise ∈ premises.val, expressionCost B premise.remainder ≤ C)
    (hb : PolicyInterval.BoundsRepresentation bounds B) (hCD : C ≤ D)
    (guardLimb : PolicyState.formLimbCap (branchGuard left right whenLe) ≤ B)
    (guardCost : PolicyStateCost.remainderCost B (branchGuard left right whenLe) ≤ D) :
    ConstraintResources child.target B ∧
    (∀ premise ∈ child.premises.val, ConstraintResources premise B) ∧
    expressionCost B child.target.remainder ≤ D ∧
    (∀ premise ∈ child.premises.val, expressionCost B premise.remainder ≤ D) ∧
    PolicyInterval.BoundsRepresentation child.bounds.deref B ∧
    child.premises.val.length = premises.val.length + 1 ∧
    child.bounds.val = bounds.val := by
  obtain ⟨targetEqual, guard, guardRep, guardRemainder, premiseList, boundsEqual⟩ := established
  have guardResources := (PolicyState.formRep_mono state.val
    (expressionValue (branchGuard left right whenLe)) _ B guard guardRep guardLimb).2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, boundsEqual⟩
  · rw [targetEqual]
    exact conditioned_constraint_resources left right whenLe target B ht
  · intro premise member
    rw [premiseList] at member
    rcases List.mem_append.mp member with original | singleton
    · obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp original
      exact conditioned_constraint_resources left right whenLe source B (hp source sourceMember)
    · simpa only [List.mem_singleton.mp singleton] using guardResources
  · rw [targetEqual]
    exact le_trans (conditioned_constraint_cost left right whenLe target B) (le_trans htcost hCD)
  · intro premise member
    rw [premiseList] at member
    rcases List.mem_append.mp member with original | singleton
    · obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp original
      exact le_trans (conditioned_constraint_cost left right whenLe source B)
        (le_trans (hpcost source sourceMember) hCD)
    · simpa only [List.mem_singleton.mp singleton] using le_trans guardRemainder guardCost
  · simpa only [PolicyInterval.BoundsRepresentation, alloc.vec.Vec.deref, Slice.from_val, boundsEqual] using hb
  · simp only [premiseList, List.length_append, List.length_map, List.length_singleton]

theorem conditioned_implication_sound (state : Slice Std.Usize)
    (target : policy_invariant.StateConstraint) (premises : Slice policy_invariant.StateConstraint)
    (bounds : Slice Bound) (left right : Expression) (whenLe : Bool) (B : Nat)
    (child : policy_invariant.Implication)
    (established : ConditionedImplication state target premises bounds left right whenLe B child)
    (ht : ConstraintResources target B) (hp : ∀ premise ∈ premises.val, ConstraintResources premise B)
    (leftWF : ScalarExprWF left) (rightWF : ScalarExprWF right)
    (checked : ImplicationStatement state child.target child.premises.deref child.bounds.deref)
    (env : Std.Usize → ℚ) (box : PolicyInterval.BoxContains bounds env)
    (premisesHold : ∀ j, j < premises.val.length →
      0 ≤ constraintValue state.val (constraintAt premises j) env)
    (branch : BranchHolds left right whenLe env) :
    0 ≤ constraintValue state.val target env := by
  obtain ⟨targetEqual, guard, guardRep, _, premiseList, boundsEqual⟩ := established
  have allOriginal : ∀ premise ∈ premises.val, 0 ≤ constraintValue state.val premise env := by
    intro premise member
    obtain ⟨j, inside, rfl⟩ := List.mem_iff_getElem.mp member
    simpa only [constraintAt, List.getD_eq_getElem _ _ inside] using premisesHold j inside
  have allChild : ∀ premise ∈ child.premises.val, 0 ≤ constraintValue state.val premise env := by
    intro premise member
    rw [premiseList] at member
    rcases List.mem_append.mp member with original | singleton
    · obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp original
      rw [conditioned_constraint_value state.val left right whenLe source (hp source sourceMember).2 env branch]
      exact allOriginal source sourceMember
    · rw [List.mem_singleton.mp singleton, guardRep.2.2 env]
      exact branch_guard_nonnegative left right whenLe leftWF rightWF env branch
  have childBox : PolicyInterval.BoxContains child.bounds.deref env := by
    simpa only [PolicyInterval.BoxContains, alloc.vec.Vec.deref, Slice.from_val, boundsEqual] using box
  have childPremises : ∀ j, j < child.premises.deref.val.length →
      0 ≤ constraintValue state.val (constraintAt child.premises.deref j) env := by
    intro j inside
    have originalIndex : j < child.premises.val.length := by
      simpa only [alloc.vec.Vec.deref, Slice.from_val] using inside
    simpa only [constraintAt, alloc.vec.Vec.deref, Slice.from_val,
      List.getD_eq_getElem _ _ originalIndex] using
      allChild (child.premises.val[j]'originalIndex) (List.getElem_mem originalIndex)
  have result := checked env childBox childPremises
  rwa [targetEqual, conditioned_constraint_value state.val left right whenLe target ht.2 env branch] at result

/-- Actual implication verification covers every original valuation satisfying the source
premises. Splits cover the parent box, and new bounds must first be proved in that parent.
The storage hypotheses concern the finite certificate representation, never the cash domain. -/
theorem check_implication_spec (state : Slice Std.Usize) (target : policy_invariant.StateConstraint)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (proof : policy_invariant.ImplicationProof) (B C : Nat)
    (ht : ConstraintResources target B) (hp : ∀ premise ∈ premises.val, ConstraintResources premise B)
    (htcost : expressionCost B target.remainder ≤ C)
    (hpcost : ∀ premise ∈ premises.val, expressionCost B premise.remainder ≤ C)
    (hb : PolicyInterval.BoundsRepresentation bounds B)
    (hproof : ImplicationProofResources B proof)
    (hlen : state.val.length < Usize.max) (hplen : premises.val.length < Usize.max)
    (hblen : bounds.val.length < Usize.max) (hB : 1 ≤ B) (hC : 2 * B + 6 ≤ C)
    (hcap : 2 * (B + (premises.val.length + conditionDepth proof) * (2 * B + 1) + 2 * B) + 4 < Usize.max)
    (hecap : PolicyNormalization.normalizationStorage
      (residualCost state.val.length (premises.val.length + conditionDepth proof) B
        (max C (proofGuardCost B proof))) < Usize.max) :
    policy_invariant.check_implication state target premises bounds proof ⦃ result =>
      ImplicationResult state target premises bounds result ⦄ := by
  induction proof generalizing target premises bounds C with
  | Region multipliers =>
    simp only [conditionDepth, Nat.add_zero] at hcap hecap
    simp only [proofGuardCost, Nat.max_zero] at hecap
    rw [policy_invariant.check_implication]
    apply WP.spec_bind (implication_residual_spec state target premises
      (alloc.vec.Vec.deref multipliers) B C ht hp htcost hpcost hproof hlen hplen hcap)
    intro residual hresidual
    cases residual with
    | None => simp [ImplicationResult]
    | Some expression =>
      obtain ⟨_, _, hdual, hrep, hcost⟩ := hresidual
      have hBC : B ≤ residualCost state.val.length premises.val.length B C := by
        unfold residualCost
        omega
      apply WP.spec_bind (PolicyNormalization.normalized_interval_spec expression bounds B
        (residualCost state.val.length premises.val.length B C) hrep.1 hb hcost hBC hecap)
      intro enclosure henclosure
      cases enclosure with
      | None => simp [ImplicationResult]
      | Some interval =>
        apply WP.spec_bind (q_is_negative_spec interval.lower henclosure.1.lower_wf)
        intro negative hnegative
        cases negative with
        | true => simp [ImplicationResult]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, ImplicationResult]
          intro env henv hpremises
          have hnonnegative : 0 ≤ absQ interval.lower := by
            have : ¬ absQ interval.lower < 0 := by simpa using hnegative.symm
            exact le_of_not_gt this
          have hvalue := (henclosure.2 env henv).1
          rw [hrep.2 env] at hvalue
          apply nonnegative_dual_implication (Finset.range premises.val.length)
            (weightAt (alloc.vec.Vec.deref multipliers))
            (fun j => constraintValue state.val (constraintAt premises j) env)
          · intro j hj
            exact (hdual j (Finset.mem_range.mp hj)).2
          · intro j hj
            exact hpremises j (Finset.mem_range.mp hj)
          · exact le_trans hnonnegative hvalue
  | Split coordinate point lower upper ihlower ihupper =>
    obtain ⟨hpwf, hps, hlproof, huproof⟩ := hproof
    have lowerCapacity := implication_capacity_mono state.val.length premises.val.length
      state.val.length premises.val.length B C C (.Split coordinate point lower upper) lower
      ⟨hcap, hecap⟩ (Nat.le_refl _) (by simp only [conditionDepth]; omega)
      (by simp only [proofGuardCost]; omega)
    have upperCapacity := implication_capacity_mono state.val.length premises.val.length
      state.val.length premises.val.length B C C (.Split coordinate point lower upper) upper
      ⟨hcap, hecap⟩ (Nat.le_refl _) (by simp only [conditionDepth]; omega)
      (by simp only [proofGuardCost]; omega)
    have baseCapacity := implication_capacity_base state.val.length premises.val.length B C
      (.Split coordinate point lower upper) ⟨hcap, hecap⟩
    rw [policy_invariant.check_implication]
    apply WP.spec_bind (split_bounds_spec bounds coordinate point true B hblen hb hpwf hps (by omega))
    intro left hleft
    cases left with
    | None => simp [ImplicationResult]
    | Some left =>
      apply WP.spec_bind (split_bounds_spec bounds coordinate point false B hblen hb hpwf hps (by omega))
      intro right hright
      cases right with
      | None => simp [ImplicationResult]
      | Some right =>
        have hlres := split_result_resources bounds coordinate point true left B hleft hb hpwf hps
        have hrres := split_result_resources bounds coordinate point false right B hright hb hpwf hps
        apply WP.spec_bind (ihlower target premises (alloc.vec.Vec.deref left) C ht hp htcost hpcost
          hlres.2 hlproof hplen (by simpa [alloc.vec.Vec.deref, hlres.1] using hblen)
          hC lowerCapacity.1 lowerCapacity.2)
        intro leftVerdict hleftVerdict
        cases leftVerdict with
        | Refuted kind witness violation => simp [ImplicationResult]
        | Rejected reason => simp [ImplicationResult]
        | Established established =>
          refine spec_mono (ihupper target premises (alloc.vec.Vec.deref right) C ht hp htcost hpcost
            hrres.2 huproof hplen (by simpa [alloc.vec.Vec.deref, hrres.1] using hblen)
            hC upperCapacity.1 upperCapacity.2) ?_
          intro rightVerdict hrightVerdict
          cases rightVerdict with
          | Refuted kind witness violation => trivial
          | Rejected reason => trivial
          | Established established =>
            intro env henv hpremises
            rcases split_results_cover bounds coordinate point left right hleft hright env henv with hside | hside
            · exact hleftVerdict env hside hpremises
            · exact hrightVerdict env hside hpremises
  | Bounds coordinate interval lower upper child ihlower ihupper ihchild =>
    obtain ⟨hir, hlproof, huproof, hcproof⟩ := hproof
    have lowerCapacity := implication_capacity_mono state.val.length premises.val.length
      state.val.length premises.val.length B C C (.Bounds coordinate interval lower upper child) lower
      ⟨hcap, hecap⟩ (Nat.le_refl _) (by simp only [conditionDepth]; omega)
      (by simp only [proofGuardCost]; omega)
    have upperCapacity := implication_capacity_mono state.val.length premises.val.length
      state.val.length premises.val.length B C C (.Bounds coordinate interval lower upper child) upper
      ⟨hcap, hecap⟩ (Nat.le_refl _) (by simp only [conditionDepth]; omega)
      (by simp only [proofGuardCost]; omega)
    have childCapacity := implication_capacity_mono state.val.length premises.val.length
      state.val.length premises.val.length B C C (.Bounds coordinate interval lower upper child) child
      ⟨hcap, hecap⟩ (Nat.le_refl _) (by simp only [conditionDepth]; omega)
      (by simp only [proofGuardCost]; omega)
    have baseCapacity := implication_capacity_base state.val.length premises.val.length B C
      (.Bounds coordinate interval lower upper child) ⟨hcap, hecap⟩
    rw [policy_invariant.check_implication]
    apply WP.spec_bind (coordinate_bound_spec (Slice.len bounds) state coordinate interval.lower true B
      hlen hir.lower_wf hir.lower_size)
    intro lowerTarget hlowerTarget
    cases lowerTarget with
    | None => simp [ImplicationResult]
    | Some lowerTarget =>
      apply WP.spec_bind (coordinate_bound_spec (Slice.len bounds) state coordinate interval.upper false B
        hlen hir.upper_wf hir.upper_size)
      intro upperTarget hupperTarget
      cases upperTarget with
      | None => simp [ImplicationResult]
      | Some upperTarget =>
        have hlr : ConstraintResources lowerTarget B := by
          simpa only [Nat.max_eq_left hB] using hlowerTarget.2.1
        have hur : ConstraintResources upperTarget B := by
          simpa only [Nat.max_eq_left hB] using hupperTarget.2.1
        apply WP.spec_bind (ihlower lowerTarget premises bounds C hlr hp (le_trans hlowerTarget.2.2.1 hC)
          hpcost hb hlproof hplen hblen hC lowerCapacity.1 lowerCapacity.2)
        intro lowerVerdict hlowerVerdict
        cases lowerVerdict with
        | Refuted kind witness violation => simp [ImplicationResult]
        | Rejected reason => simp [ImplicationResult]
        | Established established =>
          apply WP.spec_bind (ihupper upperTarget premises bounds C hur hp (le_trans hupperTarget.2.2.1 hC)
            hpcost hb huproof hplen hblen hC upperCapacity.1 upperCapacity.2)
          intro upperVerdict hupperVerdict
          cases upperVerdict with
          | Refuted kind witness violation => simp [ImplicationResult]
          | Rejected reason => simp [ImplicationResult]
          | Established established =>
            apply WP.spec_bind (intersect_bounds_spec bounds coordinate interval B hblen hb hir (by omega))
            intro intersection hintersection
            cases intersection with
            | None => simp [ImplicationResult]
            | Some next =>
              refine spec_mono (ihchild target premises (alloc.vec.Vec.deref next) C ht hp htcost hpcost
                hintersection.2.1 hcproof hplen (by simpa [alloc.vec.Vec.deref, hintersection.1] using hblen)
                hC childCapacity.1 childCapacity.2) ?_
              intro childVerdict hchildVerdict
              cases childVerdict with
              | Refuted kind witness violation => trivial
              | Rejected reason => trivial
              | Established established =>
                intro env henv hpremises
                have hlo := hlowerVerdict env henv hpremises
                have hhi := hupperVerdict env henv hpremises
                rw [hlowerTarget.2.2.2 env] at hlo
                rw [hupperTarget.2.2.2 env] at hhi
                simp only [↓reduceIte, Bool.false_eq_true] at hlo hhi
                exact hchildVerdict env (hintersection.2.2 env henv ⟨by linarith, by linarith⟩) hpremises
  | Condition left right whenLe otherwise ihwhen ihotherwise =>
    obtain ⟨leftWF, rightWF, whenLimb, otherwiseLimb, whenResources, otherwiseResources⟩ := hproof
    let D := max C (proofGuardCost B (.Condition left right whenLe otherwise))
    have hCD : C ≤ D := Nat.le_max_left _ _
    have guardLimb : ∀ side, PolicyState.formLimbCap (branchGuard left right side) ≤ B := by
      intro side
      cases side <;> simp only [branchGuard, Bool.false_eq_true, ↓reduceIte]
      · exact otherwiseLimb
      · exact whenLimb
    have guardCost : ∀ side, PolicyStateCost.remainderCost B (branchGuard left right side) ≤ D := by
      intro side
      cases side <;> simp only [branchGuard, Bool.false_eq_true, ↓reduceIte]
      · dsimp only [D, proofGuardCost]
        omega
      · dsimp only [D, proofGuardCost]
        omega
    have guardStorage : ∀ side,
        2 * (PolicyState.formLimbCap (branchGuard left right side) + 1) + 4 < Usize.max := by
      intro side
      have := guardLimb side
      omega
    have nextLength : premises.val.length + 1 < Usize.max := by
      have depth : 1 ≤ conditionDepth (.Condition left right whenLe otherwise) := by
        simp only [conditionDepth]
        omega
      have product := Nat.mul_le_mul_left
        (premises.val.length + conditionDepth (.Condition left right whenLe otherwise))
        (show 1 ≤ 2 * B + 1 by omega)
      simp only [Nat.mul_one] at product
      omega
    rw [policy_invariant.check_implication]
    apply WP.spec_bind (condition_implication_spec state target premises bounds left right true B
      leftWF rightWF hlen hplen hblen (guardStorage true))
    intro whenChild hwhenChild
    cases whenChild with
    | None => simp [ImplicationResult]
    | Some whenChild =>
      apply WP.spec_bind (condition_implication_spec state target premises bounds left right false B
        leftWF rightWF hlen hplen hblen (guardStorage false))
      intro otherwiseChild hotherwiseChild
      cases otherwiseChild with
      | None => simp [ImplicationResult]
      | Some otherwiseChild =>
        obtain ⟨wtarget, wpremises, wtargetCost, wpremiseCost, wbounds, wlength, wbox⟩ :=
          conditioned_implication_resources state target premises bounds left right true B C D
            whenChild hwhenChild ht hp htcost hpcost hb hCD (guardLimb true) (guardCost true)
        obtain ⟨otarget, opremises, otargetCost, opremiseCost, obounds, olength, obox⟩ :=
          conditioned_implication_resources state target premises bounds left right false B C D
            otherwiseChild hotherwiseChild ht hp htcost hpcost hb hCD (guardLimb false) (guardCost false)
        have whenCapacity := implication_capacity_mono state.val.length premises.val.length
          state.val.length whenChild.premises.val.length B C D (.Condition left right whenLe otherwise) whenLe
          ⟨hcap, hecap⟩ (Nat.le_refl _) (by rw [wlength]; simp only [conditionDepth]; omega)
          (by dsimp only [D]; simp only [proofGuardCost]; omega)
        have otherwiseCapacity := implication_capacity_mono state.val.length premises.val.length
          state.val.length otherwiseChild.premises.val.length B C D (.Condition left right whenLe otherwise) otherwise
          ⟨hcap, hecap⟩ (Nat.le_refl _) (by rw [olength]; simp only [conditionDepth]; omega)
          (by dsimp only [D]; simp only [proofGuardCost]; omega)
        apply WP.spec_bind (ihwhen whenChild.target whenChild.premises.deref whenChild.bounds.deref D
          wtarget (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using wpremises)
          wtargetCost (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using wpremiseCost)
          wbounds whenResources
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val, wlength] using nextLength)
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val, wbox] using hblen)
          (le_trans hC hCD)
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using whenCapacity.1)
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using whenCapacity.2))
        intro whenVerdict hwhenVerdict
        cases whenVerdict with
        | Refuted kind witness violation => simp [ImplicationResult]
        | Rejected reason => simp [ImplicationResult]
        | Established checked =>
          refine spec_mono (ihotherwise otherwiseChild.target otherwiseChild.premises.deref otherwiseChild.bounds.deref D
            otarget (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using opremises)
            otargetCost (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using opremiseCost)
            obounds otherwiseResources
            (by simpa only [alloc.vec.Vec.deref, Slice.from_val, olength] using nextLength)
            (by simpa only [alloc.vec.Vec.deref, Slice.from_val, obox] using hblen)
            (le_trans hC hCD)
            (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using otherwiseCapacity.1)
            (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using otherwiseCapacity.2)) ?_
          intro otherwiseVerdict hotherwiseVerdict
          cases otherwiseVerdict with
          | Refuted kind witness violation => trivial
          | Rejected reason => trivial
          | Established checked =>
            intro env box premisesHold
            by_cases selected : expressionValue left env ≤ expressionValue right env
            · exact conditioned_implication_sound state target premises bounds left right true B whenChild
                hwhenChild ht hp leftWF rightWF hwhenVerdict env box premisesHold selected
            · exact conditioned_implication_sound state target premises bounds left right false B otherwiseChild
                hotherwiseChild ht hp leftWF rightWF hotherwiseVerdict env box premisesHold selected

end SemArb.Realization.PolicyInvariant
