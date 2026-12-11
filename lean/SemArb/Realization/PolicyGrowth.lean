import SemArb.Realization.PolicyProgramResources
import SemArb.Realization.PolicyLogBound

/-! Refinement of the executable continuing-policy growth checker. The hard invariant,
observable bias, original event conditions, elapsed time and conditional moment residual
are checked together. A common-law upper comparison remains a separate theorem. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyGrowth

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyInvariant
open SemArb.Realization.PolicyInvariantProgram SemArb.Realization.PolicyProgram
open SemArb.Realization.PolicyProgramVerification SemArb.Realization.PolicyProgramResources
open SemArb.Realization.PolicyState SemArb.Realization.PolicyStateCost
open SemArb.Realization.PolicySourceBellman SemArb.Realization.PolicyLogBound
open SemArb.Realization.PolicyEvent SemArb.Realization.PolicyTransition

private theorem bind_pair_spec {A B C : Type} {command : Result (A × B)}
    {next : A → B → Result C} {before : A × B → Prop} {after : C → Prop}
    (hcommand : command ⦃ before ⦄) (hnext : ∀ a b, before (a, b) → next a b ⦃ after ⦄) :
    (do let (a, b) ← command; next a b) ⦃ after ⦄ :=
  WP.spec_bind hcommand (fun ⟨a, b⟩ hab => hnext a b hab)

def CertificateStorage (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (witness : policy_log_bound.ResidualCertificate) (terms : Std.U64) : Prop :=
  ∃ B C L N F R, CertificateResources state target premises bounds witness terms B C L N F R

theorem check_residual_stored_spec (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (witness : policy_log_bound.ResidualCertificate) (terms : Std.U64)
    (storage : CertificateStorage state target premises bounds witness terms) :
    policy_log_bound.check_residual_certificate state target premises bounds witness terms
      ⦃ PolicyResidualImplication.ResidualResult state target premises bounds ⦄ := by
  obtain ⟨B, C, L, N, F, R, resources⟩ := storage
  exact check_residual_certificate_spec state target premises bounds witness terms B C L N F R resources

def ImplicationStorage (state : Slice Std.Usize) (target : policy_invariant.StateConstraint)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (proof : policy_invariant.ImplicationProof) : Prop :=
  ∃ B C, SupportResources state premises bounds B C ∧ ConstraintResources target B ∧
    expressionCost B target.remainder ≤ C ∧ ImplicationProofResources B proof ∧
    ImplicationCapacity state.val.length premises.val.length B C proof

theorem check_implication_stored_spec (state : Slice Std.Usize) (target : policy_invariant.StateConstraint)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (proof : policy_invariant.ImplicationProof)
    (storage : ImplicationStorage state target premises bounds proof) :
    policy_invariant.check_implication state target premises bounds proof
      ⦃ ImplicationResult state target premises bounds ⦄ := by
  obtain ⟨B, C, support, targetResources, targetCost, proofResources, capacity⟩ := storage
  exact check_implication_spec state target premises bounds proof B C targetResources
    support.premises_wf targetCost support.premises_cost support.bounds_representation proofResources
    support.state_length support.premise_length support.bounds_length support.coefficient_capacity
    support.remainder_capacity capacity.1 capacity.2

/-- Intermediate constructor storage is discharged by the source-only wrapper. It concerns
machine representation, not positivity, soundness, or an assumed successful verdict. -/
structure BiasConstructionStorage (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) (parameters : policy_growth.BellmanParameters)
    (witness : policy_growth.BiasBoundsWitness) : Prop where
  initial : ∀ group residual,
    policy_invariant.initial_claims program invariant = ok (.Some group) →
    policy_growth.bias_bound_residual parameters.bias witness.initial_lower true = ok residual →
    CertificateStorage (alloc.vec.Vec.deref program.state) residual (alloc.vec.Vec.deref group.premises)
      (alloc.vec.Vec.deref group.bounds) witness.initial_lower_proof parameters.log_terms
  continuing : ∀ premises residual,
    policy_growth.state_premises program invariant = ok (.Some premises) →
    policy_growth.bias_bound_residual parameters.bias witness.continuing_upper false = ok residual →
    CertificateStorage (alloc.vec.Vec.deref program.state) residual (alloc.vec.Vec.deref premises)
      (alloc.vec.Vec.deref program.bounds) witness.continuing_upper_proof parameters.log_terms

structure EventConstructionStorage (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) (index : Std.Usize)
    (direction : policy_bellman.BellmanDirection) (moments : policy_growth.ConditionalMoments)
    (parameters : policy_growth.BellmanParameters) (witness : policy_growth.EventBellmanWitness) : Prop where
  residual : ∀ group residual,
    policy_invariant.event_claims program invariant index = ok (.Some group) →
    policy_bellman.build_bellman_residual program index parameters.bias parameters.rate direction
      (alloc.vec.Vec.deref moments.features) (alloc.vec.Vec.deref witness.moment_multipliers) = ok (.Some residual) →
    CertificateStorage (alloc.vec.Vec.deref program.state) residual (alloc.vec.Vec.deref group.premises)
      (alloc.vec.Vec.deref group.bounds) witness.residual parameters.log_terms
  elapsed : ∀ (hi : index.val < program.events.val.length) group claim,
    policy_invariant.event_claims program invariant index = ok (.Some group) →
    policy_state.state_form (alloc.vec.Vec.deref program.state)
      (program.events.val[index.val]'hi).transition.elapsed = ok claim →
    ImplicationStorage (alloc.vec.Vec.deref program.state) claim (alloc.vec.Vec.deref group.premises)
      (alloc.vec.Vec.deref group.bounds) witness.elapsed_nonnegative

def NegatedPrefix (bias : policy_residual.PolicyResidual) (count : Nat)
    (output : alloc.vec.Vec policy_residual.LogTerm) : Prop :=
  output.val.length = count ∧
  (∀ B C, LogTermsResources bias.logarithms.val B C → LogTermsResources output.val B C) ∧
  ∀ env, logarithmsValue output.val env = -logarithmsValue (bias.logarithms.val.take count) env

theorem negate_bias_logarithms_spec (bias : policy_residual.PolicyResidual)
    (hwf : ResidualWF bias) (hlen : bias.logarithms.val.length < Usize.max) :
    policy_growth.bias_bound_residual_loop bias (alloc.vec.Vec.new policy_residual.LogTerm) 0#usize
      ⦃ result => result.1 = bias.scalar ∧ NegatedPrefix bias bias.logarithms.val.length result.2 ⦄ := by
  unfold policy_growth.bias_bound_residual_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec policy_residual.LogTerm × Std.Usize =>
      bias.logarithms.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec policy_residual.LogTerm × Std.Usize =>
      s.2.val ≤ bias.logarithms.val.length ∧ NegatedPrefix bias s.2.val s.1)
  · rintro ⟨output, i⟩ ⟨hile, hlength, hresources, hvalue⟩
    dsimp only at *
    unfold policy_growth.bias_bound_residual_loop.body
    by_cases hlt : i < alloc.vec.Vec.len bias.logarithms
    · rw [ite_eq_left hlt]
      have hi : i.val < bias.logarithms.val.length := by simpa [alloc.vec.Vec.len] using hlt
      rw [alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec bias.logarithms i hi), ok_bind]
      have hterm := hwf.2 _ (List.getElem_mem hi)
      apply WP.spec_bind (q_neg_spec (bias.logarithms.val[i.val]'hi).coefficient hterm.1)
      intro negative ⟨hnegative, hnegativeWf, hnegativeSize⟩
      simp only [expression_clone_eq, ok_bind]
      apply WP.spec_bind (alloc.vec.Vec.push_spec output
        ⟨negative, (bias.logarithms.val[i.val]'hi).argument⟩ (by omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro i1 hi1
      have hi1v : i1.val = i.val + 1 := by simpa using hi1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
      · simp [hnext, hlength, hi1v]
      · intro B C hr term hmem
        rw [hnext] at hmem
        rcases List.mem_append.mp hmem with hbefore | hlast
        · exact hresources B C hr term hbefore
        · have heq : term = ⟨negative, (bias.logarithms.val[i.val]'hi).argument⟩ := by simpa using hlast
          subst term
          have old := hr _ (List.getElem_mem hi)
          exact ⟨⟨hnegativeWf, old.1.2⟩, le_trans (le_of_eq hnegativeSize) old.2.1, old.2.2⟩
      · intro env
        rw [hnext, hi1v, logarithmsValue_append, hvalue,
          List.take_succ_eq_append_getElem hi, logarithmsValue_append]
        simp only [logarithmsValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, logarithmValue, hnegative, Rat.cast_neg]
        ring
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = bias.logarithms.val.length := by
        have : ¬i.val < bias.logarithms.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      exact ⟨rfl, by simpa only [NegatedPrefix, hend] using And.intro hlength (And.intro hresources hvalue)⟩
  · refine ⟨by simp, by simp, ?_, ?_⟩
    · intro B C _ term hmem
      simp at hmem
    · intro env
      simp [logarithmsValue]

def BiasResidualResult (bias : policy_residual.PolicyResidual) (bound : num.Q) (lower : Bool)
    (output : policy_residual.PolicyResidual) : Prop :=
  output.logarithms.val.length = bias.logarithms.val.length ∧
  (∀ B C, LogTermsResources bias.logarithms.val B C → LogTermsResources output.logarithms.val B C) ∧
  ScalarExprWF output.scalar ∧
  (∀ B, expressionCost B output.scalar ≤ expressionCost B bias.scalar + qLimbs bound + 3) ∧
  ∀ env, value output env = if lower then value bias env - (absQ bound : ℝ)
    else (absQ bound : ℝ) - value bias env

theorem bias_bound_residual_spec (bias : policy_residual.PolicyResidual) (bound : num.Q) (lower : Bool)
    (hb : ResidualWF bias) (hq : QWF bound) (hlen : bias.logarithms.val.length < Usize.max) :
    policy_growth.bias_bound_residual bias bound lower ⦃ BiasResidualResult bias bound lower ⦄ := by
  unfold policy_growth.bias_bound_residual
  cases lower with
  | true =>
    simp only [↓reduceIte, constant_expression_eq, subtract_expression_eq, ok_bind]
    rw [vector_clone_eq policy_residual.LogTerm.Insts.CoreCloneClone bias.logarithms
      (fun term _ => PolicyResidualImplication.log_term_clone_eq term)]
    simp only [ok_bind, spec_ok]
    refine ⟨rfl, fun _ _ h => h, ⟨hb.1, hq⟩, ?_, ?_⟩
    · intro B
      simp only [expressionCost]
      omega
    · intro env
      change (expressionValue (.Add bias.scalar (.Neg (.Const bound))) env : ℝ) +
        logarithmsValue bias.logarithms.val env = value bias env - (absQ bound : ℝ)
      rw [PolicyNormalization.value_add bias.scalar (.Neg (.Const bound)) hb.1 hq env,
        PolicyNormalization.value_neg (.Const bound) hq env]
      have hc : expressionValue (.Const bound) env = absQ bound :=
        represents_value (.Const bound) (fun _ => absQ bound) ⟨hq, fun _ => rfl⟩ env
      rw [hc, Rat.cast_add, Rat.cast_neg, value]
      ring
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply bind_pair_spec (negate_bias_logarithms_spec bias hb hlen)
    intro scalar terms hresult
    have hscalar : scalar = bias.scalar := hresult.1
    subst scalar
    obtain ⟨hlength, hresources, hvalue⟩ := hresult.2
    dsimp only at hlength hresources hvalue
    simp only [constant_expression_eq, subtract_expression_eq, ok_bind, spec_ok]
    change BiasResidualResult bias bound false ⟨.Add (.Const bound) (.Neg bias.scalar), terms⟩
    refine ⟨hlength, hresources, ⟨hq, hb.1⟩, ?_, ?_⟩
    · intro B
      simp only [expressionCost]
      omega
    · intro env
      change (expressionValue (.Add (.Const bound) (.Neg bias.scalar)) env : ℝ) +
        logarithmsValue terms.val env = (absQ bound : ℝ) - value bias env
      rw [PolicyNormalization.value_add (.Const bound) (.Neg bias.scalar) hq hb.1 env,
        PolicyNormalization.value_neg bias.scalar hb.1 env, hvalue, List.take_length]
      have hc : expressionValue (.Const bound) env = absQ bound :=
        represents_value (.Const bound) (fun _ => absQ bound) ⟨hq, fun _ => rfl⟩ env
      rw [hc, Rat.cast_add, Rat.cast_neg, value]
      ring

def StatePremisesResult (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) :
    opt.Opt (alloc.vec.Vec policy_invariant.StateConstraint) → Prop
  | .None => True
  | .Some premises => premises.val = program.premises.val ++ invariantList program invariant

theorem state_premises_spec (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) (hf : QWF invariant.positive_wealth_floor)
    (hs : program.state.val.length < Usize.max)
    (hi : invariant.invariants.val.length + 1 < Usize.max)
    (hinitial : program.initial.val.length < Usize.max)
    (hp : program.premises.val.length + invariant.invariants.val.length + 1 < Usize.max) :
    policy_growth.state_premises program invariant ⦃ StatePremisesResult program invariant ⦄ := by
  unfold policy_growth.state_premises
  apply WP.spec_bind (invariant_constraints_spec program invariant hf hs hi hinitial)
  intro invariants hinvariants
  cases invariants with
  | None => simp [StatePremisesResult]
  | Some invariants =>
    rw [vector_clone_eq policy_invariant.StateConstraint.Insts.CoreCloneClone program.premises
      (fun constraint _ => constraint_clone_eq constraint)]
    simp only [ok_bind]
    have hlist : invariants.val = invariantList program invariant := hinvariants.2.2.2.2.2.1
    apply WP.spec_bind (append_constraints_spec program.premises (alloc.vec.Vec.deref invariants)
      (by simp only [alloc.vec.Vec.deref, Slice.from_val, hlist, invariantList, List.length_append,
          List.length_cons, List.length_nil]; omega))
    intro premises hpremises
    simp only [spec_ok, StatePremisesResult]
    simpa only [alloc.vec.Vec.deref, Slice.from_val, hlist] using hpremises

theorem indexed_constraints_hold (state : List Std.Usize)
    (constraints : Slice policy_invariant.StateConstraint) (env : Std.Usize → ℚ) :
    (∀ j, j < constraints.val.length → 0 ≤ constraintValue state (constraintAt constraints j) env) ↔
      ConstraintsHold state constraints.val env := by
  constructor
  · intro h constraint hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
    simpa only [constraintAt, List.getD_eq_getElem _ _ hj] using h j hj
  · intro h j hj
    simpa only [constraintAt, List.getD_eq_getElem _ _ hj] using h _ (List.getElem_mem hj)

structure BiasSourceResources (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) (parameters : policy_growth.BellmanParameters)
    (witness : policy_growth.BiasBoundsWitness) : Prop where
  floor_wf : QWF invariant.positive_wealth_floor
  bias_wf : ResidualWF parameters.bias
  initial_lower_wf : QWF witness.initial_lower
  continuing_upper_wf : QWF witness.continuing_upper
  state_length : program.state.val.length < Usize.max
  invariant_length : invariant.invariants.val.length + 1 < Usize.max
  initial_capacity : program.initial.val.length + program.premises.val.length < Usize.max
  continuing_capacity : program.premises.val.length + invariant.invariants.val.length + 1 < Usize.max
  log_length : parameters.bias.logarithms.val.length < Usize.max
  comparison_capacity : 2 * (qLimbs witness.initial_lower + qLimbs witness.continuing_upper) + 4 < Usize.max

def BiasEstablished (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) (parameters : policy_growth.BellmanParameters)
    (witness : policy_growth.BiasBoundsWitness) : Prop :=
  ObservableBias program.state.val parameters.bias ∧
  absQ witness.initial_lower ≤ absQ witness.continuing_upper ∧
  (∀ env, PolicyInterval.BoxContains (alloc.vec.Vec.deref program.bounds) env →
    ConstraintsHold program.state.val program.initial.val env →
    ConstraintsHold program.state.val program.premises.val env →
    (absQ witness.initial_lower : ℝ) ≤ value parameters.bias env) ∧
  (∀ env, PolicyInterval.BoxContains (alloc.vec.Vec.deref program.bounds) env →
    ConstraintsHold program.state.val (invariantList program invariant) env →
    ConstraintsHold program.state.val program.premises.val env →
    value parameters.bias env ≤ (absQ witness.continuing_upper : ℝ))

def BiasCheckResult (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) (parameters : policy_growth.BellmanParameters)
    (witness : policy_growth.BiasBoundsWitness) : certificate.Verdict Unit → Prop
  | .Established _ => BiasEstablished program invariant parameters witness
  | .Refuted _ _ _ | .Rejected _ => True

theorem check_bias_bounds_spec (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) (parameters : policy_growth.BellmanParameters)
    (witness : policy_growth.BiasBoundsWitness)
    (source : BiasSourceResources program invariant parameters witness)
    (storage : BiasConstructionStorage program invariant parameters witness) :
    policy_growth.check_bias_bounds program invariant parameters witness
      ⦃ BiasCheckResult program invariant parameters witness ⦄ := by
  unfold policy_growth.check_bias_bounds
  apply WP.spec_bind (observable_bias_spec parameters.bias (alloc.vec.Vec.deref program.state)
    source.log_length (by simpa [alloc.vec.Vec.deref] using source.state_length))
  intro observable hobservable
  apply WP.spec_bind (q_compare_spec witness.initial_lower witness.continuing_upper
    source.initial_lower_wf source.continuing_upper_wf (by have := source.comparison_capacity; omega))
  intro comparison hcomparison
  have hreverse : (match comparison with
      | .Less => ok false
      | .Equal => ok false
      | .Greater => ok true) ⦃ reversed =>
        reversed = true ↔ absQ witness.continuing_upper < absQ witness.initial_lower ⦄ := by
    cases comparison <;> simp_all [cmpRel]
    linarith
  apply WP.spec_bind hreverse
  intro reversed hreversed
  cases observable with
  | false => simp [BiasCheckResult]
  | true =>
    cases reversed with
    | true => simp [BiasCheckResult]
    | false =>
      simp only [Bool.or_false]
      have horder : absQ witness.initial_lower ≤ absQ witness.continuing_upper :=
        le_of_not_gt (fun h => Bool.noConfusion (hreversed.mpr h))
      apply WP.spec_bind (spec_with_eq _ _ (state_premises_spec program invariant source.floor_wf
        source.state_length source.invariant_length (by have := source.initial_capacity; omega)
        source.continuing_capacity))
      intro premises hpremises
      cases premises with
      | None => simp [BiasCheckResult]
      | Some premises =>
        obtain ⟨hpremisesRun, hpremisesMeaning⟩ := hpremises
        apply WP.spec_bind (spec_with_eq _ _ (initial_claims_spec program invariant source.floor_wf
          source.state_length source.invariant_length source.initial_capacity))
        intro initial hinitial
        cases initial with
        | None => simp [BiasCheckResult]
        | Some initial =>
          obtain ⟨hinitialRun, hinitial⟩ := hinitial
          apply WP.spec_bind (spec_with_eq _ _ (bias_bound_residual_spec parameters.bias witness.initial_lower
            true source.bias_wf source.initial_lower_wf source.log_length))
          intro lower ⟨hlowerRun, hlower⟩
          apply WP.spec_bind (check_residual_stored_spec (alloc.vec.Vec.deref program.state) lower
            (alloc.vec.Vec.deref initial.premises) (alloc.vec.Vec.deref initial.bounds)
            witness.initial_lower_proof parameters.log_terms
            (storage.initial initial lower hinitialRun hlowerRun))
          intro lowerChecked hlowerChecked
          cases lowerChecked with
          | Rejected reason => simp [BiasCheckResult]
          | Refuted kind location violation => simp [BiasCheckResult]
          | Established checkedUnit =>
            apply WP.spec_bind (spec_with_eq _ _ (bias_bound_residual_spec parameters.bias witness.continuing_upper
              false source.bias_wf source.continuing_upper_wf source.log_length))
            intro upper ⟨hupperRun, hupper⟩
            apply spec_mono (check_residual_stored_spec (alloc.vec.Vec.deref program.state) upper
              (alloc.vec.Vec.deref premises) (alloc.vec.Vec.deref program.bounds)
              witness.continuing_upper_proof parameters.log_terms
              (storage.continuing premises upper hpremisesRun hupperRun))
            intro upperChecked hupperChecked
            cases upperChecked with
            | Rejected reason => trivial
            | Refuted kind location violation => trivial
            | Established checkedUnit =>
              refine ⟨by simpa [alloc.vec.Vec.deref] using hobservable.mp rfl, horder, ?_, ?_⟩
              · intro env hbox hinitialHold hstructural
                have hall : ConstraintsHold program.state.val initial.premises.val env := by
                  rw [hinitial.2.1, constraints_hold_append]
                  exact ⟨hinitialHold, hstructural⟩
                have h := hlowerChecked env (by simpa only [hinitial.2.2] using hbox)
                  ((indexed_constraints_hold _ _ _).mpr (by simpa [alloc.vec.Vec.deref] using hall))
                rw [hlower.2.2.2.2 env] at h
                simpa only [↓reduceIte, sub_nonneg] using h
              · intro env hbox hinvariant hstructural
                have hall : ConstraintsHold program.state.val premises.val env := by
                  rw [hpremisesMeaning, constraints_hold_append]
                  exact ⟨hstructural, hinvariant⟩
                have h := hupperChecked env hbox
                  ((indexed_constraints_hold _ _ _).mpr (by simpa [alloc.vec.Vec.deref] using hall))
                rw [hupper.2.2.2.2 env] at h
                simpa only [Bool.false_eq_true, ↓reduceIte, sub_nonneg] using h

def EventsThrough (program : policy_invariant.InvariantProgram) (property : Std.Usize → Prop)
    (count : Nat) : Prop :=
  ∀ index, index.val < program.events.val.length → index.val < count → property index

theorem check_growth_events_spec (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) (moments : Slice policy_growth.ConditionalMoments)
    (parameters : policy_growth.BellmanParameters) (witnesses : alloc.vec.Vec policy_growth.EventBellmanWitness)
    (property : Std.Usize → Prop)
    (hm : moments.val.length = program.events.val.length)
    (hw : witnesses.val.length = program.events.val.length)
    (hlen : program.events.val.length < Usize.max)
    (hevent : ∀ (index : Std.Usize) (hi : index.val < program.events.val.length),
      policy_growth.check_bellman_event program invariant index .Lower
        (moments.val[index.val]'(by omega)) parameters (witnesses.val[index.val]'(by omega))
        ⦃ result => match result with
          | .Established _ => property index
          | .Rejected _ | .Refuted _ _ _ => True ⦄) :
    policy_growth.check_policy_growth_loop program.dimension program.state program.initial program.bounds
      program.premises program.events program.wealth invariant moments parameters witnesses
      0#usize (.Established ()) true ⦃ result => match result with
        | .Established _ => EventsThrough program property program.events.val.length
        | .Rejected _ | .Refuted _ _ _ => True ⦄ := by
  unfold policy_growth.check_policy_growth_loop
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × certificate.Verdict Unit × Bool => program.events.val.length - s.1.val)
    (inv := fun s : Std.Usize × certificate.Verdict Unit × Bool =>
      s.1.val ≤ program.events.val.length ∧
      (s.2.2 = true → s.2.1 = .Established () ∧ EventsThrough program property s.1.val) ∧
      (s.2.2 = false → s.2.1 ≠ .Established ()))
  · rintro ⟨index, status, valid⟩ ⟨hile, hactive, hinactive⟩
    dsimp only at *
    unfold policy_growth.check_policy_growth_loop.body
    by_cases hlt : index < alloc.vec.Vec.len program.events
    · rw [ite_eq_left hlt]
      have hi : index.val < program.events.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        cases status with
        | Rejected _ => trivial
        | Refuted _ _ _ => trivial
        | Established checkedUnit => exact False.elim (hinactive rfl (by cases checkedUnit; rfl))
      | true =>
        simp only [↓reduceIte]
        obtain ⟨hstatus, hbefore⟩ := hactive rfl
        rw [hstatus]
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec moments index (by simpa [Slice.length, hm] using hi)), ok_bind,
          alloc.vec.Vec.index_slice_index,
          eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec witnesses index (by simpa [alloc.vec.Vec.length, hw] using hi)), ok_bind]
        apply WP.spec_bind (hevent index hi)
        intro checked hchecked
        cases checked with
        | Rejected reason =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hnextv : next.val = index.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          exact ⟨⟨by omega, by simp, by simp⟩, by omega⟩
        | Refuted kind location violation =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hnextv : next.val = index.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          exact ⟨⟨by omega, by simp, by simp⟩, by omega⟩
        | Established checkedUnit =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hnextv : next.val = index.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_, by simp⟩, by omega⟩
          intro _
          refine ⟨rfl, ?_⟩
          intro j hj hjcount
          by_cases heq : j.val = index.val
          · have hji : j = index := UScalar.eq_of_val_eq heq
            subst j
            exact hchecked
          · exact hbefore j hj (by omega)
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = program.events.val.length := by
        have : ¬index.val < program.events.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      cases valid with
      | false =>
        cases status with
        | Rejected _ => trivial
        | Refuted _ _ _ => trivial
        | Established checkedUnit => exact False.elim (hinactive rfl (by cases checkedUnit; rfl))
      | true =>
        obtain ⟨rfl, hcomplete⟩ := hactive rfl
        simpa only [hend] using hcomplete
  · exact ⟨by simp, by simp [EventsThrough], by simp⟩

theorem check_policy_growth_composition_spec (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) (moments : Slice policy_growth.ConditionalMoments)
    (witness : policy_growth.PolicyGrowthWitness) (B : Nat)
    (source : OriginalProgramStorage program invariant B)
    (biasSource : BiasSourceResources program invariant witness.parameters witness.bias_bounds)
    (biasStorage : BiasConstructionStorage program invariant witness.parameters witness.bias_bounds)
    (property : Std.Usize → Prop)
    (hevent : ∀ (hm : moments.val.length = program.events.val.length)
      (hw : witness.events.val.length = program.events.val.length)
      (index : Std.Usize) (hi : index.val < program.events.val.length),
      policy_growth.check_bellman_event program invariant index .Lower
        (moments.val[index.val]'(by omega)) witness.parameters (witness.events.val[index.val]'(by omega))
        ⦃ result => match result with
          | .Established _ => property index
          | .Rejected _ | .Refuted _ _ _ => True ⦄) :
    policy_growth.check_policy_growth program invariant moments witness ⦃ result => match result with
      | .Established _ =>
          program.events.val ≠ [] ∧ moments.val.length = program.events.val.length ∧
          witness.events.val.length = program.events.val.length ∧
          ProgramEstablished program invariant B (original_program_resources program invariant B source) ∧
          BiasEstablished program invariant witness.parameters witness.bias_bounds ∧
          EventsThrough program property program.events.val.length
      | .Rejected _ | .Refuted _ _ _ => True ⦄ := by
  unfold policy_growth.check_policy_growth
  simp only [alloc.vec.Vec.is_empty, ok_bind]
  by_cases hempty : program.events.val = []
  · simp [hempty]
  · have hne : program.events.val.length ≠ 0 := by
      intro hz
      cases hlist : program.events.val with
      | nil => exact hempty hlist
      | cons head tail => simp [hlist] at hz
    simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hbadMoments : Slice.len moments != alloc.vec.Vec.len program.events
    · simp [hbadMoments]
    · rw [ite_eq_right hbadMoments]
      have hm : moments.val.length = program.events.val.length := by
        simpa [Slice.len, alloc.vec.Vec.len] using hbadMoments
      by_cases hbadWitnesses : alloc.vec.Vec.len witness.events != alloc.vec.Vec.len program.events
      · simp [hbadWitnesses]
      · rw [ite_eq_right hbadWitnesses]
        have hw : witness.events.val.length = program.events.val.length := by
          simpa [alloc.vec.Vec.len] using hbadWitnesses
        apply WP.spec_bind (check_invariant_program_source_spec program invariant B source)
        intro hard hhard
        cases hard with
        | Rejected reason => simp
        | Refuted kind location violation => simp
        | Established checkedUnit =>
          apply WP.spec_bind (check_bias_bounds_spec program invariant witness.parameters witness.bias_bounds
            biasSource biasStorage)
          intro boundary hboundary
          cases boundary with
          | Rejected reason => simp
          | Refuted kind location violation => simp
          | Established checkedUnit =>
            apply spec_mono (check_growth_events_spec program invariant moments witness.parameters witness.events
              property hm hw source.event_length (hevent hm hw))
            intro checked hchecked
            cases checked with
            | Rejected reason => trivial
            | Refuted kind location violation => trivial
            | Established checkedUnit => exact ⟨hempty, hm, hw, hhard, hboundary, hchecked⟩

structure BellmanClaimStorage (program : policy_invariant.InvariantProgram) (index : Std.Usize)
    (direction : policy_bellman.BellmanDirection) (moments : policy_growth.ConditionalMoments)
    (parameters : policy_growth.BellmanParameters) (witness : policy_growth.EventBellmanWitness)
    (claims : policy_invariant.InvariantClaimGroup) : Prop where
  residual : ∀ residual,
    policy_bellman.build_bellman_residual program index parameters.bias parameters.rate direction
      (alloc.vec.Vec.deref moments.features) (alloc.vec.Vec.deref witness.moment_multipliers) = ok (.Some residual) →
    CertificateStorage (alloc.vec.Vec.deref program.state) residual (alloc.vec.Vec.deref claims.premises)
      (alloc.vec.Vec.deref claims.bounds) witness.residual parameters.log_terms
  elapsed : ∀ (hi : index.val < program.events.val.length) claim,
    policy_state.state_form (alloc.vec.Vec.deref program.state)
      (program.events.val[index.val]'hi).transition.elapsed = ok claim →
    ImplicationStorage (alloc.vec.Vec.deref program.state) claim (alloc.vec.Vec.deref claims.premises)
      (alloc.vec.Vec.deref claims.bounds) witness.elapsed_nonnegative

theorem event_construction_claim_storage (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) (index : Std.Usize)
    (direction : policy_bellman.BellmanDirection) (moments : policy_growth.ConditionalMoments)
    (parameters : policy_growth.BellmanParameters) (witness : policy_growth.EventBellmanWitness)
    (claims : policy_invariant.InvariantClaimGroup)
    (storage : EventConstructionStorage program invariant index direction moments parameters witness)
    (hclaims : policy_invariant.event_claims program invariant index = ok (.Some claims)) :
    BellmanClaimStorage program index direction moments parameters witness claims :=
  ⟨fun residual hresidual => storage.residual claims residual hclaims hresidual,
    fun hi claim hclaim => storage.elapsed hi claims claim hclaims hclaim⟩

def BellmanClaimEstablished (program : policy_invariant.InvariantProgram) (index : Std.Usize)
    (hi : index.val < program.events.val.length)
    (hwf : TransitionWF (program.events.val[index.val]'hi).transition)
    (direction : policy_bellman.BellmanDirection) (moments : policy_growth.ConditionalMoments)
    (parameters : policy_growth.BellmanParameters) (witness : policy_growth.EventBellmanWitness)
    (claims : policy_invariant.InvariantClaimGroup) : Prop :=
  ObservableBias program.state.val parameters.bias ∧
  moments.features.val.length = witness.moment_multipliers.val.length ∧
  MomentPrefix program.dimension (alloc.vec.Vec.deref moments.features)
    (alloc.vec.Vec.deref witness.moment_multipliers) moments.features.val.length ∧
  ∀ env, PolicyInterval.BoxContains (alloc.vec.Vec.deref claims.bounds) env →
    ConstraintsHold program.state.val claims.premises.val env →
    0 ≤ expressionValue (program.events.val[index.val]'hi).transition.elapsed env ∧
    0 ≤ sourceBellmanValue program (program.events.val[index.val]'hi) hwf
      parameters.bias parameters.rate direction (alloc.vec.Vec.deref moments.features)
      (alloc.vec.Vec.deref witness.moment_multipliers) env

/-- The shared local validator proves the full original event residual and elapsed-time
sign under its stated claim group. Only a verified constructor may supply that group's
facts to a whole-program admission. -/
theorem check_bellman_claim_group_spec (program : policy_invariant.InvariantProgram) (index : Std.Usize)
    (hi : index.val < program.events.val.length)
    (direction : policy_bellman.BellmanDirection) (moments : policy_growth.ConditionalMoments)
    (parameters : policy_growth.BellmanParameters) (witness : policy_growth.EventBellmanWitness)
    (claims : policy_invariant.InvariantClaimGroup) (B C D : Nat)
    (source : BellmanResources program parameters.bias parameters.rate
      (alloc.vec.Vec.deref moments.features) (alloc.vec.Vec.deref witness.moment_multipliers) B C D)
    (elapsedCapacity : 2 * (formLimbCap (program.events.val[index.val]'hi).transition.elapsed + 1) + 4 < Usize.max)
    (storage : BellmanClaimStorage program index direction moments parameters witness claims) :
    policy_growth.check_bellman_claim_group program index direction moments parameters witness claims
      ⦃ result => match result with
        | .Established _ => BellmanClaimEstablished program index hi
            (source.events_wf _ (List.getElem_mem hi)) direction moments parameters witness claims
        | .Rejected _ | .Refuted _ _ _ => True ⦄ := by
  unfold policy_growth.check_bellman_claim_group
  apply WP.spec_bind (spec_with_eq _ _ (build_bellman_residual_spec program index parameters.bias
    parameters.rate direction (alloc.vec.Vec.deref moments.features)
    (alloc.vec.Vec.deref witness.moment_multipliers) B C D source))
  intro residual hresidual
  cases residual with
  | None => simp
  | Some residual =>
    obtain ⟨hresidualRun, hi', _hstate, _hwealthState, hbias, _helapsedDimension,
      _hwealthLength, hmomentLength, hmoments, _hwf, _hscalarCost, _hlogLength, _hlogStorage, hvalue⟩ := hresidual
    dsimp only
    rw [alloc.vec.Vec.index_slice_index,
      eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec program.events index hi), ok_bind]
    apply WP.spec_bind (spec_with_eq _ _ (state_form_spec (alloc.vec.Vec.deref program.state)
      (program.events.val[index.val]'hi).transition.elapsed
      (source.elapsed_wf _ (List.getElem_mem hi))
      (by simpa [alloc.vec.Vec.deref] using source.state_length) elapsedCapacity))
    intro elapsed ⟨helapsedRun, helapsed⟩
    apply WP.spec_bind (check_implication_stored_spec (alloc.vec.Vec.deref program.state) elapsed
      (alloc.vec.Vec.deref claims.premises) (alloc.vec.Vec.deref claims.bounds)
      witness.elapsed_nonnegative (storage.elapsed hi elapsed helapsedRun))
    intro elapsedChecked helapsedChecked
    cases elapsedChecked with
    | Rejected reason => simp
    | Refuted kind location violation => simp
    | Established checkedUnit =>
      apply spec_mono (check_residual_stored_spec (alloc.vec.Vec.deref program.state) residual
        (alloc.vec.Vec.deref claims.premises) (alloc.vec.Vec.deref claims.bounds)
        witness.residual parameters.log_terms (storage.residual residual hresidualRun))
      intro checked hchecked
      cases checked with
      | Rejected reason => trivial
      | Refuted kind location violation => trivial
      | Established checkedUnit =>
        refine ⟨hbias, by simpa [alloc.vec.Vec.deref] using hmomentLength,
          by simpa [alloc.vec.Vec.deref] using hmoments, ?_⟩
        intro env hbox hpremises
        have hindexed := (indexed_constraints_hold (alloc.vec.Vec.deref program.state).val
          (alloc.vec.Vec.deref claims.premises) env).mpr (by simpa [alloc.vec.Vec.deref] using hpremises)
        have htime := helapsedChecked env hbox hindexed
        have hres := hchecked env hbox hindexed
        refine ⟨?_, ?_⟩
        · have hformValue := helapsed.2.2 env
          simpa only [hformValue] using htime
        · simpa only [hvalue env] using hres

def BellmanEventEstablished (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) (index : Std.Usize)
    (hi : index.val < program.events.val.length)
    (hwf : TransitionWF (program.events.val[index.val]'hi).transition)
    (direction : policy_bellman.BellmanDirection) (moments : policy_growth.ConditionalMoments)
    (parameters : policy_growth.BellmanParameters) (witness : policy_growth.EventBellmanWitness) : Prop :=
  ObservableBias program.state.val parameters.bias ∧
  moments.features.val.length = witness.moment_multipliers.val.length ∧
  MomentPrefix program.dimension (alloc.vec.Vec.deref moments.features)
    (alloc.vec.Vec.deref witness.moment_multipliers) moments.features.val.length ∧
  ∀ env, PolicyInterval.BoxContains (alloc.vec.Vec.deref program.bounds) env →
    ConstraintsHold program.state.val program.premises.val env →
    ConstraintsHold program.state.val (invariantList program invariant) env →
    SourceConditions (program.events.val[index.val]'hi) env →
    0 ≤ expressionValue (program.events.val[index.val]'hi).transition.elapsed env ∧
    0 ≤ sourceBellmanValue program (program.events.val[index.val]'hi) hwf
      parameters.bias parameters.rate direction (alloc.vec.Vec.deref moments.features)
      (alloc.vec.Vec.deref witness.moment_multipliers) env

/-- The ordinary event entry derives the support group itself, so its accepted Bellman
inequality is conditional on exactly the original event, source facts and proved invariant. -/
theorem check_bellman_event_spec (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) (index : Std.Usize)
    (hi : index.val < program.events.val.length)
    (direction : policy_bellman.BellmanDirection) (moments : policy_growth.ConditionalMoments)
    (parameters : policy_growth.BellmanParameters) (witness : policy_growth.EventBellmanWitness)
    (B C D E : Nat)
    (source : BellmanResources program parameters.bias parameters.rate
      (alloc.vec.Vec.deref moments.features) (alloc.vec.Vec.deref witness.moment_multipliers) B C D)
    (eventSource : EventSourceResources program invariant (program.events.val[index.val]'hi) E)
    (maintenance : ∀ cash ∈ (program.events.val[index.val]'hi).cash.val,
      InputsWF (alloc.vec.Vec.deref cash.required).val)
    (elapsedCapacity : 2 * (formLimbCap (program.events.val[index.val]'hi).transition.elapsed + 1) + 4 < Usize.max)
    (storage : EventConstructionStorage program invariant index direction moments parameters witness) :
    policy_growth.check_bellman_event program invariant index direction moments parameters witness
      ⦃ result => match result with
        | .Established _ => BellmanEventEstablished program invariant index hi
            (source.events_wf _ (List.getElem_mem hi)) direction moments parameters witness
        | .Rejected _ | .Refuted _ _ _ => True ⦄ := by
  unfold policy_growth.check_bellman_event
  apply WP.spec_bind (spec_with_eq _ _ (event_claims_spec program invariant index hi
    (program.events.val[index.val]'hi) rfl (source.events_wf _ (List.getElem_mem hi))
    maintenance E eventSource))
  intro claims hclaims
  cases claims with
  | None => simp
  | Some claims =>
    obtain ⟨hclaimsRun, invariants, hinvariants, hbounds, hpremises, _htargets⟩ := hclaims
    apply spec_mono (check_bellman_claim_group_spec program index hi direction moments parameters witness
      claims B C D source elapsedCapacity
      (event_construction_claim_storage program invariant index direction moments parameters witness
        claims storage hclaimsRun))
    intro checked hchecked
    cases checked with
    | Rejected reason => trivial
    | Refuted kind location violation => trivial
    | Established checkedUnit =>
      refine ⟨hchecked.1, hchecked.2.1, hchecked.2.2.1, ?_⟩
      intro env hbox hsource hinvariant hconditions
      have hp : ConstraintsHold program.state.val claims.premises.val env := by
        apply (hpremises env).mpr
        refine ⟨hsource, ?_, hconditions⟩
        simpa only [hinvariants.2.2.2.2.2.1, invariantList] using hinvariant
      exact hchecked.2.2.2 env (by simpa only [hbounds] using hbox) hp

end SemArb.Realization.PolicyGrowth
