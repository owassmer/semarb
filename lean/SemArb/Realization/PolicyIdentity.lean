import SemArb.Realization.PolicyIdentityScans
import SemArb.Realization.StructuralEquality

/-! Identity consistency of the actual finite economic policy model.
A term ID denotes one expression, arity and input transformation throughout the model.
An occurrence ID denotes one input vector in a joint outcome, across its native pools.
Alternative outcomes may instantiate the same occurrence template differently.
-/

set_option autoImplicit false

namespace SemArb.Realization.PolicyCertificate
open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.StructuralEquality

def TermsMatch (entry target : policy_certificate.PolicyPosting) : Prop :=
  entry.term.id = target.term.id →
    entry.term.input_count = target.term.input_count ∧
    entry.term.expression = target.term.expression ∧
    entry.term_input_scaling = target.term_input_scaling

def PathTermsMatch (path : policy_certificate.PolicyPoolPath) (target : policy_certificate.PolicyPosting) : Prop :=
  ∀ entry ∈ path.postings.val, TermsMatch entry target

def OutcomeTermsMatch (outcome : policy_certificate.PolicyOutcome) (target : policy_certificate.PolicyPosting) : Prop :=
  ∀ path ∈ outcome.pool_paths.val, PathTermsMatch path target

def ActionTermsMatch (action : policy_certificate.PolicyAction) (target : policy_certificate.PolicyPosting) : Prop :=
  ∀ outcome ∈ action.outcomes.val, OutcomeTermsMatch outcome target

def ModelTermsMatch (model : policy_certificate.PolicyModel) (target : policy_certificate.PolicyPosting) : Prop :=
  ∀ action ∈ model.actions.val, ActionTermsMatch action target

def OccurrencesMatch (entry : policy_certificate.PolicyPosting) (target : conservation.Occurrence) : Prop :=
  entry.occurrence.id = target.id → entry.occurrence.inputs = target.inputs

def PathOccurrencesMatch (path : policy_certificate.PolicyPoolPath) (target : conservation.Occurrence) : Prop :=
  ∀ entry ∈ path.postings.val, OccurrencesMatch entry target

def OutcomeOccurrencesMatch (outcome : policy_certificate.PolicyOutcome) (target : conservation.Occurrence) : Prop :=
  ∀ path ∈ outcome.pool_paths.val, PathOccurrencesMatch path target

def PathIdentities (model : policy_certificate.PolicyModel) (outcome : policy_certificate.PolicyOutcome)
    (path : policy_certificate.PolicyPoolPath) : Prop :=
  ∀ entry ∈ path.postings.val, ModelTermsMatch model entry ∧ OutcomeOccurrencesMatch outcome entry.occurrence

def OutcomeIdentities (model : policy_certificate.PolicyModel) (outcome : policy_certificate.PolicyOutcome) : Prop :=
  ∀ path ∈ outcome.pool_paths.val, PathIdentities model outcome path

def ActionIdentities (model : policy_certificate.PolicyModel) (action : policy_certificate.PolicyAction) : Prop :=
  ∀ outcome ∈ action.outcomes.val, OutcomeIdentities model outcome

def PolicyIdentities (model : policy_certificate.PolicyModel) : Prop :=
  ∀ action ∈ model.actions.val, ActionIdentities model action

def PathIdentityDomain (path : policy_certificate.PolicyPoolPath) : Prop := path.postings.val.length < Usize.max

def OutcomeIdentityDomain (outcome : policy_certificate.PolicyOutcome) : Prop :=
  outcome.pool_paths.val.length < Usize.max ∧ ∀ path ∈ outcome.pool_paths.val, PathIdentityDomain path

def ActionIdentityDomain (action : policy_certificate.PolicyAction) : Prop :=
  action.outcomes.val.length < Usize.max ∧ ∀ outcome ∈ action.outcomes.val, OutcomeIdentityDomain outcome

/-- Only finite counter/storage bounds. No identity consistency is assumed. -/
def IdentityDomain (model : policy_certificate.PolicyModel) : Prop :=
  model.actions.val.length < Usize.max ∧ ∀ action ∈ model.actions.val, ActionIdentityDomain action

theorem policy_terms_match_spec (entry target : policy_certificate.PolicyPosting) :
    policy_certificate.policy_terms_match entry target ⦃ accepted =>
      accepted = true ↔ TermsMatch entry target ⦄ := by
  unfold policy_certificate.policy_terms_match
  by_cases hid : entry.term.id = target.term.id
  · simp only [hid, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases harity : entry.term.input_count = target.term.input_count
    · rw [ite_eq_left harity]
      apply WP.spec_bind (scalar_expr_eq_spec entry.term.expression target.term.expression)
      intro sameExpression hsameExpression
      by_cases heq : sameExpression = true
      · rw [ite_eq_left heq]
        refine spec_mono (input_scaling_vec_eq_spec entry.term_input_scaling target.term_input_scaling) ?_
        intro sameScaling hsameScaling
        have hexpr := hsameExpression.mp heq
        simpa [TermsMatch, hid, harity, hexpr] using hsameScaling
      · rw [ite_eq_right heq, spec_ok]
        simp only [Bool.false_eq_true, false_iff]
        intro hsame
        exact heq (hsameExpression.mpr ((hsame hid).2.1))
    · rw [ite_eq_right harity, spec_ok]
      simp only [Bool.false_eq_true, false_iff]
      exact fun hsame => harity (hsame hid).1
  · have hne : (entry.term.id != target.term.id) = true := by simp [hid]
    rw [ite_eq_left hne, spec_ok]
    simp [TermsMatch, hid]

theorem path_terms_match_spec (path : policy_certificate.PolicyPoolPath)
    (target : policy_certificate.PolicyPosting) (domain : PathIdentityDomain path) :
    policy_certificate.path_terms_match path target ⦃ accepted =>
      accepted = true ↔ PathTermsMatch path target ⦄ := by
  change allItems path.postings (fun entry => policy_certificate.policy_terms_match entry target)
    ⦃ accepted => accepted = true ↔ PathTermsMatch path target ⦄
  exact allItems_spec path.postings (fun entry => policy_certificate.policy_terms_match entry target)
      (fun entry => TermsMatch entry target) domain (fun entry _ => policy_terms_match_spec entry target)

theorem outcome_terms_match_spec (outcome : policy_certificate.PolicyOutcome)
    (target : policy_certificate.PolicyPosting) (domain : OutcomeIdentityDomain outcome) :
    policy_certificate.outcome_terms_match outcome target ⦃ accepted =>
      accepted = true ↔ OutcomeTermsMatch outcome target ⦄ := by
  change allItems outcome.pool_paths (fun path => policy_certificate.path_terms_match path target)
    ⦃ accepted => accepted = true ↔ OutcomeTermsMatch outcome target ⦄
  exact allItems_spec outcome.pool_paths (fun path => policy_certificate.path_terms_match path target)
      (fun path => PathTermsMatch path target) domain.1
      (fun path hpath => path_terms_match_spec path target (domain.2 path hpath))

theorem action_terms_match_spec (action : policy_certificate.PolicyAction)
    (target : policy_certificate.PolicyPosting) (domain : ActionIdentityDomain action) :
    policy_certificate.action_terms_match action target ⦃ accepted =>
      accepted = true ↔ ActionTermsMatch action target ⦄ := by
  change allItems action.outcomes (fun outcome => policy_certificate.outcome_terms_match outcome target)
    ⦃ accepted => accepted = true ↔ ActionTermsMatch action target ⦄
  exact allItems_spec action.outcomes (fun outcome => policy_certificate.outcome_terms_match outcome target)
      (fun outcome => OutcomeTermsMatch outcome target) domain.1
      (fun outcome houtcome => outcome_terms_match_spec outcome target (domain.2 outcome houtcome))

theorem model_terms_match_spec (model : policy_certificate.PolicyModel)
    (target : policy_certificate.PolicyPosting) (domain : IdentityDomain model) :
    policy_certificate.model_terms_match model target ⦃ accepted =>
      accepted = true ↔ ModelTermsMatch model target ⦄ := by
  change allItems model.actions (fun action => policy_certificate.action_terms_match action target)
    ⦃ accepted => accepted = true ↔ ModelTermsMatch model target ⦄
  exact allItems_spec model.actions (fun action => policy_certificate.action_terms_match action target)
      (fun action => ActionTermsMatch action target) domain.1
      (fun action haction => action_terms_match_spec action target (domain.2 action haction))

theorem path_occurrences_match_spec (path : policy_certificate.PolicyPoolPath)
    (target : conservation.Occurrence) (domain : PathIdentityDomain path) :
    policy_certificate.path_occurrences_match path target ⦃ accepted =>
      accepted = true ↔ PathOccurrencesMatch path target ⦄ := by
  unfold policy_certificate.path_occurrences_match policy_certificate.path_occurrences_match_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => path.postings.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ path.postings.val.length ∧
      ∀ (j : Nat) (hj : j < path.postings.val.length), j < i.val →
        OccurrencesMatch (path.postings.val[j]'hj) target)
  · intro i ⟨hile, hprevious⟩
    unfold policy_certificate.path_occurrences_match_loop.body
    by_cases hlt : i < alloc.vec.Vec.len path.postings
    · rw [ite_eq_left hlt]
      have hi : i.val < path.postings.val.length := by simpa [alloc.vec.Vec.len] using hlt
      simp only [alloc.vec.Vec.index_slice_index]
      rw [identity_eq_of_spec_eq (alloc.vec.Vec.index_usize_spec path.postings i hi)]
      simp only [identity_ok_bind]
      by_cases hid : (path.postings.val[i.val]'hi).occurrence.id = target.id
      · rw [ite_eq_left hid]
        apply WP.spec_bind (q_vec_eq_spec (path.postings.val[i.val]'hi).occurrence.inputs target.inputs)
        intro sameInputs hsameInputs
        by_cases hsame : sameInputs = true
        · rw [ite_eq_left hsame]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by unfold PathIdentityDomain at domain; simp; omega))
          intro next hnext
          have hn : next.val = i.val + 1 := by simpa using hnext
          rw [spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro j hj hjn
          by_cases hold : j < i.val
          · exact hprevious j hj hold
          · have heq : j = i.val := by omega
            subst j
            exact fun _ => hsameInputs.mp hsame
        · rw [ite_eq_right hsame, spec_ok]
          simp only [Bool.false_eq_true, false_iff]
          intro hall
          exact hsame (hsameInputs.mpr (hall _ (List.getElem_mem hi) hid))
      · rw [ite_eq_right hid]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by unfold PathIdentityDomain at domain; simp; omega))
        intro next hnext
        have hn : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj hjn
        by_cases hold : j < i.val
        · exact hprevious j hj hold
        · have heq : j = i.val := by omega
          subst j
          exact fun heq => False.elim (hid heq)
    · rw [ite_eq_right hlt, spec_ok]
      have hi : i.val = path.postings.val.length := by
        have : ¬ i.val < path.postings.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      constructor
      · intro _ entry hmember
        obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmember
        subst entry
        exact hprevious j hj (by omega)
      · intro _; rfl
  · simp

theorem outcome_occurrences_match_spec (outcome : policy_certificate.PolicyOutcome)
    (target : conservation.Occurrence) (domain : OutcomeIdentityDomain outcome) :
    policy_certificate.outcome_occurrences_match outcome target ⦃ accepted =>
      accepted = true ↔ OutcomeOccurrencesMatch outcome target ⦄ := by
  change allItems outcome.pool_paths (fun path => policy_certificate.path_occurrences_match path target)
    ⦃ accepted => accepted = true ↔ OutcomeOccurrencesMatch outcome target ⦄
  exact allItems_spec outcome.pool_paths (fun path => policy_certificate.path_occurrences_match path target)
      (fun path => PathOccurrencesMatch path target) domain.1
      (fun path hpath => path_occurrences_match_spec path target (domain.2 path hpath))

theorem check_path_identities_spec (model : policy_certificate.PolicyModel)
    (outcome : policy_certificate.PolicyOutcome) (path : policy_certificate.PolicyPoolPath)
    (modelDomain : IdentityDomain model) (outcomeDomain : OutcomeIdentityDomain outcome)
    (pathDomain : PathIdentityDomain path) :
    policy_certificate.check_path_identities model outcome path ⦃ verdict =>
      IdentityVerdict verdict (PathIdentities model outcome path) ⦄ := by
  unfold policy_certificate.check_path_identities policy_certificate.check_path_identities_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => path.postings.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ path.postings.val.length ∧
      ∀ (j : Nat) (hj : j < path.postings.val.length), j < i.val →
        ModelTermsMatch model (path.postings.val[j]'hj) ∧
          OutcomeOccurrencesMatch outcome (path.postings.val[j]'hj).occurrence)
  · intro i ⟨hile, hprevious⟩
    unfold policy_certificate.check_path_identities_loop.body
    by_cases hlt : i < alloc.vec.Vec.len path.postings
    · rw [ite_eq_left hlt]
      have hi : i.val < path.postings.val.length := by simpa [alloc.vec.Vec.len] using hlt
      simp only [alloc.vec.Vec.index_slice_index]
      rw [identity_eq_of_spec_eq (alloc.vec.Vec.index_usize_spec path.postings i hi)]
      simp only [identity_ok_bind]
      apply WP.spec_bind (model_terms_match_spec model (path.postings.val[i.val]'hi) modelDomain)
      intro termMatches htermMatches
      by_cases ht : termMatches = true
      · rw [ite_eq_left ht]
        apply WP.spec_bind (outcome_occurrences_match_spec outcome (path.postings.val[i.val]'hi).occurrence outcomeDomain)
        intro occurrenceMatches hoccurrenceMatches
        by_cases ho : occurrenceMatches = true
        · rw [ite_eq_left ho]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize)
            (by unfold PathIdentityDomain at pathDomain; simp; omega))
          intro next hnext
          have hn : next.val = i.val + 1 := by simpa using hnext
          rw [spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro j hj hjn
          by_cases hold : j < i.val
          · exact hprevious j hj hold
          · have heq : j = i.val := by omega
            subst j
            exact ⟨htermMatches.mp ht, hoccurrenceMatches.mp ho⟩
        · rw [ite_eq_right ho]
          simp only [policy_certificate.rejected, identity_ok_bind, spec_ok, IdentityVerdict]
          intro hall
          exact ho (hoccurrenceMatches.mpr (hall _ (List.getElem_mem hi)).2)
      · rw [ite_eq_right ht]
        simp only [policy_certificate.rejected, identity_ok_bind, spec_ok, IdentityVerdict]
        intro hall
        exact ht (htermMatches.mpr (hall _ (List.getElem_mem hi)).1)
    · rw [ite_eq_right hlt, spec_ok]
      have hi : i.val = path.postings.val.length := by
        have : ¬ i.val < path.postings.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro entry hmember
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmember
      subst entry
      exact hprevious j hj (by omega)
  · simp

theorem check_outcome_identities_spec (model : policy_certificate.PolicyModel)
    (outcome : policy_certificate.PolicyOutcome) (modelDomain : IdentityDomain model)
    (outcomeDomain : OutcomeIdentityDomain outcome) :
    policy_certificate.check_outcome_identities model outcome ⦃ verdict =>
      IdentityVerdict verdict (OutcomeIdentities model outcome) ⦄ := by
  change allVerdicts outcome.pool_paths (fun path => policy_certificate.check_path_identities model outcome path)
    ⦃ verdict => IdentityVerdict verdict (OutcomeIdentities model outcome) ⦄
  exact allVerdicts_spec outcome.pool_paths (fun path => policy_certificate.check_path_identities model outcome path)
      (fun path => PathIdentities model outcome path) outcomeDomain.1
      (fun path hpath => check_path_identities_spec model outcome path modelDomain outcomeDomain (outcomeDomain.2 path hpath))

theorem check_action_identities_spec (model : policy_certificate.PolicyModel)
    (action : policy_certificate.PolicyAction) (modelDomain : IdentityDomain model)
    (actionDomain : ActionIdentityDomain action) :
    policy_certificate.check_action_identities model action ⦃ verdict =>
      IdentityVerdict verdict (ActionIdentities model action) ⦄ := by
  change allVerdicts action.outcomes (fun outcome => policy_certificate.check_outcome_identities model outcome)
    ⦃ verdict => IdentityVerdict verdict (ActionIdentities model action) ⦄
  exact allVerdicts_spec action.outcomes (fun outcome => policy_certificate.check_outcome_identities model outcome)
      (fun outcome => OutcomeIdentities model outcome) actionDomain.1
      (fun outcome houtcome => check_outcome_identities_spec model outcome modelDomain (actionDomain.2 outcome houtcome))

/-- The actual public derivation's identity gate is sound and admits every represented
model whose IDs have these consistent meanings. -/
theorem check_policy_identities_spec (model : policy_certificate.PolicyModel) (domain : IdentityDomain model) :
    policy_certificate.check_policy_identities model ⦃ verdict => IdentityVerdict verdict (PolicyIdentities model) ⦄ := by
  change allVerdicts model.actions (fun action => policy_certificate.check_action_identities model action)
    ⦃ verdict => IdentityVerdict verdict (PolicyIdentities model) ⦄
  exact allVerdicts_spec model.actions (fun action => policy_certificate.check_action_identities model action)
      (fun action => ActionIdentities model action) domain.1
      (fun action haction => check_action_identities_spec model action domain (domain.2 action haction))

theorem check_policy_identities_positive (model : policy_certificate.PolicyModel)
    (domain : IdentityDomain model) (hidentities : PolicyIdentities model) :
    policy_certificate.check_policy_identities model = ok (.Established ()) := by
  obtain ⟨verdict, hresult, hclaim⟩ := identity_result_value _ _ (check_policy_identities_spec model domain)
  cases verdict with
  | Established checked => cases checked; exact hresult
  | Refuted kind loc violation => exact False.elim (hclaim hidentities)
  | Rejected reason => exact False.elim (hclaim hidentities)

end SemArb.Realization.PolicyCertificate
