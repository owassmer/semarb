import SemArb.Realization.PolicyMoments
import SemArb.Realization.PolicyIdentity

/-!
# Whole-law collection of funded policy moments

The collection loops preserve each action and law index. Rejection of a supported
probability table identifies a violated law condition; the successful rows retain
the exact moments proved by the monetary accumulator.
-/

set_option autoImplicit false

namespace SemArb.Realization.PolicyCertificate

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.GrowthLinear

def momentAt (row : alloc.vec.Vec policy_certificate.PolicyActionMoments) (action : Nat) :
    policy_certificate.PolicyActionMoments :=
  row.val.getD action { gain_lower := .Zero, gain_upper := .Zero, duration := .Zero, next_state_probability := alloc.vec.Vec.new _ }

def momentRowAt (rows : alloc.vec.Vec (alloc.vec.Vec policy_certificate.PolicyActionMoments))
    (law : Nat) : alloc.vec.Vec policy_certificate.PolicyActionMoments :=
  rows.val.getD law (alloc.vec.Vec.new _)

def LawDistinct (model : policy_certificate.PolicyModel) (law : Nat) : Prop :=
  ∀ j, j < law → (lawAt model j).law_id ≠ (lawAt model law).law_id

private def LawConditions (model : policy_certificate.PolicyModel) (law : Nat)
    (admissible : Nat → Prop) : Prop :=
  LawDistinct model law ∧ ∀ action, action < model.actions.val.length → admissible action

private def CollectedRow (model : policy_certificate.PolicyModel) (law : Nat)
    (claim : Nat → policy_certificate.PolicyActionMoments → Prop)
    (row : alloc.vec.Vec policy_certificate.PolicyActionMoments) : Prop :=
  row.val.length = model.actions.val.length ∧ LawDistinct model law ∧
    ∀ action, action < model.actions.val.length → claim action (momentAt row action)

private def CollectedRowVerdict (model : policy_certificate.PolicyModel) (law : Nat)
    (claim : Nat → policy_certificate.PolicyActionMoments → Prop) (admissible : Nat → Prop)
    (verdict : certificate.Verdict (alloc.vec.Vec policy_certificate.PolicyActionMoments)) : Prop :=
  match verdict with
  | .Established row => CollectedRow model law claim row
  | .Refuted _ _ _ | .Rejected _ => ¬ LawConditions model law admissible

private theorem law_moments_collect_spec (model : policy_certificate.PolicyModel)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (law : Std.Usize)
    (claim : Nat → policy_certificate.PolicyActionMoments → Prop) (admissible : Nat → Prop)
    (hl : law.val < model.laws.val.length)
    (hshape : (lawAt model law.val).probabilities.val.length = model.actions.val.length)
    (haindex : model.actions.val.length < Usize.max) (hlindex : model.laws.val.length < Usize.max)
    (hleaf : ∀ (action : Std.Usize), action.val < model.actions.val.length →
      policy_certificate.law_action_moments model gains law action ⦃ result =>
        match result with
        | .Established moment => claim action.val moment
        | .Refuted _ _ _ | .Rejected _ => ¬ admissible action.val ⦄) :
    policy_certificate.law_moments model gains law ⦃ result =>
      CollectedRowVerdict model law.val claim admissible result ⦄ := by
  unfold policy_certificate.law_moments
  simp only [alloc.vec.Vec.index_slice_index]
  rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.laws law hl)]
  simp only [ok_bind]
  have hget : model.laws.val[law.val]'hl = lawAt model law.val := by
    simp [lawAt, hl]
  rw [hget]
  have hsame : alloc.vec.Vec.len (lawAt model law.val).probabilities = alloc.vec.Vec.len model.actions := by
    apply UScalar.eq_of_val_eq
    simpa [alloc.vec.Vec.len] using hshape
  simp only [hsame, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (law_is_duplicate_spec model law hl hlindex)
  intro duplicate hduplicate
  by_cases hdup : duplicate = true
  · rw [ite_eq_left hdup]
    simp only [policy_certificate.rejected, spec_ok, CollectedRowVerdict]
    intro hgood
    obtain ⟨j, hj, heq⟩ := hduplicate.mp hdup
    exact hgood.1 j hj heq
  · rw [ite_eq_right hdup]
    have hnew : LawDistinct model law.val := by
      intro j hj heq
      exact hdup (hduplicate.mpr ⟨j, hj, heq⟩)
    unfold policy_certificate.law_moments_loop
    apply loop.spec_decr_nat
      (measure := fun st : alloc.vec.Vec policy_certificate.PolicyActionMoments × Std.Usize =>
        model.actions.val.length - st.2.val)
      (inv := fun st : alloc.vec.Vec policy_certificate.PolicyActionMoments × Std.Usize =>
        st.2.val ≤ model.actions.val.length ∧ st.1.val.length = st.2.val ∧
        ∀ action, action < st.2.val → claim action (momentAt st.1 action))
    · rintro ⟨row, action⟩ ⟨hile, hlength, hprior⟩
      dsimp only at *
      unfold policy_certificate.law_moments_loop.body
      by_cases hlt : action < alloc.vec.Vec.len model.actions
      · rw [ite_eq_left hlt]
        have ha : action.val < model.actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
        apply WP.spec_bind (hleaf action ha)
        intro moment hmoment
        cases moment with
        | Rejected reason =>
          simp only [policy_certificate.rejected, ok_bind, spec_ok, CollectedRowVerdict]
          intro hgood
          exact hmoment (hgood.2 action.val ha)
        | Refuted kind loc violation =>
          simp only [policy_certificate.refuted, ok_bind, spec_ok, CollectedRowVerdict]
          intro hgood
          exact hmoment (hgood.2 action.val ha)
        | Established moment =>
          apply WP.spec_bind (alloc.vec.Vec.push_spec row moment (by omega))
          intro next hn
          apply WP.spec_bind (Usize.add_spec (x := action) (y := 1#usize) (by simp; omega))
          intro j hj
          have hjv : j.val = action.val + 1 := by simpa using hj
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, by simp [hn, hlength, hjv], ?_⟩, by omega⟩
          intro k hk
          unfold momentAt
          rw [hn]
          by_cases hki : k < action.val
          · rw [List.getD_append _ _ _ _ (by omega)]
            exact hprior k hki
          · have hki : k = action.val := by omega
            subst k
            rw [List.getD_append_right _ _ _ _ (by omega), hlength]
            simpa using hmoment
      · rw [ite_eq_right hlt, spec_ok]
        have hi : action.val = model.actions.val.length := by
          have : ¬ action.val < model.actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
          omega
        exact ⟨by omega, hnew, by simpa [hi] using hprior⟩
    · simp

private def CollectedFamily (model : policy_certificate.PolicyModel)
    (claim : Nat → Nat → policy_certificate.PolicyActionMoments → Prop)
    (rows : alloc.vec.Vec (alloc.vec.Vec policy_certificate.PolicyActionMoments)) : Prop :=
  rows.val.length = model.laws.val.length ∧
    ∀ law, law < model.laws.val.length → CollectedRow model law (claim law) (momentRowAt rows law)

private def CollectedFamilyVerdict (model : policy_certificate.PolicyModel)
    (claim : Nat → Nat → policy_certificate.PolicyActionMoments → Prop) (admissible : Nat → Nat → Prop)
    (verdict : certificate.Verdict (alloc.vec.Vec (alloc.vec.Vec policy_certificate.PolicyActionMoments))) : Prop :=
  match verdict with
  | .Established rows => CollectedFamily model claim rows
  | .Refuted _ _ _ | .Rejected _ => ¬ ∀ law, law < model.laws.val.length →
      LawConditions model law (admissible law)

private theorem all_law_moments_collect_spec (model : policy_certificate.PolicyModel)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval))
    (claim : Nat → Nat → policy_certificate.PolicyActionMoments → Prop) (admissible : Nat → Nat → Prop)
    (hindex : model.laws.val.length < Usize.max)
    (hrow : ∀ (law : Std.Usize), law.val < model.laws.val.length →
      policy_certificate.law_moments model gains law ⦃ result =>
        CollectedRowVerdict model law.val (claim law.val) (admissible law.val) result ⦄) :
    policy_certificate.all_law_moments model gains ⦃ result =>
      CollectedFamilyVerdict model claim admissible result ⦄ := by
  unfold policy_certificate.all_law_moments policy_certificate.all_law_moments_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec (alloc.vec.Vec policy_certificate.PolicyActionMoments) × Std.Usize =>
      model.laws.val.length - st.2.val)
    (inv := fun st : alloc.vec.Vec (alloc.vec.Vec policy_certificate.PolicyActionMoments) × Std.Usize =>
      st.2.val ≤ model.laws.val.length ∧ st.1.val.length = st.2.val ∧
      ∀ law, law < st.2.val → CollectedRow model law (claim law) (momentRowAt st.1 law))
  · rintro ⟨rows, law⟩ ⟨hile, hlength, hprior⟩
    dsimp only at *
    unfold policy_certificate.all_law_moments_loop.body
    by_cases hlt : law < alloc.vec.Vec.len model.laws
    · rw [ite_eq_left hlt]
      have hl : law.val < model.laws.val.length := by simpa [alloc.vec.Vec.len] using hlt
      apply WP.spec_bind (hrow law hl)
      intro row hchecked
      cases row with
      | Rejected reason =>
        simp only [policy_certificate.rejected, ok_bind, spec_ok, CollectedFamilyVerdict]
        intro hgood
        exact hchecked (hgood law.val hl)
      | Refuted kind loc violation =>
        simp only [policy_certificate.refuted, ok_bind, spec_ok, CollectedFamilyVerdict]
        intro hgood
        exact hchecked (hgood law.val hl)
      | Established row =>
        apply WP.spec_bind (alloc.vec.Vec.push_spec rows row (by omega))
        intro next hn
        apply WP.spec_bind (Usize.add_spec (x := law) (y := 1#usize) (by simp; omega))
        intro j hj
        have hjv : j.val = law.val + 1 := by simpa using hj
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, by simp [hn, hlength, hjv], ?_⟩, by omega⟩
        intro k hk
        unfold momentRowAt
        rw [hn]
        by_cases hki : k < law.val
        · rw [List.getD_append _ _ _ _ (by omega)]
          exact hprior k hki
        · have hki : k = law.val := by omega
          subst k
          rw [List.getD_append_right _ _ _ _ (by omega), hlength]
          simpa [CollectedRowVerdict] using hchecked
    · rw [ite_eq_right hlt, spec_ok]
      have hi : law.val = model.laws.val.length := by
        have : ¬ law.val < model.laws.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      exact ⟨by omega, by simpa [hi] using hprior⟩
  · simp


/-- Every entry is indexed by the persistent law and the action from the source model. -/
structure LawMomentRow (model : policy_certificate.PolicyModel) (law : Nat)
    (row : alloc.vec.Vec policy_certificate.PolicyActionMoments) (R : Nat) : Prop where
  length : row.val.length = model.actions.val.length
  distinct : LawDistinct model law
  actions : ∀ action, action < model.actions.val.length →
    ActionMomentFacts model law action (momentAt row action) R

/-- All declared laws survive with the same action order and their fixed source identities. -/
structure AllMoments (model : policy_certificate.PolicyModel)
    (rows : alloc.vec.Vec (alloc.vec.Vec policy_certificate.PolicyActionMoments)) (R : Nat) : Prop where
  length : rows.val.length = model.laws.val.length
  laws : ∀ law, law < model.laws.val.length → LawMomentRow model law (momentRowAt rows law) R

def LawMomentAdmissible (model : policy_certificate.PolicyModel) (law : Nat) : Prop :=
  LawDistinct model law ∧ ∀ action, action < model.actions.val.length → MomentAdmissible model law action

def LawMomentVerdict (model : policy_certificate.PolicyModel) (law R : Nat)
    (verdict : certificate.Verdict (alloc.vec.Vec policy_certificate.PolicyActionMoments)) : Prop :=
  match verdict with
  | .Established row => LawMomentRow model law row R
  | .Refuted _ _ _ | .Rejected _ => ¬ LawMomentAdmissible model law

def AllMomentVerdict (model : policy_certificate.PolicyModel) (R : Nat)
    (verdict : certificate.Verdict (alloc.vec.Vec (alloc.vec.Vec policy_certificate.PolicyActionMoments))) : Prop :=
  match verdict with
  | .Established rows => AllMoments model rows R
  | .Refuted _ _ _ | .Rejected _ => ¬ ∀ law, law < model.laws.val.length → LawMomentAdmissible model law

/-- The actual row collector composes the proven monetary accumulator. No expected gain is
supplied as an independent parameter. Rejection contradicts a normalized, positive-duration law. -/
theorem law_moments_spec (model : policy_certificate.PolicyModel)
    (gains : alloc.vec.Vec (alloc.vec.Vec logarithm.LogInterval)) (law : Std.Usize) (B L R : Nat)
    (hl : law.val < model.laws.val.length)
    (hshape : (lawAt model law.val).probabilities.val.length = model.actions.val.length)
    (haindex : model.actions.val.length < Usize.max) (hlindex : model.laws.val.length < Usize.max)
    (domain : ∀ (action : Std.Usize), action.val < model.actions.val.length →
      MomentDomain model gains law action B)
    (allGains : AllGains model gains L)
    (hcap : ∀ action, action < model.actions.val.length →
      8 * (momentStorage (actionAt model action).outcomes.val.length B + 2 * B + 3) + 16 < Usize.max)
    (hbound : ∀ action, action < model.actions.val.length →
      momentStorage (actionAt model action).outcomes.val.length B ≤ R) :
    policy_certificate.law_moments model (alloc.vec.Vec.deref gains) law ⦃ result =>
      LawMomentVerdict model law.val R result ⦄ := by
  have hcollect := law_moments_collect_spec model (alloc.vec.Vec.deref gains) law
    (fun action moment => ActionMomentFacts model law.val action moment R)
    (MomentAdmissible model law.val) hl hshape haindex hlindex (by
      intro action ha
      refine spec_mono (law_action_moments_spec model gains law action B L
        (domain action ha) allGains (hcap action.val ha)) ?_
      intro result hresult
      cases result with
      | Established moment => exact hresult.enlarge (hbound action.val ha)
      | Refuted kind loc violation => exact hresult
      | Rejected reason => exact hresult)
  refine spec_mono hcollect ?_
  intro result hresult
  cases result with
  | Established row => exact ⟨hresult.1, hresult.2.1, hresult.2.2⟩
  | Refuted kind loc violation => exact hresult
  | Rejected reason => exact hresult

/-- The whole family is collected from exactly the same source-derived action gains. -/
theorem all_law_moments_spec (model : policy_certificate.PolicyModel)
    (gains : alloc.vec.Vec (alloc.vec.Vec logarithm.LogInterval)) (B L R : Nat)
    (hshape : ∀ law, law < model.laws.val.length →
      (lawAt model law).probabilities.val.length = model.actions.val.length)
    (haindex : model.actions.val.length < Usize.max) (hlindex : model.laws.val.length < Usize.max)
    (domain : ∀ (law action : Std.Usize), law.val < model.laws.val.length →
      action.val < model.actions.val.length → MomentDomain model gains law action B)
    (allGains : AllGains model gains L)
    (hcap : ∀ action, action < model.actions.val.length →
      8 * (momentStorage (actionAt model action).outcomes.val.length B + 2 * B + 3) + 16 < Usize.max)
    (hbound : ∀ action, action < model.actions.val.length →
      momentStorage (actionAt model action).outcomes.val.length B ≤ R) :
    policy_certificate.all_law_moments model (alloc.vec.Vec.deref gains) ⦃ result =>
      AllMomentVerdict model R result ⦄ := by
  have hcollect := all_law_moments_collect_spec model (alloc.vec.Vec.deref gains)
    (fun law action moment => ActionMomentFacts model law action moment R)
    (MomentAdmissible model) hlindex (by
      intro law hl
      refine spec_mono (law_moments_spec model gains law B L R hl (hshape law.val hl)
        haindex hlindex (fun action ha => domain law action hl ha) allGains hcap hbound) ?_
      intro result hresult
      cases result with
      | Established row => exact ⟨hresult.length, hresult.distinct, hresult.actions⟩
      | Refuted kind loc violation => exact hresult
      | Rejected reason => exact hresult)
  refine spec_mono hcollect ?_
  intro result hresult
  cases result with
  | Established rows =>
    refine ⟨hresult.1, ?_⟩
    intro law hl
    have h := hresult.2 law hl
    exact ⟨h.1, h.2.1, h.2.2⟩
  | Refuted kind loc violation => exact hresult
  | Rejected reason => exact hresult

/-- A represented, normalized family with positive expected durations actually returns an
Established value. This conclusion is about the extracted collector, not a hypothetical row. -/
theorem all_law_moments_positive (model : policy_certificate.PolicyModel)
    (gains : alloc.vec.Vec (alloc.vec.Vec logarithm.LogInterval)) (B L R : Nat)
    (hshape : ∀ law, law < model.laws.val.length →
      (lawAt model law).probabilities.val.length = model.actions.val.length)
    (haindex : model.actions.val.length < Usize.max) (hlindex : model.laws.val.length < Usize.max)
    (domain : ∀ (law action : Std.Usize), law.val < model.laws.val.length →
      action.val < model.actions.val.length → MomentDomain model gains law action B)
    (allGains : AllGains model gains L)
    (hcap : ∀ action, action < model.actions.val.length →
      8 * (momentStorage (actionAt model action).outcomes.val.length B + 2 * B + 3) + 16 < Usize.max)
    (hbound : ∀ action, action < model.actions.val.length →
      momentStorage (actionAt model action).outcomes.val.length B ≤ R)
    (hadmit : ∀ law, law < model.laws.val.length → LawMomentAdmissible model law) :
    ∃ rows, policy_certificate.all_law_moments model (alloc.vec.Vec.deref gains) =
      ok (.Established rows) ∧ AllMoments model rows R := by
  obtain ⟨result, hok, hresult⟩ := spec_value _ _ (all_law_moments_spec model gains B L R
    hshape haindex hlindex domain allGains hcap hbound)
  cases result with
  | Established rows => exact ⟨rows, hok, hresult⟩
  | Refuted kind loc violation => exact False.elim (hresult hadmit)
  | Rejected reason => exact False.elim (hresult hadmit)

/-- Source representation and finite-resource conditions for the moment layer. Probability
signs, total probability, and positive duration are conclusions of the actual checker. -/
structure MomentSourceDomain (model : policy_certificate.PolicyModel) (B R : Nat) : Prop where
  action_index : model.actions.val.length < Usize.max
  law_index : model.laws.val.length < Usize.max
  state_index : model.states.val.length < Usize.max
  law_shape : ∀ law, law < model.laws.val.length →
    (lawAt model law).probabilities.val.length = model.actions.val.length
  probability_shape : ∀ law, law < model.laws.val.length → ∀ action, action < model.actions.val.length →
    (actionProbabilities model law action).val.length = (actionAt model action).outcomes.val.length
  probability_wf : ∀ law, law < model.laws.val.length → ∀ action, action < model.actions.val.length →
    SliceWF (alloc.vec.Vec.deref (actionProbabilities model law action)) B
  elapsed_size : ∀ action, action < model.actions.val.length →
    ∀ outcome, outcome < (actionAt model action).outcomes.val.length →
      qLimbs (outcomeAt (actionAt model action) outcome).elapsed ≤ B
  moment_cap : ∀ action, action < model.actions.val.length →
    8 * (momentStorage (actionAt model action).outcomes.val.length B + 2 * B + 3) + 16 < Usize.max
  moment_storage : ∀ action, action < model.actions.val.length →
    momentStorage (actionAt model action).outcomes.val.length B ≤ R

/-- Actual computed gain rows supply every interval premise of the monetary accumulator. -/
theorem moment_domain_of_all_gains (model : policy_certificate.PolicyModel)
    (gains : alloc.vec.Vec (alloc.vec.Vec logarithm.LogInterval)) (law action : Std.Usize)
    (B C T N L M R : Nat) (hl : law.val < model.laws.val.length)
    (ha : action.val < model.actions.val.length)
    (actionDomain : ActionDomain model action.val B C T N)
    (sources : MomentSourceDomain model M R) (allGains : AllGains model gains L)
    (hbound : L ≤ M) : MomentDomain model gains law action M := by
  have hrow := (allGains.2 action.val ha).1
  refine ⟨hl, ha, ?_, ?_⟩
  · rw [sources.law_shape law.val hl]
    exact ha
  · refine ⟨?_, ?_, sources.probability_shape law.val hl action.val ha,
      sources.probability_wf law.val hl action.val ha, ?_, ?_, ?_, ?_, ?_, ?_,
      actionDomain.outcome_index, sources.state_index⟩
    · simpa only [alloc.vec.Vec.deref, Slice.from_val, allGains.1] using ha
    · simpa [momentGainRow, gainRowAt, alloc.vec.Vec.deref] using hrow.1
    · intro outcome ho
      simpa [momentGainRow, gainRowAt, alloc.vec.Vec.deref] using (hrow.2 outcome ho).interval_wf
    · intro outcome ho
      have h := le_trans (hrow.2 outcome ho).lower_size hbound
      simpa [momentGainRow, gainRowAt, alloc.vec.Vec.deref] using h
    · intro outcome ho
      have h := le_trans (hrow.2 outcome ho).upper_size hbound
      simpa [momentGainRow, gainRowAt, alloc.vec.Vec.deref] using h
    · intro outcome ho
      simpa [momentOutcome, outcomeAt] using actionDomain.elapsed_wf outcome ho
    · intro outcome ho
      simpa [momentOutcome, outcomeAt] using sources.elapsed_size action.val ha outcome ho
    · intro outcome ho
      simpa [momentOutcome, outcomeAt] using actionDomain.next_index outcome ho

/-- Domain requirements contain source shapes and exact-number resource bounds only. The
checker establishes all monetary inequalities and the successor relation itself. -/
structure PolicyDerivationDomain (model : policy_certificate.PolicyModel) (terms : Std.U64)
    (B C T N P L M R : Nat) : Prop where
  states : ModelStateDomain model C P
  moments : MomentSourceDomain model M R
  states_nonempty : 0 < model.states.val.length
  actions_nonempty : 0 < model.actions.val.length
  laws_nonempty : 0 < model.laws.val.length
  pools_nonempty : 0 < (stateAt model 0).pools.val.length
  pool_index : P < Usize.max
  state_cap : 2 * ((P + 1) * (2 * C + 1)) + 4 < Usize.max
  actions : ∀ action, action < model.actions.val.length → ActionDomain model action B C T N
  action_resources : ∀ action, action < model.actions.val.length →
    ActionResources model action C T N (P * (2 * C + 1)) terms
  gain_storage : ∀ action, action < model.actions.val.length →
    actionGainStorage model action C T N (P * (2 * C + 1)) terms ≤ L
  gain_bound : L ≤ M

/-- Existing economic representation bounds cover every counter in the identity scans. -/
theorem policy_identity_domain (model : policy_certificate.PolicyModel) (terms : Std.U64)
    (B C T N P L M R : Nat) (domain : PolicyDerivationDomain model terms B C T N P L M R) :
    IdentityDomain model := by
  refine ⟨domain.moments.action_index, ?_⟩
  intro action haction
  obtain ⟨a, ha, heq⟩ := List.mem_iff_getElem.mp haction
  subst action
  have hget : model.actions.val[a]'ha = actionAt model a := by
    simp [actionAt, ha]
  rw [hget]
  have hd := domain.actions a ha
  have hr := domain.action_resources a ha
  refine ⟨hd.outcome_index, ?_⟩
  intro outcome houtcome
  obtain ⟨o, ho, heq⟩ := List.mem_iff_getElem.mp houtcome
  subst outcome
  have hoget : (actionAt model a).outcomes.val[o]'ho = outcomeAt (actionAt model a) o := by
    simp [outcomeAt, ho]
  rw [hoget]
  have hp := hd.outcome_domain o ho
  refine ⟨?_, ?_⟩
  · rw [hp.path_count]
    exact hr.pool_index
  · intro path hpath
    exact lt_of_le_of_lt (hp.postings_count path hpath) hr.posting_index

/-- The admitted model has one common state inventory, every structural outcome funded and
term-derived, and each declared law's true expected log gain enclosed by its computed row. -/
structure DerivedPolicyFacts (model : policy_certificate.PolicyModel)
    (rows : alloc.vec.Vec (alloc.vec.Vec policy_certificate.PolicyActionMoments)) (R : Nat) : Prop where
  moments : AllMoments model rows R
  states : ∀ state ∈ model.states.val, StateFacts state (stateAt model 0)
  identities : PolicyIdentities model
  action_distinct : ∀ action, action < model.actions.val.length →
    ∀ prior, prior < action → actionKey (actionAt model prior) ≠ actionKey (actionAt model action)
  outcomes : ∀ action, action < model.actions.val.length →
    ∀ outcome, outcome < (actionAt model action).outcomes.val.length → OutcomeEconomics model action outcome

/-- Cash and solvency of the entire path space, independent of how any
particular decision or law weights it. No synthetic law is used to isolate a path. -/
theorem derive_path_gains_spec (model : policy_certificate.PolicyModel) (terms : Std.U64)
    (B C T N P L M R : Nat) (domain : PolicyDerivationDomain model terms B C T N P L M R) :
    policy_certificate.derive_path_gains model terms ⦃ result =>
      match result with
      | .Established gains => AllGains model gains L ∧
          (∀ state ∈ model.states.val, StateFacts state (stateAt model 0)) ∧ PolicyIdentities model
      | .Refuted _ _ _ | .Rejected _ => True ⦄ := by
  unfold policy_certificate.derive_path_gains
  apply WP.spec_bind (check_state_domains_spec model C P domain.states domain.states_nonempty
    domain.actions_nonempty domain.laws_nonempty domain.pools_nonempty
    domain.moments.state_index domain.pool_index domain.state_cap)
  intro stateValues hstates
  cases stateValues with
  | Rejected reason => simp [policy_certificate.rejected]
  | Refuted kind loc violation => simp [policy_certificate.refuted]
  | Established values =>
    obtain ⟨hvalues, hstatefacts⟩ := hstates
    apply WP.spec_bind (check_policy_identities_spec model
      (policy_identity_domain model terms B C T N P L M R domain))
    intro identities hidentities
    cases identities with
    | Rejected reason => simp [policy_certificate.rejected]
    | Refuted kind loc violation => simp [policy_certificate.refuted]
    | Established checked =>
      refine spec_mono (all_action_gains_spec model (alloc.vec.Vec.deref values) terms
        B C T N (P * (2 * C + 1)) L domain.actions domain.action_resources
        domain.gain_storage domain.moments.action_index hvalues) ?_
      intro result h
      cases result with
      | Rejected reason => trivial
      | Refuted kind loc violation => trivial
      | Established gains => exact ⟨h, hstatefacts, hidentities⟩

/-- Refinement of the public Rust derivation from governing posting expressions through cash
prefixes and successor allocations to every law's expected log gain. No successful helper
output or independently claimed gain is assumed. -/
theorem derive_policy_moments_spec (model : policy_certificate.PolicyModel) (terms : Std.U64)
    (B C T N P L M R : Nat) (domain : PolicyDerivationDomain model terms B C T N P L M R) :
    policy_certificate.derive_policy_moments model terms ⦃ result =>
      match result with
      | .Established rows => DerivedPolicyFacts model rows R
      | .Refuted _ _ _ | .Rejected _ => True ⦄ := by
  unfold policy_certificate.derive_policy_moments
  apply WP.spec_bind (derive_path_gains_spec model terms B C T N P L M R domain)
  intro actionGains hgains
  cases actionGains with
  | Rejected reason => simp [policy_certificate.rejected]
  | Refuted kind loc violation => simp [policy_certificate.refuted]
  | Established gains =>
    obtain ⟨hgains, hstatefacts, hidentities⟩ := hgains
    refine spec_mono (all_law_moments_spec model gains M L R domain.moments.law_shape
      domain.moments.action_index domain.moments.law_index (by
        intro law action hl ha
        exact moment_domain_of_all_gains model gains law action B C T N L M R hl ha
          (domain.actions action.val ha) domain.moments hgains domain.gain_bound)
      hgains domain.moments.moment_cap domain.moments.moment_storage) ?_
    intro result hresult
    cases result with
    | Refuted kind loc violation => trivial
    | Rejected reason => trivial
    | Established rows =>
      refine ⟨hresult, hstatefacts, hidentities, ?_, ?_⟩
      · intro action ha
        exact (hgains.2 action ha).2
      · intro action ha outcome ho
        exact ((hgains.2 action ha).1.2 outcome ho).economics

end SemArb.Realization.PolicyCertificate
