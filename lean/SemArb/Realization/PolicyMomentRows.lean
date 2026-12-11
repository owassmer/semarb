import SemArb.Realization.PolicyMoments
import SemArb.Realization.PolicyIdentity
import SemArb.Realization.PolicyPoint
import SemArb.Realization.PolicyDomain

/-! Whole-law collection of economic moments. All action rows come from the probability
and occupation projections of one checked member of each persistent region. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace SemArb.Realization.PolicyCertificate

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.GrowthLinear SemArb.Realization.GrowthCertificate
open SemArb.Realization.PolicyDomain

def momentAt (row : alloc.vec.Vec policy_certificate.PolicyActionMoments) (action : Nat) :
    policy_certificate.PolicyActionMoments :=
  row.val.getD action { gain_lower := .Zero, gain_upper := .Zero, duration := .Zero, next_state_probability := alloc.vec.Vec.new _ }

def momentRowAt (rows : alloc.vec.Vec (alloc.vec.Vec policy_certificate.PolicyActionMoments))
    (law : Nat) : alloc.vec.Vec policy_certificate.PolicyActionMoments :=
  rows.val.getD law (alloc.vec.Vec.new _)

def actionOffset (model : policy_certificate.PolicyModel) : Nat → Nat
  | 0 => 0
  | n + 1 => actionOffset model n + (actionAt model n).outcomes.val.length

theorem actionOffset_mono (model : policy_certificate.PolicyModel) : Monotone (actionOffset model) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [actionOffset]
  omega

def LawDistinct (model : policy_certificate.PolicyModel) (law : Nat) : Prop :=
  ∀ j, j < law → (lawAt model j).law_id ≠ (lawAt model law).law_id

private def FailedRow (verdict : certificate.Verdict (alloc.vec.Vec policy_certificate.PolicyActionMoments)) : Prop :=
  match verdict with
  | .Established _ => False
  | .Refuted _ _ _ | .Rejected _ => True

private def PartialRow (claim : Nat → policy_certificate.PolicyActionMoments → Prop)
    (count : Nat) (row : alloc.vec.Vec policy_certificate.PolicyActionMoments)
    (stopped : Bool) (failure : opt.Opt (certificate.Verdict (alloc.vec.Vec policy_certificate.PolicyActionMoments))) : Prop :=
  match failure with
  | .None => stopped = false ∧ row.val.length = count ∧
      ∀ action, action < count → claim action (momentAt row action)
  | .Some bad => stopped = true ∧ FailedRow bad

private def CollectedActions (model : policy_certificate.PolicyModel)
    (claim : Nat → policy_certificate.PolicyActionMoments → Prop)
    (row : alloc.vec.Vec policy_certificate.PolicyActionMoments) (offset : Std.Usize)
    (failure : opt.Opt (certificate.Verdict (alloc.vec.Vec policy_certificate.PolicyActionMoments))) : Prop :=
  match failure with
  | .None => offset.val = actionOffset model model.actions.val.length ∧
      row.val.length = model.actions.val.length ∧
      ∀ action, action < model.actions.val.length → claim action (momentAt row action)
  | .Some bad => FailedRow bad

private abbrev RowLoopState := alloc.vec.Vec policy_certificate.PolicyActionMoments × Std.Usize × Std.Usize × Bool ×
  opt.Opt (certificate.Verdict (alloc.vec.Vec policy_certificate.PolicyActionMoments))

private abbrev RowLoopOutput := alloc.vec.Vec policy_certificate.PolicyActionMoments × Std.Usize ×
  opt.Opt (certificate.Verdict (alloc.vec.Vec policy_certificate.PolicyActionMoments))

private theorem advance_row_spec (model : policy_certificate.PolicyModel)
    (claim : Nat → policy_certificate.PolicyActionMoments → Prop)
    (row : alloc.vec.Vec policy_certificate.PolicyActionMoments) (offset action : Std.Usize)
    (stopped : Bool) (failure : opt.Opt (certificate.Verdict (alloc.vec.Vec policy_certificate.PolicyActionMoments)))
    (ha : action.val < model.actions.val.length)
    (hoffset : offset.val = actionOffset model action.val)
    (hrow : PartialRow claim (action.val + 1) row stopped failure)
    (haindex : model.actions.val.length < Usize.max)
    (hoindex : actionOffset model model.actions.val.length < Usize.max) :
    (do
      let pa ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice policy_certificate.PolicyAction)
        model.actions action
      let nextOffset ← offset + alloc.vec.Vec.len pa.outcomes
      let nextAction ← action + 1#usize
      ok (ControlFlow.cont (row, nextOffset, nextAction, stopped, failure) : ControlFlow RowLoopState RowLoopOutput)) ⦃ result =>
        match result with
        | .done out => CollectedActions model claim out.1 out.2.1 out.2.2
        | .cont st => (st.2.2.1.val ≤ model.actions.val.length ∧
            st.2.1.val = actionOffset model st.2.2.1.val ∧
            PartialRow claim st.2.2.1.val st.1 st.2.2.2.1 st.2.2.2.2) ∧
            model.actions.val.length - st.2.2.1.val < model.actions.val.length - action.val
            ⦄ := by
  simp only [alloc.vec.Vec.index_slice_index]
  rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.actions action ha)]
  simp only [ok_bind]
  have hget : model.actions.val[action.val]'ha = actionAt model action.val := by simp [actionAt, ha]
  rw [hget]
  have hbound : actionOffset model (action.val + 1) ≤ actionOffset model model.actions.val.length :=
    actionOffset_mono model (by omega)
  have hnext : offset.val + (actionAt model action.val).outcomes.val.length < Usize.max := by
    rw [hoffset]
    change actionOffset model (action.val + 1) < Usize.max
    omega
  apply WP.spec_bind (Usize.add_spec (x := offset) (y := alloc.vec.Vec.len (actionAt model action.val).outcomes)
    (by simpa [alloc.vec.Vec.len] using le_of_lt hnext))
  intro nextOffset hn
  have hnv : nextOffset.val = actionOffset model (action.val + 1) := by
    simpa [alloc.vec.Vec.len, hoffset, actionOffset] using hn
  apply WP.spec_bind (Usize.add_spec (x := action) (y := 1#usize) (by simp; omega))
  intro nextAction ha'
  have hav : nextAction.val = action.val + 1 := by simpa using ha'
  rw [spec_ok]
  change (nextAction.val ≤ model.actions.val.length ∧
    nextOffset.val = actionOffset model nextAction.val ∧
    PartialRow claim nextAction.val row stopped failure) ∧
    model.actions.val.length - nextAction.val < model.actions.val.length - action.val
  exact ⟨⟨by omega, by simpa [hav] using hnv, by simpa [hav] using hrow⟩, by omega⟩

private theorem law_moments_loop_collect_spec (model : policy_certificate.PolicyModel)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (law : Std.Usize)
    (point : policy_domain.PolicyLawPoint)
    (claim : Nat → policy_certificate.PolicyActionMoments → Prop)
    (haindex : model.actions.val.length < Usize.max)
    (hoindex : actionOffset model model.actions.val.length < Usize.max)
    (hleaf : ∀ (action offset : Std.Usize), action.val < model.actions.val.length →
      offset.val = actionOffset model action.val →
      policy_certificate.point_action_moments model gains law action point offset ⦃ result =>
        EstablishedClaim result (claim action.val) ⦄) :
    policy_certificate.law_moments_loop model.coordinates model.states model.actions model.laws
      gains law point (alloc.vec.Vec.new _) 0#usize 0#usize false .None ⦃ result =>
        CollectedActions model claim result.1 result.2.1 result.2.2 ⦄ := by
  unfold policy_certificate.law_moments_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec policy_certificate.PolicyActionMoments × Std.Usize × Std.Usize × Bool ×
      opt.Opt (certificate.Verdict (alloc.vec.Vec policy_certificate.PolicyActionMoments)) =>
      model.actions.val.length - st.2.2.1.val)
    (inv := fun st : alloc.vec.Vec policy_certificate.PolicyActionMoments × Std.Usize × Std.Usize × Bool ×
      opt.Opt (certificate.Verdict (alloc.vec.Vec policy_certificate.PolicyActionMoments)) =>
      st.2.2.1.val ≤ model.actions.val.length ∧ st.2.1.val = actionOffset model st.2.2.1.val ∧
      PartialRow claim st.2.2.1.val st.1 st.2.2.2.1 st.2.2.2.2)
  · rintro ⟨row, offset, action, stopped, failure⟩ ⟨hile, hoffset, hrow⟩
    dsimp only at *
    unfold policy_certificate.law_moments_loop.body
    by_cases hlt : action < alloc.vec.Vec.len model.actions
    · rw [ite_eq_left hlt]
      have ha : action.val < model.actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases failure with
      | Some bad =>
        have hs : stopped = true := hrow.1
        rw [hs]
        simp only [↓reduceIte, spec_ok, CollectedActions]
        exact hrow.2
      | None =>
        have hs : stopped = false := hrow.1
        rw [hs]
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (hleaf action offset ha hoffset)
        intro moment hmoment
        cases moment with
        | Rejected reason =>
          simp only [policy_certificate.rejected, ok_bind, Aeneas.Std.uncurry]
          have hex := advance_row_spec model claim row offset action true
            (.Some (.Rejected reason)) ha hoffset (by simp [PartialRow, FailedRow]) haindex hoindex
          convert hex using 1
          funext result
          cases result <;> rfl
        | Refuted kind loc violation =>
          simp only [policy_certificate.refuted, ok_bind, Aeneas.Std.uncurry]
          have hex := advance_row_spec model claim row offset action true
            (.Some (.Refuted kind loc violation)) ha hoffset (by simp [PartialRow, FailedRow]) haindex hoindex
          convert hex using 1
          funext result
          cases result <;> rfl
        | Established checked =>
          simp only [Aeneas.Std.bind_assoc, ok_bind, Aeneas.Std.uncurry]
          apply WP.spec_bind (alloc.vec.Vec.push_spec row checked (by have := hrow.2.1; omega))
          intro next hn
          have hnextrow : PartialRow claim (action.val + 1) next false .None := by
            refine ⟨rfl, by simp [hn, hrow.2.1], ?_⟩
            intro k hk
            unfold momentAt
            rw [hn]
            by_cases hprior : k < action.val
            · rw [List.getD_append _ _ _ _ (by have := hrow.2.1; omega)]
              exact hrow.2.2 k hprior
            · have heq : k = action.val := by omega
              subst k
              rw [List.getD_append_right _ _ _ _ (by have := hrow.2.1; omega), hrow.2.1]
              simpa [EstablishedClaim] using hmoment
          have hex := advance_row_spec model claim next offset action false .None ha hoffset hnextrow haindex hoindex
          convert hex using 1
          funext result
          cases result <;> rfl
    · rw [ite_eq_right hlt, spec_ok]
      have heq : action.val = model.actions.val.length := by
        have hnot : ¬ action.val < model.actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      cases failure with
      | None => exact ⟨by simpa [heq] using hoffset, by simpa [heq] using hrow.2.1,
          by simpa [heq] using hrow.2.2⟩
      | Some bad => exact hrow.2
  · simp [PartialRow, actionOffset]

private theorem law_moments_collect_spec (model : policy_certificate.PolicyModel)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (law : Std.Usize) (lift : Slice num.Q)
    (D : Nat) (claim : policy_domain.PolicyLawPoint → Nat → policy_certificate.PolicyActionMoments → Prop)
    (hl : law.val < model.laws.val.length)
    (haindex : model.actions.val.length < Usize.max) (hlindex : model.laws.val.length < Usize.max)
    (hoindex : actionOffset model model.actions.val.length < Usize.max)
    (resources : DomainResources (lawAt model law.val).domain D) (liftwf : SliceWF lift D)
    (hleaf : ∀ point, MemberEvidence (lawAt model law.val).domain lift D point →
      ∀ (action offset : Std.Usize), action.val < model.actions.val.length →
        offset.val = actionOffset model action.val →
        policy_certificate.point_action_moments model gains law action point offset ⦃ result =>
          EstablishedClaim result (claim point action.val) ⦄) :
    policy_certificate.law_moments model gains law lift ⦃ result =>
      EstablishedClaim result (fun row => ∃ point,
        MemberEvidence (lawAt model law.val).domain lift D point ∧ LawDistinct model law.val ∧
        point.probability.val.length = actionOffset model model.actions.val.length ∧
        point.occupation.val.length = actionOffset model model.actions.val.length ∧
        row.val.length = model.actions.val.length ∧
        ∀ action, action < model.actions.val.length → claim point action (momentAt row action)) ⦄ := by
  unfold policy_certificate.law_moments
  apply WP.spec_bind (law_is_duplicate_spec model law hl hlindex)
  intro duplicate hduplicate
  by_cases hdup : duplicate = true
  · rw [ite_eq_left hdup]
    simp [policy_certificate.rejected, EstablishedClaim]
  · rw [ite_eq_right hdup]
    have hnew : LawDistinct model law.val := by
      intro j hj heq
      exact hdup (hduplicate.mpr ⟨j, hj, heq⟩)
    simp only [alloc.vec.Vec.index_slice_index]
    rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.laws law hl)]
    simp only [ok_bind]
    have hget : model.laws.val[law.val]'hl = lawAt model law.val := by simp [lawAt, hl]
    rw [hget]
    apply WP.spec_bind (check_region_member_spec (lawAt model law.val).domain lift D resources liftwf)
    intro member hmember
    cases member with
    | Rejected reason => simp [policy_certificate.rejected, EstablishedClaim]
    | Refuted kind loc violation => simp [policy_certificate.refuted, EstablishedClaim]
    | Established point =>
      apply WP.spec_bind (law_moments_loop_collect_spec model gains law point (claim point)
        haindex hoindex (hleaf point hmember))
      rintro ⟨row, offset, failure⟩ hrow
      simp only [Aeneas.Std.uncurry]
      cases failure with
      | Some bad =>
        cases bad with
        | Rejected reason => simp [EstablishedClaim]
        | Refuted kind loc violation => simp [EstablishedClaim]
        | Established badrow => exact False.elim hrow
      | None =>
        by_cases hp : offset = alloc.vec.Vec.len point.probability
        · rw [ite_eq_right (show ¬ (offset != alloc.vec.Vec.len point.probability) = true by simp [hp])]
          by_cases hm : offset = alloc.vec.Vec.len point.occupation
          · rw [ite_eq_right (show ¬ (offset != alloc.vec.Vec.len point.occupation) = true by simp [hm]), spec_ok]
            refine ⟨point, hmember, hnew, ?_, ?_, hrow.2.1, hrow.2.2⟩
            · have := congrArg UScalar.val hp
              simpa [alloc.vec.Vec.len, hrow.1] using this.symm
            · have := congrArg UScalar.val hm
              simpa [alloc.vec.Vec.len, hrow.1] using this.symm
          · rw [ite_eq_left (show (offset != alloc.vec.Vec.len point.occupation) = true by simp [hm])]
            simp [policy_certificate.rejected, EstablishedClaim]
        · rw [ite_eq_left (show (offset != alloc.vec.Vec.len point.probability) = true by simp [hp])]
          simp [policy_certificate.rejected, EstablishedClaim]

private theorem all_law_moments_collect_spec (model : policy_certificate.PolicyModel)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (lifts : Slice (alloc.vec.Vec num.Q))
    (claim : Nat → alloc.vec.Vec policy_certificate.PolicyActionMoments → Prop)
    (hindex : model.laws.val.length < Usize.max)
    (hrow : ∀ (law : Std.Usize), law.val < model.laws.val.length →
      law.val < lifts.val.length →
      policy_certificate.law_moments model gains law
        (alloc.vec.Vec.deref (lifts.val.getD law.val (alloc.vec.Vec.new _))) ⦃ result =>
          EstablishedClaim result (claim law.val) ⦄) :
    policy_certificate.all_law_moments model gains lifts ⦃ result =>
      EstablishedClaim result (fun rows => rows.val.length = model.laws.val.length ∧
        ∀ law, law < model.laws.val.length → claim law (momentRowAt rows law)) ⦄ := by
  unfold policy_certificate.all_law_moments
  by_cases hlength : Slice.len lifts = alloc.vec.Vec.len model.laws
  · simp only [hlength, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hlen : lifts.val.length = model.laws.val.length := by
      simpa [Slice.len, alloc.vec.Vec.len] using congrArg UScalar.val hlength
    unfold policy_certificate.all_law_moments_loop
    apply loop.spec_decr_nat
      (measure := fun st : alloc.vec.Vec (alloc.vec.Vec policy_certificate.PolicyActionMoments) × Std.Usize =>
        model.laws.val.length - st.2.val)
      (inv := fun st : alloc.vec.Vec (alloc.vec.Vec policy_certificate.PolicyActionMoments) × Std.Usize =>
        st.2.val ≤ model.laws.val.length ∧ st.1.val.length = st.2.val ∧
        ∀ law, law < st.2.val → claim law (momentRowAt st.1 law))
    · rintro ⟨rows, law⟩ ⟨hile, hcount, hprior⟩
      dsimp only at *
      unfold policy_certificate.all_law_moments_loop.body
      by_cases hlt : law < alloc.vec.Vec.len model.laws
      · rw [ite_eq_left hlt]
        have hl : law.val < model.laws.val.length := by simpa [alloc.vec.Vec.len] using hlt
        have hll : law.val < lifts.val.length := by omega
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec lifts law hll)]
        simp only [ok_bind]
        have hget : lifts.val[law.val]'hll = lifts.val.getD law.val (alloc.vec.Vec.new _) := by
          rw [List.getD_eq_getElem _ _ hll]
        rw [hget]
        apply WP.spec_bind (hrow law hl hll)
        intro row hchecked
        cases row with
        | Rejected reason => simp [policy_certificate.rejected, EstablishedClaim]
        | Refuted kind loc violation => simp [policy_certificate.refuted, EstablishedClaim]
        | Established row =>
          apply WP.spec_bind (alloc.vec.Vec.push_spec rows row (by omega))
          intro next hn
          apply WP.spec_bind (Usize.add_spec (x := law) (y := 1#usize) (by simp; omega))
          intro nextLaw hnext
          have hnv : nextLaw.val = law.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, by simp [hn, hcount, hnv], ?_⟩, by omega⟩
          intro k hk
          unfold momentRowAt
          rw [hn]
          by_cases hbefore : k < law.val
          · rw [List.getD_append _ _ _ _ (by omega)]
            exact hprior k hbefore
          · have heq : k = law.val := by omega
            subst k
            rw [List.getD_append_right _ _ _ _ (by omega), hcount]
            simpa [EstablishedClaim] using hchecked
      · rw [ite_eq_right hlt, spec_ok]
        have heq : law.val = model.laws.val.length := by
          have hnot : ¬ law.val < model.laws.val.length := by simpa [alloc.vec.Vec.len] using hlt
          omega
        exact ⟨by omega, by simpa [heq] using hprior⟩
    · simp
  · simp [hlength, policy_certificate.rejected, EstablishedClaim]

def liftAt (lifts : Slice (alloc.vec.Vec num.Q)) (law : Nat) : Slice num.Q :=
  alloc.vec.Vec.deref (lifts.val.getD law (alloc.vec.Vec.new _))

def PointActionMoment (model : policy_certificate.PolicyModel) (point : policy_domain.PolicyLawPoint)
    (action : Nat) (moment : policy_certificate.PolicyActionMoments) (R : Nat) : Prop :=
  ∃ probability occupation : alloc.vec.Vec num.Q,
    PointActionEvidence point (actionOffset model action) (actionAt model action).outcomes.val.length
      probability occupation ∧
    ActionMomentFacts model action (alloc.vec.Vec.deref probability) (alloc.vec.Vec.deref occupation) moment R

structure LawMomentRow (model : policy_certificate.PolicyModel) (law : Nat) (lift : Slice num.Q)
    (row : alloc.vec.Vec policy_certificate.PolicyActionMoments) (R : Nat) : Prop where
  length : row.val.length = model.actions.val.length
  distinct : LawDistinct model law
  source : ∃ (D : Nat) (point : policy_domain.PolicyLawPoint),
    MemberEvidence (lawAt model law).domain lift D point ∧
    point.probability.val.length = actionOffset model model.actions.val.length ∧
    point.occupation.val.length = actionOffset model model.actions.val.length ∧
    ∀ action, action < model.actions.val.length → PointActionMoment model point action (momentAt row action) R

theorem LawMomentRow.action_facts {model : policy_certificate.PolicyModel} {law R : Nat}
    {lift : Slice num.Q} {row : alloc.vec.Vec policy_certificate.PolicyActionMoments}
    (h : LawMomentRow model law lift row R) (action : Nat) (ha : action < model.actions.val.length) :
    ∃ probability occupation : Slice num.Q,
      ActionMomentFacts model action probability occupation (momentAt row action) R := by
  obtain ⟨D, point, _, _, _, hactions⟩ := h.source
  obtain ⟨p, m, _, hf⟩ := hactions action ha
  exact ⟨alloc.vec.Vec.deref p, alloc.vec.Vec.deref m, hf⟩

theorem LawMomentRow.action_wf {model : policy_certificate.PolicyModel} {law R : Nat}
    {lift : Slice num.Q} {row : alloc.vec.Vec policy_certificate.PolicyActionMoments}
    (h : LawMomentRow model law lift row R) (action : Nat) (ha : action < model.actions.val.length) :
    MomentWF (momentAt row action) model.states.val.length R := by
  obtain ⟨_, _, hf⟩ := h.action_facts action ha
  exact hf.wf

noncomputable def LawMomentRow.sourceBound {model : policy_certificate.PolicyModel} {law R : Nat}
    {lift : Slice num.Q} {row : alloc.vec.Vec policy_certificate.PolicyActionMoments}
    (h : LawMomentRow model law lift row R) : Nat := Classical.choose h.source

noncomputable def LawMomentRow.sourcePoint {model : policy_certificate.PolicyModel} {law R : Nat}
    {lift : Slice num.Q} {row : alloc.vec.Vec policy_certificate.PolicyActionMoments}
    (h : LawMomentRow model law lift row R) : policy_domain.PolicyLawPoint :=
  Classical.choose (Classical.choose_spec h.source)

theorem LawMomentRow.source_point_spec {model : policy_certificate.PolicyModel} {law R : Nat}
    {lift : Slice num.Q} {row : alloc.vec.Vec policy_certificate.PolicyActionMoments}
    (h : LawMomentRow model law lift row R) :
    MemberEvidence (lawAt model law).domain lift h.sourceBound h.sourcePoint ∧
      h.sourcePoint.probability.val.length = actionOffset model model.actions.val.length ∧
      h.sourcePoint.occupation.val.length = actionOffset model model.actions.val.length ∧
      ∀ action, action < model.actions.val.length → PointActionMoment model h.sourcePoint action (momentAt row action) R :=
  Classical.choose_spec (Classical.choose_spec h.source)

private theorem row_action_exists {model : policy_certificate.PolicyModel} {law R : Nat}
    {lift : Slice num.Q} {row : alloc.vec.Vec policy_certificate.PolicyActionMoments}
    (h : LawMomentRow model law lift row R) (a : Fin model.actions.val.length) :
    ∃ probability occupation : alloc.vec.Vec num.Q,
      PointActionEvidence h.sourcePoint (actionOffset model a.val) (actionAt model a.val).outcomes.val.length
        probability occupation ∧
      ActionMomentFacts model a.val (alloc.vec.Vec.deref probability) (alloc.vec.Vec.deref occupation) (momentAt row a.val) R :=
  h.source_point_spec.2.2.2 a.val a.isLt

noncomputable def LawMomentRow.probabilityRow {model : policy_certificate.PolicyModel} {law R : Nat}
    {lift : Slice num.Q} {row : alloc.vec.Vec policy_certificate.PolicyActionMoments}
    (h : LawMomentRow model law lift row R) (a : Fin model.actions.val.length) : Slice num.Q :=
  alloc.vec.Vec.deref (Classical.choose (row_action_exists h a))

noncomputable def LawMomentRow.occupationRow {model : policy_certificate.PolicyModel} {law R : Nat}
    {lift : Slice num.Q} {row : alloc.vec.Vec policy_certificate.PolicyActionMoments}
    (h : LawMomentRow model law lift row R) (a : Fin model.actions.val.length) : Slice num.Q :=
  alloc.vec.Vec.deref (Classical.choose (Classical.choose_spec (row_action_exists h a)))

/-- Every action uses the same chosen source-region member, and both moment projections
are copied from it before the economic expectation theorem is applied. -/
theorem LawMomentRow.native_action_facts {model : policy_certificate.PolicyModel} {law R : Nat}
    {lift : Slice num.Q} {row : alloc.vec.Vec policy_certificate.PolicyActionMoments}
    (h : LawMomentRow model law lift row R) (a : Fin model.actions.val.length) :
    ActionMomentFacts model a.val (h.probabilityRow a) (h.occupationRow a) (momentAt row a.val) R :=
  (Classical.choose_spec (Classical.choose_spec (row_action_exists h a))).2

structure AllMoments (model : policy_certificate.PolicyModel) (lifts : Slice (alloc.vec.Vec num.Q))
    (rows : alloc.vec.Vec (alloc.vec.Vec policy_certificate.PolicyActionMoments)) (R : Nat) : Prop where
  length : rows.val.length = model.laws.val.length
  laws : ∀ law, law < model.laws.val.length →
    LawMomentRow model law (liftAt lifts law) (momentRowAt rows law) R

/-- Representation and storage limits of the source arrays. These fields assume neither
region feasibility, valid probability/occupation, positive duration, nor an economic bound. -/
structure MomentSourceDomain (model : policy_certificate.PolicyModel)
    (lifts : Slice (alloc.vec.Vec num.Q)) (M R : Nat) : Prop where
  action_index : model.actions.val.length < Usize.max
  law_index : model.laws.val.length < Usize.max
  state_index : model.states.val.length < Usize.max
  outcome_index : actionOffset model model.actions.val.length < Usize.max
  regions : ∀ law, law < model.laws.val.length → ∃ D,
    DomainResources (lawAt model law).domain D ∧ SliceWF (liftAt lifts law) D ∧
    projectionStorage (lawAt model law).domain.probability D ≤ M ∧
    projectionStorage (lawAt model law).domain.occupation D ≤ M
  clock_fits : ∀ action, action < model.actions.val.length →
    ∀ outcome, outcome < (actionAt model action).outcomes.val.length →
      ClockFits (outcomeAt (actionAt model action) outcome).clock M
  moment_cap : ∀ action, action < model.actions.val.length →
    8 * (momentStorage (actionAt model action).outcomes.val.length M + 2 * M + 3) + 16 < Usize.max
  moment_storage : ∀ action, action < model.actions.val.length →
    momentStorage (actionAt model action).outcomes.val.length M ≤ R

theorem moment_domain_of_all_gains (model : policy_certificate.PolicyModel)
    (gains : alloc.vec.Vec (alloc.vec.Vec logarithm.LogInterval)) (action : Std.Usize)
    (point : policy_domain.PolicyLawPoint) (probability occupation : alloc.vec.Vec num.Q)
    (B C T N L M : Nat) (ha : action.val < model.actions.val.length)
    (actionDomain : ActionDomain model action.val B C T N)
    (allGains : AllGains model gains L) (hbound : L ≤ M)
    (hshape : PointActionShape point (actionOffset model action.val) (actionAt model action.val).outcomes.val.length)
    (hcopy : PointActionEvidence point (actionOffset model action.val) (actionAt model action.val).outcomes.val.length
      probability occupation)
    (hpwf : SliceWF (alloc.vec.Vec.deref point.probability) M)
    (hmwf : SliceWF (alloc.vec.Vec.deref point.occupation) M)
    (hclock : ∀ outcome, outcome < (actionAt model action.val).outcomes.val.length →
      ClockFits (outcomeAt (actionAt model action.val) outcome).clock M)
    (hstate : model.states.val.length < Usize.max) :
    MomentDomain model gains action (alloc.vec.Vec.deref probability) (alloc.vec.Vec.deref occupation) M := by
  have hrow := (allGains.2 action.val ha).1
  refine ⟨ha, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    actionDomain.outcome_index, hstate⟩
  · simpa only [alloc.vec.Vec.deref, Slice.from_val, allGains.1] using ha
  · simpa [momentGainRow, gainRowAt, alloc.vec.Vec.deref] using hrow.1
  · simpa [alloc.vec.Vec.deref] using hcopy.probability_length
  · exact copied_coordinates_wf point.probability probability _ _ M hshape.1 hcopy.probability_length
      hcopy.probability_value hpwf
  · intro outcome ho
    simpa [momentGainRow, gainRowAt, alloc.vec.Vec.deref] using (hrow.2 outcome ho).interval_wf
  · intro outcome ho
    have h := le_trans (hrow.2 outcome ho).lower_size hbound
    simpa [momentGainRow, gainRowAt, alloc.vec.Vec.deref] using h
  · intro outcome ho
    have h := le_trans (hrow.2 outcome ho).upper_size hbound
    simpa [momentGainRow, gainRowAt, alloc.vec.Vec.deref] using h
  · simpa [alloc.vec.Vec.deref] using hcopy.occupation_length
  · exact copied_coordinates_wf point.occupation occupation _ _ M
      (by rw [← hshape.2]; exact hshape.1) hcopy.occupation_length hcopy.occupation_value hmwf
  · intro outcome ho
    simpa [momentOutcome, outcomeAt] using hclock outcome ho
  · intro outcome ho
    simpa [momentOutcome, outcomeAt] using actionDomain.next_index outcome ho

theorem point_action_moments_spec (model : policy_certificate.PolicyModel)
    (gains : alloc.vec.Vec (alloc.vec.Vec logarithm.LogInterval)) (law action offset : Std.Usize)
    (point : policy_domain.PolicyLawPoint) (B C T N L M R : Nat)
    (ha : action.val < model.actions.val.length) (hoffset : offset.val = actionOffset model action.val)
    (actionDomain : ActionDomain model action.val B C T N)
    (allGains : AllGains model gains L) (hbound : L ≤ M)
    (hpwf : SliceWF (alloc.vec.Vec.deref point.probability) M)
    (hmwf : SliceWF (alloc.vec.Vec.deref point.occupation) M)
    (hpindex : point.probability.val.length < Usize.max)
    (hclock : ∀ outcome, outcome < (actionAt model action.val).outcomes.val.length →
      ClockFits (outcomeAt (actionAt model action.val) outcome).clock M)
    (hstate : model.states.val.length < Usize.max)
    (hcap : 8 * (momentStorage (actionAt model action.val).outcomes.val.length M + 2 * M + 3) + 16 < Usize.max)
    (hstorage : momentStorage (actionAt model action.val).outcomes.val.length M ≤ R) :
    policy_certificate.point_action_moments model (alloc.vec.Vec.deref gains) law action point offset ⦃ result =>
      EstablishedClaim result (fun moment => PointActionMoment model point action.val moment R) ⦄ := by
  unfold policy_certificate.point_action_moments
  simp only [alloc.vec.Vec.index_slice_index]
  rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.actions action ha)]
  simp only [ok_bind]
  have hget : model.actions.val[action.val]'ha = actionAt model action.val := by simp [actionAt, ha]
  rw [hget]
  apply WP.spec_bind (point_action_spec point offset (alloc.vec.Vec.len (actionAt model action.val).outcomes) hpindex)
  intro copied hcopied
  cases copied with
  | None => simp [policy_certificate.rejected, EstablishedClaim]
  | Some pair =>
    rcases pair with ⟨probability, occupation⟩
    simp only [Aeneas.Std.uncurry]
    have hshape : PointActionShape point (actionOffset model action.val) (actionAt model action.val).outcomes.val.length := by
      simpa [hoffset, alloc.vec.Vec.len] using hcopied.1
    have hcopy : PointActionEvidence point (actionOffset model action.val) (actionAt model action.val).outcomes.val.length
        probability occupation := by simpa [hoffset, alloc.vec.Vec.len] using hcopied.2
    have hd := moment_domain_of_all_gains model gains action point probability occupation B C T N L M ha
      actionDomain allGains hbound hshape hcopy hpwf hmwf hclock hstate
    refine spec_mono (law_action_moments_spec model gains law action (alloc.vec.Vec.deref probability)
      (alloc.vec.Vec.deref occupation) M L hd allGains hcap) ?_
    intro result hresult
    cases result with
    | Rejected reason => trivial
    | Refuted kind loc violation => trivial
    | Established moment => exact ⟨probability, occupation, hcopy, hresult.enlarge hstorage⟩

theorem law_moments_spec (model : policy_certificate.PolicyModel)
    (gains : alloc.vec.Vec (alloc.vec.Vec logarithm.LogInterval))
    (lifts : Slice (alloc.vec.Vec num.Q)) (law : Std.Usize) (B C T N L M R : Nat)
    (hl : law.val < model.laws.val.length)
    (sources : MomentSourceDomain model lifts M R)
    (actions : ∀ action, action < model.actions.val.length → ActionDomain model action B C T N)
    (allGains : AllGains model gains L) (hbound : L ≤ M) :
    policy_certificate.law_moments model (alloc.vec.Vec.deref gains) law (liftAt lifts law.val) ⦃ result =>
      EstablishedClaim result (fun row => LawMomentRow model law.val (liftAt lifts law.val) row R) ⦄ := by
  obtain ⟨D, resources, liftwf, hpb, hmb⟩ := sources.regions law.val hl
  have hcollect := law_moments_collect_spec model (alloc.vec.Vec.deref gains) law (liftAt lifts law.val) D
    (fun point action moment => PointActionMoment model point action moment R) hl
    sources.action_index sources.law_index sources.outcome_index resources liftwf (by
      intro point hmember action offset ha hoffset
      have hp := hmember.2.2.2.2.1
      have hm := hmember.2.2.2.2.2
      have hpwf : SliceWF (alloc.vec.Vec.deref point.probability) M := by
        intro q hq
        have h := hp.2.2.2.1 q hq
        exact ⟨h.1, le_trans h.2 hpb⟩
      have hmwf : SliceWF (alloc.vec.Vec.deref point.occupation) M := by
        intro q hq
        have h := hm.2.2.2.1 q hq
        exact ⟨h.1, le_trans h.2 hmb⟩
      have hpindex : point.probability.val.length < Usize.max := by
        rw [hp.2.2.1]
        exact resources.probability.rows
      exact point_action_moments_spec model gains law action offset point B C T N L M R ha hoffset
        (actions action.val ha) allGains hbound hpwf hmwf hpindex (sources.clock_fits action.val ha)
        sources.state_index (sources.moment_cap action.val ha) (sources.moment_storage action.val ha))
  refine spec_mono hcollect ?_
  intro result hresult
  cases result with
  | Rejected reason => trivial
  | Refuted kind loc violation => trivial
  | Established row =>
    obtain ⟨point, hmember, hnew, hp, hm, hlength, hactions⟩ := hresult
    exact ⟨hlength, hnew, D, point, hmember, hp, hm, hactions⟩

theorem all_law_moments_spec (model : policy_certificate.PolicyModel)
    (gains : alloc.vec.Vec (alloc.vec.Vec logarithm.LogInterval))
    (lifts : Slice (alloc.vec.Vec num.Q)) (B C T N L M R : Nat)
    (sources : MomentSourceDomain model lifts M R)
    (actions : ∀ action, action < model.actions.val.length → ActionDomain model action B C T N)
    (allGains : AllGains model gains L) (hbound : L ≤ M) :
    policy_certificate.all_law_moments model (alloc.vec.Vec.deref gains) lifts ⦃ result =>
      EstablishedClaim result (fun rows => AllMoments model lifts rows R) ⦄ := by
  have hcollect := all_law_moments_collect_spec model (alloc.vec.Vec.deref gains) lifts
    (fun law row => LawMomentRow model law (liftAt lifts law) row R) sources.law_index (by
      intro law hl _
      exact law_moments_spec model gains lifts law B C T N L M R hl sources actions allGains hbound)
  refine spec_mono hcollect ?_
  intro result hresult
  cases result with
  | Rejected reason => trivial
  | Refuted kind loc violation => trivial
  | Established rows => exact ⟨hresult.1, hresult.2⟩

structure PolicyDerivationDomain (model : policy_certificate.PolicyModel)
    (lifts : Slice (alloc.vec.Vec num.Q)) (terms : Std.U64) (B C T N P L M R : Nat) : Prop where
  states : ModelStateDomain model C P
  moments : MomentSourceDomain model lifts M R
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

theorem policy_identity_domain (model : policy_certificate.PolicyModel)
    (lifts : Slice (alloc.vec.Vec num.Q)) (terms : Std.U64)
    (B C T N P L M R : Nat) (domain : PolicyDerivationDomain model lifts terms B C T N P L M R) :
    IdentityDomain model := by
  refine ⟨domain.moments.action_index, ?_⟩
  intro action haction
  obtain ⟨a, ha, heq⟩ := List.mem_iff_getElem.mp haction
  subst action
  have hget : model.actions.val[a]'ha = actionAt model a := by simp [actionAt, ha]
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

structure DerivedGainsFacts (model : policy_certificate.PolicyModel)
    (gains : alloc.vec.Vec (alloc.vec.Vec logarithm.LogInterval)) (L : Nat) : Prop where
  gains : AllGains model gains L
  states : ∀ state ∈ model.states.val, StateFacts state (stateAt model 0)
  identities : PolicyIdentities model
  action_distinct : ∀ action, action < model.actions.val.length →
    ∀ prior, prior < action → actionKey (actionAt model prior) ≠ actionKey (actionAt model action)
  outcomes : ∀ action, action < model.actions.val.length →
    ∀ outcome, outcome < (actionAt model action).outcomes.val.length → OutcomeEconomics model action outcome

structure DerivedPolicyFacts (model : policy_certificate.PolicyModel) (lifts : Slice (alloc.vec.Vec num.Q))
    (rows : alloc.vec.Vec (alloc.vec.Vec policy_certificate.PolicyActionMoments)) (R : Nat) : Prop where
  moments : AllMoments model lifts rows R
  states : ∀ state ∈ model.states.val, StateFacts state (stateAt model 0)
  identities : PolicyIdentities model
  action_distinct : ∀ action, action < model.actions.val.length →
    ∀ prior, prior < action → actionKey (actionAt model prior) ≠ actionKey (actionAt model action)
  outcomes : ∀ action, action < model.actions.val.length →
    ∀ outcome, outcome < (actionAt model action).outcomes.val.length → OutcomeEconomics model action outcome

/-- The public gain producer checks each state, identity, source posting, cash prefix and
successor before computing an enclosure of its actual economic logarithm. -/
theorem derive_policy_gains_spec (model : policy_certificate.PolicyModel)
    (lifts : Slice (alloc.vec.Vec num.Q)) (terms : Std.U64)
    (B C T N P L M R : Nat) (domain : PolicyDerivationDomain model lifts terms B C T N P L M R) :
    policy_certificate.derive_policy_gains model terms ⦃ result =>
      EstablishedClaim result (fun gains => DerivedGainsFacts model gains L) ⦄ := by
  unfold policy_certificate.derive_policy_gains
  apply WP.spec_bind (check_state_domains_spec model C P domain.states domain.states_nonempty
    domain.actions_nonempty domain.laws_nonempty domain.pools_nonempty
    domain.moments.state_index domain.pool_index domain.state_cap)
  intro stateValues hstates
  cases stateValues with
  | Rejected reason => simp [policy_certificate.rejected, EstablishedClaim]
  | Refuted kind loc violation => simp [policy_certificate.refuted, EstablishedClaim]
  | Established values =>
    obtain ⟨hvalues, hstatefacts⟩ := hstates
    apply WP.spec_bind (check_policy_identities_spec model
      (policy_identity_domain model lifts terms B C T N P L M R domain))
    intro identities hidentities
    cases identities with
    | Rejected reason => simp [policy_certificate.rejected, EstablishedClaim]
    | Refuted kind loc violation => simp [policy_certificate.refuted, EstablishedClaim]
    | Established checked =>
      refine spec_mono (all_action_gains_spec model (alloc.vec.Vec.deref values) terms
        B C T N (P * (2 * C + 1)) L domain.actions domain.action_resources
        domain.gain_storage domain.moments.action_index hvalues) ?_
      intro result hresult
      cases result with
      | Rejected reason => trivial
      | Refuted kind loc violation => trivial
      | Established gains =>
        refine ⟨hresult, hstatefacts, hidentities, ?_, ?_⟩
        · intro action ha
          exact (hresult.2 action ha).2
        · intro action ha outcome ho
          exact ((hresult.2 action ha).1.2 outcome ho).economics

/-- The actual public moment producer uses one checked whole-region member for every row.
Its p and occupation entries are copied together, then its probability, clock and expected
gain conditions are checked by the exact accumulator. -/
theorem derive_policy_moments_spec (model : policy_certificate.PolicyModel)
    (lifts : Slice (alloc.vec.Vec num.Q)) (terms : Std.U64)
    (B C T N P L M R : Nat) (domain : PolicyDerivationDomain model lifts terms B C T N P L M R) :
    policy_certificate.derive_policy_moments model lifts terms ⦃ result =>
      EstablishedClaim result (fun rows => DerivedPolicyFacts model lifts rows R) ⦄ := by
  unfold policy_certificate.derive_policy_moments
  apply WP.spec_bind (derive_policy_gains_spec model lifts terms B C T N P L M R domain)
  intro result hresult
  cases result with
  | Rejected reason => simp [policy_certificate.rejected, EstablishedClaim]
  | Refuted kind loc violation => simp [policy_certificate.refuted, EstablishedClaim]
  | Established gains =>
    refine spec_mono (all_law_moments_spec model gains lifts B C T N L M R domain.moments
      domain.actions hresult.gains domain.gain_bound) ?_
    intro result hrows
    cases result with
    | Rejected reason => trivial
    | Refuted kind loc violation => trivial
    | Established rows => exact ⟨hrows, hresult.states, hresult.identities, hresult.action_distinct, hresult.outcomes⟩

end SemArb.Realization.PolicyCertificate
