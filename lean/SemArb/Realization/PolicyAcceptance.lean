import SemArb.Realization.PolicyBellman
import SemArb.Realization.PolicyInformation
import SemArb.Realization.PolicyDomain

set_option autoImplicit false

namespace SemArb.Realization.PolicyCertificate
open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.PolicyDomain

/-- Public witness representation and capacity requirements. They do not include any
probability, fundedness, Bellman inequality, rate ordering or claimed gap. -/
structure WitnessDomain (model : policy_certificate.PolicyModel)
    (witness : policy_certificate.PolicyWitness) (B : Nat) : Prop where
  occupancy_length : witness.occupancy.val.length = model.laws.val.length
  bias_length : witness.lower_bias.val.length = model.laws.val.length
  upper_length : witness.upper_bias.val.length = model.states.val.length
  upper_wf : SliceWF (alloc.vec.Vec.deref witness.upper_bias) B
  upper_rate_wf : QWF witness.upper_rate
  upper_rate_size : qLimbs witness.upper_rate ≤ B
  maximum_gap_wf : QWF witness.maximum_gap
  maximum_gap_size : qLimbs witness.maximum_gap ≤ B
  upper_law_index : witness.upper_law.val < model.laws.val.length

/-- Candidate arrays are canonical rationals with the declared finite model's shape.
All economic and certificate inequalities remain conclusions of executable checks. -/
structure WitnessRepresentation (model : policy_certificate.PolicyModel)
    (witness : policy_certificate.PolicyWitness) (B : Nat) : Prop extends WitnessDomain model witness B where
  policy_length : witness.action_probability.val.length = model.actions.val.length
  policy_wf : SliceWF (alloc.vec.Vec.deref witness.action_probability) B
  occupancy_rows : ∀ row ∈ witness.occupancy.val,
    row.val.length = model.actions.val.length ∧ SliceWF (alloc.vec.Vec.deref row) B
  bias_rows : ∀ row ∈ witness.lower_bias.val,
    row.val.length = model.states.val.length ∧ SliceWF (alloc.vec.Vec.deref row) B
  lower_rate_wf : QWF witness.lower_rate
  lower_rate_size : qLimbs witness.lower_rate ≤ B
  actions_index : model.actions.val.length < Usize.max
  states_index : model.states.val.length < Usize.max
  laws_index : model.laws.val.length < Usize.max

def upperMoments (moments : alloc.vec.Vec (alloc.vec.Vec policy_certificate.PolicyActionMoments))
    (witness : policy_certificate.PolicyWitness) : Slice policy_certificate.PolicyActionMoments :=
  alloc.vec.Vec.deref (moments.val.getD witness.upper_law.val (alloc.vec.Vec.new _))

def NumericalPolicy {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : alloc.vec.Vec (alloc.vec.Vec policy_certificate.PolicyActionMoments)} {B : Nat}
    (h : FamilyDomain model witness (alloc.vec.Vec.deref moments) B) : Prop :=
  InformationPolicy model (alloc.vec.Vec.deref witness.action_probability) ∧
  FamilyCertificate h ∧ UpperInequalities model witness (upperMoments moments witness) ∧
  0 ≤ absQ witness.maximum_gap ∧
  0 ≤ absQ witness.upper_rate - absQ witness.lower_rate ∧
  absQ witness.upper_rate - absQ witness.lower_rate ≤ absQ witness.maximum_gap

def CheckedPolicyFacts {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : alloc.vec.Vec (alloc.vec.Vec policy_certificate.PolicyActionMoments)} {B : Nat}
    (h : FamilyDomain model witness (alloc.vec.Vec.deref moments) B)
    (checked : policy_certificate.CheckedPolicy) : Prop :=
  NumericalPolicy h ∧ checked.lower_rate = witness.lower_rate ∧
  checked.upper_rate = witness.upper_rate ∧ checked.action_probability = witness.action_probability ∧
  FamilyGainFacts h model.laws.val.length checked.stationary_gain_lower checked.stationary_gain_upper

/-- A failed region dual is evidence about that submitted certificate. It need not refute
an economic bound that another dual could establish. The actual failure is preserved. -/
def LowerGateFailure (model : policy_certificate.PolicyModel)
    (gains : alloc.vec.Vec (alloc.vec.Vec logarithm.LogInterval))
    (witness : policy_certificate.PolicyWitness)
    (verdict : certificate.Verdict policy_certificate.CheckedPolicy) : Prop :=
  match verdict with
  | .Established _ => False
  | .Refuted kind loc violation =>
    policy_domain.check_lower_regions model (alloc.vec.Vec.deref gains) witness =
      ok (.Refuted kind loc violation)
  | .Rejected reason =>
    policy_domain.check_lower_regions model (alloc.vec.Vec.deref gains) witness = ok (.Rejected reason)

def PolicyVerdictFacts {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
    {moments : alloc.vec.Vec (alloc.vec.Vec policy_certificate.PolicyActionMoments)} {B : Nat}
    (gains : alloc.vec.Vec (alloc.vec.Vec logarithm.LogInterval))
    (h : FamilyDomain model witness (alloc.vec.Vec.deref moments) B)
    (verdict : certificate.Verdict policy_certificate.CheckedPolicy) : Prop :=
  match verdict with
  | .Established checked =>
    CheckedPolicyFacts h checked ∧ AllLowerBounds model (alloc.vec.Vec.deref gains) witness
  | .Refuted _ _ _ | .Rejected _ =>
    (¬ NumericalPolicy h) ∨ LowerGateFailure model gains witness verdict

private theorem policy_vector_clone (values : alloc.vec.Vec num.Q) :
    alloc.vec.CloneVec.clone num.Q.Insts.CoreCloneClone values = ok values := by
  have hs : Slice.clone num.Q.Insts.CoreCloneClone.clone values.slice = ok values.slice := by
    exact eq_ok_of_spec_eq (spec_mono (Slice.clone_spec (fun q _ => q_clone_eq q)) (fun _ heq => heq.symm))
  unfold alloc.vec.CloneVec.clone
  rw [hs]
  simp

/-- Continuation lemma for the actual public function after its source-data evaluators have
returned. Source composition supplies these equalities from the evaluator refinements;
they are not correctness assumptions about rewards, probabilities or inequalities. -/
theorem check_policy_certificate_after_moments
    (model : policy_certificate.PolicyModel) (witness : policy_certificate.PolicyWitness)
    (terms : Std.U64) (gains : alloc.vec.Vec (alloc.vec.Vec logarithm.LogInterval))
    (moments : alloc.vec.Vec (alloc.vec.Vec policy_certificate.PolicyActionMoments))
    (B D E : Nat) (h : FamilyDomain model witness (alloc.vec.Vec.deref moments) B)
    (hw : WitnessDomain model witness B)
    (hderived : policy_certificate.derive_policy_gains model terms = ok (.Established gains))
    (hevaluated : policy_certificate.all_law_moments model (alloc.vec.Vec.deref gains)
      (alloc.vec.Vec.deref witness.law_lifts) = ok (.Established moments))
    (hregions : LowerResources model (alloc.vec.Vec.deref gains) witness D E)
    (hcap : 2 * (model.actions.val.length * (actionLimbCap model.states.val.length B + 1) +
      actionLimbCap model.states.val.length B + 4) + 4 < Usize.max) :
    policy_certificate.check_policy_certificate model witness terms ⦃ verdict =>
      PolicyVerdictFacts gains h verdict ⦄ := by
  have hbase := h.per_law witness.upper_law hw.upper_law_index
  have hinfo : InformationDomain model (alloc.vec.Vec.deref witness.action_probability) B :=
    ⟨by simpa [alloc.vec.Vec.deref] using hbase.policy_length, hbase.policy_wf,
      hbase.action_states, hbase.actions_index, hbase.states_index⟩
  have hinfoCap : 2 * (model.actions.val.length * (B + 1) + 2 * B + 2) + 4 < Usize.max := by
    have hsmall : B + 1 ≤ actionLimbCap model.states.val.length B + 1 := by unfold actionLimbCap; omega
    have hm := Nat.mul_le_mul_left model.actions.val.length hsmall
    unfold actionLimbCap at hcap hm
    omega
  have hupperCap : 2 * (model.states.val.length * (2 * B + 1) + 4 * B + 2) + 4 < Usize.max := by
    unfold actionLimbCap at hcap
    omega
  have him : witness.upper_law.val < moments.val.length := by
    have hm : moments.val.length = model.laws.val.length := by
      simpa [alloc.vec.Vec.deref] using h.moments_length
    rw [hm]
    exact hw.upper_law_index
  have hrow : (moments.val.getD witness.upper_law.val (alloc.vec.Vec.new _)) =
      moments.val[witness.upper_law.val]'him := List.getD_eq_getElem _ _ him
  unfold policy_certificate.check_policy_certificate
  rw [hderived]
  simp only [ok_bind]
  rw [hevaluated]
  simp only [ok_bind]
  have hocclen : alloc.vec.Vec.len witness.occupancy = alloc.vec.Vec.len model.laws :=
    UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using hw.occupancy_length)
  have hlowerlen : alloc.vec.Vec.len witness.lower_bias = alloc.vec.Vec.len model.laws :=
    UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using hw.bias_length)
  have hupperlen : alloc.vec.Vec.len witness.upper_bias = alloc.vec.Vec.len model.states :=
    UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using hw.upper_length)
  have hupperindex : ¬ witness.upper_law >= alloc.vec.Vec.len model.laws := by
    simpa [alloc.vec.Vec.len] using Nat.not_le_of_lt hw.upper_law_index
  simp only [hocclen, hlowerlen, hupperlen, bne_self_eq_false, Bool.false_eq_true,
    hupperindex, ↓reduceIte]
  apply WP.spec_bind (q_is_negative_spec witness.maximum_gap hw.maximum_gap_wf)
  intro negative hnegative
  by_cases hneg : negative = true
  · rw [ite_eq_left hneg]
    simp only [policy_certificate.rejected, spec_ok, PolicyVerdictFacts]
    left
    intro hvalid
    have hn := hnegative.mp hneg
    exact (not_lt_of_ge hvalid.2.2.2.1) hn
  · rw [ite_eq_right hneg]
    have hmaximum : 0 ≤ absQ witness.maximum_gap :=
      le_of_not_gt (fun hn => hneg (hnegative.mpr hn))
    apply WP.spec_bind (check_information_policy_spec model
      (alloc.vec.Vec.deref witness.action_probability) B hinfo hinfoCap)
    intro information hinformation
    cases information with
    | Refuted kind loc violation =>
      simp only [policy_certificate.refuted, spec_ok, PolicyVerdictFacts]
      left
      exact fun hvalid => hinformation hvalid.1
    | Rejected reason =>
      simp only [policy_certificate.rejected, spec_ok, PolicyVerdictFacts]
      left
      exact fun hvalid => hinformation hvalid.1
    | Established checkedInformation =>
      obtain ⟨lowerVerdict, hlower, hlowerFacts⟩ := spec_value _ _
        (check_lower_regions_spec model (alloc.vec.Vec.deref gains) witness D E hregions)
      rw [hlower]
      simp only [ok_bind]
      cases lowerVerdict with
      | Refuted kind loc violation =>
        simp only [policy_certificate.refuted, spec_ok, PolicyVerdictFacts]
        exact Or.inr hlower
      | Rejected reason =>
        simp only [policy_certificate.rejected, spec_ok, PolicyVerdictFacts]
        exact Or.inr hlower
      | Established checkedRegions =>
        apply WP.spec_bind (check_all_policy_laws_spec model witness (alloc.vec.Vec.deref moments) B h hcap)
        intro gains hgains
        cases gains with
        | Refuted kind loc violation =>
          simp only [policy_certificate.refuted, spec_ok, PolicyVerdictFacts]
          left
          exact fun hvalid => hgains hvalid.2.1
        | Rejected reason =>
          simp only [policy_certificate.rejected, spec_ok, PolicyVerdictFacts]
          left
          exact fun hvalid => hgains hvalid.2.1
        | Established checkedGains =>
          dsimp only
          simp only [alloc.vec.Vec.index_slice_index]
          rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec moments witness.upper_law
            (by simpa [alloc.vec.Vec.length] using him))]
          simp only [ok_bind]
          apply WP.spec_bind (check_policy_upper_spec model witness
            (alloc.vec.Vec.deref (moments.val[witness.upper_law.val]'him)) B
            (by simpa [alloc.vec.Vec.deref] using hbase.moments_length)
            hbase.action_states (by simpa [alloc.vec.Vec.deref] using hbase.moments_wf)
            hw.upper_wf hw.upper_length
            hw.upper_rate_wf hw.upper_rate_size hbase.actions_index hbase.states_index hupperCap)
          intro upper hupper
          cases upper with
          | Refuted kind loc violation =>
            simp only [policy_certificate.refuted, spec_ok, PolicyVerdictFacts]
            left
            intro hvalid
            apply hupper
            simpa only [upperMoments, hrow] using hvalid.2.2.1
          | Rejected reason =>
            simp only [policy_certificate.rejected, spec_ok, PolicyVerdictFacts]
            left
            intro hvalid
            apply hupper
            simpa only [upperMoments, hrow] using hvalid.2.2.1
          | Established checkedUpper =>
            apply WP.spec_bind (q_sub_spec witness.upper_rate witness.lower_rate hw.upper_rate_wf
              hbase.rate_wf (by have := hw.upper_rate_size; have := hbase.rate_size; unfold actionLimbCap at hcap; omega))
            intro gap ⟨hgap, hgapwf, hgapsize⟩
            apply WP.spec_bind (q_is_negative_spec gap hgapwf)
            intro gapNegative hgapNegative
            by_cases hgapNeg : gapNegative = true
            · rw [ite_eq_left hgapNeg]
              simp only [policy_certificate.rejected, spec_ok, PolicyVerdictFacts]
              left
              intro hvalid
              have hn := hgapNegative.mp hgapNeg
              rw [hgap] at hn
              exact (not_lt_of_ge hvalid.2.2.2.2.1) hn
            · rw [ite_eq_right hgapNeg]
              have hgapNonneg : 0 ≤ absQ witness.upper_rate - absQ witness.lower_rate := by
                rw [← hgap]
                exact le_of_not_gt (fun hn => hgapNeg (hgapNegative.mpr hn))
              apply WP.spec_bind (q_sub_spec gap witness.maximum_gap hgapwf hw.maximum_gap_wf
                (by have := hw.upper_rate_size; have := hbase.rate_size; have := hw.maximum_gap_size;
                    unfold actionLimbCap at hcap; omega))
              intro excessGap ⟨hover, hoverwf, _⟩
              apply WP.spec_bind (q_is_positive_spec excessGap hoverwf)
              intro overPositive hoverPositive
              by_cases hoverPos : overPositive = true
              · rw [ite_eq_left hoverPos]
                simp only [policy_certificate.refuted, spec_ok, PolicyVerdictFacts]
                left
                intro hvalid
                have hb := hoverPositive.mp hoverPos
                rw [hover, hgap] at hb
                have hg := hvalid.2.2.2.2.2
                linarith
              · rw [ite_eq_right hoverPos]
                rw [q_clone_eq, q_clone_eq]
                simp only [ok_bind]
                rw [policy_vector_clone]
                simp only [ok_bind, spec_ok]
                refine ⟨⟨?_, rfl, rfl, rfl, hgains.2⟩, hlowerFacts⟩
                refine ⟨hinformation, hgains.1, ?_, hmaximum, hgapNonneg, ?_⟩
                · simpa only [upperMoments, hrow, UnitVerdict] using hupper
                · have hb : ¬ 0 < absQ excessGap := fun hb => hoverPos (hoverPositive.mpr hb)
                  rw [hover, hgap] at hb
                  linarith

end SemArb.Realization.PolicyCertificate
