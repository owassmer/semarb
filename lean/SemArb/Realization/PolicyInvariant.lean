import SemArb.Realization.PolicyInvariantBase
import SemArb.Realization.PolicyNormalization

/-! Verification of every original joint-source implication, with exact affine
normalization inside each source-supported proof region. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyInvariant

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.LinearKernel SemArb.Realization.GrowthLinear SemArb.Realization.Sparse
open scoped BigOperators

def ImplicationProofResources (B : Nat) : policy_invariant.ImplicationProof → Prop
  | .Region multipliers => SliceWF (alloc.vec.Vec.deref multipliers) B
  | .Split _ point lower upper => QWF point ∧ qLimbs point ≤ B ∧
      ImplicationProofResources B lower ∧ ImplicationProofResources B upper
  | .Bounds _ interval lower upper child => PolicyInterval.IntervalRepresentation interval B ∧
      ImplicationProofResources B lower ∧ ImplicationProofResources B upper ∧
      ImplicationProofResources B child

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
    (hcap : 2 * (B + premises.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max)
    (hecap : PolicyNormalization.normalizationStorage (residualCost state.val.length premises.val.length B C) < Usize.max) :
    policy_invariant.check_implication state target premises bounds proof ⦃ result =>
      ImplicationResult state target premises bounds result ⦄ := by
  induction proof generalizing target bounds with
  | Region multipliers =>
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
        apply WP.spec_bind (ihlower target (alloc.vec.Vec.deref left) ht htcost hlres.2 hlproof
          (by simpa [alloc.vec.Vec.deref, hlres.1] using hblen))
        intro leftVerdict hleftVerdict
        cases leftVerdict with
        | Refuted kind witness violation => simp [ImplicationResult]
        | Rejected reason => simp [ImplicationResult]
        | Established established =>
          refine spec_mono (ihupper target (alloc.vec.Vec.deref right) ht htcost hrres.2 huproof
            (by simpa [alloc.vec.Vec.deref, hrres.1] using hblen)) ?_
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
        apply WP.spec_bind (ihlower lowerTarget bounds hlr (le_trans hlowerTarget.2.2.1 hC)
          hb hlproof hblen)
        intro lowerVerdict hlowerVerdict
        cases lowerVerdict with
        | Refuted kind witness violation => simp [ImplicationResult]
        | Rejected reason => simp [ImplicationResult]
        | Established established =>
          apply WP.spec_bind (ihupper upperTarget bounds hur (le_trans hupperTarget.2.2.1 hC)
            hb huproof hblen)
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
              refine spec_mono (ihchild target (alloc.vec.Vec.deref next) ht htcost hintersection.2.1 hcproof
                (by simpa [alloc.vec.Vec.deref, hintersection.1] using hblen)) ?_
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

end SemArb.Realization.PolicyInvariant
