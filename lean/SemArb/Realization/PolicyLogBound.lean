import SemArb.Realization.PolicyLogBoundBase
import SemArb.Realization.PolicyLogReduction

/-! Source-supported logarithmic lower bounds preserve the original full residual.
Every positive argument floor and the resulting scalar inequality are checked against
unchanged source premises. Proof subdivisions never narrow the financial domain. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyLogBound

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyInvariant
open SemArb.Realization.PolicyResidual SemArb.Realization.PolicySourceBellman
open SemArb.Realization.PolicyResidualImplication
open SemArb.Realization.PolicyState SemArb.Realization.PolicyStateCost
open SemArb.Realization.PolicyLogComparison

attribute [local instance] Classical.propDecidable

def CertificateResources (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (witness : policy_log_bound.ResidualCertificate) (terms : Std.U64)
    (B C L N F R : Nat) : Prop :=
  match witness with
  | .Implication proof =>
      SupportResources state premises bounds B C ∧
      ResidualResources state target premises terms B C L ∧ ImplicationProofResources B proof
  | .LogBounds logarithms scalar =>
      LogSourceResources state target premises bounds (alloc.vec.Vec.deref logarithms)
        terms B C N F R ∧ ImplicationProofResources B scalar
  | .LogComparisons comparisons logarithms scalar =>
      ComparisonSourceResources state target premises bounds (alloc.vec.Vec.deref comparisons)
        (alloc.vec.Vec.deref logarithms) terms B C L N F R ∧ ImplicationProofResources B scalar

/-- All executable certificate forms establish the same complete original residual.
Comparisons consume exact original coefficient mass; remaining logarithms retain their
source floors and the complete scalar inequality. All capacities come from source syntax. -/
theorem check_residual_certificate_spec (state : Slice Std.Usize)
    (target : policy_residual.PolicyResidual) (premises : Slice policy_invariant.StateConstraint)
    (bounds : Slice Bound) (witness : policy_log_bound.ResidualCertificate) (terms : Std.U64)
    (B C L N F R : Nat)
    (resources : CertificateResources state target premises bounds witness terms B C L N F R) :
    policy_log_bound.check_residual_certificate state target premises bounds witness terms
      ⦃ result => PolicyResidualImplication.ResidualResult state target premises bounds result ⦄ := by
  cases witness with
  | Implication proof =>
    obtain ⟨support, residual, hproof⟩ := resources
    simpa only [policy_log_bound.check_residual_certificate] using
      check_residual_implication_spec state target premises bounds proof terms B C L residual
        support.premises_wf support.premises_cost support.bounds_representation hproof support.state_length
        support.premise_length support.bounds_length support.coefficient_capacity
        support.remainder_capacity support.arithmetic
  | LogBounds logarithms proof =>
    obtain ⟨source, hproof⟩ := resources
    simpa only [policy_log_bound.check_residual_certificate] using
      check_log_bound_residual_spec state target premises bounds (alloc.vec.Vec.deref logarithms)
        proof terms B C N F R source hproof
  | LogComparisons comparisons logarithms proof =>
    obtain ⟨source, hproof⟩ := resources
    unfold policy_log_bound.check_residual_certificate
    apply WP.spec_bind (log_comparison_residual_spec state target premises bounds
      (alloc.vec.Vec.deref comparisons) (alloc.vec.Vec.deref logarithms) terms B C L N F R source)
    intro reduced hreduced
    cases reduced with
    | Rejected reason => simp [PolicyResidualImplication.ResidualResult]
    | Refuted kind location violation => simp [PolicyResidualImplication.ResidualResult]
    | Established reduced =>
      obtain ⟨remaining, hlower⟩ := hreduced
      refine spec_mono (check_log_bound_residual_spec state reduced premises bounds
        (alloc.vec.Vec.deref logarithms) proof terms B C L F R remaining hproof) ?_
      intro result hresult
      cases result with
      | Rejected reason => trivial
      | Refuted kind location violation => trivial
      | Established checked =>
        intro env hbox hpremises
        exact le_trans (hresult env hbox hpremises) (hlower env ⟨hbox, hpremises⟩)

end SemArb.Realization.PolicyLogBound
