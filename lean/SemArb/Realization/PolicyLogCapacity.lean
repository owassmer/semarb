import SemArb.Realization.PolicyInvariant

/-! Implication storage follows the finite proof syntax, including condition guards.
These capacities do not bound source wealth, balances, map keys, or event counts. -/

set_option autoImplicit false

namespace SemArb.Realization.PolicyLogBound

open Aeneas Aeneas.Std exact
open SemArb.Realization.PolicyInvariant

def WitnessProofCapacity (stateCount premiseCount B C : Nat) :
    policy_log_bound.LogBoundWitness → Prop
  | .Monotone _ proof => ImplicationCapacity stateCount premiseCount B C proof
  | .Tangent _ proof _ => ImplicationCapacity stateCount premiseCount B C proof
  | .Secant _ lower _ upper =>
      ImplicationCapacity stateCount premiseCount B C lower ∧
      ImplicationCapacity stateCount premiseCount B C upper

def ComparisonProofCapacity (stateCount premiseCount B C : Nat)
    (witness : policy_log_bound.LogComparisonWitness) : Prop :=
  ImplicationCapacity stateCount premiseCount B C witness.floor_proof ∧
  ImplicationCapacity stateCount premiseCount B C witness.comparison_proof

def RatioProofCapacity (stateCount premiseCount B C : Nat)
    (witness : policy_log_bound.LogRatioWitness) : Prop :=
  ImplicationCapacity stateCount premiseCount B C witness.floor_proof ∧
  ImplicationCapacity stateCount premiseCount B C witness.ratio_floor_proof ∧
  ImplicationCapacity stateCount premiseCount B C witness.product_lower_proof ∧
  ImplicationCapacity stateCount premiseCount B C witness.product_upper_proof

def CertificateCapacity (stateCount premiseCount B C : Nat) :
    policy_log_bound.ResidualCertificate → Prop
  | .Implication proof => ImplicationCapacity stateCount premiseCount B C proof
  | .LogBounds logarithms proof =>
      (∀ witness ∈ logarithms.val, WitnessProofCapacity stateCount premiseCount B C witness) ∧
      ImplicationCapacity stateCount premiseCount B C proof
  | .LogComparisons comparisons logarithms proof =>
      (∀ witness ∈ comparisons.val, ComparisonProofCapacity stateCount premiseCount B C witness) ∧
      (∀ witness ∈ logarithms.val, WitnessProofCapacity stateCount premiseCount B C witness) ∧
      ImplicationCapacity stateCount premiseCount B C proof
  | .LogRatios ratios comparisons logarithms proof =>
      (∀ witness ∈ ratios.val, RatioProofCapacity stateCount premiseCount B C witness) ∧
      (∀ witness ∈ comparisons.val, ComparisonProofCapacity stateCount premiseCount B C witness) ∧
      (∀ witness ∈ logarithms.val, WitnessProofCapacity stateCount premiseCount B C witness) ∧
      ImplicationCapacity stateCount premiseCount B C proof

end SemArb.Realization.PolicyLogBound
