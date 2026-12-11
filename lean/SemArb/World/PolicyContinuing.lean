import SemArb.World.PolicyMomentDual
import Mathlib.Order.Filter.AtTopBot.Field

/-! Continuing growth uses the actual accumulated time and one persistent law. A
lower bound on the initial bias and an upper bound on future bias suffice. In
particular, h = -log W need not be bounded below when wealth is unbounded. -/

set_option autoImplicit false

namespace SemArb.World.PolicyContinuing

open scoped BigOperators
open Filter

def total (values : Nat → ℝ) (n : Nat) : ℝ := ∑ k ∈ Finset.range n, values k

def LowerRate (gain time : Nat → ℝ) (rate : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, rate - ε ≤ gain n / time n

def UpperRate (gain time : Nat → ℝ) (rate : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, gain n / time n ≤ rate + ε

theorem log_wealth_telescope (wealth : Nat → ℝ) (n : Nat) :
    total (fun k => Real.log (wealth (k + 1)) - Real.log (wealth k)) n =
      Real.log (wealth n) - Real.log (wealth 0) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total, Finset.sum_range_succ] at *
    rw [ih]
    ring

theorem log_ratio_telescope (wealth : Nat → ℝ) (hwealth : ∀ k, 0 < wealth k) (n : Nat) :
    total (fun k => Real.log (wealth (k + 1)) - Real.log (wealth k)) n =
      Real.log (wealth n / wealth 0) := by
  rw [log_wealth_telescope, Real.log_div (ne_of_gt (hwealth n)) (ne_of_gt (hwealth 0))]

theorem lower_finite_correction (gain duration bias : Nat → ℝ)
    (rate initialLower continuingUpper : ℝ) (n : Nat)
    (hstep : ∀ k < n, rate * duration k ≤ gain k + bias (k + 1) - bias k)
    (hinitial : initialLower ≤ bias 0) (hfuture : bias n ≤ continuingUpper) :
    rate * total duration n - (continuingUpper - initialLower) ≤ total gain n := by
  have h := PolicyCertificate.finite_horizon_lower gain duration bias rate n hstep
  change rate * total duration n + bias 0 - bias n ≤ total gain n at h
  linarith

/-- This is the executable upper-residual sign: rate*time - gain + h' - h. -/
theorem upper_finite_correction (gain duration bias : Nat → ℝ)
    (rate initialLower continuingUpper : ℝ) (n : Nat)
    (hstep : ∀ k < n, gain k ≤ rate * duration k + bias (k + 1) - bias k)
    (hinitial : initialLower ≤ bias 0) (hfuture : bias n ≤ continuingUpper) :
    total gain n ≤ rate * total duration n + (continuingUpper - initialLower) := by
  have h := PolicyCertificate.finite_horizon_upper gain duration (fun k => -bias k) rate n
    (by intro k hk; have hs := hstep k hk; linarith)
  change total gain n ≤ rate * total duration n + -bias 0 - -bias n at h
  linarith

theorem lower_rate_of_finite_correction (gain time : Nat → ℝ) (rate correction : ℝ)
    (hbound : ∀ n, rate * time n - correction ≤ gain n)
    (hclock : Tendsto time atTop atTop) : LowerRate gain time rate := by
  intro ε hε
  filter_upwards [hclock.eventually_gt_atTop 0,
    hclock.eventually_ge_atTop (correction / ε)] with n htime hcorrection
  apply (le_div_iff₀ htime).2
  have hsmall : correction ≤ ε * time n := by
    have := (div_le_iff₀ hε).mp hcorrection
    nlinarith
  have h := hbound n
  nlinarith

theorem upper_rate_of_finite_correction (gain time : Nat → ℝ) (rate correction : ℝ)
    (hbound : ∀ n, gain n ≤ rate * time n + correction)
    (hclock : Tendsto time atTop atTop) : UpperRate gain time rate := by
  intro ε hε
  filter_upwards [hclock.eventually_gt_atTop 0,
    hclock.eventually_ge_atTop (correction / ε)] with n htime hcorrection
  apply (div_le_iff₀ htime).2
  have hsmall : correction ≤ ε * time n := by
    have := (div_le_iff₀ hε).mp hcorrection
    nlinarith
  have h := hbound n
  nlinarith

/-- A single persistent law cannot support a lower guarantee above its upper rate. -/
theorem rate_order (gain time : Nat → ℝ) (lower upper : ℝ)
    (hlower : LowerRate gain time lower) (hupper : UpperRate gain time upper) :
    lower ≤ upper := by
  by_contra h
  have hgap : 0 < (lower - upper) / 3 := by linarith
  obtain ⟨n, hlo, hhi⟩ := ((hlower _ hgap).and (hupper _ hgap)).exists
  linarith

/-- Lower certificates range over the full original K. The upper witness is one
member of that same K, shared by every competing policy, not selected after the act. -/
theorem common_law_optimal {Law Policy : Type*} (family : Set Law) (candidate : Policy)
    (gain time : Policy → Law → Nat → ℝ) (rate : ℝ)
    (hlower : ∀ law ∈ family, LowerRate (gain candidate law) (time candidate law) rate)
    (adverse : Law) (hmember : adverse ∈ family)
    (hupper : ∀ policy, UpperRate (gain policy adverse) (time policy adverse) rate) :
    (∀ law ∈ family, LowerRate (gain candidate law) (time candidate law) rate) ∧
      ∀ policy guarantee,
        (∀ law ∈ family, LowerRate (gain policy law) (time policy law) guarantee) →
        guarantee ≤ rate := by
  refine ⟨hlower, ?_⟩
  intro policy guarantee hguarantee
  exact rate_order _ _ guarantee rate (hguarantee adverse hmember) (hupper policy)

end SemArb.World.PolicyContinuing
