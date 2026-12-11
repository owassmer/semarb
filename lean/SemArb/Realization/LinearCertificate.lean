import SemArb.Realization.LinearKernel

/-! Primal and signed-dual admission through the extracted public certificate API. -/

set_option autoImplicit false

namespace SemArb.Realization.LinearKernel

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers

theorem check_lp_primal_spec (a : Slice (alloc.vec.Vec num.Q))
    (b x : Slice num.Q) (B : Nat)
    (hshape : MatrixShape a b.val.length x.val.length)
    (ha : MatrixWF a B) (hb : SliceWF b B) (hx : SliceWF x B)
    (hm : a.val.length < Usize.max) (hn : x.val.length < Usize.max)
    (hcap : 2 * (x.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max) :
    certificate.check_lp_primal a b x ⦃ verdict =>
      BoolVerdict verdict (Nonnegative x ∧ RowEquations a b x) ⦄ := by
  unfold certificate.check_lp_primal
  apply WP.spec_bind (validate_lp_dims_valid a b x hshape hm)
  intro dimensions hdimensions
  rw [hdimensions]
  dsimp only
  apply WP.spec_bind (check_lp_primal_nonneg_spec x B hx hn)
  intro nonnegative hnonnegative
  cases nonnegative with
  | Established checked =>
    obtain ⟨rfl, hnn⟩ := hnonnegative
    dsimp only
    refine spec_mono (check_lp_primal_eq_spec a b x B hshape ha hb hx hm hn hcap) ?_
    intro verdict hv
    cases verdict with
    | Established checked => exact ⟨hv.1, hnn, hv.2⟩
    | Refuted kind loc violation => exact fun h => hv h.2
    | Rejected reason => exact fun h => hv h.2
  | Refuted kind loc violation =>
    rw [spec_ok]
    exact fun h => hnonnegative h.1
  | Rejected reason =>
    rw [spec_ok]
    exact fun h => hnonnegative h.1

theorem check_lp_dual_spec (a : Slice (alloc.vec.Vec num.Q))
    (c y : Slice num.Q) (B : Nat)
    (hshape : MatrixShape a y.val.length c.val.length)
    (ha : MatrixWF a B) (hc : SliceWF c B) (hy : SliceWF y B)
    (hm : a.val.length < Usize.max) (hn : c.val.length < Usize.max)
    (hcap : 2 * (a.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max) :
    certificate.check_lp_dual a c y ⦃ verdict =>
      BoolVerdict verdict (DualFeasible a c y) ⦄ := by
  unfold certificate.check_lp_dual
  apply WP.spec_bind (validate_lp_dims_valid a y c hshape hm)
  intro dimensions hdimensions
  rw [hdimensions]
  exact check_lp_dual_feasible_spec a c y B hshape ha hc hy hm hn hcap

end SemArb.Realization.LinearKernel
