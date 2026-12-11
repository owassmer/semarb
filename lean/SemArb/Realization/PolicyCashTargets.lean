import SemArb.Realization.PolicyInvariant
import SemArb.Realization.StructuralEquality
import SemArb.Realization.PolicyEventUpdate

/-! Every native posting prefix becomes a source cash-maintenance obligation. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace SemArb.Realization.PolicyCashTargets

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel SemArb.Realization.GrowthLinear
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyInvariant
open SemArb.Realization.PolicyEventUpdate
open scoped BigOperators

theorem posting_term_clone_eq (term : conservation.PostingTerm) :
    conservation.PostingTerm.Insts.CoreCloneClone.clone term = ok term := by
  simp [conservation.PostingTerm.Insts.CoreCloneClone.clone, expression_clone_eq,
    core.clone.impls.CloneU64.clone, core.clone.impls.CloneUsize.clone, lift]

theorem symbolic_posting_clone_eq (posting : policy_operator.SymbolicPosting) :
    policy_operator.SymbolicPosting.Insts.CoreCloneClone.clone posting = ok posting := by
  unfold policy_operator.SymbolicPosting.Insts.CoreCloneClone.clone
  simp only [core.clone.impls.CloneU64.clone, lift, ok_bind, expression_clone_eq, posting_term_clone_eq]
  rw [vector_clone_eq (amount.ScalarExpr.Insts.CoreCloneClone core.clone.CloneUsize)
    posting.inputs (fun expression _ => expression_clone_eq expression)]
  simp

def cashCoefficient (position index : Nat) : ℚ := if position = index then 1 else 0

theorem cash_coefficients_spec (zero : num.Q) (state : Slice Std.Usize) (position : Std.Usize)
    (hz : absQ zero = 0) (hzw : QWF zero) (hzs : qLimbs zero ≤ 1)
    (hlen : state.val.length < Usize.max) :
    policy_invariant.cash_targets_loop0 zero state position (alloc.vec.Vec.new num.Q) 0#usize
      ⦃ coefficients => VectorResult coefficients state.val.length (cashCoefficient position.val) 1 ⦄ := by
  unfold policy_invariant.cash_targets_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec num.Q × Std.Usize => state.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec num.Q × Std.Usize => s.2.val ≤ state.val.length ∧
      VectorResult s.1 s.2.val (cashCoefficient position.val) 1)
  · rintro ⟨current, i⟩ ⟨hile, hcurrent⟩
    dsimp only at *
    unfold policy_invariant.cash_targets_loop0.body
    by_cases hlt : i < Slice.len state
    · rw [ite_eq_left hlt]
      have hi : i.val < state.val.length := by simpa [Slice.len] using hlt
      by_cases hsame : i = position
      · rw [ite_eq_left hsame]
        apply WP.spec_bind q_one_spec
        intro one ⟨hone, howf, hosize⟩
        apply WP.spec_bind (alloc.vec.Vec.push_spec current one (by have := hcurrent.1; omega))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro i1 hi1
        have hi1v : i1.val = i.val + 1 := by simpa using hi1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        simpa only [hi1v] using vectorResult_append current next one i.val 1 _ hcurrent hnext
          howf (by omega) (by simp [cashCoefficient, hsame, hone])
      · rw [ite_eq_right hsame]
        have hvalues : position.val ≠ i.val := fun heq => hsame (UScalar.eq_of_val_eq heq.symm)
        apply WP.spec_bind (alloc.vec.Vec.push_spec current zero (by have := hcurrent.1; omega))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro i1 hi1
        have hi1v : i1.val = i.val + 1 := by simpa using hi1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        simpa only [hi1v] using vectorResult_append current next zero i.val 1 _ hcurrent hnext
          hzw hzs (by simp [cashCoefficient, hvalues, hz])
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = state.val.length := by
        have : ¬i.val < state.val.length := by simpa [Slice.len] using hlt
        omega
      simpa only [hend] using hcurrent
  · exact ⟨by simp, vectorResult_empty _ 1⟩

def attachCash (coefficients : alloc.vec.Vec num.Q) (remainder : Expression) : policy_invariant.StateConstraint :=
  ⟨coefficients, remainder⟩

theorem cash_constraints_spec (remainders : alloc.vec.Vec Expression) (coefficients : alloc.vec.Vec num.Q)
    (hlen : remainders.val.length < Usize.max) :
    policy_invariant.cash_targets_loop1 remainders coefficients 0#usize
      (alloc.vec.Vec.new policy_invariant.StateConstraint) ⦃ targets =>
        targets.val = remainders.val.map (attachCash coefficients) ⦄ := by
  unfold policy_invariant.cash_targets_loop1
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × alloc.vec.Vec policy_invariant.StateConstraint => remainders.val.length - s.1.val)
    (inv := fun s : Std.Usize × alloc.vec.Vec policy_invariant.StateConstraint => s.1.val ≤ remainders.val.length ∧
      s.2.val = (remainders.val.take s.1.val).map (attachCash coefficients))
  · rintro ⟨i, current⟩ ⟨hile, hcurrent⟩
    dsimp only at *
    unfold policy_invariant.cash_targets_loop1.body
    by_cases hlt : i < alloc.vec.Vec.len remainders
    · rw [ite_eq_left hlt]
      have hi : i.val < remainders.val.length := by simpa [alloc.vec.Vec.len] using hlt
      rw [vector_clone_eq num.Q.Insts.CoreCloneClone coefficients (fun q _ => q_clone_eq q)]
      simp only [ok_bind]
      rw [alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec remainders i hi)]
      simp only [ok_bind, expression_clone_eq]
      apply WP.spec_bind (alloc.vec.Vec.push_spec current (attachCash coefficients (remainders.val[i.val]'hi))
        (by
          have hsize : current.val.length = i.val := by simp [hcurrent, Nat.min_eq_left hile]
          omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro i1 hi1
      have hi1v : i1.val = i.val + 1 := by simpa using hi1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hnext, hcurrent, hi1v, List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = remainders.val.length := by
        have : ¬i.val < remainders.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa [hend] using hcurrent
  · simp

theorem cash_constraint_value (state : Slice Std.Usize) (position : Std.Usize) (coordinate : Std.Usize)
    (coefficients : alloc.vec.Vec num.Q) (remainder : Expression) (value : (Std.Usize → ℚ) → ℚ)
    (hposition : position.val < state.val.length) (hcoordinate : state.val[position.val]'hposition = coordinate)
    (hc : VectorResult coefficients state.val.length (cashCoefficient position.val) 1)
    (he : Represents remainder value) (env : Std.Usize → ℚ) :
    constraintValue state.val (attachCash coefficients remainder) env = env coordinate + value env := by
  rw [constraint_value state.val (attachCash coefficients remainder) _ _ 1 hc he env]
  have hlinear : linearPrefix state.val (cashCoefficient position.val) state.val.length env = env coordinate := by
    simp only [linearPrefix, cashCoefficient, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range.mpr hposition, ↓reduceIte, List.getD_eq_getElem _ _ hposition, hcoordinate]
  rw [hlinear, add_comm]

def incrementPath (path : policy_operator.SymbolicPath) (zero : num.Q) : policy_operator.SymbolicPath :=
  ⟨.Const zero, path.postings⟩

theorem incrementPath_wf (path : policy_operator.SymbolicPath) (zero : num.Q)
    (hwf : PathWF path) (hz : QWF zero) : PathWF (incrementPath path zero) := ⟨hz, hwf.2⟩

theorem original_cash_prefix (path : policy_operator.SymbolicPath) (coordinate : Std.Usize)
    (zero : num.Q) (hwf : PathWF path) (hz : QWF zero) (hzv : absQ zero = 0)
    (hopening : path.opening = .Input coordinate) (maintenance : Slice Expression)
    (hm : InputsWF maintenance.val) (count : Nat) (env : Std.Usize → ℚ) :
    env coordinate + surplusValue (incrementPath path zero) (incrementPath_wf path zero hwf hz)
      maintenance hm count env = surplusValue path hwf maintenance hm count env := by
  have hopen : (absScalarExpr id path.opening hwf.1).eval env = env coordinate := by
    rw [(expression_represents path.opening hwf.1).2 env]
    simp [hopening, expressionValue, ScalarExprWF, absScalarExpr, SemArb.World.ScalarExpr.eval]
  have hpostings : ∀ j, postingValueAt (incrementPath path zero) (incrementPath_wf path zero hwf hz) j env =
      postingValueAt path hwf j env := by intro j; rfl
  simp only [surplusValue, prefixValue, hpostings, hopen]
  change env coordinate + (absQ zero + _ - _) = env coordinate + _ - _
  rw [hzv]
  ring

def prefixSourceCost (B : Nat) (path : policy_operator.SymbolicPath) (count : Nat) : Nat :=
  expressionCost B path.opening + Finset.sum (Finset.range count) (fun j => postingCostAt B path j + 1)

theorem prefix_source_cost (B : Nat) (path : policy_operator.SymbolicPath) (count : Nat)
    (hcount : count ≤ path.postings.val.length) (output : Expression)
    (houtput : prefixProgram path count = some output) :
    expressionCost B output ≤ prefixSourceCost B path count := by
  induction count generalizing output with
  | zero =>
    simp only [prefixProgram, Option.some.injEq] at houtput
    subst output
    simp [prefixSourceCost]
  | succ count ih =>
    have hc : count < path.postings.val.length := by omega
    simp only [prefixProgram, List.getElem?_eq_getElem hc, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at houtput
    rcases houtput with ⟨before, hbefore, source, hsource, term, hterm, rfl⟩
    have hsourceEq : source = path.postings.val[count]'hc := (Option.some.inj hsource).symm
    subst source
    have hb := ih (by omega) before hbefore
    have ht := posting_source_cost B _ term hterm
    simp only [prefixSourceCost, Finset.sum_range_succ, postingCostAt, dite_eq_left hc,
      expressionCost] at *
    omega

def cashSourceCost (B : Nat) (path : policy_operator.SymbolicPath) (maintenance : List Expression) : Nat :=
  2 + Finset.sum (Finset.range path.postings.val.length) (fun j => postingCostAt B path j + 1) +
    inputSourceCost B maintenance + 3

/-- The cash-target storage bound depends only on the original posting and maintenance
syntax. It places no bound on a cash amount or a possible future valuation. -/
theorem cash_surplus_source_cost (B : Nat) (path : policy_operator.SymbolicPath) (zero : num.Q)
    (hz : qLimbs zero ≤ 1) (maintenance : List Expression) (count : Nat)
    (hcount : count ≤ path.postings.val.length) (output : Expression)
    (houtput : surplusProgram (incrementPath path zero) maintenance count = some output) :
    expressionCost B output ≤ cashSourceCost B path maintenance := by
  simp only [surplusProgram, Option.bind_eq_some_iff, Option.map_eq_some_iff] at houtput
  rcases houtput with ⟨before, hbefore, reserve, hreserve, rfl⟩
  have hp := prefix_source_cost B (incrementPath path zero) count hcount before hbefore
  have hr := input_cost_le B maintenance reserve (List.mem_of_getElem? hreserve)
  have hmono := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcount)
    (fun _ _ _ => Nat.zero_le _) (f := fun j => postingCostAt B path j + 1)
  change expressionCost B before ≤ qLimbs zero + 1 +
    Finset.sum (Finset.range count) (fun j => postingCostAt B path j + 1) at hp
  simp only [expressionCost, cashSourceCost]
  omega

def CashTargetsResult (state : Slice Std.Usize) (event : policy_invariant.InvariantEvent)
    (cash : policy_invariant.CashMaintenance) (hwf : TransitionWF event.transition)
    (hm : InputsWF (alloc.vec.Vec.deref cash.required).val) :
    opt.Opt (alloc.vec.Vec policy_invariant.StateConstraint) → Prop
  | .None => True
  | .Some targets => ∃ (pathIndex : Std.Usize) (hpath : pathIndex.val < event.transition.coordinates.val.length),
      event.updated.val.getD pathIndex.val 0#usize = cash.coordinate ∧
      (event.transition.coordinates.val[pathIndex.val]'hpath).opening = .Input cash.coordinate ∧
      cash.required.val.length = (event.transition.coordinates.val[pathIndex.val]'hpath).postings.val.length + 1 ∧
      targets.val.length = cash.required.val.length ∧
      ∀ (j : Nat) (hj : j < targets.val.length), ConstraintResources (targets.val[j]'hj) 1 ∧
        (∀ env, constraintValue state.val (targets.val[j]'hj) env =
          surplusValue (event.transition.coordinates.val[pathIndex.val]'hpath)
            (hwf _ (List.getElem_mem hpath)) (alloc.vec.Vec.deref cash.required) hm j env) ∧
        ∀ B, expressionCost B (targets.val[j]'hj).remainder ≤
          cashSourceCost B (event.transition.coordinates.val[pathIndex.val]'hpath) cash.required.val

/-- Actual source construction retains the opening cash and every posting prefix, together
with the exact matching maintenance expression and original cash coordinate. -/
theorem cash_targets_spec (state : Slice Std.Usize) (event : policy_invariant.InvariantEvent)
    (cash : policy_invariant.CashMaintenance) (hwf : TransitionWF event.transition)
    (hm : InputsWF (alloc.vec.Vec.deref cash.required).val)
    (hslen : state.val.length < Usize.max) (hulen : event.updated.val.length < Usize.max)
    (hpaths : ∀ path ∈ event.transition.coordinates.val, path.postings.val.length + 1 < Usize.max) :
    policy_invariant.cash_targets state event cash ⦃ result => CashTargetsResult state event cash hwf hm result ⦄ := by
  unfold policy_invariant.cash_targets
  apply WP.spec_bind (index_position_spec (alloc.vec.Vec.deref event.updated) cash.coordinate
    (by simpa [alloc.vec.Vec.deref] using hulen))
  intro pathIndex hpathIndex
  cases pathIndex with
  | None => simp [CashTargetsResult]
  | Some pathIndex =>
    apply WP.spec_bind (index_position_spec state cash.coordinate hslen)
    intro stateIndex hstateIndex
    cases stateIndex with
    | None => simp [CashTargetsResult]
    | Some stateIndex =>
      simp only
      by_cases hout : pathIndex >= alloc.vec.Vec.len event.transition.coordinates
      · simp [hout, CashTargetsResult]
      · rw [ite_eq_right hout]
        have hpi : pathIndex.val < event.transition.coordinates.val.length := by
          have : ¬pathIndex.val ≥ event.transition.coordinates.val.length := by simpa [alloc.vec.Vec.len] using hout
          omega
        rw [alloc.vec.Vec.index_slice_index,
          eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec event.transition.coordinates pathIndex hpi)]
        simp only [ok_bind]
        let path := event.transition.coordinates.val[pathIndex.val]'hpi
        have hpwf : PathWF path := hwf _ (List.getElem_mem hpi)
        have hpcap : path.postings.val.length + 1 < Usize.max := hpaths _ (List.getElem_mem hpi)
        apply WP.spec_bind (StructuralEquality.scalar_expr_eq_spec path.opening (.Input cash.coordinate))
        intro openingMatches hopening
        cases openingMatches with
        | false => simp [CashTargetsResult]
        | true =>
          simp only [↓reduceIte]
          apply WP.spec_bind q_zero_spec
          intro zero ⟨hzv, hzw, hzs⟩
          simp only [constant_expression_eq, ok_bind]
          rw [vector_clone_eq policy_operator.SymbolicPosting.Insts.CoreCloneClone path.postings
            (fun posting _ => symbolic_posting_clone_eq posting)]
          simp only [ok_bind]
          apply WP.spec_bind (cash_surpluses_spec (incrementPath path zero) (incrementPath_wf path zero hpwf hzw)
            (alloc.vec.Vec.deref cash.required) hm hpcap)
          intro remainders hremainders
          cases remainders with
          | None => simp [CashTargetsResult]
          | Some remainders =>
            apply WP.spec_bind (cash_coefficients_spec zero state stateIndex hzv hzw (by omega) hslen)
            intro coefficients hcoefficients
            have hrlen : remainders.val.length = path.postings.val.length + 1 := hremainders.2.1
            apply WP.spec_bind (cash_constraints_spec remainders coefficients (by rw [hrlen]; exact hpcap))
            intro targets htargets
            rw [spec_ok]
            have hrequired : cash.required.val.length = path.postings.val.length + 1 := by
              simpa [alloc.vec.Vec.deref, incrementPath] using hremainders.1
            have htlen : targets.val.length = remainders.val.length := by simp [htargets]
            refine ⟨pathIndex, hpi, ?_, hopening.mp rfl, hrequired, htlen.trans (hrlen.trans hrequired.symm), ?_⟩
            · simpa [alloc.vec.Vec.deref, List.getD_eq_getElem _ _ hpathIndex.1] using hpathIndex.2
            · intro j hj
              have hjr : j < remainders.val.length := by omega
              have htarget : targets.val[j]'hj = attachCash coefficients (remainders.val[j]'hjr) := by
                simp [htargets]
              rw [htarget]
              have hrem := (hremainders.2.2 j hjr).1
              refine ⟨⟨hcoefficients.2.1, hrem.1⟩, ?_, ?_⟩
              · intro env
                rw [cash_constraint_value state stateIndex cash.coordinate coefficients _ _ hstateIndex.1
                  (by simpa only [List.getD_eq_getElem _ _ hstateIndex.1] using hstateIndex.2) hcoefficients hrem env]
                exact original_cash_prefix path cash.coordinate zero hpwf hzw hzv (hopening.mp rfl)
                  (alloc.vec.Vec.deref cash.required) hm j env
              · intro B
                simpa [attachCash, alloc.vec.Vec.deref, path] using
                  cash_surplus_source_cost B path zero (by omega)
                    (alloc.vec.Vec.deref cash.required).val j (by omega) _ (hremainders.2.2 j hjr).2

end SemArb.Realization.PolicyCashTargets
