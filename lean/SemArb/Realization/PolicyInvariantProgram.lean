import SemArb.Realization.PolicyInvariant
import SemArb.Realization.PolicyExpression
import SemArb.Realization.PolicyEvent

/-!
# Source program invariant construction and verification

The source program owns initial balances, event successors, cash maintenance and wealth.
The witness supplies predicates and implication proofs; it cannot replace those obligations.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace SemArb.Realization.PolicyInvariantProgram

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyInvariant
open SemArb.Realization.PolicyEvent
open scoped BigOperators

def GroupThrough (state : Slice Std.Usize) (claims : policy_invariant.InvariantClaimGroup)
    (count : Nat) : Prop :=
  ∀ (j : Nat) (hj : j < claims.targets.val.length), j < count →
    ImplicationStatement state (claims.targets.val[j]'hj)
      (alloc.vec.Vec.deref claims.premises) (alloc.vec.Vec.deref claims.bounds)

def GroupVerdict (state : Slice Std.Usize) (claims : policy_invariant.InvariantClaimGroup)
    (proofs : Slice policy_invariant.ImplicationProof) (start : Std.Usize) :
    certificate.Verdict Std.Usize → Prop
  | .Established next => next.val = start.val + claims.targets.val.length ∧
      next.val ≤ proofs.val.length ∧ GroupThrough state claims claims.targets.val.length
  | .Refuted _ _ _ | .Rejected _ => True

structure GroupResources (state : Slice Std.Usize) (claims : policy_invariant.InvariantClaimGroup)
    (proofs : Slice policy_invariant.ImplicationProof) (B C : Nat) : Prop where
  targets : ∀ target ∈ claims.targets.val, ConstraintResources target B
  premises : ∀ premise ∈ claims.premises.val, ConstraintResources premise B
  target_cost : ∀ target ∈ claims.targets.val, expressionCost B target.remainder ≤ C
  premise_cost : ∀ premise ∈ claims.premises.val, expressionCost B premise.remainder ≤ C
  bounds : PolicyInterval.BoundsRepresentation (alloc.vec.Vec.deref claims.bounds) B
  proof_resources : ∀ proof ∈ proofs.val, ImplicationProofResources B proof
  state_length : state.val.length < Usize.max
  target_length : claims.targets.val.length < Usize.max
  premise_length : claims.premises.val.length < Usize.max
  bounds_length : claims.bounds.val.length < Usize.max
  proof_length : proofs.val.length < Usize.max
  coefficient_bound : 1 ≤ B
  expression_bound : 2 * B + 6 ≤ C
  coefficient_capacity : 2 * (B + claims.premises.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max
  expression_capacity : PolicyNormalization.normalizationStorage (residualCost state.val.length claims.premises.val.length B C) < Usize.max
  proof_capacity : ∀ proof ∈ proofs.val,
    ImplicationCapacity state.val.length claims.premises.val.length B C proof

private def GroupLoopInvariant (state : Slice Std.Usize) (claims : policy_invariant.InvariantClaimGroup)
    (proofs : Slice policy_invariant.ImplicationProof) (start : Std.Usize)
    (next i : Std.Usize) (status : certificate.Verdict Std.Usize) (valid : Bool) : Prop :=
  i.val ≤ claims.targets.val.length ∧ next.val ≤ proofs.val.length ∧
  (valid = true → next.val = start.val + i.val ∧ status = .Established next ∧ GroupThrough state claims i.val) ∧
  (valid = false → ∀ checked, status ≠ .Established checked)

private theorem bind_triple_spec {A B C D : Type} {command : Result (A × B × C)}
    {next : A → B → C → Result D} {before : A × B × C → Prop} {after : D → Prop}
    (hcommand : command ⦃ before ⦄) (hnext : ∀ a b c, before (a, b, c) → next a b c ⦃ after ⦄) :
    (do let (a, b, c) ← command; next a b c) ⦃ after ⦄ :=
  WP.spec_bind hcommand (fun ⟨a, b, c⟩ habc => hnext a b c habc)

/-- The actual streaming verifier consumes one proof for every target, in order. A short
witness or any failed obligation cannot yield an established group. -/
theorem check_claim_group_spec (state : Slice Std.Usize) (claims : policy_invariant.InvariantClaimGroup)
    (proofs : Slice policy_invariant.ImplicationProof) (start : Std.Usize) (B C : Nat)
    (hr : GroupResources state claims proofs B C) :
    policy_invariant.check_claim_group state claims proofs start ⦃ verdict =>
      GroupVerdict state claims proofs start verdict ⦄ := by
  unfold policy_invariant.check_claim_group
  by_cases hbad : start > Slice.len proofs
  · simp [hbad, GroupVerdict]
  · rw [ite_eq_right hbad]
    have hstart : start.val ≤ proofs.val.length := by
      have : ¬start.val > proofs.val.length := by simpa [Slice.len] using hbad
      omega
    unfold policy_invariant.check_claim_group_loop
    apply loop.spec_decr_nat
      (measure := fun s : Std.Usize × Std.Usize × certificate.Verdict Std.Usize × Bool =>
        claims.targets.val.length - s.2.1.val)
      (inv := fun s : Std.Usize × Std.Usize × certificate.Verdict Std.Usize × Bool =>
        GroupLoopInvariant state claims proofs start s.1 s.2.1 s.2.2.1 s.2.2.2)
    · rintro ⟨next, i, status, valid⟩ ⟨hile, hnle, hactive, hinactive⟩
      dsimp only at *
      unfold policy_invariant.check_claim_group_loop.body
      by_cases hlt : i < alloc.vec.Vec.len claims.targets
      · rw [ite_eq_left hlt]
        have hi : i.val < claims.targets.val.length := by simpa [alloc.vec.Vec.len] using hlt
        cases valid with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
          cases status with
          | Established checked => exact False.elim (hinactive rfl checked rfl)
          | Refuted kind loc violation => trivial
          | Rejected reason => trivial
        | true =>
          simp only [↓reduceIte]
          obtain ⟨hn, hstatus, hthrough⟩ := hactive rfl
          have hstep : (if next >= Slice.len proofs then
              ok (next, certificate.Verdict.Rejected certificate.RejectReason.DimensionMismatch, false)
            else do
              let target ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice policy_invariant.StateConstraint)
                claims.targets i
              let proof ← Slice.index_usize proofs next
              let result ← policy_invariant.check_implication state target
                (alloc.vec.Vec.deref claims.premises) (alloc.vec.Vec.deref claims.bounds) proof
              match result with
              | .Established _ => do
                let next1 ← next + 1#usize
                ok (next1, .Established next1, true)
              | .Refuted kind loc violation => ok (next, .Refuted kind loc violation, false)
              | .Rejected reason => ok (next, .Rejected reason, false))
              ⦃ result => result.1.val ≤ proofs.val.length ∧
                (result.2.2 = true → result.1.val = start.val + (i.val + 1) ∧
                  result.2.1 = .Established result.1 ∧ GroupThrough state claims (i.val + 1)) ∧
                (result.2.2 = false → ∀ checked, result.2.1 ≠ .Established checked) ⦄ := by
            by_cases hout : next >= Slice.len proofs
            · simp [hout, hnle]
            · rw [ite_eq_right hout]
              have hnlt : next.val < proofs.val.length := by
                have : ¬next.val ≥ proofs.val.length := by simpa [Slice.len] using hout
                omega
              rw [alloc.vec.Vec.index_slice_index,
                eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec claims.targets i hi)]
              simp only [ok_bind]
              rw [eq_ok_of_spec_eq (Slice.index_usize_spec proofs next hnlt)]
              simp only [ok_bind]
              apply WP.spec_bind (check_implication_spec state (claims.targets.val[i.val]'hi)
                (alloc.vec.Vec.deref claims.premises) (alloc.vec.Vec.deref claims.bounds)
                (proofs.val[next.val]'hnlt) B C
                (hr.targets _ (List.getElem_mem hi)) (by simpa [alloc.vec.Vec.deref] using hr.premises)
                (hr.target_cost _ (List.getElem_mem hi)) (by simpa [alloc.vec.Vec.deref] using hr.premise_cost) hr.bounds
                (hr.proof_resources _ (List.getElem_mem hnlt)) hr.state_length
                (by simpa [alloc.vec.Vec.deref] using hr.premise_length)
                (by simpa [alloc.vec.Vec.deref] using hr.bounds_length) hr.coefficient_bound hr.expression_bound
                (by simpa [alloc.vec.Vec.deref] using (hr.proof_capacity _ (List.getElem_mem hnlt)).1)
                (by simpa [alloc.vec.Vec.deref] using (hr.proof_capacity _ (List.getElem_mem hnlt)).2))
              intro result hresult
              cases result with
              | Rejected reason => simp [hnle]
              | Refuted kind loc violation => simp [hnle]
              | Established checked =>
                apply WP.spec_bind (Usize.add_spec (x := next) (y := 1#usize)
                  (by have := hr.proof_length; simp; omega))
                intro next1 hnext1
                have hnextValue : next1.val = next.val + 1 := by simpa using hnext1
                rw [spec_ok]
                dsimp only
                refine ⟨by omega, fun _ => ⟨by omega, rfl, ?_⟩, by simp⟩
                intro j hj hji
                by_cases hji' : j = i.val
                · subst j
                  exact hresult
                · exact hthrough j hj (by omega)
          apply bind_triple_spec hstep
          intro next1 status1 valid1 ⟨hnextle, hnextactive, hnextinactive⟩
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize)
            (by have := hr.target_length; simp; omega))
          intro i1 hi1
          have hi1v : i1.val = i.val + 1 := by simpa using hi1
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, hnextle, ?_, hnextinactive⟩, by omega⟩
          simpa only [hi1v] using hnextactive
      · rw [ite_eq_right hlt, spec_ok]
        have hend : i.val = claims.targets.val.length := by
          have : ¬i.val < claims.targets.val.length := by simpa [alloc.vec.Vec.len] using hlt
          omega
        cases valid with
        | false =>
          cases status with
          | Established checked => exact False.elim (hinactive rfl checked rfl)
          | Refuted kind loc violation => trivial
          | Rejected reason => trivial
        | true =>
          obtain ⟨hn, hstatus, hthrough⟩ := hactive rfl
          rw [hstatus]
          exact ⟨by omega, hnle, by simpa only [hend] using hthrough⟩
    · exact ⟨by simp, hstart, by simp [GroupThrough], by simp⟩

def LinearFrameThrough (state updated : Slice Std.Usize) (coefficients : alloc.vec.Vec num.Q)
    (count : Nat) : Prop :=
  ∀ (j : Nat) (hj : j < state.val.length), j < count →
    state.val[j]'hj ∈ updated.val → absQ (coefficients.val.getD j .Zero) = 0

theorem coefficient_frame_loop_spec (state updated : Slice Std.Usize) (coefficients : alloc.vec.Vec num.Q)
    (B : Nat) (hdim : coefficients.val.length = state.val.length)
    (hc : SliceWF (alloc.vec.Vec.deref coefficients) B)
    (hlen : state.val.length < Usize.max) (hulen : updated.val.length < Usize.max) :
    policy_invariant.constraint_unchanged_loop0 state updated coefficients 0#usize true
      ⦃ unchanged => unchanged = true → LinearFrameThrough state updated coefficients state.val.length ⦄ := by
  unfold policy_invariant.constraint_unchanged_loop0
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool => state.val.length - s.1.val)
    (inv := fun s : Std.Usize × Bool => s.1.val ≤ state.val.length ∧
      (s.2 = true → LinearFrameThrough state updated coefficients s.1.val))
  · rintro ⟨i, unchanged⟩ ⟨hile, hthrough⟩
    dsimp only at *
    unfold policy_invariant.constraint_unchanged_loop0.body
    by_cases hlt : i < Slice.len state
    · rw [ite_eq_left hlt]
      have hi : i.val < state.val.length := by simpa [Slice.len] using hlt
      cases unchanged with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec state i hi)]
        simp only [ok_bind]
        apply WP.spec_bind (contains_index_spec updated (state.val[i.val]'hi) hulen)
        intro changed hchanged
        have hstep : (if changed then do
              let coefficient ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice num.Q) coefficients i
              let zero ← num.Q.is_zero coefficient
              if zero then ok true else ok false
            else ok true) ⦃ next => next = true →
              LinearFrameThrough state updated coefficients (i.val + 1) ⦄ := by
          have advance (hnew : state.val[i.val]'hi ∈ updated.val →
              absQ (coefficients.val.getD i.val .Zero) = 0) :
              LinearFrameThrough state updated coefficients (i.val + 1) := by
            intro j hj hji hmember
            by_cases heq : j = i.val
            · subst j
              exact hnew hmember
            · exact hthrough rfl j hj (by omega) hmember
          cases changed with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
            intro _
            exact advance (fun hmem => False.elim (Bool.false_ne_true (hchanged.mpr hmem)))
          | true =>
            simp only [↓reduceIte]
            have hic : i.val < coefficients.val.length := by omega
            rw [alloc.vec.Vec.index_slice_index,
              eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec coefficients i hic)]
            simp only [ok_bind]
            have hcw : QWF (coefficients.val[i.val]'hic) :=
              (hc _ (by simp [alloc.vec.Vec.deref])).1
            apply WP.spec_bind (q_is_zero_spec _ hcw)
            intro zero hzero
            cases zero with
            | false => simp
            | true =>
              simp only [↓reduceIte, spec_ok]
              intro _
              exact advance (fun _ => by simpa only [List.getD_eq_getElem _ _ hic] using hzero.mp rfl)
        apply WP.spec_bind hstep
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro i1 hi1
        have hi1v : i1.val = i.val + 1 := by simpa using hi1
        rw [spec_ok]
        dsimp only
        exact ⟨⟨by omega, by simpa only [hi1v] using hnext⟩, by omega⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = state.val.length := by
        have : ¬i.val < state.val.length := by simpa [Slice.len] using hlt
        omega
      simpa only [hend] using hthrough
  · simp [LinearFrameThrough]

theorem remainder_frame_loop_spec (updated : Slice Std.Usize) (remainder : Expression) (initial : Bool)
    (hlen : updated.val.length < Usize.max) :
    policy_invariant.constraint_unchanged_loop1 updated remainder 0#usize initial ⦃ unchanged =>
      unchanged = true → initial = true ∧ ∀ coordinate ∈ updated.val,
        PolicyExpression.CoordinateFree coordinate remainder ⦄ := by
  unfold policy_invariant.constraint_unchanged_loop1
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool => updated.val.length - s.1.val)
    (inv := fun s : Std.Usize × Bool => s.1.val ≤ updated.val.length ∧
      (s.2 = true → initial = true ∧ ∀ (j : Nat) (hj : j < updated.val.length), j < s.1.val →
        PolicyExpression.CoordinateFree (updated.val[j]'hj) remainder))
  · rintro ⟨i, unchanged⟩ ⟨hile, hthrough⟩
    dsimp only at *
    unfold policy_invariant.constraint_unchanged_loop1.body
    by_cases hlt : i < Slice.len updated
    · rw [ite_eq_left hlt]
      have hi : i.val < updated.val.length := by simpa [Slice.len] using hlt
      cases unchanged with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec updated i hi)]
        simp only [ok_bind]
        apply WP.spec_bind (PolicyExpression.expression_is_constant_spec remainder (updated.val[i.val]'hi))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro i1 hi1
        have hi1v : i1.val = i.val + 1 := by simpa using hi1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, fun htrue => ⟨(hthrough rfl).1, ?_⟩⟩, by omega⟩
        intro j hj hji
        by_cases heq : j = i.val
        · subst j
          exact hnext.mp htrue
        · exact (hthrough rfl).2 j hj (by omega)
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = updated.val.length := by
        have : ¬i.val < updated.val.length := by simpa [Slice.len] using hlt
        omega
      intro htrue
      refine ⟨(hthrough htrue).1, ?_⟩
      intro coordinate hmember
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmember
      exact (hthrough htrue).2 j hj (by omega)
  · simp

def ConstraintFrame (state updated : Slice Std.Usize) (constraint : policy_invariant.StateConstraint) : Prop :=
  constraint.coefficients.val.length = state.val.length ∧
  LinearFrameThrough state updated constraint.coefficients state.val.length ∧
  ∀ coordinate ∈ updated.val, PolicyExpression.CoordinateFree coordinate constraint.remainder

/-- A successor predicate is omitted only when every changed linear coefficient is zero
and the complete nonlinear grammar is independent of every changed source coordinate. -/
theorem constraint_unchanged_spec (state updated : Slice Std.Usize)
    (constraint : policy_invariant.StateConstraint) (B : Nat) (hc : ConstraintResources constraint B)
    (hlen : state.val.length < Usize.max) (hulen : updated.val.length < Usize.max) :
    policy_invariant.constraint_unchanged state updated constraint ⦃ unchanged =>
      unchanged = true → ConstraintFrame state updated constraint ⦄ := by
  unfold policy_invariant.constraint_unchanged
  by_cases hbad : alloc.vec.Vec.len constraint.coefficients != Slice.len state
  · simp [hbad]
  · rw [ite_eq_right hbad]
    have hdim : constraint.coefficients.val.length = state.val.length := by
      simpa [alloc.vec.Vec.len, Slice.len] using hbad
    apply WP.spec_bind (coefficient_frame_loop_spec state updated constraint.coefficients B hdim hc.1 hlen hulen)
    intro linear hlinear
    refine spec_mono (remainder_frame_loop_spec updated constraint.remainder linear hulen) ?_
    intro unchanged hunchanged htrue
    obtain ⟨hlinearTrue, hfree⟩ := hunchanged htrue
    exact ⟨hdim, hlinear hlinearTrue, hfree⟩

theorem expression_frame (expression : Expression) (updated : List Std.Usize)
    (hwf : ScalarExprWF expression)
    (hfree : ∀ coordinate ∈ updated, PolicyExpression.CoordinateFree coordinate expression)
    (before after : Std.Usize → ℚ) (hframe : ∀ coordinate, coordinate ∉ updated → after coordinate = before coordinate) :
    (absScalarExpr id expression hwf).eval after = (absScalarExpr id expression hwf).eval before := by
  induction expression with
  | Const q => rfl
  | Input i =>
    have hi : i ∉ updated := by
      intro hmem
      exact hfree i hmem rfl
    exact hframe i hi
  | Neg a ih | Round mode quantum a ih =>
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval]
    congr 1
    first | exact ih hwf (fun i hi => hfree i hi) | exact ih hwf.2 (fun i hi => hfree i hi)
  | Add a b iha ihb | Mul a b iha ihb | Least a b iha ihb | Greatest a b iha ihb =>
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval,
      iha hwf.1 (fun i hi => (hfree i hi).1), ihb hwf.2 (fun i hi => (hfree i hi).2)]
  | DivOr a b o iha ihb iho =>
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval,
      iha hwf.1 (fun i hi => (hfree i hi).1), ihb hwf.2.1 (fun i hi => (hfree i hi).2.1),
      iho hwf.2.2 (fun i hi => (hfree i hi).2.2)]
  | IfLe a b y n iha ihb ihy ihn =>
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval,
      iha hwf.1 (fun i hi => (hfree i hi).1), ihb hwf.2.1 (fun i hi => (hfree i hi).2.1),
      ihy hwf.2.2.1 (fun i hi => (hfree i hi).2.2.1), ihn hwf.2.2.2 (fun i hi => (hfree i hi).2.2.2)]

theorem constraint_frame (state updated : Slice Std.Usize) (constraint : policy_invariant.StateConstraint)
    (B : Nat) (hc : ConstraintResources constraint B) (hunchanged : ConstraintFrame state updated constraint)
    (before after : Std.Usize → ℚ) (hframe : ∀ coordinate, coordinate ∉ updated.val → after coordinate = before coordinate) :
    constraintValue state.val constraint after = constraintValue state.val constraint before := by
  unfold constraintValue
  congr 1
  · simp only [expressionValue, dite_eq_left hc.2]
    exact expression_frame constraint.remainder updated.val hc.2 hunchanged.2.2 before after hframe
  · unfold linearPrefix
    apply Finset.sum_congr rfl
    intro j hj
    have hi : j < state.val.length := Finset.mem_range.mp hj
    rw [List.getD_eq_getElem _ _ hi]
    by_cases hmem : state.val[j]'hi ∈ updated.val
    · have hzero := hunchanged.2.1 j hi hi hmem
      simp only [coefficientAt, hzero, zero_mul]
    · rw [hframe _ hmem]

def UnboundedThrough (state : Slice Std.Usize) (bounds : Slice (opt.Opt policy_interval.ScalarInterval))
    (count : Nat) : Prop :=
  ∀ (j : Nat) (hj : j < state.val.length), j < count →
    ∃ hi : (state.val[j]'hj).val < bounds.val.length,
      bounds.val[(state.val[j]'hj).val]'hi = .None

/-- The source program cannot impose a finite box on its own changing cash or inventory
coordinates. Conditional bounds are instead discharged by implication proofs. -/
theorem state_bounds_unbounded_spec (state : Slice Std.Usize)
    (bounds : Slice (opt.Opt policy_interval.ScalarInterval)) (hlen : state.val.length < Usize.max) :
    policy_invariant.state_bounds_unbounded state bounds ⦃ valid =>
      valid = true → UnboundedThrough state bounds state.val.length ⦄ := by
  unfold policy_invariant.state_bounds_unbounded policy_invariant.state_bounds_unbounded_loop
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool => state.val.length - s.1.val)
    (inv := fun s : Std.Usize × Bool => s.1.val ≤ state.val.length ∧
      (s.2 = true → UnboundedThrough state bounds s.1.val))
  · rintro ⟨i, valid⟩ ⟨hile, hthrough⟩
    dsimp only at *
    unfold policy_invariant.state_bounds_unbounded_loop.body
    by_cases hlt : i < Slice.len state
    · rw [ite_eq_left hlt]
      have hi : i.val < state.val.length := by simpa [Slice.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec state i hi)]
        simp only [ok_bind]
        have hstep : (if state.val[i.val]'hi >= Slice.len bounds then ok false else do
              let bound ← Slice.index_usize bounds (state.val[i.val]'hi)
              match bound with
              | .None => ok true
              | .Some _ => ok false) ⦃ next => next = true → UnboundedThrough state bounds (i.val + 1) ⦄ := by
          by_cases hout : state.val[i.val]'hi >= Slice.len bounds
          · simp [hout]
          · rw [ite_eq_right hout]
            have hib : (state.val[i.val]'hi).val < bounds.val.length := by
              have : ¬(state.val[i.val]'hi).val ≥ bounds.val.length := by simpa [Slice.len] using hout
              omega
            rw [eq_ok_of_spec_eq (Slice.index_usize_spec bounds _ hib)]
            simp only [ok_bind]
            cases hbound : bounds.val[(state.val[i.val]'hi).val]'hib with
            | Some interval => simp
            | None =>
              rw [spec_ok]
              intro _ j hj hji
              by_cases heq : j = i.val
              · subst j
                exact ⟨hib, hbound⟩
              · exact hthrough rfl j hj (by omega)
        apply WP.spec_bind hstep
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro i1 hi1
        have hi1v : i1.val = i.val + 1 := by simpa using hi1
        rw [spec_ok]
        dsimp only
        exact ⟨⟨by omega, by simpa only [hi1v] using hnext⟩, by omega⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = state.val.length := by
        have : ¬i.val < state.val.length := by simpa [Slice.len] using hlt
        omega
      simpa only [hend] using hthrough
  · simp [UnboundedThrough]

theorem constraint_clone_eq (constraint : policy_invariant.StateConstraint) :
    policy_invariant.StateConstraint.Insts.CoreCloneClone.clone constraint = ok constraint := by
  unfold policy_invariant.StateConstraint.Insts.CoreCloneClone.clone
  rw [vector_clone_eq num.Q.Insts.CoreCloneClone constraint.coefficients (fun q _ => q_clone_eq q)]
  simp [expression_clone_eq]

def StatePredicate (state : List Std.Usize) (constraint : policy_invariant.StateConstraint) : Prop :=
  constraint.coefficients.val.length = state.length ∧ StateExpression state constraint.remainder

theorem invariant_constraints_loop_spec (state : alloc.vec.Vec Std.Usize)
    (invariants : alloc.vec.Vec policy_invariant.StateConstraint)
    (hslen : state.val.length < Usize.max) (hilen : invariants.val.length < Usize.max) :
    policy_invariant.invariant_constraints_loop1 state invariants 0#usize true ⦃ valid =>
      valid = true → ∀ constraint ∈ invariants.val, StatePredicate state.val constraint ⦄ := by
  unfold policy_invariant.invariant_constraints_loop1
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool => invariants.val.length - s.1.val)
    (inv := fun s : Std.Usize × Bool => s.1.val ≤ invariants.val.length ∧
      (s.2 = true → ∀ (j : Nat) (hj : j < invariants.val.length), j < s.1.val →
        StatePredicate state.val (invariants.val[j]'hj)))
  · rintro ⟨i, valid⟩ ⟨hile, hthrough⟩
    dsimp only at *
    unfold policy_invariant.invariant_constraints_loop1.body
    by_cases hlt : i < alloc.vec.Vec.len invariants
    · rw [ite_eq_left hlt]
      have hi : i.val < invariants.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [alloc.vec.Vec.index_slice_index,
          eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec invariants i hi)]
        simp only [ok_bind]
        apply WP.spec_bind (state_expression_spec (invariants.val[i.val]'hi).remainder
          (alloc.vec.Vec.deref state) (by simpa [alloc.vec.Vec.deref] using hslen))
        intro observable hobservable
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro i1 hi1
        have hi1v : i1.val = i.val + 1 := by simpa using hi1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro hvalid j hj hji
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
        by_cases heq : j = i.val
        · subst j
          refine ⟨?_, ?_⟩
          · simpa [alloc.vec.Vec.len] using congrArg UScalar.val hvalid.1
          · simpa [alloc.vec.Vec.deref] using hobservable.mp hvalid.2
        · exact hthrough rfl j hj (by omega)
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = invariants.val.length := by
        have : ¬i.val < invariants.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro hvalid constraint hmember
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmember
      exact hthrough hvalid j hj (by omega)
  · simp

def InitialPredicate (dimension : Std.Usize) (state : List Std.Usize)
    (constraint : policy_invariant.StateConstraint) : Prop :=
  constraint.coefficients.val.length = state.length ∧ ExpressionInDimension dimension constraint.remainder

theorem initial_constraints_loop_spec (dimension : Std.Usize) (state : alloc.vec.Vec Std.Usize)
    (initial : alloc.vec.Vec policy_invariant.StateConstraint) (hlen : initial.val.length < Usize.max) :
    policy_invariant.invariant_constraints_loop0 dimension state initial 0#usize true ⦃ valid =>
      valid = true → ∀ constraint ∈ initial.val, InitialPredicate dimension state.val constraint ⦄ := by
  unfold policy_invariant.invariant_constraints_loop0
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool => initial.val.length - s.1.val)
    (inv := fun s : Std.Usize × Bool => s.1.val ≤ initial.val.length ∧
      (s.2 = true → ∀ (j : Nat) (hj : j < initial.val.length), j < s.1.val →
        InitialPredicate dimension state.val (initial.val[j]'hj)))
  · rintro ⟨i, valid⟩ ⟨hile, hthrough⟩
    dsimp only at *
    unfold policy_invariant.invariant_constraints_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len initial
    · rw [ite_eq_left hlt]
      have hi : i.val < initial.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        rw [alloc.vec.Vec.index_slice_index,
          eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec initial i hi)]
        simp only [ok_bind]
        apply WP.spec_bind (expression_in_dimension_spec (initial.val[i.val]'hi).remainder dimension)
        intro indices hindices
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro i1 hi1
        have hi1v : i1.val = i.val + 1 := by simpa using hi1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro hvalid j hj hji
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
        by_cases heq : j = i.val
        · subst j
          exact ⟨by simpa [alloc.vec.Vec.len] using congrArg UScalar.val hvalid.1, hindices.mp hvalid.2⟩
        · exact hthrough rfl j hj (by omega)
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = initial.val.length := by
        have : ¬i.val < initial.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro hvalid constraint hmember
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmember
      exact hthrough hvalid j hj (by omega)
  · simp

def wealthFloor (program : policy_invariant.InvariantProgram) (floor : num.Q) : policy_invariant.StateConstraint :=
  ⟨program.wealth.coefficients, .Add program.wealth.remainder (.Neg (.Const floor))⟩

def ConstraintSetResult (program : policy_invariant.InvariantProgram) (witness : policy_invariant.InvariantWitness) :
    opt.Opt (alloc.vec.Vec policy_invariant.StateConstraint) → Prop
  | .None => True
  | .Some invariants =>
      StatePrefix program.dimension (alloc.vec.Vec.deref program.state) program.state.val.length ∧
      (∀ constraint ∈ program.initial.val, InitialPredicate program.dimension program.state.val constraint) ∧
      program.bounds.val.length = program.dimension.val ∧
      UnboundedThrough (alloc.vec.Vec.deref program.state) (alloc.vec.Vec.deref program.bounds) program.state.val.length ∧
      0 < absQ witness.positive_wealth_floor ∧
      invariants.val = witness.invariants.val ++ [wealthFloor program witness.positive_wealth_floor] ∧
      ∀ constraint ∈ invariants.val, StatePredicate program.state.val constraint

/-- The verifier adds the source-owned wealth floor itself and checks every candidate
predicate is a function only of the current state, never a future outcome coordinate. -/
theorem invariant_constraints_spec (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (hfloor : QWF witness.positive_wealth_floor)
    (hslen : program.state.val.length < Usize.max) (hilen : witness.invariants.val.length + 1 < Usize.max)
    (hinitiallen : program.initial.val.length < Usize.max) :
    policy_invariant.invariant_constraints program witness ⦃ result => ConstraintSetResult program witness result ⦄ := by
  unfold policy_invariant.invariant_constraints
  apply WP.spec_bind (state_indices_valid_spec program.dimension (alloc.vec.Vec.deref program.state)
    (by simpa [alloc.vec.Vec.deref] using hslen))
  intro validState hvalidState
  cases validState with
  | false => simp [ConstraintSetResult]
  | true =>
    simp only [↓reduceIte]
    by_cases hbadBounds : alloc.vec.Vec.len program.bounds != program.dimension
    · simp [hbadBounds, ConstraintSetResult]
    · rw [ite_eq_right hbadBounds]
      have hb : program.bounds.val.length = program.dimension.val := by
        simpa [alloc.vec.Vec.len] using hbadBounds
      apply WP.spec_bind (state_bounds_unbounded_spec (alloc.vec.Vec.deref program.state)
        (alloc.vec.Vec.deref program.bounds) (by simpa [alloc.vec.Vec.deref] using hslen))
      intro unbounded hunbounded
      cases unbounded with
      | false => simp [ConstraintSetResult]
      | true =>
        simp only [↓reduceIte]
        apply WP.spec_bind (q_is_positive_spec witness.positive_wealth_floor hfloor)
        intro positive hpositive
        cases positive with
        | false => simp [ConstraintSetResult]
        | true =>
          simp only [↓reduceIte]
          by_cases hbadWealth : alloc.vec.Vec.len program.wealth.coefficients != alloc.vec.Vec.len program.state
          · simp [hbadWealth, ConstraintSetResult]
          · rw [ite_eq_right hbadWealth]
            apply WP.spec_bind (state_expression_spec program.wealth.remainder (alloc.vec.Vec.deref program.state)
              (by simpa [alloc.vec.Vec.deref] using hslen))
            intro observable hobservable
            cases observable with
            | false => simp [ConstraintSetResult]
            | true =>
              simp only [↓reduceIte]
              apply WP.spec_bind (initial_constraints_loop_spec program.dimension program.state program.initial hinitiallen)
              intro initialValid hinitialValid
              cases initialValid with
              | false => simp [ConstraintSetResult]
              | true =>
                simp only [↓reduceIte]
                rw [vector_clone_eq policy_invariant.StateConstraint.Insts.CoreCloneClone witness.invariants
                  (fun constraint _ => constraint_clone_eq constraint)]
                simp only [ok_bind]
                rw [vector_clone_eq num.Q.Insts.CoreCloneClone program.wealth.coefficients (fun q _ => q_clone_eq q)]
                simp only [ok_bind, constant_expression_eq, subtract_expression_eq]
                apply WP.spec_bind (alloc.vec.Vec.push_spec witness.invariants
                  (wealthFloor program witness.positive_wealth_floor) (by omega))
                intro invariants hinvariants
                apply WP.spec_bind (invariant_constraints_loop_spec program.state invariants hslen
                  (by simpa [hinvariants] using hilen))
                intro valid hvalid
                cases valid with
                | false => simp [ConstraintSetResult]
                | true =>
                  simp only [↓reduceIte, spec_ok, ConstraintSetResult]
                  exact ⟨by simpa [alloc.vec.Vec.deref] using hvalidState.mp rfl, hinitialValid rfl, hb,
                    by simpa [alloc.vec.Vec.deref] using hunbounded rfl,
                    hpositive.mp rfl, hinvariants, hvalid rfl⟩

theorem append_constraints_spec (out : alloc.vec.Vec policy_invariant.StateConstraint)
    (added : Slice policy_invariant.StateConstraint) (hlen : out.val.length + added.val.length < Usize.max) :
    policy_invariant.append_constraints out added ⦃ output => output.val = out.val ++ added.val ⦄ := by
  unfold policy_invariant.append_constraints policy_invariant.append_constraints_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize => added.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec policy_invariant.StateConstraint × Std.Usize => s.2.val ≤ added.val.length ∧
      s.1.val = out.val ++ added.val.take s.2.val)
  · rintro ⟨current, i⟩ ⟨hile, hcurrent⟩
    dsimp only at *
    unfold policy_invariant.append_constraints_loop.body
    by_cases hlt : i < Slice.len added
    · rw [ite_eq_left hlt]
      have hi : i.val < added.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec added i hi)]
      simp only [ok_bind, constraint_clone_eq, policy_invariant.append_constraint]
      have hcurrentlen : current.val.length = out.val.length + i.val := by simp [hcurrent, Nat.min_eq_left hile]
      apply WP.spec_bind (alloc.vec.Vec.push_spec current (added.val[i.val]'hi) (by omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro i1 hi1
      have hi1v : i1.val = i.val + 1 := by simpa using hi1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hnext, hcurrent, hi1v, List.take_succ_eq_append_getElem hi, List.append_assoc]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = added.val.length := by
        have : ¬i.val < added.val.length := by simpa [Slice.len] using hlt
        omega
      simpa [hend] using hcurrent
  · simp

def InitialClaimsResult (program : policy_invariant.InvariantProgram) (witness : policy_invariant.InvariantWitness) :
    opt.Opt policy_invariant.InvariantClaimGroup → Prop
  | .None => True
  | .Some group => ConstraintSetResult program witness (.Some group.targets) ∧
      group.premises.val = program.initial.val ++ program.premises.val ∧ group.bounds = program.bounds

/-- The complete original source initial relation and structural premises are retained.
No initial valuation is substituted for an unobserved coordinate or imposed as a future cap. -/
theorem initial_claims_spec (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (hfloor : QWF witness.positive_wealth_floor)
    (hslen : program.state.val.length < Usize.max) (hilen : witness.invariants.val.length + 1 < Usize.max)
    (hpremises : program.initial.val.length + program.premises.val.length < Usize.max) :
    policy_invariant.initial_claims program witness ⦃ result => InitialClaimsResult program witness result ⦄ := by
  unfold policy_invariant.initial_claims
  apply WP.spec_bind (invariant_constraints_spec program witness hfloor hslen hilen (by omega))
  intro invariants hinvariants
  cases invariants with
  | None => simp [InitialClaimsResult]
  | Some invariants =>
    rw [vector_clone_eq policy_invariant.StateConstraint.Insts.CoreCloneClone program.initial
      (fun constraint _ => constraint_clone_eq constraint)]
    simp only [ok_bind]
    apply WP.spec_bind (append_constraints_spec program.initial (alloc.vec.Vec.deref program.premises)
      (by simpa [alloc.vec.Vec.deref] using hpremises))
    intro premises hpremises
    rw [vector_clone_eq (opt.Opt.Insts.CoreCloneClone policy_interval.ScalarInterval.Insts.CoreCloneClone)
      program.bounds (fun bound _ => bound_clone_eq bound)]
    simp only [ok_bind, spec_ok, InitialClaimsResult]
    exact ⟨hinvariants, by simpa [alloc.vec.Vec.deref] using hpremises, by trivial⟩

def ConstraintsHold (state : List Std.Usize) (constraints : List policy_invariant.StateConstraint)
    (env : Std.Usize → ℚ) : Prop :=
  ∀ constraint ∈ constraints, 0 ≤ constraintValue state constraint env

theorem wealth_floor_value (program : policy_invariant.InvariantProgram) (floor : num.Q)
    (hw : ScalarExprWF program.wealth.remainder) (hf : QWF floor) (env : Std.Usize → ℚ) :
    constraintValue program.state.val (wealthFloor program floor) env =
      constraintValue program.state.val program.wealth env - absQ floor := by
  have hrem := represents_subtract program.wealth.remainder (.Const floor)
    (expressionValue program.wealth.remainder) (fun _ => absQ floor)
    (expression_represents _ hw) (show Represents (.Const floor) (fun _ => absQ floor) from ⟨hf, fun _ => rfl⟩)
  unfold constraintValue
  have hvalue := represents_value _ _ hrem env
  change expressionValue (.Add program.wealth.remainder (.Neg (.Const floor))) env +
      linearPrefix program.state.val (coefficientAt program.wealth) program.state.val.length env = _
  rw [hvalue]
  ring

theorem constraint_set_positive_wealth (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (invariants : alloc.vec.Vec policy_invariant.StateConstraint)
    (hresult : ConstraintSetResult program witness (.Some invariants))
    (hw : ScalarExprWF program.wealth.remainder) (hf : QWF witness.positive_wealth_floor)
    (env : Std.Usize → ℚ) (hholds : ConstraintsHold program.state.val invariants.val env) :
    0 < constraintValue program.state.val program.wealth env := by
  have hmember : wealthFloor program witness.positive_wealth_floor ∈ invariants.val := by
    rw [hresult.2.2.2.2.2.1]
    simp
  have hfloor := hholds _ hmember
  rw [wealth_floor_value program witness.positive_wealth_floor hw hf env] at hfloor
  have hpositive := hresult.2.2.2.2.1
  linarith

/-- Initial claims hold on every valuation of the complete source initial relation,
with future outcomes free wherever the governing sources leave them free. -/
theorem initial_group_established (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (group : policy_invariant.InvariantClaimGroup)
    (hinitial : InitialClaimsResult program witness (.Some group))
    (hgroup : GroupThrough (alloc.vec.Vec.deref program.state) group group.targets.val.length)
    (env : Std.Usize → ℚ) (hbox : PolicyInterval.BoxContains (alloc.vec.Vec.deref program.bounds) env)
    (hsource : ConstraintsHold program.state.val program.initial.val env)
    (hstructural : ConstraintsHold program.state.val program.premises.val env) :
    ConstraintsHold program.state.val group.targets.val env := by
  intro constraint hmember
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmember
  have htarget := hgroup j hj hj
  have hproved := htarget env (by simpa only [hinitial.2.2] using hbox) (by
    intro k hk
    have hmember : constraintAt (alloc.vec.Vec.deref group.premises) k ∈ group.premises.val := by
      unfold constraintAt
      rw [List.getD_eq_getElem _ _ hk]
      simp [alloc.vec.Vec.deref]
    rw [hinitial.2.1] at hmember
    rcases List.mem_append.mp hmember with hi | hs
    · simpa [alloc.vec.Vec.deref] using hsource _ hi
    · simpa [alloc.vec.Vec.deref] using hstructural _ hs)
  simpa [alloc.vec.Vec.deref] using hproved

end SemArb.Realization.PolicyInvariantProgram
