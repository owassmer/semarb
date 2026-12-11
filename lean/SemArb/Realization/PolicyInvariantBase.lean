import SemArb.Realization.PolicyOperator
import SemArb.Realization.SparseStructure

/-!
# Invariants of the source event relation

Cash, positions and clocks retain their original domains. A proof splits an already
bounded source interval into two covering halves; it never clips an unbounded state.
The certificate supplies nonnegative implication multipliers, while the source program
determines the initial, successor, cash-prefix and strictly positive wealth obligations.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace SemArb.Realization.PolicyInvariant

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.LinearKernel SemArb.Realization.GrowthLinear SemArb.Realization.Sparse
open scoped BigOperators

/-- Every input of a state predicate must be available in the state being acted on. -/
def StateExpression (state : List Std.Usize) : Expression → Prop
  | .Const _ => True
  | .Input i => i ∈ state
  | .Neg a | .Round _ _ a => StateExpression state a
  | .Add a b | .Mul a b | .Least a b | .Greatest a b =>
      StateExpression state a ∧ StateExpression state b
  | .DivOr a b o => StateExpression state a ∧ StateExpression state b ∧ StateExpression state o
  | .IfLe a b y n => StateExpression state a ∧ StateExpression state b ∧
      StateExpression state y ∧ StateExpression state n

theorem contains_index_spec (indices : Slice Std.Usize) (index : Std.Usize)
    (hlen : indices.val.length < Usize.max) :
    policy_invariant.contains_index indices index ⦃ found => found = true ↔ index ∈ indices.val ⦄ := by
  unfold policy_invariant.contains_index policy_invariant.contains_index_loop
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool => indices.val.length - s.1.val)
    (inv := fun s : Std.Usize × Bool => s.1.val ≤ indices.val.length ∧
      (s.2 = true ↔ index ∈ indices.val.take s.1.val))
  · rintro ⟨i, found⟩ ⟨hile, hfound⟩
    dsimp only at *
    unfold policy_invariant.contains_index_loop.body
    by_cases hlt : i < Slice.len indices
    · rw [ite_eq_left hlt]
      have hi : i.val < indices.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec indices i hi)]
      simp only [ok_bind]
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro next hnext
      have hnextv : next.val = i.val + 1 := by simpa using hnext
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hnextv, List.take_succ_eq_append_getElem hi]
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_append, List.mem_singleton, hfound]
      exact or_congr Iff.rfl eq_comm
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = indices.val.length := by
        have : ¬i.val < indices.val.length := by simpa [Slice.len] using hlt
        omega
      simpa [hend] using hfound
  · simp

theorem state_expression_spec (expression : Expression) (state : Slice Std.Usize)
    (hlen : state.val.length < Usize.max) :
    policy_invariant.state_expression expression state ⦃ valid =>
      valid = true ↔ StateExpression state.val expression ⦄ := by
  induction expression with
  | Const q => simp [policy_invariant.state_expression, StateExpression]
  | Input i => simpa only [policy_invariant.state_expression, StateExpression] using contains_index_spec state i hlen
  | Neg a ih | Round mode quantum a ih =>
    simpa only [policy_invariant.state_expression, StateExpression] using ih
  | Add a b iha ihb | Mul a b iha ihb | Least a b iha ihb | Greatest a b iha ihb =>
    rw [policy_invariant.state_expression]
    apply WP.spec_bind iha
    intro valid hvalid
    cases valid with
    | false => simp_all [StateExpression]
    | true => simpa [StateExpression, hvalid.mp rfl] using ihb
  | DivOr a b o iha ihb iho =>
    rw [policy_invariant.state_expression]
    apply WP.spec_bind iha
    intro validA hA
    cases validA with
    | false => simp_all [StateExpression]
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind ihb
      intro validB hB
      cases validB with
      | false => simp_all [StateExpression]
      | true => simpa [StateExpression, hA.mp rfl, hB.mp rfl] using iho
  | IfLe a b y n iha ihb ihy ihn =>
    rw [policy_invariant.state_expression]
    apply WP.spec_bind iha
    intro validA hA
    cases validA with
    | false => simp_all [StateExpression]
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind ihb
      intro validB hB
      cases validB with
      | false => simp_all [StateExpression]
      | true =>
        simp only [↓reduceIte]
        apply WP.spec_bind ihy
        intro validY hY
        cases validY with
        | false => simp_all [StateExpression]
        | true => simpa [StateExpression, hA.mp rfl, hB.mp rfl, hY.mp rfl] using ihn

/-- No future fill, settlement or release coordinate can change a valid state predicate. -/
theorem state_expression_nonanticipating (expression : Expression) (state : List Std.Usize)
    (hwf : ScalarExprWF expression) (hs : StateExpression state expression)
    (left right : Std.Usize → ℚ) (hagree : ∀ i ∈ state, left i = right i) :
    (absScalarExpr id expression hwf).eval left =
      (absScalarExpr id expression hwf).eval right := by
  induction expression with
  | Const q => rfl
  | Input i => exact hagree i hs
  | Add a b iha ihb | Mul a b iha ihb | Least a b iha ihb | Greatest a b iha ihb =>
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval,
      iha hwf.1 hs.1, ihb hwf.2 hs.2]
  | Neg a ih =>
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, ih hwf hs]
  | DivOr a b o iha ihb iho =>
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval,
      iha hwf.1 hs.1, ihb hwf.2.1 hs.2.1, iho hwf.2.2 hs.2.2]
  | IfLe a b y n iha ihb ihy ihn =>
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval,
      iha hwf.1 hs.1, ihb hwf.2.1 hs.2.1,
      ihy hwf.2.2.1 hs.2.2.1, ihn hwf.2.2.2 hs.2.2.2]
  | Round mode quantum a ih =>
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, ih hwf.2 hs]

/-- The dual only adds consequences of premises that hold in the original world. -/
theorem nonnegative_dual_implication {J : Type*} (indices : Finset J)
    (multipliers premises : J → ℚ) (target : ℚ)
    (hm : ∀ j ∈ indices, 0 ≤ multipliers j)
    (hp : ∀ j ∈ indices, 0 ≤ premises j)
    (hr : 0 ≤ target - ∑ j ∈ indices, multipliers j * premises j) :
    0 ≤ target := by
  have hsum : 0 ≤ ∑ j ∈ indices, multipliers j * premises j :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hm j hj) (hp j hj)
  linarith

/-- Both halves include the split boundary and together retain every original valuation. -/
theorem covering_halves {lower split upper value : ℚ}
    (h : PolicyInterval.Between lower upper value) :
    PolicyInterval.Between lower split value ∨ PolicyInterval.Between split upper value := by
  by_cases hside : value ≤ split
  · exact Or.inl ⟨h.1, hside⟩
  · exact Or.inr ⟨le_of_lt (lt_of_not_ge hside), h.2⟩

theorem vector_clone_eq {T : Type} (inst : core.clone.Clone T) (values : alloc.vec.Vec T)
    (hclone : ∀ value ∈ values.val, inst.clone value = ok value) :
    alloc.vec.CloneVec.clone inst values = ok values := by
  have hs : Slice.clone inst.clone values.slice = ok values.slice := by
    exact eq_ok_of_spec_eq (spec_mono (Slice.clone_spec hclone) (fun _ heq => heq.symm))
  unfold alloc.vec.CloneVec.clone
  rw [hs]
  simp

theorem vector_index_mut_eq {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i =
      ok (v.val[i.val]'hi, v.set i) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  obtain ⟨⟨value, back⟩, hresult, hvalue, hback⟩ :=
    exists_ok_of_spec (alloc.vec.Vec.index_mut_usize_spec v i hi)
  rw [hresult, hvalue, hback]

abbrev Bound := opt.Opt policy_interval.ScalarInterval

theorem bound_clone_eq (bound : Bound) :
    opt.Opt.Insts.CoreCloneClone.clone policy_interval.ScalarInterval.Insts.CoreCloneClone bound =
      ok bound := by
  cases bound <;> simp [opt.Opt.Insts.CoreCloneClone.clone,
    policy_interval.ScalarInterval.Insts.CoreCloneClone.clone, q_clone_eq]

theorem split_bounds_copy_spec (bounds : Slice Bound) (hlen : bounds.val.length < Usize.max) :
    policy_invariant.split_bounds_loop bounds (alloc.vec.Vec.new Bound) 0#usize ⦃ output =>
      output.val = bounds.val ⦄ := by
  unfold policy_invariant.split_bounds_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Bound × Std.Usize => bounds.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec Bound × Std.Usize => s.2.val ≤ bounds.val.length ∧
      s.1.val = bounds.val.take s.2.val)
  · rintro ⟨out, i⟩ ⟨hile, hout⟩
    dsimp only at *
    unfold policy_invariant.split_bounds_loop.body
    by_cases hlt : i < Slice.len bounds
    · rw [ite_eq_left hlt]
      have hi : i.val < bounds.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec bounds i hi)]
      simp only [ok_bind, bound_clone_eq]
      have hol : out.val.length = i.val := by simp [hout, Nat.min_eq_left hile]
      apply WP.spec_bind (alloc.vec.Vec.push_spec out _ (by omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro i1 hi1
      have hi1v : i1.val = i.val + 1 := by simpa using hi1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hnext, hout, hi1v, List.take_succ_eq_append_getElem hi]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = bounds.val.length := by
        have : ¬i.val < bounds.val.length := by simpa [Slice.len] using hlt
        omega
      simpa [hend] using hout
  · simp [alloc.vec.Vec.new]

def splitInterval (interval : policy_interval.ScalarInterval) (point : num.Q) (lower : Bool) :
    policy_interval.ScalarInterval :=
  if lower then ⟨interval.lower, point⟩ else ⟨point, interval.upper⟩

private def splitUpdate (bounds : Slice Bound) (coordinate : Std.Usize) (point : num.Q)
    (lower : Bool) (interval : policy_interval.ScalarInterval) : Result (opt.Opt (alloc.vec.Vec Bound)) := do
  let out ← policy_invariant.split_bounds_loop bounds (alloc.vec.Vec.new Bound) 0#usize
  let (left, right) ← if lower then do
      let left ← num.Q.Insts.CoreCloneClone.clone interval.lower
      let right ← num.Q.Insts.CoreCloneClone.clone point
      ok (left, right)
    else do
      let left ← num.Q.Insts.CoreCloneClone.clone point
      let right ← num.Q.Insts.CoreCloneClone.clone interval.upper
      ok (left, right)
  let (_, back) ← alloc.vec.Vec.index_mut_usize out coordinate
  ok (.Some (back (.Some ⟨left, right⟩)))

private theorem bind_pair_spec {A B C : Type} {command : Result (A × B)}
    {next : A → B → Result C} {before : A × B → Prop} {after : C → Prop}
    (hcommand : command ⦃ before ⦄) (hnext : ∀ a b, before (a, b) → next a b ⦃ after ⦄) :
    (do let (a, b) ← command; next a b) ⦃ after ⦄ :=
  WP.spec_bind hcommand (fun ⟨a, b⟩ hab => hnext a b hab)

theorem split_update_spec (bounds : Slice Bound) (coordinate : Std.Usize) (point : num.Q)
    (lower : Bool) (interval : policy_interval.ScalarInterval)
    (hlen : bounds.val.length < Usize.max) (hi : coordinate.val < bounds.val.length) :
    splitUpdate bounds coordinate point lower interval ⦃ result =>
      ∃ out, result = .Some out ∧
        out.val = bounds.val.set coordinate.val (.Some (splitInterval interval point lower)) ⦄ := by
  unfold splitUpdate
  apply WP.spec_bind (split_bounds_copy_spec bounds hlen)
  intro out hout
  have hindex : coordinate.val < out.val.length := by simpa [hout] using hi
  cases lower <;> simp only [Bool.false_eq_true, ↓reduceIte, q_clone_eq, ok_bind]
  all_goals
    apply bind_pair_spec (alloc.vec.Vec.index_mut_usize_spec out coordinate hindex)
    intro value back hback
    rw [spec_ok]
    exact ⟨_, rfl, by rw [hback.2]; simp [alloc.vec.Vec.set_val_eq, hout, splitInterval]⟩

def SplitResult (bounds : Slice Bound) (coordinate : Std.Usize) (point : num.Q) (lower : Bool) :
    opt.Opt (alloc.vec.Vec Bound) → Prop
  | .None => True
  | .Some out => ∃ (hi : coordinate.val < bounds.val.length) (interval : policy_interval.ScalarInterval),
      bounds.val[coordinate.val]'hi = .Some interval ∧
      PolicyInterval.Between (absQ interval.lower) (absQ interval.upper) (absQ point) ∧
      out.val = bounds.val.set coordinate.val (.Some (splitInterval interval point lower))

/-- An accepted split preserves every coordinate except the one original bounded interval,
and replaces that interval by exactly the requested complete half. -/
theorem split_bounds_spec (bounds : Slice Bound) (coordinate : Std.Usize) (point : num.Q)
    (lower : Bool) (B : Nat) (hlen : bounds.val.length < Usize.max)
    (hb : PolicyInterval.BoundsRepresentation bounds B)
    (hp : QWF point) (hps : qLimbs point ≤ B) (hcap : 2 * B < Usize.max) :
    policy_invariant.split_bounds bounds coordinate point lower ⦃ result =>
      SplitResult bounds coordinate point lower result ⦄ := by
  unfold policy_invariant.split_bounds
  by_cases houtside : coordinate >= Slice.len bounds
  · simp [houtside, SplitResult]
  · rw [ite_eq_right houtside]
    have hi : coordinate.val < bounds.val.length := by
      have : ¬ coordinate.val ≥ bounds.val.length := by simpa [Slice.len] using houtside
      omega
    rw [eq_ok_of_spec_eq (Slice.index_usize_spec bounds coordinate hi)]
    simp only [ok_bind, bound_clone_eq]
    have hrepresentation := hb (bounds.val[coordinate.val]'hi) (List.getElem_mem hi)
    generalize hentry : bounds.val[coordinate.val]'hi = entry
    cases entry with
    | None => simp [SplitResult]
    | Some interval =>
      have hr : PolicyInterval.IntervalRepresentation interval B := by
        simpa only [hentry] using hrepresentation
      apply WP.spec_bind (q_compare_spec point interval.lower hp hr.lower_wf
        (by have := hr.lower_size; omega))
      intro lowerCmp hlower
      cases lowerCmp <;> simp only [ok_bind]
      all_goals
        apply WP.spec_bind (q_compare_spec point interval.upper hp hr.upper_wf
          (by have := hr.upper_size; omega))
        intro upperCmp hupper
        cases upperCmp <;> simp only [ok_bind, Bool.true_or, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte]
      all_goals simp [SplitResult]
      all_goals
        change splitUpdate bounds coordinate point lower interval ⦃ result =>
          SplitResult bounds coordinate point lower result ⦄
        refine spec_mono (split_update_spec bounds coordinate point lower interval hlen hi) ?_
        intro result hresult
        rcases hresult with ⟨out, rfl, hout⟩
        refine ⟨hi, interval, hentry, ?_, hout⟩
        simp only [cmpRel] at hlower hupper
        constructor <;> linarith

def coefficientPrefix (first second : Nat → ℚ) (multiplier : ℚ) (count index : Nat) : ℚ :=
  if index < count then first index - multiplier * second index else first index

/-- The mutable coefficient loop subtracts precisely the nonnegative dual's linear part.
Its storage bound counts each subtraction once, including in a noncompact state space. -/
theorem subtract_coefficients_spec (state : Slice Std.Usize) (original premise : alloc.vec.Vec num.Q)
    (multiplier : num.Q) (A B : Nat) (first second : Nat → ℚ)
    (ho : VectorResult original state.val.length first A)
    (hp : VectorResult premise state.val.length second B)
    (hm : QWF multiplier) (hms : qLimbs multiplier ≤ B)
    (hlen : state.val.length < Usize.max) (hcap : 2 * (A + 2 * B) + 4 < Usize.max) :
    policy_invariant.implication_residual_loop0_loop0 state original premise multiplier 0#usize ⦃ result =>
      VectorResult result state.val.length (fun j => first j - absQ multiplier * second j) (A + 2 * B + 1) ⦄ := by
  unfold policy_invariant.implication_residual_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec num.Q × Std.Usize => state.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec num.Q × Std.Usize => s.2.val ≤ state.val.length ∧
      VectorResult s.1 state.val.length (coefficientPrefix first second (absQ multiplier) s.2.val)
        (A + 2 * B + 1) ∧
      ∀ k, k < state.val.length → s.2.val ≤ k →
        s.1.val.getD k .Zero = original.val.getD k .Zero)
  · rintro ⟨current, j⟩ ⟨hjle, hcurrent, htail⟩
    dsimp only at *
    unfold policy_invariant.implication_residual_loop0_loop0.body
    by_cases hlt : j < Slice.len state
    · rw [ite_eq_left hlt]
      have hj : j.val < state.val.length := by simpa [Slice.len] using hlt
      have hjp : j.val < premise.val.length := by rw [hp.1]; exact hj
      have hjc : j.val < current.val.length := by rw [hcurrent.1]; exact hj
      have hjo : j.val < original.val.length := by rw [ho.1]; exact hj
      have hsame : current.val[j.val]'hjc = original.val[j.val]'hjo := by
        simpa only [List.getD_eq_getElem _ _ hjc, List.getD_eq_getElem _ _ hjo] using htail j.val hj le_rfl
      have hq := ho.2.1 (original.val[j.val]'hjo) (by simp [alloc.vec.Vec.deref])
      have hqcurrent : QWF (current.val[j.val]'hjc) ∧ qLimbs (current.val[j.val]'hjc) ≤ A := by
        simpa only [hsame] using hq
      have hpq := hp.2.1 (premise.val[j.val]'hjp) (by simp [alloc.vec.Vec.deref])
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec premise j hjp)]
      simp only [ok_bind]
      apply WP.spec_bind (q_mul_spec multiplier _ hm hpq.1 (by have := hpq.2; omega))
      intro product ⟨hproduct, hproductwf, hproductsize⟩
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec current j hjc)]
      simp only [ok_bind]
      apply WP.spec_bind (q_sub_spec _ product hqcurrent.1 hproductwf
        (by have := hqcurrent.2; have := hpq.2; omega))
      intro value ⟨hvalue, hvaluewf, hvaluesize⟩
      rw [vector_index_mut_eq current j hjc]
      simp only [ok_bind]
      apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by simp; omega))
      intro next hnext
      have hnextv : next.val = j.val + 1 := by simpa using hnext
      have hvalueMeaning : absQ value = first j.val - absQ multiplier * second j.val := by
        rw [hvalue, hproduct, hsame, ← List.getD_eq_getElem _ _ hjo,
          ← List.getD_eq_getElem _ _ hjp, ho.2.2 j.val hj, hp.2.2 j.val hj]
      have hvalueBound : qLimbs value ≤ A + 2 * B + 1 := by
        have := hqcurrent.2; have := hpq.2; omega
      have hset := vectorResult_set current j value state.val.length (A + 2 * B + 1)
        (A + 2 * B + 1) _ hcurrent le_rfl hvaluewf hvalueBound
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · refine ⟨hset.1, hset.2.1, ?_⟩
        intro k hk
        rw [hset.2.2 k hk]
        by_cases hkj : j.val = k
        · subst k
          simp [hvalueMeaning, coefficientPrefix, hnextv]
        · simp only [hkj, ↓reduceIte, coefficientPrefix, hnextv]
          have hiff : k < j.val + 1 ↔ k < j.val := by omega
          simp only [hiff]
      · intro k hk hknext
        have hkcur : k < current.val.length := by rw [hcurrent.1]; exact hk
        have hkset : k < (current.set j value).val.length := by simpa [alloc.vec.Vec.set_val_eq] using hkcur
        have hne : j.val ≠ k := by omega
        rw [List.getD_eq_getElem _ _ hkset]
        simp only [alloc.vec.Vec.set_val_eq, List.getElem_set, hne, ↓reduceIte]
        simpa only [List.getD_eq_getElem _ _ hkcur] using htail k hk (by omega)
    · rw [ite_eq_right hlt, spec_ok]
      have hend : j.val = state.val.length := by
        have : ¬j.val < state.val.length := by simpa [Slice.len] using hlt
        omega
      refine ⟨hcurrent.1, hcurrent.2.1, ?_⟩
      intro k hk
      simpa [coefficientPrefix, hend, hk] using hcurrent.2.2 k hk
  · refine ⟨by simp, ?_, by simp⟩
    refine ⟨ho.1, ?_, ?_⟩
    · intro q hq
      exact ⟨(ho.2.1 q hq).1, le_trans (ho.2.1 q hq).2 (by omega)⟩
    · intro k hk
      simpa [coefficientPrefix] using ho.2.2 k hk

theorem scaled_eq (coefficient : num.Q) (expression : Expression) :
    policy_invariant.scaled coefficient expression = ok (.Mul (.Const coefficient) expression) := by
  simp [policy_invariant.scaled, constant_expression_eq, expression_clone_eq]

theorem represents_scaled (coefficient : num.Q) (expression : Expression)
    (f : (Std.Usize → ℚ) → ℚ) (hc : QWF coefficient) (he : Represents expression f) :
    Represents (.Mul (.Const coefficient) expression) (fun env => absQ coefficient * f env) := by
  obtain ⟨hwf, hvalue⟩ := he
  refine ⟨⟨hc, hwf⟩, ?_⟩
  intro env
  simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, hvalue env]

def linearPrefix (state : List Std.Usize) (coefficient : Nat → ℚ)
    (count : Nat) (env : Std.Usize → ℚ) : ℚ :=
  ∑ j ∈ Finset.range count, coefficient j * env (state.getD j 0#usize)

theorem linearPrefix_succ (state : List Std.Usize) (coefficient : Nat → ℚ)
    (count : Nat) (env : Std.Usize → ℚ) :
    linearPrefix state coefficient (count + 1) env = linearPrefix state coefficient count env +
      coefficient count * env (state.getD count 0#usize) := by
  simp [linearPrefix, Finset.sum_range_succ]

/-- Grammar-derived storage, counting each source expression once. This is a machine
workspace bound, not a bound on any financial state coordinate. -/
def expressionCost (inputLimbs : Nat) : Expression → Nat
  | .Const q => qLimbs q + 1
  | .Input _ => inputLimbs + 1
  | .Neg a => expressionCost inputLimbs a + 1
  | .Add a b | .Mul a b | .Least a b | .Greatest a b =>
      expressionCost inputLimbs a + expressionCost inputLimbs b + 1
  | .DivOr a b otherwise =>
      expressionCost inputLimbs a + expressionCost inputLimbs b + expressionCost inputLimbs otherwise + 2
  | .IfLe a b yes no => expressionCost inputLimbs a + expressionCost inputLimbs b +
      expressionCost inputLimbs yes + expressionCost inputLimbs no + 1
  | .Round _ quantum a => expressionCost inputLimbs a + 2 * posQLimbs quantum + 2

theorem expression_storage_bound (inputLimbs : Nat) (expression : Expression) :
    PolicyInterval.endpointLimbCap inputLimbs expression ≤ expressionCost inputLimbs expression ∧
    PolicyInterval.intervalLimbCap inputLimbs expression ≤ 2 * expressionCost inputLimbs expression + 10 := by
  induction expression <;>
    simp only [expressionCost, PolicyInterval.endpointLimbCap, PolicyInterval.intervalLimbCap] at * <;>
    omega

/-- The final construction omits only coefficients proved exactly zero; every surviving
coefficient remains attached to its original state coordinate. -/
theorem add_state_coefficients_spec (state : Slice Std.Usize) (coefficients : alloc.vec.Vec num.Q)
    (expression : Expression) (coefficient : Nat → ℚ) (value : (Std.Usize → ℚ) → ℚ) (B D E : Nat)
    (hc : VectorResult coefficients state.val.length coefficient B)
    (he : Represents expression value) (hcost : expressionCost D expression ≤ E)
    (hlen : state.val.length < Usize.max) :
    policy_invariant.implication_residual_loop1 state coefficients expression 0#usize ⦃ result =>
      Represents result (fun env => value env + linearPrefix state.val coefficient state.val.length env) ∧
      expressionCost D result ≤ E + state.val.length * (B + D + 4) ⦄ := by
  unfold policy_invariant.implication_residual_loop1
  apply loop.spec_decr_nat
    (measure := fun s : Expression × Std.Usize => state.val.length - s.2.val)
    (inv := fun s : Expression × Std.Usize => s.2.val ≤ state.val.length ∧
      Represents s.1 (fun env => value env + linearPrefix state.val coefficient s.2.val env) ∧
      expressionCost D s.1 ≤ E + s.2.val * (B + D + 4))
  · rintro ⟨current, i⟩ ⟨hile, hcurrent, hcurrentcost⟩
    dsimp only at *
    unfold policy_invariant.implication_residual_loop1.body
    by_cases hlt : i < Slice.len state
    · rw [ite_eq_left hlt]
      have hi : i.val < state.val.length := by simpa [Slice.len] using hlt
      have hic : i.val < coefficients.val.length := by rw [hc.1]; exact hi
      have hq := hc.2.1 (coefficients.val[i.val]'hic) (by simp [alloc.vec.Vec.deref])
      have hqvalue : absQ (coefficients.val[i.val]'hic) = coefficient i.val := by
        simpa only [List.getD_eq_getElem _ _ hic] using hc.2.2 i.val hi
      rw [alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec coefficients i hic)]
      simp only [ok_bind]
      apply WP.spec_bind (q_is_zero_spec _ hq.1)
      intro isZero hzero
      have hstep : (if isZero then ok current else do
          let coordinate ← Slice.index_usize state i
          let term ← policy_invariant.scaled (coefficients.val[i.val]'hic) (.Input coordinate)
          policy_operator.add_expression current term) ⦃ next =>
            Represents next (fun env => value env + linearPrefix state.val coefficient (i.val + 1) env) ∧
            expressionCost D next ≤ E + (i.val + 1) * (B + D + 4) ⦄ := by
        cases isZero with
        | true =>
          rw [ite_eq_left rfl, spec_ok]
          have hc0 : coefficient i.val = 0 := by rw [← hqvalue]; exact hzero.mp rfl
          refine ⟨represents_congr _ _ _ hcurrent ?_, ?_⟩
          · intro env
            simp [linearPrefix_succ, hc0]
          · simp only [Nat.add_mul, Nat.one_mul]
            omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [eq_ok_of_spec_eq (Slice.index_usize_spec state i hi)]
          simp only [ok_bind, scaled_eq, add_expression_eq, spec_ok]
          have hterm : Represents (.Mul (.Const (coefficients.val[i.val]'hic)) (.Input (state.val[i.val]'hi)))
              (fun env => coefficient i.val * env (state.val[i.val]'hi)) := by
            refine ⟨⟨hq.1, trivial⟩, ?_⟩
            intro env
            simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, hqvalue, id_eq]
          refine ⟨represents_congr _ _ _ (represents_add _ _ _ _ hcurrent hterm) ?_, ?_⟩
          · intro env
            rw [linearPrefix_succ, List.getD_eq_getElem _ _ hi]
            ring
          · simp only [expressionCost, Nat.add_mul, Nat.one_mul]
            have := hq.2
            omega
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
      simpa only [hend] using And.intro hcurrent hcurrentcost
  · exact ⟨by simp, represents_congr _ _ _ he (by intro env; simp [linearPrefix]), by simpa using hcost⟩

noncomputable def expressionValue (expression : Expression) (env : Std.Usize → ℚ) : ℚ := by
  classical
  exact if hwf : ScalarExprWF expression then (absScalarExpr id expression hwf).eval env else 0

theorem expression_represents (expression : Expression) (hwf : ScalarExprWF expression) :
    Represents expression (expressionValue expression) := by
  exact ⟨hwf, fun env => by simp [expressionValue, hwf]⟩

def ConstraintResources (constraint : policy_invariant.StateConstraint) (B : Nat) : Prop :=
  SliceWF (alloc.vec.Vec.deref constraint.coefficients) B ∧ ScalarExprWF constraint.remainder

def coefficientAt (constraint : policy_invariant.StateConstraint) (index : Nat) : ℚ :=
  absQ (constraint.coefficients.val.getD index .Zero)

def constraintAt (premises : Slice policy_invariant.StateConstraint) (index : Nat) :
    policy_invariant.StateConstraint :=
  premises.val.getD index ⟨alloc.vec.Vec.new num.Q, .Const .Zero⟩

def weightAt (multipliers : Slice num.Q) (index : Nat) : ℚ :=
  absQ (multipliers.val.getD index .Zero)

def dualCoefficient (first : Nat → ℚ) (premises : Slice policy_invariant.StateConstraint)
    (multipliers : Slice num.Q) (count index : Nat) : ℚ :=
  first index - ∑ j ∈ Finset.range count,
    weightAt multipliers j * coefficientAt (constraintAt premises j) index

noncomputable def dualRemainder (first : (Std.Usize → ℚ) → ℚ)
    (premises : Slice policy_invariant.StateConstraint) (multipliers : Slice num.Q)
    (count : Nat) (env : Std.Usize → ℚ) : ℚ :=
  first env - ∑ j ∈ Finset.range count,
    weightAt multipliers j * expressionValue (constraintAt premises j).remainder env

def DualPrefix (state : Slice Std.Usize) (premises : Slice policy_invariant.StateConstraint)
    (multipliers : Slice num.Q) (count : Nat) : Prop :=
  ∀ j, j < count →
    (constraintAt premises j).coefficients.val.length = state.val.length ∧
      0 ≤ weightAt multipliers j

/-- The extracted outer loop checks every dimension and multiplier before using it. Its
successful result is the original target minus the entire nonnegative source dual. -/
theorem subtract_premises_spec (state : Slice Std.Usize)
    (premises : Slice policy_invariant.StateConstraint) (multipliers : Slice num.Q)
    (original : alloc.vec.Vec num.Q) (expression : Expression)
    (first : Nat → ℚ) (value : (Std.Usize → ℚ) → ℚ) (A B C D E : Nat)
    (ho : VectorResult original state.val.length first A) (he : Represents expression value)
    (hecost : expressionCost D expression ≤ E)
    (hp : ∀ premise ∈ premises.val, ConstraintResources premise B)
    (hpcost : ∀ premise ∈ premises.val, expressionCost D premise.remainder ≤ C)
    (hm : SliceWF multipliers B) (hmlen : multipliers.val.length = premises.val.length)
    (hlen : state.val.length < Usize.max) (hplen : premises.val.length < Usize.max)
    (hcap : 2 * (A + premises.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max) :
    policy_invariant.implication_residual_loop0 state premises multipliers original expression 0#usize true
      ⦃ result => result.2.2 = true →
        DualPrefix state premises multipliers premises.val.length ∧
        VectorResult result.1 state.val.length
          (dualCoefficient first premises multipliers premises.val.length)
          (A + premises.val.length * (2 * B + 1)) ∧
        Represents result.2.1 (dualRemainder value premises multipliers premises.val.length) ∧
        expressionCost D result.2.1 ≤ E + premises.val.length * (B + C + 4) ⦄ := by
  unfold policy_invariant.implication_residual_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec num.Q × Expression × Std.Usize × Bool =>
      premises.val.length - s.2.2.1.val)
    (inv := fun s : alloc.vec.Vec num.Q × Expression × Std.Usize × Bool =>
      s.2.2.1.val ≤ premises.val.length ∧ (s.2.2.2 = true →
        DualPrefix state premises multipliers s.2.2.1.val ∧
        VectorResult s.1 state.val.length (dualCoefficient first premises multipliers s.2.2.1.val)
          (A + s.2.2.1.val * (2 * B + 1)) ∧
        Represents s.2.1 (dualRemainder value premises multipliers s.2.2.1.val) ∧
        expressionCost D s.2.1 ≤ E + s.2.2.1.val * (B + C + 4)))
  · rintro ⟨current, remainder, i, valid⟩ ⟨hile, hactive⟩
    dsimp only at *
    unfold policy_invariant.implication_residual_loop0.body
    by_cases hlt : i < Slice.len premises
    · rw [ite_eq_left hlt]
      have hi : i.val < premises.val.length := by simpa [Slice.len] using hlt
      cases valid with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        obtain ⟨hprefix, hcurrent, hremainder, hremainderCost⟩ := hactive rfl
        have him : i.val < multipliers.val.length := by rw [hmlen]; exact hi
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec premises i hi)]
        simp only [ok_bind]
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec multipliers i him)]
        simp only [ok_bind]
        let premise := premises.val[i.val]'hi
        let multiplier := multipliers.val[i.val]'him
        have hpres := hp premise (List.getElem_mem hi)
        have hmult := hm multiplier (List.getElem_mem him)
        have hpa : constraintAt premises i.val = premise := by
          simp only [constraintAt, List.getD_eq_getElem _ _ hi, premise]
        have hma : weightAt multipliers i.val = absQ multiplier := by
          simp only [weightAt, List.getD_eq_getElem _ _ him, multiplier]
        by_cases hbad : alloc.vec.Vec.len premise.coefficients != Slice.len state
        · rw [ite_eq_left hbad]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hnextv : next.val = i.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          exact ⟨⟨by omega, by simp⟩, by omega⟩
        · rw [ite_eq_right hbad]
          have hdim : premise.coefficients.val.length = state.val.length := by
            simpa [alloc.vec.Vec.len, Slice.len] using hbad
          apply WP.spec_bind (q_is_negative_spec multiplier hmult.1)
          intro negative hnegative
          cases negative with
          | true =>
            simp only [↓reduceIte]
            apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
            intro next hnext
            have hnextv : next.val = i.val + 1 := by simpa using hnext
            rw [spec_ok]
            dsimp only
            exact ⟨⟨by omega, by simp⟩, by omega⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hnonneg : 0 ≤ absQ multiplier := by
              have : ¬ absQ multiplier < 0 := by simpa using hnegative.symm
              exact le_of_not_gt this
            have hpvec : VectorResult premise.coefficients state.val.length (coefficientAt premise) B :=
              ⟨hdim, hpres.1, fun _ _ => rfl⟩
            have hsize : A + i.val * (2 * B + 1) ≤ A + premises.val.length * (2 * B + 1) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ hile) A
            apply WP.spec_bind (subtract_coefficients_spec state current premise.coefficients multiplier
              (A + i.val * (2 * B + 1)) B _ _ hcurrent hpvec hmult.1 hmult.2 hlen (by omega))
            intro next hnext
            simp only [scaled_eq, subtract_expression_eq, ok_bind]
            apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
            intro i1 hi1
            have hi1v : i1.val = i.val + 1 := by simpa using hi1
            have hcstep : (fun k => dualCoefficient first premises multipliers i.val k -
                absQ multiplier * coefficientAt premise k) =
                dualCoefficient first premises multipliers (i.val + 1) := by
              funext k
              simp only [dualCoefficient, Finset.sum_range_succ, hpa, hma]
              ring
            have hrstep := represents_subtract _ _ _ _ hremainder
              (represents_scaled multiplier premise.remainder _ hmult.1
                (expression_represents _ hpres.2))
            rw [spec_ok]
            dsimp only
            refine ⟨⟨by omega, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩, by omega⟩
            · intro j hj
              rw [hi1v] at hj
              by_cases hji : j = i.val
              · subst j
                exact ⟨by simpa only [hpa] using hdim, by simpa only [hma] using hnonneg⟩
              · exact hprefix j (by omega)
            · simpa only [hi1v, hcstep, Nat.succ_mul, Nat.mul_succ, Nat.add_assoc] using hnext
            · refine represents_congr _ _ _ hrstep ?_
              intro env
              simp only [hi1v, dualRemainder, Finset.sum_range_succ, hpa, hma]
              ring
            · simp only [hi1v, expressionCost, Nat.add_mul, Nat.one_mul]
              have hpc : expressionCost D (premises.val[i.val]'hi).remainder ≤ C :=
                hpcost premise (List.getElem_mem hi)
              have hmc : qLimbs (multipliers.val[i.val]'him) ≤ B := hmult.2
              omega
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = premises.val.length := by
        have : ¬ i.val < premises.val.length := by simpa [Slice.len] using hlt
        omega
      simpa only [hend] using hactive
  · refine ⟨by simp, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
    · intro j hj
      simp at hj
    · have hz : dualCoefficient first premises multipliers 0 = first := by
        funext k
        simp [dualCoefficient]
      change VectorResult original state.val.length (dualCoefficient first premises multipliers 0)
        (A + 0 * (2 * B + 1))
      simpa only [hz, Nat.zero_mul, Nat.add_zero] using ho
    · exact represents_congr _ _ _ he (by intro env; simp [dualRemainder])
    · simpa using hecost

noncomputable def constraintValue (state : List Std.Usize)
    (constraint : policy_invariant.StateConstraint) (env : Std.Usize → ℚ) : ℚ :=
  expressionValue constraint.remainder env +
    linearPrefix state (coefficientAt constraint) state.length env

theorem dual_recombination (state : List Std.Usize) (target : policy_invariant.StateConstraint)
    (premises : Slice policy_invariant.StateConstraint) (multipliers : Slice num.Q)
    (count : Nat) (env : Std.Usize → ℚ) :
    dualRemainder (expressionValue target.remainder) premises multipliers count env +
      linearPrefix state (dualCoefficient (coefficientAt target) premises multipliers count)
        state.length env =
    constraintValue state target env - ∑ j ∈ Finset.range count,
      weightAt multipliers j * constraintValue state (constraintAt premises j) env := by
  have hlinear : linearPrefix state
      (dualCoefficient (coefficientAt target) premises multipliers count) state.length env =
      linearPrefix state (coefficientAt target) state.length env -
        ∑ j ∈ Finset.range count,
          weightAt multipliers j * linearPrefix state (coefficientAt (constraintAt premises j)) state.length env := by
    simp only [linearPrefix, dualCoefficient, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mul_sum, mul_assoc]
  rw [hlinear]
  simp only [dualRemainder, constraintValue, mul_add, Finset.sum_add_distrib]
  ring

def residualCost (states premises B C : Nat) : Nat :=
  C + premises * (B + C + 4) + states * (B + premises * (2 * B + 1) + B + 4)

def ResidualResult (state : Slice Std.Usize) (target : policy_invariant.StateConstraint)
    (premises : Slice policy_invariant.StateConstraint) (multipliers : Slice num.Q) (B C : Nat) :
    opt.Opt Expression → Prop
  | .None => True
  | .Some expression =>
      target.coefficients.val.length = state.val.length ∧
      multipliers.val.length = premises.val.length ∧
      DualPrefix state premises multipliers premises.val.length ∧
      Represents expression (fun env => constraintValue state.val target env -
        ∑ j ∈ Finset.range premises.val.length,
          weightAt multipliers j * constraintValue state.val (constraintAt premises j) env) ∧
      expressionCost B expression ≤ residualCost state.val.length premises.val.length B C

private theorem bind_triple_spec {A B C D : Type} {command : Result (A × B × C)}
    {next : A → B → C → Result D} {before : A × B × C → Prop} {after : D → Prop}
    (hcommand : command ⦃ before ⦄) (hnext : ∀ a b c, before (a, b, c) → next a b c ⦃ after ⦄) :
    (do let (a, b, c) ← command; next a b c) ⦃ after ⦄ :=
  WP.spec_bind hcommand (fun ⟨a, b, c⟩ habc => hnext a b c habc)

/-- The actual residual constructor cannot omit an input premise or change the source
coordinate to which a surviving coefficient belongs. Rejected malformed dimensions or
negative multipliers do not yield a residual. -/
theorem implication_residual_spec (state : Slice Std.Usize) (target : policy_invariant.StateConstraint)
    (premises : Slice policy_invariant.StateConstraint) (multipliers : Slice num.Q) (B C : Nat)
    (ht : ConstraintResources target B) (hp : ∀ premise ∈ premises.val, ConstraintResources premise B)
    (htcost : expressionCost B target.remainder ≤ C)
    (hpcost : ∀ premise ∈ premises.val, expressionCost B premise.remainder ≤ C)
    (hm : SliceWF multipliers B) (hlen : state.val.length < Usize.max)
    (hplen : premises.val.length < Usize.max)
    (hcap : 2 * (B + premises.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max) :
    policy_invariant.implication_residual state target premises multipliers ⦃ result =>
      ResidualResult state target premises multipliers B C result ⦄ := by
  unfold policy_invariant.implication_residual
  by_cases hbad : alloc.vec.Vec.len target.coefficients != Slice.len state
  · simp [hbad, ResidualResult]
  · rw [ite_eq_right hbad]
    have hdim : target.coefficients.val.length = state.val.length := by
      simpa [alloc.vec.Vec.len, Slice.len] using hbad
    by_cases hbadlen : Slice.len premises != Slice.len multipliers
    · simp [hbadlen, ResidualResult]
    · rw [ite_eq_right hbadlen]
      have hmlen : multipliers.val.length = premises.val.length := by
        have heq : premises.val.length = multipliers.val.length := by
          simpa [Slice.len] using hbadlen
        exact heq.symm
      rw [vector_clone_eq num.Q.Insts.CoreCloneClone target.coefficients (fun q _ => q_clone_eq q)]
      simp only [ok_bind, expression_clone_eq]
      apply bind_triple_spec (subtract_premises_spec state premises multipliers
        target.coefficients target.remainder (coefficientAt target) (expressionValue target.remainder)
        B B C B C ⟨hdim, ht.1, fun _ _ => rfl⟩ (expression_represents _ ht.2) htcost
        hp hpcost hm hmlen hlen hplen hcap)
      intro coefficients expression valid hresult
      cases valid with
      | false => simp [ResidualResult]
      | true =>
        simp only [↓reduceIte]
        obtain ⟨hprefix, hcoefficients, hexpression, hecost⟩ := hresult rfl
        apply WP.spec_bind (add_state_coefficients_spec state coefficients expression _ _ _ B _
          hcoefficients hexpression hecost hlen)
        intro residual hresidual
        rw [spec_ok]
        refine ⟨hdim, hmlen, hprefix, represents_congr _ _ _ hresidual.1 ?_, hresidual.2⟩
        intro env
        exact dual_recombination state.val target premises multipliers premises.val.length env

def StatePrefix (dimension : Std.Usize) (state : Slice Std.Usize) (count : Nat) : Prop :=
  ∀ k, k < count → state.val.getD k 0#usize < dimension ∧
    ∀ j, j < k → state.val.getD k 0#usize ≠ state.val.getD j 0#usize

theorem statePrefix_succ (dimension : Std.Usize) (state : Slice Std.Usize) (count : Nat) :
    StatePrefix dimension state (count + 1) ↔
      StatePrefix dimension state count ∧ state.val.getD count 0#usize < dimension ∧
        ∀ j, j < count → state.val.getD count 0#usize ≠ state.val.getD j 0#usize := by
  constructor
  · intro h
    exact ⟨fun k hk => h k (by omega), h count (by omega)⟩
  · rintro ⟨hbefore, hlast⟩ k hk
    by_cases heq : k = count
    · subst k; exact hlast
    · exact hbefore k (by omega)

theorem state_indices_inner_spec (state : Slice Std.Usize) (i : Std.Usize) (valid : Bool)
    (hi : i.val < state.val.length) (hlen : state.val.length < Usize.max) :
    policy_invariant.state_indices_valid_loop0_loop0 state i valid 0#usize ⦃ result =>
      result = true ↔ valid = true ∧ ∀ j, j < i.val →
        state.val.getD i.val 0#usize ≠ state.val.getD j 0#usize ⦄ := by
  unfold policy_invariant.state_indices_valid_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun s : Bool × Std.Usize => i.val - s.2.val)
    (inv := fun s : Bool × Std.Usize => s.2.val ≤ i.val ∧
      (s.1 = true ↔ valid = true ∧ ∀ j, j < s.2.val →
        state.val.getD i.val 0#usize ≠ state.val.getD j 0#usize))
  · rintro ⟨current, j⟩ ⟨hjle, hcurrent⟩
    dsimp only at *
    unfold policy_invariant.state_indices_valid_loop0_loop0.body
    by_cases hlt : j < i
    · rw [ite_eq_left hlt]
      have hjlt : j.val < i.val := hlt
      have hj : j.val < state.val.length := by omega
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec state i hi)]
      simp only [ok_bind]
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec state j hj)]
      simp only [ok_bind]
      apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by simp; omega))
      intro next hnext
      have hnextv : next.val = j.val + 1 := by simpa using hnext
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      simp only [Bool.and_eq_true, bne_iff_ne, hcurrent, hnextv]
      constructor
      · rintro ⟨⟨hv, hbefore⟩, hlast⟩
        refine ⟨hv, fun k hk => ?_⟩
        by_cases heq : k = j.val
        · subst k
          simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] using hlast
        · exact hbefore k (by omega)
      · rintro ⟨hv, hall⟩
        exact ⟨⟨hv, fun k hk => hall k (by omega)⟩, by
          simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
            using hall j.val (by omega)⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hend : j.val = i.val := by
        have : ¬ j.val < i.val := hlt
        omega
      simpa only [hend] using hcurrent
  · simp

/-- The source state coordinates are in range and pairwise distinct exactly when the
extracted validator returns true. No duplicate state coefficient can hide in a projection. -/
theorem state_indices_valid_spec (dimension : Std.Usize) (state : Slice Std.Usize)
    (hlen : state.val.length < Usize.max) :
    policy_invariant.state_indices_valid dimension state ⦃ result =>
      result = true ↔ StatePrefix dimension state state.val.length ⦄ := by
  unfold policy_invariant.state_indices_valid policy_invariant.state_indices_valid_loop0
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool => state.val.length - s.1.val)
    (inv := fun s : Std.Usize × Bool => s.1.val ≤ state.val.length ∧
      (s.2 = true ↔ StatePrefix dimension state s.1.val))
  · rintro ⟨i, valid⟩ ⟨hile, hvalid⟩
    dsimp only at *
    unfold policy_invariant.state_indices_valid_loop0.body
    by_cases hlt : i < Slice.len state
    · rw [ite_eq_left hlt]
      have hi : i.val < state.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec state i hi)]
      simp only [ok_bind]
      apply WP.spec_bind (state_indices_inner_spec state i _ hi hlen)
      intro valid1 hvalid1
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro next hnext
      have hnextv : next.val = i.val + 1 := by simpa using hnext
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hvalid1, hnextv, statePrefix_succ]
      simp only [Bool.and_eq_true, decide_eq_true_eq, hvalid, List.getD_eq_getElem _ _ hi,
        and_assoc]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = state.val.length := by
        have : ¬ i.val < state.val.length := by simpa [Slice.len] using hlt
        omega
      simpa only [hend] using hvalid
  · simp [StatePrefix]

def PositionResult (state : Slice Std.Usize) (coordinate : Std.Usize) (count : Nat) :
    opt.Opt Std.Usize → Prop
  | .None => True
  | .Some position => position.val < count ∧ state.val.getD position.val 0#usize = coordinate

theorem index_position_spec (state : Slice Std.Usize) (coordinate : Std.Usize)
    (hlen : state.val.length < Usize.max) :
    policy_invariant.index_position state coordinate ⦃ result =>
      PositionResult state coordinate state.val.length result ⦄ := by
  unfold policy_invariant.index_position policy_invariant.index_position_loop
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × opt.Opt Std.Usize => state.val.length - s.1.val)
    (inv := fun s : Std.Usize × opt.Opt Std.Usize => s.1.val ≤ state.val.length ∧
      PositionResult state coordinate s.1.val s.2)
  · rintro ⟨i, position⟩ ⟨hile, hposition⟩
    dsimp only at *
    unfold policy_invariant.index_position_loop.body
    by_cases hlt : i < Slice.len state
    · rw [ite_eq_left hlt]
      have hi : i.val < state.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec state i hi)]
      simp only [ok_bind]
      by_cases heq : state.val[i.val]'hi = coordinate
      · rw [ite_eq_left heq]
        simp only [ok_bind]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hnextv : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ⟨by omega, ?_⟩⟩, by omega⟩
        change state.val.getD i.val 0#usize = coordinate
        rw [List.getD_eq_getElem _ _ hi]
        exact heq
      · rw [ite_eq_right heq]
        simp only [ok_bind]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hnextv : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        cases position with
        | None => trivial
        | Some previous => exact ⟨by have := hposition.1; omega, hposition.2⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = state.val.length := by
        have : ¬ i.val < state.val.length := by simpa [Slice.len] using hlt
        omega
      simpa only [hend] using hposition
  · simp [PositionResult]

theorem represents_value (expression : Expression) (value : (Std.Usize → ℚ) → ℚ)
    (h : Represents expression value) (env : Std.Usize → ℚ) :
    expressionValue expression env = value env := by
  simp only [expressionValue, dite_eq_left h.1]
  exact h.2 env

theorem constraint_value (state : List Std.Usize) (constraint : policy_invariant.StateConstraint)
    (coefficient : Nat → ℚ) (value : (Std.Usize → ℚ) → ℚ) (B : Nat)
    (hc : VectorResult constraint.coefficients state.length coefficient B)
    (hr : Represents constraint.remainder value) (env : Std.Usize → ℚ) :
    constraintValue state constraint env = value env +
      linearPrefix state coefficient state.length env := by
  rw [constraintValue, represents_value _ _ hr]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [coefficientAt, hc.2.2 k (Finset.mem_range.mp hk)]

theorem zero_coefficients_spec (state : Slice Std.Usize) (hlen : state.val.length < Usize.max) :
    policy_invariant.coordinate_bound_loop state (alloc.vec.Vec.new num.Q) 0#usize ⦃ values =>
      VectorResult values state.val.length (fun _ => 0) 0 ⦄ := by
  unfold policy_invariant.coordinate_bound_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec num.Q × Std.Usize => state.val.length - st.2.val)
    (inv := fun st : alloc.vec.Vec num.Q × Std.Usize =>
      st.2.val ≤ state.val.length ∧ VectorResult st.1 st.2.val (fun _ => 0) 0)
  · rintro ⟨values, index⟩ ⟨hile, hvalues⟩
    dsimp only at *
    unfold policy_invariant.coordinate_bound_loop.body
    by_cases hlt : index < Slice.len state
    · rw [ite_eq_left hlt]
      have hi : index.val < state.val.length := by simpa [Slice.len] using hlt
      apply WP.spec_bind q_zero_spec
      intro zero ⟨hz, hzw, hzl⟩
      have hvlen := hvalues.1
      apply WP.spec_bind (alloc.vec.Vec.push_spec values zero (by omega))
      intro next hn
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro j hj
      have hjv : j.val = index.val + 1 := by simpa using hj
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hjv]
      exact vectorResult_append values next zero index.val 0 _ hvalues hn hzw (by omega) hz
    · rw [ite_eq_right hlt, spec_ok]
      have hi : index.val = state.val.length := by
        have : ¬ index.val < state.val.length := by simpa [Slice.len] using hlt
        omega
      simpa only [hi] using hvalues
  · exact ⟨by simp, vectorResult_empty _ _⟩

def CoordinateBoundResult (state : Slice Std.Usize) (coordinate : Std.Usize)
    (endpoint : num.Q) (lower : Bool) (B : Nat) : opt.Opt policy_invariant.StateConstraint → Prop
  | .None => True
  | .Some constraint => constraint.coefficients.val.length = state.val.length ∧
      ConstraintResources constraint (max B 1) ∧
      expressionCost B constraint.remainder ≤ 2 * B + 6 ∧
      ∀ env, constraintValue state.val constraint env =
        if lower then env coordinate - absQ endpoint else absQ endpoint - env coordinate

/-- Each derived-bound obligation means the named coordinate bound, including when that
coordinate is a state coefficient. The same coordinate is never treated as an independent copy. -/
theorem coordinate_bound_spec (dimension : Std.Usize) (state : Slice Std.Usize)
    (coordinate : Std.Usize) (endpoint : num.Q) (lower : Bool) (B : Nat)
    (hlen : state.val.length < Usize.max) (he : QWF endpoint) (hes : qLimbs endpoint ≤ B) :
    policy_invariant.coordinate_bound dimension state coordinate endpoint lower ⦃ result =>
      CoordinateBoundResult state coordinate endpoint lower B result ⦄ := by
  unfold policy_invariant.coordinate_bound
  by_cases hout : coordinate >= dimension
  · simp [hout, CoordinateBoundResult]
  · rw [ite_eq_right hout]
    apply WP.spec_bind (state_indices_valid_spec dimension state hlen)
    intro valid hvalid
    cases valid with
    | false => simp [CoordinateBoundResult]
    | true =>
      simp only [↓reduceIte]
      have hcoefficient : (if lower then num.Q.one else do
          let one ← num.Q.one
          num.Q.neg one) ⦃ coefficient => QWF coefficient ∧ qLimbs coefficient ≤ 1 ∧
            absQ coefficient = if lower then 1 else -1 ⦄ := by
        cases lower with
        | true => simpa only [↓reduceIte] using
            spec_mono q_one_spec (fun q ⟨hv, hw, hs⟩ => ⟨hw, by omega, hv⟩)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply WP.spec_bind q_one_spec
          intro one ⟨hv, hw, hs⟩
          exact spec_mono (q_neg_spec one hw) (fun q ⟨hq, hqw, hqs⟩ =>
            ⟨hqw, by omega, by rw [hq, hv]⟩)
      apply WP.spec_bind hcoefficient
      intro coefficient ⟨hcw, hcs, hcv⟩
      apply WP.spec_bind (zero_coefficients_spec state hlen)
      intro coefficients hcoefficients
      have hendpoint : (if lower then num.Q.neg endpoint else num.Q.Insts.CoreCloneClone.clone endpoint)
          ⦃ result => QWF result ∧ qLimbs result ≤ B ∧
            absQ result = if lower then -absQ endpoint else absQ endpoint ⦄ := by
        cases lower with
        | false => simp [q_clone_eq, he, hes]
        | true => exact spec_mono (q_neg_spec endpoint he) (fun q ⟨hv, hw, hs⟩ =>
            ⟨hw, by omega, hv⟩)
      apply WP.spec_bind hendpoint
      intro endpoint1 ⟨hew, hes1, hev⟩
      apply WP.spec_bind (index_position_spec state coordinate hlen)
      intro position hposition
      cases position with
      | None =>
        simp only [scaled_eq, constant_expression_eq, add_expression_eq, ok_bind, spec_ok]
        have hrem : Represents (.Add (.Mul (.Const coefficient) (.Input coordinate)) (.Const endpoint1))
            (fun env => absQ coefficient * env coordinate + absQ endpoint1) := by
          refine ⟨⟨⟨hcw, trivial⟩, hew⟩, ?_⟩
          intro env
          rfl
        refine ⟨hcoefficients.1, ⟨?_, hrem.1⟩, ?_, ?_⟩
        · intro q hq
          exact ⟨(hcoefficients.2.1 q hq).1, le_trans (hcoefficients.2.1 q hq).2 (by omega)⟩
        · simp only [expressionCost]
          omega
        · intro env
          rw [constraint_value state.val ⟨coefficients, _⟩ (fun _ => 0) _ 0 hcoefficients hrem env]
          simp only [linearPrefix, zero_mul, Finset.sum_const_zero, add_zero, hcv, hev]
          cases lower <;> simp <;> ring
      | Some position =>
        dsimp only
        have hp : position.val < coefficients.val.length := by rw [hcoefficients.1]; exact hposition.1
        rw [alloc.vec.Vec.index_mut_slice_index]
        apply bind_pair_spec (alloc.vec.Vec.index_mut_usize_spec coefficients position hp)
        intro previous back hback
        simp only [constant_expression_eq, ok_bind]
        rw [spec_ok, hback.2]
        have hset := vectorResult_set coefficients position coefficient state.val.length 0 (max B 1)
          (fun _ => 0) hcoefficients (by omega) hcw (by omega)
        have hrem : Represents (.Const endpoint1) (fun _ => absQ endpoint1) :=
          ⟨hew, fun _ => rfl⟩
        refine ⟨hset.1, ⟨hset.2.1, hrem.1⟩, ?_, ?_⟩
        · simp only [expressionCost]
          omega
        ·
          intro env
          rw [constraint_value state.val ⟨coefficients.set position coefficient, _⟩ _ _ (max B 1)
            hset hrem env]
          have hsum : linearPrefix state.val
              (fun k => if position.val = k then absQ coefficient else 0) state.val.length env =
              absQ coefficient * env coordinate := by
            simp only [linearPrefix, ite_mul, zero_mul]
            rw [Finset.sum_ite_eq]
            simp only [Finset.mem_range.mpr hposition.1, ↓reduceIte, hposition.2]
          rw [hsum, hcv, hev]
          cases lower <;> simp <;> ring

theorem set_bounds_representation (bounds : Slice Bound) (output : alloc.vec.Vec Bound)
    (coordinate : Std.Usize) (interval : policy_interval.ScalarInterval) (B : Nat)
    (hout : output.val = bounds.val.set coordinate.val (.Some interval))
    (hb : PolicyInterval.BoundsRepresentation bounds B)
    (hi : PolicyInterval.IntervalRepresentation interval B) :
    PolicyInterval.BoundsRepresentation (alloc.vec.Vec.deref output) B := by
  intro entry hentry
  have hmem : entry ∈ output.val := by simpa [alloc.vec.Vec.deref] using hentry
  rw [hout] at hmem
  rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, rfl⟩
  have hjo : j < bounds.val.length := by simpa only [List.length_set] using hj
  rw [List.getElem_set]
  by_cases heq : coordinate.val = j
  · simp only [heq, ↓reduceIte]
    exact hi
  · simp only [heq, ↓reduceIte]
    exact hb _ (List.getElem_mem hjo)

/-- Updating one enclosure changes no other original source coordinate. -/
theorem set_bounds_contains (bounds : Slice Bound) (output : alloc.vec.Vec Bound)
    (coordinate : Std.Usize) (interval : policy_interval.ScalarInterval)
    (hout : output.val = bounds.val.set coordinate.val (.Some interval))
    (env : Std.Usize → ℚ) (hb : PolicyInterval.BoxContains bounds env)
    (hi : PolicyInterval.Between (absQ interval.lower) (absQ interval.upper) (env coordinate)) :
    PolicyInterval.BoxContains (alloc.vec.Vec.deref output) env := by
  intro index hindex
  have hio : index.val < bounds.val.length := by
    simpa [alloc.vec.Vec.deref, hout] using hindex
  have hlookup : (alloc.vec.Vec.deref output).val.getD index.val .None =
      if coordinate.val = index.val then .Some interval else bounds.val.getD index.val .None := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]
    rw [hout]
    have hin : index.val < (bounds.val.set coordinate.val (.Some interval)).length := by
      simpa only [List.length_set] using hio
    rw [List.getD_eq_getElem _ _ hin, List.getElem_set, List.getD_eq_getElem _ _ hio]
  have hresult : (match (alloc.vec.Vec.deref output).val.getD index.val .None with
      | .None => True
      | .Some iv => PolicyInterval.Between (absQ iv.lower) (absQ iv.upper) (env index)) := by
    rw [hlookup]
    by_cases heq : coordinate.val = index.val
    · have his : coordinate = index := UScalar.eq_of_val_eq heq
      subst index
      simpa only [↓reduceIte] using hi
    · simp only [heq, ↓reduceIte, List.getD_eq_getElem _ _ hio]
      exact hb index hio
  rw [List.getD_eq_getElem _ _ hindex] at hresult
  cases hentry : (alloc.vec.Vec.deref output).val[index.val]'hindex with
  | None => trivial
  | Some interval => simpa only [hentry] using hresult

theorem split_result_resources (bounds : Slice Bound) (coordinate : Std.Usize) (point : num.Q)
    (lower : Bool) (output : alloc.vec.Vec Bound) (B : Nat)
    (hresult : SplitResult bounds coordinate point lower (.Some output))
    (hb : PolicyInterval.BoundsRepresentation bounds B) (hp : QWF point) (hps : qLimbs point ≤ B) :
    output.val.length = bounds.val.length ∧
      PolicyInterval.BoundsRepresentation (alloc.vec.Vec.deref output) B := by
  rcases hresult with ⟨hi, interval, hentry, _, hout⟩
  have hir : PolicyInterval.IntervalRepresentation interval B := by
    have := hb _ (List.getElem_mem hi)
    simpa only [hentry] using this
  refine ⟨by simp [hout], set_bounds_representation bounds output coordinate _ B hout hb ?_⟩
  cases lower <;> simp only [splitInterval, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨hp, hir.upper_wf, hps, hir.upper_size⟩
  · exact ⟨hir.lower_wf, hp, hir.lower_size, hps⟩

theorem split_results_cover (bounds : Slice Bound) (coordinate : Std.Usize) (point : num.Q)
    (lower upper : alloc.vec.Vec Bound)
    (hl : SplitResult bounds coordinate point true (.Some lower))
    (hu : SplitResult bounds coordinate point false (.Some upper))
    (env : Std.Usize → ℚ) (hb : PolicyInterval.BoxContains bounds env) :
    PolicyInterval.BoxContains (alloc.vec.Vec.deref lower) env ∨
      PolicyInterval.BoxContains (alloc.vec.Vec.deref upper) env := by
  rcases hl with ⟨hil, il, hel, _, hol⟩
  rcases hu with ⟨hiu, iu, heu, _, hou⟩
  have hle : PolicyInterval.Between (absQ il.lower) (absQ il.upper) (env coordinate) := by
    simpa only [hel] using hb coordinate hil
  have hue : PolicyInterval.Between (absQ iu.lower) (absQ iu.upper) (env coordinate) := by
    simpa only [heu] using hb coordinate hiu
  by_cases hside : env coordinate ≤ absQ point
  · left
    apply set_bounds_contains bounds lower coordinate _ hol env hb
    simpa only [splitInterval, ↓reduceIte, PolicyInterval.Between] using And.intro hle.1 hside
  · right
    apply set_bounds_contains bounds upper coordinate _ hou env hb
    simpa only [splitInterval, Bool.false_eq_true, ↓reduceIte, PolicyInterval.Between]
      using And.intro (le_of_lt (lt_of_not_ge hside)) hue.2

theorem intersect_copy_spec (bounds : Slice Bound) (hlen : bounds.val.length < Usize.max) :
    policy_invariant.intersect_bounds_loop0 bounds (alloc.vec.Vec.new Bound) 0#usize
      ⦃ output => output.val = bounds.val ⦄ := by
  have heq : policy_invariant.intersect_bounds_loop0 bounds (alloc.vec.Vec.new Bound) 0#usize =
      policy_invariant.split_bounds_loop bounds (alloc.vec.Vec.new Bound) 0#usize := rfl
  rw [heq]
  exact split_bounds_copy_spec bounds hlen

theorem intersect_copy1_spec (bounds : Slice Bound) (hlen : bounds.val.length < Usize.max) :
    policy_invariant.intersect_bounds_loop1 bounds (alloc.vec.Vec.new Bound) 0#usize
      ⦃ output => output.val = bounds.val ⦄ := by
  have heq : policy_invariant.intersect_bounds_loop1 bounds (alloc.vec.Vec.new Bound) 0#usize =
      policy_invariant.split_bounds_loop bounds (alloc.vec.Vec.new Bound) 0#usize := rfl
  rw [heq]
  exact split_bounds_copy_spec bounds hlen

private def replaceBounds (bounds : Slice Bound) (coordinate : Std.Usize)
    (interval : policy_interval.ScalarInterval) : Result (opt.Opt (alloc.vec.Vec Bound)) := do
  let out ← policy_invariant.split_bounds_loop bounds (alloc.vec.Vec.new Bound) 0#usize
  let (_, back) ← alloc.vec.Vec.index_mut_usize out coordinate
  ok (.Some (back (.Some interval)))

private theorem replace_bounds_spec (bounds : Slice Bound) (coordinate : Std.Usize)
    (interval : policy_interval.ScalarInterval) (hlen : bounds.val.length < Usize.max)
    (hi : coordinate.val < bounds.val.length) :
    replaceBounds bounds coordinate interval ⦃ result => ∃ out, result = .Some out ∧
      out.val = bounds.val.set coordinate.val (.Some interval) ⦄ := by
  unfold replaceBounds
  apply WP.spec_bind (split_bounds_copy_spec bounds hlen)
  intro out hout
  apply bind_pair_spec (alloc.vec.Vec.index_mut_usize_spec out coordinate (by simpa [hout] using hi))
  intro previous back hback
  rw [spec_ok]
  exact ⟨_, rfl, by rw [hback.2]; simp [alloc.vec.Vec.set_val_eq, hout]⟩

def IntersectionResult (bounds : Slice Bound) (coordinate : Std.Usize)
    (derived : policy_interval.ScalarInterval) (B : Nat) : opt.Opt (alloc.vec.Vec Bound) → Prop
  | .None => True
  | .Some out => out.val.length = bounds.val.length ∧
      PolicyInterval.BoundsRepresentation (alloc.vec.Vec.deref out) B ∧
      ∀ env, PolicyInterval.BoxContains bounds env →
        PolicyInterval.Between (absQ derived.lower) (absQ derived.upper) (env coordinate) →
        PolicyInterval.BoxContains (alloc.vec.Vec.deref out) env

private theorem replace_intersection_spec (bounds : Slice Bound) (coordinate : Std.Usize)
    (derived interval : policy_interval.ScalarInterval) (B : Nat)
    (hlen : bounds.val.length < Usize.max) (hi : coordinate.val < bounds.val.length)
    (hb : PolicyInterval.BoundsRepresentation bounds B) (hir : PolicyInterval.IntervalRepresentation interval B)
    (hcontains : ∀ env, PolicyInterval.BoxContains bounds env →
      PolicyInterval.Between (absQ derived.lower) (absQ derived.upper) (env coordinate) →
      PolicyInterval.Between (absQ interval.lower) (absQ interval.upper) (env coordinate)) :
    replaceBounds bounds coordinate interval ⦃ result => IntersectionResult bounds coordinate derived B result ⦄ := by
  refine spec_mono (replace_bounds_spec bounds coordinate interval hlen hi) ?_
  rintro result ⟨out, rfl, hout⟩
  refine ⟨by simp [hout], set_bounds_representation bounds out coordinate interval B hout hb hir, ?_⟩
  intro env henv hderived
  exact set_bounds_contains bounds out coordinate interval hout env henv (hcontains env henv hderived)

/-- A derived interval is intersected with the parent box only after its separate implication
proofs. Every parent valuation satisfying the proved bound remains in the returned box. -/
theorem intersect_bounds_spec (bounds : Slice Bound) (coordinate : Std.Usize)
    (interval : policy_interval.ScalarInterval) (B : Nat)
    (hlen : bounds.val.length < Usize.max) (hb : PolicyInterval.BoundsRepresentation bounds B)
    (hir : PolicyInterval.IntervalRepresentation interval B) (hcap : 2 * B < Usize.max) :
    policy_invariant.intersect_bounds bounds coordinate interval ⦃ result =>
      IntersectionResult bounds coordinate interval B result ⦄ := by
  unfold policy_invariant.intersect_bounds
  apply WP.spec_bind (q_compare_spec interval.lower interval.upper hir.lower_wf hir.upper_wf
    (by have := hir.lower_size; have := hir.upper_size; omega))
  intro comparison hcomparison
  cases comparison <;> simp only [ok_bind, Bool.or_true, Bool.or_false, ↓reduceIte, decide_eq_true_eq]
  case Greater => simp [IntersectionResult]
  all_goals
    by_cases hout : coordinate >= Slice.len bounds
    · simp [hout, IntersectionResult]
    · rw [ite_eq_right hout]
      have hi : coordinate.val < bounds.val.length := by
        have : ¬ coordinate.val ≥ bounds.val.length := by simpa [Slice.len] using hout
        omega
      simp only [policy_interval.ScalarInterval.Insts.CoreCloneClone.clone, q_clone_eq, ok_bind]
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec bounds coordinate hi)]
      simp only [ok_bind, bound_clone_eq]
      have hentryr := hb _ (List.getElem_mem hi)
      generalize hentry : bounds.val[coordinate.val]'hi = entry
      cases entry with
      | None =>
        apply WP.spec_bind (q_compare_spec interval.lower interval.upper hir.lower_wf hir.upper_wf
          (by have := hir.lower_size; have := hir.upper_size; omega))
        intro repeated hrepeated
        cases repeated <;> simp only [ok_bind, Bool.false_eq_true, ↓reduceIte]
        case Greater => simp [IntersectionResult]
        all_goals
          simp only [alloc.vec.Vec.index_mut_slice_index]
          change replaceBounds bounds coordinate interval ⦃ result => IntersectionResult bounds coordinate interval B result ⦄
          exact replace_intersection_spec bounds coordinate interval interval B hlen hi hb hir
            (fun _ _ h => h)
      | Some original =>
        have hor : PolicyInterval.IntervalRepresentation original B := by simpa only [hentry] using hentryr
        apply WP.spec_bind (q_compare_spec original.lower original.upper hor.lower_wf hor.upper_wf
          (by have := hor.lower_size; have := hor.upper_size; omega))
        intro originalComparison horiginal
        cases originalComparison <;> simp only [ok_bind, Bool.false_eq_true, ↓reduceIte]
        case Greater => simp [IntersectionResult]
        all_goals
          apply WP.spec_bind (q_max_spec original.lower interval.lower hor.lower_wf hir.lower_wf
            (by have := hor.lower_size; have := hir.lower_size; omega))
          intro lower ⟨hl, hlwf, hls⟩
          apply WP.spec_bind (q_min_spec original.upper interval.upper hor.upper_wf hir.upper_wf
            (by have := hor.upper_size; have := hir.upper_size; omega))
          intro upper ⟨hu, huwf, hus⟩
          have hlbound : qLimbs lower ≤ B := by
            have := hor.lower_size; have := hir.lower_size; omega
          have hubound : qLimbs upper ≤ B := by
            have := hor.upper_size; have := hir.upper_size; omega
          apply WP.spec_bind (q_compare_spec lower upper hlwf huwf (by omega))
          intro intersectionComparison hintersection
          cases intersectionComparison <;> simp only [ok_bind, Bool.false_eq_true, ↓reduceIte]
          case Greater => simp [IntersectionResult]
          all_goals
            simp only [alloc.vec.Vec.index_mut_slice_index]
            change replaceBounds bounds coordinate ⟨lower, upper⟩ ⦃ result =>
              IntersectionResult bounds coordinate interval B result ⦄
            apply replace_intersection_spec bounds coordinate interval ⟨lower, upper⟩ B hlen hi hb
              ⟨hlwf, huwf, hlbound, hubound⟩
            intro env henv hderived
            have hold : PolicyInterval.Between (absQ original.lower) (absQ original.upper) (env coordinate) := by
              simpa only [hentry] using henv coordinate hi
            change PolicyInterval.Between (absQ lower) (absQ upper) (env coordinate)
            rw [hl, hu]
            exact ⟨max_le hold.1 hderived.1, le_min hold.2 hderived.2⟩

end SemArb.Realization.PolicyInvariant
