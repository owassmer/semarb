import SemArb.Realization.SparseSemantics

/-!
# Persistent joint probability and occupation regions

One nonnegative lift satisfies the region's complete sparse equations. Probability
and elapsed-time occupation are projections of that same lift. Lower Bellman
objectives are pulled back through both projections and certified against the
whole region; an admitted member is not a substitute for that universal bound.
-/

set_option autoImplicit false

namespace SemArb.Realization.PolicyDomain

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.GrowthLinear SemArb.Realization.GrowthCertificate
open SemArb.Realization.Sparse

structure MatrixResources (matrix : sparse.SparseMatrix) (B : Nat) : Prop where
  wf : SparseWF matrix B
  entries : matrix.coefficients.val.length < Usize.max
  rows : matrix.rows.val < Usize.max
  columns : matrix.columns.val < Usize.max
  arithmetic : 2 * (matrix.coefficients.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max

def projectionStorage (matrix : sparse.SparseMatrix) (B : Nat) : Nat :=
  matrix.coefficients.val.length * (2 * B + 1)

def ProjectionEvidence (matrix : sparse.SparseMatrix) (lift : Slice num.Q) (B : Nat)
    (values : alloc.vec.Vec num.Q) : Prop :=
  SparseStructure matrix ∧ lift.val.length = matrix.columns.val ∧
  VectorResult values matrix.rows.val (productValue matrix lift false) (projectionStorage matrix B)

theorem projection_spec (matrix : sparse.SparseMatrix) (lift : Slice num.Q) (B : Nat)
    (hm : MatrixResources matrix B) (hl : SliceWF lift B) :
    policy_domain.projection matrix lift ⦃ verdict =>
      EstablishedClaim verdict (ProjectionEvidence matrix lift B) ⦄ := by
  unfold policy_domain.projection
  apply WP.spec_bind (check_sparse_structure_spec matrix hm.entries)
  intro structureResult hstructure
  cases structureResult with
  | Rejected reason => simp [policy_domain.rejected, EstablishedClaim]
  | Refuted kind loc violation => simp [EstablishedClaim]
  | Established checked =>
    dsimp only
    unfold sparse.sparse_matrix_vector
    apply WP.spec_bind (sparse_product_spec matrix lift false B hm.wf hl hm.entries hm.rows hm.columns hm.arithmetic)
    intro projected hprojected
    cases projected with
    | None => simp [policy_domain.rejected, EstablishedClaim]
    | Some values =>
      rw [spec_ok]
      simpa only [EstablishedClaim, ProjectionEvidence, projectionStorage, inputLength, outputLength, Bool.false_eq_true, ↓reduceIte]
        using hprojected

def PrimalEvidence (matrix : sparse.SparseMatrix) (rhs lift : Slice num.Q) : Prop :=
  rhs.val.length = matrix.rows.val ∧ lift.val.length = matrix.columns.val ∧
  SparseStructure matrix ∧ Nonnegative lift ∧ SparseRowEquations matrix rhs lift

theorem check_primal_total_spec (matrix : sparse.SparseMatrix) (rhs lift : Slice num.Q)
    (B : Nat) (hm : MatrixResources matrix B) (hr : SliceWF rhs B) (hl : SliceWF lift B) :
    sparse.check_sparse_primal matrix rhs lift ⦃ verdict =>
      EstablishedClaim verdict (fun value => value = true ∧ PrimalEvidence matrix rhs lift) ⦄ := by
  by_cases hrshape : Slice.len rhs = matrix.rows
  · by_cases hlshape : Slice.len lift = matrix.columns
    · have hrlen : rhs.val.length = matrix.rows.val := by simpa [Slice.len] using congrArg UScalar.val hrshape
      have hllen : lift.val.length = matrix.columns.val := by simpa [Slice.len] using congrArg UScalar.val hlshape
      refine spec_mono (check_sparse_primal_spec matrix rhs lift B hrlen hllen hm.wf hr hl
        hm.entries hm.rows hm.columns hm.arithmetic) ?_
      intro verdict h
      cases verdict with
      | Rejected reason => trivial
      | Refuted kind loc violation => trivial
      | Established value => exact ⟨h.1, hrlen, hllen, h.2⟩
    · unfold sparse.check_sparse_primal
      simp [hrshape, hlshape, EstablishedClaim]
  · unfold sparse.check_sparse_primal
    simp [hrshape, EstablishedClaim]

def MemberEvidence (domain : policy_domain.PolicyMomentDomain) (lift : Slice num.Q)
    (B : Nat) (point : policy_domain.PolicyLawPoint) : Prop :=
  domain.probability.rows = domain.occupation.rows ∧
  domain.probability.columns = domain.constraints.columns ∧
  domain.occupation.columns = domain.constraints.columns ∧
  PrimalEvidence domain.constraints (alloc.vec.Vec.deref domain.rhs) lift ∧
  ProjectionEvidence domain.probability lift B point.probability ∧
  ProjectionEvidence domain.occupation lift B point.occupation

structure DomainResources (domain : policy_domain.PolicyMomentDomain) (B : Nat) : Prop where
  constraints : MatrixResources domain.constraints B
  probability : MatrixResources domain.probability B
  occupation : MatrixResources domain.occupation B
  rhs : SliceWF (alloc.vec.Vec.deref domain.rhs) B

/-- Accepted membership establishes Az=b and both projections of the same nonnegative z. -/
theorem check_region_member_spec (domain : policy_domain.PolicyMomentDomain) (lift : Slice num.Q)
    (B : Nat) (hd : DomainResources domain B) (hl : SliceWF lift B) :
    policy_domain.check_region_member domain lift ⦃ verdict =>
      EstablishedClaim verdict (MemberEvidence domain lift B) ⦄ := by
  unfold policy_domain.check_region_member
  by_cases hrows : domain.probability.rows = domain.occupation.rows
  · simp only [hrows, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hpcols : domain.probability.columns = domain.constraints.columns
    · simp only [hpcols, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hmcols : domain.occupation.columns = domain.constraints.columns
      · simp only [hmcols, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (check_primal_total_spec domain.constraints (alloc.vec.Vec.deref domain.rhs)
          lift B hd.constraints hd.rhs hl)
        intro primal hprimal
        cases primal with
        | Rejected reason => simp [policy_domain.rejected, EstablishedClaim]
        | Refuted kind loc violation => simp [EstablishedClaim]
        | Established value =>
          dsimp only
          apply WP.spec_bind (projection_spec domain.probability lift B hd.probability hl)
          intro probability hprobability
          cases probability with
          | Rejected reason => simp [policy_domain.rejected, EstablishedClaim]
          | Refuted kind loc violation => simp [EstablishedClaim]
          | Established probabilities =>
            dsimp only
            apply WP.spec_bind (projection_spec domain.occupation lift B hd.occupation hl)
            intro occupation hoccupation
            cases occupation with
            | Rejected reason => simp [policy_domain.rejected, EstablishedClaim]
            | Refuted kind loc violation => simp [EstablishedClaim]
            | Established occupations =>
              rw [spec_ok]
              exact ⟨hrows, hpcols, hmcols, hprimal.2, hprobability, hoccupation⟩
      · simp [hmcols, policy_domain.rejected, EstablishedClaim]
    · simp [hpcols, policy_domain.rejected, EstablishedClaim]
  · simp [hrows, policy_domain.rejected, EstablishedClaim]

theorem moment_objective_loop_spec (first second : alloc.vec.Vec num.Q)
    (n A B : Nat) (f g : Nat → ℚ)
    (hfirst : VectorResult first n f A) (hsecond : VectorResult second n g B)
    (hlen : n < Usize.max) (hcap : 2 * (A + B) + 4 < Usize.max) :
    policy_domain.moment_objective_loop first second (alloc.vec.Vec.new _) 0#usize ⦃ values =>
      VectorResult values n (fun j => f j + g j) (A + B + 1) ⦄ := by
  unfold policy_domain.moment_objective_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec num.Q × Std.Usize => n - s.2.val)
    (inv := fun s : alloc.vec.Vec num.Q × Std.Usize =>
      s.2.val ≤ n ∧ VectorResult s.1 s.2.val (fun j => f j + g j) (A + B + 1))
  · rintro ⟨output, i⟩ ⟨hile, houtput⟩
    dsimp only at *
    unfold policy_domain.moment_objective_loop.body
    by_cases hlt : i < alloc.vec.Vec.len first
    · rw [ite_eq_left hlt]
      have hi : i.val < n := by simpa [alloc.vec.Vec.len, hfirst.1] using hlt
      have hif : i.val < first.val.length := by rw [hfirst.1]; exact hi
      have his : i.val < second.val.length := by rw [hsecond.1]; exact hi
      have hf := hfirst.2.1 (first.val[i.val]'hif) (by simp [alloc.vec.Vec.deref])
      have hs := hsecond.2.1 (second.val[i.val]'his) (by simp [alloc.vec.Vec.deref])
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec first i hif),
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec second i his)]
      simp only [ok_bind]
      apply WP.spec_bind (q_add_spec _ _ hf.1 hs.1 (by omega))
      intro value ⟨hvalue, hvwf, hvb⟩
      have houtlen := houtput.1
      apply WP.spec_bind (alloc.vec.Vec.push_spec output value (by omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro i1 hi1
      have hi1v : i1.val = i.val + 1 := by simpa using hi1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hi1v]
      apply vectorResult_append output next value i.val _ _ houtput hnext hvwf (by omega)
      rw [hvalue, ← List.getD_eq_getElem _ _ hif, ← List.getD_eq_getElem _ _ his,
        hfirst.2.2 i.val hi, hsecond.2.2 i.val hi]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = n := by
        have : ¬i.val < n := by simpa [alloc.vec.Vec.len, hfirst.1] using hlt
        omega
      simpa only [hend] using houtput
  · exact ⟨by simp, vectorResult_empty _ _⟩

def momentObjective (domain : policy_domain.PolicyMomentDomain)
    (probability occupation : Slice num.Q) (j : Nat) : ℚ :=
  productValue domain.probability probability true j + productValue domain.occupation occupation true j

def objectiveStorage (domain : policy_domain.PolicyMomentDomain) (B : Nat) : Nat :=
  projectionStorage domain.probability B + projectionStorage domain.occupation B + 1

def ObjectiveEvidence (domain : policy_domain.PolicyMomentDomain)
    (probability occupation : Slice num.Q) (B : Nat) (objective : alloc.vec.Vec num.Q) : Prop :=
  domain.probability.columns = domain.constraints.columns ∧
  domain.occupation.columns = domain.constraints.columns ∧
  probability.val.length = domain.probability.rows.val ∧
  occupation.val.length = domain.occupation.rows.val ∧
  SparseStructure domain.probability ∧ SparseStructure domain.occupation ∧
  VectorResult objective domain.constraints.columns.val (momentObjective domain probability occupation)
    (objectiveStorage domain B)

/-- The actual objective is Pᵀu+Mᵀv in the shared lift coordinates. -/
theorem moment_objective_spec (domain : policy_domain.PolicyMomentDomain)
    (probability occupation : Slice num.Q) (B : Nat)
    (hp : MatrixResources domain.probability B) (hm : MatrixResources domain.occupation B)
    (hpwf : SliceWF probability B) (hmwf : SliceWF occupation B)
    (hcap : 2 * (projectionStorage domain.probability B + projectionStorage domain.occupation B) + 4 < Usize.max) :
    policy_domain.moment_objective domain probability occupation ⦃ verdict =>
      EstablishedClaim verdict (ObjectiveEvidence domain probability occupation B) ⦄ := by
  unfold policy_domain.moment_objective
  by_cases hpr : domain.probability.rows = Slice.len probability
  · simp only [hpr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hmr : domain.occupation.rows = Slice.len occupation
    · simp only [hmr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hpc : domain.probability.columns = domain.constraints.columns
      · simp only [hpc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hmc : domain.occupation.columns = domain.constraints.columns
        · simp only [hmc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          unfold sparse.sparse_transpose_vector
          apply WP.spec_bind (sparse_product_spec domain.probability probability true B hp.wf hpwf
            hp.entries hp.rows hp.columns hp.arithmetic)
          intro first hfirst
          cases first with
          | None => simp [policy_domain.rejected, EstablishedClaim]
          | Some first =>
            dsimp only
            apply WP.spec_bind (sparse_product_spec domain.occupation occupation true B hm.wf hmwf
              hm.entries hm.rows hm.columns hm.arithmetic)
            intro second hsecond
            cases second with
            | None => simp [policy_domain.rejected, EstablishedClaim]
            | Some second =>
              obtain ⟨hpstructure, hpinput, hpresult⟩ := hfirst
              obtain ⟨hmstructure, hminput, hmresult⟩ := hsecond
              have hpf : VectorResult first domain.constraints.columns.val
                  (productValue domain.probability probability true) (projectionStorage domain.probability B) := by
                simpa [outputLength, hpc, projectionStorage] using hpresult
              have hmf : VectorResult second domain.constraints.columns.val
                  (productValue domain.occupation occupation true) (projectionStorage domain.occupation B) := by
                simpa [outputLength, hmc, projectionStorage] using hmresult
              dsimp only
              apply WP.spec_bind (moment_objective_loop_spec first second domain.constraints.columns.val
                _ _ _ _ hpf hmf (by simpa [hpc] using hp.columns) hcap)
              intro result hresult
              rw [spec_ok]
              exact ⟨hpc, hmc, by simpa [inputLength] using hpinput,
                by simpa [inputLength] using hminput, hpstructure, hmstructure, hresult⟩
        · simp [hmc, policy_domain.rejected, EstablishedClaim]
      · simp [hpc, policy_domain.rejected, EstablishedClaim]
    · simp [hmr, policy_domain.rejected, EstablishedClaim]
  · simp [hpr, policy_domain.rejected, EstablishedClaim]

structure WeightShape (actions : alloc.vec.Vec policy_certificate.PolicyAction)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (policy bias : Slice num.Q)
    (state : Std.Usize) : Prop where
  gains_length : gains.val.length = actions.val.length
  policy_length : policy.val.length = actions.val.length
  state_index : state.val < bias.val.length
  gain_rows : ∀ a (ha : a < actions.val.length) (hg : a < gains.val.length),
    (gains.val[a]'hg).val.length = (actions.val[a]'ha).outcomes.val.length
  successors : ∀ action ∈ actions.val, ∀ outcome ∈ action.outcomes.val,
    outcome.next_state.val < bias.val.length

def actionWeights (actions : alloc.vec.Vec policy_certificate.PolicyAction)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (policy bias : Slice num.Q)
    (rate : num.Q) (state : Std.Usize) (shape : WeightShape actions gains policy bias state)
    (a : Fin actions.val.length) : List (ℚ × ℚ) :=
  let action := actions.val[a.val]'a.isLt
  let hg : a.val < gains.val.length := by rw [shape.gains_length]; exact a.isLt
  let hp : a.val < policy.val.length := by rw [shape.policy_length]; exact a.isLt
  List.ofFn (fun o : Fin action.outcomes.val.length =>
    if action.from_state = state then
      let gain := (gains.val[a.val]'hg).val[o.val]'(by rw [shape.gain_rows a.val a.isLt hg]; exact o.isLt)
      let outcome := action.outcomes.val[o.val]'o.isLt
      let hn := shape.successors action (List.getElem_mem a.isLt) outcome (List.getElem_mem o.isLt)
      (absQ (policy.val[a.val]'hp) *
        (absQ gain.lower + absQ (bias.val[outcome.next_state.val]'hn) - absQ (bias.val[state.val]'shape.state_index)),
       -(absQ (policy.val[a.val]'hp) * absQ rate))
    else (0, 0))

def weightRows (actions : alloc.vec.Vec policy_certificate.PolicyAction)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (policy bias : Slice num.Q)
    (rate : num.Q) (state : Std.Usize) (shape : WeightShape actions gains policy bias state) :
    List (List (ℚ × ℚ)) :=
  List.ofFn (fun a => actionWeights actions gains policy bias rate state shape a)

def lowerWeights (actions : alloc.vec.Vec policy_certificate.PolicyAction)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (policy bias : Slice num.Q)
    (rate : num.Q) (state : Std.Usize) (shape : WeightShape actions gains policy bias state) : List (ℚ × ℚ) :=
  (weightRows actions gains policy bias rate state shape).flatten

structure WeightResources (actions : alloc.vec.Vec policy_certificate.PolicyAction)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (policy bias : Slice num.Q)
    (rate : num.Q) (state : Std.Usize) (shape : WeightShape actions gains policy bias state) (B : Nat) : Prop where
  gains_wf : ∀ row ∈ gains.val, ∀ interval ∈ row.val, QWF interval.lower ∧ qLimbs interval.lower ≤ B
  policy_wf : SliceWF policy B
  bias_wf : SliceWF bias B
  rate_wf : QWF rate
  rate_size : qLimbs rate ≤ B
  actions_length : actions.val.length < Usize.max
  total_length : (lowerWeights actions gains policy bias rate state shape).length < Usize.max
  arithmetic : 8 * B + 16 < Usize.max

def PairValues (probability occupation : alloc.vec.Vec num.Q) (weights : List (ℚ × ℚ)) (B : Nat) : Prop :=
  probability.val.map absQ = weights.map Prod.fst ∧ occupation.val.map absQ = weights.map Prod.snd ∧
  SliceWF (alloc.vec.Vec.deref probability) B ∧ SliceWF (alloc.vec.Vec.deref occupation) B

private theorem pair_values_lengths (probability occupation : alloc.vec.Vec num.Q)
    (weights : List (ℚ × ℚ)) (B : Nat) (h : PairValues probability occupation weights B) :
    probability.val.length = weights.length ∧ occupation.val.length = weights.length := by
  exact ⟨by simpa using congrArg List.length h.1, by simpa using congrArg List.length h.2.1⟩

private theorem pair_values_append (probability occupation nextProbability nextOccupation : alloc.vec.Vec num.Q)
    (weights : List (ℚ × ℚ)) (B : Nat) (p m : num.Q) (weight : ℚ × ℚ)
    (h : PairValues probability occupation weights B)
    (hp : nextProbability.val = probability.val ++ [p]) (hm : nextOccupation.val = occupation.val ++ [m])
    (hpwf : QWF p) (hmwf : QWF m) (hpb : qLimbs p ≤ B) (hmb : qLimbs m ≤ B)
    (hpvalue : absQ p = weight.1) (hmvalue : absQ m = weight.2) :
    PairValues nextProbability nextOccupation (weights ++ [weight]) B := by
  refine ⟨by simp [hp, h.1, hpvalue], by simp [hm, h.2.1, hmvalue], ?_, ?_⟩
  · intro q hq
    have hmember : q ∈ probability.val ++ [p] := by simpa [alloc.vec.Vec.deref, hp] using hq
    rcases List.mem_append.mp hmember with hold | hnew
    · exact h.2.2.1 q (by simpa [alloc.vec.Vec.deref] using hold)
    · have : q = p := by simpa using hnew
      subst q
      exact ⟨hpwf, hpb⟩
  · intro q hq
    have hmember : q ∈ occupation.val ++ [m] := by simpa [alloc.vec.Vec.deref, hm] using hq
    rcases List.mem_append.mp hmember with hold | hnew
    · exact h.2.2.2 q (by simpa [alloc.vec.Vec.deref] using hold)
    · have : q = m := by simpa using hnew
      subst q
      exact ⟨hmwf, hmb⟩

private theorem lower_action_weights_spec (actions : alloc.vec.Vec policy_certificate.PolicyAction)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (policy bias : Slice num.Q)
    (rate : num.Q) (state action : Std.Usize) (shape : WeightShape actions gains policy bias state)
    (B : Nat) (resources : WeightResources actions gains policy bias rate state shape B)
    (ha : action.val < actions.val.length) (initialProbability initialOccupation : alloc.vec.Vec num.Q)
    (earlier : List (ℚ × ℚ))
    (hinitial : PairValues initialProbability initialOccupation earlier (4 * B + 4))
    (hspace : earlier.length + (actions.val[action.val]'ha).outcomes.val.length < Usize.max) :
    policy_domain.lower_objective_loop0_loop0 actions gains policy bias rate state initialProbability initialOccupation
      action .None false 0#usize ⦃ result =>
      result.2.2.1 = .None ∧ result.2.2.2 = false ∧
      PairValues result.1 result.2.1
        (earlier ++ actionWeights actions gains policy bias rate state shape ⟨action.val, ha⟩) (4 * B + 4) ⦄ := by
  let row := actionWeights actions gains policy bias rate state shape ⟨action.val, ha⟩
  have hrowlen : row.length = (actions.val[action.val]'ha).outcomes.val.length := by simp [row, actionWeights]
  have hg : action.val < gains.val.length := by rw [shape.gains_length]; exact ha
  have hp : action.val < policy.val.length := by rw [shape.policy_length]; exact ha
  have hgainlen := shape.gain_rows action.val ha hg
  have hpolicy := resources.policy_wf (policy.val[action.val]'hp) (List.getElem_mem hp)
  have hcurrent := resources.bias_wf (bias.val[state.val]'shape.state_index) (List.getElem_mem shape.state_index)
  have hrate := resources.rate_size
  have hcapacity := resources.arithmetic
  unfold policy_domain.lower_objective_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec num.Q × alloc.vec.Vec num.Q × opt.Opt certificate.RejectReason × Bool × Std.Usize =>
      row.length - s.2.2.2.2.val)
    (inv := fun (p, m, failure, stopped, i) => i.val ≤ row.length ∧ failure = .None ∧ stopped = false ∧
      PairValues p m (earlier ++ row.take i.val) (4 * B + 4))
  · rintro ⟨p, m, failure, stopped, i⟩ ⟨hile, rfl, rfl, hpair⟩
    dsimp only at *
    unfold policy_domain.lower_objective_loop0_loop0.body
    rw [alloc.vec.Vec.index_slice_index,
      eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec actions action ha)]
    simp only [ok_bind]
    by_cases hlt : i < alloc.vec.Vec.len (actions.val[action.val]'ha).outcomes
    · rw [ite_eq_left hlt]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hi : i.val < (actions.val[action.val]'ha).outcomes.val.length := by
        simpa [alloc.vec.Vec.len] using hlt
      have hir : i.val < row.length := by omega
      have hig : i.val < (gains.val[action.val]'hg).val.length := by omega
      have hnext := shape.successors _ (List.getElem_mem ha) _ (List.getElem_mem hi)
      rw [alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec (actions.val[action.val]'ha).outcomes i hi)]
      simp only [ok_bind]
      have hnextNot : ¬(actions.val[action.val]'ha).outcomes.val[i.val].next_state ≥ Slice.len bias := by
        simpa [Slice.len] using Nat.not_le_of_gt hnext
      rw [ite_eq_right hnextNot]
      have hlengths := pair_values_lengths p m _ _ hpair
      have hpl : p.val.length = earlier.length + i.val := by
        simpa [List.length_take, Nat.min_eq_left hile] using hlengths.1
      have hml : m.val.length = earlier.length + i.val := by
        simpa [List.length_take, Nat.min_eq_left hile] using hlengths.2
      apply WP.spec_bind (Pₘ := fun output : alloc.vec.Vec num.Q × alloc.vec.Vec num.Q ×
          opt.Opt certificate.RejectReason × Bool => output.2.2.1 = .None ∧ output.2.2.2 = false ∧
        PairValues output.1 output.2.1 (earlier ++ row.take (i.val + 1)) (4 * B + 4))
      · apply WP.spec_bind (Pₘ := fun output : alloc.vec.Vec num.Q × alloc.vec.Vec num.Q =>
          PairValues output.1 output.2 (earlier ++ row.take (i.val + 1)) (4 * B + 4))
        · by_cases hactive : (actions.val[action.val]'ha).from_state = state
          · rw [ite_eq_left hactive]
            rw [eq_ok_of_spec_eq (Slice.index_usize_spec gains action hg)]
            simp only [ok_bind, alloc.vec.Vec.index_slice_index]
            rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec (gains.val[action.val]'hg) i hig),
              eq_ok_of_spec_eq (Slice.index_usize_spec bias _ hnext)]
            simp only [ok_bind]
            have hgain := resources.gains_wf _ (List.getElem_mem hg) _ (List.getElem_mem hig)
            have hbnext := resources.bias_wf _ (List.getElem_mem hnext)
            apply WP.spec_bind (q_add_spec _ _ hgain.1 hbnext.1 (by omega))
            intro first ⟨hfirst, hfirstwf, hfirstb⟩
            rw [eq_ok_of_spec_eq (Slice.index_usize_spec bias state shape.state_index)]
            simp only [ok_bind]
            apply WP.spec_bind (q_sub_spec _ _ hfirstwf hcurrent.1 (by omega))
            intro value ⟨hvalue, hvwf, hvb⟩
            rw [eq_ok_of_spec_eq (Slice.index_usize_spec policy action hp)]
            simp only [ok_bind]
            apply WP.spec_bind (q_mul_spec _ _ hpolicy.1 hvwf (by omega))
            intro pweight ⟨hpweight, hpweightwf, hpweightb⟩
            apply WP.spec_bind (alloc.vec.Vec.push_spec p pweight (by omega))
            intro p1 hp1
            apply WP.spec_bind (q_mul_spec _ _ hpolicy.1 resources.rate_wf (by omega))
            intro weightedRate ⟨hweightedRate, hweightedRatewf, hweightedRateb⟩
            apply WP.spec_bind (q_neg_spec _ hweightedRatewf)
            intro mweight ⟨hmweight, hmweightwf, hmweightb⟩
            apply WP.spec_bind (alloc.vec.Vec.push_spec m mweight (by omega))
            intro m1 hm1
            rw [spec_ok]
            rw [List.take_succ_eq_append_getElem hir, ← List.append_assoc]
            apply pair_values_append p m p1 m1 _ _ pweight mweight (row[i.val]'hir)
              hpair hp1 hm1 hpweightwf hmweightwf (by omega) (by omega)
            · simp only [row, actionWeights, List.getElem_ofFn, hactive, ↓reduceIte]
              rw [hpweight, hvalue, hfirst]
            · simp only [row, actionWeights, List.getElem_ofFn, hactive, ↓reduceIte]
              rw [hmweight, hweightedRate]
          · rw [ite_eq_right hactive]
            apply WP.spec_bind q_zero_spec
            intro zero ⟨hzero, hzerowf, hzerob⟩
            apply WP.spec_bind (alloc.vec.Vec.push_spec p zero (by omega))
            intro p1 hp1
            apply WP.spec_bind (alloc.vec.Vec.push_spec m zero (by omega))
            intro m1 hm1
            rw [spec_ok]
            rw [List.take_succ_eq_append_getElem hir, ← List.append_assoc]
            apply pair_values_append p m p1 m1 _ _ zero zero (row[i.val]'hir)
              hpair hp1 hm1 hzerowf hzerowf (by omega) (by omega)
            · simpa only [row, actionWeights, List.getElem_ofFn, hactive, ↓reduceIte] using hzero
            · simpa only [row, actionWeights, List.getElem_ofFn, hactive, ↓reduceIte] using hzero
        · rintro ⟨p1, m1⟩ hnextPair
          change (ok (p1, m1, (opt.Opt.None : opt.Opt certificate.RejectReason), false)) ⦃ output =>
            output.2.2.1 = .None ∧ output.2.2.2 = false ∧
            PairValues output.1 output.2.1 (earlier ++ row.take (i.val + 1)) (4 * B + 4) ⦄
          rw [spec_ok]
          exact ⟨rfl, rfl, hnextPair⟩
      · rintro ⟨p1, m1, failure1, stopped1⟩ ⟨rfl, rfl, hnextPair⟩
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro i1 hi1
        have hi1v : i1.val = i.val + 1 := by simpa using hi1
        rw [spec_ok]
        dsimp only
        exact ⟨⟨by omega, rfl, rfl, by simpa only [hi1v] using hnextPair⟩, by omega⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = row.length := by
        have : ¬i.val < (actions.val[action.val]'ha).outcomes.val.length := by
          simpa [alloc.vec.Vec.len] using hlt
        omega
      refine ⟨rfl, rfl, ?_⟩
      simpa only [hend, List.take_length] using hpair
  · simpa using
      (show 0 ≤ row.length ∧ (opt.Opt.None : opt.Opt certificate.RejectReason) = .None ∧ false = false ∧
        PairValues initialProbability initialOccupation earlier (4 * B + 4) from ⟨Nat.zero_le _, rfl, rfl, hinitial⟩)

private theorem flatten_take_length_le {α : Type} (rows : List (List α)) (n : Nat) :
    (rows.take n).flatten.length ≤ rows.flatten.length := by
  have hsplit : rows.flatten = (rows.take n).flatten ++ (rows.drop n).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  rw [hsplit, List.length_append]
  omega

theorem lower_weights_spec (actions : alloc.vec.Vec policy_certificate.PolicyAction)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (policy bias : Slice num.Q)
    (rate : num.Q) (state : Std.Usize) (shape : WeightShape actions gains policy bias state)
    (B : Nat) (resources : WeightResources actions gains policy bias rate state shape B) :
    policy_domain.lower_objective_loop0 actions gains policy bias rate state
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize .None false ⦃ result =>
      result.2.2 = .None ∧ PairValues result.1 result.2.1
        (lowerWeights actions gains policy bias rate state shape) (4 * B + 4) ⦄ := by
  let rows := weightRows actions gains policy bias rate state shape
  have hrowslen : rows.length = actions.val.length := by simp [rows, weightRows]
  have hactlen := resources.actions_length
  have htotal := resources.total_length
  unfold policy_domain.lower_objective_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec num.Q × alloc.vec.Vec num.Q × Std.Usize × opt.Opt certificate.RejectReason × Bool =>
      actions.val.length - s.2.2.1.val)
    (inv := fun (p, m, a, failure, stopped) => a.val ≤ actions.val.length ∧ failure = .None ∧ stopped = false ∧
      PairValues p m (rows.take a.val).flatten (4 * B + 4))
  · rintro ⟨p, m, a, failure, stopped⟩ ⟨hale, rfl, rfl, hpair⟩
    dsimp only at *
    unfold policy_domain.lower_objective_loop0.body
    by_cases hlt : a < alloc.vec.Vec.len actions
    · rw [ite_eq_left hlt]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have ha : a.val < actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have hg : a.val < gains.val.length := by rw [shape.gains_length]; exact ha
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec gains a hg)]
      simp only [ok_bind, alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec actions a ha)]
      simp only [ok_bind]
      have hroweq : alloc.vec.Vec.len (gains.val[a.val]'hg) =
          alloc.vec.Vec.len (actions.val[a.val]'ha).outcomes := by
        apply UScalar.eq_of_val_eq
        simpa [alloc.vec.Vec.len] using shape.gain_rows a.val ha hg
      simp only [hroweq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hprefix : (rows.take (a.val + 1)).flatten = (rows.take a.val).flatten ++
          actionWeights actions gains policy bias rate state shape ⟨a.val, ha⟩ := by
        rw [List.take_succ_eq_append_getElem (by omega), List.flatten_append]
        simp [rows, weightRows]
      have hbound := flatten_take_length_le rows (a.val + 1)
      rw [hprefix, List.length_append] at hbound
      have hrowlen : (actionWeights actions gains policy bias rate state shape ⟨a.val, ha⟩).length =
          (actions.val[a.val]'ha).outcomes.val.length := by simp [actionWeights]
      rw [hrowlen] at hbound
      have hspace : (rows.take a.val).flatten.length + (actions.val[a.val]'ha).outcomes.val.length < Usize.max :=
        lt_of_le_of_lt hbound htotal
      apply WP.spec_bind (lower_action_weights_spec actions gains policy bias rate state a shape B resources ha
        p m (rows.take a.val).flatten hpair hspace)
      rintro ⟨p1, m1, failure1, stopped1⟩ ⟨rfl, rfl, hnextPair⟩
      apply WP.spec_bind (Usize.add_spec (x := a) (y := 1#usize) (by simp; omega))
      intro a1 ha1
      have ha1v : a1.val = a.val + 1 := by simpa using ha1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, rfl, rfl, ?_⟩, by omega⟩
      simpa only [ha1v, hprefix] using hnextPair
    · rw [ite_eq_right hlt, spec_ok]
      have hend : a.val = rows.length := by
        have : ¬a.val < actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      refine ⟨rfl, ?_⟩
      simpa only [hend, List.take_length, lowerWeights, rows] using hpair
  · simp [PairValues, SliceWF, alloc.vec.Vec.new, alloc.vec.Vec.deref]

def weightObjective (domain : policy_domain.PolicyMomentDomain) (weights : List (ℚ × ℚ)) (j : Nat) : ℚ :=
  (∑ i ∈ Finset.range domain.probability.rows.val,
    entry domain.probability i j * (weights.map Prod.fst).getD i 0) +
  (∑ i ∈ Finset.range domain.occupation.rows.val,
    entry domain.occupation i j * (weights.map Prod.snd).getD i 0)

private theorem abs_getD_map (values : List num.Q) (i : Nat) :
    absQ (values.getD i .Zero) = (values.map absQ).getD i 0 := by
  change absQ (values.getD i .Zero) = (values.map absQ).getD i (absQ .Zero)
  simp only [List.getD_map]

theorem moment_objective_weights (domain : policy_domain.PolicyMomentDomain)
    (probability occupation : alloc.vec.Vec num.Q) (weights : List (ℚ × ℚ)) (B j : Nat)
    (hpair : PairValues probability occupation weights B)
    (hp : SparseStructure domain.probability) (hm : SparseStructure domain.occupation) :
    momentObjective domain (alloc.vec.Vec.deref probability) (alloc.vec.Vec.deref occupation) j =
      weightObjective domain weights j := by
  unfold momentObjective weightObjective
  rw [productValue_column _ _ _ hp, productValue_column _ _ _ hm]
  simp only [alloc.vec.Vec.deref, Slice.from_val, abs_getD_map, hpair.1, hpair.2.1]

def LowerObjectiveEvidence (domain : policy_domain.PolicyMomentDomain) (weights : List (ℚ × ℚ))
    (B : Nat) (objective : alloc.vec.Vec num.Q) : Prop :=
  domain.probability.columns = domain.constraints.columns ∧
  domain.occupation.columns = domain.constraints.columns ∧
  weights.length = domain.probability.rows.val ∧ weights.length = domain.occupation.rows.val ∧
  SparseStructure domain.probability ∧ SparseStructure domain.occupation ∧
  VectorResult objective domain.constraints.columns.val (weightObjective domain weights) (objectiveStorage domain B)

/-- The extracted arithmetic constructs every action/outcome coefficient before projection. -/
theorem lower_objective_spec (model : policy_certificate.PolicyModel)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (policy bias : Slice num.Q)
    (rate : num.Q) (law state : Std.Usize)
    (hl : law.val < model.laws.val.length) (hbias : bias.val.length = model.states.val.length)
    (shape : WeightShape model.actions gains policy bias state) (B : Nat)
    (resources : WeightResources model.actions gains policy bias rate state shape B)
    (hp : MatrixResources (model.laws.val[law.val]'hl).domain.probability (4 * B + 4))
    (hm : MatrixResources (model.laws.val[law.val]'hl).domain.occupation (4 * B + 4))
    (hcap : 2 * (projectionStorage (model.laws.val[law.val]'hl).domain.probability (4 * B + 4) +
      projectionStorage (model.laws.val[law.val]'hl).domain.occupation (4 * B + 4)) + 4 < Usize.max) :
    policy_domain.lower_objective model gains policy bias rate law state ⦃ verdict =>
      EstablishedClaim verdict (LowerObjectiveEvidence (model.laws.val[law.val]'hl).domain
        (lowerWeights model.actions gains policy bias rate state shape) (4 * B + 4)) ⦄ := by
  have hlnot : ¬law ≥ alloc.vec.Vec.len model.laws := by simpa [alloc.vec.Vec.len] using Nat.not_le_of_gt hl
  have hsnot : ¬state ≥ alloc.vec.Vec.len model.states := by
    have hstate := shape.state_index
    simpa [alloc.vec.Vec.len, ← hbias] using Nat.not_le_of_gt hstate
  have hgeq : Slice.len gains = alloc.vec.Vec.len model.actions := by
    apply UScalar.eq_of_val_eq
    simpa [Slice.len, alloc.vec.Vec.len] using shape.gains_length
  have hpeq : Slice.len policy = alloc.vec.Vec.len model.actions := by
    apply UScalar.eq_of_val_eq
    simpa [Slice.len, alloc.vec.Vec.len] using shape.policy_length
  have hbeq : Slice.len bias = alloc.vec.Vec.len model.states := by
    apply UScalar.eq_of_val_eq
    simpa [Slice.len, alloc.vec.Vec.len] using hbias
  unfold policy_domain.lower_objective
  simp only [hlnot, hsnot, ↓reduceIte, hgeq, hpeq, hbeq, bne_self_eq_false, Bool.false_eq_true]
  apply WP.spec_bind (lower_weights_spec model.actions gains policy bias rate state shape B resources)
  rintro ⟨probability, occupation, failure⟩ ⟨rfl, hpair⟩
  rw [alloc.vec.Vec.index_slice_index,
    eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.laws law hl)]
  simp only [ok_bind]
  refine spec_mono (moment_objective_spec _ (alloc.vec.Vec.deref probability) (alloc.vec.Vec.deref occupation)
    (4 * B + 4) hp hm hpair.2.2.1 hpair.2.2.2 hcap) ?_
  intro verdict hobjective
  cases verdict with
  | Rejected reason => trivial
  | Refuted kind loc violation => trivial
  | Established objective =>
    obtain ⟨hpc, hmc, hpinput, hminput, hpstructure, hmstructure, hvalues⟩ := hobjective
    have hlengths := pair_values_lengths _ _ _ _ hpair
    refine ⟨hpc, hmc, ?_, ?_, hpstructure, hmstructure, hvalues.1, hvalues.2.1, ?_⟩
    · simpa only [alloc.vec.Vec.deref, Slice.from_val, hlengths.1] using hpinput
    · simpa only [alloc.vec.Vec.deref, Slice.from_val, hlengths.2] using hminput
    · intro j hj
      rw [hvalues.2.2 j hj]
      exact moment_objective_weights _ _ _ _ _ j hpair hpstructure hmstructure

def DualEvidence (matrix : sparse.SparseMatrix) (objective dual : Slice num.Q) : Prop :=
  objective.val.length = matrix.columns.val ∧ dual.val.length = matrix.rows.val ∧
  SparseStructure matrix ∧ SparseDualFeasible matrix objective dual

theorem check_dual_total_spec (matrix : sparse.SparseMatrix) (objective dual : Slice num.Q)
    (B : Nat) (hm : MatrixResources matrix B) (hc : SliceWF objective B) (hd : SliceWF dual B) :
    sparse.check_sparse_dual matrix objective dual ⦃ verdict =>
      EstablishedClaim verdict (fun value => value = true ∧ DualEvidence matrix objective dual) ⦄ := by
  by_cases hcshape : Slice.len objective = matrix.columns
  · by_cases hdshape : Slice.len dual = matrix.rows
    · have hclen : objective.val.length = matrix.columns.val := by simpa [Slice.len] using congrArg UScalar.val hcshape
      have hdlen : dual.val.length = matrix.rows.val := by simpa [Slice.len] using congrArg UScalar.val hdshape
      refine spec_mono (check_sparse_dual_spec matrix objective dual B hclen hdlen hm.wf hc hd
        hm.entries hm.rows hm.columns hm.arithmetic) ?_
      intro verdict h
      cases verdict with
      | Rejected reason => trivial
      | Refuted kind loc violation => trivial
      | Established value => exact ⟨h.1, hclen, hdlen, h.2⟩
    · unfold sparse.check_sparse_dual
      simp [hcshape, hdshape, EstablishedClaim]
  · unfold sparse.check_sparse_dual
    simp [hcshape, EstablishedClaim]

theorem dot_q_total_spec (a b : Slice num.Q) (B : Nat) (ha : SliceWF a B) (hb : SliceWF b B)
    (hlen : a.val.length < Usize.max)
    (hcap : 2 * (a.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max) :
    certificate.dot_q a b ⦃ result =>
      match result with
      | .None => True
      | .Some value => a.val.length = b.val.length ∧ absQ value = dot a b ∧ QWF value ⦄ := by
  by_cases hshape : Slice.len a = Slice.len b
  · have hlength : a.val.length = b.val.length := by simpa [Slice.len] using congrArg UScalar.val hshape
    refine spec_mono (dot_q_spec a b B ha hb hlength hlen hcap) ?_
    intro result hresult
    cases result with
    | None => exact False.elim hresult
    | Some value => exact ⟨hlength, hresult.1, hresult.2.1⟩
  · unfold certificate.dot_q
    simp [hshape]

structure LowerDualEvidence (domain : policy_domain.PolicyMomentDomain)
    (weights : List (ℚ × ℚ)) (dual : Slice num.Q) : Prop where
  constraint_structure : SparseStructure domain.constraints
  rhs_length : domain.rhs.val.length = domain.constraints.rows.val
  dual_length : dual.val.length = domain.constraints.rows.val
  probability_columns : domain.probability.columns = domain.constraints.columns
  occupation_columns : domain.occupation.columns = domain.constraints.columns
  probability_rows : weights.length = domain.probability.rows.val
  occupation_rows : weights.length = domain.occupation.rows.val
  probability_structure : SparseStructure domain.probability
  occupation_structure : SparseStructure domain.occupation
  inequalities : ∀ j, j < domain.constraints.columns.val →
    productValue domain.constraints dual true j ≤ weightObjective domain weights j
  rhs_nonnegative : 0 ≤ dot (alloc.vec.Vec.deref domain.rhs) dual

def RegionFeasible (domain : policy_domain.PolicyMomentDomain)
    (lift : Fin domain.constraints.columns.val → ℚ) : Prop :=
  SemArb.World.LinearCertificates.PrimalFeasible (sparseMatrixAbs domain.constraints)
    (absVector (alloc.vec.Vec.deref domain.rhs) domain.constraints.rows.val) lift

def RegionLowerBound (domain : policy_domain.PolicyMomentDomain) (weights : List (ℚ × ℚ)) : Prop :=
  ∀ lift : Fin domain.constraints.columns.val → ℚ, RegionFeasible domain lift →
    0 ≤ SemArb.World.LinearCertificates.dot (fun j => weightObjective domain weights j.val) lift

/-- The checked dual bounds every real rational lift in the region, not only a submitted member. -/
theorem lower_dual_universal (domain : policy_domain.PolicyMomentDomain) (weights : List (ℚ × ℚ))
    (dual : Slice num.Q) (evidence : LowerDualEvidence domain weights dual) : RegionLowerBound domain weights := by
  intro lift hfeasible
  have hdual : SemArb.World.LinearCertificates.DualFeasible (sparseMatrixAbs domain.constraints)
      (fun j => weightObjective domain weights j.val) (absVector dual domain.constraints.rows.val) := by
    intro j
    have h := evidence.inequalities j.val j.isLt
    rw [← denseMatrix_column_dot domain.constraints dual j.val j.isLt evidence.constraint_structure] at h
    rw [columnDot_fin _ dual domain.constraints.rows.val domain.constraints.columns.val j
      (denseMatrix_shape domain.constraints).1] at h
    exact h
  have hdvalue : dot (alloc.vec.Vec.deref domain.rhs) dual =
      SemArb.World.LinearCertificates.dot (absVector dual domain.constraints.rows.val)
        (absVector (alloc.vec.Vec.deref domain.rhs) domain.constraints.rows.val) := by
    rw [dot_fin _ dual domain.constraints.rows.val
      (by simpa [alloc.vec.Vec.deref] using evidence.rhs_length)]
    unfold SemArb.World.LinearCertificates.dot
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hbound := SemArb.World.LinearCertificates.weak_duality (sparseMatrixAbs domain.constraints)
    (absVector (alloc.vec.Vec.deref domain.rhs) domain.constraints.rows.val)
    (absVector dual domain.constraints.rows.val) (fun j => weightObjective domain weights j.val)
    lift hfeasible hdual
  rw [← hdvalue] at hbound
  exact le_trans evidence.rhs_nonnegative hbound

def jointFunctional (domain : policy_domain.PolicyMomentDomain) (weights : List (ℚ × ℚ))
    (lift : Fin domain.constraints.columns.val → ℚ) : ℚ :=
  (∑ i ∈ Finset.range domain.probability.rows.val, (weights.map Prod.fst).getD i 0 *
    ∑ j : Fin domain.constraints.columns.val, entry domain.probability i j.val * lift j) +
  (∑ i ∈ Finset.range domain.occupation.rows.val, (weights.map Prod.snd).getD i 0 *
    ∑ j : Fin domain.constraints.columns.val, entry domain.occupation i j.val * lift j)

/-- Both projected moments are evaluated at one and the same lift. -/
theorem weight_objective_evaluation (domain : policy_domain.PolicyMomentDomain)
    (weights : List (ℚ × ℚ)) (lift : Fin domain.constraints.columns.val → ℚ) :
    SemArb.World.LinearCertificates.dot (fun j => weightObjective domain weights j.val) lift =
      jointFunctional domain weights lift := by
  unfold SemArb.World.LinearCertificates.dot weightObjective jointFunctional
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> rw [Finset.sum_comm] <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    apply Finset.sum_congr rfl <;> intro j _ <;> ring

structure LowerStateResources (model : policy_certificate.PolicyModel)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (witness : policy_certificate.PolicyWitness)
    (law state : Std.Usize) (hl : law.val < model.laws.val.length)
    (hb : law.val < witness.lower_bias.val.length) (hd : law.val < witness.lower_domain_duals.val.length)
    (hs : state.val < (witness.lower_domain_duals.val[law.val]'hd).val.length) (B C : Nat) : Prop where
  bias_length : (witness.lower_bias.val[law.val]'hb).val.length = model.states.val.length
  shape : WeightShape model.actions gains (alloc.vec.Vec.deref witness.action_probability)
    (alloc.vec.Vec.deref (witness.lower_bias.val[law.val]'hb)) state
  weights : WeightResources model.actions gains (alloc.vec.Vec.deref witness.action_probability)
    (alloc.vec.Vec.deref (witness.lower_bias.val[law.val]'hb)) witness.lower_rate state shape B
  probability : MatrixResources (model.laws.val[law.val]'hl).domain.probability (4 * B + 4)
  occupation : MatrixResources (model.laws.val[law.val]'hl).domain.occupation (4 * B + 4)
  projection_add : 2 * (projectionStorage (model.laws.val[law.val]'hl).domain.probability (4 * B + 4) +
    projectionStorage (model.laws.val[law.val]'hl).domain.occupation (4 * B + 4)) + 4 < Usize.max
  constraints : MatrixResources (model.laws.val[law.val]'hl).domain.constraints C
  objective_size : objectiveStorage (model.laws.val[law.val]'hl).domain (4 * B + 4) ≤ C
  dual_wf : SliceWF (alloc.vec.Vec.deref ((witness.lower_domain_duals.val[law.val]'hd).val[state.val]'hs)) C
  rhs_wf : SliceWF (alloc.vec.Vec.deref (model.laws.val[law.val]'hl).domain.rhs) C
  rhs_index : (model.laws.val[law.val]'hl).domain.rhs.val.length < Usize.max
  dot_capacity :
    2 * ((model.laws.val[law.val]'hl).domain.rhs.val.length * (2 * C + 1) + 2 * C) + 4 < Usize.max

/-- Actual Aᵀdual≤objective and bᵀdual≥0 checks certify a whole-region lower functional. -/
theorem check_lower_state_spec (model : policy_certificate.PolicyModel)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (witness : policy_certificate.PolicyWitness)
    (law state : Std.Usize) (hl : law.val < model.laws.val.length)
    (hb : law.val < witness.lower_bias.val.length) (hd : law.val < witness.lower_domain_duals.val.length)
    (hs : state.val < (witness.lower_domain_duals.val[law.val]'hd).val.length) (B C : Nat)
    (resources : LowerStateResources model gains witness law state hl hb hd hs B C) :
    policy_domain.check_lower_state model gains witness law state ⦃ verdict =>
      EstablishedClaim verdict (fun _ => LowerDualEvidence (model.laws.val[law.val]'hl).domain
        (lowerWeights model.actions gains (alloc.vec.Vec.deref witness.action_probability)
          (alloc.vec.Vec.deref (witness.lower_bias.val[law.val]'hb)) witness.lower_rate state resources.shape)
        (alloc.vec.Vec.deref ((witness.lower_domain_duals.val[law.val]'hd).val[state.val]'hs))) ⦄ := by
  unfold policy_domain.check_lower_state
  rw [alloc.vec.Vec.index_slice_index,
    eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec witness.lower_bias law hb)]
  simp only [ok_bind]
  apply WP.spec_bind (lower_objective_spec model gains (alloc.vec.Vec.deref witness.action_probability)
    (alloc.vec.Vec.deref (witness.lower_bias.val[law.val]'hb)) witness.lower_rate law state hl
    (by simpa [alloc.vec.Vec.deref] using resources.bias_length) resources.shape B resources.weights
    resources.probability resources.occupation resources.projection_add)
  intro objectiveResult hobjective
  cases objectiveResult with
  | Rejected reason => simp [policy_domain.rejected, EstablishedClaim]
  | Refuted kind loc violation => simp [EstablishedClaim]
  | Established objective =>
    obtain ⟨hpc, hmc, hpr, hmr, hps, hms, hvalues⟩ := hobjective
    simp only [alloc.vec.Vec.index_slice_index]
    rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.laws law hl),
      eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec witness.lower_domain_duals law hd)]
    simp only [ok_bind]
    rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec (witness.lower_domain_duals.val[law.val]'hd) state hs)]
    simp only [ok_bind]
    have hobjectivewf : SliceWF (alloc.vec.Vec.deref objective) C := by
      intro q hq
      exact ⟨(hvalues.2.1 q hq).1, le_trans (hvalues.2.1 q hq).2 resources.objective_size⟩
    apply WP.spec_bind (check_dual_total_spec _ (alloc.vec.Vec.deref objective)
      (alloc.vec.Vec.deref ((witness.lower_domain_duals.val[law.val]'hd).val[state.val]'hs))
      C resources.constraints hobjectivewf resources.dual_wf)
    intro dualResult hdual
    cases dualResult with
    | Rejected reason => simp [policy_domain.rejected, EstablishedClaim]
    | Refuted kind loc violation => simp [EstablishedClaim]
    | Established checked =>
      obtain ⟨_, hcshape, hdshape, hstructure, hinequalities⟩ := hdual
      dsimp only
      apply WP.spec_bind (dot_q_total_spec (alloc.vec.Vec.deref (model.laws.val[law.val]'hl).domain.rhs)
        (alloc.vec.Vec.deref ((witness.lower_domain_duals.val[law.val]'hd).val[state.val]'hs))
        C resources.rhs_wf resources.dual_wf
        (by simpa [alloc.vec.Vec.deref] using resources.rhs_index)
        (by simpa [alloc.vec.Vec.deref] using resources.dot_capacity))
      intro lower hlower
      cases lower with
      | None => simp [policy_domain.rejected, EstablishedClaim]
      | Some lower =>
        obtain ⟨hrdshape, hvalue, hwf⟩ := hlower
        dsimp only
        apply WP.spec_bind (q_is_negative_spec lower hwf)
        intro negative hnegative
        by_cases hneg : negative = true
        · rw [ite_eq_left hneg]
          apply WP.spec_bind (q_neg_spec lower hwf)
          intro violation _
          simp [EstablishedClaim]
        · rw [ite_eq_right hneg, spec_ok]
          refine ⟨hstructure, ?_, hdshape, hpc, hmc, hpr, hmr, hps, hms, ?_, ?_⟩
          · simpa only [alloc.vec.Vec.deref, Slice.from_val] using hrdshape.trans hdshape
          · intro j hj
            have hineq := hinequalities j (by simpa only [alloc.vec.Vec.deref, Slice.from_val, hvalues.1] using hj)
            simp only [alloc.vec.Vec.deref, Slice.from_val] at hineq
            rw [hvalues.2.2 j hj] at hineq
            exact hineq
          · rw [← hvalue]
            exact le_of_not_gt (fun h => hneg (hnegative.mpr h))

private def Failed (verdict : certificate.Verdict Unit) : Prop :=
  match verdict with
  | .Established _ => False
  | .Refuted _ _ _ | .Rejected _ => True

private def stopScanBody (length : Std.Usize) (check : Std.Usize → Result (certificate.Verdict Unit))
    (index : Std.Usize) (stopped : Bool) (failure : opt.Opt (certificate.Verdict Unit)) :
    Result (ControlFlow (Std.Usize × Bool × opt.Opt (certificate.Verdict Unit))
      (opt.Opt (certificate.Verdict Unit))) := do
  if index < length then
    if stopped then ok (ControlFlow.done failure)
    else
      let verdict ← check index
      let (stopped1, failure1) ← match verdict with
        | .Established _ => ok (stopped, failure)
        | .Refuted _ _ _ => ok (true, opt.Opt.Some verdict)
        | .Rejected reason => ok (true, opt.Opt.Some (.Rejected reason))
      let index1 ← index + 1#usize
      ok (ControlFlow.cont (index1, stopped1, failure1))
  else ok (ControlFlow.done failure)

private theorem stop_scan_spec (length : Std.Usize)
    (check : Std.Usize → Result (certificate.Verdict Unit)) (claim : Nat → Prop)
    (hindex : length.val < Usize.max)
    (hcheck : ∀ i : Std.Usize, i.val < length.val → check i ⦃ v => EstablishedClaim v (fun _ => claim i.val) ⦄) :
    loop (fun s : Std.Usize × Bool × opt.Opt (certificate.Verdict Unit) =>
      stopScanBody length check s.1 s.2.1 s.2.2) (0#usize, false, .None) ⦃ failure =>
      match failure with
      | .None => ∀ j, j < length.val → claim j
      | .Some verdict => Failed verdict ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool × opt.Opt (certificate.Verdict Unit) => length.val - s.1.val)
    (inv := fun (i, stopped, failure) => i.val ≤ length.val ∧
      match failure with
      | .None => stopped = false ∧ ∀ j, j < i.val → claim j
      | .Some verdict => stopped = true ∧ Failed verdict)
  · rintro ⟨i, stopped, failure⟩ ⟨hile, hrest⟩
    dsimp only at *
    cases failure with
    | Some verdict =>
      obtain ⟨rfl, hfailed⟩ := hrest
      unfold stopScanBody
      by_cases hlt : i < length <;> simp only [hlt, ↓reduceIte, spec_ok] <;> exact hfailed
    | None =>
      obtain ⟨rfl, hprior⟩ := hrest
      unfold stopScanBody
      by_cases hlt : i < length
      · rw [ite_eq_left hlt]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hi : i.val < length.val := hlt
        apply WP.spec_bind (hcheck i hi)
        intro verdict hchecked
        cases verdict with
        | Established checked =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro i1 hi1
          have hi1v : i1.val = i.val + 1 := by simpa using hi1
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, rfl, ?_⟩, by omega⟩
          intro j hj
          by_cases hbefore : j < i.val
          · exact hprior j hbefore
          · have : j = i.val := by omega
            subst j
            exact hchecked
        | Refuted kind loc violation =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro i1 hi1
          have hi1v : i1.val = i.val + 1 := by simpa using hi1
          rw [spec_ok]
          dsimp only
          exact ⟨⟨by omega, rfl, trivial⟩, by omega⟩
        | Rejected reason =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro i1 hi1
          have hi1v : i1.val = i.val + 1 := by simpa using hi1
          rw [spec_ok]
          dsimp only
          exact ⟨⟨by omega, rfl, trivial⟩, by omega⟩
      · rw [ite_eq_right hlt, spec_ok]
        have hn : ¬i.val < length.val := hlt
        exact fun j hj => hprior j (by omega)
  · simp

private theorem lower_region_scan_spec (model : policy_certificate.PolicyModel)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (witness : policy_certificate.PolicyWitness)
    (law : Std.Usize) (claim : Nat → Prop) (hlen : model.states.val.length < Usize.max)
    (hcheck : ∀ state : Std.Usize, state.val < model.states.val.length →
      policy_domain.check_lower_state model gains witness law state ⦃ v =>
        EstablishedClaim v (fun _ => claim state.val) ⦄) :
    policy_domain.check_lower_region_loop model.coordinates model.states model.actions model.laws gains
      witness.action_probability witness.law_lifts witness.lower_domain_duals witness.occupancy
      witness.lower_bias witness.upper_law witness.upper_bias witness.lower_rate witness.upper_rate
      witness.maximum_gap law 0#usize false .None ⦃ failure =>
      match failure with
      | .None => ∀ state, state < model.states.val.length → claim state
      | .Some verdict => Failed verdict ⦄ := by
  unfold policy_domain.check_lower_region_loop
  have hbody :
      (fun s : Std.Usize × Bool × opt.Opt (certificate.Verdict Unit) =>
        policy_domain.check_lower_region_loop.body model.coordinates model.states model.actions model.laws gains
          witness.action_probability witness.law_lifts witness.lower_domain_duals witness.occupancy
          witness.lower_bias witness.upper_law witness.upper_bias witness.lower_rate witness.upper_rate
          witness.maximum_gap law s.1 s.2.1 s.2.2) =
      (fun s : Std.Usize × Bool × opt.Opt (certificate.Verdict Unit) =>
        stopScanBody (alloc.vec.Vec.len model.states)
          (fun state => policy_domain.check_lower_state model gains witness law state) s.1 s.2.1 s.2.2) := by
    funext s
    unfold policy_domain.check_lower_region_loop.body stopScanBody
    simp only [policy_domain.rejected, ok_bind]
    rfl
  rw [hbody]
  simpa [alloc.vec.Vec.len] using stop_scan_spec (alloc.vec.Vec.len model.states)
    (fun state => policy_domain.check_lower_state model gains witness law state) claim
    (by simpa [alloc.vec.Vec.len] using hlen) hcheck

def StateLowerBound (domain : policy_domain.PolicyMomentDomain)
    (actions : alloc.vec.Vec policy_certificate.PolicyAction)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (policy bias : Slice num.Q)
    (rate : num.Q) (state : Std.Usize) : Prop :=
  ∃ shape : WeightShape actions gains policy bias state,
    RegionLowerBound domain (lowerWeights actions gains policy bias rate state shape)

structure LowerRegionResources (model : policy_certificate.PolicyModel)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (witness : policy_certificate.PolicyWitness)
    (law : Std.Usize) (hl : law.val < model.laws.val.length)
    (hb : law.val < witness.lower_bias.val.length) (hd : law.val < witness.lower_domain_duals.val.length)
    (B C : Nat) : Prop where
  state_index : model.states.val.length < Usize.max
  states : ∀ state : Std.Usize, state.val < model.states.val.length →
    ∀ hs : state.val < (witness.lower_domain_duals.val[law.val]'hd).val.length,
      LowerStateResources model gains witness law state hl hb hd hs B C

def RegionStatesBound (model : policy_certificate.PolicyModel)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (witness : policy_certificate.PolicyWitness)
    (law : Std.Usize) (hl : law.val < model.laws.val.length) (hb : law.val < witness.lower_bias.val.length) : Prop :=
  ∀ state : Std.Usize, state.val < model.states.val.length →
    StateLowerBound (model.laws.val[law.val]'hl).domain model.actions gains
      (alloc.vec.Vec.deref witness.action_probability) (alloc.vec.Vec.deref (witness.lower_bias.val[law.val]'hb))
      witness.lower_rate state

/-- Every state in this persistent region uses that region's own bias vector. -/
theorem check_lower_region_spec (model : policy_certificate.PolicyModel)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (witness : policy_certificate.PolicyWitness)
    (law count : Std.Usize) (hl : law.val < model.laws.val.length)
    (hb : law.val < witness.lower_bias.val.length) (hd : law.val < witness.lower_domain_duals.val.length)
    (B C : Nat) (resources : LowerRegionResources model gains witness law hl hb hd B C) :
    policy_domain.check_lower_region model gains witness law count ⦃ verdict =>
      EstablishedClaim verdict (fun _ =>
        (model.laws.val[law.val]'hl).domain.probability.rows = count ∧
        (model.laws.val[law.val]'hl).domain.occupation.rows = count ∧
        RegionStatesBound model gains witness law hl hb) ⦄ := by
  unfold policy_domain.check_lower_region
  rw [alloc.vec.Vec.index_slice_index,
    eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.laws law hl)]
  simp only [ok_bind]
  by_cases hp : (model.laws.val[law.val]'hl).domain.probability.rows = count
  · simp only [hp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hm : (model.laws.val[law.val]'hl).domain.occupation.rows = count
    · simp only [hm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec witness.lower_domain_duals law hd)]
      simp only [ok_bind]
      by_cases hs : alloc.vec.Vec.len (witness.lower_domain_duals.val[law.val]'hd) = alloc.vec.Vec.len model.states
      · simp only [hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hslen : (witness.lower_domain_duals.val[law.val]'hd).val.length = model.states.val.length := by
          simpa [alloc.vec.Vec.len] using congrArg UScalar.val hs
        let claim := fun i : Nat => ∀ state : Std.Usize, state.val = i →
          StateLowerBound (model.laws.val[law.val]'hl).domain model.actions gains
            (alloc.vec.Vec.deref witness.action_probability) (alloc.vec.Vec.deref (witness.lower_bias.val[law.val]'hb))
            witness.lower_rate state
        have hcheck : ∀ state : Std.Usize, state.val < model.states.val.length →
            policy_domain.check_lower_state model gains witness law state ⦃ v => EstablishedClaim v (fun _ => claim state.val) ⦄ := by
          intro state hstate
          have hds : state.val < (witness.lower_domain_duals.val[law.val]'hd).val.length := by omega
          let rs := resources.states state hstate hds
          refine spec_mono (check_lower_state_spec model gains witness law state hl hb hd hds B C rs) ?_
          intro verdict h
          cases verdict with
          | Rejected reason => trivial
          | Refuted kind loc violation => trivial
          | Established checked =>
            intro same hsame
            have : same = state := UScalar.eq_of_val_eq hsame
            subst same
            exact ⟨rs.shape, lower_dual_universal _ _ _ h⟩
        apply WP.spec_bind (lower_region_scan_spec model gains witness law claim resources.state_index hcheck)
        intro failure hfailure
        cases failure with
        | None =>
          rw [spec_ok]
          exact ⟨trivial, trivial, fun state hstate => hfailure state.val hstate state rfl⟩
        | Some verdict =>
          rw [spec_ok]
          cases verdict with
          | Established checked => exact False.elim hfailure
          | Refuted kind loc violation => trivial
          | Rejected reason => trivial
      · simp [hs, policy_domain.rejected, EstablishedClaim]
    · simp [hm, policy_domain.rejected, EstablishedClaim]
  · simp [hp, policy_domain.rejected, EstablishedClaim]

/-- Number of source outcomes, in action order. -/
def outcomeCount (model : policy_certificate.PolicyModel) : Nat :=
  (model.actions.val.map (fun action => action.outcomes.val.length)).sum

private theorem outcome_prefix_le (model : policy_certificate.PolicyModel) (n : Nat) :
    ((model.actions.val.take n).map (fun action => action.outcomes.val.length)).sum ≤ outcomeCount model := by
  have hsplit : outcomeCount model =
      ((model.actions.val.take n).map (fun action => action.outcomes.val.length)).sum +
      ((model.actions.val.drop n).map (fun action => action.outcomes.val.length)).sum := by
    unfold outcomeCount
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  rw [hsplit]
  omega

/-- The extracted counter sums every native outcome row; its only premises are index capacity. -/
theorem outcome_count_spec (model : policy_certificate.PolicyModel)
    (ha : model.actions.val.length < Usize.max) (ho : outcomeCount model < Usize.max) :
    policy_domain.outcome_count model ⦃ count => count.val = outcomeCount model ⦄ := by
  unfold policy_domain.outcome_count policy_domain.outcome_count_loop
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Std.Usize => model.actions.val.length - s.2.val)
    (inv := fun s : Std.Usize × Std.Usize => s.2.val ≤ model.actions.val.length ∧
      s.1.val = ((model.actions.val.take s.2.val).map (fun action => action.outcomes.val.length)).sum)
  · rintro ⟨count, action⟩ ⟨hale, hcount⟩
    dsimp only at *
    unfold policy_domain.outcome_count_loop.body
    by_cases hlt : action < alloc.vec.Vec.len model.actions
    · rw [ite_eq_left hlt]
      have hit : action.val < model.actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
      rw [alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.actions action hit)]
      simp only [ok_bind]
      have hstep : ((model.actions.val.take (action.val + 1)).map
          (fun item => item.outcomes.val.length)).sum =
          count.val + (model.actions.val[action.val]'hit).outcomes.val.length := by
        rw [List.take_succ_eq_append_getElem hit, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hcount]
      have hsize := outcome_prefix_le model (action.val + 1)
      rw [hstep] at hsize
      apply WP.spec_bind (Usize.add_spec (x := count)
        (y := alloc.vec.Vec.len (model.actions.val[action.val]'hit).outcomes)
        (by simp only [alloc.vec.Vec.len, Usize.ofNatCore_val_eq]; omega))
      intro count1 hc1
      have hc1v : count1.val = count.val + (model.actions.val[action.val]'hit).outcomes.val.length := by
        simpa [alloc.vec.Vec.len] using hc1
      apply WP.spec_bind (Usize.add_spec (x := action) (y := 1#usize) (by simp; omega))
      intro action1 ha1
      have ha1v : action1.val = action.val + 1 := by simpa using ha1
      rw [spec_ok]
      dsimp only
      exact ⟨⟨by omega, by rw [ha1v, hstep, hc1v]⟩, by omega⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hend : action.val = model.actions.val.length := by
        have : ¬action.val < model.actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa [hend, outcomeCount] using hcount
  · simp

private theorem lower_regions_scan_spec (model : policy_certificate.PolicyModel)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (witness : policy_certificate.PolicyWitness)
    (count : Std.Usize) (claim : Nat → Prop) (hlen : model.laws.val.length < Usize.max)
    (hcheck : ∀ law : Std.Usize, law.val < model.laws.val.length →
      policy_domain.check_lower_region model gains witness law count ⦃ v =>
        EstablishedClaim v (fun _ => claim law.val) ⦄) :
    policy_domain.check_lower_regions_loop model.coordinates model.states model.actions model.laws gains
      witness.action_probability witness.law_lifts witness.lower_domain_duals witness.occupancy
      witness.lower_bias witness.upper_law witness.upper_bias witness.lower_rate witness.upper_rate
      witness.maximum_gap count 0#usize false .None ⦃ failure =>
      match failure with
      | .None => ∀ law, law < model.laws.val.length → claim law
      | .Some verdict => Failed verdict ⦄ := by
  unfold policy_domain.check_lower_regions_loop
  have hbody :
      (fun s : Std.Usize × Bool × opt.Opt (certificate.Verdict Unit) =>
        policy_domain.check_lower_regions_loop.body model.coordinates model.states model.actions model.laws gains
          witness.action_probability witness.law_lifts witness.lower_domain_duals witness.occupancy
          witness.lower_bias witness.upper_law witness.upper_bias witness.lower_rate witness.upper_rate
          witness.maximum_gap count s.1 s.2.1 s.2.2) =
      (fun s : Std.Usize × Bool × opt.Opt (certificate.Verdict Unit) =>
        stopScanBody (alloc.vec.Vec.len model.laws)
          (fun law => policy_domain.check_lower_region model gains witness law count) s.1 s.2.1 s.2.2) := by
    funext s
    unfold policy_domain.check_lower_regions_loop.body stopScanBody
    simp only [policy_domain.rejected, ok_bind]
    rfl
  rw [hbody]
  simpa [alloc.vec.Vec.len] using stop_scan_spec (alloc.vec.Vec.len model.laws)
    (fun law => policy_domain.check_lower_region model gains witness law count) claim
    (by simpa [alloc.vec.Vec.len] using hlen) hcheck

/-- Rational representation, source-array shape, and machine capacity for the actual lower scan.
No feasibility, dual inequality, sign of a bound, or checker result is assumed. -/
structure LowerResources (model : policy_certificate.PolicyModel)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (witness : policy_certificate.PolicyWitness)
    (B C : Nat) : Prop where
  actions_index : model.actions.val.length < Usize.max
  laws_index : model.laws.val.length < Usize.max
  outcomes_index : outcomeCount model < Usize.max
  regions : ∀ law : Std.Usize, ∀ hl : law.val < model.laws.val.length,
    ∀ hb : law.val < witness.lower_bias.val.length,
    ∀ hd : law.val < witness.lower_domain_duals.val.length,
      LowerRegionResources model gains witness law hl hb hd B C

/-- Every source-owned ambiguity region has the same native outcome coordinates, and its
own bias establishes the lower rate for every feasible joint probability/occupation lift. -/
structure AllLowerBounds (model : policy_certificate.PolicyModel)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (witness : policy_certificate.PolicyWitness) : Prop where
  duals_length : witness.lower_domain_duals.val.length = model.laws.val.length
  bias_length : witness.lower_bias.val.length = model.laws.val.length
  regions : ∀ law : Std.Usize, ∀ hl : law.val < model.laws.val.length,
    ∀ hb : law.val < witness.lower_bias.val.length,
      (model.laws.val[law.val]'hl).domain.probability.rows.val = outcomeCount model ∧
      (model.laws.val[law.val]'hl).domain.occupation.rows.val = outcomeCount model ∧
      RegionStatesBound model gains witness law hl hb

/-- Refinement of the actual public lower-region checker, including both dimension guards,
the native outcome counter, every state check, and both stopped scans. -/
theorem check_lower_regions_spec (model : policy_certificate.PolicyModel)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (witness : policy_certificate.PolicyWitness)
    (B C : Nat) (resources : LowerResources model gains witness B C) :
    policy_domain.check_lower_regions model gains witness ⦃ verdict =>
      EstablishedClaim verdict (fun _ => AllLowerBounds model gains witness) ⦄ := by
  unfold policy_domain.check_lower_regions
  by_cases hd : alloc.vec.Vec.len witness.lower_domain_duals = alloc.vec.Vec.len model.laws
  · simp only [hd, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hdlen : witness.lower_domain_duals.val.length = model.laws.val.length := by
      simpa [alloc.vec.Vec.len] using congrArg UScalar.val hd
    by_cases hb : alloc.vec.Vec.len witness.lower_bias = alloc.vec.Vec.len model.laws
    · simp only [hb, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hblen : witness.lower_bias.val.length = model.laws.val.length := by
        simpa [alloc.vec.Vec.len] using congrArg UScalar.val hb
      apply WP.spec_bind (outcome_count_spec model resources.actions_index resources.outcomes_index)
      intro count hcount
      let claim := fun i : Nat => ∀ law : Std.Usize, law.val = i →
        ∀ hl : law.val < model.laws.val.length, ∀ hbi : law.val < witness.lower_bias.val.length,
          (model.laws.val[law.val]'hl).domain.probability.rows.val = outcomeCount model ∧
          (model.laws.val[law.val]'hl).domain.occupation.rows.val = outcomeCount model ∧
          RegionStatesBound model gains witness law hl hbi
      have hcheck : ∀ law : Std.Usize, law.val < model.laws.val.length →
          policy_domain.check_lower_region model gains witness law count ⦃ verdict =>
            EstablishedClaim verdict (fun _ => claim law.val) ⦄ := by
        intro law hl
        have hbi : law.val < witness.lower_bias.val.length := by omega
        have hdi : law.val < witness.lower_domain_duals.val.length := by omega
        refine spec_mono (check_lower_region_spec model gains witness law count hl hbi hdi B C
          (resources.regions law hl hbi hdi)) ?_
        intro verdict h
        cases verdict with
        | Refuted kind loc violation => trivial
        | Rejected reason => trivial
        | Established checked =>
          intro same hsame hsl hsb
          have : same = law := UScalar.eq_of_val_eq hsame
          subst same
          exact ⟨(congrArg UScalar.val h.1).trans hcount,
            (congrArg UScalar.val h.2.1).trans hcount, h.2.2⟩
      apply WP.spec_bind (lower_regions_scan_spec model gains witness count claim resources.laws_index hcheck)
      intro failure hfailure
      cases failure with
      | None =>
        rw [spec_ok]
        exact ⟨hdlen, hblen, fun law hl hbi => hfailure law.val hl law rfl hl hbi⟩
      | Some verdict =>
        rw [spec_ok]
        cases verdict with
        | Established checked => exact False.elim hfailure
        | Refuted kind loc violation => trivial
        | Rejected reason => trivial
    · simp [hb, policy_domain.rejected, EstablishedClaim]
  · simp [hd, policy_domain.rejected, EstablishedClaim]

/-- The checked bound is expressed in the projected probability and occupation moments
of one and the same feasible lift, including correlations between different actions. -/
theorem all_lower_bounds_joint_functional (model : policy_certificate.PolicyModel)
    (gains : Slice (alloc.vec.Vec logarithm.LogInterval)) (witness : policy_certificate.PolicyWitness)
    (bounds : AllLowerBounds model gains witness)
    (law state : Std.Usize) (hl : law.val < model.laws.val.length)
    (hb : law.val < witness.lower_bias.val.length) (hs : state.val < model.states.val.length) :
    ∃ shape : WeightShape model.actions gains (alloc.vec.Vec.deref witness.action_probability)
        (alloc.vec.Vec.deref (witness.lower_bias.val[law.val]'hb)) state,
      ∀ lift : Fin (model.laws.val[law.val]'hl).domain.constraints.columns.val → ℚ,
        RegionFeasible (model.laws.val[law.val]'hl).domain lift →
          0 ≤ jointFunctional (model.laws.val[law.val]'hl).domain
            (lowerWeights model.actions gains (alloc.vec.Vec.deref witness.action_probability)
              (alloc.vec.Vec.deref (witness.lower_bias.val[law.val]'hb)) witness.lower_rate state shape) lift := by
  obtain ⟨shape, hbound⟩ := (bounds.regions law hl hb).2.2 state hs
  refine ⟨shape, ?_⟩
  intro lift hfeasible
  rw [← weight_objective_evaluation]
  exact hbound lift hfeasible

end SemArb.Realization.PolicyDomain
