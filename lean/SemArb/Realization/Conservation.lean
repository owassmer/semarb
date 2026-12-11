import SemArb.Realization.Numbers

/-!
# Extracted conservation and continuation refinement

The proofs below refer to the generated `exact.conservation` functions. Lookup validity is
restricted to the expression's actual inputs, so a finite occurrence does not have to supply
an impossible total vector indexed by every machine usize. No out-of-range zero is invented.
-/

set_option autoImplicit false

namespace SemArb.Realization.Conservation

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact SemArb.Realization.Numbers

/-- Every input actually named in the expression is a defined, well-formed exact lookup. -/
def ExprInputsRefines {I E : Type} (inst : amount.Inputs E I) (env : E)
    (absEnv : I → ℚ) (B : Nat) : amount.ScalarExpr I → Prop
  | .Const _ => True
  | .Input i => inst.value env i ⦃ q => absQ q = absEnv i ∧ QWF q ∧ qLimbs q ≤ B ⦄
  | .Add a b | .Mul a b | .Least a b | .Greatest a b =>
      ExprInputsRefines inst env absEnv B a ∧ ExprInputsRefines inst env absEnv B b
  | .Neg a | .Round _ _ a => ExprInputsRefines inst env absEnv B a
  | .DivOr a b o => ExprInputsRefines inst env absEnv B a ∧
      ExprInputsRefines inst env absEnv B b ∧ ExprInputsRefines inst env absEnv B o
  | .IfLe a b y n => ExprInputsRefines inst env absEnv B a ∧
      ExprInputsRefines inst env absEnv B b ∧ ExprInputsRefines inst env absEnv B y ∧
      ExprInputsRefines inst env absEnv B n

/-- The existing arithmetic refinement, on precisely the admitted expression input domain. -/
theorem scalarExpr_eval_on_spec {I I' E : Type} (mapIn : I → I')
    (inst : amount.Inputs E I) (e : amount.ScalarExpr I) (env : E)
    (absEnv : I' → ℚ) (envB : Nat)
    (he : ScalarExprWF e) (henv : ExprInputsRefines inst env (fun i => absEnv (mapIn i)) envB e)
    (hcap : scalarExprLimbCap envB e < Usize.max) :
    amount.ScalarExpr.eval inst e env ⦃ r =>
      absQ r = (absScalarExpr mapIn e he).eval absEnv ∧
      QWF r ∧
      qLimbs r ≤ scalarExprLimbCap envB e ⦄ := by
  induction e with
  | Const q =>
    rw [amount.ScalarExpr.eval]
    rw [q_clone_eq q, spec_ok]
    exact ⟨rfl, he, by simp [scalarExprLimbCap]⟩
  | Input i =>
    rw [amount.ScalarExpr.eval]
    exact spec_mono henv
      (fun r ⟨hv, hw, hlc⟩ => ⟨by simpa [absScalarExpr, SemArb.World.ScalarExpr.eval] using hv,
        hw, by simp [scalarExprLimbCap]; omega⟩)
  | Add a b iha ihb =>
    rw [amount.ScalarExpr.eval]
    simp only [scalarExprLimbCap] at hcap ⊢
    apply WP.spec_bind (iha he.1 henv.1 (by omega))
    intro qa ⟨hqav, hqawf, hqalc⟩
    apply WP.spec_bind (ihb he.2 henv.2 (by omega))
    intro qb ⟨hqbv, hqbwf, hqblc⟩
    refine spec_mono (q_add_spec qa qb hqawf hqbwf (by omega)) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨by simp [absScalarExpr, SemArb.World.ScalarExpr.eval, hrv, hqav, hqbv], hrwf, by omega⟩
  | Mul a b iha ihb =>
    rw [amount.ScalarExpr.eval]
    simp only [scalarExprLimbCap] at hcap ⊢
    apply WP.spec_bind (iha he.1 henv.1 (by omega))
    intro qa ⟨hqav, hqawf, hqalc⟩
    apply WP.spec_bind (ihb he.2 henv.2 (by omega))
    intro qb ⟨hqbv, hqbwf, hqblc⟩
    refine spec_mono (q_mul_spec qa qb hqawf hqbwf (by omega)) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨by simp [absScalarExpr, SemArb.World.ScalarExpr.eval, hrv, hqav, hqbv], hrwf, by omega⟩
  | Neg a iha =>
    rw [amount.ScalarExpr.eval]
    simp only [scalarExprLimbCap] at hcap ⊢
    apply WP.spec_bind (iha he henv (by omega))
    intro qa ⟨hqav, hqawf, hqalc⟩
    refine spec_mono (q_neg_spec qa hqawf) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨by simp [absScalarExpr, SemArb.World.ScalarExpr.eval, hrv, hqav], hrwf, by omega⟩
  | DivOr a b o iha ihb iho =>
    rw [amount.ScalarExpr.eval]
    simp only [scalarExprLimbCap] at hcap ⊢
    apply WP.spec_bind (ihb he.2.1 henv.2.1 (by omega))
    intro d ⟨hdv, hdwf, hdlc⟩
    cases d with
    | Zero =>
      have hd0 : (absScalarExpr mapIn b he.2.1).eval absEnv = 0 := by simpa [absQ] using hdv.symm
      refine spec_mono (iho he.2.2 henv.2.2 (by omega)) ?_
      rintro r ⟨hrv, hrwf, hrlc⟩
      exact ⟨by simp [absScalarExpr, SemArb.World.ScalarExpr.eval, hd0, hrv], hrwf, by omega⟩
    | Of sign size =>
      have hdnz : absQ (.Of sign size) ≠ 0 := by
        have hpos := absPosQ_pos size hdwf
        cases sign <;> simp [absQ, absSignQ] <;> linarith
      apply WP.spec_bind (iha he.1 henv.1 (by omega))
      intro qa ⟨hqav, hqawf, hqalc⟩
      refine spec_mono (q_over_spec qa sign size hqawf hdwf (by simp only [qLimbs] at hdlc; omega)) ?_
      rintro r ⟨hrv, hrwf, hrlc⟩
      refine ⟨?_, hrwf, by simp only [qLimbs] at hdlc; omega⟩
      simp only [absScalarExpr, SemArb.World.ScalarExpr.eval]
      rw [← hdv, ite_eq_right hdnz, hrv, hqav, absQ]
  | Least a b iha ihb =>
    rw [amount.ScalarExpr.eval]
    simp only [scalarExprLimbCap] at hcap ⊢
    apply WP.spec_bind (iha he.1 henv.1 (by omega))
    intro qa ⟨hqav, hqawf, hqalc⟩
    apply WP.spec_bind (ihb he.2 henv.2 (by omega))
    intro qb ⟨hqbv, hqbwf, hqblc⟩
    refine spec_mono (q_min_spec qa qb hqawf hqbwf (by omega)) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨by simp [absScalarExpr, SemArb.World.ScalarExpr.eval, hrv, hqav, hqbv], hrwf, by omega⟩
  | Greatest a b iha ihb =>
    rw [amount.ScalarExpr.eval]
    simp only [scalarExprLimbCap] at hcap ⊢
    apply WP.spec_bind (iha he.1 henv.1 (by omega))
    intro qa ⟨hqav, hqawf, hqalc⟩
    apply WP.spec_bind (ihb he.2 henv.2 (by omega))
    intro qb ⟨hqbv, hqbwf, hqblc⟩
    refine spec_mono (q_max_spec qa qb hqawf hqbwf (by omega)) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨by simp [absScalarExpr, SemArb.World.ScalarExpr.eval, hrv, hqav, hqbv], hrwf, by omega⟩
  | IfLe a b y n iha ihb ihy ihn =>
    rw [amount.ScalarExpr.eval]
    simp only [scalarExprLimbCap] at hcap ⊢
    apply WP.spec_bind (iha he.1 henv.1 (by omega))
    intro qa ⟨hqav, hqawf, hqalc⟩
    apply WP.spec_bind (ihb he.2.1 henv.2.1 (by omega))
    intro qb ⟨hqbv, hqbwf, hqblc⟩
    apply WP.spec_bind (q_compare_spec qa qb hqawf hqbwf (by omega))
    intro c hc
    cases c with
    | Less =>
      simp only [cmpRel] at hc
      refine spec_mono (ihy he.2.2.1 henv.2.2.1 (by omega)) ?_
      rintro r ⟨hrv, hrwf, hrlc⟩
      refine ⟨?_, hrwf, by omega⟩
      simp only [absScalarExpr, SemArb.World.ScalarExpr.eval]
      rw [← hqav, ← hqbv, ite_eq_left (le_of_lt hc), hrv]
    | Equal =>
      simp only [cmpRel] at hc
      refine spec_mono (ihy he.2.2.1 henv.2.2.1 (by omega)) ?_
      rintro r ⟨hrv, hrwf, hrlc⟩
      refine ⟨?_, hrwf, by omega⟩
      simp only [absScalarExpr, SemArb.World.ScalarExpr.eval]
      rw [← hqav, ← hqbv, ite_eq_left (le_of_eq hc), hrv]
    | Greater =>
      simp only [cmpRel] at hc
      refine spec_mono (ihn he.2.2.2 henv.2.2.2 (by omega)) ?_
      rintro r ⟨hrv, hrwf, hrlc⟩
      refine ⟨?_, hrwf, by omega⟩
      simp only [absScalarExpr, SemArb.World.ScalarExpr.eval]
      rw [← hqav, ← hqbv, ite_eq_right (not_le_of_gt hc), hrv]
  | Round mode qm a iha =>
    rw [amount.ScalarExpr.eval]
    simp only [scalarExprLimbCap] at hcap ⊢
    apply WP.spec_bind (iha he.2 henv (by omega))
    intro qa ⟨hqav, hqawf, hqalc⟩
    refine spec_mono (rounding_apply_spec mode qm qa he.1 hqawf (by omega)) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨by simp [absScalarExpr, SemArb.World.ScalarExpr.eval, hrv, hqav], hrwf, by omega⟩


def residualKind : conservation.Coordinate → certificate.WitnessKind
  | .Cash => .CashResidual
  | .Position => .PositionResidual

def AmountComparisonSpec (coordinate : conservation.Coordinate) (computed attested : ℚ) :
    certificate.Verdict num.Q → Prop
  | .Established checked => QWF checked ∧ absQ checked = computed ∧ computed = attested
  | .Refuted kind _ violation => kind = residualKind coordinate ∧ QWF violation ∧
      absQ violation = |computed - attested| ∧ 0 < absQ violation
  | .Rejected _ => False

/-- Both signs of a residual are refused by the actual extracted comparator. -/
theorem compare_amounts_spec (coordinate : conservation.Coordinate) (computed attested : num.Q)
    (hc : QWF computed) (ha : QWF attested)
    (hcap : 2 * (qLimbs computed + qLimbs attested) + 4 < Usize.max) :
    conservation.compare_amounts coordinate computed attested ⦃ result =>
      AmountComparisonSpec coordinate (absQ computed) (absQ attested) result ⦄ := by
  unfold conservation.compare_amounts
  apply WP.spec_bind (q_sub_spec computed attested hc ha hcap)
  intro difference ⟨hd, hdwf, _⟩
  apply WP.spec_bind (q_is_zero_spec difference hdwf)
  intro zero hz
  by_cases hzero : zero = true
  · rw [ite_eq_left hzero, q_clone_eq, ok_bind, spec_ok]
    exact ⟨hc, rfl, sub_eq_zero.mp (hd.symm.trans (hz.mp hzero))⟩
  · rw [ite_eq_right hzero]
    have hkind : conservation.residual_kind coordinate = ok (residualKind coordinate) := by
      cases coordinate <;> rfl
    rw [hkind]; simp only [ok_bind]
    apply WP.spec_bind (q_abs_spec difference hdwf)
    rintro violation ⟨hv, hvwf, _⟩
    rw [spec_ok]
    exact ⟨rfl, hvwf, by rw [hv, hd], by rw [hv]; exact abs_pos.mpr (fun h => hzero (hz.mpr h))⟩

/-- The exact position transition is the same additive conservation law. -/
theorem position_after_spec (current : num.Q) (change : conservation.PositionChange)
    (hc : QWF current) (hd : QWF change.quantity)
    (hcap : 2 * (qLimbs current + qLimbs change.quantity) + 4 < Usize.max) :
    conservation.position_after current change ⦃ result =>
      absQ result = absQ current + absQ change.quantity ∧ QWF result ⦄ := by
  unfold conservation.position_after
  exact spec_mono (q_add_spec current change.quantity hc hd hcap) (fun r h => ⟨h.1, h.2.1⟩)

/-- Resource bounds concern representation capacity, not financial admissibility. -/
def SumResources (postings : Slice num.Q) (B : Nat) : Prop :=
  postings.val.length < Usize.max ∧
  (∀ q ∈ postings.val, qLimbs q ≤ B) ∧
  2 * ((postings.val.length + 1) * (B + 1)) + 4 < Usize.max

/-- The extracted loop sums every signed posting once, from zero. -/
theorem sum_postings_spec (postings : Slice num.Q) (B : Nat)
    (hwf : ∀ q ∈ postings.val, QWF q) (hresources : SumResources postings B) :
    conservation.sum_postings postings ⦃ total =>
      QWF total ∧ absQ total = (postings.val.map absQ).sum ∧
      qLimbs total ≤ postings.val.length * (B + 1) ⦄ := by
  obtain ⟨hlen, hbounds, hcap⟩ := hresources
  unfold conservation.sum_postings
  apply WP.spec_bind q_zero_spec
  intro z ⟨hz, hzwf, hzlimbs⟩
  unfold conservation.sum_postings_loop
  apply loop.spec_decr_nat
    (measure := fun st : num.Q × Std.Usize => postings.val.length - st.2.val)
    (inv := fun st : num.Q × Std.Usize =>
      st.2.val ≤ postings.val.length ∧ QWF st.1 ∧
      absQ st.1 = ((postings.val.take st.2.val).map absQ).sum ∧
      qLimbs st.1 ≤ st.2.val * (B + 1))
  · rintro ⟨total, i⟩ ⟨hile, htwf, ht, htl⟩
    dsimp only at *
    unfold conservation.sum_postings_loop.body
    by_cases hi : i < Slice.len postings
    · rw [ite_eq_left hi]
      have hit : i.val < postings.val.length := by simpa [Slice.len] using hi
      have hidx : Slice.index_usize postings i = ok (postings.val[i.val]'hit) :=
        eq_ok_of_spec_eq (Slice.index_usize_spec postings i (by simpa [Slice.length] using hit))
      rw [hidx]; simp only [ok_bind]
      have hw := hwf _ (List.getElem_mem hit)
      have hb := hbounds _ (List.getElem_mem hit)
      have hm : (i.val + 1) * (B + 1) ≤ (postings.val.length + 1) * (B + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hid : (i.val + 1) * (B + 1) = i.val * (B + 1) + B + 1 := by ring
      apply WP.spec_bind (q_add_spec total (postings.val[i.val]'hit) htwf hw (by omega))
      intro next ⟨hn, hnwf, hnl⟩
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro j hj
      have hjv : j.val = i.val + 1 := by simpa using hj
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, hnwf, ?_, by rw [hjv]; omega⟩, by omega⟩
      rw [hn, ht, hjv, List.take_succ_eq_append_getElem hit, List.map_append, List.sum_append]
      simp
    · rw [ite_eq_right hi, spec_ok]
      have hieq : i.val = postings.val.length := by
        have : ¬ i.val < postings.val.length := by simpa [Slice.len] using hi
        omega
      exact ⟨htwf, by simpa [hieq] using ht, by simpa [hieq] using htl⟩
  · exact ⟨by simp, hzwf, by simp [hz], by simp [hzlimbs]⟩

/-- The extracted inventory scan accepts exactly the nonnegative native execution quantities. -/
theorem execution_quantities_nonnegative_spec (quantities : Slice num.Q)
    (hwf : ∀ q ∈ quantities.val, QWF q)
    (hlen : quantities.val.length < Usize.max) :
    conservation.execution_quantities_nonnegative quantities ⦃ accepted =>
      accepted = true ↔ ∀ q ∈ quantities.val, 0 ≤ absQ q ⦄ := by
  unfold conservation.execution_quantities_nonnegative
    conservation.execution_quantities_nonnegative_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => quantities.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ quantities.val.length ∧
      ∀ q ∈ quantities.val.take i.val, 0 ≤ absQ q)
  · intro i ⟨hile, hprior⟩
    unfold conservation.execution_quantities_nonnegative_loop.body
    by_cases hi : i < Slice.len quantities
    · rw [ite_eq_left hi]
      have hit : i.val < quantities.val.length := by simpa [Slice.len] using hi
      rw [eq_ok_of_spec_eq
        (Slice.index_usize_spec quantities i (by simpa [Slice.length] using hit))]
      simp only [ok_bind]
      apply WP.spec_bind (q_is_negative_spec (quantities.val[i.val]'hit)
        (hwf _ (List.getElem_mem hit)))
      intro negative hnegative
      by_cases hn : negative = true
      · rw [ite_eq_left hn, spec_ok]
        simp only [Bool.false_eq_true, false_iff]
        intro hall
        exact (not_lt_of_ge (hall _ (List.getElem_mem hit))) (hnegative.mp hn)
      · rw [ite_eq_right hn]
        have hnonnegative : 0 ≤ absQ (quantities.val[i.val]'hit) :=
          le_of_not_gt (fun h => hn (hnegative.mpr h))
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hnextv : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hnextv, List.take_succ_eq_append_getElem hit]
        intro q hq
        rcases List.mem_append.mp hq with hprev | hlast
        · exact hprior q hprev
        · have heq : q = quantities.val[i.val]'hit := List.mem_singleton.mp hlast
          simpa [heq] using hnonnegative
    · rw [ite_eq_right hi, spec_ok]
      have hieq : i.val = quantities.val.length := by
        have : ¬ i.val < quantities.val.length := by simpa [Slice.len] using hi
        omega
      exact ⟨fun _ => by simpa [hieq] using hprior, fun _ => rfl⟩
  · simp

/-- Keeper cumulative execution and the complete active fill inventory have three distinct
outcomes: equal nonnegative quantities, a positive exact residual, or a negative quantity. -/
def ExecutionQuantitySpec (final_executed : ℚ) (quantities : List num.Q) :
    certificate.Verdict num.Q → Prop
  | .Established checked => 0 ≤ final_executed ∧
      (∀ q ∈ quantities, 0 ≤ absQ q) ∧ QWF checked ∧
      absQ checked = (quantities.map absQ).sum ∧
      (quantities.map absQ).sum = final_executed
  | .Refuted kind _ violation => 0 ≤ final_executed ∧
      (∀ q ∈ quantities, 0 ≤ absQ q) ∧ kind = .PositionResidual ∧ QWF violation ∧
      absQ violation = |(quantities.map absQ).sum - final_executed| ∧
      0 < absQ violation
  | .Rejected reason => reason = .NegativeQuantity ∧
      ¬ (0 ≤ final_executed ∧ ∀ q ∈ quantities, 0 ≤ absQ q)

/-- The actual extracted checker first rejects negative quantities, then compares the exact
zero-opening sum with the keeper's final cumulative quantity. Only representation validity and
machine capacity are premises; agreement and nonnegativity are computed conclusions. -/
theorem check_execution_quantity_spec (final_executed : num.Q) (quantities : Slice num.Q)
    (B : Nat) (hfinal : QWF final_executed) (hwf : ∀ q ∈ quantities.val, QWF q)
    (hresources : SumResources quantities B)
    (hcap : 2 * (quantities.val.length * (B + 1) + qLimbs final_executed) + 4 < Usize.max) :
    conservation.check_execution_quantity final_executed quantities ⦃ result =>
      ExecutionQuantitySpec (absQ final_executed) quantities.val result ⦄ := by
  unfold conservation.check_execution_quantity
  apply WP.spec_bind (q_is_negative_spec final_executed hfinal)
  intro negative hnegative
  by_cases hn : negative = true
  · rw [ite_eq_left hn, spec_ok]
    exact ⟨rfl, fun h => (not_lt_of_ge h.1) (hnegative.mp hn)⟩
  · rw [ite_eq_right hn]
    have hfinalnonnegative : 0 ≤ absQ final_executed :=
      le_of_not_gt (fun h => hn (hnegative.mpr h))
    apply WP.spec_bind
      (execution_quantities_nonnegative_spec quantities hwf hresources.1)
    intro accepted haccepted
    by_cases ha : accepted = true
    · rw [ite_eq_left ha]
      have hquantities := haccepted.mp ha
      apply WP.spec_bind (sum_postings_spec quantities B hwf hresources)
      intro total ⟨htwf, ht, htl⟩
      refine spec_mono
        (compare_amounts_spec .Position total final_executed htwf hfinal (by omega)) ?_
      intro result hresult
      cases result with
      | Established checked =>
        obtain ⟨hcwf, hc, heq⟩ := hresult
        exact ⟨hfinalnonnegative, hquantities, hcwf, hc.trans ht, by simpa [ht] using heq⟩
      | Refuted kind loc violation =>
        obtain ⟨hkind, hvwf, hv, hpos⟩ := hresult
        exact ⟨hfinalnonnegative, hquantities, hkind, hvwf, by simpa [ht] using hv, hpos⟩
      | Rejected reason => exact False.elim hresult
    · rw [ite_eq_right ha, spec_ok]
      exact ⟨rfl, fun h => ha (haccepted.mpr h.2)⟩

/-- Admission is equivalent to nonnegative native quantities and exact cumulative execution,
including an empty inventory whose final cumulative quantity is zero. -/
theorem check_execution_quantity_iff (final_executed : num.Q) (quantities : Slice num.Q)
    (B : Nat) (hfinal : QWF final_executed) (hwf : ∀ q ∈ quantities.val, QWF q)
    (hresources : SumResources quantities B)
    (hcap : 2 * (quantities.val.length * (B + 1) + qLimbs final_executed) + 4 < Usize.max) :
    (∃ checked, conservation.check_execution_quantity final_executed quantities =
      ok (.Established checked)) ↔
      0 ≤ absQ final_executed ∧ (∀ q ∈ quantities.val, 0 ≤ absQ q) ∧
        (quantities.val.map absQ).sum = absQ final_executed := by
  obtain ⟨result, hresult, hspec⟩ := exists_ok_of_spec
    (check_execution_quantity_spec final_executed quantities B hfinal hwf hresources hcap)
  constructor
  · rintro ⟨checked, hchecked⟩
    have heq : result = .Established checked := by simpa using hresult.symm.trans hchecked
    subst result
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.2.2⟩
  · rintro ⟨hfinalnonnegative, hquantities, heq⟩
    cases result with
    | Established checked => exact ⟨checked, hresult⟩
    | Refuted kind loc violation =>
      obtain ⟨_, _, _, _, hv, hpos⟩ := hspec
      have hzero : absQ violation = 0 := by simpa [heq] using hv
      exact False.elim (by linarith)
    | Rejected reason => exact False.elim (hspec.2 ⟨hfinalnonnegative, hquantities⟩)

/-- Correct recorded final execution is positively admitted, with its checked quantity retained. -/
theorem check_execution_quantity_positive (final_executed : num.Q) (quantities : Slice num.Q)
    (B : Nat) (hfinal : QWF final_executed) (hwf : ∀ q ∈ quantities.val, QWF q)
    (hresources : SumResources quantities B)
    (hcap : 2 * (quantities.val.length * (B + 1) + qLimbs final_executed) + 4 < Usize.max)
    (hfinalnonnegative : 0 ≤ absQ final_executed)
    (hquantities : ∀ q ∈ quantities.val, 0 ≤ absQ q)
    (heq : (quantities.val.map absQ).sum = absQ final_executed) :
    ∃ checked, conservation.check_execution_quantity final_executed quantities =
      ok (.Established checked) ∧ QWF checked ∧ absQ checked = absQ final_executed := by
  obtain ⟨checked, hchecked⟩ :=
    (check_execution_quantity_iff final_executed quantities B hfinal hwf hresources hcap).mpr
      ⟨hfinalnonnegative, hquantities, heq⟩
  obtain ⟨result, hresult, hspec⟩ := exists_ok_of_spec
    (check_execution_quantity_spec final_executed quantities B hfinal hwf hresources hcap)
  have hkind : result = .Established checked := by simpa using hresult.symm.trans hchecked
  subst result
  exact ⟨checked, hchecked, hspec.2.2.1, hspec.2.2.2.1.trans heq⟩

/-- A nonnegative inventory with either sign of cumulative mismatch is refuted with its exact
positive absolute residual, so canceled remainder cannot stand in for final executed quantity. -/
theorem check_execution_quantity_refuted (final_executed : num.Q) (quantities : Slice num.Q)
    (B : Nat) (hfinal : QWF final_executed) (hwf : ∀ q ∈ quantities.val, QWF q)
    (hresources : SumResources quantities B)
    (hcap : 2 * (quantities.val.length * (B + 1) + qLimbs final_executed) + 4 < Usize.max)
    (hfinalnonnegative : 0 ≤ absQ final_executed)
    (hquantities : ∀ q ∈ quantities.val, 0 ≤ absQ q)
    (hne : (quantities.val.map absQ).sum ≠ absQ final_executed) :
    ∃ loc violation, conservation.check_execution_quantity final_executed quantities =
      ok (.Refuted .PositionResidual loc violation) ∧ QWF violation ∧
        absQ violation = |(quantities.val.map absQ).sum - absQ final_executed| ∧
        0 < absQ violation := by
  obtain ⟨result, hresult, hspec⟩ := exists_ok_of_spec
    (check_execution_quantity_spec final_executed quantities B hfinal hwf hresources hcap)
  cases result with
  | Established checked => exact False.elim (hne hspec.2.2.2.2)
  | Refuted kind loc violation =>
    obtain ⟨_, _, hkind, hvwf, hv, hpos⟩ := hspec
    subst kind
    exact ⟨loc, violation, hresult, hvwf, hv, hpos⟩
  | Rejected reason => exact False.elim (hspec.2 ⟨hfinalnonnegative, hquantities⟩)

/-- Negative keeper or fill quantities are structural rejection, never a compensating sum. -/
theorem check_execution_quantity_rejected (final_executed : num.Q) (quantities : Slice num.Q)
    (B : Nat) (hfinal : QWF final_executed) (hwf : ∀ q ∈ quantities.val, QWF q)
    (hresources : SumResources quantities B)
    (hcap : 2 * (quantities.val.length * (B + 1) + qLimbs final_executed) + 4 < Usize.max)
    (hnegative : ¬ (0 ≤ absQ final_executed ∧ ∀ q ∈ quantities.val, 0 ≤ absQ q)) :
    conservation.check_execution_quantity final_executed quantities =
      ok (.Rejected .NegativeQuantity) := by
  obtain ⟨result, hresult, hspec⟩ := exists_ok_of_spec
    (check_execution_quantity_spec final_executed quantities B hfinal hwf hresources hcap)
  cases result with
  | Established checked => exact False.elim (hnegative ⟨hspec.1, hspec.2.1⟩)
  | Refuted kind loc violation => exact False.elim (hnegative ⟨hspec.1, hspec.2.1⟩)
  | Rejected reason =>
    have hreason : reason = .NegativeQuantity := hspec.1
    subst reason
    exact hresult

def ContinuationSpec (before debit after : ℚ) : certificate.Verdict num.Q → Prop
  | .Established slack => QWF slack ∧ 0 ≤ before ∧ 0 ≤ after ∧
      debit + after ≤ before ∧ absQ slack = before - (debit + after)
  | .Refuted kind _ violation => kind = .ReserveTransition ∧ QWF violation ∧
      0 < absQ violation ∧ absQ violation = debit + after - before
  | .Rejected reason => reason = .InvalidContinuation ∧ (before < 0 ∨ after < 0)

/-- Extracted continuation acceptance establishes the Bellman inequality and exact release slack. -/
theorem check_continuation_transition_spec (before debit after : num.Q)
    (hb : QWF before) (hd : QWF debit) (ha : QWF after)
    (hcap : 2 * (qLimbs before + qLimbs debit + qLimbs after + 1) + 4 < Usize.max) :
    conservation.check_continuation_transition before debit after ⦃ result =>
      ContinuationSpec (absQ before) (absQ debit) (absQ after) result ⦄ := by
  unfold conservation.check_continuation_transition
  apply WP.spec_bind (q_is_negative_spec before hb)
  intro bn hbn
  by_cases hbt : bn = true
  · rw [ite_eq_left hbt, spec_ok]
    exact ⟨rfl, Or.inl (hbn.mp hbt)⟩
  · rw [ite_eq_right hbt]
    have hbn0 : 0 ≤ absQ before := le_of_not_gt (fun h => hbt (hbn.mpr h))
    apply WP.spec_bind (q_is_negative_spec after ha)
    intro an han
    by_cases hat : an = true
    · rw [ite_eq_left hat, spec_ok]
      exact ⟨rfl, Or.inr (han.mp hat)⟩
    · rw [ite_eq_right hat]
      have han0 : 0 ≤ absQ after := le_of_not_gt (fun h => hat (han.mpr h))
      apply WP.spec_bind (q_add_spec debit after hd ha (by omega))
      intro needed ⟨hn, hnwf, hnl⟩
      apply WP.spec_bind (q_sub_spec before needed hb hnwf (by omega))
      intro slack ⟨hs, hswf, hsl⟩
      apply WP.spec_bind (q_is_negative_spec slack hswf)
      intro sn hsn
      by_cases hst : sn = true
      · rw [ite_eq_left hst]
        apply WP.spec_bind (q_neg_spec slack hswf)
        rintro violation ⟨hv, hvwf, _⟩
        rw [spec_ok]
        exact ⟨rfl, hvwf, by rw [hv]; linarith [hsn.mp hst], by rw [hv, hs, hn]; ring⟩
      · rw [ite_eq_right hst, spec_ok]
        have hs0 : 0 ≤ absQ slack := le_of_not_gt (fun h => hst (hsn.mpr h))
        exact ⟨hswf, hbn0, han0, by rw [hs, hn] at hs0; linarith, by rw [hs, hn]⟩


/-- Exactly the finite indices the term names; no lookup outside this domain is assumed. -/
def InputsCovered : amount.ScalarExpr Std.Usize → Nat → Prop
  | .Const _, _ => True
  | .Input i, n => i.val < n
  | .Add a b, n | .Mul a b, n | .Least a b, n | .Greatest a b, n =>
      InputsCovered a n ∧ InputsCovered b n
  | .Neg a, n | .Round _ _ a, n => InputsCovered a n
  | .DivOr a b o, n => InputsCovered a n ∧ InputsCovered b n ∧ InputsCovered o n
  | .IfLe a b y no, n => InputsCovered a n ∧ InputsCovered b n ∧
      InputsCovered y n ∧ InputsCovered no n

private theorem bool_and_spec (left right : Result Bool) (P Q : Prop)
    (hl : left ⦃ b => b = true ↔ P ⦄) (hr : right ⦃ b => b = true ↔ Q ⦄) :
    (do let b ← left; if b then right else ok false) ⦃ b => b = true ↔ P ∧ Q ⦄ := by
  apply WP.spec_bind hl
  intro b hb
  cases b with
  | false =>
    simp only [Bool.false_eq_true, false_iff] at hb
    simp [hb]
  | true =>
    have hp : P := hb.mp rfl
    simpa [hp] using hr

theorem inputs_covered_spec (e : amount.ScalarExpr Std.Usize) (count : Std.Usize) :
    conservation.inputs_covered e count ⦃ b => b = true ↔ InputsCovered e count.val ⦄ := by
  induction e with
  | Const q => simp [conservation.inputs_covered, InputsCovered]
  | Input i => simp [conservation.inputs_covered, InputsCovered]
  | Neg a ih => simpa [conservation.inputs_covered, InputsCovered] using ih
  | Round mode qm a ih => simpa [conservation.inputs_covered, InputsCovered] using ih
  | Add a b iha ihb | Mul a b iha ihb | Least a b iha ihb | Greatest a b iha ihb =>
    rw [conservation.inputs_covered]
    exact bool_and_spec _ _ _ _ iha ihb
  | DivOr a b o iha ihb iho =>
    rw [conservation.inputs_covered]
    exact bool_and_spec _ _ _ _ iha (bool_and_spec _ _ _ _ ihb iho)
  | IfLe a b y no iha ihb ihy ihn =>
    rw [conservation.inputs_covered]
    exact bool_and_spec _ _ _ _ iha (bool_and_spec _ _ _ _ ihb (bool_and_spec _ _ _ _ ihy ihn))

/-- All total mathematical environments agreeing with the recorded finite inputs give the same
meaning to this term; their other coordinates are irrelevant and never read. -/
theorem occurrence_inputs_refine_on (o : conservation.Occurrence) (e : amount.ScalarExpr Std.Usize)
    (absEnv : Std.Usize → ℚ) (B : Nat)
    (hinputs : ∀ q ∈ o.inputs.val, QWF q ∧ qLimbs q ≤ B)
    (henv : ∀ (i : Std.Usize) (hi : i.val < o.inputs.val.length),
      absEnv i = absQ (o.inputs.val[i.val]'hi))
    (hcovered : InputsCovered e o.inputs.val.length) :
    ExprInputsRefines conservation.Occurrence.Insts.ExactAmountInputsUsize o absEnv B e := by
  induction e with
  | Const q => trivial
  | Input i =>
    change i.val < o.inputs.val.length at hcovered
    change conservation.Occurrence.Insts.ExactAmountInputsUsize.value o i ⦃ q =>
      absQ q = absEnv i ∧ QWF q ∧ qLimbs q ≤ B ⦄
    unfold conservation.Occurrence.Insts.ExactAmountInputsUsize.value
    rw [alloc.vec.Vec.index_slice_index]
    have hi : alloc.vec.Vec.index_usize o.inputs i = ok (o.inputs.val[i.val]'hcovered) :=
      eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec o.inputs i hcovered)
    rw [hi, ok_bind, q_clone_eq, spec_ok]
    exact ⟨(henv i hcovered).symm, hinputs _ (List.getElem_mem hcovered)⟩
  | Add a b iha ihb | Mul a b iha ihb | Least a b iha ihb | Greatest a b iha ihb =>
    exact ⟨iha hcovered.1, ihb hcovered.2⟩
  | Neg a ih | Round _ _ a ih => exact ih hcovered
  | DivOr a b o iha ihb iho => exact ⟨iha hcovered.1, ihb hcovered.2.1, iho hcovered.2.2⟩
  | IfLe a b y no iha ihb ihy ihn =>
    exact ⟨iha hcovered.1, ihb hcovered.2.1, ihy hcovered.2.2.1, ihn hcovered.2.2.2⟩

/-- Capacity information is separate from the financial claim. -/
def CheckedLimbs (bound : Nat) : certificate.Verdict num.Q → Prop
  | .Established checked => qLimbs checked ≤ bound
  | .Refuted _ _ _ | .Rejected _ => True

def PostingEvaluationSpec (posted evaluated : ℚ) : certificate.Verdict num.Q → Prop
  | .Established checked => QWF checked ∧ absQ checked = evaluated ∧ posted = evaluated
  | .Refuted kind _ violation => kind = .PostingTermMismatch ∧ QWF violation ∧
      absQ violation = |posted - evaluated| ∧ 0 < absQ violation
  | .Rejected _ => False

/-- Actual extracted posting checker, with the structural admission domain stated separately
from the financial comparison. The expected money amount is derived from the governing expression
and its recorded inputs, never assumed as an input or a correct-output hypothesis. -/
theorem check_posting_term_bounded_spec (posting : conservation.TermPosting)
    (occurrence : conservation.Occurrence) (term : conservation.PostingTerm)
    (absEnv : Std.Usize → ℚ) (B : Nat)
    (hpid : posting.occurrence_id = occurrence.id) (htid : posting.term_id = term.id)
    (harity : occurrence.inputs.val.length = term.input_count.val)
    (hcovered : InputsCovered term.expression occurrence.inputs.val.length)
    (hposted : QWF posting.amount) (hterm : ScalarExprWF term.expression)
    (hinputs : ∀ q ∈ occurrence.inputs.val, QWF q ∧ qLimbs q ≤ B)
    (henv : ∀ (i : Std.Usize) (hi : i.val < occurrence.inputs.val.length),
      absEnv i = absQ (occurrence.inputs.val[i.val]'hi))
    (hcap : 2 * (qLimbs posting.amount + scalarExprLimbCap B term.expression) + 4 < Usize.max) :
    conservation.check_posting_term posting occurrence term ⦃ result =>
      PostingEvaluationSpec (absQ posting.amount)
        ((absScalarExpr id term.expression hterm).eval absEnv) result ∧
      CheckedLimbs (scalarExprLimbCap B term.expression) result ⦄ := by
  unfold conservation.check_posting_term
  have harity' : alloc.vec.Vec.len occurrence.inputs = term.input_count := by
    apply UScalar.eq_of_val_eq
    simpa [alloc.vec.Vec.len] using harity
  simp only [hpid, htid, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, harity']
  have hc : conservation.inputs_covered term.expression term.input_count = ok true :=
    eq_ok_of_spec_eq (spec_mono (inputs_covered_spec term.expression term.input_count)
      (fun b hb => hb.mpr (by simpa [← harity] using hcovered)))
  rw [hc]; simp only [ok_bind, ↓reduceIte]
  have hlookups := occurrence_inputs_refine_on occurrence term.expression absEnv B hinputs henv hcovered
  apply WP.spec_bind (scalarExpr_eval_on_spec id
    conservation.Occurrence.Insts.ExactAmountInputsUsize term.expression occurrence
    absEnv B hterm hlookups (by omega))
  intro evaluated ⟨heval, hewf, hel⟩
  apply WP.spec_bind (q_sub_spec posting.amount evaluated hposted hewf (by omega))
  intro difference ⟨hd, hdwf, _⟩
  apply WP.spec_bind (q_is_zero_spec difference hdwf)
  intro zero hz
  by_cases hzero : zero = true
  · rw [ite_eq_left hzero, spec_ok]
    exact ⟨⟨hewf, heval, by rw [← heval]; exact sub_eq_zero.mp (hd.symm.trans (hz.mp hzero))⟩, hel⟩
  · rw [ite_eq_right hzero]
    apply WP.spec_bind (q_abs_spec difference hdwf)
    rintro violation ⟨hv, hvwf, _⟩
    rw [spec_ok]
    exact ⟨⟨rfl, hvwf, by rw [hv, hd, heval],
      by rw [hv]; exact abs_pos.mpr (fun h => hzero (hz.mpr h))⟩, trivial⟩


theorem check_posting_term_spec (posting : conservation.TermPosting)
    (occurrence : conservation.Occurrence) (term : conservation.PostingTerm)
    (absEnv : Std.Usize → ℚ) (B : Nat)
    (hpid : posting.occurrence_id = occurrence.id) (htid : posting.term_id = term.id)
    (harity : occurrence.inputs.val.length = term.input_count.val)
    (hcovered : InputsCovered term.expression occurrence.inputs.val.length)
    (hposted : QWF posting.amount) (hterm : ScalarExprWF term.expression)
    (hinputs : ∀ q ∈ occurrence.inputs.val, QWF q ∧ qLimbs q ≤ B)
    (henv : ∀ (i : Std.Usize) (hi : i.val < occurrence.inputs.val.length),
      absEnv i = absQ (occurrence.inputs.val[i.val]'hi))
    (hcap : 2 * (qLimbs posting.amount + scalarExprLimbCap B term.expression) + 4 < Usize.max) :
    conservation.check_posting_term posting occurrence term ⦃ result =>
      PostingEvaluationSpec (absQ posting.amount)
        ((absScalarExpr id term.expression hterm).eval absEnv) result ⦄ := by
  exact spec_mono (check_posting_term_bounded_spec posting occurrence term absEnv B
    hpid htid harity hcovered hposted hterm hinputs henv hcap) (fun _ h => h.1)

/-- Cash and maintenance at a posting prefix, before the next posting is applied. -/
def CashPrefix (opening : ℚ) (postings : List num.Q) (i : Nat) : ℚ :=
  opening + ((postings.take i).map absQ).sum

def PrefixesCovered (opening : ℚ) (postings maintenance : List num.Q) (prefixCount : Nat) : Prop :=
  ∀ (j : Nat) (_ : j < prefixCount) (hj : j < maintenance.length),
    0 ≤ absQ (maintenance[j]'hj) ∧ absQ (maintenance[j]'hj) ≤ CashPrefix opening postings j

/-- A successful path computes its final cash and covers every intermediate requirement.
A refusal identifies either a negative requirement or an actual positive prefix shortfall. -/
def CashPathSpec (opening : ℚ) (postings maintenance : List num.Q) :
    certificate.Verdict num.Q → Prop
  | .Established final => QWF final ∧
      absQ final = opening + (postings.map absQ).sum ∧
      PrefixesCovered opening postings maintenance maintenance.length
  | .Refuted kind loc violation => kind = .PoolShortfall ∧ QWF violation ∧
      ∃ (i : Std.Usize) (hi : i.val < maintenance.length),
        loc = .Index i ∧ 0 < absQ violation ∧
        absQ violation = absQ (maintenance[i.val]'hi) - CashPrefix opening postings i.val
  | .Rejected reason => reason = .InvalidContinuation ∧
      ∃ (j : Nat) (hj : j < maintenance.length), absQ (maintenance[j]'hj) < 0

def CashPathResources (opening : num.Q) (postings maintenance : Slice num.Q) (B : Nat) : Prop :=
  postings.val.length < Usize.max ∧
  (∀ q ∈ postings.val, qLimbs q ≤ B) ∧
  (∀ q ∈ maintenance.val, qLimbs q ≤ B) ∧
  2 * (qLimbs opening + (postings.val.length + 1) * (B + 1)) + 4 < Usize.max

private theorem check_cash_path_loop_spec (opening : num.Q) (postings maintenance : Slice num.Q)
    (cash : num.Q) (i : Std.Usize) (B : Nat)
    (hshape : maintenance.val.length = postings.val.length + 1)
    (hpwf : ∀ q ∈ postings.val, QWF q) (hmwf : ∀ q ∈ maintenance.val, QWF q)
    (hresources : CashPathResources opening postings maintenance B)
    (hstate : i.val ≤ postings.val.length ∧ QWF cash ∧
      absQ cash = CashPrefix (absQ opening) postings.val i.val ∧
      qLimbs cash ≤ qLimbs opening + i.val * (B + 1) ∧
      PrefixesCovered (absQ opening) postings.val maintenance.val i.val) :
    conservation.check_cash_path_loop postings maintenance cash i ⦃ result =>
      CashPathSpec (absQ opening) postings.val maintenance.val result ∧
      CheckedLimbs (qLimbs opening + postings.val.length * (B + 1)) result ⦄ := by
  obtain ⟨hlen, hplimbs, hmlimbs, hcap⟩ := hresources
  unfold conservation.check_cash_path_loop
  apply loop.spec_decr_nat
    (measure := fun st : num.Q × Std.Usize => postings.val.length - st.2.val)
    (inv := fun st : num.Q × Std.Usize =>
      st.2.val ≤ postings.val.length ∧ QWF st.1 ∧
      absQ st.1 = CashPrefix (absQ opening) postings.val st.2.val ∧
      qLimbs st.1 ≤ qLimbs opening + st.2.val * (B + 1) ∧
      PrefixesCovered (absQ opening) postings.val maintenance.val st.2.val)
  · rintro ⟨current, index⟩ ⟨hile, hcw, hc, hcl, hprior⟩
    dsimp only at *
    unfold conservation.check_cash_path_loop.body
    have him : index.val < maintenance.val.length := by omega
    have hmidx : Slice.index_usize maintenance index = ok (maintenance.val[index.val]'him) :=
      eq_ok_of_spec_eq (Slice.index_usize_spec maintenance index (by simpa [Slice.length] using him))
    rw [hmidx]; simp only [ok_bind]
    have hmw := hmwf _ (List.getElem_mem him)
    have hml := hmlimbs _ (List.getElem_mem him)
    apply WP.spec_bind (q_is_negative_spec (maintenance.val[index.val]'him) hmw)
    intro mn hmn
    by_cases hmneg : mn = true
    · rw [ite_eq_left hmneg, spec_ok]
      exact ⟨⟨rfl, index.val, him, hmn.mp hmneg⟩, trivial⟩
    · rw [ite_eq_right hmneg]
      have hmnonneg : 0 ≤ absQ (maintenance.val[index.val]'him) :=
        le_of_not_gt (fun h => hmneg (hmn.mpr h))
      have hmul : (index.val + 1) * (B + 1) ≤ (postings.val.length + 1) * (B + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hmulid : (index.val + 1) * (B + 1) = index.val * (B + 1) + B + 1 := by ring
      apply WP.spec_bind (q_sub_spec current (maintenance.val[index.val]'him) hcw hmw (by omega))
      intro margin ⟨hmargin, hmargw, _⟩
      apply WP.spec_bind (q_is_negative_spec margin hmargw)
      intro short hshort
      by_cases hshorttrue : short = true
      · rw [ite_eq_left hshorttrue]
        apply WP.spec_bind (q_neg_spec margin hmargw)
        rintro violation ⟨hv, hvw, _⟩
        rw [spec_ok]
        refine ⟨⟨rfl, hvw, index, him, rfl, ?_, ?_⟩, trivial⟩
        · rw [hv]; linarith [hshort.mp hshorttrue]
        · rw [hv, hmargin, hc]; ring
      · rw [ite_eq_right hshorttrue]
        have hmargnonneg : 0 ≤ absQ margin :=
          le_of_not_gt (fun h => hshorttrue (hshort.mpr h))
        have hcovered : absQ (maintenance.val[index.val]'him) ≤
            CashPrefix (absQ opening) postings.val index.val := by
          rw [hmargin, hc] at hmargnonneg
          linarith
        have hthrough : PrefixesCovered (absQ opening) postings.val maintenance.val (index.val + 1) := by
          intro j hj hjm
          by_cases hji : j < index.val
          · exact hprior j hji hjm
          · have hji : j = index.val := by omega
            subst j
            exact ⟨hmnonneg, hcovered⟩
        by_cases hend : index = Slice.len postings
        · rw [ite_eq_left hend, spec_ok]
          have hendv : index.val = postings.val.length := by simpa [Slice.len] using congrArg UScalar.val hend
          refine ⟨⟨hcw, ?_, ?_⟩, by simpa [CheckedLimbs, hendv] using hcl⟩
          · simpa [CashPrefix, hendv] using hc
          · simpa [hshape, hendv] using hthrough
        · rw [ite_eq_right hend]
          have hip : index.val < postings.val.length := by
            have : index.val ≠ postings.val.length := fun h => hend (UScalar.eq_of_val_eq (by simpa [Slice.len] using h))
            omega
          have hpidx : Slice.index_usize postings index = ok (postings.val[index.val]'hip) :=
            eq_ok_of_spec_eq (Slice.index_usize_spec postings index (by simpa [Slice.length] using hip))
          rw [hpidx]; simp only [ok_bind]
          have hpw := hpwf _ (List.getElem_mem hip)
          have hpl := hplimbs _ (List.getElem_mem hip)
          apply WP.spec_bind (q_add_spec current (postings.val[index.val]'hip) hcw hpw (by omega))
          intro next ⟨hn, hnw, hnl⟩
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
          intro j hj
          have hjv : j.val = index.val + 1 := by simpa using hj
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, hnw, ?_, by rw [hjv]; omega, by simpa [hjv] using hthrough⟩, by omega⟩
          rw [hn, hc, hjv]
          simp only [CashPrefix, List.take_succ_eq_append_getElem hip, List.map_append,
            List.sum_append, List.map_singleton, List.sum_singleton]
          ring
  · exact hstate

/-- The actual extracted path checker computes final cash and checks every posting prefix.
The only premises are representation validity, dimension agreement, and arithmetic capacity;
no solvency or correct-output premise is supplied. -/
theorem check_cash_path_bounded_spec (opening : num.Q) (postings maintenance : Slice num.Q) (B : Nat)
    (howf : QWF opening) (hpwf : ∀ q ∈ postings.val, QWF q)
    (hmwf : ∀ q ∈ maintenance.val, QWF q)
    (hshape : maintenance.val.length = postings.val.length + 1)
    (hresources : CashPathResources opening postings maintenance B) :
    conservation.check_cash_path opening postings maintenance ⦃ result =>
      CashPathSpec (absQ opening) postings.val maintenance.val result ∧
      CheckedLimbs (qLimbs opening + postings.val.length * (B + 1)) result ⦄ := by
  unfold conservation.check_cash_path
  have hnempty : maintenance.length ≠ 0 := by simp [Slice.length, hshape]
  simp only [core.slice.Slice.is_empty, hnempty, decide_false, ok_bind, Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (Usize.sub_spec (x := Slice.len maintenance) (y := 1#usize) (by
    simp [Slice.len]; omega))
  intro n hn
  have hnv : n.val = postings.val.length := by simpa [Slice.len, hshape] using hn
  have hne : n = Slice.len postings := UScalar.eq_of_val_eq (by simpa [Slice.len] using hnv)
  simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, q_clone_eq, ok_bind]
  apply check_cash_path_loop_spec opening postings maintenance opening (0#usize) B hshape hpwf hmwf hresources
  refine ⟨by simp, howf, by simp [CashPrefix], by simp, ?_⟩
  intro j hj _
  simp at hj

theorem check_cash_path_spec (opening : num.Q) (postings maintenance : Slice num.Q) (B : Nat)
    (howf : QWF opening) (hpwf : ∀ q ∈ postings.val, QWF q)
    (hmwf : ∀ q ∈ maintenance.val, QWF q)
    (hshape : maintenance.val.length = postings.val.length + 1)
    (hresources : CashPathResources opening postings maintenance B) :
    conservation.check_cash_path opening postings maintenance ⦃ result =>
      CashPathSpec (absQ opening) postings.val maintenance.val result ⦄ := by
  exact spec_mono (check_cash_path_bounded_spec opening postings maintenance B
    howf hpwf hmwf hshape hresources) (fun _ h => h.1)

/-- Accepted reconciliation can release precisely the unused amount after all remaining debit. -/
theorem releasable_after_reconciliation_spec (before debit after : num.Q)
    (postings_complete reconciled : Bool)
    (hb : QWF before) (hd : QWF debit) (ha : QWF after)
    (hcap : 2 * (qLimbs before + qLimbs debit + qLimbs after + 1) + 4 < Usize.max) :
    conservation.releasable_after_reconciliation before debit after postings_complete reconciled
      ⦃ result => match result with
        | .Established slack => postings_complete = true ∧ reconciled = true ∧
            ContinuationSpec (absQ before) (absQ debit) (absQ after) (.Established slack)
        | .Refuted kind loc violation =>
            ContinuationSpec (absQ before) (absQ debit) (absQ after) (.Refuted kind loc violation)
        | .Rejected reason => reason = .IncompleteHistory ∨
            ContinuationSpec (absQ before) (absQ debit) (absQ after) (.Rejected reason) ⦄ := by
  cases postings_complete with
  | false => simp [conservation.releasable_after_reconciliation]
  | true =>
    cases reconciled with
    | false => simp [conservation.releasable_after_reconciliation]
    | true =>
      simp only [conservation.releasable_after_reconciliation, ↓reduceIte]
      refine spec_mono (check_continuation_transition_spec before debit after hb hd ha hcap) ?_
      intro result hr
      cases result with
      | Established slack => exact ⟨by trivial, by trivial, hr⟩
      | Refuted kind loc violation => exact hr
      | Rejected reason => exact Or.inr hr


/-- Positive admission is proved on the same extracted cash-path function: a representable
fully funded path returns a checked final balance, rather than merely avoiding a theorem's premise. -/
theorem check_cash_path_positive (opening : num.Q) (postings maintenance : Slice num.Q) (B : Nat)
    (howf : QWF opening) (hpwf : ∀ q ∈ postings.val, QWF q)
    (hmwf : ∀ q ∈ maintenance.val, QWF q)
    (hshape : maintenance.val.length = postings.val.length + 1)
    (hresources : CashPathResources opening postings maintenance B)
    (hfunded : PrefixesCovered (absQ opening) postings.val maintenance.val maintenance.val.length) :
    ∃ final, conservation.check_cash_path opening postings maintenance = ok (.Established final) ∧
      QWF final ∧ absQ final = absQ opening + (postings.val.map absQ).sum := by
  obtain ⟨result, hresult, hspec⟩ := exists_ok_of_spec
    (check_cash_path_spec opening postings maintenance B howf hpwf hmwf hshape hresources)
  cases result with
  | Established final => exact ⟨final, hresult, hspec.1, hspec.2.1⟩
  | Rejected reason =>
    obtain ⟨_, j, hj, hnegative⟩ := hspec
    exact False.elim ((not_lt_of_ge (hfunded j hj hj).1) hnegative)
  | Refuted kind loc violation =>
    obtain ⟨_, _, i, hi, _, hpositive, hvalue⟩ := hspec
    have hcovered := (hfunded i.val hi hi).2
    rw [hvalue] at hpositive
    exact False.elim (by linarith)

/-- A correct occurrence-bound posted amount is positively admitted on the defined term domain. -/
theorem check_posting_term_positive (posting : conservation.TermPosting)
    (occurrence : conservation.Occurrence) (term : conservation.PostingTerm)
    (absEnv : Std.Usize → ℚ) (B : Nat)
    (hpid : posting.occurrence_id = occurrence.id) (htid : posting.term_id = term.id)
    (harity : occurrence.inputs.val.length = term.input_count.val)
    (hcovered : InputsCovered term.expression occurrence.inputs.val.length)
    (hposted : QWF posting.amount) (hterm : ScalarExprWF term.expression)
    (hinputs : ∀ q ∈ occurrence.inputs.val, QWF q ∧ qLimbs q ≤ B)
    (henv : ∀ (i : Std.Usize) (hi : i.val < occurrence.inputs.val.length),
      absEnv i = absQ (occurrence.inputs.val[i.val]'hi))
    (hcap : 2 * (qLimbs posting.amount + scalarExprLimbCap B term.expression) + 4 < Usize.max)
    (hcorrect : absQ posting.amount = (absScalarExpr id term.expression hterm).eval absEnv) :
    ∃ checked, conservation.check_posting_term posting occurrence term = ok (.Established checked) ∧
      QWF checked ∧ absQ checked = absQ posting.amount := by
  obtain ⟨result, hresult, hspec⟩ := exists_ok_of_spec (check_posting_term_spec posting occurrence
    term absEnv B hpid htid harity hcovered hposted hterm hinputs henv hcap)
  cases result with
  | Established checked => exact ⟨checked, hresult, hspec.1, hspec.2.1.trans hcorrect.symm⟩
  | Rejected reason => exact False.elim hspec
  | Refuted kind loc violation =>
    obtain ⟨_, _, hvalue, hpositive⟩ := hspec
    have hzero : absQ violation = 0 := by simpa [hcorrect] using hvalue
    exact False.elim (by linarith)

/-- Any representable continuation satisfying the Bellman reserve inequality is admitted. -/
theorem check_continuation_transition_positive (before debit after : num.Q)
    (hb : QWF before) (hd : QWF debit) (ha : QWF after)
    (hcap : 2 * (qLimbs before + qLimbs debit + qLimbs after + 1) + 4 < Usize.max)
    (hbefore : 0 ≤ absQ before) (hafter : 0 ≤ absQ after)
    (hfunded : absQ debit + absQ after ≤ absQ before) :
    ∃ slack, conservation.check_continuation_transition before debit after = ok (.Established slack) ∧
      QWF slack ∧ absQ slack = absQ before - (absQ debit + absQ after) := by
  obtain ⟨result, hresult, hspec⟩ := exists_ok_of_spec
    (check_continuation_transition_spec before debit after hb hd ha hcap)
  cases result with
  | Established slack => exact ⟨slack, hresult, hspec.1, hspec.2.2.2.2⟩
  | Rejected reason =>
    obtain ⟨_, hbad⟩ := hspec
    rcases hbad with hbad | hbad
    · exact False.elim ((not_lt_of_ge hbefore) hbad)
    · exact False.elim ((not_lt_of_ge hafter) hbad)
  | Refuted kind loc violation =>
    obtain ⟨_, _, hpositive, hvalue⟩ := hspec
    exact False.elim (by linarith)

end SemArb.Realization.Conservation
