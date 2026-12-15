import SemArb.Realization.Numbers
import SemArb.World.Conservation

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

/-- Claim valuation is computed from its two source coordinates, with no independent mark. -/
theorem claim_value_spec (position : conservation.ClaimPosition) (unitPayoff : num.Q)
    (hq : QWF position.quantity) (he : QWF position.cash_entitlement) (hp : QWF unitPayoff)
    (hcap : 2 * (qLimbs position.quantity + qLimbs unitPayoff +
      qLimbs position.cash_entitlement) + 4 < Usize.max) :
    conservation.claim_value position unitPayoff ⦃ result =>
      absQ result = World.Conservation.claimValue (absQ position.quantity)
        (absQ position.cash_entitlement) (absQ unitPayoff) ∧ QWF result ∧
      qLimbs result ≤ qLimbs position.quantity + qLimbs unitPayoff +
        qLimbs position.cash_entitlement + 1 ⦄ := by
  unfold conservation.claim_value
  apply WP.spec_bind (q_mul_spec position.quantity unitPayoff hq hp (by omega))
  intro part ⟨hv, hvwf, hvl⟩
  refine spec_mono (q_add_spec part position.cash_entitlement hvwf he (by omega)) ?_
  rintro result ⟨hr, hrwf, hrl⟩
  exact ⟨by rw [hr, hv]; rfl, hrwf, by omega⟩

/-- An occurrence changes quantity and fixed entitlement separately, including at zero net
quantity. Acquisition cost is not substituted for either coordinate. -/
theorem claim_after_spec (position change : conservation.ClaimPosition)
    (hpq : QWF position.quantity) (hpe : QWF position.cash_entitlement)
    (hcq : QWF change.quantity) (hce : QWF change.cash_entitlement)
    (hqcap : 2 * (qLimbs position.quantity + qLimbs change.quantity) + 4 < Usize.max)
    (hecap : 2 * (qLimbs position.cash_entitlement + qLimbs change.cash_entitlement) + 4 < Usize.max) :
    conservation.claim_after position change ⦃ result =>
      QWF result.quantity ∧ QWF result.cash_entitlement ∧
      absQ result.quantity = absQ position.quantity + absQ change.quantity ∧
      absQ result.cash_entitlement = absQ position.cash_entitlement + absQ change.cash_entitlement ⦄ := by
  unfold conservation.claim_after
  apply WP.spec_bind (q_add_spec position.quantity change.quantity hpq hcq hqcap)
  intro quantity ⟨hq, hqwf, _⟩
  apply WP.spec_bind (q_add_spec position.cash_entitlement change.cash_entitlement hpe hce hecap)
  intro entitlement ⟨he, hewf, _⟩
  rw [spec_ok]
  exact ⟨hqwf, hewf, hq, he⟩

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

/-- Extending one native order by one distinct execution agrees with a
fresh sum of its whole trade partition, including after checkpoint restore. -/
theorem execution_prefix_step (history : List num.Q) (prior fill : num.Q)
    (pair : Slice num.Q) (B : Nat) (shape : pair.val = [prior, fill])
    (hprior : absQ prior = (history.map absQ).sum)
    (hwf : ∀ q ∈ pair.val, QWF q) (resources : SumResources pair B) :
    conservation.sum_postings pair ⦃ total =>
      QWF total ∧ absQ total = ((history ++ [fill]).map absQ).sum ⦄ := by
  refine spec_mono (sum_postings_spec pair B hwf resources) ?_
  intro total h
  exact ⟨h.1, by simp [h.2.1, shape, hprior]⟩

/-- The conservation law's comparison (ACCEPTANCE B2): a later statement is explained by the
established figure plus every posting since exactly when the extracted check establishes it, and
a residual in either direction is refuted with its magnitude. -/
theorem check_explained_spec (coordinate : conservation.Coordinate) (established : num.Q)
    (since : Slice num.Q) (stated : num.Q) (B : Nat)
    (he : QWF established) (hs : QWF stated) (hp : ∀ q ∈ since.val, QWF q)
    (resources : SumResources since B)
    (hcap : 2 * (qLimbs established + since.val.length * (B + 1) + 1 + qLimbs stated) + 4
      < Usize.max) :
    conservation.check_explained coordinate established since stated ⦃ verdict =>
      AmountComparisonSpec coordinate (absQ established + (since.val.map absQ).sum)
        (absQ stated) verdict ⦄ := by
  unfold conservation.check_explained
  apply WP.spec_bind (sum_postings_spec since B hp resources)
  intro total ⟨htwf, htv, htl⟩
  apply WP.spec_bind (q_add_spec established total he htwf (by omega))
  intro sum ⟨hsv, hswf, hsl⟩
  refine spec_mono (compare_amounts_spec coordinate sum stated hswf hs (by omega)) ?_
  intro verdict hverdict
  rw [hsv, htv] at hverdict
  exact hverdict

/-- The conservation law's state between two statements of a coordinate (ACCEPTANCE B2), read in
the rationals: the last figure the postings explained, and the sum of the postings since. -/
def ExplainedIs (state : conservation.Explained) (stated since : ℚ) : Prop :=
  QWF state.stated ∧ QWF state.since ∧ absQ state.stated = stated ∧ absQ state.since = since

/-- The state at a figure nothing since conditions: that figure, and zero since. -/
theorem explained_from_spec (stated : num.Q) (hs : QWF stated) :
    conservation.explained_from stated ⦃ state =>
      ExplainedIs state (absQ stated) 0 ∧ state.stated = stated ∧ qLimbs state.since = 0 ⦄ := by
  unfold conservation.explained_from
  rw [q_clone_eq, ok_bind]
  apply WP.spec_bind q_zero_spec
  intro z ⟨hz, hzwf, hzl⟩
  rw [spec_ok]
  exact ⟨⟨hs, hzwf, rfl, hz⟩, rfl, hzl⟩

/-- A posting received joins the sum since; the explained figure stands. -/
theorem explained_posting_spec (state : conservation.Explained) (amount : num.Q)
    (stated since : ℚ) (h : ExplainedIs state stated since) (ha : QWF amount)
    (hcap : 2 * (qLimbs state.since + qLimbs amount) + 4 < Usize.max) :
    conservation.explained_posting state amount ⦃ next =>
      ExplainedIs next stated (since + absQ amount) ∧ next.stated = state.stated ∧
        qLimbs next.since ≤ qLimbs state.since + qLimbs amount + 1 ⦄ := by
  obtain ⟨hswf, hnwf, hsv, hnv⟩ := h
  unfold conservation.explained_posting
  rw [q_clone_eq, ok_bind]
  apply WP.spec_bind (q_add_spec state.since amount hnwf ha hcap)
  intro sum ⟨hv, hwf, hl⟩
  rw [spec_ok]
  exact ⟨⟨hswf, hwf, hsv, by rw [hv, hnv]⟩, rfl, hl⟩

/-- The law's statement step (ACCEPTANCE B2): the next statement is established exactly when it
is the last explained figure plus the postings since, and a residual in either direction is
refuted with its magnitude. -/
theorem explained_statement_spec (coordinate : conservation.Coordinate)
    (state : conservation.Explained) (total : num.Q) (stated since : ℚ)
    (h : ExplainedIs state stated since) (ht : QWF total)
    (hcap : 2 * (qLimbs state.stated + qLimbs state.since + 1 + qLimbs total) + 4 < Usize.max) :
    conservation.explained_statement coordinate state total ⦃ verdict =>
      AmountComparisonSpec coordinate (stated + since) (absQ total) verdict ⦄ := by
  obtain ⟨hswf, hnwf, hsv, hnv⟩ := h
  unfold conservation.explained_statement
  apply WP.spec_bind (q_add_spec state.stated state.since hswf hnwf (by omega))
  intro sum ⟨hv, hwf, hl⟩
  refine spec_mono (compare_amounts_spec coordinate sum total hwf ht (by omega)) ?_
  intro verdict hverdict
  rw [hv, hsv, hnv] at hverdict
  exact hverdict

/-- The law stepped: each posting received since the last explained statement, one at a time. -/
def explainedPostings (state : conservation.Explained) :
    List num.Q → Result conservation.Explained
  | [] => ok state
  | amount :: rest => do
    let next ← conservation.explained_posting state amount
    explainedPostings next rest

/-- Stepping the postings one at a time leaves the state at the explained figure and the sum of
every posting received since. -/
theorem explainedPostings_spec (amounts : List num.Q) (B : Nat) :
    ∀ (state : conservation.Explained) (stated since : ℚ),
      ExplainedIs state stated since →
      (∀ q ∈ amounts, QWF q ∧ qLimbs q ≤ B) →
      2 * (qLimbs state.since + amounts.length * (B + 1) + B) + 4 < Usize.max →
      explainedPostings state amounts ⦃ next =>
        ExplainedIs next stated (since + (amounts.map absQ).sum) ∧
          next.stated = state.stated ∧
          qLimbs next.since ≤ qLimbs state.since + amounts.length * (B + 1) ⦄ := by
  induction amounts with
  | nil =>
    intro state stated since h _ _
    simp only [explainedPostings, List.map_nil, List.sum_nil, add_zero, List.length_nil,
      Nat.zero_mul]
    rw [spec_ok]
    exact ⟨h, rfl, le_refl _⟩
  | cons amount rest ih =>
    intro state stated since h hall hcap
    obtain ⟨hawf, hab⟩ := hall amount (List.mem_cons_self ..)
    have hlen : (amount :: rest).length = rest.length + 1 := List.length_cons ..
    rw [hlen, Nat.add_mul, Nat.one_mul] at hcap
    simp only [explainedPostings]
    apply WP.spec_bind (explained_posting_spec state amount stated since h hawf (by omega))
    intro next ⟨hnext, hstated, hlimbs⟩
    refine spec_mono (ih next stated (since + absQ amount) hnext
      (fun q hq => hall q (List.mem_cons_of_mem _ hq)) (by omega)) ?_
    rintro last ⟨hlast, hls, hll⟩
    refine ⟨?_, hls.trans hstated, ?_⟩
    · simpa [List.map_cons, List.sum_cons, add_assoc] using hlast
    · rw [hlen, Nat.add_mul, Nat.one_mul]
      omega

/-- The law as a state and its steps is the law over the account's history (ACCEPTANCE B2):
from an explained figure, each posting stepped as it is received and the next statement stepped
after them is judged exactly as `check_explained` judges that figure, every posting since, and
that statement together. -/
theorem explained_steps_spec (coordinate : conservation.Coordinate) (established : num.Q)
    (since : List num.Q) (stated : num.Q) (B : Nat)
    (he : QWF established) (hs : QWF stated) (hp : ∀ q ∈ since, QWF q ∧ qLimbs q ≤ B)
    (hcap : 2 * (qLimbs established + since.length * (B + 1) + B + 1 + qLimbs stated) + 4
      < Usize.max) :
    (do
      let opened ← conservation.explained_from established
      let state ← explainedPostings opened since
      conservation.explained_statement coordinate state stated) ⦃ verdict =>
      AmountComparisonSpec coordinate (absQ established + (since.map absQ).sum)
        (absQ stated) verdict ⦄ := by
  apply WP.spec_bind (explained_from_spec established he)
  intro opened ⟨hopened, hfigure, hzero⟩
  apply WP.spec_bind (explainedPostings_spec since B opened (absQ established) 0 hopened hp
    (by omega))
  intro state ⟨hstate, hstated, hlimbs⟩
  rw [zero_add] at hstate
  refine explained_statement_spec coordinate state stated (absQ established)
    ((since.map absQ).sum) hstate hs ?_
  rw [hstated, hfigure]
  omega

/-- Once all obligations on one economic position are extinguished, charge its
net cash shortfall once, never a negative loss. Completeness and exclusive
membership of the signed postings are separate keeper obligations. -/
theorem closed_shortfall_spec (postings : Slice num.Q) (B : Nat)
    (hwf : ∀ q ∈ postings.val, QWF q) (hr : SumResources postings B) :
    conservation.closed_shortfall postings ⦃ loss =>
      QWF loss ∧ absQ loss = max (-(postings.val.map absQ).sum) 0 ⦄ := by
  unfold conservation.closed_shortfall
  apply WP.spec_bind (sum_postings_spec postings B hwf hr)
  intro total ⟨htwf, ht, htl⟩
  apply WP.spec_bind (q_neg_spec total htwf)
  intro debit ⟨hd, hdwf, hdl⟩
  apply WP.spec_bind q_zero_spec
  intro z ⟨hz, hzwf, hzl⟩
  obtain ⟨_, _, hcap⟩ := hr
  have hlen : postings.val.length * (B + 1) ≤ (postings.val.length + 1) * (B + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  refine spec_mono (q_max_spec debit z hdwf hzwf (by omega)) ?_
  rintro loss ⟨hl, hlwf, _⟩
  exact ⟨hlwf, by rw [hl, hd, ht, hz]⟩

/-- The remaining receivable subtracts all and only the supplied signed cash applications.
Their source binding and uniqueness are the same separate obligations as account conservation. -/
theorem unsettled_cash_spec (entitlement : num.Q) (applications : Slice num.Q) (B : Nat)
    (he : QWF entitlement) (ha : ∀ q ∈ applications.val, QWF q)
    (resources : SumResources applications B)
    (hcap : 2 * (qLimbs entitlement + applications.val.length * (B + 1)) + 4 < Usize.max) :
    conservation.unsettled_cash entitlement applications ⦃ result =>
      absQ result = World.Conservation.unsettledCash (absQ entitlement)
        (applications.val.map absQ) ∧ QWF result ∧
      qLimbs result ≤ qLimbs entitlement + applications.val.length * (B + 1) + 1 ⦄ := by
  unfold conservation.unsettled_cash
  apply WP.spec_bind (sum_postings_spec applications B ha resources)
  intro total ⟨htwf, ht, htl⟩
  refine spec_mono (q_sub_spec entitlement total he htwf (by omega)) ?_
  rintro result ⟨hr, hrwf, hrl⟩
  exact ⟨by rw [hr, ht]; rfl, hrwf, by omega⟩

def RemainingCommitmentSpec (cap paid : ℚ) : certificate.Verdict num.Q → Prop
  | .Established remaining => QWF remaining ∧ 0 ≤ cap ∧ paid ≤ cap ∧
      absQ remaining = cap - paid
  | .Refuted kind loc violation => kind = .ReserveTransition ∧ loc = .Index 0#usize ∧
      QWF violation ∧ 0 ≤ cap ∧ 0 < absQ violation ∧ absQ violation = paid - cap
  | .Rejected reason => reason = .InvalidContinuation ∧ cap < 0

/-- The exact receiving boundary derives the residual of a cumulative cap; it does not certify
that cap's source coverage. In particular, an overdraw is refuted rather than clamped to zero. -/
private theorem remaining_commitment_bounded_spec (cap paid : num.Q) (hc : QWF cap) (hp : QWF paid)
    (hcap : 2 * (qLimbs cap + qLimbs paid) + 4 < Usize.max) :
    conservation.remaining_commitment cap paid ⦃ result =>
      RemainingCommitmentSpec (absQ cap) (absQ paid) result ∧
      match result with
      | .Established q => qLimbs q ≤ qLimbs cap + qLimbs paid + 1
      | _ => True ⦄ := by
  unfold conservation.remaining_commitment
  apply WP.spec_bind (q_is_negative_spec cap hc)
  intro negative hn
  by_cases hnegative : negative = true
  · rw [ite_eq_left hnegative, spec_ok]
    exact ⟨⟨rfl, hn.mp hnegative⟩, trivial⟩
  · rw [ite_eq_right hnegative]
    have hcn : 0 ≤ absQ cap := le_of_not_gt (fun h => hnegative (hn.mpr h))
    apply WP.spec_bind (q_sub_spec cap paid hc hp hcap)
    intro remaining ⟨hr, hrwf, hrl⟩
    apply WP.spec_bind (q_is_negative_spec remaining hrwf)
    intro overdraw ho
    by_cases hoverdraw : overdraw = true
    · rw [ite_eq_left hoverdraw]
      apply WP.spec_bind (q_neg_spec remaining hrwf)
      intro violation ⟨hv, hvwf, _⟩
      rw [spec_ok]
      exact ⟨⟨rfl, rfl, hvwf, hcn, by rw [hv]; linarith [ho.mp hoverdraw],
        by rw [hv, hr]; ring⟩, trivial⟩
    · rw [ite_eq_right hoverdraw, spec_ok]
      have hrn : 0 ≤ absQ remaining := le_of_not_gt (fun h => hoverdraw (ho.mpr h))
      exact ⟨⟨hrwf, hcn, by linarith, hr⟩, hrl⟩

theorem remaining_commitment_spec (cap paid : num.Q) (hc : QWF cap) (hp : QWF paid)
    (hcap : 2 * (qLimbs cap + qLimbs paid) + 4 < Usize.max) :
    conservation.remaining_commitment cap paid ⦃ result =>
      RemainingCommitmentSpec (absQ cap) (absQ paid) result ⦄ :=
  spec_mono (remaining_commitment_bounded_spec cap paid hc hp hcap) (fun _ h => h.1)

theorem remaining_commitment_positive (cap paid : num.Q) (hc : QWF cap) (hp : QWF paid)
    (hcap : 2 * (qLimbs cap + qLimbs paid) + 4 < Usize.max)
    (hcn : 0 ≤ absQ cap) (hpaid : absQ paid ≤ absQ cap) :
    ∃ remaining, conservation.remaining_commitment cap paid = ok (.Established remaining) ∧
      QWF remaining ∧ absQ remaining = absQ cap - absQ paid := by
  obtain ⟨result, hresult, hspec⟩ := exists_ok_of_spec (remaining_commitment_spec cap paid hc hp hcap)
  cases result with
  | Established remaining => exact ⟨remaining, hresult, hspec.1, hspec.2.2.2⟩
  | Rejected reason => exact False.elim ((not_lt_of_ge hcn) hspec.2)
  | Refuted kind loc violation =>
    have hpositive := hspec.2.2.2.2.1
    have hvalue := hspec.2.2.2.2.2
    exact False.elim (by linarith)

/-- A coherent order needs precisely one binding execution price for
each direction. The sell check also requires a nonnegative native cap. -/
theorem execution_price_bounds (prices : List ℚ) (low high limit : ℚ)
    (lo : low ∈ prices) (hi : high ∈ prices)
    (bounds : ∀ p ∈ prices, low ≤ p ∧ p ≤ high) :
    ((∀ p ∈ prices, 0 ≤ limit ∧ p ≤ limit) ↔ 0 ≤ limit ∧ high ≤ limit) ∧
    ((∀ p ∈ prices, 0 ≤ p ∧ limit ≤ p) ↔ 0 ≤ low ∧ limit ≤ low) := by
  constructor
  · exact ⟨fun h => h high hi, fun h p hp => ⟨h.1, le_trans (bounds p hp).2 h.2⟩⟩
  · exact ⟨fun h => h low lo, fun h p hp =>
      ⟨le_trans h.1 (bounds p hp).1, le_trans h.2 (bounds p hp).1⟩⟩

/-- One row per distinct open commitment in a common clearing unit.
The signed debit is the cumulative posting sum at the observed cut. -/
structure CoveredPrefix where
  cap : num.Q
  paid : num.Q
  remaining : num.Q
  capWF : QWF cap
  paidWF : QWF paid
  room : 2 * (qLimbs cap + qLimbs paid) + 4 < Usize.max
  accepted : conservation.remaining_commitment cap paid = ok (.Established remaining)

/-- Arbitrarily interleaved partial fills preserve the aggregate bound at
every covered cut. Changing the order or number of fills requires no
enumeration of execution subsets. Credits are signed and stay in the sum. -/
theorem covered_prefixes_conserve (rows : List CoveredPrefix) :
    0 ≤ (rows.map (fun r => absQ r.remaining)).sum ∧
    (rows.map (fun r => absQ r.paid)).sum + (rows.map (fun r => absQ r.remaining)).sum =
      (rows.map (fun r => absQ r.cap)).sum := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    have hspec := remaining_commitment_spec r.cap r.paid r.capWF r.paidWF r.room
    rw [r.accepted, spec_ok] at hspec
    simp only [RemainingCommitmentSpec] at hspec
    obtain ⟨_, _, hpaid, hremaining⟩ := hspec
    simp only [List.map_cons, List.sum_cons]
    constructor
    · exact add_nonneg (by rw [hremaining]; exact sub_nonneg.mpr hpaid) ih.1
    · rw [hremaining]
      linarith [ih.2]

def ContinuationSpec (before debit after : ℚ) : certificate.Verdict num.Q → Prop
  | .Established slack => QWF slack ∧ 0 ≤ before ∧ 0 ≤ after ∧
      debit + after ≤ before ∧ absQ slack = before - (debit + after)
  | .Refuted kind _ violation => kind = .ReserveTransition ∧ QWF violation ∧
      0 < absQ violation ∧ absQ violation = debit + after - before
  | .Rejected reason => reason = .InvalidContinuation ∧ (before < 0 ∨ after < 0)

/-- Extracted continuation acceptance establishes the Bellman inequality and exact release slack. -/
private theorem check_continuation_transition_bounded_spec (before debit after : num.Q)
    (hb : QWF before) (hd : QWF debit) (ha : QWF after)
    (hcap : 2 * (qLimbs before + qLimbs debit + qLimbs after + 1) + 4 < Usize.max) :
    conservation.check_continuation_transition before debit after ⦃ result =>
      ContinuationSpec (absQ before) (absQ debit) (absQ after) result ∧
      match result with
      | .Established q => qLimbs q ≤ qLimbs before + qLimbs debit + qLimbs after + 2
      | _ => True ⦄ := by
  unfold conservation.check_continuation_transition
  apply WP.spec_bind (q_is_negative_spec after ha)
  intro an han
  by_cases hat : an = true
  · rw [ite_eq_left hat, spec_ok]
    exact ⟨⟨rfl, Or.inr (han.mp hat)⟩, trivial⟩
  · rw [ite_eq_right hat]
    have han0 : 0 ≤ absQ after := le_of_not_gt (fun h => hat (han.mpr h))
    apply WP.spec_bind (q_add_spec debit after hd ha (by omega))
    intro needed ⟨hn, hnwf, hnl⟩
    refine spec_mono (remaining_commitment_bounded_spec before needed hb hnwf (by omega)) ?_
    rintro result ⟨hresult, hrl⟩
    cases result with
    | Established slack =>
      change qLimbs slack ≤ qLimbs before + qLimbs needed + 1 at hrl
      exact ⟨⟨hresult.1, hresult.2.1, han0, by simpa [hn] using hresult.2.2.1,
        by simpa [hn] using hresult.2.2.2⟩, by dsimp; omega⟩
    | Rejected reason => exact ⟨⟨hresult.1, Or.inl hresult.2⟩, trivial⟩
    | Refuted kind loc violation =>
      exact ⟨⟨hresult.1, hresult.2.2.1, hresult.2.2.2.2.1,
        by simpa [hn] using hresult.2.2.2.2.2⟩, trivial⟩

theorem check_continuation_transition_spec (before debit after : num.Q)
    (hb : QWF before) (hd : QWF debit) (ha : QWF after)
    (hcap : 2 * (qLimbs before + qLimbs debit + qLimbs after + 1) + 4 < Usize.max) :
    conservation.check_continuation_transition before debit after ⦃ result =>
      ContinuationSpec (absQ before) (absQ debit) (absQ after) result ⦄ :=
  spec_mono (check_continuation_transition_bounded_spec before debit after hb hd ha hcap)
    (fun _ h => h.1)

/-- At a reconciled prefix, the returned amount is the greatest amount
simultaneously covered by the keeper and by the continuation inequality. -/
def ConfirmedReleaseSpec (before debit after free : ℚ) : certificate.Verdict num.Q → Prop
  | .Established amount =>
      QWF amount ∧ 0 ≤ before ∧ 0 ≤ after ∧ 0 ≤ absQ amount ∧
      absQ amount ≤ free ∧ debit + after + absQ amount ≤ before ∧
      ∀ x : ℚ, x ≤ free → debit + after + x ≤ before → x ≤ absQ amount
  | .Rejected reason => reason = .InvalidContinuation ∧
      (free < 0 ∨ before < 0 ∨ after < 0)
  | .Refuted kind loc violation =>
      ContinuationSpec before debit after (.Refuted kind loc violation)

theorem confirmed_release_spec (before debit after free : num.Q)
    (hb : QWF before) (hd : QWF debit) (ha : QWF after) (hf : QWF free)
    (hcap : 2 * (qLimbs before + qLimbs debit + qLimbs after + qLimbs free + 1) + 4 < Usize.max) :
    conservation.confirmed_release before debit after free ⦃ result =>
      ConfirmedReleaseSpec (absQ before) (absQ debit) (absQ after) (absQ free) result ⦄ := by
  unfold conservation.confirmed_release
  apply WP.spec_bind (q_is_negative_spec free hf)
  intro negative hn
  by_cases hneg : negative = true
  · rw [ite_eq_left hneg, spec_ok]
    exact ⟨rfl, Or.inl (hn.mp hneg)⟩
  rw [ite_eq_right hneg]
  have hfree : 0 ≤ absQ free := le_of_not_gt (fun h => hneg (hn.mpr h))
  apply WP.spec_bind (check_continuation_transition_bounded_spec before debit after hb hd ha (by omega))
  rintro result ⟨hs, hlimbs⟩
  cases result with
  | Rejected reason =>
    rw [spec_ok]
    exact ⟨hs.1, Or.inr hs.2⟩
  | Refuted kind loc violation =>
    rw [spec_ok]
    exact hs
  | Established slack =>
    change qLimbs slack ≤ qLimbs before + qLimbs debit + qLimbs after + 2 at hlimbs
    obtain ⟨hwf, hbefore, hafter, hvalid, hslack⟩ := hs
    apply WP.spec_bind (q_min_spec slack free hwf hf (by omega))
    rintro amount ⟨heq, hawf, _⟩
    rw [spec_ok]
    refine ⟨hawf, hbefore, hafter, ?_, ?_, ?_, ?_⟩
    · rw [heq, hslack]
      exact le_min (sub_nonneg.mpr hvalid) hfree
    · rw [heq]
      exact min_le_right _ _
    · have h := min_le_left (absQ slack) (absQ free)
      linarith
    · intro x hx hx'
      rw [heq, hslack]
      exact le_min (by linarith) hx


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


/-- Changing the quote does not change any other recorded occurrence input. -/
def quotedValue (e : amount.ScalarExpr Std.Usize) (he : ScalarExprWF e)
    (env : Std.Usize → ℚ) (input : Std.Usize) (price : ℚ) : ℚ :=
  (absScalarExpr id e he).eval (Function.update env input price)

theorem price_independent_spec (e : amount.ScalarExpr Std.Usize) (input : Std.Usize)
    (he : ScalarExprWF e) :
    conservation.price_independent e input ⦃ result =>
      result = true ↔ input ∉ (absScalarExpr id e he).reads ⦄ := by
  induction e with
  | Const q => simp [conservation.price_independent, absScalarExpr, World.ScalarExpr.reads]
  | Input i => simp [conservation.price_independent, absScalarExpr, World.ScalarExpr.reads, ne_comm]
  | Neg a ih => simpa [conservation.price_independent, absScalarExpr, World.ScalarExpr.reads] using ih he
  | Round mode qm a ih =>
    simpa [conservation.price_independent, absScalarExpr, World.ScalarExpr.reads] using ih he.2
  | Add a b iha ihb | Mul a b iha ihb | Least a b iha ihb | Greatest a b iha ihb =>
    rw [conservation.price_independent]
    simpa only [absScalarExpr, World.ScalarExpr.reads, Finset.mem_union, not_or] using
      bool_and_spec _ _ _ _ (iha he.1) (ihb he.2)
  | DivOr a b o iha ihb iho =>
    rw [conservation.price_independent]
    simpa only [absScalarExpr, World.ScalarExpr.reads, Finset.mem_union, not_or, and_assoc] using
      bool_and_spec _ _ _ _ (iha he.1) (bool_and_spec _ _ _ _ (ihb he.2.1) (iho he.2.2))
  | IfLe a b y no iha ihb ihy ihn =>
    rw [conservation.price_independent]
    simpa only [absScalarExpr, World.ScalarExpr.reads, Finset.mem_union, not_or, and_assoc] using
      bool_and_spec _ _ _ _ (iha he.1)
        (bool_and_spec _ _ _ _ (ihb he.2.1) (bool_and_spec _ _ _ _ (ihy he.2.2.1) (ihn he.2.2.2)))

theorem quotedValue_constant (e : amount.ScalarExpr Std.Usize) (he : ScalarExprWF e)
    (env : Std.Usize → ℚ) (input : Std.Usize)
    (h : input ∉ (absScalarExpr id e he).reads) (price : ℚ) :
    quotedValue e he env input price = quotedValue e he env input 0 := by
  apply World.ScalarExpr.eval_eq_of_agree
  intro i hi
  have hne : i ≠ input := by intro heq; subst i; exact h hi
  simp [Function.update_of_ne hne]

private theorem price_independent_constant_spec (e : amount.ScalarExpr Std.Usize)
    (he : ScalarExprWF e) (env : Std.Usize → ℚ) (input : Std.Usize) :
    conservation.price_independent e input ⦃ result => result = true →
      ∀ price, quotedValue e he env input price = quotedValue e he env input 0 ⦄ := by
  refine spec_mono (price_independent_spec e input he) ?_
  intro result h htrue price
  exact quotedValue_constant e he env input (h.mp htrue) price

/-- A semantic property of the original quote function, not a new expression or proof language. -/
def AffineQuote (f : ℚ → ℚ) : Prop := ∃ slope intercept, ∀ price, f price = slope * price + intercept

private theorem bool_and_implies (left right : Result Bool) (P Q : Prop)
    (hl : left ⦃ b => b = true → P ⦄) (hr : right ⦃ b => b = true → Q ⦄) :
    (do let b ← left; if b then right else ok false) ⦃ b => b = true → P ∧ Q ⦄ := by
  apply WP.spec_bind hl
  intro b hb
  cases b with
  | false => simp
  | true =>
    refine spec_mono hr ?_
    intro result h htrue
    exact ⟨hb rfl, h htrue⟩

/-- Structural acceptance establishes affinity for every rational quote. Other occurrence
inputs stay fixed, including price-independent branch conditions and divisors. -/
theorem price_affine_spec (e : amount.ScalarExpr Std.Usize) (he : ScalarExprWF e)
    (env : Std.Usize → ℚ) (input : Std.Usize) :
    conservation.price_affine e input ⦃ result => result = true →
      AffineQuote (quotedValue e he env input) ⦄ := by
  induction e with
  | Const q =>
    rw [conservation.price_affine, spec_ok]
    intro _
    exact ⟨0, absQ q, fun price => by simp [quotedValue, absScalarExpr, World.ScalarExpr.eval]⟩
  | Input i =>
    rw [conservation.price_affine, spec_ok]
    intro _
    by_cases hi : i = input
    · subst i
      exact ⟨1, 0, fun price => by simp [quotedValue, absScalarExpr, World.ScalarExpr.eval]⟩
    · exact ⟨0, env i, fun price => by
        simp [quotedValue, absScalarExpr, World.ScalarExpr.eval, Function.update_of_ne hi]⟩
  | Neg a iha =>
    rw [conservation.price_affine]
    refine spec_mono (iha he) ?_
    intro result h htrue
    obtain ⟨slope, intercept, hv⟩ := h htrue
    refine ⟨-slope, -intercept, ?_⟩
    intro price
    change -quotedValue a he env input price = _
    rw [hv]
    ring
  | Add a b iha ihb =>
    rw [conservation.price_affine]
    refine spec_mono (bool_and_implies _ _ _ _ (iha he.1) (ihb he.2)) ?_
    intro result h htrue
    obtain ⟨⟨sa, ia, ha⟩, ⟨sb, ib, hb⟩⟩ := h htrue
    refine ⟨sa + sb, ia + ib, ?_⟩
    intro price
    change quotedValue a he.1 env input price + quotedValue b he.2 env input price = _
    rw [ha, hb]
    ring
  | Mul a b iha ihb =>
    have right := bool_and_implies _ _ _ _ (iha he.1)
      (price_independent_constant_spec b he.2 env input)
    have hright :
        (do
          let accepted ← conservation.price_affine a input
          if accepted then conservation.price_independent b input else ok false)
        ⦃ result => result = true → AffineQuote (quotedValue (.Mul a b) he env input) ⦄ := by
      refine spec_mono right ?_
      intro result h htrue
      obtain ⟨⟨sa, ia, ha⟩, hb⟩ := h htrue
      refine ⟨sa * quotedValue b he.2 env input 0, ia * quotedValue b he.2 env input 0, ?_⟩
      intro price
      change quotedValue a he.1 env input price * quotedValue b he.2 env input price = _
      rw [ha, hb]
      ring
    rw [conservation.price_affine]
    apply WP.spec_bind (price_independent_constant_spec a he.1 env input)
    intro independent hindependent
    by_cases hi : independent = true
    · rw [ite_eq_left hi]
      apply WP.spec_bind (ihb he.2)
      intro affine haffine
      by_cases hb : affine = true
      · rw [ite_eq_left hb, spec_ok]
        intro _
        obtain ⟨sb, ib, hv⟩ := haffine hb
        refine ⟨quotedValue a he.1 env input 0 * sb, quotedValue a he.1 env input 0 * ib, ?_⟩
        intro price
        change quotedValue a he.1 env input price * quotedValue b he.2 env input price = _
        rw [hindependent hi, hv]
        ring
      · rw [ite_eq_right hb]
        exact hright
    · rw [ite_eq_right hi]
      exact hright
  | DivOr a b o iha ihb iho =>
    rw [conservation.price_affine]
    refine spec_mono (bool_and_implies _ _ _ _
      (price_independent_constant_spec b he.2.1 env input)
      (bool_and_implies _ _ _ _ (iha he.1) (iho he.2.2))) ?_
    intro result h htrue
    obtain ⟨hb, ⟨sa, ia, ha⟩, ⟨so, io, ho⟩⟩ := h htrue
    by_cases hz : quotedValue b he.2.1 env input 0 = 0
    · refine ⟨so, io, ?_⟩
      intro price
      change (if quotedValue b he.2.1 env input price = 0 then
        quotedValue o he.2.2 env input price else
        quotedValue a he.1 env input price / quotedValue b he.2.1 env input price) = _
      rw [hb, ite_eq_left hz, ho]
    · refine ⟨sa / quotedValue b he.2.1 env input 0,
        ia / quotedValue b he.2.1 env input 0, ?_⟩
      intro price
      change (if quotedValue b he.2.1 env input price = 0 then
        quotedValue o he.2.2 env input price else
        quotedValue a he.1 env input price / quotedValue b he.2.1 env input price) = _
      rw [hb, ite_eq_right hz, ha]
      ring
  | IfLe a b y no iha ihb ihy ihn =>
    rw [conservation.price_affine]
    refine spec_mono (bool_and_implies _ _ _ _
      (price_independent_constant_spec a he.1 env input)
      (bool_and_implies _ _ _ _ (price_independent_constant_spec b he.2.1 env input)
        (bool_and_implies _ _ _ _ (ihy he.2.2.1) (ihn he.2.2.2)))) ?_
    intro result h htrue
    obtain ⟨ha, hb, ⟨sy, iy, hy⟩, ⟨sn, inn, hn⟩⟩ := h htrue
    by_cases hle : quotedValue a he.1 env input 0 ≤ quotedValue b he.2.1 env input 0
    · refine ⟨sy, iy, ?_⟩
      intro price
      change (if quotedValue a he.1 env input price ≤ quotedValue b he.2.1 env input price then
        quotedValue y he.2.2.1 env input price else quotedValue no he.2.2.2 env input price) = _
      rw [ha, hb, ite_eq_left hle, hy]
    · refine ⟨sn, inn, ?_⟩
      intro price
      change (if quotedValue a he.1 env input price ≤ quotedValue b he.2.1 env input price then
        quotedValue y he.2.2.1 env input price else quotedValue no he.2.2.2 env input price) = _
      rw [ha, hb, ite_eq_right hle, hn]
  | Least a b _ _ | Greatest a b _ _ | Round _ _ a _ =>
    rw [conservation.price_affine]
    refine spec_mono (price_independent_constant_spec _ he env input) ?_
    intro result h htrue
    exact ⟨0, _, fun price => by simpa using h htrue price⟩

theorem affineQuote_interpolation {f : ℚ → ℚ} (h : AffineQuote f) (price : ℚ) :
    f price = (f 1 - f 0) * price + f 0 := by
  obtain ⟨slope, intercept, h⟩ := h
  rw [h price, h 1, h 0]
  ring

theorem quoted_occurrence_inputs_refine_on (o : conservation.Occurrence)
    (e : amount.ScalarExpr Std.Usize) (env : Std.Usize → ℚ)
    (input : Std.Usize) (price : num.Q) (B : Nat)
    (hprice : QWF price) (hpriceB : qLimbs price ≤ B)
    (hinputs : ∀ q ∈ o.inputs.val, QWF q ∧ qLimbs q ≤ B)
    (henv : ∀ (i : Std.Usize) (hi : i.val < o.inputs.val.length),
      env i = absQ (o.inputs.val[i.val]'hi))
    (hcovered : InputsCovered e o.inputs.val.length) :
    ExprInputsRefines conservation.QuotedOccurrence.Insts.ExactAmountInputsUsize
      { occurrence := o, price_input := input, price := price }
      (Function.update env input (absQ price)) B e := by
  induction e with
  | Const _ => trivial
  | Input i =>
    change i.val < o.inputs.val.length at hcovered
    change conservation.QuotedOccurrence.Insts.ExactAmountInputsUsize.value
      { occurrence := o, price_input := input, price := price } i ⦃ q =>
        absQ q = Function.update env input (absQ price) i ∧ QWF q ∧ qLimbs q ≤ B ⦄
    unfold conservation.QuotedOccurrence.Insts.ExactAmountInputsUsize.value
    by_cases hi : i = input
    · rw [ite_eq_left hi, q_clone_eq, spec_ok]
      exact ⟨by simp [hi], hprice, hpriceB⟩
    · rw [ite_eq_right hi, alloc.vec.Vec.index_slice_index]
      have hlookup : alloc.vec.Vec.index_usize o.inputs i = ok (o.inputs.val[i.val]'hcovered) :=
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec o.inputs i hcovered)
      rw [hlookup, ok_bind, q_clone_eq, spec_ok]
      exact ⟨by simpa [Function.update_of_ne hi] using (henv i hcovered).symm,
        hinputs _ (List.getElem_mem hcovered)⟩
  | Add a b iha ihb | Mul a b iha ihb | Least a b iha ihb | Greatest a b iha ihb =>
    exact ⟨iha hcovered.1, ihb hcovered.2⟩
  | Neg a ih | Round _ _ a ih => exact ih hcovered
  | DivOr a b o iha ihb iho => exact ⟨iha hcovered.1, ihb hcovered.2.1, iho hcovered.2.2⟩
  | IfLe a b y no iha ihb ihy ihn =>
    exact ⟨iha hcovered.1, ihb hcovered.2.1, ihy hcovered.2.2.1, ihn hcovered.2.2.2⟩

def PrincipalClaimSpec (expected : conservation.ClaimPosition) (input : Std.Usize)
    (posted evaluated : ℚ) (quote : ℚ → ℚ) : certificate.Verdict conservation.ClaimPosition → Prop
  | .Established checked => checked = expected ∧ posted = evaluated ∧
      ∀ price, quote price = -World.Conservation.claimValue
        (absQ expected.quantity) (absQ expected.cash_entitlement) price
  | .Refuted kind loc violation => kind = .PostingTermMismatch ∧ QWF violation ∧
      0 < absQ violation ∧
      (absQ violation = |posted - evaluated| ∨
        (loc = .Pair input 0#usize ∧ absQ violation = |quote 1 - quote 0 + absQ expected.quantity|) ∨
        (loc = .Pair input 1#usize ∧ absQ violation = |quote 0 + absQ expected.cash_entitlement|))
  | .Rejected reason => reason = .InvalidIndex ∨ reason = .InvalidBasis

private theorem principal_expected_clone_eq (expected : conservation.ClaimPosition) :
    conservation.ClaimPosition.Insts.CoreCloneClone.clone expected = ok expected := by
  cases expected
  simp [conservation.ClaimPosition.Insts.CoreCloneClone.clone, q_clone_eq]

/-- The accepted claim is supplied independently from the governing rights. The actual source
posting is verified, and both coefficients of its principal law agree with that claim for all
rational quotes. An affine fee in principal is a mismatch, not a new entitlement. -/
theorem check_principal_claim_spec (posting : conservation.TermPosting)
    (occurrence : conservation.Occurrence) (term : conservation.PostingTerm)
    (input : Std.Usize) (expected : conservation.ClaimPosition)
    (env : Std.Usize → ℚ) (B : Nat)
    (hpid : posting.occurrence_id = occurrence.id) (htid : posting.term_id = term.id)
    (harity : occurrence.inputs.val.length = term.input_count.val)
    (hcovered : InputsCovered term.expression occurrence.inputs.val.length)
    (hposted : QWF posting.amount) (hterm : ScalarExprWF term.expression)
    (hquantity : QWF expected.quantity) (hentitlement : QWF expected.cash_entitlement)
    (hinputs : ∀ q ∈ occurrence.inputs.val, QWF q ∧ qLimbs q ≤ B)
    (henv : ∀ (i : Std.Usize) (hi : i.val < occurrence.inputs.val.length),
      env i = absQ (occurrence.inputs.val[i.val]'hi))
    (hone : 1 ≤ B)
    (hcap : 2 * (qLimbs posting.amount + 2 * scalarExprLimbCap B term.expression +
      qLimbs expected.quantity + qLimbs expected.cash_entitlement + 1) + 4 < Usize.max) :
    conservation.check_principal_claim posting occurrence term input expected ⦃ result =>
      PrincipalClaimSpec expected input (absQ posting.amount)
        ((absScalarExpr id term.expression hterm).eval env)
        (quotedValue term.expression hterm env input) result ⦄ := by
  unfold conservation.check_principal_claim
  apply WP.spec_bind (check_posting_term_spec posting occurrence term env B
    hpid htid harity hcovered hposted hterm hinputs henv (by omega))
  intro postingResult hposting
  cases postingResult with
  | Rejected reason => exact False.elim hposting
  | Refuted kind loc violation =>
    rw [spec_ok]
    exact ⟨hposting.1, hposting.2.1, hposting.2.2.2, Or.inl hposting.2.2.1⟩
  | Established checked =>
    by_cases hindex : input >= term.input_count
    · rw [ite_eq_left hindex, spec_ok]
      exact Or.inl rfl
    · rw [ite_eq_right hindex]
      apply WP.spec_bind (price_affine_spec term.expression hterm env input)
      intro affine haffine
      by_cases ha : affine = true
      · rw [ite_eq_left ha]
        apply WP.spec_bind q_zero_spec
        intro zero ⟨hz, hzwf, hzl⟩
        apply WP.spec_bind q_one_spec
        intro one ⟨ho, howf, hol⟩
        apply WP.spec_bind (scalarExpr_eval_on_spec id
          conservation.QuotedOccurrence.Insts.ExactAmountInputsUsize term.expression
          { occurrence := occurrence, price_input := input, price := zero }
          (Function.update env input (absQ zero)) B hterm
          (quoted_occurrence_inputs_refine_on occurrence term.expression env input zero B
            hzwf (by omega) hinputs henv hcovered) (by omega))
        intro atZero ⟨hzeroRaw, hzeroWF, hzeroLimbs⟩
        have hzero : absQ atZero = quotedValue term.expression hterm env input 0 := by
          simpa [quotedValue, hz] using hzeroRaw
        apply WP.spec_bind (scalarExpr_eval_on_spec id
          conservation.QuotedOccurrence.Insts.ExactAmountInputsUsize term.expression
          { occurrence := occurrence, price_input := input, price := one }
          (Function.update env input (absQ one)) B hterm
          (quoted_occurrence_inputs_refine_on occurrence term.expression env input one B
            howf (by omega) hinputs henv hcovered) (by omega))
        intro atOne ⟨honeRaw, honeWF, honeLimbs⟩
        have honeValue : absQ atOne = quotedValue term.expression hterm env input 1 := by
          simpa [quotedValue, ho] using honeRaw
        apply WP.spec_bind (q_sub_spec atOne atZero honeWF hzeroWF (by omega))
        intro difference ⟨hd, hdwf, hdl⟩
        apply WP.spec_bind (q_add_spec difference expected.quantity hdwf hquantity (by omega))
        intro mismatch ⟨hm, hmwf, _⟩
        apply WP.spec_bind (q_is_zero_spec mismatch hmwf)
        intro zeroSlope hzeroSlope
        by_cases hs : zeroSlope = true
        · rw [ite_eq_left hs]
          have hslope : quotedValue term.expression hterm env input 1 -
              quotedValue term.expression hterm env input 0 = -absQ expected.quantity := by
            have h := hzeroSlope.mp hs
            rw [hm, hd, honeValue, hzero] at h
            linarith
          apply WP.spec_bind (q_add_spec atZero expected.cash_entitlement hzeroWF hentitlement (by omega))
          intro mismatchCash ⟨hc, hcwf, _⟩
          apply WP.spec_bind (q_is_zero_spec mismatchCash hcwf)
          intro zeroCash hzeroCash
          by_cases he : zeroCash = true
          · rw [ite_eq_left he, principal_expected_clone_eq, ok_bind, spec_ok]
            have hintercept : quotedValue term.expression hterm env input 0 =
                -absQ expected.cash_entitlement := by
              have h := hzeroCash.mp he
              rw [hc, hzero] at h
              linarith
            refine ⟨rfl, hposting.2.2, ?_⟩
            intro price
            rw [affineQuote_interpolation (haffine ha) price, hslope, hintercept]
            unfold World.Conservation.claimValue
            ring
          · rw [ite_eq_right he]
            apply WP.spec_bind (q_abs_spec mismatchCash hcwf)
            intro violation ⟨hv, hvwf, _⟩
            rw [spec_ok]
            refine ⟨rfl, hvwf, ?_, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
            · rw [hv]
              exact abs_pos.mpr (fun h => he (hzeroCash.mpr h))
            · rw [hv, hc, hzero]
        · rw [ite_eq_right hs]
          apply WP.spec_bind (q_abs_spec mismatch hmwf)
          intro violation ⟨hv, hvwf, _⟩
          rw [spec_ok]
          refine ⟨rfl, hvwf, ?_, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
          · rw [hv]
            exact abs_pos.mpr (fun h => hs (hzeroSlope.mpr h))
          · rw [hv, hm, hd, honeValue, hzero]
      · rw [ite_eq_right ha, spec_ok]
        exact Or.inr rfl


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

/-! ## Native binary execution claims -/

/-- The two independent claim coordinates, interpreted over exact rational amounts. -/
def NativeClaimRefines (quantity entitlement : ℚ) (claim : conservation.ClaimPosition) : Prop :=
  QWF claim.quantity ∧ QWF claim.cash_entitlement ∧
    absQ claim.quantity = quantity ∧ absQ claim.cash_entitlement = entitlement

def LongClaimSpec (quantity : ℚ) : certificate.Verdict conservation.ClaimPosition → Prop
  | .Established claim => 0 ≤ quantity ∧ NativeClaimRefines quantity 0 claim
  | .Rejected reason => reason = .NegativeQuantity ∧ quantity < 0
  | .Refuted _ _ _ => False

theorem long_claim_spec (quantity : num.Q) (hq : QWF quantity) :
    conservation.long_claim quantity ⦃ result => LongClaimSpec (absQ quantity) result ⦄ := by
  unfold conservation.long_claim
  apply WP.spec_bind (q_is_negative_spec quantity hq)
  intro negative hn
  by_cases hnegative : negative = true
  · rw [ite_eq_left hnegative, spec_ok]
    exact ⟨rfl, hn.mp hnegative⟩
  rw [ite_eq_right hnegative, q_clone_eq]
  simp only [ok_bind]
  apply WP.spec_bind q_zero_spec
  intro zero ⟨hz, hzwf, _⟩
  rw [spec_ok]
  exact ⟨le_of_not_gt (fun h => hnegative (hn.mpr h)), hq, hzwf, rfl, hz⟩

def FundedBinaryClaimSpec (side : schema.Side) (quantity payout : ℚ) :
    certificate.Verdict conservation.ClaimPosition → Prop
  | .Established claim => 0 ≤ quantity ∧ 0 < payout ∧
      NativeClaimRefines (match side with | .Buy => quantity | .Sell => -quantity)
        (match side with | .Buy => 0 | .Sell => quantity * payout) claim
  | .Rejected reason => (reason = .NegativeQuantity ∧ quantity < 0) ∨
      (reason = .InvalidBasis ∧ 0 ≤ quantity ∧ payout ≤ 0)
  | .Refuted _ _ _ => False

/-- The extracted funded-order operator rejects negative quantity and nonpositive payout;
on its financial domain it retains the complementary contract's fixed cash entitlement. -/
theorem funded_binary_claim_spec (side : schema.Side) (quantity payout : num.Q)
    (hq : QWF quantity) (hp : QWF payout)
    (hcap : 2 * (qLimbs quantity + qLimbs payout) + 2 < Usize.max) :
    conservation.funded_binary_claim side quantity payout ⦃ result =>
      FundedBinaryClaimSpec side (absQ quantity) (absQ payout) result ⦄ := by
  unfold conservation.funded_binary_claim
  apply WP.spec_bind (q_is_negative_spec quantity hq)
  intro negative hn
  by_cases hnegative : negative = true
  · rw [ite_eq_left hnegative, spec_ok]
    exact Or.inl ⟨rfl, hn.mp hnegative⟩
  · rw [ite_eq_right hnegative]
    have hquantity : 0 ≤ absQ quantity :=
      le_of_not_gt (fun h => hnegative (hn.mpr h))
    apply WP.spec_bind (q_is_positive_spec payout hp)
    intro positive hpos
    by_cases hpositive : positive = true
    · rw [ite_eq_left hpositive]
      have hpayout : 0 < absQ payout := hpos.mp hpositive
      cases side with
      | Buy =>
        refine spec_mono (long_claim_spec quantity hq) ?_
        intro r h
        cases r with
        | Established _ => exact ⟨hquantity, hpayout, h.2⟩
        | Rejected _ => exact False.elim ((not_lt.mpr hquantity) h.2)
        | Refuted _ _ _ => exact False.elim h
      | Sell =>
        apply WP.spec_bind (q_neg_spec quantity hq)
        intro signed ⟨hs, hswf, _⟩
        apply WP.spec_bind (q_mul_spec quantity payout hq hp hcap)
        intro entitlement ⟨he, hewf, _⟩
        rw [spec_ok]
        exact ⟨hquantity, hpayout, hswf, hewf, hs, he⟩
    · rw [ite_eq_right hpositive, spec_ok]
      exact Or.inr ⟨rfl, hquantity,
        le_of_not_gt (fun h => hpositive (hpos.mpr h))⟩

/-- These are independently decoded native intent roles, not conclusions of a cash check.
YES acquisition/disposal reverses the cash direction; the complementary NO coordinate has
the same direction as cash. The indicator is exactly zero or one. -/
def BinaryClaimRoles (cashDirection positionDirection noContract : ℚ) : Prop :=
  (cashDirection = -1 ∨ cashDirection = 1) ∧
  (noContract = 0 ∨ noContract = 1) ∧
  positionDirection = if noContract = 0 then -cashDirection else cashDirection

private theorem native_compare_equal (a b : num.Q) (ha : QWF a) (hb : QWF b)
    (hcap : qLimbs a + qLimbs b < Usize.max) (heq : absQ a = absQ b) :
    num.Q.compare a b = ok .Equal := by
  apply eq_ok_of_spec_eq
  refine spec_mono (q_compare_spec a b ha hb hcap) ?_
  intro comparison hc
  cases comparison <;> simp_all [cmpRel]

/-- The source-role checks in the extracted function reduce to precisely its independently
defined funded claim followed by acquisition or disposal. No economic output is assumed. -/
private theorem binary_execution_claim_normal_form
    (quantity cashDirection positionDirection noContract payout : num.Q)
    (hc : QWF cashDirection) (hd : QWF positionDirection) (hn : QWF noContract)
    (hroles : BinaryClaimRoles (absQ cashDirection) (absQ positionDirection) (absQ noContract))
    (hcap : 2 * (qLimbs quantity + qLimbs cashDirection + qLimbs positionDirection +
      qLimbs noContract + qLimbs payout + 1) + 4 < Usize.max) :
    conservation.binary_execution_claim quantity cashDirection positionDirection noContract payout =
      (do
        let result ← conservation.funded_binary_claim
          (if absQ noContract = 0 then .Buy else .Sell) quantity payout
        match result with
        | .Established claim =>
          if absQ cashDirection < 0 then ok result else
            let signed ← num.Q.neg claim.quantity
            let entitlement ← num.Q.neg claim.cash_entitlement
            ok (.Established { quantity := signed, cash_entitlement := entitlement })
        | .Refuted _ _ _ => ok result
        | .Rejected _ => ok result) := by
  obtain ⟨one, hone, honev, honewf, honel⟩ := exists_ok_of_spec q_one_spec
  obtain ⟨cashAbs, hca, hcav, hcawf, hcal⟩ := exists_ok_of_spec (q_abs_spec cashDirection hc)
  obtain ⟨positionAbs, hda, hdav, hdawf, hdal⟩ := exists_ok_of_spec (q_abs_spec positionDirection hd)
  have hcashunit : |absQ cashDirection| = 1 := by
    rcases hroles.1 with h | h <;> simp [h]
  have hpositionunit : |absQ positionDirection| = 1 := by
    rcases hroles.1 with hcash | hcash <;> rcases hroles.2.1 with hno | hno <;>
      simp [hroles.2.2, hcash, hno]
  have hcc := native_compare_equal cashAbs one hcawf honewf (by omega)
    (by rw [hcav, honev, hcashunit])
  have hdc := native_compare_equal positionAbs one hdawf honewf (by omega)
    (by rw [hdav, honev, hpositionunit])
  obtain ⟨zero, hzero, hzerov⟩ := exists_ok_of_spec (q_is_zero_spec noContract hn)
  obtain ⟨negative, hnegative, hnegativev⟩ := exists_ok_of_spec (q_is_negative_spec cashDirection hc)
  by_cases hnzero : absQ noContract = 0
  · have hz : zero = true := hzerov.mpr hnzero
    obtain ⟨opposite, hopposite, hoppositev, hoppositewf, hoppositel⟩ :=
      exists_ok_of_spec (q_neg_spec cashDirection hc)
    have hdir : absQ positionDirection = absQ opposite := by
      rw [hroles.2.2, ite_eq_left hnzero, hoppositev]
    have hdircmp := native_compare_equal positionDirection opposite hd hoppositewf (by omega) hdir
    by_cases hcnegative : absQ cashDirection < 0
    · have hneg : negative = true := hnegativev.mpr hcnegative
      simp [conservation.binary_execution_claim, hone, hca, hcc, hda, hdc,
        hzero, hz, hopposite, hdircmp, hnegative, hneg, hnzero, hcnegative]
      congr 1
    · have hneg : negative = false := by
        cases negative <;> simp_all
        linarith
      simp [conservation.binary_execution_claim, hone, hca, hcc, hda, hdc,
        hzero, hz, hopposite, hdircmp, hnegative, hneg, hnzero, hcnegative]
      congr 1
  · have hnone : absQ noContract = 1 := hroles.2.1.resolve_left hnzero
    have hz : zero = false := by cases zero <;> simp_all
    have hnc := native_compare_equal noContract one hn honewf (by omega)
      (by rw [hnone, honev])
    have hdir : absQ positionDirection = absQ cashDirection := by
      rw [hroles.2.2, ite_eq_right hnzero]
    have hdircmp := native_compare_equal positionDirection cashDirection hd hc (by omega) hdir
    by_cases hcnegative : absQ cashDirection < 0
    · have hneg : negative = true := hnegativev.mpr hcnegative
      simp [conservation.binary_execution_claim, hone, hca, hcc, hda, hdc,
        hzero, hz, hnc, q_clone_eq, hdircmp, hnegative, hneg, hnzero, hcnegative]
      congr 1
    · have hneg : negative = false := by
        cases negative <;> simp_all
        linarith
      simp [conservation.binary_execution_claim, hone, hca, hcc, hda, hdc,
        hzero, hz, hnc, q_clone_eq, hdircmp, hnegative, hneg, hnzero, hcnegative]
      congr 1

def BinaryExecutionClaimSpec (quantity cashDirection positionDirection noContract payout : ℚ) :
    certificate.Verdict conservation.ClaimPosition → Prop
  | .Established claim => 0 ≤ quantity ∧ 0 < payout ∧
      NativeClaimRefines (quantity * positionDirection)
        (-quantity * cashDirection * noContract * payout) claim
  | .Rejected reason => (reason = .NegativeQuantity ∧ quantity < 0) ∨
      (reason = .InvalidBasis ∧ 0 ≤ quantity ∧ payout ≤ 0)
  | .Refuted _ _ _ => False

/-- For all four independent native intent combinations, the extracted operator produces the
signed YES quantity and fixed complementary entitlement. The theorem covers rejection of
negative native quantity and nonpositive payout as well as positive admission. -/
theorem binary_execution_claim_spec
    (quantity cashDirection positionDirection noContract payout : num.Q)
    (hq : QWF quantity) (hc : QWF cashDirection) (hd : QWF positionDirection)
    (hn : QWF noContract) (hp : QWF payout)
    (hroles : BinaryClaimRoles (absQ cashDirection) (absQ positionDirection) (absQ noContract))
    (hcap : 2 * (qLimbs quantity + qLimbs cashDirection + qLimbs positionDirection +
      qLimbs noContract + qLimbs payout + 1) + 4 < Usize.max) :
    conservation.binary_execution_claim quantity cashDirection positionDirection noContract payout
      ⦃ result => BinaryExecutionClaimSpec (absQ quantity) (absQ cashDirection)
        (absQ positionDirection) (absQ noContract) (absQ payout) result ⦄ := by
  rw [binary_execution_claim_normal_form quantity cashDirection positionDirection noContract payout
    hc hd hn hroles hcap]
  apply WP.spec_bind (funded_binary_claim_spec
    (if absQ noContract = 0 then .Buy else .Sell) quantity payout hq hp (by omega))
  intro result hresult
  cases result with
  | Rejected reason =>
    rw [spec_ok]
    exact hresult
  | Refuted kind loc violation => exact False.elim hresult
  | Established claim =>
    obtain ⟨hquantity, hpayout, hqwf, hewf, hquantityv, hentitlementv⟩ := hresult
    dsimp only
    by_cases hnegative : absQ cashDirection < 0
    · rw [ite_eq_left hnegative, spec_ok]
      refine ⟨hquantity, hpayout, hqwf, hewf, ?_, ?_⟩
      · rcases hroles.1 with hcash | hcash <;> rcases hroles.2.1 with hno | hno <;>
          simp_all [hroles.2.2] <;> linarith
      · rcases hroles.1 with hcash | hcash <;> rcases hroles.2.1 with hno | hno <;>
          simp_all [hroles.2.2]
        linarith
    · rw [ite_eq_right hnegative]
      apply WP.spec_bind (q_neg_spec claim.quantity hqwf)
      intro signed ⟨hs, hswf, _⟩
      apply WP.spec_bind (q_neg_spec claim.cash_entitlement hewf)
      intro entitlement ⟨he, hewf', _⟩
      rw [spec_ok]
      refine ⟨hquantity, hpayout, hswf, hewf', ?_, ?_⟩
      · rcases hroles.1 with hcash | hcash <;> rcases hroles.2.1 with hno | hno <;>
          simp_all [hroles.2.2]
      · rcases hroles.1 with hcash | hcash <;> rcases hroles.2.1 with hno | hno <;>
          simp_all [hroles.2.2]

/-- A value outside the original acquisition/disposal directions is rejected before any
principal, payout, or position arithmetic can confer an entitlement. -/
theorem binary_execution_claim_invalid_cash_direction
    (quantity cashDirection positionDirection noContract payout : num.Q)
    (hc : QWF cashDirection) (hbad : |absQ cashDirection| ≠ 1)
    (hcap : qLimbs cashDirection + 1 < Usize.max) :
    conservation.binary_execution_claim quantity cashDirection positionDirection noContract payout =
      ok (.Rejected .InvalidBasis) := by
  obtain ⟨one, hone, honev, honewf, honel⟩ := exists_ok_of_spec q_one_spec
  obtain ⟨cashAbs, hca, hcav, hcawf, hcal⟩ := exists_ok_of_spec (q_abs_spec cashDirection hc)
  obtain ⟨comparison, hcmp, hcmpv⟩ := exists_ok_of_spec
    (q_compare_spec cashAbs one hcawf honewf (by omega))
  cases comparison with
  | Less => simp [conservation.binary_execution_claim, hone, hca, hcmp]
  | Greater => simp [conservation.binary_execution_claim, hone, hca, hcmp]
  | Equal => exact False.elim (hbad (by simpa [cmpRel, hcav, honev] using hcmpv))

theorem binary_execution_claim_invalid_position_direction
    (quantity cashDirection positionDirection noContract payout : num.Q)
    (hc : QWF cashDirection) (hd : QWF positionDirection)
    (hcash : |absQ cashDirection| = 1) (hbad : |absQ positionDirection| ≠ 1)
    (hcap : qLimbs cashDirection + qLimbs positionDirection + 1 < Usize.max) :
    conservation.binary_execution_claim quantity cashDirection positionDirection noContract payout =
      ok (.Rejected .InvalidBasis) := by
  obtain ⟨one, hone, honev, honewf, honel⟩ := exists_ok_of_spec q_one_spec
  obtain ⟨cashAbs, hca, hcav, hcawf, hcal⟩ := exists_ok_of_spec (q_abs_spec cashDirection hc)
  have hcc := native_compare_equal cashAbs one hcawf honewf (by omega)
    (by rw [hcav, honev, hcash])
  obtain ⟨positionAbs, hpa, hpav, hpawf, hpal⟩ := exists_ok_of_spec (q_abs_spec positionDirection hd)
  obtain ⟨comparison, hcmp, hcmpv⟩ := exists_ok_of_spec
    (q_compare_spec positionAbs one hpawf honewf (by omega))
  cases comparison with
  | Less => simp [conservation.binary_execution_claim, hone, hca, hcc, hpa, hcmp]
  | Greater => simp [conservation.binary_execution_claim, hone, hca, hcc, hpa, hcmp]
  | Equal => exact False.elim (hbad (by simpa [cmpRel, hpav, honev] using hcmpv))

/-- Fractional and out-of-domain complement indicators cannot manufacture extra fixed cash. -/
theorem binary_execution_claim_invalid_complement
    (quantity cashDirection positionDirection noContract payout : num.Q)
    (hc : QWF cashDirection) (hd : QWF positionDirection) (hn : QWF noContract)
    (hcash : |absQ cashDirection| = 1) (hposition : |absQ positionDirection| = 1)
    (hbadzero : absQ noContract ≠ 0) (hbadone : absQ noContract ≠ 1)
    (hcap : qLimbs cashDirection + qLimbs positionDirection + qLimbs noContract + 1 < Usize.max) :
    conservation.binary_execution_claim quantity cashDirection positionDirection noContract payout =
      ok (.Rejected .InvalidBasis) := by
  obtain ⟨one, hone, honev, honewf, honel⟩ := exists_ok_of_spec q_one_spec
  obtain ⟨cashAbs, hca, hcav, hcawf, hcal⟩ := exists_ok_of_spec (q_abs_spec cashDirection hc)
  obtain ⟨positionAbs, hpa, hpav, hpawf, hpal⟩ := exists_ok_of_spec (q_abs_spec positionDirection hd)
  have hcc := native_compare_equal cashAbs one hcawf honewf (by omega)
    (by rw [hcav, honev, hcash])
  have hpc := native_compare_equal positionAbs one hpawf honewf (by omega)
    (by rw [hpav, honev, hposition])
  obtain ⟨zero, hzero, hzerov⟩ := exists_ok_of_spec (q_is_zero_spec noContract hn)
  have hz : zero = false := by cases zero <;> simp_all
  obtain ⟨comparison, hcmp, hcmpv⟩ := exists_ok_of_spec
    (q_compare_spec noContract one hn honewf (by omega))
  cases comparison with
  | Less => simp [conservation.binary_execution_claim, hone, hca, hcc, hpa, hpc, hzero, hz, hcmp]
  | Greater => simp [conservation.binary_execution_claim, hone, hca, hcc, hpa, hpc, hzero, hz, hcmp]
  | Equal => exact False.elim (hbadone (by simpa [cmpRel, honev] using hcmpv))

/-- Even individually valid sign and indicator fields must describe the same native right. -/
theorem binary_execution_claim_inconsistent_direction
    (quantity cashDirection positionDirection noContract payout : num.Q)
    (hc : QWF cashDirection) (hd : QWF positionDirection) (hn : QWF noContract)
    (hcash : |absQ cashDirection| = 1) (hposition : |absQ positionDirection| = 1)
    (hno : absQ noContract = 0 ∨ absQ noContract = 1)
    (hbad : absQ positionDirection ≠
      if absQ noContract = 0 then -absQ cashDirection else absQ cashDirection)
    (hcap : qLimbs cashDirection + qLimbs positionDirection + qLimbs noContract + 1 < Usize.max) :
    conservation.binary_execution_claim quantity cashDirection positionDirection noContract payout =
      ok (.Rejected .InvalidBasis) := by
  obtain ⟨one, hone, honev, honewf, honel⟩ := exists_ok_of_spec q_one_spec
  obtain ⟨cashAbs, hca, hcav, hcawf, hcal⟩ := exists_ok_of_spec (q_abs_spec cashDirection hc)
  obtain ⟨positionAbs, hpa, hpav, hpawf, hpal⟩ := exists_ok_of_spec (q_abs_spec positionDirection hd)
  have hcc := native_compare_equal cashAbs one hcawf honewf (by omega)
    (by rw [hcav, honev, hcash])
  have hpc := native_compare_equal positionAbs one hpawf honewf (by omega)
    (by rw [hpav, honev, hposition])
  obtain ⟨zero, hzero, hzerov⟩ := exists_ok_of_spec (q_is_zero_spec noContract hn)
  by_cases hnzero : absQ noContract = 0
  · have hz : zero = true := hzerov.mpr hnzero
    obtain ⟨opposite, hopposite, hoppositev, hoppositewf, hoppositel⟩ :=
      exists_ok_of_spec (q_neg_spec cashDirection hc)
    obtain ⟨comparison, hcmp, hcmpv⟩ := exists_ok_of_spec
      (q_compare_spec positionDirection opposite hd hoppositewf (by omega))
    cases comparison with
    | Less => simp [conservation.binary_execution_claim, hone, hca, hcc, hpa, hpc, hzero, hz, hopposite, hcmp]
    | Greater => simp [conservation.binary_execution_claim, hone, hca, hcc, hpa, hpc, hzero, hz, hopposite, hcmp]
    | Equal => exact False.elim (hbad (by simpa [cmpRel, hoppositev, hnzero] using hcmpv))
  · have hnone : absQ noContract = 1 := hno.resolve_left hnzero
    have hz : zero = false := by cases zero <;> simp_all
    have hnc := native_compare_equal noContract one hn honewf (by omega)
      (by rw [hnone, honev])
    obtain ⟨comparison, hcmp, hcmpv⟩ := exists_ok_of_spec
      (q_compare_spec positionDirection cashDirection hd hc (by omega))
    cases comparison with
    | Less => simp [conservation.binary_execution_claim, hone, hca, hcc, hpa, hpc, hzero, hz, hnc, q_clone_eq, hcmp]
    | Greater => simp [conservation.binary_execution_claim, hone, hca, hcc, hpa, hpc, hzero, hz, hnc, q_clone_eq, hcmp]
    | Equal => exact False.elim (hbad (by simpa [cmpRel, hnzero] using hcmpv))

theorem binary_execution_claim_invalid_roles
    (quantity cashDirection positionDirection noContract payout : num.Q)
    (hc : QWF cashDirection) (hd : QWF positionDirection) (hn : QWF noContract)
    (hbad : ¬ BinaryClaimRoles (absQ cashDirection) (absQ positionDirection) (absQ noContract))
    (hcap : qLimbs cashDirection + qLimbs positionDirection + qLimbs noContract + 1 < Usize.max) :
    conservation.binary_execution_claim quantity cashDirection positionDirection noContract payout =
      ok (.Rejected .InvalidBasis) := by
  by_cases hcash : |absQ cashDirection| = 1
  · by_cases hposition : |absQ positionDirection| = 1
    · by_cases hno : absQ noContract = 0 ∨ absQ noContract = 1
      · have hcashrole : absQ cashDirection = -1 ∨ absQ cashDirection = 1 := by
          by_cases hnegative : absQ cashDirection < 0
          · left
            rw [abs_of_neg hnegative] at hcash
            linarith
          · right
            simpa [abs_of_nonneg (le_of_not_gt hnegative)] using hcash
        have hdir : absQ positionDirection ≠
            if absQ noContract = 0 then -absQ cashDirection else absQ cashDirection :=
          fun h => hbad ⟨hcashrole, hno, h⟩
        exact binary_execution_claim_inconsistent_direction quantity cashDirection positionDirection
          noContract payout hc hd hn hcash hposition hno hdir hcap
      · exact binary_execution_claim_invalid_complement quantity cashDirection positionDirection
          noContract payout hc hd hn hcash hposition
          (fun h => hno (Or.inl h)) (fun h => hno (Or.inr h)) hcap
    · exact binary_execution_claim_invalid_position_direction quantity cashDirection positionDirection
        noContract payout hc hd hcash hposition (by omega)
  · exact binary_execution_claim_invalid_cash_direction quantity cashDirection positionDirection
      noContract payout hc hcash (by omega)

/-- Total extracted refinement: every ill-formed native role combination is rejected, and
every valid combination obeys the independently specified four-intent claim table. Only
representation validity and machine arithmetic capacity are premises. -/
theorem binary_execution_claim_total_spec
    (quantity cashDirection positionDirection noContract payout : num.Q)
    (hq : QWF quantity) (hc : QWF cashDirection) (hd : QWF positionDirection)
    (hn : QWF noContract) (hp : QWF payout)
    (hcap : 2 * (qLimbs quantity + qLimbs cashDirection + qLimbs positionDirection +
      qLimbs noContract + qLimbs payout + 1) + 4 < Usize.max) :
    conservation.binary_execution_claim quantity cashDirection positionDirection noContract payout
      ⦃ result =>
        (BinaryClaimRoles (absQ cashDirection) (absQ positionDirection) (absQ noContract) ∧
          BinaryExecutionClaimSpec (absQ quantity) (absQ cashDirection)
            (absQ positionDirection) (absQ noContract) (absQ payout) result) ∨
        (¬ BinaryClaimRoles (absQ cashDirection) (absQ positionDirection) (absQ noContract) ∧
          result = .Rejected .InvalidBasis) ⦄ := by
  by_cases hroles : BinaryClaimRoles (absQ cashDirection) (absQ positionDirection) (absQ noContract)
  · exact spec_mono (binary_execution_claim_spec quantity cashDirection positionDirection noContract
      payout hq hc hd hn hp hroles hcap) (fun _ hr => Or.inl ⟨hroles, hr⟩)
  · rw [binary_execution_claim_invalid_roles quantity cashDirection positionDirection noContract
      payout hc hd hn hroles (by omega), spec_ok]
    exact Or.inr ⟨hroles, rfl⟩

/-! End native binary execution claims. -/

end SemArb.Realization.Conservation
