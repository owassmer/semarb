import SemArb.Realization.Conservation
import SemArb.Realization.Funding
import SemArb.Realization.OrdinaryFee

/-!
# Source-bound fee posting refinement

Per-execution schedules compare every execution charge with its source-derived amount. An
order-level charge is constrained at its stated assessment scope; its allocation among execution
postings is not invented by the checker.
-/

set_option autoImplicit false

namespace SemArb.Realization.FeePosting

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.Conservation
open SemArb.Realization.Funding

/-- A resource bound on an independently specified rational number, rather than on a result
the checker is assumed to have returned. Numerator and denominator are in lowest terms. -/
def FeeNumberFits (value : ℚ) (limbs : Nat) : Prop :=
  value.num.natAbs < limbBase ^ limbs ∧ value.den < limbBase ^ limbs

theorem qLimbs_le_of_feeNumberFits (q : num.Q) (B : Nat)
    (hwf : QWF q) (hfits : FeeNumberFits (absQ q) B) : qLimbs q ≤ B := by
  cases q with
  | Zero => simp [qLimbs]
  | Of sign size =>
    have hdenpos : (0 : ℤ) < (absPosMag size.denom : ℤ) := by
      exact_mod_cast hwf.2.1.2
    have hcoprime : Nat.Coprime (absPosMag size.numer : ℤ).natAbs
        (absPosMag size.denom : ℤ).natAbs := by simpa using hwf.2.2
    have hnum : (absPosQ size).num = (absPosMag size.numer : ℤ) := by
      simpa [absPosQ] using Rat.num_div_eq_of_coprime hdenpos hcoprime
    have hden : (absPosQ size).den = absPosMag size.denom := by
      have hd := Rat.den_div_eq_of_coprime hdenpos hcoprime
      simp only [Int.cast_natCast] at hd
      exact_mod_cast hd
    have hnfit : absMag size.numer.mag < limbBase ^ B := by
      cases sign <;> simpa [FeeNumberFits, absQ, absSignQ, hnum, absPosMag] using hfits.1
    have hdfit : absMag size.denom.mag < limbBase ^ B := by
      cases sign <;> simpa [FeeNumberFits, absQ, absSignQ, hden, absPosMag] using hfits.2
    have hbase : 1 < limbBase := by unfold limbBase; norm_num
    have hnlt : limbCount size.numer.mag - 1 < B :=
      (Nat.pow_lt_pow_iff_right hbase).mp
        (lt_of_le_of_lt (absMag_ge_pow_pred_limbCount size.numer.mag hwf.1.1 hwf.1.2) hnfit)
    have hdlt : limbCount size.denom.mag - 1 < B :=
      (Nat.pow_lt_pow_iff_right hbase).mp
        (lt_of_le_of_lt (absMag_ge_pow_pred_limbCount size.denom.mag hwf.2.1.1 hwf.2.1.2) hdfit)
    simp only [qLimbs, posQLimbs]
    omega

/-- Equality of every individual charge before the exclusive execution index. -/
def FeesAgreeThrough (expected charged : List num.Q) (cut : Nat) : Prop :=
  ∀ (i : Nat) (he : i < expected.length) (hc : i < charged.length), i < cut →
    absQ (expected[i]'he) = absQ (charged[i]'hc)

private theorem feesAgreeThrough_succ (expected charged : List num.Q) (i : Nat)
    (he : i < expected.length) (hc : i < charged.length)
    (hprior : FeesAgreeThrough expected charged i)
    (heq : absQ (expected[i]'he) = absQ (charged[i]'hc)) :
    FeesAgreeThrough expected charged (i + 1) := by
  intro j hje hjc hj
  by_cases hji : j < i
  · exact hprior j hje hjc hji
  · have hji : j = i := by omega
    subst j
    exact heq

/-- The first incorrect execution charge has a strictly positive exact absolute residual. -/
def FeeResidual (expected charged : List num.Q) : certificate.Verdict num.Q → Prop
  | .Refuted kind _ violation => kind = .CashResidual ∧ QWF violation ∧
      ∃ (i : Nat) (he : i < expected.length) (hc : i < charged.length),
        FeesAgreeThrough expected charged i ∧
        absQ violation = |absQ (expected[i]'he) - absQ (charged[i]'hc)| ∧
        0 < absQ violation
  | .Established _ | .Rejected _ => False

/-- The extracted comparison loop checks individual execution charges before any total can
be returned. Representation bounds cannot stand in for a fee-equality premise. -/
theorem check_expected_fees_loop_spec (expected charged : Slice num.Q) (B : Nat)
    (hshape : expected.val.length = charged.val.length)
    (hewf : ∀ q ∈ expected.val, QWF q ∧ qLimbs q ≤ B)
    (hcwf : ∀ q ∈ charged.val, QWF q ∧ qLimbs q ≤ B)
    (hlen : charged.val.length < Usize.max)
    (hcap : 4 * B + 4 < Usize.max)
    (i : Std.Usize) (valid : Bool) (result : certificate.Verdict num.Q)
    (hstate : i.val ≤ charged.val.length ∧
      if valid then FeesAgreeThrough expected.val charged.val i.val
      else FeeResidual expected.val charged.val result) :
    fee_posting.check_expected_fees_loop expected charged i valid result ⦃ out =>
      if out.1 then FeesAgreeThrough expected.val charged.val charged.val.length
      else FeeResidual expected.val charged.val out.2 ⦄ := by
  unfold fee_posting.check_expected_fees_loop
  apply loop.spec_decr_nat
    (measure := fun st : Std.Usize × Bool × certificate.Verdict num.Q =>
      charged.val.length - st.1.val)
    (inv := fun st : Std.Usize × Bool × certificate.Verdict num.Q =>
      st.1.val ≤ charged.val.length ∧
        if st.2.1 then FeesAgreeThrough expected.val charged.val st.1.val
        else FeeResidual expected.val charged.val st.2.2)
  · rintro ⟨index, active, verdict⟩ ⟨hile, hprior⟩
    dsimp only at *
    unfold fee_posting.check_expected_fees_loop.body
    by_cases hi : index < Slice.len charged
    · rw [ite_eq_left hi]
      by_cases ha : active = true
      · rw [ite_eq_left ha]
        have hic : index.val < charged.val.length := by simpa [Slice.len] using hi
        have hie : index.val < expected.val.length := by omega
        rw [eq_ok_of_spec_eq
          (Slice.index_usize_spec expected index (by simpa [Slice.length] using hie)),
          eq_ok_of_spec_eq
            (Slice.index_usize_spec charged index (by simpa [Slice.length] using hic))]
        simp only [ok_bind]
        have he := hewf _ (List.getElem_mem hie)
        have hc := hcwf _ (List.getElem_mem hic)
        have hprefix : FeesAgreeThrough expected.val charged.val index.val := by
          simpa [ha] using hprior
        apply WP.spec_bind (compare_amounts_spec .Cash (expected.val[index.val]'hie)
          (charged.val[index.val]'hic) he.1 hc.1 (by omega))
        intro compared hcompared
        cases compared with
        | Established checked =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hnextv : next.val = index.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          simpa [ha, hnextv] using
            feesAgreeThrough_succ expected.val charged.val index.val hie hic hprefix hcompared.2.2
        | Refuted kind loc violation =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hnextv : next.val = index.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          exact ⟨hcompared.1, hcompared.2.1, index.val, hie, hic, hprefix,
            hcompared.2.2.1, hcompared.2.2.2⟩
        | Rejected reason => exact False.elim hcompared
      · rw [ite_eq_right ha, spec_ok]
        simpa [ha] using hprior
    · rw [ite_eq_right hi, spec_ok]
      have hieq : index.val = charged.val.length := by
        have : ¬ index.val < charged.val.length := by simpa [Slice.len] using hi
        omega
      simpa [hieq] using hprior
  · exact hstate

/-- Rounding written on rational values; positivity of the source quantum is established by
its representation proof. This is definitionally the published `Rounding.apply` formula. -/
def roundFee (mode : SemArb.World.Rounding) (quantum amount : ℚ) : ℚ :=
  quantum * (mode.steps (amount / quantum) : ℚ)

/-- The trade charge and balance-alignment addition are source properties of this fill;
carry and rebate allocation are applied only after these components have been determined. -/
def accumulatorComponents (rate : ℚ) (mode : SemArb.World.Rounding)
    (tradeQuantum balancePrecision fullPayout quantity yesPrice outlayPrice : ℚ) : ℚ × ℚ :=
  let tradeFee := roundFee mode tradeQuantum (quadRaw rate quantity yesPrice fullPayout)
  let grossOutlay := quantity * outlayPrice + tradeFee
  (tradeFee, roundFee .up balancePrecision grossOutlay - grossOutlay)

/-- One published balance-precision accumulator step. Trade terms belong to this execution;
the accumulated rounding balance belongs to the order. -/
def accumulatorStep (rate : ℚ) (mode : SemArb.World.Rounding)
    (tradeQuantum balancePrecision fullPayout accumulated quantity yesPrice outlayPrice : ℚ) : ℚ × ℚ :=
  let tradeFee := roundFee mode tradeQuantum (quadRaw rate quantity yesPrice fullPayout)
  let grossOutlay := quantity * outlayPrice + tradeFee
  let alignedOutlay := roundFee .up balancePrecision grossOutlay
  let roundingFee := alignedOutlay - grossOutlay
  let nextAccumulated := accumulated + roundingFee
  let grossFee := tradeFee + roundingFee
  let rebate := min (roundFee .down balancePrecision nextAccumulated)
    (roundFee .down balancePrecision grossFee)
  (nextAccumulated - rebate, grossFee - rebate)

def AccumulatorFillWF (term : fees.AccumulatorFillTerm) : Prop :=
  QWF term.rate ∧ PosQWF term.trade_quantum ∧ FillTermWF term.fill

def AccumulatorFillBounds (term : fees.AccumulatorFillTerm) (B : Nat) : Prop :=
  qLimbs term.rate ≤ B ∧ posQLimbs term.trade_quantum ≤ B ∧
    qLimbs term.fill.qty ≤ B ∧ qLimbs term.fill.yes_price ≤ B ∧
    qLimbs term.fill.outlay_price ≤ B

def AccumulatorTermDomain (term : fees.AccumulatorFillTerm) (fullPayout : ℚ) : Prop :=
  0 ≤ absQ term.rate ∧ absQ term.rate ≤ 1 ∧ 0 ≤ absQ term.fill.qty ∧
    0 ≤ absQ term.fill.yes_price ∧ absQ term.fill.yes_price ≤ fullPayout ∧
    0 ≤ absQ term.fill.outlay_price

/-- The native order of execution and independently declared trade terms determine each charge.
There is one balance carried across the entire sequence, including liquidity-role changes. -/
def accumulatorTrace (balancePrecision fullPayout : ℚ)
    (fills : List fees.AccumulatorFillTerm) : ℚ × List ℚ :=
  fills.foldl (fun state term =>
    let step := accumulatorStep (absQ term.rate) (absRounding term.trade_rounding)
      (absPosQ term.trade_quantum) balancePrecision fullPayout state.1
      (absQ term.fill.qty) (absQ term.fill.yes_price) (absQ term.fill.outlay_price)
    (step.1, state.2 ++ [step.2])) (0, [])

def AccumulatorDomain (fullPayout : ℚ) (fills : List fees.AccumulatorFillTerm) : Prop :=
  0 < fullPayout ∧ ∀ term ∈ fills, AccumulatorTermDomain term fullPayout

/-- Capacity of the independently specified rational trace, with no assumed evaluator result. -/
def AccumulatorTraceFits (balancePrecision fullPayout : ℚ)
    (fills : List fees.AccumulatorFillTerm) (B : Nat) : Prop :=
  ∀ i, i ≤ fills.length →
    let state := accumulatorTrace balancePrecision fullPayout (fills.take i)
    FeeNumberFits state.1 B ∧ ∀ fee ∈ state.2, FeeNumberFits fee B

/-- Actual source components, with separate output storage bounds for composition. -/
theorem accumulator_fill_components_spec (term : fees.AccumulatorFillTerm)
    (balancePrecision : num.PosQ) (fullPayout : num.Q) (B : Nat)
    (htwf : AccumulatorFillWF term) (hbwf : PosQWF balancePrecision)
    (hfwf : QWF fullPayout) (htb : AccumulatorFillBounds term B)
    (hbb : posQLimbs balancePrecision ≤ B) (hfb : qLimbs fullPayout ≤ B)
    (hcap : 128 * B + 256 < Usize.max) :
    fees.accumulator_fill_components term balancePrecision fullPayout ⦃ output =>
      match output with
      | .None => ¬ (0 < absQ fullPayout ∧ AccumulatorTermDomain term (absQ fullPayout))
      | .Some result => (0 < absQ fullPayout ∧ AccumulatorTermDomain term (absQ fullPayout)) ∧
          QWF result.1 ∧ QWF result.2 ∧ qLimbs result.1 ≤ 8 * B + 3 ∧
          qLimbs result.2 ≤ 22 * B + 11 ∧
          (absQ result.1, absQ result.2) = accumulatorComponents (absQ term.rate)
            (absRounding term.trade_rounding) (absPosQ term.trade_quantum)
            (absPosQ balancePrecision) (absQ fullPayout)
            (absQ term.fill.qty) (absQ term.fill.yes_price) (absQ term.fill.outlay_price) ⦄ := by
  obtain ⟨hrwf, htqw, hfillwf⟩ := htwf
  obtain ⟨hrb, htqb, hqtyb, hyesb, houtlayb⟩ := htb
  unfold fees.accumulator_fill_components
  apply WP.spec_bind (q_is_negative_spec term.fill.outlay_price hfillwf.2.2)
  intro outlayNegative houtlayNegative
  by_cases hon : outlayNegative = true
  · rw [ite_eq_left hon, spec_ok]
    intro hvalid
    exact (not_lt_of_ge hvalid.2.2.2.2.2.2) (houtlayNegative.mp hon)
  · rw [ite_eq_right hon]
    have houtlaynonnegative : 0 ≤ absQ term.fill.outlay_price :=
      le_of_not_gt (fun h => hon (houtlayNegative.mpr h))
    apply WP.spec_bind (fees_raw_quadratic_fee_spec term.rate term.fill.qty term.fill.yes_price
      fullPayout hrwf hfillwf.1 hfillwf.2.1 hfwf (by omega))
    intro rawResult hrawResult
    cases rawResult with
    | None =>
      rw [spec_ok]
      rintro ⟨hfp, hr, hr1, hqty, hyes, hyesmax, _⟩
      exact hrawResult ⟨hr, hr1, hqty, hyes, hyesmax, hfp⟩
    | Some raw =>
      obtain ⟨hr, hr1, hqty, hyes, hyesmax, hfp, hrawwf, hrawb, hrawv⟩ := hrawResult
      apply WP.spec_bind (rounding_apply_spec term.trade_rounding term.trade_quantum raw htqw hrawwf (by omega))
      intro tradeFee ⟨htradev, htradewf, htradeb⟩
      apply WP.spec_bind (q_mul_spec term.fill.qty term.fill.outlay_price hfillwf.1 hfillwf.2.2 (by omega))
      intro principal ⟨hprincipalv, hprincipalwf, hprincipalb⟩
      apply WP.spec_bind (q_add_spec principal tradeFee hprincipalwf htradewf (by omega))
      intro grossOutlay ⟨hgrossOutlayv, hgrossOutlaywf, hgrossOutlayb⟩
      apply WP.spec_bind (rounding_apply_spec .Up balancePrecision grossOutlay hbwf hgrossOutlaywf (by omega))
      intro alignedOutlay ⟨halignedv, halignedwf, halignedb⟩
      apply WP.spec_bind (q_sub_spec alignedOutlay grossOutlay halignedwf hgrossOutlaywf (by omega))
      intro roundingFee ⟨hroundv, hroundwf, hroundb⟩
      rw [spec_ok]
      refine ⟨⟨hfp, hr, hr1, hqty, hyes, hyesmax, houtlaynonnegative⟩,
        htradewf, hroundwf, by dsimp only; omega, by dsimp only; omega, ?_⟩
      simp only [accumulatorComponents, roundFee, hroundv, halignedv, hgrossOutlayv,
        hprincipalv, htradev, hrawv, absRounding, SemArb.World.Rounding.apply, absQuantum]

/-- Exact refinement of the one Rust accumulator step used by every uniform or mixed-role order. -/
theorem accumulator_fill_step_spec (term : fees.AccumulatorFillTerm)
    (balancePrecision : num.PosQ) (fullPayout accumulated : num.Q) (B : Nat)
    (htwf : AccumulatorFillWF term) (hbwf : PosQWF balancePrecision)
    (hfwf : QWF fullPayout) (hawf : QWF accumulated)
    (htb : AccumulatorFillBounds term B) (hbb : posQLimbs balancePrecision ≤ B)
    (hfb : qLimbs fullPayout ≤ B) (hab : qLimbs accumulated ≤ B)
    (hcap : 128 * B + 256 < Usize.max) :
    fees.accumulator_fill_step term balancePrecision fullPayout accumulated ⦃ output =>
      match output with
      | .None => ¬ (0 < absQ fullPayout ∧ AccumulatorTermDomain term (absQ fullPayout))
      | .Some result => (0 < absQ fullPayout ∧ AccumulatorTermDomain term (absQ fullPayout)) ∧
          QWF result.1 ∧ QWF result.2 ∧
          (absQ result.1, absQ result.2) = accumulatorStep (absQ term.rate)
            (absRounding term.trade_rounding) (absPosQ term.trade_quantum)
            (absPosQ balancePrecision) (absQ fullPayout) (absQ accumulated)
            (absQ term.fill.qty) (absQ term.fill.yes_price) (absQ term.fill.outlay_price) ⦄ := by
  unfold fees.accumulator_fill_step
  apply WP.spec_bind (accumulator_fill_components_spec term balancePrecision fullPayout B
    htwf hbwf hfwf htb hbb hfb hcap)
  intro components hcomponents
  cases components with
  | None => simpa using hcomponents
  | Some components =>
    rcases components with ⟨tradeFee, roundingFee⟩
    obtain ⟨hdomain, htradewf, hroundwf, htradeb, hroundb, hvalues⟩ := hcomponents
    dsimp only at htradewf hroundwf htradeb hroundb hvalues
    have htradev := congrArg Prod.fst hvalues
    have hroundv := congrArg Prod.snd hvalues
    apply WP.spec_bind (q_add_spec accumulated roundingFee hawf hroundwf (by omega))
    intro nextAccumulated ⟨hnextAccumulatedv, hnextAccumulatedwf, hnextAccumulatedb⟩
    apply WP.spec_bind (q_add_spec tradeFee roundingFee htradewf hroundwf (by omega))
    intro grossFee ⟨hgrossFeev, hgrossFeewf, hgrossFeeb⟩
    apply WP.spec_bind (rounding_apply_spec .Down balancePrecision nextAccumulated hbwf hnextAccumulatedwf (by omega))
    intro availableRebate ⟨havailablev, havailablewf, havailableb⟩
    apply WP.spec_bind (rounding_apply_spec .Down balancePrecision grossFee hbwf hgrossFeewf (by omega))
    intro maximumRebate ⟨hmaximumv, hmaximumwf, hmaximumb⟩
    apply WP.spec_bind (q_min_spec availableRebate maximumRebate havailablewf hmaximumwf (by omega))
    intro rebate ⟨hrebatev, hrebatewf, hrebateb⟩
    apply WP.spec_bind (q_sub_spec nextAccumulated rebate hnextAccumulatedwf hrebatewf (by omega))
    intro remaining ⟨hremainingv, hremainingwf, _⟩
    apply WP.spec_bind (q_sub_spec grossFee rebate hgrossFeewf hrebatewf (by omega))
    intro fee ⟨hfeev, hfeewf, _⟩
    rw [spec_ok]
    refine ⟨hdomain, hremainingwf, hfeewf, ?_⟩
    simp only [accumulatorComponents] at htradev hroundv
    simp only [accumulatorStep, roundFee, hremainingv, hfeev, hrebatev, havailablev,
      hmaximumv, hnextAccumulatedv, hgrossFeev, htradev, hroundv,
      absRounding, SemArb.World.Rounding.apply, absQuantum]

/-- The extracted evaluator derives the entire ordered charge vector from source terms and
actual execution values. It rejects a domain violation, including a nonpositive full payout. -/
theorem eval_accumulator_fill_fees_spec (fills : Slice fees.AccumulatorFillTerm)
    (balancePrecision : num.PosQ) (fullPayout : num.Q) (B : Nat)
    (hbwf : PosQWF balancePrecision) (hfwf : QWF fullPayout)
    (hfillswf : ∀ term ∈ fills.val, AccumulatorFillWF term)
    (hbb : posQLimbs balancePrecision ≤ B) (hfb : qLimbs fullPayout ≤ B)
    (hfillbounds : ∀ term ∈ fills.val, AccumulatorFillBounds term B)
    (hlen : fills.val.length < Usize.max) (hcap : 128 * B + 256 < Usize.max)
    (htracefits : AccumulatorTraceFits (absPosQ balancePrecision)
      (absQ fullPayout) fills.val B) :
    fees.eval_accumulator_fill_fees fills balancePrecision fullPayout ⦃ output =>
      match output with
      | .None => ¬ AccumulatorDomain (absQ fullPayout) fills.val
      | .Some out => AccumulatorDomain (absQ fullPayout) fills.val ∧
          out.val.length = fills.val.length ∧
          out.val.map absQ = (accumulatorTrace (absPosQ balancePrecision)
            (absQ fullPayout) fills.val).2 ∧
          ∀ q ∈ out.val, QWF q ∧ qLimbs q ≤ B ⦄ := by
  let trace := accumulatorTrace (absPosQ balancePrecision) (absQ fullPayout)
  unfold fees.eval_accumulator_fill_fees
  apply WP.spec_bind (q_is_positive_spec fullPayout hfwf)
  intro positive hpositive
  by_cases hp : positive = true
  · rw [ite_eq_left hp]
    have hfp : 0 < absQ fullPayout := hpositive.mp hp
    apply WP.spec_bind q_zero_spec
    intro zero ⟨hzero, hzerowf, hzerolimbs⟩
    unfold fees.eval_accumulator_fill_fees_loop
    apply loop.spec_decr_nat
      (measure := fun st : alloc.vec.Vec num.Q × num.Q × Std.Usize =>
        fills.val.length - st.2.2.val)
      (inv := fun st : alloc.vec.Vec num.Q × num.Q × Std.Usize =>
        st.2.2.val ≤ fills.val.length ∧ st.1.val.length = st.2.2.val ∧
        QWF st.2.1 ∧ qLimbs st.2.1 ≤ B ∧
        absQ st.2.1 = (trace (fills.val.take st.2.2.val)).1 ∧
        st.1.val.map absQ = (trace (fills.val.take st.2.2.val)).2 ∧
        (∀ q ∈ st.1.val, QWF q ∧ qLimbs q ≤ B) ∧
        ∀ term ∈ fills.val.take st.2.2.val, AccumulatorTermDomain term (absQ fullPayout))
    · rintro ⟨out, accumulated, index⟩
        ⟨hile, houtlen, hawf, hab, hav, houtv, houtwf, hprior⟩
      dsimp only at *
      unfold fees.eval_accumulator_fill_fees_loop.body
      by_cases hi : index < Slice.len fills
      · rw [ite_eq_left hi]
        have hit : index.val < fills.val.length := by simpa [Slice.len] using hi
        rw [eq_ok_of_spec_eq
          (Slice.index_usize_spec fills index (by simpa [Slice.length] using hit))]
        simp only [ok_bind]
        let term := fills.val[index.val]'hit
        apply WP.spec_bind (accumulator_fill_step_spec term balancePrecision fullPayout accumulated B
          (hfillswf term (List.getElem_mem hit)) hbwf hfwf hawf
          (hfillbounds term (List.getElem_mem hit)) hbb hfb hab hcap)
        intro result hresult
        cases result with
        | None =>
          rw [spec_ok]
          intro hvalid
          exact hresult ⟨hvalid.1, hvalid.2 term (List.getElem_mem hit)⟩
        | Some stepResult =>
          rcases stepResult with ⟨remaining, fee⟩
          obtain ⟨htermDomain, hremainingwf, hfeewf, hstepResult⟩ := hresult
          apply WP.spec_bind (alloc.vec.Vec.push_spec out fee (by omega))
          intro nextOut hnextOut
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
          intro nextIndex hnextIndex
          have hnextIndexv : nextIndex.val = index.val + 1 := by simpa using hnextIndex
          let step := accumulatorStep (absQ term.rate) (absRounding term.trade_rounding)
            (absPosQ term.trade_quantum) (absPosQ balancePrecision) (absQ fullPayout)
            (trace (fills.val.take index.val)).1
            (absQ term.fill.qty) (absQ term.fill.yes_price) (absQ term.fill.outlay_price)
          have hstep : trace (fills.val.take (index.val + 1)) =
              (step.1, (trace (fills.val.take index.val)).2 ++ [step.2]) := by
            conv_lhs =>
              rw [List.take_succ_eq_append_getElem hit]
              unfold trace accumulatorTrace
              rw [List.foldl_append]
            rfl
          have hremaining : absQ remaining = step.1 := by
            simpa only [step, hav] using congrArg Prod.fst hstepResult
          have hfee : absQ fee = step.2 := by
            simpa only [step, hav] using congrArg Prod.snd hstepResult
          have hfits := htracefits (index.val + 1) (by omega)
          change FeeNumberFits (trace (fills.val.take (index.val + 1))).1 B ∧
            (∀ f ∈ (trace (fills.val.take (index.val + 1))).2, FeeNumberFits f B) at hfits
          rw [hstep] at hfits
          have hremainingb := qLimbs_le_of_feeNumberFits remaining B hremainingwf
            (by simpa [hremaining] using hfits.1)
          have hfeeb := qLimbs_le_of_feeNumberFits fee B hfeewf
            (by rw [hfee]; exact hfits.2 _ (List.mem_append_right _ (by simp)))
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, by rw [hnextOut]; simp [houtlen, hnextIndexv],
            hremainingwf, hremainingb, ?_, ?_, ?_, ?_⟩, by omega⟩
          · rw [hnextIndexv, hstep]; exact hremaining
          · rw [hnextOut, List.map_append, List.map_singleton, houtv,
              hnextIndexv, hstep, hfee]
          · intro q hq
            rw [hnextOut] at hq
            rcases List.mem_append.mp hq with hprevious | hlast
            · exact houtwf q hprevious
            · have : q = fee := List.mem_singleton.mp hlast
              subst q
              exact ⟨hfeewf, hfeeb⟩
          · rw [hnextIndexv, List.take_succ_eq_append_getElem hit]
            intro t ht
            rcases List.mem_append.mp ht with hprevious | hlast
            · exact hprior t hprevious
            · have : t = term := List.mem_singleton.mp hlast
              subst t
              exact htermDomain.2
      · rw [ite_eq_right hi, spec_ok]
        have hieq : index.val = fills.val.length := by
          have : ¬ index.val < fills.val.length := by simpa [Slice.len] using hi
          omega
        exact ⟨⟨hfp, by simpa [hieq] using hprior⟩,
          by omega, by simpa [hieq] using houtv, houtwf⟩
    · exact ⟨by simp, by simp [alloc.vec.Vec.new], hzerowf, by simp [hzerolimbs],
        by simp [trace, accumulatorTrace, hzero],
        by simp [trace, accumulatorTrace, alloc.vec.Vec.new],
        by simp [alloc.vec.Vec.new], by simp⟩
  · rw [ite_eq_right hp, spec_ok]
    intro hvalid
    exact hp (hpositive.mpr hvalid.1)

/-- Exact first matching price-level lookup; an absent match is not a fabricated zero level. -/
theorem find_price_accum_exact (levels : Slice fees.PriceLevelAccum) (price : num.Q)
    (B : Nat) (hpwf : QWF price) (hpb : qLimbs price ≤ B)
    (hlevels : ∀ level ∈ levels.val, QWF level.price ∧ qLimbs level.price ≤ B)
    (hlen : levels.val.length < Usize.max) (hcap : 4 * B + 4 < Usize.max) :
    fees.find_price_accum levels price ⦃ result =>
      (match result with | .None => none | .Some i => some i.val) =
        levels.val.findIdx? (fun level => decide (absQ level.price = absQ price)) ⦄ := by
  unfold fees.find_price_accum fees.find_price_accum_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => levels.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ levels.val.length ∧
      ∀ (j : Nat) (hj : j < levels.val.length), j < i.val →
        absQ (levels.val[j]'hj).price ≠ absQ price)
  · intro i ⟨hile, hprior⟩
    unfold fees.find_price_accum_loop.body
    by_cases hi : i < Slice.len levels
    · rw [ite_eq_left hi]
      have hit : i.val < levels.val.length := by simpa [Slice.len] using hi
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec levels i (by simpa [Slice.length] using hit))]
      simp only [ok_bind]
      have hlevel := hlevels _ (List.getElem_mem hit)
      apply WP.spec_bind (q_sub_spec (levels.val[i.val]'hit).price price hlevel.1 hpwf (by omega))
      intro difference ⟨hdifference, hdifferencewf, _⟩
      apply WP.spec_bind (q_is_zero_spec difference hdifferencewf)
      intro matched hmatches
      by_cases hm : matched = true
      · rw [ite_eq_left hm, spec_ok]
        dsimp only
        symm
        apply List.findIdx?_eq_some_iff_getElem.mpr
        refine ⟨hit, ?_, ?_⟩
        · simp only [decide_eq_true_eq]
          exact sub_eq_zero.mp (hdifference.symm.trans (hmatches.mp hm))
        · intro j hj
          simpa only [decide_eq_true_eq] using hprior j (by omega) hj
      · rw [ite_eq_right hm]
        have hne : absQ (levels.val[i.val]'hit).price ≠ absQ price := by
          intro heq
          apply hm
          apply hmatches.mpr
          rw [hdifference, heq, sub_self]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hnextv : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj hjnext
        by_cases hji : j < i.val
        · exact hprior j hj hji
        · have hji : j = i.val := by omega
          subst j
          exact hne
    · rw [ite_eq_right hi, spec_ok]
      dsimp only
      have hieq : i.val = levels.val.length := by
        have : ¬ i.val < levels.val.length := by simpa [Slice.len] using hi
        omega
      symm
      apply List.findIdx?_eq_none_iff.mpr
      intro level hlevel
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hlevel
      subst level
      simpa using hprior j hj (by omega)
  · simp

structure FeePriceLevel where
  price : ℚ
  cumulativeRaw : ℚ
  previousRounded : ℚ

def absFeePriceLevel (level : fees.PriceLevelAccum) : FeePriceLevel :=
  ⟨absQ level.price, absQ level.cum_raw, absQ level.prev_rounded⟩

/-- The source's per-price accumulation rule updates precisely the first matching native price. -/
def priceLevelStep (mode : SemArb.World.Rounding) (quantum : SemArb.World.Quantum)
    (levels : List FeePriceLevel) (price raw : ℚ) : ℚ × List FeePriceLevel :=
  let index := levels.findIdx (fun level => decide (level.price = price))
  if hit : index < levels.length then
    let prior := levels[index]'hit
    let nextRaw := prior.cumulativeRaw + raw
    let rounded := mode.apply quantum nextRaw
    (rounded - prior.previousRounded, levels.set index ⟨prior.price, nextRaw, rounded⟩)
  else
    let rounded := mode.apply quantum raw
    (rounded, levels ++ [⟨price, raw, rounded⟩])

private theorem fee_vec_index_mut_eq {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i =
      ok (v.val[i.val]'hi, v.set i) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  obtain ⟨⟨value, back⟩, hresult, hvalue, hback⟩ :=
    exists_ok_of_spec (alloc.vec.Vec.index_mut_usize_spec v i hi)
  rw [hresult, hvalue, hback]

/-- The extracted mutable price-level update realizes its exact mathematical update. -/
theorem step_price_accum_exact (levels : alloc.vec.Vec fees.PriceLevelAccum)
    (price raw : num.Q) (mode : amount.Rounding) (quantum : num.PosQ) (B : Nat)
    (hpwf : QWF price) (hrwf : QWF raw) (hqw : PosQWF quantum)
    (hpb : qLimbs price ≤ B) (hrb : qLimbs raw ≤ B) (hqb : posQLimbs quantum ≤ B)
    (hlevels : ∀ level ∈ levels.val,
      (QWF level.price ∧ qLimbs level.price ≤ B) ∧
      (QWF level.cum_raw ∧ qLimbs level.cum_raw ≤ B) ∧
      (QWF level.prev_rounded ∧ qLimbs level.prev_rounded ≤ B))
    (hlen : levels.val.length < Usize.max) (hcap : 12 * B + 32 < Usize.max) :
    fees.step_price_accum levels price raw mode quantum ⦃ output =>
      QWF output.1 ∧ qLimbs output.1 ≤ 5 * B + 4 ∧
      (absQ output.1, output.2.val.map absFeePriceLevel) =
        priceLevelStep (absRounding mode) (absQuantum quantum hqw)
          (levels.val.map absFeePriceLevel) (absQ price) (absQ raw) ∧
      output.2.val.length ≤ levels.val.length + 1 ∧
      ∀ level ∈ output.2.val,
        QWF level.price ∧ QWF level.cum_raw ∧ QWF level.prev_rounded ⦄ := by
  unfold fees.step_price_accum
  apply WP.spec_bind (find_price_accum_exact (alloc.vec.Vec.deref levels) price B hpwf hpb
    (fun level hlevel => (hlevels level (by simpa [alloc.vec.Vec.deref] using hlevel)).1)
    (by simpa [alloc.vec.Vec.deref] using hlen) (by omega))
  intro found hfound
  simp only [alloc.vec.Vec.deref, Slice.from_val] at hfound
  have hmapindex : (levels.val.map absFeePriceLevel).findIdx
      (fun level => decide (level.price = absQ price)) =
      levels.val.findIdx (fun level => decide (absQ level.price = absQ price)) := by
    simp only [List.findIdx_map, Function.comp_def, absFeePriceLevel]
    rfl
  cases found with
  | None =>
    change none = levels.val.findIdx? (fun level => decide (absQ level.price = absQ price)) at hfound
    have hindex := List.findIdx?_eq_none_iff_findIdx_eq.mp hfound.symm
    apply WP.spec_bind (rounding_apply_spec mode quantum raw hqw hrwf (by omega))
    intro rounded ⟨hrounded, hroundedwf, hroundedb⟩
    rw [q_clone_eq, q_clone_eq]
    simp only [ok_bind]
    apply WP.spec_bind (alloc.vec.Vec.push_spec levels
      { price := price, cum_raw := raw, prev_rounded := rounded } hlen)
    intro nextLevels hnextLevels
    rw [spec_ok]
    dsimp only
    refine ⟨hroundedwf, by omega, ?_, by rw [hnextLevels]; simp, ?_⟩
    · unfold priceLevelStep
      rw [hmapindex, hindex]
      simp only [List.length_map, lt_self_iff_false, ↓reduceDIte]
      rw [hnextLevels, List.map_append, List.map_singleton, hrounded]
      simp only [absFeePriceLevel, hrounded]
    · intro level hlevel
      rw [hnextLevels] at hlevel
      rcases List.mem_append.mp hlevel with hprevious | hlast
      · have h := hlevels level hprevious
        exact ⟨h.1.1, h.2.1.1, h.2.2.1⟩
      · have : level = { price := price, cum_raw := raw, prev_rounded := rounded } :=
          List.mem_singleton.mp hlast
        subst level
        exact ⟨hpwf, hrwf, hroundedwf⟩
  | Some index =>
    dsimp only
    change some index.val = levels.val.findIdx?
      (fun level => decide (absQ level.price = absQ price)) at hfound
    obtain ⟨hit, hindex⟩ := List.findIdx?_eq_some_iff_findIdx_eq.mp hfound.symm
    rw [alloc.vec.Vec.index_slice_index,
      eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec levels index hit)]
    simp only [ok_bind]
    let prior := levels.val[index.val]'hit
    have hprior := hlevels prior (List.getElem_mem hit)
    apply WP.spec_bind (q_add_spec prior.cum_raw raw hprior.2.1.1 hrwf (by omega))
    intro nextRaw ⟨hnextRaw, hnextRawwf, hnextRawb⟩
    apply WP.spec_bind (rounding_apply_spec mode quantum nextRaw hqw hnextRawwf (by omega))
    intro rounded ⟨hrounded, hroundedwf, hroundedb⟩
    apply WP.spec_bind (q_sub_spec rounded prior.prev_rounded hroundedwf hprior.2.2.1 (by omega))
    intro delta ⟨hdelta, hdeltawf, hdeltab⟩
    rw [fee_vec_index_mut_eq levels index hit]
    simp only [ok_bind]
    let updatedRaw := levels.set index { prior with cum_raw := nextRaw }
    have hupdated : index.val < updatedRaw.val.length := by simpa [updatedRaw] using hit
    change (do
      let (level, back) ← alloc.vec.Vec.index_mut
        (core.slice.index.SliceIndexUsizeSlice fees.PriceLevelAccum) updatedRaw index
      let nextLevels := back { level with prev_rounded := rounded }
      ok (delta, nextLevels)) ⦃ _ ⦄
    rw [fee_vec_index_mut_eq updatedRaw index hupdated]
    simp only [ok_bind]
    let nextLevels := updatedRaw.set index
      { (updatedRaw.val[index.val]'hupdated) with prev_rounded := rounded }
    change ok (delta, nextLevels) ⦃ _ ⦄
    rw [spec_ok]
    dsimp only
    have hnextMap : nextLevels.val.map absFeePriceLevel =
        (levels.val.map absFeePriceLevel).set index.val
          ⟨absQ prior.price, absQ nextRaw, absQ rounded⟩ := by
      simp only [nextLevels, updatedRaw, alloc.vec.Vec.set_val_eq, List.getElem_set_self,
        List.set_set, List.map_set, absFeePriceLevel]
    refine ⟨hdeltawf, by omega, ?_, by simp [nextLevels, updatedRaw], ?_⟩
    · unfold priceLevelStep
      rw [hmapindex, hindex]
      rw [dite_eq_left (by simpa using hit)]
      simp only [List.getElem_map, hnextMap, hdelta, hrounded, hnextRaw,
        absFeePriceLevel, prior]
    · intro level hlevel
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hlevel
      have hjold : j < levels.val.length := by simpa [nextLevels, updatedRaw] using hj
      by_cases hji : j = index.val
      · have hvalue : level = { prior with cum_raw := nextRaw, prev_rounded := rounded } := by
          rw [← heq]
          simp only [nextLevels, updatedRaw, alloc.vec.Vec.set_val_eq, hji,
            List.getElem_set_self]
        rw [hvalue]
        exact ⟨hprior.1.1, hnextRawwf, hroundedwf⟩
      · have hvalue : level = levels.val[j]'hjold := by
          rw [← heq]
          simp only [nextLevels, updatedRaw, alloc.vec.Vec.set_val_eq]
          rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        rw [hvalue]
        have h := hlevels _ (List.getElem_mem hjold)
        exact ⟨h.1.1, h.2.1.1, h.2.2.1⟩

private theorem and_not_negative_iff (valid negative : Bool) (P : Prop) (x : ℚ)
    (hv : valid = true ↔ P) (hn : negative = true ↔ x < 0) :
    (valid && decide (¬ negative = true)) = true ↔ P ∧ 0 ≤ x := by
  cases valid <;> cases negative <;> simp_all [not_lt]

/-- The flat-order scan retains every quantity and records every sign violation. -/
theorem flat_quantity_scan_spec (fills : Slice fees.FillTerm) (valid : Bool) (P : Prop)
    (hvalid : valid = true ↔ P) (hwf : ∀ fill ∈ fills.val, QWF fill.qty)
    (hlen : fills.val.length < Usize.max) :
    fee_posting.check_flat_order_fee_loop0 fills (alloc.vec.Vec.new num.Q) valid 0#usize
      ⦃ output => output.1.val = fills.val.map fees.FillTerm.qty ∧
        (output.2 = true ↔ P ∧ ∀ fill ∈ fills.val, 0 ≤ absQ fill.qty) ⦄ := by
  unfold fee_posting.check_flat_order_fee_loop0
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec num.Q × Bool × Std.Usize =>
      fills.val.length - st.2.2.val)
    (inv := fun st : alloc.vec.Vec num.Q × Bool × Std.Usize =>
      st.2.2.val ≤ fills.val.length ∧
      st.1.val = (fills.val.take st.2.2.val).map fees.FillTerm.qty ∧
      (st.2.1 = true ↔ P ∧ ∀ fill ∈ fills.val.take st.2.2.val, 0 ≤ absQ fill.qty))
  · rintro ⟨quantities, active, index⟩ ⟨hile, hquantities, hactive⟩
    dsimp only at *
    unfold fee_posting.check_flat_order_fee_loop0.body
    by_cases hi : index < Slice.len fills
    · rw [ite_eq_left hi]
      have hit : index.val < fills.val.length := by simpa [Slice.len] using hi
      rw [eq_ok_of_spec_eq
        (Slice.index_usize_spec fills index (by simpa [Slice.length] using hit))]
      simp only [ok_bind]
      apply WP.spec_bind (q_is_negative_spec (fills.val[index.val]'hit).qty
        (hwf _ (List.getElem_mem hit)))
      intro negative hnegative
      rw [q_clone_eq]
      simp only [ok_bind]
      apply WP.spec_bind (alloc.vec.Vec.push_spec quantities (fills.val[index.val]'hit).qty
        (by rw [hquantities]; simp; omega))
      intro nextQuantities hnextQuantities
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro nextIndex hnextIndex
      have hnextIndexv : nextIndex.val = index.val + 1 := by simpa using hnextIndex
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [hnextQuantities, hquantities, hnextIndexv,
          List.take_succ_eq_append_getElem hit, List.map_append, List.map_singleton]
      · rw [and_not_negative_iff active negative _ _ hactive hnegative,
          hnextIndexv, List.take_succ_eq_append_getElem hit]
        simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, and_assoc]
    · rw [ite_eq_right hi, spec_ok]
      dsimp only
      have hieq : index.val = fills.val.length := by
        have : ¬ index.val < fills.val.length := by simpa [Slice.len] using hi
        omega
      exact ⟨by simpa [hieq] using hquantities, by simpa [hieq] using hactive⟩
  · simp [alloc.vec.Vec.new, hvalid]

/-- The second flat-order scan validates all postings, independently of their number. -/
theorem flat_charge_scan_spec (charged : Slice num.Q) (valid : Bool) (P : Prop)
    (hvalid : valid = true ↔ P) (hwf : ∀ q ∈ charged.val, QWF q)
    (hlen : charged.val.length < Usize.max) :
    fee_posting.check_flat_order_fee_loop1 charged valid 0#usize ⦃ accepted =>
      accepted = true ↔ P ∧ ∀ q ∈ charged.val, 0 ≤ absQ q ⦄ := by
  unfold fee_posting.check_flat_order_fee_loop1
  apply loop.spec_decr_nat
    (measure := fun st : Bool × Std.Usize => charged.val.length - st.2.val)
    (inv := fun st : Bool × Std.Usize => st.2.val ≤ charged.val.length ∧
      (st.1 = true ↔ P ∧ ∀ q ∈ charged.val.take st.2.val, 0 ≤ absQ q))
  · rintro ⟨active, index⟩ ⟨hile, hactive⟩
    dsimp only at *
    unfold fee_posting.check_flat_order_fee_loop1.body
    by_cases hi : index < Slice.len charged
    · rw [ite_eq_left hi]
      have hit : index.val < charged.val.length := by simpa [Slice.len] using hi
      rw [eq_ok_of_spec_eq
        (Slice.index_usize_spec charged index (by simpa [Slice.length] using hit))]
      simp only [ok_bind]
      apply WP.spec_bind (q_is_negative_spec (charged.val[index.val]'hit)
        (hwf _ (List.getElem_mem hit)))
      intro negative hnegative
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro nextIndex hnextIndex
      have hnextIndexv : nextIndex.val = index.val + 1 := by simpa using hnextIndex
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [and_not_negative_iff active negative _ _ hactive hnegative,
        hnextIndexv, List.take_succ_eq_append_getElem hit]
      simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, and_assoc]
    · rw [ite_eq_right hi, spec_ok]
      dsimp only
      have hieq : index.val = charged.val.length := by
        have : ¬ index.val < charged.val.length := by simpa [Slice.len] using hi
        omega
      simpa [hieq] using hactive
  · simp [hvalid]

def FlatFeeDomain (fee : ℚ) (fills : List fees.FillTerm) (charged : List num.Q) : Prop :=
  0 ≤ fee ∧ (∀ fill ∈ fills, 0 ≤ absQ fill.qty) ∧ ∀ q ∈ charged, 0 ≤ absQ q

/-- A published flat charge applies once if the order executes a positive total quantity. -/
def flatOrderFee (fee : ℚ) (fills : List fees.FillTerm) : ℚ :=
  if 0 < (fills.map (fun fill => absQ fill.qty)).sum then fee else 0

def FlatFeeSpec (fee : ℚ) (fills : List fees.FillTerm) (charged : List num.Q) :
    certificate.Verdict num.Q → Prop
  | .Established checked => FlatFeeDomain fee fills charged ∧ QWF checked ∧
      absQ checked = flatOrderFee fee fills ∧
      flatOrderFee fee fills = (charged.map absQ).sum
  | .Refuted kind _ violation => FlatFeeDomain fee fills charged ∧
      kind = .CashResidual ∧ QWF violation ∧
      absQ violation = |flatOrderFee fee fills - (charged.map absQ).sum| ∧
      0 < absQ violation
  | .Rejected reason => reason = .InvalidFeeSchedule ∧ ¬ FlatFeeDomain fee fills charged

/-- Actual flat-order checking: no per-execution allocation or equal vector length is assumed.
The sum returned on acceptance is exactly the single published order charge and posted cash. -/
theorem check_flat_order_fee_spec (fee : num.Q) (fills : Slice fees.FillTerm)
    (charged : Slice num.Q) (B : Nat) (hfee : QWF fee)
    (hwf : ∀ fill ∈ fills.val, QWF fill.qty)
    (hcwf : ∀ q ∈ charged.val, QWF q)
    (hlen : fills.val.length < Usize.max)
    (hquantities : ∀ fill ∈ fills.val, qLimbs fill.qty ≤ B)
    (hquantitycap : 2 * ((fills.val.length + 1) * (B + 1)) + 4 < Usize.max)
    (hcresources : SumResources charged B)
    (hcap : 2 * (qLimbs fee + charged.val.length * (B + 1)) + 4 < Usize.max) :
    fee_posting.check_flat_order_fee fee fills charged ⦃ result =>
      FlatFeeSpec (absQ fee) fills.val charged.val result ⦄ := by
  unfold fee_posting.check_flat_order_fee
  apply WP.spec_bind (q_is_negative_spec fee hfee)
  intro negative hnegative
  have hnonnegative : (!negative) = true ↔ 0 ≤ absQ fee := by
    have h := and_not_negative_iff true negative True (absQ fee) (by simp) hnegative
    simpa using h
  apply WP.spec_bind (flat_quantity_scan_spec fills (!negative) (0 ≤ absQ fee)
    hnonnegative hwf hlen)
  rintro ⟨quantities, valid⟩ ⟨hquantityvalues, hvalid⟩
  apply WP.spec_bind (flat_charge_scan_spec charged valid _ hvalid hcwf hcresources.1)
  intro accepted haccepted
  have hdomain : accepted = true ↔ FlatFeeDomain (absQ fee) fills.val charged.val := by
    simpa [FlatFeeDomain, and_assoc] using haccepted
  by_cases ha : accepted = true
  · rw [ite_eq_left ha]
    have hadmissible := hdomain.mp ha
    have hquantitieswf : ∀ q ∈ (alloc.vec.Vec.deref quantities).val, QWF q := by
      intro q hq
      simp only [alloc.vec.Vec.deref, Slice.from_val] at hq
      rw [hquantityvalues] at hq
      obtain ⟨fill, hfill, rfl⟩ := List.mem_map.mp hq
      exact hwf fill hfill
    have hresources : SumResources (alloc.vec.Vec.deref quantities) B := by
      simp only [SumResources, alloc.vec.Vec.deref, Slice.from_val, hquantityvalues, List.length_map]
      refine ⟨hlen, ?_, hquantitycap⟩
      intro q hq
      obtain ⟨fill, hfill, rfl⟩ := List.mem_map.mp hq
      exact hquantities fill hfill
    apply WP.spec_bind (sum_postings_spec (alloc.vec.Vec.deref quantities) B
      hquantitieswf hresources)
    intro quantity ⟨hquantitywf, hquantity, _⟩
    have hquantityv : absQ quantity = (fills.val.map (fun fill => absQ fill.qty)).sum := by
      simpa [alloc.vec.Vec.deref, hquantityvalues, List.map_map, Function.comp_def] using hquantity
    apply WP.spec_bind (q_is_positive_spec quantity hquantitywf)
    intro positive hpositive
    have hexpected : (if positive = true then num.Q.Insts.CoreCloneClone.clone fee else num.Q.zero)
        ⦃ expected => QWF expected ∧ qLimbs expected ≤ qLimbs fee ∧
          absQ expected = flatOrderFee (absQ fee) fills.val ⦄ := by
      by_cases hp : positive = true
      · rw [ite_eq_left hp, q_clone_eq, spec_ok]
        refine ⟨hfee, le_rfl, ?_⟩
        rw [flatOrderFee, ite_eq_left (by simpa [hquantityv] using hpositive.mp hp)]
      · rw [ite_eq_right hp]
        refine spec_mono q_zero_spec ?_
        intro zero ⟨hzero, hzerowf, hzerob⟩
        refine ⟨hzerowf, by simp [hzerob], ?_⟩
        rw [flatOrderFee, ite_eq_right (fun h => hp (hpositive.mpr (by simpa [hquantityv] using h)))]
        exact hzero
    apply WP.spec_bind hexpected
    intro expected ⟨hexpectedwf, hexpectedb, hexpectedv⟩
    apply WP.spec_bind (sum_postings_spec charged B hcwf hcresources)
    intro total ⟨htotalwf, htotal, htotalb⟩
    refine spec_mono (compare_amounts_spec .Cash expected total hexpectedwf htotalwf (by omega)) ?_
    intro result hresult
    cases result with
    | Established checked =>
      exact ⟨hadmissible, hresult.1, hresult.2.1.trans hexpectedv,
        by simpa [hexpectedv, htotal] using hresult.2.2⟩
    | Refuted kind loc violation =>
      exact ⟨hadmissible, hresult.1, hresult.2.1,
        by simpa [hexpectedv, htotal] using hresult.2.2.1, hresult.2.2.2⟩
    | Rejected reason => exact False.elim hresult
  · rw [ite_eq_right ha, spec_ok]
    exact ⟨rfl, fun h => ha (hdomain.mpr h)⟩

structure CumulativeFeeState where
  raw : ℚ
  collected : ℚ
  levels : List FeePriceLevel
  charges : List ℚ

/-- Cumulative cap and optional price-level accumulation are distinct operations: the price
level supplies a candidate charge; the order's remaining cumulative cap limits that charge. -/
def cumulativeStep (rate : ℚ) (mode : SemArb.World.Rounding)
    (quantum : SemArb.World.Quantum) (perPrice : Bool) (fullPayout : ℚ)
    (state : CumulativeFeeState) (fill : fees.FillTerm) : CumulativeFeeState :=
  let raw := quadRaw rate (absQ fill.qty) (absQ fill.yes_price) fullPayout
  let nextRaw := state.raw + raw
  let candidate := if perPrice then
      priceLevelStep mode quantum state.levels (absQ fill.yes_price) raw
    else (mode.apply quantum raw, state.levels)
  let posted := min candidate.1 (max 0 (mode.apply quantum nextRaw - state.collected))
  ⟨nextRaw, state.collected + posted, candidate.2, state.charges ++ [posted]⟩

def cumulativeTrace (rate : ℚ) (mode : SemArb.World.Rounding)
    (quantum : SemArb.World.Quantum) (perPrice : Bool) (fullPayout : ℚ)
    (fills : List fees.FillTerm) : CumulativeFeeState :=
  fills.foldl (cumulativeStep rate mode quantum perPrice fullPayout) ⟨0, 0, [], []⟩

def CumulativeDomain (rate fullPayout : ℚ) (fills : List fees.FillTerm) : Prop :=
  0 ≤ rate ∧ rate ≤ 1 ∧ 0 < fullPayout ∧
    ∀ fill ∈ fills, 0 ≤ absQ fill.qty ∧ 0 ≤ absQ fill.yes_price ∧
      absQ fill.yes_price ≤ fullPayout

def CumulativeTraceFits (rate : ℚ) (mode : SemArb.World.Rounding)
    (quantum : SemArb.World.Quantum) (perPrice : Bool) (fullPayout : ℚ)
    (fills : List fees.FillTerm) (B : Nat) : Prop :=
  ∀ i, i ≤ fills.length →
    let state := cumulativeTrace rate mode quantum perPrice fullPayout (fills.take i)
    FeeNumberFits state.raw B ∧ FeeNumberFits state.collected B ∧
      (∀ fee ∈ state.charges, FeeNumberFits fee B) ∧
      ∀ level ∈ state.levels, FeeNumberFits level.price B ∧
        FeeNumberFits level.cumulativeRaw B ∧ FeeNumberFits level.previousRounded B

/-- Exact ordered charges for cumulative capping without price-level accumulation. -/
theorem eval_cumulative_capped_fees_exact (rate : num.Q) (mode : amount.Rounding)
    (quantum : num.PosQ) (fills : Slice fees.FillTerm) (fullPayout : num.Q)
    (B : Nat) (hrwf : QWF rate) (hqw : PosQWF quantum) (hfwf : QWF fullPayout)
    (hfillswf : ∀ fill ∈ fills.val, FillTermWF fill)
    (hrb : qLimbs rate ≤ B) (hqb : posQLimbs quantum ≤ B) (hfb : qLimbs fullPayout ≤ B)
    (hfillbounds : ∀ fill ∈ fills.val, qLimbs fill.qty ≤ B ∧ qLimbs fill.yes_price ≤ B)
    (hlen : fills.val.length < Usize.max) (hcap : 128 * B + 256 < Usize.max)
    (hr0 : 0 ≤ absQ rate) (hr1 : absQ rate ≤ 1) (hfp : 0 < absQ fullPayout)
    (htracefits : CumulativeTraceFits (absQ rate) (absRounding mode)
      (absQuantum quantum hqw) false (absQ fullPayout) fills.val B) :
    fees.eval_cumulative_capped_fees rate mode quantum fills fullPayout ⦃ output =>
      match output with
      | .None => ¬ CumulativeDomain (absQ rate) (absQ fullPayout) fills.val
      | .Some out => CumulativeDomain (absQ rate) (absQ fullPayout) fills.val ∧
          out.val.length = fills.val.length ∧
          out.val.map absQ = (cumulativeTrace (absQ rate) (absRounding mode)
            (absQuantum quantum hqw) false (absQ fullPayout) fills.val).charges ∧
          ∀ q ∈ out.val, QWF q ∧ qLimbs q ≤ B ⦄ := by
  let trace := cumulativeTrace (absQ rate) (absRounding mode)
    (absQuantum quantum hqw) false (absQ fullPayout)
  unfold fees.eval_cumulative_capped_fees
  apply WP.spec_bind q_zero_spec
  intro zero ⟨hzero, hzerowf, hzerob⟩
  unfold fees.eval_cumulative_capped_fees_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec num.Q × num.Q × num.Q × Std.Usize =>
      fills.val.length - st.2.2.2.val)
    (inv := fun st : alloc.vec.Vec num.Q × num.Q × num.Q × Std.Usize =>
      st.2.2.2.val ≤ fills.val.length ∧ st.1.val.length = st.2.2.2.val ∧
      QWF st.2.1 ∧ qLimbs st.2.1 ≤ B ∧ QWF st.2.2.1 ∧ qLimbs st.2.2.1 ≤ B ∧
      absQ st.2.1 = (trace (fills.val.take st.2.2.2.val)).raw ∧
      absQ st.2.2.1 = (trace (fills.val.take st.2.2.2.val)).collected ∧
      st.1.val.map absQ = (trace (fills.val.take st.2.2.2.val)).charges ∧
      (∀ q ∈ st.1.val, QWF q ∧ qLimbs q ≤ B) ∧
      ∀ fill ∈ fills.val.take st.2.2.2.val,
        0 ≤ absQ fill.qty ∧ 0 ≤ absQ fill.yes_price ∧ absQ fill.yes_price ≤ absQ fullPayout)
  · rintro ⟨out, cumRaw, collected, index⟩
      ⟨hile, houtlen, hcw, hcb, hkw, hkb, hcv, hkv, hov, how, hprior⟩
    dsimp only at *
    unfold fees.eval_cumulative_capped_fees_loop.body
    by_cases hi : index < Slice.len fills
    · rw [ite_eq_left hi]
      have hit : index.val < fills.val.length := by simpa [Slice.len] using hi
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec fills index (by simpa [Slice.length] using hit))]
      simp only [ok_bind]
      let fill := fills.val[index.val]'hit
      have hfw := hfillswf fill (List.getElem_mem hit)
      have hfbounds := hfillbounds fill (List.getElem_mem hit)
      apply WP.spec_bind (fees_raw_quadratic_fee_spec rate fill.qty fill.yes_price
        fullPayout hrwf hfw.1 hfw.2.1 hfwf (by omega))
      intro rawResult hrawResult
      cases rawResult with
      | None =>
        rw [spec_ok]
        intro hvalid
        have hf := hvalid.2.2.2 fill (List.getElem_mem hit)
        exact hrawResult ⟨hvalid.1, hvalid.2.1, hf.1, hf.2.1, hf.2.2, hvalid.2.2.1⟩
      | Some raw =>
        obtain ⟨_, _, hqty, hyes, hyesmax, _, hrawwf, hrawb, hrawv⟩ := hrawResult
        apply WP.spec_bind (q_add_spec cumRaw raw hcw hrawwf (by omega))
        intro nextRaw ⟨hnextRawv, hnextRawwf, hnextRawb⟩
        apply WP.spec_bind (rounding_apply_spec mode quantum raw hqw hrawwf (by omega))
        intro perFill ⟨hperFillv, hperFillwf, hperFillb⟩
        apply WP.spec_bind (rounding_apply_spec mode quantum nextRaw hqw hnextRawwf (by omega))
        intro capTotal ⟨hcapTotalv, hcapTotalwf, hcapTotalb⟩
        apply WP.spec_bind (q_sub_spec capTotal collected hcapTotalwf hkw (by omega))
        intro difference ⟨hdifferencev, hdifferencewf, hdifferenceb⟩
        apply WP.spec_bind (q_max_spec zero difference hzerowf hdifferencewf (by omega))
        intro room ⟨hroomv, hroomwf, hroomb⟩
        apply WP.spec_bind (q_min_spec perFill room hperFillwf hroomwf (by omega))
        intro posted ⟨hpostedv, hpostedwf, hpostedb⟩
        apply WP.spec_bind (q_add_spec collected posted hkw hpostedwf (by omega))
        intro nextCollected ⟨hnextCollectedv, hnextCollectedwf, _⟩
        apply WP.spec_bind (alloc.vec.Vec.push_spec out posted (by omega))
        intro nextOut hnextOut
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro nextIndex hnextIndex
        have hnextIndexv : nextIndex.val = index.val + 1 := by simpa using hnextIndex
        let step := cumulativeStep (absQ rate) (absRounding mode) (absQuantum quantum hqw)
          false (absQ fullPayout) (trace (fills.val.take index.val)) fill
        have hstep : trace (fills.val.take (index.val + 1)) = step := by
          conv_lhs =>
            rw [List.take_succ_eq_append_getElem hit]
            unfold trace cumulativeTrace
            rw [List.foldl_append]
          rfl
        have hnextRaw : absQ nextRaw = step.raw := by
          simp only [step, cumulativeStep, hnextRawv, hcv, hrawv]
        have hposted : absQ posted =
            min ((absRounding mode).apply (absQuantum quantum hqw)
              (quadRaw (absQ rate) (absQ fill.qty) (absQ fill.yes_price) (absQ fullPayout)))
              (max 0 ((absRounding mode).apply (absQuantum quantum hqw) step.raw -
                (trace (fills.val.take index.val)).collected)) := by
          simp only [hpostedv, hperFillv, hrawv, hroomv, hzero, hdifferencev,
            hcapTotalv, hnextRaw, hkv]
        have hnextCollected : absQ nextCollected = step.collected := by
          simp only [hnextCollectedv, hkv, hposted, step, cumulativeStep,
            Bool.false_eq_true, ↓reduceIte]
        have hcharges : step.charges = (trace (fills.val.take index.val)).charges ++ [absQ posted] := by
          simp only [hposted, step, cumulativeStep, Bool.false_eq_true, ↓reduceIte]
        have hfits := htracefits (index.val + 1) (by omega)
        change FeeNumberFits (trace (fills.val.take (index.val + 1))).raw B ∧
          FeeNumberFits (trace (fills.val.take (index.val + 1))).collected B ∧
          (∀ q ∈ (trace (fills.val.take (index.val + 1))).charges, FeeNumberFits q B) ∧
          (∀ level ∈ (trace (fills.val.take (index.val + 1))).levels,
            FeeNumberFits level.price B ∧ FeeNumberFits level.cumulativeRaw B ∧
              FeeNumberFits level.previousRounded B) at hfits
        rw [hstep] at hfits
        have hnextRawBound := qLimbs_le_of_feeNumberFits nextRaw B hnextRawwf
          (by simpa [hnextRaw] using hfits.1)
        have hnextCollectedBound := qLimbs_le_of_feeNumberFits nextCollected B hnextCollectedwf
          (by simpa [hnextCollected] using hfits.2.1)
        have hpostedBound := qLimbs_le_of_feeNumberFits posted B hpostedwf
          (hfits.2.2.1 _ (by rw [hcharges]; simp))
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, by rw [hnextOut]; simp [houtlen, hnextIndexv],
          hnextRawwf, hnextRawBound, hnextCollectedwf, hnextCollectedBound, ?_, ?_, ?_, ?_, ?_⟩,
          by omega⟩
        · rw [hnextIndexv, hstep]; exact hnextRaw
        · rw [hnextIndexv, hstep]; exact hnextCollected
        · rw [hnextOut, List.map_append, List.map_singleton, hov, hnextIndexv, hstep, hcharges]
        · intro q hq
          rw [hnextOut] at hq
          rcases List.mem_append.mp hq with hprevious | hlast
          · exact how q hprevious
          · have : q = posted := List.mem_singleton.mp hlast
            subst q
            exact ⟨hpostedwf, hpostedBound⟩
        · rw [hnextIndexv, List.take_succ_eq_append_getElem hit]
          intro f hf
          rcases List.mem_append.mp hf with hprevious | hlast
          · exact hprior f hprevious
          · have : f = fill := List.mem_singleton.mp hlast
            subst f
            exact ⟨hqty, hyes, hyesmax⟩
    · rw [ite_eq_right hi, spec_ok]
      have hieq : index.val = fills.val.length := by
        have : ¬ index.val < fills.val.length := by simpa [Slice.len] using hi
        omega
      exact ⟨⟨hr0, hr1, hfp, by simpa [hieq] using hprior⟩,
        by omega, by simpa [hieq] using hov, how⟩
  · refine ⟨by simp, by simp [alloc.vec.Vec.new], hzerowf, by simp [hzerob],
      hzerowf, by simp [hzerob], ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [trace, cumulativeTrace, hzero, alloc.vec.Vec.new]

/-- Exact ordered charges for price-level accumulation under the shared order cap. -/
theorem eval_cumulative_per_price_fees_exact (rate : num.Q) (mode : amount.Rounding)
    (quantum : num.PosQ) (fills : Slice fees.FillTerm) (fullPayout : num.Q)
    (B : Nat) (hrwf : QWF rate) (hqw : PosQWF quantum) (hfwf : QWF fullPayout)
    (hfillswf : ∀ fill ∈ fills.val, FillTermWF fill)
    (hrb : qLimbs rate ≤ B) (hqb : posQLimbs quantum ≤ B) (hfb : qLimbs fullPayout ≤ B)
    (hfillbounds : ∀ fill ∈ fills.val, qLimbs fill.qty ≤ B ∧ qLimbs fill.yes_price ≤ B)
    (hlen : fills.val.length < Usize.max) (hcap : 128 * B + 256 < Usize.max)
    (hr0 : 0 ≤ absQ rate) (hr1 : absQ rate ≤ 1) (hfp : 0 < absQ fullPayout)
    (htracefits : CumulativeTraceFits (absQ rate) (absRounding mode)
      (absQuantum quantum hqw) true (absQ fullPayout) fills.val B) :
    fees.eval_cumulative_per_price_fees rate mode quantum fills fullPayout ⦃ output =>
      match output with
      | .None => ¬ CumulativeDomain (absQ rate) (absQ fullPayout) fills.val
      | .Some out => CumulativeDomain (absQ rate) (absQ fullPayout) fills.val ∧
          out.val.length = fills.val.length ∧
          out.val.map absQ = (cumulativeTrace (absQ rate) (absRounding mode)
            (absQuantum quantum hqw) true (absQ fullPayout) fills.val).charges ∧
          ∀ q ∈ out.val, QWF q ∧ qLimbs q ≤ B ⦄ := by
  let trace := cumulativeTrace (absQ rate) (absRounding mode)
    (absQuantum quantum hqw) true (absQ fullPayout)
  unfold fees.eval_cumulative_per_price_fees
  apply WP.spec_bind q_zero_spec
  intro zero ⟨hzero, hzerowf, hzerob⟩
  unfold fees.eval_cumulative_per_price_fees_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec num.Q × alloc.vec.Vec fees.PriceLevelAccum × num.Q × num.Q × Std.Usize =>
      fills.val.length - st.2.2.2.2.val)
    (inv := fun st : alloc.vec.Vec num.Q × alloc.vec.Vec fees.PriceLevelAccum × num.Q × num.Q × Std.Usize =>
      st.2.2.2.2.val ≤ fills.val.length ∧ st.1.val.length = st.2.2.2.2.val ∧
      QWF st.2.2.1 ∧ qLimbs st.2.2.1 ≤ B ∧ QWF st.2.2.2.1 ∧ qLimbs st.2.2.2.1 ≤ B ∧
      absQ st.2.2.1 = (trace (fills.val.take st.2.2.2.2.val)).raw ∧
      absQ st.2.2.2.1 = (trace (fills.val.take st.2.2.2.2.val)).collected ∧
      st.1.val.map absQ = (trace (fills.val.take st.2.2.2.2.val)).charges ∧
      (∀ q ∈ st.1.val, QWF q ∧ qLimbs q ≤ B) ∧
      st.2.1.val.length ≤ st.2.2.2.2.val ∧
      st.2.1.val.map absFeePriceLevel = (trace (fills.val.take st.2.2.2.2.val)).levels ∧
      (∀ level ∈ st.2.1.val,
        (QWF level.price ∧ qLimbs level.price ≤ B) ∧
        (QWF level.cum_raw ∧ qLimbs level.cum_raw ≤ B) ∧
        (QWF level.prev_rounded ∧ qLimbs level.prev_rounded ≤ B)) ∧
      ∀ fill ∈ fills.val.take st.2.2.2.2.val,
        0 ≤ absQ fill.qty ∧ 0 ≤ absQ fill.yes_price ∧ absQ fill.yes_price ≤ absQ fullPayout)
  · rintro ⟨out, levels, cumRaw, collected, index⟩
      ⟨hile, houtlen, hcw, hcb, hkw, hkb, hcv, hkv, hov, how, hlevelslen, hlevelsv, hlevelswf, hprior⟩
    dsimp only at *
    unfold fees.eval_cumulative_per_price_fees_loop.body
    by_cases hi : index < Slice.len fills
    · rw [ite_eq_left hi]
      have hit : index.val < fills.val.length := by simpa [Slice.len] using hi
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec fills index (by simpa [Slice.length] using hit))]
      simp only [ok_bind]
      let fill := fills.val[index.val]'hit
      have hfw := hfillswf fill (List.getElem_mem hit)
      have hfbounds := hfillbounds fill (List.getElem_mem hit)
      apply WP.spec_bind (fees_raw_quadratic_fee_spec rate fill.qty fill.yes_price
        fullPayout hrwf hfw.1 hfw.2.1 hfwf (by omega))
      intro rawResult hrawResult
      cases rawResult with
      | None =>
        rw [spec_ok]
        intro hvalid
        have hf := hvalid.2.2.2 fill (List.getElem_mem hit)
        exact hrawResult ⟨hvalid.1, hvalid.2.1, hf.1, hf.2.1, hf.2.2, hvalid.2.2.1⟩
      | Some raw =>
        obtain ⟨_, _, hqty, hyes, hyesmax, _, hrawwf, hrawb, hrawv⟩ := hrawResult
        apply WP.spec_bind (q_add_spec cumRaw raw hcw hrawwf (by omega))
        intro nextRaw ⟨hnextRawv, hnextRawwf, hnextRawb⟩
        apply WP.spec_bind (step_price_accum_exact levels fill.yes_price raw mode quantum (6 * B + 1)
          hfw.2.1 hrawwf hqw (by omega) (by omega) (by omega)
          (by
            intro level hlevel
            have h := hlevelswf level hlevel
            exact ⟨⟨h.1.1, by omega⟩, ⟨h.2.1.1, by omega⟩, ⟨h.2.2.1, by omega⟩⟩)
          (by omega) (by omega))
        rintro ⟨perFill, nextLevels⟩ ⟨hperFillwf, hperFillb, hpriceStep, hnextLevelslen, hnextLevelswf⟩
        dsimp only at hperFillwf hperFillb hpriceStep hnextLevelslen hnextLevelswf
        apply WP.spec_bind (rounding_apply_spec mode quantum nextRaw hqw hnextRawwf (by omega))
        intro capTotal ⟨hcapTotalv, hcapTotalwf, hcapTotalb⟩
        apply WP.spec_bind (q_sub_spec capTotal collected hcapTotalwf hkw (by omega))
        intro difference ⟨hdifferencev, hdifferencewf, hdifferenceb⟩
        apply WP.spec_bind (q_max_spec zero difference hzerowf hdifferencewf (by omega))
        intro room ⟨hroomv, hroomwf, hroomb⟩
        apply WP.spec_bind (q_min_spec perFill room hperFillwf hroomwf (by omega))
        intro posted ⟨hpostedv, hpostedwf, hpostedb⟩
        apply WP.spec_bind (q_add_spec collected posted hkw hpostedwf (by omega))
        intro nextCollected ⟨hnextCollectedv, hnextCollectedwf, _⟩
        apply WP.spec_bind (alloc.vec.Vec.push_spec out posted (by omega))
        intro nextOut hnextOut
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro nextIndex hnextIndex
        have hnextIndexv : nextIndex.val = index.val + 1 := by simpa using hnextIndex
        let step := cumulativeStep (absQ rate) (absRounding mode) (absQuantum quantum hqw)
          true (absQ fullPayout) (trace (fills.val.take index.val)) fill
        have hstep : trace (fills.val.take (index.val + 1)) = step := by
          conv_lhs =>
            rw [List.take_succ_eq_append_getElem hit]
            unfold trace cumulativeTrace
            rw [List.foldl_append]
          rfl
        have hnextRaw : absQ nextRaw = step.raw := by
          simp only [step, cumulativeStep, hnextRawv, hcv, hrawv]
        have hposted : absQ posted =
            min ((priceLevelStep (absRounding mode) (absQuantum quantum hqw)
              (trace (fills.val.take index.val)).levels (absQ fill.yes_price)
              (quadRaw (absQ rate) (absQ fill.qty) (absQ fill.yes_price) (absQ fullPayout))).1)
              (max 0 ((absRounding mode).apply (absQuantum quantum hqw) step.raw -
                (trace (fills.val.take index.val)).collected)) := by
          have hperFillv := congrArg Prod.fst hpriceStep
          simp only [hlevelsv, hrawv] at hperFillv
          simp only [hpostedv, hperFillv, hroomv, hzero, hdifferencev,
            hcapTotalv, hnextRaw, hkv]
        have hnextCollected : absQ nextCollected = step.collected := by
          simp only [hnextCollectedv, hkv, hposted, step, cumulativeStep,
            ↓reduceIte]
        have hcharges : step.charges = (trace (fills.val.take index.val)).charges ++ [absQ posted] := by
          simp only [hposted, step, cumulativeStep, ↓reduceIte]
        have hnextLevels : nextLevels.val.map absFeePriceLevel = step.levels := by
          have h := congrArg Prod.snd hpriceStep
          simpa only [step, cumulativeStep, hlevelsv, hrawv, ↓reduceIte] using h
        have hfits := htracefits (index.val + 1) (by omega)
        change FeeNumberFits (trace (fills.val.take (index.val + 1))).raw B ∧
          FeeNumberFits (trace (fills.val.take (index.val + 1))).collected B ∧
          (∀ q ∈ (trace (fills.val.take (index.val + 1))).charges, FeeNumberFits q B) ∧
          (∀ level ∈ (trace (fills.val.take (index.val + 1))).levels,
            FeeNumberFits level.price B ∧ FeeNumberFits level.cumulativeRaw B ∧
              FeeNumberFits level.previousRounded B) at hfits
        rw [hstep] at hfits
        have hnextRawBound := qLimbs_le_of_feeNumberFits nextRaw B hnextRawwf
          (by simpa [hnextRaw] using hfits.1)
        have hnextCollectedBound := qLimbs_le_of_feeNumberFits nextCollected B hnextCollectedwf
          (by simpa [hnextCollected] using hfits.2.1)
        have hpostedBound := qLimbs_le_of_feeNumberFits posted B hpostedwf
          (hfits.2.2.1 _ (by rw [hcharges]; simp))
        have hnextLevelsBounds : ∀ level ∈ nextLevels.val,
            (QWF level.price ∧ qLimbs level.price ≤ B) ∧
            (QWF level.cum_raw ∧ qLimbs level.cum_raw ≤ B) ∧
            (QWF level.prev_rounded ∧ qLimbs level.prev_rounded ≤ B) := by
          intro level hlevel
          have hw := hnextLevelswf level hlevel
          have hm : absFeePriceLevel level ∈ step.levels := by
            rw [← hnextLevels]
            exact List.mem_map.mpr ⟨level, hlevel, rfl⟩
          have hf := hfits.2.2.2 _ hm
          exact ⟨⟨hw.1, qLimbs_le_of_feeNumberFits _ B hw.1 hf.1⟩,
            ⟨hw.2.1, qLimbs_le_of_feeNumberFits _ B hw.2.1 hf.2.1⟩,
            ⟨hw.2.2, qLimbs_le_of_feeNumberFits _ B hw.2.2 hf.2.2⟩⟩
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, by rw [hnextOut]; simp [houtlen, hnextIndexv],
          hnextRawwf, hnextRawBound, hnextCollectedwf, hnextCollectedBound,
          ?_, ?_, ?_, ?_, by omega, ?_, hnextLevelsBounds, ?_⟩,
          by omega⟩
        · rw [hnextIndexv, hstep]; exact hnextRaw
        · rw [hnextIndexv, hstep]; exact hnextCollected
        · rw [hnextOut, List.map_append, List.map_singleton, hov, hnextIndexv, hstep, hcharges]
        · intro q hq
          rw [hnextOut] at hq
          rcases List.mem_append.mp hq with hprevious | hlast
          · exact how q hprevious
          · have : q = posted := List.mem_singleton.mp hlast
            subst q
            exact ⟨hpostedwf, hpostedBound⟩
        · rw [hnextIndexv, hstep]
          exact hnextLevels
        · rw [hnextIndexv, List.take_succ_eq_append_getElem hit]
          intro f hf
          rcases List.mem_append.mp hf with hprevious | hlast
          · exact hprior f hprevious
          · have : f = fill := List.mem_singleton.mp hlast
            subst f
            exact ⟨hqty, hyes, hyesmax⟩
    · rw [ite_eq_right hi, spec_ok]
      have hieq : index.val = fills.val.length := by
        have : ¬ index.val < fills.val.length := by simpa [Slice.len] using hi
        omega
      exact ⟨⟨hr0, hr1, hfp, by simpa [hieq] using hprior⟩,
        by omega, by simpa [hieq] using hov, how⟩
  · refine ⟨by simp, by simp [alloc.vec.Vec.new], hzerowf, by simp [hzerob],
      hzerowf, by simp [hzerob], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [trace, cumulativeTrace, hzero, alloc.vec.Vec.new]

/-- Both modes of the public cumulative evaluator return their source-defined ordered fees,
including the exact effect of the order cap on each individual execution. -/
theorem eval_cumulative_cap_order_fees_exact (rate : num.Q) (mode : amount.Rounding)
    (quantum : num.PosQ) (perPrice : Bool) (fills : Slice fees.FillTerm) (fullPayout : num.Q)
    (B : Nat) (hrwf : QWF rate) (hqw : PosQWF quantum) (hfwf : QWF fullPayout)
    (hfillswf : ∀ fill ∈ fills.val, FillTermWF fill)
    (hrb : qLimbs rate ≤ B) (hqb : posQLimbs quantum ≤ B) (hfb : qLimbs fullPayout ≤ B)
    (hfillbounds : ∀ fill ∈ fills.val, qLimbs fill.qty ≤ B ∧ qLimbs fill.yes_price ≤ B)
    (hlen : fills.val.length < Usize.max) (hcap : 128 * B + 256 < Usize.max)
    (htracefits : CumulativeTraceFits (absQ rate) (absRounding mode)
      (absQuantum quantum hqw) perPrice (absQ fullPayout) fills.val B) :
    fees.eval_cumulative_cap_order_fees rate mode quantum perPrice fills fullPayout ⦃ output =>
      match output with
      | .None => ¬ CumulativeDomain (absQ rate) (absQ fullPayout) fills.val
      | .Some out => CumulativeDomain (absQ rate) (absQ fullPayout) fills.val ∧
          out.val.length = fills.val.length ∧
          out.val.map absQ = (cumulativeTrace (absQ rate) (absRounding mode)
            (absQuantum quantum hqw) perPrice (absQ fullPayout) fills.val).charges ∧
          ∀ q ∈ out.val, QWF q ∧ qLimbs q ≤ B ⦄ := by
  unfold fees.eval_cumulative_cap_order_fees
  apply WP.spec_bind (q_is_negative_spec rate hrwf)
  intro negative hnegative
  by_cases hn : negative = true
  · rw [ite_eq_left hn, spec_ok]
    intro hvalid
    exact (not_lt_of_ge hvalid.1) (hnegative.mp hn)
  · rw [ite_eq_right hn]
    have hr0 : 0 ≤ absQ rate := le_of_not_gt (fun h => hn (hnegative.mpr h))
    apply WP.spec_bind q_one_spec
    intro one ⟨hone, honewf, honelimbs⟩
    apply WP.spec_bind (fees_le_q_spec rate one hrwf honewf (by omega))
    intro within hwithin
    by_cases hw : within = true
    · rw [ite_eq_left hw]
      have hr1 : absQ rate ≤ 1 := by simpa [hone] using hwithin.mp hw
      apply WP.spec_bind (q_is_positive_spec fullPayout hfwf)
      intro positive hpositive
      by_cases hp : positive = true
      · rw [ite_eq_left hp]
        have hfp : 0 < absQ fullPayout := hpositive.mp hp
        cases perPrice with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact eval_cumulative_capped_fees_exact rate mode quantum fills fullPayout B
            hrwf hqw hfwf hfillswf hrb hqb hfb hfillbounds hlen hcap hr0 hr1 hfp htracefits
        | true =>
          simp only [↓reduceIte]
          exact eval_cumulative_per_price_fees_exact rate mode quantum fills fullPayout B
            hrwf hqw hfwf hfillswf hrb hqb hfb hfillbounds hlen hcap hr0 hr1 hfp htracefits
      · rw [ite_eq_right hp, spec_ok]
        intro hvalid
        exact hp (hpositive.mpr hvalid.2.2.1)
    · rw [ite_eq_right hw, spec_ok]
      intro hvalid
      exact hw (hwithin.mpr (by simpa [hone] using hvalid.2.1))

/-- A particular execution has an exact nonzero fee residual. -/
def IndividualFeeResidual (expected : List ℚ) (charged : List num.Q) :
    certificate.Verdict num.Q → Prop
  | .Refuted kind _ violation => kind = .CashResidual ∧ QWF violation ∧
      ∃ (i : Nat) (he : i < expected.length) (hc : i < charged.length),
        absQ violation = |(expected[i]'he) - absQ (charged[i]'hc)| ∧ 0 < absQ violation
  | .Established _ | .Rejected _ => False

theorem individualFeeResidual_ne (expected : List ℚ) (charged : List num.Q)
    (result : certificate.Verdict num.Q) (h : IndividualFeeResidual expected charged result) :
    expected ≠ charged.map absQ := by
  cases result with
  | Established checked => exact False.elim h
  | Rejected reason => exact False.elim h
  | Refuted kind loc violation =>
    obtain ⟨_, _, i, he, hc, hv, hpos⟩ := h
    intro heq
    subst expected
    simp only [List.getElem_map, sub_self, abs_zero] at hv
    linarith

def CheckedFeesSpec (expected : List ℚ) (charged : List num.Q) :
    certificate.Verdict num.Q → Prop
  | .Established checked => QWF checked ∧ absQ checked = expected.sum ∧
      expected = charged.map absQ
  | .Refuted kind loc violation => IndividualFeeResidual expected charged (.Refuted kind loc violation)
  | .Rejected reason => reason = .DimensionMismatch ∧ expected.length ≠ charged.length

/-- The common extracted comparator admits exactly matching execution charges and returns their
exact total. It cannot accept a compensating overcharge and undercharge. -/
theorem check_expected_fees_spec (expected charged : Slice num.Q) (B : Nat)
    (hewf : ∀ q ∈ expected.val, QWF q)
    (hcwf : ∀ q ∈ charged.val, QWF q ∧ qLimbs q ≤ B)
    (hresources : SumResources expected B) (hcap : 4 * B + 4 < Usize.max) :
    fee_posting.check_expected_fees expected charged ⦃ result =>
      CheckedFeesSpec (expected.val.map absQ) charged.val result ⦄ := by
  unfold fee_posting.check_expected_fees
  by_cases hsize : Slice.len expected = Slice.len charged
  · simp only [hsize, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hshape : expected.val.length = charged.val.length := by
      simpa [Slice.len] using congrArg UScalar.val hsize
    apply WP.spec_bind q_zero_spec
    intro zero _
    apply WP.spec_bind (check_expected_fees_loop_spec expected charged B hshape
      (fun q hq => ⟨hewf q hq, hresources.2.1 q hq⟩) hcwf
      (by rw [← hshape]; exact hresources.1) hcap
      0#usize true (.Established zero) (by simp [FeesAgreeThrough]))
    rintro ⟨active, result⟩ hchecked
    dsimp only at hchecked ⊢
    cases active with
    | true =>
      simp only [↓reduceIte] at hchecked ⊢
      apply WP.spec_bind (sum_postings_spec expected B hewf hresources)
      intro total ⟨htwf, htotal, _⟩
      rw [spec_ok]
      refine ⟨htwf, htotal, ?_⟩
      apply List.ext_getElem
      · simp [hshape]
      · intro i he hc
        have hie : i < expected.val.length := by simpa using he
        have hic : i < charged.val.length := by simpa using hc
        simpa only [List.getElem_map] using hchecked i hie hic hic
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hchecked
      change ok result ⦃ fun result => CheckedFeesSpec (expected.val.map absQ) charged.val result ⦄
      rw [spec_ok]
      cases result with
      | Established checked => exact False.elim hchecked
      | Rejected reason => exact False.elim hchecked
      | Refuted kind loc violation =>
        obtain ⟨hkind, hvwf, i, he, hc, _, hv, hpos⟩ := hchecked
        exact ⟨hkind, hvwf, i, by simpa using he, hc,
          by simpa only [List.getElem_map] using hv, hpos⟩
  · have hne : (Slice.len expected != Slice.len charged) = true := by
      simpa only [bne_iff_ne] using hsize
    rw [ite_eq_left hne, spec_ok]
    refine ⟨rfl, ?_⟩
    intro hlength
    apply hsize
    apply UScalar.eq_of_val_eq
    simpa [Slice.len] using hlength

def AccumulatorPostingSpec (balancePrecision fullPayout : ℚ)
    (fills : List fees.AccumulatorFillTerm) (charged : List num.Q) :
    certificate.Verdict num.Q → Prop
  | .Rejected reason =>
      (reason = .DimensionMismatch ∧ fills.length ≠ charged.length) ∨
      (reason = .InvalidFeeSchedule ∧ fills.length = charged.length ∧
        ¬ AccumulatorDomain fullPayout fills)
  | result => fills.length = charged.length ∧ AccumulatorDomain fullPayout fills ∧
      CheckedFeesSpec (accumulatorTrace balancePrecision fullPayout fills).2 charged result

/-- Public mixed-role posting verification refines the actual evaluator and common comparator.
All hypotheses concern representation and machine capacity; source agreement is a conclusion. -/
theorem check_accumulator_fee_postings_spec (fills : Slice fees.AccumulatorFillTerm)
    (balancePrecision : num.PosQ) (fullPayout : num.Q) (charged : Slice num.Q) (B : Nat)
    (hbwf : PosQWF balancePrecision) (hfwf : QWF fullPayout)
    (hfillswf : ∀ term ∈ fills.val, AccumulatorFillWF term)
    (hcwf : ∀ q ∈ charged.val, QWF q ∧ qLimbs q ≤ B)
    (hbb : posQLimbs balancePrecision ≤ B) (hfb : qLimbs fullPayout ≤ B)
    (hfillbounds : ∀ term ∈ fills.val, AccumulatorFillBounds term B)
    (hlen : fills.val.length < Usize.max) (hcap : 128 * B + 256 < Usize.max)
    (hsumcap : 2 * ((fills.val.length + 1) * (B + 1)) + 4 < Usize.max)
    (htracefits : AccumulatorTraceFits (absPosQ balancePrecision)
      (absQ fullPayout) fills.val B) :
    fee_posting.check_accumulator_fee_postings fills balancePrecision fullPayout charged ⦃ result =>
      AccumulatorPostingSpec (absPosQ balancePrecision) (absQ fullPayout)
        fills.val charged.val result ⦄ := by
  unfold fee_posting.check_accumulator_fee_postings
  by_cases hsize : Slice.len fills = Slice.len charged
  · simp only [hsize, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hshape : fills.val.length = charged.val.length := by
      simpa [Slice.len] using congrArg UScalar.val hsize
    apply WP.spec_bind (eval_accumulator_fill_fees_spec fills balancePrecision fullPayout B
      hbwf hfwf hfillswf hbb hfb hfillbounds hlen hcap htracefits)
    intro evaluated hevaluated
    cases evaluated with
    | None =>
      rw [spec_ok]
      exact Or.inr ⟨rfl, hshape, hevaluated⟩
    | Some expected =>
      obtain ⟨hdomain, hexpectedlen, hexpected, hexpectedwf⟩ := hevaluated
      have hresources : SumResources (alloc.vec.Vec.deref expected) B := by
        refine ⟨by simpa [alloc.vec.Vec.deref, hexpectedlen] using hlen,
          fun q hq => (hexpectedwf q (by simpa [alloc.vec.Vec.deref] using hq)).2, ?_⟩
        simpa [alloc.vec.Vec.deref, hexpectedlen] using hsumcap
      refine spec_mono (check_expected_fees_spec (alloc.vec.Vec.deref expected) charged B
        (fun q hq => (hexpectedwf q (by simpa [alloc.vec.Vec.deref] using hq)).1) hcwf hresources (by omega)) ?_
      intro result hresult
      cases result with
      | Established checked =>
        exact ⟨hshape, hdomain, by simpa [alloc.vec.Vec.deref, hexpected] using hresult⟩
      | Refuted kind loc violation =>
        exact ⟨hshape, hdomain, by simpa [alloc.vec.Vec.deref, hexpected] using hresult⟩
      | Rejected reason =>
        exact False.elim (hresult.2 (by simpa [alloc.vec.Vec.deref, hexpectedlen] using hshape))
  · have hne : (Slice.len fills != Slice.len charged) = true := by
      simpa only [bne_iff_ne] using hsize
    rw [ite_eq_left hne, spec_ok]
    refine Or.inl ⟨rfl, ?_⟩
    intro hlength
    apply hsize
    apply UScalar.eq_of_val_eq
    simpa [Slice.len] using hlength

def uniformAccumulatorTerms (rate : num.Q) (mode : amount.Rounding) (quantum : num.PosQ)
    (fills : List fees.FillTerm) : List fees.AccumulatorFillTerm :=
  fills.map (fun fill => ⟨fill, rate, mode, quantum⟩)

private theorem uniform_accumulator_terms_spec (rate : num.Q) (mode : amount.Rounding)
    (quantum : num.PosQ) (fills : Slice fees.FillTerm) (hlen : fills.val.length < Usize.max) :
    fees.eval_accumulator_order_fees_loop rate mode quantum fills
      (alloc.vec.Vec.new fees.AccumulatorFillTerm) 0#usize ⦃ terms =>
      terms.val = uniformAccumulatorTerms rate mode quantum fills.val ⦄ := by
  unfold fees.eval_accumulator_order_fees_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec fees.AccumulatorFillTerm × Std.Usize =>
      fills.val.length - st.2.val)
    (inv := fun st : alloc.vec.Vec fees.AccumulatorFillTerm × Std.Usize =>
      st.2.val ≤ fills.val.length ∧
      st.1.val = uniformAccumulatorTerms rate mode quantum (fills.val.take st.2.val))
  · rintro ⟨terms, index⟩ ⟨hile, hterms⟩
    dsimp only at *
    unfold fees.eval_accumulator_order_fees_loop.body
    by_cases hi : index < Slice.len fills
    · rw [ite_eq_left hi]
      have hit : index.val < fills.val.length := by simpa [Slice.len] using hi
      rw [eq_ok_of_spec_eq
        (Slice.index_usize_spec fills index (by simpa [Slice.length] using hit))]
      simp only [ok_bind]
      unfold fees.FillTerm.Insts.CoreCloneClone.clone
      simp only [q_clone_eq, posQ_clone_eq, ok_bind]
      apply WP.spec_bind (alloc.vec.Vec.push_spec terms
        ⟨fills.val[index.val]'hit, rate, mode, quantum⟩
        (by rw [hterms]; simp [uniformAccumulatorTerms]; omega))
      intro nextTerms hnextTerms
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro nextIndex hnextIndex
      have hnextIndexv : nextIndex.val = index.val + 1 := by simpa using hnextIndex
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hnextTerms, hterms, hnextIndexv, List.take_succ_eq_append_getElem hit]
      simp only [uniformAccumulatorTerms, List.map_append, List.map_singleton]
    · rw [ite_eq_right hi, spec_ok]
      dsimp only
      have hieq : index.val = fills.val.length := by
        have : ¬ index.val < fills.val.length := by simpa [Slice.len] using hi
        omega
      simpa [hieq] using hterms
  · simp [alloc.vec.Vec.new, uniformAccumulatorTerms]

/-- The original uniform API validates its declared rate even for an empty order, builds the
same execution terms, and delegates to the one generalized accumulator. -/
theorem eval_accumulator_order_fees_spec (rate : num.Q) (mode : amount.Rounding)
    (tradeQuantum balancePrecision : num.PosQ) (fills : Slice fees.FillTerm) (fullPayout : num.Q)
    (B : Nat) (hrwf : QWF rate) (htwf : PosQWF tradeQuantum)
    (hbwf : PosQWF balancePrecision) (hfwf : QWF fullPayout)
    (hfillswf : ∀ fill ∈ fills.val, FillTermWF fill)
    (hrb : qLimbs rate ≤ B) (htb : posQLimbs tradeQuantum ≤ B)
    (hbb : posQLimbs balancePrecision ≤ B) (hfb : qLimbs fullPayout ≤ B)
    (hfillbounds : ∀ fill ∈ fills.val, qLimbs fill.qty ≤ B ∧
      qLimbs fill.yes_price ≤ B ∧ qLimbs fill.outlay_price ≤ B)
    (hlen : fills.val.length < Usize.max) (hcap : 128 * B + 256 < Usize.max)
    (htracefits : AccumulatorTraceFits (absPosQ balancePrecision) (absQ fullPayout)
      (uniformAccumulatorTerms rate mode tradeQuantum fills.val) B) :
    fees.eval_accumulator_order_fees rate mode tradeQuantum balancePrecision fills fullPayout
      ⦃ output => match output with
        | .None => ¬ (0 ≤ absQ rate ∧ absQ rate ≤ 1 ∧
            AccumulatorDomain (absQ fullPayout)
              (uniformAccumulatorTerms rate mode tradeQuantum fills.val))
        | .Some out => (0 ≤ absQ rate ∧ absQ rate ≤ 1 ∧
            AccumulatorDomain (absQ fullPayout)
              (uniformAccumulatorTerms rate mode tradeQuantum fills.val)) ∧
            out.val.length = fills.val.length ∧
            out.val.map absQ = (accumulatorTrace (absPosQ balancePrecision) (absQ fullPayout)
              (uniformAccumulatorTerms rate mode tradeQuantum fills.val)).2 ∧
            ∀ q ∈ out.val, QWF q ∧ qLimbs q ≤ B ⦄ := by
  unfold fees.eval_accumulator_order_fees
  apply WP.spec_bind (q_is_negative_spec rate hrwf)
  intro negative hnegative
  by_cases hn : negative = true
  · rw [ite_eq_left hn, spec_ok]
    intro hvalid
    exact (not_lt_of_ge hvalid.1) (hnegative.mp hn)
  · rw [ite_eq_right hn]
    have hr0 : 0 ≤ absQ rate := le_of_not_gt (fun h => hn (hnegative.mpr h))
    apply WP.spec_bind q_one_spec
    intro one ⟨hone, honewf, honelimbs⟩
    apply WP.spec_bind (fees_le_q_spec rate one hrwf honewf (by omega))
    intro within hwithin
    by_cases hw : within = true
    · rw [ite_eq_left hw]
      have hr1 : absQ rate ≤ 1 := by simpa [hone] using hwithin.mp hw
      apply WP.spec_bind (q_is_positive_spec fullPayout hfwf)
      intro positive hpositive
      by_cases hp : positive = true
      · rw [ite_eq_left hp]
        apply WP.spec_bind (uniform_accumulator_terms_spec rate mode tradeQuantum fills hlen)
        intro terms hterms
        have htermwf : ∀ term ∈ terms.val, AccumulatorFillWF term := by
          intro term hterm
          rw [hterms] at hterm
          obtain ⟨fill, hfill, rfl⟩ := List.mem_map.mp hterm
          exact ⟨hrwf, htwf, hfillswf fill hfill⟩
        have htermbounds : ∀ term ∈ terms.val, AccumulatorFillBounds term B := by
          intro term hterm
          rw [hterms] at hterm
          obtain ⟨fill, hfill, rfl⟩ := List.mem_map.mp hterm
          exact ⟨hrb, htb, hfillbounds fill hfill⟩
        refine spec_mono (eval_accumulator_fill_fees_spec (alloc.vec.Vec.deref terms)
          balancePrecision fullPayout B hbwf hfwf
          (by simpa [alloc.vec.Vec.deref] using htermwf) hbb hfb
          (by simpa [alloc.vec.Vec.deref] using htermbounds)
          (by simpa [alloc.vec.Vec.deref, hterms, uniformAccumulatorTerms] using hlen) hcap
          (by simpa [alloc.vec.Vec.deref, hterms] using htracefits)) ?_
        intro output houtput
        cases output with
        | None =>
          intro hvalid
          exact houtput (by simpa [alloc.vec.Vec.deref, hterms] using hvalid.2.2)
        | Some out =>
          exact ⟨⟨hr0, hr1, by simpa [alloc.vec.Vec.deref, hterms] using houtput.1⟩,
            by simpa [alloc.vec.Vec.deref, hterms, uniformAccumulatorTerms] using houtput.2.1,
            by simpa [alloc.vec.Vec.deref, hterms] using houtput.2.2.1, houtput.2.2.2⟩
      · rw [ite_eq_right hp, spec_ok]
        intro hvalid
        exact hp (hpositive.mpr hvalid.2.2.1)
    · rw [ite_eq_right hw, spec_ok]
      intro hvalid
      exact hw (hwithin.mpr (by simpa [hone] using hvalid.2.1))

def PerExecutionAssessment : fees.FeeSchedule → Prop
  | .FlatTicket _ => False
  | .Zero | .PerContract _ _ _ | .Notional _ _ _ | .Quadratic _ _ _ |
    .QuadraticCumulative _ _ _ _ | .QuadraticAccumulator _ _ _ |
    .MinTicketPerContract _ _ _ _ | .MinTicketNotional _ _ _ _ |
    .TieredNotional _ _ _ | .CarryFinancing _ _ _ _ => True

def SourcePostingSpec (domain : Prop) (executionCount : Nat)
    (expected : List ℚ) (charged : List num.Q) : certificate.Verdict num.Q → Prop
  | .Rejected reason =>
      (reason = .DimensionMismatch ∧ executionCount ≠ charged.length) ∨
      (reason = .InvalidFeeSchedule ∧ executionCount = charged.length ∧ ¬ domain)
  | result => executionCount = charged.length ∧ domain ∧ CheckedFeesSpec expected charged result

private theorem check_order_fee_dispatch (schedule : fees.FeeSchedule)
    (tradeRounding : amount.Rounding) (perPrice : Bool) (fills : Slice fees.FillTerm)
    (fullPayout : num.Q) (charged : Slice num.Q) (hscope : PerExecutionAssessment schedule) :
    fee_posting.check_order_fee_postings schedule tradeRounding perPrice fills fullPayout charged =
      (do
        if Slice.len fills != Slice.len charged then
          ok (.Rejected .DimensionMismatch)
        else
          let evaluated ← fee_posting.expected_order_fees schedule tradeRounding perPrice fills fullPayout
          match evaluated with
          | .None => ok (.Rejected .InvalidFeeSchedule)
          | .Some expected => fee_posting.check_expected_fees (alloc.vec.Vec.deref expected) charged) := by
  cases schedule <;> try rfl
  exact False.elim hscope

/-- Composition only: the following public refinements supply this evaluator premise by proving
the actual source formula; callers are never asked to assume a computed output. -/
private theorem check_order_fee_postings_of_evaluator (schedule : fees.FeeSchedule)
    (tradeRounding : amount.Rounding) (perPrice : Bool) (fills : Slice fees.FillTerm)
    (fullPayout : num.Q) (charged : Slice num.Q) (domain : Prop) (expectedFees : List ℚ) (B : Nat)
    (hscope : PerExecutionAssessment schedule)
    (hcwf : ∀ q ∈ charged.val, QWF q ∧ qLimbs q ≤ B)
    (hlen : fills.val.length < Usize.max) (hcap : 4 * B + 4 < Usize.max)
    (hsumcap : 2 * ((fills.val.length + 1) * (B + 1)) + 4 < Usize.max)
    (hevaluator : fee_posting.expected_order_fees schedule tradeRounding perPrice fills fullPayout
      ⦃ output => match output with
        | .None => ¬ domain
        | .Some out => domain ∧ out.val.length = fills.val.length ∧
            out.val.map absQ = expectedFees ∧ ∀ q ∈ out.val, QWF q ∧ qLimbs q ≤ B ⦄) :
    fee_posting.check_order_fee_postings schedule tradeRounding perPrice fills fullPayout charged
      ⦃ result => SourcePostingSpec domain fills.val.length expectedFees charged.val result ⦄ := by
  rw [check_order_fee_dispatch schedule tradeRounding perPrice fills fullPayout charged hscope]
  by_cases hsize : Slice.len fills = Slice.len charged
  · simp only [hsize, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hshape : fills.val.length = charged.val.length := by
      simpa [Slice.len] using congrArg UScalar.val hsize
    apply WP.spec_bind hevaluator
    intro evaluated hevaluated
    cases evaluated with
    | None =>
      rw [spec_ok]
      exact Or.inr ⟨rfl, hshape, hevaluated⟩
    | Some expected =>
      obtain ⟨hdomain, hexpectedlen, hexpected, hexpectedwf⟩ := hevaluated
      have hresources : SumResources (alloc.vec.Vec.deref expected) B := by
        refine ⟨by simpa [alloc.vec.Vec.deref, hexpectedlen] using hlen,
          fun q hq => (hexpectedwf q (by simpa [alloc.vec.Vec.deref] using hq)).2, ?_⟩
        simpa [alloc.vec.Vec.deref, hexpectedlen] using hsumcap
      refine spec_mono (check_expected_fees_spec (alloc.vec.Vec.deref expected) charged B
        (fun q hq => (hexpectedwf q (by simpa [alloc.vec.Vec.deref] using hq)).1) hcwf hresources hcap) ?_
      intro result hresult
      cases result with
      | Established checked =>
        exact ⟨hshape, hdomain, by simpa [alloc.vec.Vec.deref, hexpected] using hresult⟩
      | Refuted kind loc violation =>
        exact ⟨hshape, hdomain, by simpa [alloc.vec.Vec.deref, hexpected] using hresult⟩
      | Rejected reason =>
        exact False.elim (hresult.2 (by simpa [alloc.vec.Vec.deref, hexpectedlen] using hshape))
  · have hne : (Slice.len fills != Slice.len charged) = true := by
      simpa only [bne_iff_ne] using hsize
    rw [ite_eq_left hne, spec_ok]
    refine Or.inl ⟨rfl, ?_⟩
    intro hlength
    apply hsize
    apply UScalar.eq_of_val_eq
    simpa [Slice.len] using hlength

/-- Actual cumulative-schedule checking, with exact individual amounts and the exact returned
gross cash total. An arrears rebate is not silently netted against these execution debits. -/
theorem check_cumulative_fee_postings_spec (rate rebateRate : num.Q) (mode tradeRounding : amount.Rounding)
    (quantum : num.PosQ) (perPrice : Bool) (fills : Slice fees.FillTerm) (fullPayout : num.Q)
    (charged : Slice num.Q) (B : Nat) (hrwf : QWF rate) (hqw : PosQWF quantum)
    (hfwf : QWF fullPayout) (hfillswf : ∀ fill ∈ fills.val, FillTermWF fill)
    (hcwf : ∀ q ∈ charged.val, QWF q ∧ qLimbs q ≤ B)
    (hrb : qLimbs rate ≤ B) (hqb : posQLimbs quantum ≤ B) (hfb : qLimbs fullPayout ≤ B)
    (hfillbounds : ∀ fill ∈ fills.val, qLimbs fill.qty ≤ B ∧ qLimbs fill.yes_price ≤ B)
    (hlen : fills.val.length < Usize.max) (hcap : 128 * B + 256 < Usize.max)
    (hsumcap : 2 * ((fills.val.length + 1) * (B + 1)) + 4 < Usize.max)
    (htracefits : CumulativeTraceFits (absQ rate) (absRounding mode)
      (absQuantum quantum hqw) perPrice (absQ fullPayout) fills.val B) :
    fee_posting.check_order_fee_postings (.QuadraticCumulative rate mode quantum rebateRate)
      tradeRounding perPrice fills fullPayout charged ⦃ result =>
        SourcePostingSpec (CumulativeDomain (absQ rate) (absQ fullPayout) fills.val)
          fills.val.length (cumulativeTrace (absQ rate) (absRounding mode)
            (absQuantum quantum hqw) perPrice (absQ fullPayout) fills.val).charges charged.val result ⦄ := by
  apply check_order_fee_postings_of_evaluator _ _ _ _ _ _ _ _ B (by trivial)
    hcwf hlen (by omega) hsumcap
  exact eval_cumulative_cap_order_fees_exact rate mode quantum perPrice fills fullPayout B
    hrwf hqw hfwf hfillswf hrb hqb hfb hfillbounds hlen hcap htracefits

/-- The actual uniform-accumulator checker uses the same source recurrence as its heterogeneous
counterpart. Validity of a source rate is derived, even when the inventory is empty. -/
theorem check_uniform_accumulator_fee_postings_spec (rate : num.Q) (mode : amount.Rounding)
    (tradeQuantum balancePrecision : num.PosQ) (perPrice : Bool)
    (fills : Slice fees.FillTerm) (fullPayout : num.Q) (charged : Slice num.Q) (B : Nat)
    (hrwf : QWF rate) (htwf : PosQWF tradeQuantum) (hbwf : PosQWF balancePrecision)
    (hfwf : QWF fullPayout) (hfillswf : ∀ fill ∈ fills.val, FillTermWF fill)
    (hcwf : ∀ q ∈ charged.val, QWF q ∧ qLimbs q ≤ B)
    (hrb : qLimbs rate ≤ B) (htb : posQLimbs tradeQuantum ≤ B)
    (hbb : posQLimbs balancePrecision ≤ B) (hfb : qLimbs fullPayout ≤ B)
    (hfillbounds : ∀ fill ∈ fills.val, qLimbs fill.qty ≤ B ∧
      qLimbs fill.yes_price ≤ B ∧ qLimbs fill.outlay_price ≤ B)
    (hlen : fills.val.length < Usize.max) (hcap : 128 * B + 256 < Usize.max)
    (hsumcap : 2 * ((fills.val.length + 1) * (B + 1)) + 4 < Usize.max)
    (htracefits : AccumulatorTraceFits (absPosQ balancePrecision) (absQ fullPayout)
      (uniformAccumulatorTerms rate mode tradeQuantum fills.val) B) :
    fee_posting.check_order_fee_postings (.QuadraticAccumulator rate tradeQuantum balancePrecision)
      mode perPrice fills fullPayout charged ⦃ result =>
        SourcePostingSpec (0 ≤ absQ rate ∧ absQ rate ≤ 1 ∧ AccumulatorDomain (absQ fullPayout)
          (uniformAccumulatorTerms rate mode tradeQuantum fills.val)) fills.val.length
          (accumulatorTrace (absPosQ balancePrecision) (absQ fullPayout)
            (uniformAccumulatorTerms rate mode tradeQuantum fills.val)).2 charged.val result ⦄ := by
  apply check_order_fee_postings_of_evaluator _ _ _ _ _ _ _ _ B (by trivial)
    hcwf hlen (by omega) hsumcap
  exact eval_accumulator_order_fees_spec rate mode tradeQuantum balancePrecision fills fullPayout B
    hrwf htwf hbwf hfwf hfillswf hrb htb hbb hfb hfillbounds hlen hcap htracefits

/-- Representation validity and machine capacity for the heterogeneous accumulator checker.
No fee agreement, profitability, or successful program outcome is a field. -/
structure AccumulatorResources (fills : Slice fees.AccumulatorFillTerm)
    (balancePrecision : num.PosQ) (fullPayout : num.Q) (charged : Slice num.Q) (B : Nat) : Prop where
  balanceWF : PosQWF balancePrecision
  payoutWF : QWF fullPayout
  fillsWF : ∀ term ∈ fills.val, AccumulatorFillWF term
  chargedWF : ∀ q ∈ charged.val, QWF q ∧ qLimbs q ≤ B
  balanceBound : posQLimbs balancePrecision ≤ B
  payoutBound : qLimbs fullPayout ≤ B
  fillBounds : ∀ term ∈ fills.val, AccumulatorFillBounds term B
  lengthBound : fills.val.length < Usize.max
  stepCapacity : 128 * B + 256 < Usize.max
  sumCapacity : 2 * ((fills.val.length + 1) * (B + 1)) + 4 < Usize.max
  traceCapacity : AccumulatorTraceFits (absPosQ balancePrecision) (absQ fullPayout) fills.val B

private theorem accumulator_posting_resources_spec (fills : Slice fees.AccumulatorFillTerm)
    (balancePrecision : num.PosQ) (fullPayout : num.Q) (charged : Slice num.Q) (B : Nat)
    (h : AccumulatorResources fills balancePrecision fullPayout charged B) :
    fee_posting.check_accumulator_fee_postings fills balancePrecision fullPayout charged ⦃ result =>
      AccumulatorPostingSpec (absPosQ balancePrecision) (absQ fullPayout)
        fills.val charged.val result ⦄ :=
  check_accumulator_fee_postings_spec fills balancePrecision fullPayout charged B
    h.balanceWF h.payoutWF h.fillsWF h.chargedWF h.balanceBound h.payoutBound h.fillBounds
    h.lengthBound h.stepCapacity h.sumCapacity h.traceCapacity

/-- Acceptance is equivalent to the complete ordered source-derived charge vector, not merely
its aggregate. The equivalence includes all domain and dimension rejections. -/
theorem check_accumulator_fee_postings_iff (fills : Slice fees.AccumulatorFillTerm)
    (balancePrecision : num.PosQ) (fullPayout : num.Q) (charged : Slice num.Q) (B : Nat)
    (h : AccumulatorResources fills balancePrecision fullPayout charged B) :
    (∃ checked, fee_posting.check_accumulator_fee_postings fills balancePrecision fullPayout charged =
      ok (.Established checked)) ↔
      fills.val.length = charged.val.length ∧ AccumulatorDomain (absQ fullPayout) fills.val ∧
        (accumulatorTrace (absPosQ balancePrecision) (absQ fullPayout) fills.val).2 =
          charged.val.map absQ := by
  obtain ⟨result, hresult, hspec⟩ := exists_ok_of_spec
    (accumulator_posting_resources_spec fills balancePrecision fullPayout charged B h)
  constructor
  · rintro ⟨checked, hchecked⟩
    have heq : result = .Established checked := by simpa using hresult.symm.trans hchecked
    subst result
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.2.2⟩
  · rintro ⟨hshape, hdomain, hfees⟩
    cases result with
    | Established checked => exact ⟨checked, hresult⟩
    | Refuted kind loc violation =>
      exact False.elim (individualFeeResidual_ne
        (accumulatorTrace (absPosQ balancePrecision) (absQ fullPayout) fills.val).2 charged.val
        (.Refuted kind loc violation) hspec.2.2 hfees)
    | Rejected reason =>
      rcases hspec with hdimension | hinvalid
      · exact False.elim (hdimension.2 hshape)
      · exact False.elim (hinvalid.2.2 hdomain)

/-- Correct recorded charges positively establish the exact posted cash total. -/
theorem check_accumulator_fee_postings_positive (fills : Slice fees.AccumulatorFillTerm)
    (balancePrecision : num.PosQ) (fullPayout : num.Q) (charged : Slice num.Q) (B : Nat)
    (h : AccumulatorResources fills balancePrecision fullPayout charged B)
    (hshape : fills.val.length = charged.val.length)
    (hdomain : AccumulatorDomain (absQ fullPayout) fills.val)
    (hfees : (accumulatorTrace (absPosQ balancePrecision) (absQ fullPayout) fills.val).2 =
      charged.val.map absQ) :
    ∃ checked, fee_posting.check_accumulator_fee_postings fills balancePrecision fullPayout charged =
      ok (.Established checked) ∧ QWF checked ∧ absQ checked = (charged.val.map absQ).sum := by
  obtain ⟨checked, hchecked⟩ :=
    (check_accumulator_fee_postings_iff fills balancePrecision fullPayout charged B h).mpr
      ⟨hshape, hdomain, hfees⟩
  obtain ⟨result, hresult, hspec⟩ := exists_ok_of_spec
    (accumulator_posting_resources_spec fills balancePrecision fullPayout charged B h)
  have heq : result = .Established checked := by simpa using hresult.symm.trans hchecked
  subst result
  exact ⟨checked, hchecked, hspec.2.2.1, by simpa [hfees] using hspec.2.2.2.1⟩

/-- Every incorrect individual charge is refuted even if another charge compensates its amount.
The result carries a strictly positive exact cash residual for an actual execution index. -/
theorem check_accumulator_fee_postings_refuted (fills : Slice fees.AccumulatorFillTerm)
    (balancePrecision : num.PosQ) (fullPayout : num.Q) (charged : Slice num.Q) (B : Nat)
    (h : AccumulatorResources fills balancePrecision fullPayout charged B)
    (hshape : fills.val.length = charged.val.length)
    (hdomain : AccumulatorDomain (absQ fullPayout) fills.val)
    (hne : (accumulatorTrace (absPosQ balancePrecision) (absQ fullPayout) fills.val).2 ≠
      charged.val.map absQ) :
    ∃ loc violation,
      fee_posting.check_accumulator_fee_postings fills balancePrecision fullPayout charged =
        ok (.Refuted .CashResidual loc violation) ∧
      IndividualFeeResidual (accumulatorTrace (absPosQ balancePrecision) (absQ fullPayout) fills.val).2
        charged.val (.Refuted .CashResidual loc violation) := by
  obtain ⟨result, hresult, hspec⟩ := exists_ok_of_spec
    (accumulator_posting_resources_spec fills balancePrecision fullPayout charged B h)
  cases result with
  | Established checked => exact False.elim (hne hspec.2.2.2.2)
  | Refuted kind loc violation =>
    have hkind : kind = .CashResidual := hspec.2.2.1
    subst kind
    exact ⟨loc, violation, hresult, hspec.2.2⟩
  | Rejected reason =>
    rcases hspec with hdimension | hinvalid
    · exact False.elim (hdimension.2 hshape)
    · exact False.elim (hinvalid.2.2 hdomain)

def executionPrice (schedule : fees.FeeSchedule) (fill : fees.FillTerm) : num.Q :=
  match schedule with
  | .Quadratic _ _ _ | .QuadraticCumulative _ _ _ _ | .QuadraticAccumulator _ _ _ => fill.yes_price
  | .Zero | .PerContract _ _ _ | .Notional _ _ _ | .FlatTicket _ |
    .MinTicketPerContract _ _ _ _ | .MinTicketNotional _ _ _ _ |
    .TieredNotional _ _ _ | .CarryFinancing _ _ _ _ => fill.outlay_price

private theorem per_execution_body_eq (schedule : fees.FeeSchedule) (fills : Slice fees.FillTerm)
    (fullPayout : num.Q) (expected : alloc.vec.Vec num.Q) (index : Std.Usize) (valid : Bool) :
    fee_posting.per_execution_fees_loop.body schedule fills fullPayout expected index valid =
      (do
        if index < Slice.len fills then
          if valid then
            let fill ← Slice.index_usize fills index
            let evaluated ← fees.fill_fee schedule fill.qty (executionPrice schedule fill) fullPayout
            let (nextExpected, nextValid) ← match evaluated with
              | .None => ok (expected, false)
              | .Some fee => do
                let next ← alloc.vec.Vec.push expected fee
                ok (next, valid)
            let nextIndex ← index + 1#usize
            ok (.cont (nextExpected, nextIndex, nextValid))
          else ok (.done (expected, valid))
        else ok (.done (expected, valid))) := by
  cases schedule <;> simp only [fee_posting.per_execution_fees_loop.body, executionPrice, ok_bind] <;> rfl

/-- Scan composition against an independent Option-valued source formula. A missing charge is
rejection; no zero or other invented fee is substituted for a failed source formula. -/
private theorem per_execution_fees_of_fill_spec (schedule : fees.FeeSchedule)
    (fills : Slice fees.FillTerm) (fullPayout : num.Q) (mathFee : fees.FillTerm → Option ℚ) (B : Nat)
    (hlen : fills.val.length < Usize.max)
    (hevaluator : ∀ fill ∈ fills.val,
      fees.fill_fee schedule fill.qty (executionPrice schedule fill) fullPayout ⦃ result =>
        match result with
        | .None => mathFee fill = none
        | .Some fee => mathFee fill = some (absQ fee) ∧ QWF fee ∧ qLimbs fee ≤ B ⦄) :
    fee_posting.per_execution_fees schedule fills fullPayout ⦃ result =>
      match result with
      | .None => fills.val.mapM mathFee = none
      | .Some out => fills.val.mapM mathFee = some (out.val.map absQ) ∧
          out.val.length = fills.val.length ∧ ∀ q ∈ out.val, QWF q ∧ qLimbs q ≤ B ⦄ := by
  have hloop : fee_posting.per_execution_fees_loop schedule fills fullPayout
      (alloc.vec.Vec.new num.Q) 0#usize true ⦃ result =>
      if result.2 then
        fills.val.mapM mathFee = some (result.1.val.map absQ) ∧
          result.1.val.length = fills.val.length ∧
          ∀ q ∈ result.1.val, QWF q ∧ qLimbs q ≤ B
      else fills.val.mapM mathFee = none ⦄ := by
    unfold fee_posting.per_execution_fees_loop
    apply loop.spec_decr_nat
      (measure := fun st : alloc.vec.Vec num.Q × Std.Usize × Bool =>
        fills.val.length - st.2.1.val)
      (inv := fun st : alloc.vec.Vec num.Q × Std.Usize × Bool =>
        st.2.1.val ≤ fills.val.length ∧
        if st.2.2 then
          (fills.val.take st.2.1.val).mapM mathFee = some (st.1.val.map absQ) ∧
            st.1.val.length = st.2.1.val ∧ ∀ q ∈ st.1.val, QWF q ∧ qLimbs q ≤ B
        else fills.val.mapM mathFee = none)
    · rintro ⟨expected, index, valid⟩ ⟨hile, hstate⟩
      dsimp only at *
      rw [per_execution_body_eq]
      by_cases hi : index < Slice.len fills
      · rw [ite_eq_left hi]
        by_cases hv : valid = true
        · rw [ite_eq_left hv]
          have hit : index.val < fills.val.length := by simpa [Slice.len] using hi
          obtain ⟨hmath, hexpectedlen, hexpectedwf⟩ := by
            simpa only [hv, ↓reduceIte] using hstate
          rw [eq_ok_of_spec_eq
            (Slice.index_usize_spec fills index (by simpa [Slice.length] using hit))]
          simp only [ok_bind]
          let fill := fills.val[index.val]'hit
          apply WP.spec_bind (hevaluator fill (List.getElem_mem hit))
          intro result hresult
          cases result with
          | None =>
            simp only [ok_bind]
            apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
            intro nextIndex hnextIndex
            have hnextIndexv : nextIndex.val = index.val + 1 := by simpa using hnextIndex
            rw [spec_ok]
            dsimp only
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            exact List.mapM_eq_none_iff.mpr ⟨fill, List.getElem_mem hit, hresult⟩
          | Some fee =>
            obtain ⟨hfee, hfeewf, hfeeb⟩ := hresult
            dsimp only
            obtain ⟨nextExpected, hpush, hnextExpected⟩ := exists_ok_of_spec
              (alloc.vec.Vec.push_spec expected fee (by omega))
            rw [hpush]
            simp only [ok_bind]
            apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
            intro nextIndex hnextIndex
            have hnextIndexv : nextIndex.val = index.val + 1 := by simpa using hnextIndex
            rw [spec_ok]
            dsimp only
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            rw [ite_eq_left hv]
            refine ⟨?_, by rw [hnextExpected]; simp [hexpectedlen, hnextIndexv], ?_⟩
            · rw [hnextIndexv, List.take_succ_eq_append_getElem hit,
                hnextExpected, List.map_append, List.map_singleton]
              apply List.mapM_eq_some_iff_forall₂.mpr
              exact List.rel_append (List.mapM_eq_some_iff_forall₂.mp hmath)
                (.cons hfee .nil)
            · intro q hq
              rw [hnextExpected] at hq
              rcases List.mem_append.mp hq with hprevious | hlast
              · exact hexpectedwf q hprevious
              · have : q = fee := List.mem_singleton.mp hlast
                subst q
                exact ⟨hfeewf, hfeeb⟩
        · rw [ite_eq_right hv, spec_ok]
          dsimp only
          simpa [hv] using hstate
      · rw [ite_eq_right hi, spec_ok]
        dsimp only
        have hieq : index.val = fills.val.length := by
          have : ¬ index.val < fills.val.length := by simpa [Slice.len] using hi
          omega
        simpa [hieq] using hstate
    · simp [alloc.vec.Vec.new]
  unfold fee_posting.per_execution_fees
  apply WP.spec_bind hloop
  rintro ⟨expected, valid⟩ hresult
  cases valid <;> simpa using hresult

noncomputable def ordinaryExecutionFee (schedule : fees.FeeSchedule) (hs : FeeScheduleWF schedule)
    (fullPayout : num.Q) (fill : fees.FillTerm) : Option ℚ :=
  OrdinaryFee.ordinaryFee schedule hs (absQ fill.qty) (absQ (executionPrice schedule fill))
    (absQ fullPayout)

noncomputable def ordinaryOrderFees (schedule : fees.FeeSchedule) (hs : FeeScheduleWF schedule)
    (fullPayout : num.Q) (fills : List fees.FillTerm) : Option (List ℚ) :=
  fills.mapM (ordinaryExecutionFee schedule hs fullPayout)

/-- The actual ordinary-schedule scan evaluates every native execution on the proper price
coordinate, including full tier validation and explicit failure for an uncovered notional. -/
theorem per_execution_fees_spec (schedule : fees.FeeSchedule) (hs : FeeScheduleWF schedule)
    (fills : Slice fees.FillTerm) (fullPayout : num.Q) (B : Nat)
    (hscope : IsPerFillSchedule schedule) (hfwf : QWF fullPayout)
    (hfillswf : ∀ fill ∈ fills.val, FillTermWF fill)
    (hsb : feeScheduleLimbs schedule ≤ B) (hfb : qLimbs fullPayout ≤ B)
    (hfillbounds : ∀ fill ∈ fills.val, qLimbs fill.qty ≤ B ∧
      qLimbs fill.yes_price ≤ B ∧ qLimbs fill.outlay_price ≤ B)
    (htier : tierLenOk schedule) (hlen : fills.val.length < Usize.max)
    (hcap : 128 * B + 256 < Usize.max) :
    fee_posting.per_execution_fees schedule fills fullPayout ⦃ result =>
      match result with
      | .None => ordinaryOrderFees schedule hs fullPayout fills.val = none
      | .Some out => ordinaryOrderFees schedule hs fullPayout fills.val = some (out.val.map absQ) ∧
          out.val.length = fills.val.length ∧
          ∀ q ∈ out.val, QWF q ∧ qLimbs q ≤ 16 * B + 32 ⦄ := by
  apply per_execution_fees_of_fill_spec schedule fills fullPayout
    (ordinaryExecutionFee schedule hs fullPayout) (16 * B + 32) hlen
  intro fill hfill
  have hfw := hfillswf fill hfill
  have hbounds := hfillbounds fill hfill
  have hpwf : QWF (executionPrice schedule fill) := by
    cases schedule <;> simp only [executionPrice] <;> first | exact hfw.2.1 | exact hfw.2.2
  have hpb : qLimbs (executionPrice schedule fill) ≤ B := by
    cases schedule <;> simp only [executionPrice] <;> first | exact hbounds.2.1 | exact hbounds.2.2
  refine spec_mono (OrdinaryFee.fill_fee_spec schedule hs fill.qty (executionPrice schedule fill)
    fullPayout B hscope hfw.1 hpwf hfwf hsb hbounds.1 hpb hfb htier hcap) ?_
  intro result hresult
  cases result with
  | None =>
    exact hresult.1.symm
  | Some fee =>
    exact ⟨hresult.1.symm, hresult.2⟩

def OrdinaryPostingSpec (expected : Option (List ℚ)) (executionCount : Nat)
    (charged : List num.Q) : certificate.Verdict num.Q → Prop
  | .Rejected reason =>
      (reason = .DimensionMismatch ∧ executionCount ≠ charged.length) ∨
      (reason = .InvalidFeeSchedule ∧ executionCount = charged.length ∧ expected = none)
  | result => executionCount = charged.length ∧
      ∃ fees, expected = some fees ∧ CheckedFeesSpec fees charged result

/-- Every ordinary per-execution source formula is connected to the public posting checker.
An accepted or refuted outcome identifies the complete independently specified fee vector;
invalid schedules and undefined tier notionals produce rejection. -/
theorem check_ordinary_fee_postings_spec (schedule : fees.FeeSchedule)
    (hs : FeeScheduleWF schedule) (tradeRounding : amount.Rounding) (perPrice : Bool)
    (fills : Slice fees.FillTerm) (fullPayout : num.Q) (charged : Slice num.Q) (B : Nat)
    (hscope : IsPerFillSchedule schedule) (hfwf : QWF fullPayout)
    (hfillswf : ∀ fill ∈ fills.val, FillTermWF fill)
    (hcwf : ∀ q ∈ charged.val, QWF q ∧ qLimbs q ≤ B)
    (hsb : feeScheduleLimbs schedule ≤ B) (hfb : qLimbs fullPayout ≤ B)
    (hfillbounds : ∀ fill ∈ fills.val, qLimbs fill.qty ≤ B ∧
      qLimbs fill.yes_price ≤ B ∧ qLimbs fill.outlay_price ≤ B)
    (htier : tierLenOk schedule) (hlen : fills.val.length < Usize.max)
    (hcap : 128 * B + 256 < Usize.max)
    (hsumcap : 2 * ((fills.val.length + 1) * (16 * B + 33)) + 4 < Usize.max) :
    fee_posting.check_order_fee_postings schedule tradeRounding perPrice fills fullPayout charged
      ⦃ result => OrdinaryPostingSpec (ordinaryOrderFees schedule hs fullPayout fills.val)
        fills.val.length charged.val result ⦄ := by
  have hper : PerExecutionAssessment schedule := by
    cases schedule <;> simp_all [IsPerFillSchedule, PerExecutionAssessment]
  rw [check_order_fee_dispatch schedule tradeRounding perPrice fills fullPayout charged hper]
  by_cases hsize : Slice.len fills = Slice.len charged
  · simp only [hsize, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hshape : fills.val.length = charged.val.length := by
      simpa [Slice.len] using congrArg UScalar.val hsize
    have hevaluator : fee_posting.expected_order_fees schedule tradeRounding perPrice fills fullPayout
        ⦃ result => match result with
          | .None => ordinaryOrderFees schedule hs fullPayout fills.val = none
          | .Some out => ordinaryOrderFees schedule hs fullPayout fills.val = some (out.val.map absQ) ∧
              out.val.length = fills.val.length ∧
              ∀ q ∈ out.val, QWF q ∧ qLimbs q ≤ 16 * B + 32 ⦄ := by
      have h := per_execution_fees_spec schedule hs fills fullPayout B hscope hfwf hfillswf
        hsb hfb hfillbounds htier hlen hcap
      cases schedule <;> try exact h
      all_goals exact False.elim hscope
    apply WP.spec_bind hevaluator
    intro evaluated hevaluated
    cases evaluated with
    | None =>
      rw [spec_ok]
      exact Or.inr ⟨rfl, hshape, hevaluated⟩
    | Some expected =>
      obtain ⟨hmath, hexpectedlen, hexpectedwf⟩ := hevaluated
      have hresources : SumResources (alloc.vec.Vec.deref expected) (16 * B + 32) := by
        refine ⟨by simpa [alloc.vec.Vec.deref, hexpectedlen] using hlen,
          fun q hq => (hexpectedwf q (by simpa [alloc.vec.Vec.deref] using hq)).2, ?_⟩
        simpa [alloc.vec.Vec.deref, hexpectedlen] using hsumcap
      refine spec_mono (check_expected_fees_spec (alloc.vec.Vec.deref expected) charged (16 * B + 32)
        (fun q hq => (hexpectedwf q (by simpa [alloc.vec.Vec.deref] using hq)).1)
        (fun q hq => ⟨(hcwf q hq).1, by have := (hcwf q hq).2; omega⟩)
        hresources (by omega)) ?_
      intro result hresult
      cases result with
      | Established checked =>
        exact ⟨hshape, expected.val.map absQ, hmath,
          by simpa [alloc.vec.Vec.deref] using hresult⟩
      | Refuted kind loc violation =>
        exact ⟨hshape, expected.val.map absQ, hmath,
          by simpa [alloc.vec.Vec.deref] using hresult⟩
      | Rejected reason =>
        exact False.elim (hresult.2 (by simpa [alloc.vec.Vec.deref, hexpectedlen] using hshape))
  · have hne : (Slice.len fills != Slice.len charged) = true := by
      simpa only [bne_iff_ne] using hsize
    rw [ite_eq_left hne, spec_ok]
    refine Or.inl ⟨rfl, ?_⟩
    intro hlength
    apply hsize
    apply UScalar.eq_of_val_eq
    simpa [Slice.len] using hlength

/-- The public checker dispatches a flat order charge at its actual assessment scope. Neither
the execution prices nor a fabricated one-charge-per-fill allocation enter this comparison. -/
theorem check_flat_fee_postings_spec (fee : num.Q) (tradeRounding : amount.Rounding)
    (perPrice : Bool) (fills : Slice fees.FillTerm) (fullPayout : num.Q) (charged : Slice num.Q)
    (B : Nat) (hfee : QWF fee) (hwf : ∀ fill ∈ fills.val, QWF fill.qty)
    (hcwf : ∀ q ∈ charged.val, QWF q) (hlen : fills.val.length < Usize.max)
    (hquantities : ∀ fill ∈ fills.val, qLimbs fill.qty ≤ B)
    (hquantitycap : 2 * ((fills.val.length + 1) * (B + 1)) + 4 < Usize.max)
    (hcresources : SumResources charged B)
    (hcap : 2 * (qLimbs fee + charged.val.length * (B + 1)) + 4 < Usize.max) :
    fee_posting.check_order_fee_postings (.FlatTicket fee) tradeRounding perPrice fills fullPayout charged
      ⦃ result => FlatFeeSpec (absQ fee) fills.val charged.val result ⦄ := by
  exact check_flat_order_fee_spec fee fills charged B hfee hwf hcwf hlen
    hquantities hquantitycap hcresources hcap

end SemArb.Realization.FeePosting
