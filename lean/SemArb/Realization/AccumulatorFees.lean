import SemArb.Realization.CumulativeFees

/-!
# Realization.AccumulatorFees: refinement of `exact::fees::eval_accumulator_order_fees`

The order-level fee accumulator (Kalshi's): each fill's trade fee is the rounded quadratic fee;
its outlay is aligned up to the balance precision, the alignment is added to the order's
accumulator, and whole units of the precision the accumulator has gathered are rebated against
the fill's own fee. `accumulator_step_spec` states one step's arithmetic exactly, and
`eval_accumulator_order_fees_spec` states the evaluator as the fold of that step over the fills,
from an empty accumulator, in the order given.
-/

set_option autoImplicit false

namespace SemArb
namespace Realization
namespace Funding

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact SemArb.Realization.Numbers
open SemArb.World

/-- One step of the accumulator on rationals: the accumulator after the fill, and the fill's
net fee. -/
noncomputable def accumulatorStep (precision : SemArb.World.Quantum)
    (accum outlay tradeFee : ℚ) : ℚ × ℚ :=
  let gross := outlay + tradeFee
  let roundingFee := (absRounding amount.Rounding.Up).apply precision gross - gross
  let next := accum + roundingFee
  let grossFee := tradeFee + roundingFee
  let rebate := min ((absRounding amount.Rounding.Down).apply precision next)
    ((absRounding amount.Rounding.Down).apply precision grossFee)
  (next - rebate, grossFee - rebate)

/-- The fold of a step over the fills in order: the last accumulator, and each fill's charge. -/
def accumulatorRun (step : ℚ → fees.FillTerm → ℚ × ℚ) : ℚ → List fees.FillTerm → ℚ × List ℚ
  | accum, [] => (accum, [])
  | accum, fill :: rest =>
    ((accumulatorRun step (step accum fill).1 rest).1,
      (step accum fill).2 :: (accumulatorRun step (step accum fill).1 rest).2)

theorem accumulatorRun_snoc (step : ℚ → fees.FillTerm → ℚ × ℚ) (accum : ℚ)
    (fills : List fees.FillTerm) (fill : fees.FillTerm) :
    accumulatorRun step accum (fills ++ [fill]) =
      ((step (accumulatorRun step accum fills).1 fill).1,
        (accumulatorRun step accum fills).2 ++ [(step (accumulatorRun step accum fills).1 fill).2]) := by
  induction fills generalizing accum with
  | nil => simp [accumulatorRun]
  | cons head rest ih => simp [accumulatorRun, ih]

/-- One extracted step is the rational step, exactly. -/
theorem accumulator_step_spec (accum : num.Q) (fill : fees.FillTerm) (tradeFee : num.Q)
    (precision : num.PosQ) (B La : Nat)
    (hawf : QWF accum) (hfwf : FillTermWF fill) (htwf : QWF tradeFee) (hpwf : PosQWF precision)
    (hal : qLimbs accum ≤ La)
    (hfl : qLimbs fill.qty ≤ B ∧ qLimbs fill.outlay_price ≤ B)
    (htl : qLimbs tradeFee ≤ 8 * B + 3) (hpl : posQLimbs precision ≤ B)
    (hcap : 4 * La + 128 * B + 80 < Usize.max) :
    fees.accumulator_step accum fill tradeFee precision ⦃ result =>
      QWF result.1 ∧ QWF result.2 ∧
      qLimbs result.1 ≤ 2 * La + 54 * B + 30 ∧
      (absQ result.1, absQ result.2) =
        accumulatorStep (absQuantum precision hpwf) (absQ accum)
          (absQ fill.qty * absQ fill.outlay_price) (absQ tradeFee) ⦄ := by
  obtain ⟨hqwf, _, howf⟩ := hfwf
  unfold fees.accumulator_step
  apply WP.spec_bind (q_mul_spec fill.qty fill.outlay_price hqwf howf (by omega))
  intro outlay ⟨hov, hoowf, hol⟩
  apply WP.spec_bind (q_add_spec outlay tradeFee hoowf htwf (by omega))
  intro gross ⟨hgv, hgwf, hgl⟩
  apply WP.spec_bind (rounding_apply_spec amount.Rounding.Up precision gross hpwf hgwf (by omega))
  intro aligned ⟨hav, hawf', hall⟩
  apply WP.spec_bind (q_sub_spec aligned gross hawf' hgwf (by omega))
  intro roundingFee ⟨hrv, hrwf, hrl⟩
  apply WP.spec_bind (q_add_spec accum roundingFee hawf hrwf (by omega))
  intro next ⟨hnv, hnwf, hnl⟩
  apply WP.spec_bind (q_add_spec tradeFee roundingFee htwf hrwf (by omega))
  intro grossFee ⟨hgfv, hgfwf, hgfl⟩
  apply WP.spec_bind (rounding_apply_spec amount.Rounding.Down precision next hpwf hnwf (by omega))
  intro avail ⟨havv, havwf, havl⟩
  apply WP.spec_bind
    (rounding_apply_spec amount.Rounding.Down precision grossFee hpwf hgfwf (by omega))
  intro maxRebate ⟨hmv, hmwf, hml⟩
  apply WP.spec_bind (q_min_spec avail maxRebate havwf hmwf (by omega))
  intro rebate ⟨hrbv, hrbwf, hrbl⟩
  apply WP.spec_bind (q_sub_spec next rebate hnwf hrbwf (by omega))
  intro left ⟨hlv, hlwf, hll⟩
  apply WP.spec_bind (q_sub_spec grossFee rebate hgfwf hrbwf (by omega))
  intro charge ⟨hcv, hcwf, _⟩
  rw [spec_ok]
  refine ⟨hlwf, hcwf, by show qLimbs left ≤ 2 * La + 54 * B + 30; omega, ?_⟩
  simp only [accumulatorStep, hlv, hcv, hrbv, havv, hmv, hnv, hgfv, hrv, hav, hgv, hov]

/-- The trade fee and step of one fill, on rationals. -/
noncomputable def fillStep (rate fullPayout : ℚ) (tradeRounding : SemArb.World.Rounding)
    (tradeQuantum precision : SemArb.World.Quantum) (accum : ℚ) (fill : fees.FillTerm) : ℚ × ℚ :=
  accumulatorStep precision accum (absQ fill.qty * absQ fill.outlay_price)
    (tradeRounding.apply tradeQuantum
      (quadRaw rate (absQ fill.qty) (absQ fill.yes_price) fullPayout))

/-- The extracted evaluator, where it returns fees, returns one per fill, each well formed, and
they are the charges of the rational fold over the fills in order from an empty accumulator.
The premises are canonical representations and a machine capacity bound: the accumulator's
representation can double with each fill, so the bound is exponential in the number of fills. -/
theorem eval_accumulator_order_fees_spec
    (rate : num.Q) (tradeRounding : amount.Rounding) (tradeQuantum precision : num.PosQ)
    (fills : Slice fees.FillTerm) (fullPayout : num.Q) (B : Nat)
    (hwfr : QWF rate) (hwfq : PosQWF tradeQuantum) (hwfp : PosQWF precision)
    (hwff : QWF fullPayout)
    (hfills_wf : ∀ f ∈ fills.val, FillTermWF f)
    (hflen : fills.val.length < Usize.max)
    (hr_lc : qLimbs rate ≤ B) (hq_lc : posQLimbs tradeQuantum ≤ B)
    (hp_lc : posQLimbs precision ≤ B) (hF_lc : qLimbs fullPayout ≤ B)
    (hf_lims : ∀ f ∈ fills.val,
      qLimbs f.qty ≤ B ∧ qLimbs f.yes_price ≤ B ∧ qLimbs f.outlay_price ≤ B)
    (hcap : 8 * (2 ^ fills.val.length * (64 * B + 40)) + 64 < Usize.max) :
    fees.eval_accumulator_order_fees rate tradeRounding tradeQuantum precision fills fullPayout
      ⦃ res =>
        match res with
        | .None => True
        | .Some out =>
          out.val.length = fills.val.length ∧
          (∀ c ∈ out.val, QWF c) ∧
          out.val.map absQ =
            (accumulatorRun
              (fillStep (absQ rate) (absQ fullPayout) (absRounding tradeRounding)
                (absQuantum tradeQuantum hwfq) (absQuantum precision hwfp))
              0 fills.val).2 ⦄ := by
  set K := 64 * B + 40 with hK
  set N := 2 ^ fills.val.length * K with hN
  have hKN : K ≤ N := by
    rw [hN]
    exact Nat.le_mul_of_pos_left K (Nat.pos_of_ne_zero (by positivity))
  unfold fees.eval_accumulator_order_fees
  apply WP.spec_bind (q_is_negative_spec rate hwfr)
  intro b hb
  by_cases hbt : b = true
  · rw [if_pos hbt, spec_ok]; trivial
  · rw [if_neg hbt]
    apply WP.spec_bind q_one_spec
    intro one ⟨_, honewf, honelc⟩
    apply WP.spec_bind (fees_le_q_spec rate one hwfr honewf (by omega))
    intro b1 hb1
    by_cases hb1t : b1 = true
    · rw [if_pos hb1t]
      apply WP.spec_bind (q_is_positive_spec fullPayout hwff)
      intro b2 hb2
      by_cases hb2t : b2 = true
      · rw [if_pos hb2t]
        apply WP.spec_bind q_zero_spec
        intro zero ⟨hzv, hzwf, hzlc⟩
        unfold fees.eval_accumulator_order_fees_loop
        apply loop.spec_decr_nat
          (measure := fun st : alloc.vec.Vec num.Q × num.Q × Std.Usize =>
            fills.val.length - st.2.2.val)
          (inv := fun st : alloc.vec.Vec num.Q × num.Q × Std.Usize =>
            let out := st.1; let accum := st.2.1; let i := st.2.2
            i.val ≤ fills.val.length ∧ out.val.length = i.val ∧
            QWF accum ∧ qLimbs accum + K ≤ 2 ^ i.val * K ∧
            (∀ c ∈ out.val, QWF c) ∧
            (absQ accum, out.val.map absQ) =
              accumulatorRun
                (fillStep (absQ rate) (absQ fullPayout) (absRounding tradeRounding)
                  (absQuantum tradeQuantum hwfq) (absQuantum precision hwfp))
                0 (fills.val.take i.val))
        · rintro ⟨out, accum, i⟩ ⟨hile, hol, hawf, hal, hout, hrun⟩
          dsimp only at *
          unfold fees.eval_accumulator_order_fees_loop.body
          by_cases hlt : i < Slice.len fills
          · rw [if_pos hlt]
            have hilt : i.val < fills.val.length := by simpa [Slice.len] using hlt
            have hidx : Slice.index_usize fills i = ok (fills.val[i.val]'hilt) :=
              eq_ok_of_spec_eq
                (Slice.index_usize_spec fills i (by simpa [Slice.length] using hilt))
            rw [hidx]; simp only [ok_bind]
            set f := fills.val[i.val]'hilt
            have hfwf := hfills_wf f (List.getElem_mem hilt)
            have hflim := hf_lims f (List.getElem_mem hilt)
            have hpow : 2 ^ i.val * K ≤ N := by
              rw [hN]
              exact Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by omega) (by omega))
            have hnext : 2 ^ (i.val + 1) * K = 2 * (2 ^ i.val * K) := by ring
            generalize hm : 2 ^ i.val * K = m at hal hpow hnext
            apply WP.spec_bind (q_is_negative_spec f.outlay_price hfwf.2.2)
            intro negative hnegative
            by_cases hneg : negative = true
            · rw [if_pos hneg, spec_ok]; trivial
            · rw [if_neg hneg]
              apply WP.spec_bind (fees_raw_quadratic_fee_spec rate f.qty f.yes_price fullPayout
                hwfr hfwf.1 hfwf.2.1 hwff (by omega))
              intro oraw horaw
              cases oraw with
              | None => rw [spec_ok]; trivial
              | Some raw =>
                obtain ⟨_, _, _, _, _, _, hrwwf, hrwlc, hrwv⟩ := horaw
                dsimp only
                apply WP.spec_bind
                  (rounding_apply_spec tradeRounding tradeQuantum raw hwfq hrwwf (by omega))
                intro tradeFee ⟨htv, htwf, htl⟩
                apply WP.spec_bind (accumulator_step_spec accum f tradeFee precision B
                  (qLimbs accum) hawf hfwf htwf hwfp (le_refl _) ⟨hflim.1, hflim.2.2⟩
                  (by omega) hp_lc (by omega))
                rintro ⟨next, charge⟩ ⟨hnwf, hcwf, hnl, hstep⟩
                dsimp only at hnwf hcwf hnl hstep ⊢
                apply WP.spec_bind (alloc.vec.Vec.push_spec out charge (by omega))
                intro out1 hout1
                apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
                intro i2 hi2
                have hi2v : i2.val = i.val + 1 := by simpa using hi2
                rw [spec_ok]
                dsimp only
                have hout1v : out1.val = out.val ++ [charge] := by simpa using hout1
                refine ⟨⟨by omega, by rw [hout1v, hi2v]; simp [hol], hnwf,
                  by rw [hi2v, hnext]; omega, ?_, ?_⟩, by omega⟩
                · intro c hc
                  rw [hout1v] at hc
                  rcases List.mem_append.mp hc with hc | hc
                  · exact hout c hc
                  · have : c = charge := by simpa using hc
                    rw [this]; exact hcwf
                · rw [hi2v, List.take_succ_eq_append_getElem hilt, accumulatorRun_snoc,
                    ← hrun, hout1v, List.map_append]
                  have hfill : fillStep (absQ rate) (absQ fullPayout) (absRounding tradeRounding)
                      (absQuantum tradeQuantum hwfq) (absQuantum precision hwfp) (absQ accum) f =
                      (absQ next, absQ charge) := by
                    rw [hstep, htv, hrwv]
                    rfl
                  simp
                  exact ⟨(congrArg Prod.fst hfill).symm, (congrArg Prod.snd hfill).symm⟩
          · rw [if_neg hlt, spec_ok]
            have hieq : i.val = fills.val.length := by
              have : ¬ i.val < fills.val.length := by simpa [Slice.len] using hlt
              omega
            refine ⟨by rw [hol, hieq], hout, ?_⟩
            have := congrArg Prod.snd hrun
            simpa [hieq] using this
        · refine ⟨by simp, by simp [alloc.vec.Vec.new], hzwf, by simp [hzlc], ?_, ?_⟩
          · intro c hc
            simp [alloc.vec.Vec.new] at hc
          · simp [alloc.vec.Vec.new, accumulatorRun, hzv]
      · rw [if_neg hb2t, spec_ok]; trivial
    · rw [if_neg hb1t, spec_ok]; trivial

end Funding
end Realization
end SemArb
