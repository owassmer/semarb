import SemArb.Realization.OrderDebit

/-!
# Realization.CumulativeFees: Aeneas WP refinement for `exact::fees::eval_cumulative_cap_order_fees`

Proves `eval_cumulative_cap_order_fees_prefix_bounded` directly on extracted Rust (both
`per_price_level_accum = false` and globally capped `true`) under linear `EvalCumulativeLimbsOk`,
and composes it with `pmus_mixed_taker_maker_interleave_bounded` and `binary_order_debit_sound`
into `eval_cumulative_cap_feeds_binary_order_debit`.
-/

set_option autoImplicit false

namespace SemArb
namespace Realization
namespace Funding

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact SemArb.Realization.Numbers
open SemArb.World

/-! ## 5. PMUS `eval_cumulative_cap_order_fees` prefix-cap refinement, maker interleaving & precision -/

private theorem vec_index_eq_ok_gen {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i =
      ok (v.val[i.val]'hi) := by
  rw [alloc.vec.Vec.index_slice_index]
  exact eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec v i (by simpa [alloc.vec.Vec.length] using hi))

private theorem vec_index_mut_eq_ok_gen {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i =
      ok (v.val[i.val]'hi, v.set i) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  have h := alloc.vec.Vec.index_mut_usize_spec v i hi
  obtain ⟨⟨x, back⟩, hok, hx, hback⟩ := exists_ok_of_spec h
  rw [hok, hx, hback]

/-- Coprimality-based linear limb bound: any well-formed `x` satisfying `0 ≤ x ≤ y` where both
`x` and `y` are integer multiples of `quantum` has `qLimbs x ≤ qLimbs y + posQLimbs quantum`.
Eliminates exponential limb growth in cumulative-fee loops. -/
private theorem qLimbs_le_of_nonneg_le_int_mul (x y : num.Q) (qm : num.PosQ)
    (hwfx : QWF x) (hwfy : QWF y) (hwfqm : PosQWF qm)
    (hx0 : 0 ≤ absQ x) (hxy : absQ x ≤ absQ y)
    (hx_mul : ∃ kx : ℤ, absQ x = (kx : ℚ) * absPosQ qm)
    (hy_mul : ∃ ky : ℤ, absQ y = (ky : ℚ) * absPosQ qm) :
    qLimbs x ≤ qLimbs y + posQLimbs qm := by
  cases x with
  | Zero => simp [qLimbs]
  | Of sx px =>
    have hsx : sx = .Pos := by
      cases sx
      · rfl
      · simp only [absQ, absSignQ, neg_mul, one_mul] at hx0
        have := absPosQ_pos px hwfx; linarith
    subst hsx
    have hx_pos : 0 < absQ (.Of .Pos px) := by
      simp only [absQ, absSignQ, one_mul]; exact absPosQ_pos px hwfx
    have hy_pos : 0 < absQ y := lt_of_lt_of_le hx_pos hxy
    cases y with
    | Zero => simp [absQ] at hy_pos
    | Of sy py =>
      have hsy : sy = .Pos := by
        cases sy
        · rfl
        · simp only [absQ, absSignQ, neg_mul, one_mul] at hy_pos
          have := absPosQ_pos py hwfy; linarith
      subst hsy
      obtain ⟨kx, hkx⟩ := hx_mul
      obtain ⟨ky, hky⟩ := hy_mul
      have hqm_pos := absPosQ_pos qm hwfqm
      have hkx_pos : 0 < kx := by
        by_contra h; push_neg at h
        have hq : (kx : ℚ) ≤ 0 := by exact_mod_cast h
        have : (kx : ℚ) * absPosQ qm ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hq (le_of_lt hqm_pos)
        linarith
      have hkx_le_ky : kx ≤ ky := by
        have h1 : (kx : ℚ) * absPosQ qm ≤ (ky : ℚ) * absPosQ qm := by linarith
        have h2 : (kx : ℚ) ≤ (ky : ℚ) := le_of_mul_le_mul_right h1 hqm_pos
        exact_mod_cast h2
      set mx := kx.toNat
      set my := ky.toNat
      have hmx_eq : (mx : ℚ) = (kx : ℚ) := by
        have : (mx : ℤ) = kx := Int.toNat_of_nonneg (le_of_lt hkx_pos)
        exact_mod_cast this
      have hmy_eq : (my : ℚ) = (ky : ℚ) := by
        have : (my : ℤ) = ky := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      have hmx_le_my : mx ≤ my := by omega
      have hpx_eq : absPosMag px.numer * absPosMag qm.denom =
          absPosMag px.denom * (mx * absPosMag qm.numer) := by
        have h1 : (absPosMag px.numer : ℚ) / (absPosMag px.denom : ℚ) =
            (mx : ℚ) * ((absPosMag qm.numer : ℚ) / (absPosMag qm.denom : ℚ)) := by
          simpa [absQ, absSignQ, absPosQ, hmx_eq] using hkx
        have hd1 : (absPosMag px.denom : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hwfx.2.1.2
        have hd2 : (absPosMag qm.denom : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hwfqm.2.1.2
        have h2 : (absPosMag px.numer : ℚ) * (absPosMag qm.denom : ℚ) =
            (absPosMag px.denom : ℚ) * ((mx : ℚ) * (absPosMag qm.numer : ℚ)) := by
          field_simp [hd1, hd2] at h1; linarith
        exact_mod_cast h2
      have hpy_eq : absPosMag py.numer * absPosMag qm.denom =
          absPosMag py.denom * (my * absPosMag qm.numer) := by
        have h1 : (absPosMag py.numer : ℚ) / (absPosMag py.denom : ℚ) =
            (my : ℚ) * ((absPosMag qm.numer : ℚ) / (absPosMag qm.denom : ℚ)) := by
          simpa [absQ, absSignQ, absPosQ, hmy_eq] using hky
        have hd1 : (absPosMag py.denom : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hwfy.2.1.2
        have hd2 : (absPosMag qm.denom : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hwfqm.2.1.2
        have h2 : (absPosMag py.numer : ℚ) * (absPosMag qm.denom : ℚ) =
            (absPosMag py.denom : ℚ) * ((my : ℚ) * (absPosMag qm.numer : ℚ)) := by
          field_simp [hd1, hd2] at h1; linarith
        exact_mod_cast h2
      have hden_dvd : absPosMag px.denom ∣ absPosMag qm.denom := by
        have hd : absPosMag px.denom ∣ absPosMag px.numer * absPosMag qm.denom :=
          ⟨mx * absPosMag qm.numer, hpx_eq⟩
        exact hwfx.2.2.symm.dvd_of_dvd_mul_left hd
      have hden_le : absPosMag px.denom ≤ absPosMag qm.denom :=
        Nat.le_of_dvd hwfqm.2.1.2 hden_dvd
      have hden_lc : limbCount px.denom.mag ≤ posQLimbs qm :=
        le_trans (limbCount_le_of_le hwfx.2.1.1 hden_le) (le_max_right _ _)
      have hnum_le1 : absPosMag px.numer ≤ mx * absPosMag qm.numer := by
        have h1 : absPosMag px.numer * absPosMag qm.denom ≤
            absPosMag qm.denom * (mx * absPosMag qm.numer) := by
          rw [hpx_eq]; exact Nat.mul_le_mul_right _ hden_le
        rw [Nat.mul_comm (absPosMag px.numer)] at h1
        exact Nat.le_of_mul_le_mul_left h1 hwfqm.2.1.2
      have hnum_le2 : my * absPosMag qm.numer ≤ absPosMag py.numer * absPosMag qm.denom := by
        rw [hpy_eq]
        have h1 : 1 ≤ absPosMag py.denom := hwfy.2.1.2
        calc my * absPosMag qm.numer = 1 * (my * absPosMag qm.numer) := (Nat.one_mul _).symm
          _ ≤ absPosMag py.denom * (my * absPosMag qm.numer) := Nat.mul_le_mul_right _ h1
      have hnum_le : absPosMag px.numer ≤ absPosMag py.numer * absPosMag qm.denom :=
        le_trans hnum_le1 (le_trans (Nat.mul_le_mul_right _ hmx_le_my) hnum_le2)
      have hlt_pow : absMag px.numer.mag <
          limbBase ^ (limbCount py.numer.mag + limbCount qm.denom.mag) := by
        have h1 := absMag_lt_pow_limbCount py.numer.mag
        have h2 := absMag_lt_pow_limbCount qm.denom.mag
        have hmul : absMag py.numer.mag * absMag qm.denom.mag <
            limbBase ^ limbCount py.numer.mag * limbBase ^ limbCount qm.denom.mag :=
          Nat.mul_lt_mul_of_lt_of_lt h1 h2
        rw [← Nat.pow_add] at hmul
        exact lt_of_le_of_lt hnum_le hmul
      have hge_pow := absMag_ge_pow_pred_limbCount px.numer.mag hwfx.1.1 hwfx.1.2
      have hbase_gt1 : 1 < limbBase := by unfold limbBase; norm_num
      have hlt_exp : limbCount px.numer.mag - 1 < limbCount py.numer.mag + limbCount qm.denom.mag :=
        (Nat.pow_lt_pow_iff_right hbase_gt1).mp (lt_of_le_of_lt hge_pow hlt_pow)
      have hnum_lc : limbCount px.numer.mag ≤ qLimbs (.Of .Pos py) + posQLimbs qm := by
        have h1 : limbCount py.numer.mag ≤ qLimbs (.Of .Pos py) := le_max_left _ _
        have h2 : limbCount qm.denom.mag ≤ posQLimbs qm := le_max_right _ _
        omega
      simp only [qLimbs, posQLimbs] at hnum_lc hden_lc ⊢
      exact max_le hnum_lc (le_trans hden_lc (Nat.le_add_left _ _))

/-- Per-price accumulator entry invariant maintained across `eval_cumulative_per_price_fees`. -/
private def PriceLevelInv (mode : amount.Rounding) (qm : num.PosQ) (hwfqm : PosQWF qm)
    (B i : Nat) (e : fees.PriceLevelAccum) : Prop :=
  QWF e.price ∧ qLimbs e.price ≤ B ∧
  QWF e.cum_raw ∧ 0 ≤ absQ e.cum_raw ∧ qLimbs e.cum_raw ≤ i * (6 * B + 2) ∧
  QWF e.prev_rounded ∧
  absQ e.prev_rounded = (absRounding mode).apply (absQuantum qm hwfqm) (absQ e.cum_raw) ∧
  qLimbs e.prev_rounded ≤ i * (6 * B + 2) + 2 * B + 2

private theorem fees_find_price_accum_spec (levels : Slice fees.PriceLevelAccum) (price : num.Q)
    (B : Nat) (hwfp : QWF price) (hlp : qLimbs price ≤ B)
    (hlev : ∀ e ∈ levels.val, QWF e.price ∧ qLimbs e.price ≤ B)
    (hlen : levels.val.length < Usize.max) (hcap : 4 * B + 8 < Usize.max) :
    fees.find_price_accum levels price ⦃ res =>
      match res with
      | .None => True
      | .Some idx => idx.val < levels.val.length ⦄ := by
  unfold fees.find_price_accum fees.find_price_accum_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => levels.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ levels.val.length)
  · intro i hile
    unfold fees.find_price_accum_loop.body
    by_cases hlt : i < Slice.len levels
    · rw [if_pos hlt]
      have hilt : i.val < levels.val.length := by simpa [Slice.len] using hlt
      have hidx : Slice.index_usize levels i = ok (levels.val[i.val]'hilt) :=
        eq_ok_of_spec_eq (Slice.index_usize_spec levels i (by simpa [Slice.length] using hilt))
      rw [hidx]
      simp only [ok_bind]
      have he := hlev (levels.val[i.val]'hilt) (List.getElem_mem hilt)
      apply WP.spec_bind (q_sub_spec (levels.val[i.val]'hilt).price price he.1 hwfp (by omega))
      intro q ⟨_, hqwf, _⟩
      apply WP.spec_bind (q_is_zero_spec q hqwf)
      intro b _
      by_cases hbt : b = true
      · rw [if_pos hbt, spec_ok]; exact hilt
      · rw [if_neg hbt]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro i2 hi2
        have hi2v : i2.val = i.val + 1 := by simpa using hi2
        rw [spec_ok]; exact ⟨by omega, by omega⟩
    · rw [if_neg hlt, spec_ok]; trivial
  · simp

private theorem eval_cap_arith (i B M : Nat) (hcap : (i + 2) * (48 * B + 96) < M) :
    (i + 1) * (6 * B + 2) = i * (6 * B + 2) + 6 * B + 2 ∧
    6 * ((i + 1) * (6 * B + 2)) + 30 * B + 60 < M := by
  have h1 : (i + 1) * (6 * B + 2) = i * (6 * B + 2) + (6 * B + 2) := by
    rw [Nat.add_mul, Nat.one_mul]
  have h2 : 6 * ((i + 1) * (6 * B + 2)) = (i + 1) * (36 * B + 12) := by
    rw [Nat.mul_left_comm]
    have : 6 * (6 * B + 2) = 36 * B + 12 := by omega
    rw [this]
  have h3 : (i + 1) * (36 * B + 12) ≤ (i + 1) * (48 * B + 96) :=
    Nat.mul_le_mul_left (i + 1) (by omega)
  have h4 : (i + 2) * (48 * B + 96) = (i + 1) * (48 * B + 96) + (48 * B + 96) := by
    rw [show i + 2 = (i + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
  exact ⟨by omega, by omega⟩

private theorem fees_step_price_accum_spec (levels : alloc.vec.Vec fees.PriceLevelAccum)
    (price raw : num.Q) (mode : amount.Rounding) (qm : num.PosQ)
    (B i : Nat) (hwfp : QWF price) (hlp : qLimbs price ≤ B)
    (hwfr : QWF raw) (hr0 : 0 ≤ absQ raw) (hlr : qLimbs raw ≤ 6 * B + 1)
    (hwfqm : PosQWF qm) (hlqm : posQLimbs qm ≤ B)
    (hlev_len : levels.val.length ≤ i) (hi_max : i < Usize.max)
    (hlev : ∀ e ∈ levels.val, PriceLevelInv mode qm hwfqm B i e)
    (hcap : (i + 2) * (48 * B + 96) < Usize.max) :
    fees.step_price_accum levels price raw mode qm ⦃ res =>
      let delta := res.1; let levels1 := res.2
      QWF delta ∧ 0 ≤ absQ delta ∧
      (∃ k : ℤ, absQ delta = (k : ℚ) * absPosQ qm) ∧
      qLimbs delta ≤ 2 * ((i + 1) * (6 * B + 2)) + 4 * B + 5 ∧
      levels1.val.length ≤ i + 1 ∧
      ∀ e ∈ levels1.val, PriceLevelInv mode qm hwfqm B (i + 1) e ⦄ := by
  obtain ⟨hstep_mul, hcap_lin6⟩ := eval_cap_arith i B Usize.max hcap
  unfold fees.step_price_accum
  have h1_lt : 4 * B + 8 < Usize.max := by omega
  have hderef_eq : (alloc.vec.Vec.deref levels).val = levels.val := by simp [alloc.vec.Vec.deref]
  apply WP.spec_bind (fees_find_price_accum_spec (alloc.vec.Vec.deref levels) price B hwfp hlp
    (fun e he => by
      have he' : e ∈ levels.val := by simpa [hderef_eq] using he
      exact ⟨(hlev e he').1, (hlev e he').2.1⟩)
    (by rw [hderef_eq]; omega) h1_lt)
  intro ofind hfind
  cases ofind with
  | None =>
    dsimp only
    have hcap_r : 2 * (qLimbs raw + 2 * posQLimbs qm) + 10 < Usize.max := by omega
    apply WP.spec_bind (rounding_apply_spec mode qm raw hwfqm hwfr hcap_r)
    intro nr ⟨hnrv, hnrwf, hnrlc⟩
    rw [q_clone_eq, q_clone_eq]
    simp only [ok_bind]
    apply WP.spec_bind (alloc.vec.Vec.push_spec levels { price := price, cum_raw := raw, prev_rounded := nr } (by omega))
    intro lev1 hlev1
    rw [spec_ok]
    have hmul := rounding_apply_is_multiple (absRounding mode) (absQuantum qm hwfqm) (absQ raw)
    have hnn := rounding_apply_nonneg (absRounding mode) (absQuantum qm hwfqm) hr0
    refine ⟨hnrwf, by rw [hnrv]; exact hnn, by rw [hnrv]; exact hmul, by dsimp only; rw [hstep_mul]; omega, by dsimp only; rw [hlev1]; simp; omega, ?_⟩
    intro e he
    dsimp only at he
    rw [hlev1] at he
    rcases List.mem_append.mp he with h_old | h_new
    · obtain ⟨hpw, hpl, hrw, hrn, hrl, hprw, hpreq, hprl⟩ := hlev e h_old
      exact ⟨hpw, hpl, hrw, hrn, by rw [hstep_mul]; omega, hprw, hpreq, by rw [hstep_mul]; omega⟩
    · simp only [List.mem_singleton] at h_new; subst h_new
      exact ⟨hwfp, hlp, hwfr, hr0, by dsimp only; rw [hstep_mul]; omega, hnrwf, hnrv, by dsimp only; rw [hstep_mul]; omega⟩
  | Some idx =>
    dsimp only at hfind ⊢
    have hilt : idx.val < levels.val.length := by simpa [hderef_eq] using hfind
    rw [vec_index_eq_ok_gen levels idx hilt]
    simp only [ok_bind]
    set pla := levels.val[idx.val]'hilt
    obtain ⟨hpw, hpl, hrw, hrn, hrl, hprw, hpreq, hprl⟩ := hlev pla (List.getElem_mem hilt)
    have hcap_add : 2 * (qLimbs pla.cum_raw + qLimbs raw) + 4 < Usize.max := by omega
    apply WP.spec_bind (q_add_spec pla.cum_raw raw hrw hwfr hcap_add)
    intro nraw ⟨hnrv, hnrwf, hnrlc⟩
    have hnr_lc_i1 : qLimbs nraw ≤ (i + 1) * (6 * B + 2) := by rw [hstep_mul]; omega
    have hcap_rnd : 2 * (qLimbs nraw + 2 * posQLimbs qm) + 10 < Usize.max := by omega
    apply WP.spec_bind (rounding_apply_spec mode qm nraw hwfqm hnrwf hcap_rnd)
    intro nr ⟨hndv, hndwf, hndlc⟩
    have hcap_sub : 2 * (qLimbs nr + qLimbs pla.prev_rounded) + 4 < Usize.max := by omega
    apply WP.spec_bind (q_sub_spec nr pla.prev_rounded hndwf hprw hcap_sub)
    intro delta ⟨hdv, hdwf, hdlc⟩
    rw [vec_index_mut_eq_ok_gen levels idx hilt]
    simp only [ok_bind]
    set lev1 := levels.set idx { pla with cum_raw := nraw }
    have hlen1 : lev1.val.length = levels.val.length := by simp [lev1]
    have hilt1 : idx.val < lev1.val.length := by omega
    change (do
      let (pla2, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fees.PriceLevelAccum) lev1 idx
      let levels2 := index_mut_back1 { pla2 with prev_rounded := nr }
      ok (delta, levels2)) ⦃ _ ⦄
    rw [vec_index_mut_eq_ok_gen lev1 idx hilt1]
    simp only [ok_bind]
    set lev2 := lev1.set idx { (lev1.val[idx.val]'hilt1) with prev_rounded := nr }
    change ok (delta, lev2) ⦃ _ ⦄
    rw [spec_ok]
    have hmono : absQ pla.prev_rounded ≤ absQ nr := by
      rw [hpreq, hndv, hnrv]
      exact rounding_apply_mono (absRounding mode) (absQuantum qm hwfqm) (by linarith)
    obtain ⟨k1, hk1⟩ := rounding_apply_is_multiple (absRounding mode) (absQuantum qm hwfqm) (absQ nraw)
    obtain ⟨k2, hk2⟩ := rounding_apply_is_multiple (absRounding mode) (absQuantum qm hwfqm) (absQ pla.cum_raw)
    have hdmul : ∃ k : ℤ, absQ delta = (k : ℚ) * absPosQ qm :=
      ⟨k1 - k2, by rw [hdv, hndv, hpreq, hk1, hk2]; dsimp only [absQuantum]; push_cast; ring⟩
    refine ⟨hdwf, by rw [hdv]; linarith, hdmul, by dsimp only; omega, by dsimp only; simp [lev2, lev1]; omega, ?_⟩
    intro e he
    dsimp only at he
    obtain ⟨j, hjlen, hjeq⟩ := List.mem_iff_getElem.mp he
    have hjlen0 : j < levels.val.length := by simpa [lev2, lev1] using hjlen
    by_cases hji : j = idx.val
    · have hget : e = { price := pla.price, cum_raw := nraw, prev_rounded := nr } := by
        rw [← hjeq]
        simp only [lev2, lev1, alloc.vec.Vec.set_val_eq, List.getElem_set_self, hji]
      rw [hget]
      exact ⟨hpw, hpl, hnrwf, by rw [hnrv]; linarith, hnr_lc_i1, hndwf, hndv, by dsimp only; omega⟩
    · have hget : e = levels.val[j]'hjlen0 := by
        rw [← hjeq]
        simp only [lev2, lev1, alloc.vec.Vec.set_val_eq]
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      rw [hget]
      obtain ⟨epw, epl, erw, ern, erl, eprw, epreq, eprl⟩ := hlev (levels.val[j]'hjlen0) (List.getElem_mem hjlen0)
      exact ⟨epw, epl, erw, ern, by rw [hstep_mul]; omega, eprw, epreq, by rw [hstep_mul]; omega⟩

/-- **4. Exact prefix-cap refinement of Rust's `exact.fees.eval_cumulative_cap_order_fees`:**
For BOTH `per_price_level_accum = false` (literal per-fill cap) AND `per_price_level_accum = true`
(globally capped per-price accumulation), whenever the extracted Rust evaluator returns `Some out`:
1. `out.val.length = fills.val.length`,
2. Every posted fee `c ∈ out.val` is well-formed, nonnegative, and an integer multiple of `quantum`,
3. For **every execution prefix `j ≤ fills.val.length`**, cumulative collected fees obey the
   published global cumulative cap:
   `∑_{k < j} c_k ≤ R_mode(quantum, ∑_{k < j} quadRaw(rate, q_k, p_k, F))`. -/
theorem eval_cumulative_cap_order_fees_bounded
    (rate : num.Q) (mode : amount.Rounding) (quantum : num.PosQ)
    (per_price : Bool) (fills : Slice fees.FillTerm) (full_payout : num.Q)
    (B : Nat)
    (hwfr : QWF rate) (hwfqm : PosQWF quantum) (hwff : QWF full_payout)
    (hfills_wf : ∀ f ∈ fills.val, FillTermWF f)
    (hflen : fills.val.length < Usize.max)
    (hr_lc : qLimbs rate ≤ B) (hqm_lc : posQLimbs quantum ≤ B)
    (hF_lc : qLimbs full_payout ≤ B)
    (hf_lims : ∀ f ∈ fills.val, qLimbs f.qty ≤ B ∧ qLimbs f.yes_price ≤ B)
    (hcap_lin : (fills.val.length + 2) * (48 * B + 96) < Usize.max) :
    fees.eval_cumulative_cap_order_fees rate mode quantum per_price fills full_payout ⦃ res =>
      match res with
      | .None => True
      | .Some out =>
          0 ≤ absQ rate ∧
          out.val.length = fills.val.length ∧
          (∀ c ∈ out.val, QWF c ∧ 0 ≤ absQ c ∧
            (∃ k : ℤ, absQ c = (k : ℚ) * absPosQ quantum) ∧
            qLimbs c ≤ (fills.val.length + 1) * (6 * B + 2) + 3 * B + 2) ∧
          ∀ j : Nat, j ≤ fills.val.length →
            ((out.val.take j).map absQ).sum ≤
              (absRounding mode).apply (absQuantum quantum hwfqm)
                (((fills.val.take j).map fun f =>
                  quadRaw (absQ rate) (absQ f.qty) (absQ f.yes_price) (absQ full_payout)).sum) ⦄ := by
  unfold fees.eval_cumulative_cap_order_fees
  apply WP.spec_bind (q_is_negative_spec rate hwfr)
  intro b hb
  by_cases hbt : b = true
  · rw [if_pos hbt, spec_ok]; trivial
  · rw [if_neg hbt]
    have hrate_nn : 0 ≤ absQ rate := by by_contra h; push_neg at h; exact hbt (hb.mpr h)
    apply WP.spec_bind q_one_spec
    intro q1 ⟨_, hq1wf, hq1lc⟩
    have hcap0 : (0 + 2) * (48 * B + 96) < Usize.max :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 2 ≤ fills.val.length + 2)) hcap_lin
    have hcap0_lin := (eval_cap_arith 0 B Usize.max hcap0).2
    apply WP.spec_bind (fees_le_q_spec rate q1 hwfr hq1wf (by omega))
    intro b1 hb1
    by_cases hb1t : b1 = true
    · rw [if_pos hb1t]
      apply WP.spec_bind (q_is_positive_spec full_payout hwff)
      intro b2 hb2
      by_cases hb2t : b2 = true
      · rw [if_pos hb2t]
        cases per_price with
        | false =>
          unfold fees.eval_cumulative_capped_fees fees.eval_cumulative_capped_fees_loop
          apply WP.spec_bind q_zero_spec
          intro cr0 ⟨hcr0v, hcr0wf, hcr0lc⟩
          apply loop.spec_decr_nat
            (measure := fun st : alloc.vec.Vec num.Q × num.Q × num.Q × Std.Usize => fills.val.length - st.2.2.2.val)
            (inv := fun st : alloc.vec.Vec num.Q × num.Q × num.Q × Std.Usize =>
              let out := st.1; let cr1 := st.2.1; let cc := st.2.2.1; let i := st.2.2.2
              i.val ≤ fills.val.length ∧ out.val.length = i.val ∧
              QWF cr1 ∧ 0 ≤ absQ cr1 ∧ qLimbs cr1 ≤ i.val * (6 * B + 2) ∧
              absQ cr1 = ((fills.val.take i.val).map fun f =>
                quadRaw (absQ rate) (absQ f.qty) (absQ f.yes_price) (absQ full_payout)).sum ∧
              QWF cc ∧ 0 ≤ absQ cc ∧ (∃ k : ℤ, absQ cc = (k : ℚ) * absPosQ quantum) ∧
              absQ cc = (out.val.map absQ).sum ∧
              absQ cc ≤ (absRounding mode).apply (absQuantum quantum hwfqm) (absQ cr1) ∧
              qLimbs cc ≤ i.val * (6 * B + 2) + 3 * B + 2 ∧
              (∀ c ∈ out.val, QWF c ∧ 0 ≤ absQ c ∧
                (∃ k : ℤ, absQ c = (k : ℚ) * absPosQ quantum) ∧
                qLimbs c ≤ (fills.val.length + 1) * (6 * B + 2) + 3 * B + 2) ∧
              (∀ j : Nat, j ≤ i.val →
                ((out.val.take j).map absQ).sum ≤
                  (absRounding mode).apply (absQuantum quantum hwfqm)
                    (((fills.val.take j).map fun f =>
                      quadRaw (absQ rate) (absQ f.qty) (absQ f.yes_price) (absQ full_payout)).sum)))
          · rintro ⟨out, cr1, cc, i⟩ ⟨hile, hol, hcr1w, hcr1n, hcr1l, hcr1eq, hccw, hccn, hccm, hcceq, hccle, hccl, hout_ok, hpref⟩
            dsimp only at *
            unfold fees.eval_cumulative_capped_fees_loop.body
            by_cases hlt : i < Slice.len fills
            · rw [if_pos hlt]
              have hilt : i.val < fills.val.length := by simpa [Slice.len] using hlt
              have hidx : Slice.index_usize fills i = ok (fills.val[i.val]'hilt) :=
                eq_ok_of_spec_eq (Slice.index_usize_spec fills i (by simpa [Slice.length] using hilt))
              rw [hidx]; simp only [ok_bind]
              set f := fills.val[i.val]'hilt
              have hfwf := hfills_wf f (List.getElem_mem hilt)
              have hflim := hf_lims f (List.getElem_mem hilt)
              have hbig : (i.val + 2) * (48 * B + 96) < Usize.max := by
                have : i.val + 2 ≤ fills.val.length + 2 := by omega
                exact lt_of_le_of_lt (Nat.mul_le_mul_right _ this) hcap_lin
              obtain ⟨hstep_mul, hcap_lin6⟩ := eval_cap_arith i.val B Usize.max hbig
              apply WP.spec_bind (fees_raw_quadratic_fee_spec rate f.qty f.yes_price full_payout
                hwfr hfwf.1 hfwf.2.1 hwff (by omega))
              intro oraw horaw
              cases oraw with
              | None => rw [spec_ok]; trivial
              | Some raw =>
                obtain ⟨hr0, _, hfq0, hfp0, hfpF, hFpos, hrwwf, hrwlc, hrwv⟩ := horaw
                have hraw_nn : 0 ≤ absQ raw := by rw [hrwv]; exact quadRaw_nonneg hr0 hfq0 hfp0 hfpF hFpos
                have hraw_lc : qLimbs raw ≤ 6 * B + 1 := by omega
                simp only [fees.cumulative_step, Aeneas.Std.bind_assoc, ok_bind]
                apply WP.spec_bind (q_add_spec cr1 raw hcr1w hrwwf (by omega))
                intro next_cum ⟨hncv, hncwf, hnclc⟩
                apply WP.spec_bind (rounding_apply_spec mode quantum raw hwfqm hrwwf (by omega))
                intro per_fill ⟨hpfv, hpfwf, hpflc⟩
                apply WP.spec_bind (rounding_apply_spec mode quantum next_cum hwfqm hncwf (by omega))
                intro cap_t ⟨hctv, hctwf, hctlc⟩
                apply WP.spec_bind q_zero_spec
                intro empty ⟨hemp, hempwf, hemplc⟩
                apply WP.spec_bind (q_sub_spec cap_t cc hctwf hccw (by omega))
                intro qd ⟨hqdv, hqdwf, hqdlc⟩
                apply WP.spec_bind (q_max_spec empty qd hempwf hqdwf (by omega))
                intro room ⟨hrmv, hrmwf, hrmlc⟩
                apply WP.spec_bind (q_min_spec per_fill room hpfwf hrmwf (by omega))
                intro posted ⟨hpv, hpwf, hplc⟩
                apply WP.spec_bind (q_add_spec cc posted hccw hpwf (by omega))
                intro cc1 ⟨hcc1v, hcc1wf, _⟩
                apply WP.spec_bind (alloc.vec.Vec.push_spec out posted (by omega))
                intro out1 hout1
                apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
                intro i2 hi2
                have hi2v : i2.val = i.val + 1 := by simpa using hi2
                rw [spec_ok]
                have hpf_nn : 0 ≤ absQ per_fill := by rw [hpfv]; exact rounding_apply_nonneg _ _ hraw_nn
                have hcap_ge_cc : absQ cc ≤ absQ cap_t := by
                  rw [hctv, hncv]
                  exact le_trans hccle (rounding_apply_mono (absRounding mode) (absQuantum quantum hwfqm) (by linarith))
                have hrm_eq : absQ room = absQ cap_t - absQ cc := by
                  rw [hrmv, hemp, hqdv]; exact max_eq_right (by linarith)
                obtain ⟨kct, hkct⟩ := rounding_apply_is_multiple (absRounding mode) (absQuantum quantum hwfqm) (absQ next_cum)
                obtain ⟨kpf, hkpf⟩ := rounding_apply_is_multiple (absRounding mode) (absQuantum quantum hwfqm) (absQ raw)
                obtain ⟨kcc, hkcc⟩ := hccm
                have hrm_mul : ∃ k : ℤ, absQ room = (k : ℚ) * absPosQ quantum :=
                  ⟨kct - kcc, by rw [hrm_eq, hctv, hkct, hkcc]; dsimp only [absQuantum]; push_cast; ring⟩
                have hp_mul : ∃ k : ℤ, absQ posted = (k : ℚ) * absPosQ quantum := by
                  rw [hpv]
                  rcases min_choice (absQ per_fill) (absQ room) with h | h
                  · rw [h]; exact ⟨kpf, by rw [hpfv]; exact hkpf⟩
                  · rw [h]; exact hrm_mul
                have hp_nn : 0 ≤ absQ posted := by rw [hpv]; exact le_min hpf_nn (by linarith)
                have hcc1_le : absQ cc1 ≤ absQ cap_t := by
                  have : absQ posted ≤ absQ room := by rw [hpv]; exact min_le_right _ _
                  linarith
                obtain ⟨kp, hkp⟩ := hp_mul
                have hcc1_mul : ∃ k : ℤ, absQ cc1 = (k : ℚ) * absPosQ quantum :=
                  ⟨kcc + kp, by rw [hcc1v, hkcc, hkp]; push_cast; ring⟩
                have hcc1_lc : qLimbs cc1 ≤ i2.val * (6 * B + 2) + 3 * B + 2 := by
                  have hcop := qLimbs_le_of_nonneg_le_int_mul cc1 cap_t quantum hcc1wf hctwf hwfqm
                    (by linarith) hcc1_le hcc1_mul ⟨kct, by rw [hctv]; exact hkct⟩
                  rw [hi2v, hstep_mul]; omega
                have hposted_lc : qLimbs posted ≤
                    (fills.val.length + 1) * (6 * B + 2) + 3 * B + 2 := by
                  have hpcap : absQ posted ≤ absQ cap_t := by
                    have : absQ posted ≤ absQ room := by rw [hpv]; exact min_le_right _ _
                    rw [hrm_eq] at this
                    linarith
                  have hcop := qLimbs_le_of_nonneg_le_int_mul posted cap_t quantum hpwf hctwf hwfqm
                    hp_nn hpcap ⟨kp, hkp⟩ ⟨kct, by rw [hctv]; exact hkct⟩
                  have hmul := Nat.mul_le_mul_right (6 * B + 2)
                    (show i.val + 1 ≤ fills.val.length + 1 by omega)
                  rw [hstep_mul] at hmul
                  omega
                have htake_f : ((fills.val.take i2.val).map fun g =>
                    quadRaw (absQ rate) (absQ g.qty) (absQ g.yes_price) (absQ full_payout)).sum = absQ next_cum := by
                  rw [hi2v, List.take_succ_eq_append_getElem hilt, List.map_append, List.sum_append]
                  simp only [List.map_singleton, List.sum_singleton]
                  rw [hncv, hcr1eq, hrwv]
                have hout1_sum : (out1.val.map absQ).sum = absQ cc1 := by
                  rw [hout1, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hcc1v, hcceq]
                have hnc_lc_b : qLimbs next_cum ≤ i2.val * (6 * B + 2) := by
                  have h1 : qLimbs next_cum ≤ i.val * (6 * B + 2) + 6 * B + 2 := by omega
                  rw [hi2v, hstep_mul]; exact h1
                refine ⟨⟨by rw [hi2v]; omega, by rw [hout1]; simp [hol, hi2v], hncwf, by linarith,
                  hnc_lc_b, htake_f.symm, hcc1wf, by linarith, hcc1_mul, hout1_sum.symm,
                  by rw [← hctv]; exact hcc1_le, hcc1_lc, ?_, ?_⟩, by rw [hi2v]; omega⟩
                · intro c hc
                  rw [hout1] at hc
                  rcases List.mem_append.mp hc with h1 | h2
                  · exact hout_ok c h1
                  · simp only [List.mem_singleton] at h2; subst h2
                    exact ⟨hpwf, hp_nn, ⟨kp, hkp⟩, hposted_lc⟩
                · intro j hj
                  by_cases hji : j ≤ i.val
                  · have h1 : out1.val.take j = out.val.take j := by
                      rw [hout1, List.take_append_of_le_length (by omega)]
                    rw [h1]; exact hpref j hji
                  · have hjeq : j = i2.val := by rw [hi2v] at hj ⊢; omega
                    rw [hjeq, show out1.val.take i2.val = out1.val from List.take_of_length_le (by rw [hout1]; simp [hol, hi2v]),
                      hout1_sum, htake_f, ← hctv]
                    exact hcc1_le
            · rw [if_neg hlt, spec_ok]
              have heq : i.val = fills.val.length := by
                have hge : ¬ (i.val < fills.val.length) := by simpa [Slice.len] using hlt
                omega
              exact ⟨hrate_nn, by omega, hout_ok, by simpa [heq] using hpref⟩
          · refine ⟨by simp, by simp [alloc.vec.Vec.new], hcr0wf, by rw [hcr0v], by simp [hcr0lc],
              by simp [hcr0v], hcr0wf, by rw [hcr0v], ⟨0, by simp [hcr0v]⟩,
              by simp [alloc.vec.Vec.new, hcr0v], by rw [hcr0v, rounding_apply_zero],
              by simp [hcr0lc], by simp [alloc.vec.Vec.new], ?_⟩
            intro j hj
            have hj0 : j = 0 := by simp at hj; exact hj
            subst hj0; simp [alloc.vec.Vec.new, rounding_apply_zero]
        | true =>
          unfold fees.eval_cumulative_per_price_fees fees.eval_cumulative_per_price_fees_loop
          apply WP.spec_bind q_zero_spec
          intro cr0 ⟨hcr0v, hcr0wf, hcr0lc⟩
          apply loop.spec_decr_nat
            (measure := fun st : alloc.vec.Vec num.Q × alloc.vec.Vec fees.PriceLevelAccum × num.Q × num.Q × Std.Usize =>
              fills.val.length - st.2.2.2.2.val)
            (inv := fun st : alloc.vec.Vec num.Q × alloc.vec.Vec fees.PriceLevelAccum × num.Q × num.Q × Std.Usize =>
              let out := st.1; let levs := st.2.1; let cr1 := st.2.2.1; let cc := st.2.2.2.1; let i := st.2.2.2.2
              i.val ≤ fills.val.length ∧ out.val.length = i.val ∧
              levs.val.length ≤ i.val ∧
              (∀ e ∈ levs.val, PriceLevelInv mode quantum hwfqm B i.val e) ∧
              QWF cr1 ∧ 0 ≤ absQ cr1 ∧ qLimbs cr1 ≤ i.val * (6 * B + 2) ∧
              absQ cr1 = ((fills.val.take i.val).map fun f =>
                quadRaw (absQ rate) (absQ f.qty) (absQ f.yes_price) (absQ full_payout)).sum ∧
              QWF cc ∧ 0 ≤ absQ cc ∧ (∃ k : ℤ, absQ cc = (k : ℚ) * absPosQ quantum) ∧
              absQ cc = (out.val.map absQ).sum ∧
              absQ cc ≤ (absRounding mode).apply (absQuantum quantum hwfqm) (absQ cr1) ∧
              qLimbs cc ≤ i.val * (6 * B + 2) + 3 * B + 2 ∧
              (∀ c ∈ out.val, QWF c ∧ 0 ≤ absQ c ∧
                (∃ k : ℤ, absQ c = (k : ℚ) * absPosQ quantum) ∧
                qLimbs c ≤ (fills.val.length + 1) * (6 * B + 2) + 3 * B + 2) ∧
              (∀ j : Nat, j ≤ i.val →
                ((out.val.take j).map absQ).sum ≤
                  (absRounding mode).apply (absQuantum quantum hwfqm)
                    (((fills.val.take j).map fun f =>
                      quadRaw (absQ rate) (absQ f.qty) (absQ f.yes_price) (absQ full_payout)).sum)))
          · rintro ⟨out, levs, cr1, cc, i⟩ ⟨hile, hol, hlevl, hlevinv, hcr1w, hcr1n, hcr1l, hcr1eq, hccw, hccn, hccm, hcceq, hccle, hccl, hout_ok, hpref⟩
            dsimp only at *
            unfold fees.eval_cumulative_per_price_fees_loop.body
            by_cases hlt : i < Slice.len fills
            · rw [if_pos hlt]
              have hilt : i.val < fills.val.length := by simpa [Slice.len] using hlt
              have hidx : Slice.index_usize fills i = ok (fills.val[i.val]'hilt) :=
                eq_ok_of_spec_eq (Slice.index_usize_spec fills i (by simpa [Slice.length] using hilt))
              rw [hidx]; simp only [ok_bind]
              set f := fills.val[i.val]'hilt
              have hfwf := hfills_wf f (List.getElem_mem hilt)
              have hflim := hf_lims f (List.getElem_mem hilt)
              have hbig : (i.val + 2) * (48 * B + 96) < Usize.max := by
                have : i.val + 2 ≤ fills.val.length + 2 := by omega
                exact lt_of_le_of_lt (Nat.mul_le_mul_right _ this) hcap_lin
              obtain ⟨hstep_mul, hcap_lin6⟩ := eval_cap_arith i.val B Usize.max hbig
              apply WP.spec_bind (fees_raw_quadratic_fee_spec rate f.qty f.yes_price full_payout
                hwfr hfwf.1 hfwf.2.1 hwff (by omega))
              intro oraw horaw
              cases oraw with
              | None => rw [spec_ok]; trivial
              | Some raw =>
                obtain ⟨hr0, _, hfq0, hfp0, hfpF, hFpos, hrwwf, hrwlc, hrwv⟩ := horaw
                have hraw_nn : 0 ≤ absQ raw := by rw [hrwv]; exact quadRaw_nonneg hr0 hfq0 hfp0 hfpF hFpos
                have hraw_lc : qLimbs raw ≤ 6 * B + 1 := by omega
                apply WP.spec_bind (q_add_spec cr1 raw hcr1w hrwwf (by omega))
                intro next_cum ⟨hncv, hncwf, hnclc⟩
                apply WP.spec_bind (fees_step_price_accum_spec levs f.yes_price raw mode quantum
                  B i.val hfwf.2.1 hflim.2 hrwwf hraw_nn hraw_lc hwfqm hqm_lc hlevl (by omega) hlevinv hbig)
                intro ⟨delta, levs1⟩ hstep_res
                dsimp only at hstep_res
                obtain ⟨hdwf, hdnn, ⟨kd, hkd⟩, hdlc, hlev1l, hlev1inv⟩ := hstep_res
                apply WP.spec_bind (rounding_apply_spec mode quantum next_cum hwfqm hncwf (by omega))
                intro cap_t ⟨hctv, hctwf, hctlc⟩
                apply WP.spec_bind (q_sub_spec cap_t cc hctwf hccw (by omega))
                intro qd ⟨hqdv, hqdwf, hqdlc⟩
                apply WP.spec_bind (q_max_spec cr0 qd hcr0wf hqdwf (by omega))
                intro room ⟨hrmv, hrmwf, hrmlc⟩
                have hrm_lc_b : qLimbs room ≤ qLimbs qd := le_trans hrmlc (max_le (by omega) (le_refl _))
                apply WP.spec_bind (q_min_spec delta room hdwf hrmwf (by omega))
                intro posted ⟨hpv, hpwf, hplc⟩
                have hrm_bound : qLimbs room ≤ 2 * ((i.val + 1) * (6 * B + 2)) + 10 * B + 12 := by
                  rw [hstep_mul]; omega
                have hp_lc_b : qLimbs posted ≤ 2 * ((i.val + 1) * (6 * B + 2)) + 10 * B + 12 :=
                  le_trans hplc (max_le (by omega) hrm_bound)
                apply WP.spec_bind (q_add_spec cc posted hccw hpwf (by omega))
                intro cc1 ⟨hcc1v, hcc1wf, _⟩
                apply WP.spec_bind (alloc.vec.Vec.push_spec out posted (by omega))
                intro out1 hout1
                apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
                intro i2 hi2
                have hi2v : i2.val = i.val + 1 := by simpa using hi2
                rw [spec_ok]
                have hcap_ge_cc : absQ cc ≤ absQ cap_t := by
                  rw [hctv, hncv]
                  exact le_trans hccle (rounding_apply_mono (absRounding mode) (absQuantum quantum hwfqm) (by linarith))
                have hrm_eq : absQ room = absQ cap_t - absQ cc := by
                  rw [hrmv, hcr0v, hqdv]; exact max_eq_right (by linarith)
                obtain ⟨kct, hkct⟩ := rounding_apply_is_multiple (absRounding mode) (absQuantum quantum hwfqm) (absQ next_cum)
                obtain ⟨kcc, hkcc⟩ := hccm
                have hrm_mul : ∃ k : ℤ, absQ room = (k : ℚ) * absPosQ quantum :=
                  ⟨kct - kcc, by rw [hrm_eq, hctv, hkct, hkcc]; dsimp only [absQuantum]; push_cast; ring⟩
                have hp_mul : ∃ k : ℤ, absQ posted = (k : ℚ) * absPosQ quantum := by
                  rw [hpv]
                  rcases min_choice (absQ delta) (absQ room) with h | h
                  · rw [h]; exact ⟨kd, hkd⟩
                  · rw [h]; exact hrm_mul
                have hp_nn : 0 ≤ absQ posted := by rw [hpv]; exact le_min hdnn (by linarith)
                have hcc1_le : absQ cc1 ≤ absQ cap_t := by
                  have : absQ posted ≤ absQ room := by rw [hpv]; exact min_le_right _ _
                  linarith
                obtain ⟨kp, hkp⟩ := hp_mul
                have hcc1_mul : ∃ k : ℤ, absQ cc1 = (k : ℚ) * absPosQ quantum :=
                  ⟨kcc + kp, by rw [hcc1v, hkcc, hkp]; push_cast; ring⟩
                have hcc1_lc : qLimbs cc1 ≤ i2.val * (6 * B + 2) + 3 * B + 2 := by
                  have hcop := qLimbs_le_of_nonneg_le_int_mul cc1 cap_t quantum hcc1wf hctwf hwfqm
                    (by linarith) hcc1_le hcc1_mul ⟨kct, by rw [hctv]; exact hkct⟩
                  rw [hi2v, hstep_mul]; omega
                have hposted_lc : qLimbs posted ≤
                    (fills.val.length + 1) * (6 * B + 2) + 3 * B + 2 := by
                  have hpcap : absQ posted ≤ absQ cap_t := by
                    have : absQ posted ≤ absQ room := by rw [hpv]; exact min_le_right _ _
                    rw [hrm_eq] at this
                    linarith
                  have hcop := qLimbs_le_of_nonneg_le_int_mul posted cap_t quantum hpwf hctwf hwfqm
                    hp_nn hpcap ⟨kp, hkp⟩ ⟨kct, by rw [hctv]; exact hkct⟩
                  have hmul := Nat.mul_le_mul_right (6 * B + 2)
                    (show i.val + 1 ≤ fills.val.length + 1 by omega)
                  rw [hstep_mul] at hmul
                  omega
                have htake_f : ((fills.val.take i2.val).map fun g =>
                    quadRaw (absQ rate) (absQ g.qty) (absQ g.yes_price) (absQ full_payout)).sum = absQ next_cum := by
                  rw [hi2v, List.take_succ_eq_append_getElem hilt, List.map_append, List.sum_append]
                  simp only [List.map_singleton, List.sum_singleton]
                  rw [hncv, hcr1eq, hrwv]
                have hout1_sum : (out1.val.map absQ).sum = absQ cc1 := by
                  rw [hout1, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hcc1v, hcceq]
                have hnc_lc_b : qLimbs next_cum ≤ i2.val * (6 * B + 2) := by
                  have h1 : qLimbs next_cum ≤ i.val * (6 * B + 2) + 6 * B + 2 := by omega
                  rw [hi2v, hstep_mul]; exact h1
                refine ⟨⟨by rw [hi2v]; omega, by rw [hout1]; simp [hol, hi2v], by rw [hi2v]; omega,
                  by simpa [hi2v] using hlev1inv, hncwf, by linarith,
                  hnc_lc_b, htake_f.symm, hcc1wf, by linarith, hcc1_mul, hout1_sum.symm,
                  by rw [← hctv]; exact hcc1_le, hcc1_lc, ?_, ?_⟩, by rw [hi2v]; omega⟩
                · intro c hc
                  rw [hout1] at hc
                  rcases List.mem_append.mp hc with h1 | h2
                  · exact hout_ok c h1
                  · simp only [List.mem_singleton] at h2; subst h2
                    exact ⟨hpwf, hp_nn, ⟨kp, hkp⟩, hposted_lc⟩
                · intro j hj
                  by_cases hji : j ≤ i.val
                  · have h1 : out1.val.take j = out.val.take j := by
                      rw [hout1, List.take_append_of_le_length (by omega)]
                    rw [h1]; exact hpref j hji
                  · have hjeq : j = i2.val := by rw [hi2v] at hj ⊢; omega
                    rw [hjeq, show out1.val.take i2.val = out1.val from List.take_of_length_le (by rw [hout1]; simp [hol, hi2v]),
                      hout1_sum, htake_f, ← hctv]
                    exact hcc1_le
            · rw [if_neg hlt, spec_ok]
              have heq : i.val = fills.val.length := by
                have hge : ¬ (i.val < fills.val.length) := by simpa [Slice.len] using hlt
                omega
              exact ⟨hrate_nn, by omega, hout_ok, by simpa [heq] using hpref⟩
          · refine ⟨by simp, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new],
              by simp [alloc.vec.Vec.new], hcr0wf, by rw [hcr0v], by simp [hcr0lc],
              by simp [hcr0v], hcr0wf, by rw [hcr0v], ⟨0, by simp [hcr0v]⟩,
              by simp [alloc.vec.Vec.new, hcr0v], by rw [hcr0v, rounding_apply_zero],
              by simp [hcr0lc], by simp [alloc.vec.Vec.new], ?_⟩
            intro j hj
            have hj0 : j = 0 := by simp at hj; exact hj
            subst hj0; simp [alloc.vec.Vec.new, rounding_apply_zero]
      · rw [if_neg hb2t, spec_ok]; trivial
    · rw [if_neg hb1t, spec_ok]; trivial


/-- The original prefix-cap interface, obtained without discarding the stronger
resource theorem needed when a posting checker subsequently uses an evaluated fee. -/
theorem eval_cumulative_cap_order_fees_prefix_bounded
    (rate : num.Q) (mode : amount.Rounding) (quantum : num.PosQ)
    (per_price : Bool) (fills : Slice fees.FillTerm) (full_payout : num.Q)
    (hwfr : QWF rate) (hwfqm : PosQWF quantum) (hwff : QWF full_payout)
    (hfills_wf : ∀ f ∈ fills.val, FillTermWF f)
    (hcap : EvalCumulativeLimbsOk rate quantum fills full_payout) :
    fees.eval_cumulative_cap_order_fees rate mode quantum per_price fills full_payout ⦃ res =>
      match res with
      | .None => True
      | .Some out =>
          0 ≤ absQ rate ∧
          out.val.length = fills.val.length ∧
          (∀ c ∈ out.val, QWF c ∧ 0 ≤ absQ c ∧ ∃ k : ℤ, absQ c = (k : ℚ) * absPosQ quantum) ∧
          ∀ j : Nat, j ≤ fills.val.length →
            ((out.val.take j).map absQ).sum ≤
              (absRounding mode).apply (absQuantum quantum hwfqm)
                (((fills.val.take j).map fun f =>
                  quadRaw (absQ rate) (absQ f.qty) (absQ f.yes_price) (absQ full_payout)).sum) ⦄ := by
  obtain ⟨B, hflen, hr_lc, hqm_lc, hF_lc, hf_lims, hcap_lin⟩ := hcap
  refine spec_mono (eval_cumulative_cap_order_fees_bounded rate mode quantum per_price
    fills full_payout B hwfr hwfqm hwff hfills_wf hflen hr_lc hqm_lc hF_lc hf_lims hcap_lin) ?_
  intro result hresult
  cases result with
  | None => trivial
  | Some out =>
    obtain ⟨hr, hlen, hfees, hprefix⟩ := hresult
    exact ⟨hr, hlen, fun c hc => ⟨(hfees c hc).1, (hfees c hc).2.1, (hfees c hc).2.2.1⟩, hprefix⟩


/-- **End-to-end PMUS execution-prefix corollary (`eval_cumulative_cap_feeds_binary_order_debit`):**
Connects extracted `exact.fees.eval_cumulative_cap_order_fees` (both `per_price = false` and
globally capped `true`) interleaved with arbitrary zero-fee maker fills straight into
`binary_order_debit_sound`: at **every execution prefix `j ≤ all.length`**, total balance-aligned
cash consumed (`alignedDebitSum`) is `≤ absQ bound`. -/
theorem eval_cumulative_cap_feeds_binary_order_debit
    (order : funding.OrderSpec) (full_payout : num.Q) (grid : num.PosQ)
    (schedules : Slice fees.FeeSchedule)
    (rate reb : num.Q) (mode : amount.Rounding) (quantum : num.PosQ)
    (per_price : Bool) (takerFills : Slice fees.FillTerm)
    (all : List (Bool × (ℕ × ℚ))) (bound : num.Q) (out : alloc.vec.Vec num.Q)
    (hord : OrderSpecWF order) (hfp : QWF full_payout) (hgrid : PosQWF grid)
    (hrwf : QWF rate) (hqmwf : PosQWF quantum) (hrebwf : QWF reb)
    (hsched_eq : schedules.val = [.QuadraticCumulative rate mode quantum reb])
    (htwf : ∀ f ∈ takerFills.val, FillTermWF f)
    (hcap_ord : OrderDebitLimbsOk order full_payout schedules grid)
    (hcap_eval : EvalCumulativeLimbsOk rate quantum takerFills full_payout)
    (hadm : AdmissibleFills order (absQ full_payout) (all.map Prod.snd))
    (htmatch : List.Forall₂
      (fun (ft : fees.FillTerm) (x : Bool × (ℕ × ℚ)) =>
        absQ ft.qty = (x.2.1 : ℚ) * absPosQ order.least_fill ∧ absQ ft.yes_price = x.2.2)
      takerFills.val (all.filter Prod.fst))
    (hdebit : funding.binary_order_debit order full_payout schedules grid = ok (.Some bound))
    (heval : fees.eval_cumulative_cap_order_fees rate mode quantum per_price takerFills full_payout = ok (.Some out)) :
    let allFees := interleaveMakerZeroFees all (out.val.map absQ)
    ∀ j : Nat, j ≤ all.length →
      alignedDebitSum order.side (absPosQ order.least_fill) (absQ full_payout)
        (absQuantum grid hgrid) ((all.take j).map Prod.snd) (allFees.take j) ≤ absQ bound := by
  have hsched_wf : ∀ s ∈ schedules.val, FeeScheduleWF s := by
    intro s hs; rw [hsched_eq, List.mem_singleton] at hs; subst hs; exact ⟨hrwf, hqmwf, hrebwf⟩
  have hmem_s : fees.FeeSchedule.QuadraticCumulative rate mode quantum reb ∈ schedules.val := by
    rw [hsched_eq]; exact List.mem_singleton.mpr rfl
  have hsound := post_of_eq_ok
    (binary_order_debit_sound order full_payout schedules grid hord hfp hsched_wf hgrid hcap_ord) hdebit
  have hev := post_of_eq_ok
    (eval_cumulative_cap_order_fees_prefix_bounded rate mode quantum per_price takerFills
      full_payout hrwf hqmwf hfp htwf hcap_eval) heval
  obtain ⟨hr0, hout_len, hout_ok, hout_cap⟩ := hev
  have htlen : (out.val.map absQ).length = (all.filter Prod.fst).length := by
    rw [List.length_map, hout_len, htmatch.length_eq]
  have hinter := pmus_mixed_taker_maker_interleave_bounded (absRounding mode) (absQuantum quantum hqmwf)
    (absQ rate) (absPosQ order.least_fill) (absQ full_payout) all (out.val.map absQ) htlen
    (fun c hc => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc; exact (hout_ok q hq).2.2)
    (fun k hk => by
      have hk' : k ≤ takerFills.val.length := by rw [htmatch.length_eq]; exact hk
      have h := hout_cap k hk'
      have hsum_eq := quadRaw_sum_eq_of_forall2 (absQ rate) (absPosQ order.least_fill) (absQ full_payout)
        (takerFills.val.take k) ((all.filter Prod.fst).take k) (forall2_take htmatch k)
      rw [hsum_eq] at h
      rw [← List.map_take]
      exact h)
  dsimp only
  intro j hj
  have hvc := hsound.2 (.QuadraticCumulative rate mode quantum reb) hmem_s
    ((all.take j).map Prod.snd) (admissibleFills_take order hord (absQ full_payout) all j hadm)
  have hlen_p : ((interleaveMakerZeroFees all (out.val.map absQ)).take j).length =
      ((all.take j).map Prod.snd).length := by
    rw [List.length_take, hinter.1, List.length_map, List.length_take]
  have hlen_r : (takerRates (absQ rate) (all.take j)).length = ((all.take j).map Prod.snd).length := by
    unfold takerRates; rw [List.length_map, List.length_map]
  have hrts_j : ∀ r ∈ takerRates (absQ rate) (all.take j), 0 ≤ r ∧ r ≤ absQ rate := by
    intro r hr
    unfold takerRates at hr
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
    cases x.1 with
    | false => exact ⟨le_refl 0, hr0⟩
    | true => exact ⟨hr0, le_refl _⟩
  have hmul_j : ∀ c ∈ (interleaveMakerZeroFees all (out.val.map absQ)).take j,
      ∃ k : ℤ, c = (k : ℚ) * absPosQ quantum :=
    fun c hc => hinter.2.1 c (List.mem_of_mem_take hc)
  have hcap_j := hinter.2.2 j hj
  exact venueCashOut_quadCum_apply hvc hqmwf
    (takerRates (absQ rate) (all.take j))
    ((interleaveMakerZeroFees all (out.val.map absQ)).take j)
    hlen_r hlen_p hrts_j hmul_j hcap_j

end Funding
end Realization
end SemArb
