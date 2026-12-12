import SemArb.Realization.NumbersQ
import SemArb.World.BoundedLogEnclosure

/-! # Refinement of the extracted fixed-denominator log recurrence -/
set_option autoImplicit false
namespace SemArb.Realization.Logarithm

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.World.LogTicks

theorem ceil_spec (a : num.Mag) (d : num.PosMag) (ha : MagWF a) (hd : PosMagWF d)
    (cap : max (limbCount a) (limbCount d.mag) + 2 < Usize.max) :
    logarithm.ceil_div_mag a d ⦃ b => absMag b = up (absMag a) (absPosMag d) ∧
      MagWF b ∧ limbCount b ≤ limbCount a + 1 ⦄ := by
  unfold logarithm.ceil_div_mag
  apply WP.spec_bind (mag_div_rem_spec a d ha hd cap)
  intro p ⟨hq,hr,hl,_,_,hv,hm⟩
  apply WP.spec_bind (mag_is_zero_spec p.rem hr)
  intro b hb
  unfold up
  rw [← hm]
  by_cases hc : b = true
  · rw [ite_eq_left hc, ite_eq_left (hb.mp hc), spec_ok]
    exact ⟨hv,hq,by omega⟩
  · rw [ite_eq_right hc, ite_eq_right (mt hb.mpr hc)]
    apply WP.spec_bind mag_one_spec
    intro m ⟨h,_,l⟩
    refine spec_mono (mag_add_spec p.quot m (by omega)) ?_
    intro r ⟨h1,h2,h3⟩
    refine ⟨by rw [h1,hv,h], h2, ?_⟩
    have : 0 < limbCount a := by
      have hrem : absMag p.rem ≠ 0 := fun h => hc (hb.mpr h)
      have hlt := absMag_lt_pow_limbCount p.rem
      by_contra! h0
      rw [show limbCount p.rem = 0 by omega, pow_zero] at hlt
      omega
    omega

theorem scale_spec (t : Std.U64) (hc : 2 * t.val + 8 < Usize.max) :
    logarithm.tick_scale t ⦃ s => absPosMag s = scale t.val ∧ PosMagWF s ∧
      limbCount s.mag ≤ 2 * t.val + 2 ⦄ := by
  unfold logarithm.tick_scale
  apply WP.spec_bind (mag_from_u64_spec 1073741823#u64)
  intro m ⟨hm,_,ml⟩
  apply WP.spec_bind (posMag_after_spec m (by omega))
  intro s ⟨hv,hw,hl⟩
  apply WP.spec_bind (mag_from_u64_spec 15#u64)
  intro f ⟨hf,_,fl⟩
  apply WP.spec_bind (posMag_after_spec f (by omega))
  intro a ⟨av,aw,al⟩
  have ax : absPosMag a = 16 := by rw [av,hf]; rfl
  unfold logarithm.tick_scale_loop
  apply loop.spec_decr_nat
    (measure := fun st : num.PosMag × Std.U64 => t.val - st.2.val)
    (inv := fun st : num.PosMag × Std.U64 => st.2.val ≤ t.val ∧
      absPosMag st.1 = scale st.2.val ∧ PosMagWF st.1 ∧ limbCount st.1.mag ≤ 2*st.2.val+2)
  · rintro ⟨x,i⟩ ⟨hi, val, wf, limbs⟩
    dsimp only at *
    unfold logarithm.tick_scale_loop.body
    by_cases h : i < t
    · rw [ite_eq_left h]
      apply WP.spec_bind (posMag_mul_spec x a wf aw (by omega))
      intro y ⟨yv,yw,yl⟩
      apply WP.spec_bind (U64.add_spec (x := i) (y := 1#u64) (by scalar_tac))
      intro j hj
      have hji : j.val = i.val + 1 := by simpa using hj
      rw [spec_ok]
      dsimp only
      exact ⟨⟨by scalar_tac, by rw [yv,val,ax,hji]; simp [scale,pow_succ,mul_assoc],
        yw,by omega⟩, by scalar_tac⟩
    · rw [ite_eq_right h, spec_ok]
      have he : i.val = t.val := by scalar_tac
      rw [he] at val limbs
      exact ⟨val,wf,limbs⟩
  · refine ⟨Nat.zero_le _, ?_, hw, ?_⟩
    · change absPosMag s = scale 0
      rw [hv,hm]; rfl
    · change limbCount s.mag ≤ 2*0+2
      omega

private theorem fits {s : num.PosMag} {a : num.Mag} (hs : PosMagWF s) (hw : MagWF a)
    (ha : value (absPosMag s) (absMag a) ≤ 1/2) : limbCount a ≤ limbCount s.mag := by
  have hp : 0 < (absPosMag s : ℚ) := by exact_mod_cast hs.2
  unfold value at ha
  rw [div_le_iff₀ hp] at ha
  apply limbCount_le_of_le hw
  change absMag a ≤ absPosMag s
  exact_mod_cast (show (absMag a : ℚ) ≤ absPosMag s by linarith)


theorem recurrence (t : Std.U64) (s : num.PosMag) (l h pl ph zero : num.Mag)
    (odd : num.PosMag) (two : num.Mag) (z : ℚ) (hz : 0 ≤ z)
    (sw : PosMagWF s) (ss : absPosMag s = scale t.val)
    (lw : MagWF l) (hw : MagWF h) (pw : MagWF pl) (qw : MagWF ph)
    (zw : MagWF zero) (zv : absMag zero = 0) (zl : limbCount zero = 0)
    (ow : PosMagWF odd) (ov : absPosMag odd = 1) (ol : limbCount odd.mag = 1)
    (tv : absMag two = 2) (tl : limbCount two ≤ 1)
    (sq : Square (absPosMag s) z (absMag l) (absMag h))
    (st : State (absPosMag s) z 0 (absMag pl) (absMag ph) 0 0)
    (cap : 4 * (limbCount s.mag + t.val) + 16 < Usize.max) :
    logarithm.bounded_log_ge_one_loop t s l h pl ph zero zero odd two 0#u64 ⦃ result =>
      let p := result.1; let a := result.2.1; let b := result.2.2
      MagWF p ∧ MagWF a ∧ MagWF b ∧ limbCount p ≤ limbCount s.mag ∧
      limbCount a ≤ limbCount s.mag + 2*t.val ∧ limbCount b ≤ limbCount s.mag + 2*t.val ∧
      ∃ low, State (absPosMag s) z t.val low (absMag p) (absMag a) (absMag b) ⦄ := by
  have hs : 65536 ≤ absPosMag s := ss.symm ▸ scale_large t.val
  have sl := fits sw lw (sq.low.trans (sq.high.trans (sq.small.trans (by norm_num))))
  have sh := fits sw hw (sq.small.trans (by norm_num))
  unfold logarithm.bounded_log_ge_one_loop
  apply loop.spec_decr_nat
    (measure := fun st : num.Mag × num.Mag × num.Mag × num.Mag × num.PosMag × Std.U64 =>
      t.val - st.2.2.2.2.2.val)
    (inv := fun st : num.Mag × num.Mag × num.Mag × num.Mag × num.PosMag × Std.U64 =>
      let x := st.1; let y := st.2.1; let a := st.2.2.1; let b := st.2.2.2.1
      let o := st.2.2.2.2.1; let i := st.2.2.2.2.2.val
      i ≤ t.val ∧ MagWF x ∧ MagWF y ∧ MagWF a ∧ MagWF b ∧ PosMagWF o ∧
      absPosMag o = 2*i+1 ∧ limbCount o.mag ≤ i+1 ∧
      limbCount a ≤ limbCount s.mag + 2*i ∧ limbCount b ≤ limbCount s.mag + 2*i ∧
      State (absPosMag s) z i (absMag x) (absMag y) (absMag a) (absMag b))
  · rintro ⟨x,y,a,b,o,i⟩ ⟨hi,xw,yw,aw,bw,ow',ov',ol',al,bl,state⟩
    dsimp only at *
    have xl := fits sw xw (state.low.trans (state.high.trans state.small))
    have yl := fits sw yw state.small
    unfold logarithm.bounded_log_ge_one_loop.body
    by_cases hlt : i < t
    · rw [ite_eq_left hlt]
      apply WP.spec_bind (mag_div_rem_spec x o xw ow' (by omega))
      intro u ⟨uw,_,ul,_,_,uv,_⟩
      apply WP.spec_bind (ceil_spec y o yw ow' (by omega))
      intro v ⟨vv,_,vl⟩
      apply WP.spec_bind (mag_add_spec a u.quot (by omega))
      intro r ⟨rv,rw',rl⟩
      apply WP.spec_bind (mag_add_spec b v (by omega))
      intro q ⟨qv,qw',ql⟩
      apply WP.spec_bind (mag_mul_spec x l xw lw (by omega))
      intro m ⟨mv,mw,ml⟩
      apply WP.spec_bind (mag_div_rem_spec m s mw sw (by omega))
      intro f ⟨fw,_,_,_,_,fv,_⟩
      apply WP.spec_bind (mag_mul_spec y h yw hw (by omega))
      intro p ⟨pv,pw',pll⟩
      apply WP.spec_bind (ceil_spec p s pw' sw (by omega))
      intro g ⟨gv,gw,_⟩
      apply WP.spec_bind (posMag_plus_spec o two ow' (by omega))
      intro k ⟨kv,kw,kl⟩
      apply WP.spec_bind (U64.add_spec (x := i) (y := 1#u64) (by scalar_tac))
      intro j hj
      have hji : j.val = i.val + 1 := by simpa using hj
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by scalar_tac,fw,gw,rw',qw',kw,by omega,by omega,by omega,by omega,?_⟩,
        by scalar_tac⟩
      rw [hji,fv,mv,gv,pv,rv,qv,uv,vv,ov']
      exact step hs hz sq state
    · rw [ite_eq_right hlt, spec_ok]
      have he : i.val = t.val := by scalar_tac
      rw [he] at al bl state
      exact ⟨yw,aw,bw,yl,al,bl,_,state⟩
  · dsimp only
    exact ⟨Nat.zero_le _,pw,qw,zw,zw,ow,ov,by omega,by omega,by omega,by rw [zv]; exact st⟩


private theorem round_up_spec (dr : num.DivRem) (d n : ℕ) (b : Bool)
    (hb : b = true ↔ absMag dr.rem = 0) (hw : MagWF dr.quot)
    (hv : absMag dr.quot = n / d) (hr : absMag dr.rem = n % d)
    (cap : limbCount dr.quot + 2 < Usize.max) :
    (if b then num.Mag.Insts.CoreCloneClone.clone dr.quot else do
      let m ← num.Mag.one
      num.Mag.add dr.quot m) ⦃ r => absMag r = up n d ∧ MagWF r ∧
        limbCount r ≤ limbCount dr.quot + 2 ⦄ := by
  unfold up
  rw [← hr]
  by_cases hc : b = true
  · rw [ite_eq_left hc, ite_eq_left (hb.mp hc), mag_clone_eq, spec_ok]
    exact ⟨hv,hw,by omega⟩
  · rw [ite_eq_right hc, ite_eq_right (mt hb.mpr hc)]
    apply WP.spec_bind mag_one_spec
    intro m ⟨h,_,l⟩
    refine spec_mono (mag_add_spec dr.quot m (by omega)) ?_
    intro r ⟨h1,h2,h3⟩
    exact ⟨by rw [h1,hv,h], h2, by omega⟩

def TickSpec (x : ℚ) (n : ℕ) (iv : logarithm.LogInterval) : Prop :=
  QWF iv.lower ∧ QWF iv.upper ∧
  (absQ iv.lower : ℝ) ≤ Real.log (x : ℝ) ∧ Real.log (x : ℝ) ≤ (absQ iv.upper : ℝ) ∧
  absQ iv.upper - absQ iv.lower ≤ error n ∧
  qLimbs iv.lower ≤ 8*n+16 ∧ qLimbs iv.upper ≤ 8*n+16

private theorem zero_result (q : num.Q) (n : ℕ) (hw : QWF q) (hv : absQ q = 0)
    (hl : qLimbs q = 0) : TickSpec 1 n ⟨q,q⟩ := by
  simp [TickSpec, hw, hv, hl, (error_pos n).le]

set_option maxHeartbeats 3000000 in
theorem ge_one_spec (x : num.PosQ) (t : Std.U64) (B : ℕ) (hw : PosQWF x)
    (hl : posQLimbs x ≤ B) (hx : 1 ≤ absPosQ x) (hx2 : absPosQ x ≤ 2)
    (hc : 32 * (B + t.val + 2) < Usize.max) :
    logarithm.bounded_log_ge_one x t ⦃ r => match r with
      | .None => False
      | .Some iv => TickSpec (absPosQ x) t.val iv ⦄ := by
  have nl : limbCount x.numer.mag ≤ B := (le_max_left _ _).trans hl
  have dl : limbCount x.denom.mag ≤ B := (le_max_right _ _).trans hl
  have dp : 0 < (absPosMag x.denom : ℚ) := by exact_mod_cast hw.2.1.2
  have hd : absMag x.denom.mag ≤ absMag x.numer.mag := by
    change absPosMag x.denom ≤ absPosMag x.numer
    have h : (absPosMag x.denom : ℚ) ≤ absPosMag x.numer := by
      have hx' := hx; unfold absPosQ at hx'; rw [le_div_iff₀ dp,one_mul] at hx'; exact hx'
    exact_mod_cast h
  let z := (absPosQ x - 1)/(absPosQ x + 1)
  have zp : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have z3 : z ≤ 1/3 := by unfold z; rw [div_le_iff₀ (by linarith : 0 < absPosQ x + 1)]; linarith
  unfold logarithm.bounded_log_ge_one
  simp only [num.PosQ.impl.numer, num.PosQ.impl.denom, num.PosMag.as_mag, ok_bind]
  apply WP.spec_bind (mag_minus_spec x.numer.mag x.denom.mag (by omega))
  intro op ho
  cases op with
  | none => exact False.elim ((not_lt_of_ge hd) ho)
  | some diff =>
    rcases ho with ⟨_,dv,dw,dl'⟩
    apply WP.spec_bind (mag_is_zero_spec diff dw)
    intro b hb
    by_cases he : b = true
    · rw [ite_eq_left he]
      apply WP.spec_bind q_zero_spec
      intro q ⟨qv,qw,ql⟩
      have hx1 : absPosQ x = 1 := by
        have := hb.mp he
        have h : absPosMag x.numer = absPosMag x.denom := by unfold absPosMag; omega
        unfold absPosQ; rw [h,div_self dp.ne']
      rw [spec_ok,hx1]; exact zero_result q _ qw qv ql
    rw [ite_eq_right he]
    apply WP.spec_bind (posMag_plus_spec x.numer x.denom.mag hw.1 (by omega))
    intro nd ⟨ndv,ndw,ndl⟩
    apply WP.spec_bind (scale_spec t (by omega))
    intro s ⟨ss,sw,sl⟩
    have sp : 0 < (absPosMag s : ℚ) := by exact_mod_cast sw.2
    apply WP.spec_bind (mag_mul_spec diff s.mag dw sw.1 (by omega))
    intro m ⟨mv,mw,ml⟩
    have mz : z = value (absPosMag s) (absMag m) / (absPosMag nd : ℚ) := by
      have dn : absPosMag x.denom ≤ absPosMag x.numer := hd
      change absMag diff = absPosMag x.numer - absPosMag x.denom at dv
      change absMag m = absMag diff * absPosMag s at mv
      change absPosMag nd = absPosMag x.numer + absPosMag x.denom at ndv
      unfold z value absPosQ
      rw [mv, dv, ndv, Nat.cast_mul, Nat.cast_sub dn, Nat.cast_add, mul_div_cancel_right₀ _ sp.ne']
      field_simp
    apply WP.spec_bind (mag_div_rem_spec m nd mw ndw (by omega))
    intro dr ⟨qw,rw',ql,_,_,qv,rv⟩
    apply WP.spec_bind (mag_is_zero_spec dr.rem rw')
    intro c ch
    apply WP.spec_bind (round_up_spec dr (absPosMag nd) (absMag m) c ch qw qv rv (by omega))
    intro u ⟨uv,uw,ul⟩
    apply WP.spec_bind (mag_mul_spec dr.quot dr.quot qw qw (by omega))
    intro f ⟨fv,fw,fl⟩
    apply WP.spec_bind (mag_div_rem_spec f s fw sw (by omega))
    intro fr ⟨lw,_,_,_,_,lv,_⟩
    apply WP.spec_bind (mag_mul_spec u u uw uw (by omega))
    intro g ⟨gv,gw,gl⟩
    apply WP.spec_bind (ceil_spec g s gw sw (by omega))
    intro h ⟨hv,hw',hl'⟩
    have hi := initial (ss.symm ▸ scale_large t.val) ndw.2 z mz z3
    have state : State (absPosMag s) z 0 (absMag dr.quot) (absMag u) 0 0 := by
      rw [qv,uv]; exact hi.1
    have sq : Square (absPosMag s) z (absMag fr.quot) (absMag h) := by
      rw [lv,fv,hv,gv,qv,uv]; exact hi.2
    have sh : absMag h < absMag s.mag := by
      have small := sq.small
      unfold value at small
      rw [div_le_iff₀ sp] at small
      change absMag h < absPosMag s
      exact_mod_cast (show (absMag h : ℚ) < absPosMag s by linarith)
    apply WP.spec_bind (mag_minus_spec s.mag h (by omega))
    intro rem hrem
    cases rem with
    | none => exact False.elim ((not_lt_of_ge sh.le) hrem)
    | some rem =>
      rcases hrem with ⟨_,remv,remw,reml⟩
      apply WP.spec_bind (posMag_from_mag_spec rem remw)
      intro den denn
      cases den with
      | none => change absMag rem = 0 at denn; omega
      | some d =>
        rcases denn with ⟨dv',dw',dl''⟩
        apply WP.spec_bind mag_zero_spec
        intro zero ⟨zv,zw,zl⟩
        apply WP.spec_bind posMag_one_spec
        intro odd ⟨ov,ow,ol⟩
        apply WP.spec_bind (mag_from_u64_spec 2#u64)
        intro two ⟨tv,_,tl⟩
        apply WP.spec_bind (recurrence t s fr.quot h dr.quot u zero odd two z zp sw ss lw hw'
          qw uw zw zv zl ow ov ol (by simpa using tv) tl sq state (by omega))
        rintro ⟨p,a,b'⟩ ⟨pw,aw,bw,pl,al,bl,st⟩
        dsimp only at *
        apply WP.spec_bind (mag_add_spec p p (by omega))
        intro pp ⟨ppv,ppw,ppl⟩
        apply WP.spec_bind (mag_mul_spec pp s.mag ppw sw.1 (by omega))
        intro num' ⟨nv,nw,nl'⟩
        apply WP.spec_bind (ceil_spec num' d nw dw' (by omega))
        intro tail ⟨tv',_,tl'⟩
        apply WP.spec_bind (mag_add_spec a a (by omega))
        intro lo ⟨lov,low,lol⟩
        apply WP.spec_bind (mag_add_spec b' b' (by omega))
        intro bb ⟨bbv,_,bbl⟩
        apply WP.spec_bind (mag_add_spec bb tail (by omega))
        intro upper ⟨upv,upw,upl⟩
        rw [posMag_clone_eq]; simp only [ok_bind]
        apply WP.spec_bind (q_from_ratio_spec .Pos lo s low sw (by omega))
        intro lq ⟨lqv,lqw,lql⟩
        apply WP.spec_bind (q_from_ratio_spec .Pos upper s upw sw (by omega))
        intro uq ⟨uqv,uqw,uql⟩
        rw [spec_ok]
        have H := finish ss hx hx2 rfl sq st
        have L : absQ lq = value (absPosMag s) (absMag a + absMag a) := by
          rw [lqv,lov]; simp [absSignQ,value]
        have U : absQ uq = value (absPosMag s) (absMag b' + absMag b' +
            up ((absMag p + absMag p)*absPosMag s) (absPosMag s - absMag h)) := by
          rw [uqv,upv,bbv,tv',nv,ppv,dv',remv]; simp [absSignQ,value,absPosMag]
        refine ⟨lqw,uqw,?_,?_,?_,?_,?_⟩
        · change (absQ lq : ℝ) ≤ _; rw [L]; exact H.1
        · change _ ≤ (absQ uq : ℝ); rw [U]; exact H.2.1
        · change absQ uq - absQ lq ≤ _; rw [U,L]; exact H.2.2
        · change qLimbs lq ≤ _; omega
        · change qLimbs uq ≤ _; omega


theorem mantissa_spec (x : num.PosQ) (t : Std.U64) (B : ℕ) (hw : PosQWF x)
    (hl : posQLimbs x ≤ B) (hx : 1/2 ≤ absPosQ x) (hx2 : absPosQ x < 2)
    (hc : 32 * (B + t.val + 2) < Usize.max) :
    logarithm.bounded_log_mantissa x t ⦃ r => match r with
      | .None => False
      | .Some iv => TickSpec (absPosQ x) t.val iv ⦄ := by
  unfold logarithm.bounded_log_mantissa
  apply WP.spec_bind posQ_one_spec
  intro one ⟨ow,ov,ol⟩
  apply WP.spec_bind (posQ_compare_spec x one hw ow (by omega))
  intro c h
  cases c <;> simp only [cmpRel,ov] at h
  · apply WP.spec_bind (posQ_reciprocal_spec x hw)
    intro r ⟨rw',rv,rl⟩
    have xp : 0 < absPosQ x := by linarith
    have h1 : 1 ≤ absPosQ r := by rw [rv,one_le_inv₀ xp]; exact h.le
    have h2 : absPosQ r ≤ 2 := by rw [rv,inv_eq_one_div,div_le_iff₀ xp]; linarith
    apply WP.spec_bind (ge_one_spec r t B rw' (rl.trans_le hl) h1 h2 hc)
    intro res H
    cases res with
    | None => exact False.elim H
    | Some iv =>
      rcases H with ⟨lw,uw,hlo,hhi,hgap,ll,ul⟩
      apply WP.spec_bind (q_neg_spec iv.upper uw)
      intro lo ⟨lv,lw',ll'⟩
      apply WP.spec_bind (q_neg_spec iv.lower lw)
      intro hi ⟨hv,hw',hl'⟩
      rw [spec_ok]
      simp only [rv,Rat.cast_inv,Real.log_inv] at hlo hhi
      simp only [TickSpec,lv,hv,Rat.cast_neg,ll',hl']
      exact ⟨lw',hw',by linarith,by linarith,by linarith,ul,ll⟩
  · apply WP.spec_bind q_zero_spec
    intro q ⟨qv,qw,ql⟩
    rw [spec_ok,h]; exact zero_result q _ qw qv ql
  · exact ge_one_spec x t B hw hl h.le hx2.le hc

end SemArb.Realization.Logarithm
