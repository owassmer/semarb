import SemArb.World.LogGrowthBounds

/-!
# Fixed-denominator evaluation of the odd-power logarithm series

After reflection the argument is in [1,2], so z = (x-1)/(x+1) is nonnegative
and at most 1/3. All divisions in the recurrence round outward. The power
interval has width at most four ticks *independent* of the number of steps;
the accumulator costs at most six ticks per step. Only the upper endpoint
needs the geometric remainder. No denominator or precision cap is assumed.
-/
set_option autoImplicit false
namespace SemArb.World.LogTicks

open scoped BigOperators

def scale (n : ℕ) : ℕ := 1073741824 * 16 ^ n
def value (s a : ℕ) : ℚ := (a : ℚ) / s
def tick (s : ℕ) : ℚ := 1 / (s : ℚ)
def up (a d : ℕ) : ℕ := if a % d = 0 then a / d else a / d + 1

theorem scale_large (n : ℕ) : 65536 ≤ scale n := by
  have := one_le_pow₀ (show 1 ≤ (16 : ℕ) by decide) (n := n)
  unfold scale; omega

theorem eps (s : ℕ) (hs : 65536 ≤ s) : 0 < tick s ∧ tick s ≤ 1/65536 := by
  have hp : (65536 : ℚ) ≤ s := by exact_mod_cast hs
  unfold tick
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hp⟩

theorem rounding (s a d : ℕ) (hd : 0 < d) :
    value s (a / d) ≤ value s a / d ∧ value s a / d ≤ value s (up a d) ∧
    value s (up a d) - value s (a / d) ≤ tick s := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have lo : a / d * d ≤ a := Nat.div_mul_le_self a d
  have hi : a ≤ up a d * d := by
    have h := Nat.mod_add_div a d
    have := Nat.mod_lt a hd
    rw [Nat.mul_comm d] at h
    unfold up
    split
    · omega
    · rw [Nat.add_mul, one_mul]; omega
  have gap : up a d ≤ a / d + 1 := by unfold up; split <;> omega
  have lo' : ((a / d : ℕ) : ℚ) * d ≤ a := by exact_mod_cast lo
  have hi' : (a : ℚ) ≤ (up a d : ℚ) * d := by exact_mod_cast hi
  have gap' : (up a d : ℚ) ≤ ((a / d : ℕ) : ℚ) + 1 := by exact_mod_cast gap
  unfold value tick
  rw [le_div_iff₀ hd', div_le_iff₀ hd', div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div]
  exact ⟨div_le_div_of_nonneg_right lo' (by positivity),
    div_le_div_of_nonneg_right hi' (by positivity),
    div_le_div_of_nonneg_right (by linarith) (by positivity)⟩

theorem product (s a b : ℕ) :
    value s (a * b / s) ≤ value s a * value s b ∧
    value s a * value s b ≤ value s (up (a * b) s) ∧
    value s a * value s b - tick s ≤ value s (a * b / s) ∧
    value s (up (a * b) s) ≤ value s a * value s b + tick s := by
  by_cases h : s = 0
  · simp [h, value, tick]
  have he : value s (a * b) / s = value s a * value s b := by
    unfold value; push_cast; ring
  have r := rounding s (a*b) s (by omega)
  rw [he] at r
  exact ⟨r.1, r.2.1, by linarith, by linarith⟩

def sum (z : ℚ) (i : ℕ) : ℚ := ∑ j ∈ Finset.range i, z ^ (2*j+1) / (2*j+1)

structure Square (s : ℕ) (z : ℚ) (l h : ℕ) : Prop where
  low : value s l ≤ z^2
  high : z^2 ≤ value s h
  width : value s h - value s l ≤ 3 * tick s
  small : value s h ≤ 1/8

structure State (s : ℕ) (z : ℚ) (i pl ph a b : ℕ) : Prop where
  low : value s pl ≤ z^(2*i+1)
  high : z^(2*i+1) ≤ value s ph
  width : value s ph - value s pl ≤ 4 * tick s
  small : value s ph ≤ 1/2
  below : value s a ≤ sum z i
  above : sum z i ≤ value s b
  gap : value s b - value s a ≤ 6 * i * tick s

theorem initial {s a d : ℕ} (hs : 65536 ≤ s) (hd : 0 < d) (z : ℚ)
    (he : z = value s a / d) (hz : z ≤ 1/3) :
    let l := a / d; let h := up a d
    State s z 0 l h 0 0 ∧ Square s z (l*l / s) (up (h*h) s) := by
  intro l h
  obtain ⟨ep, et⟩ := eps s hs
  obtain ⟨hl, hh, hg⟩ : value s l ≤ z ∧ z ≤ value s h ∧ value s h - value s l ≤ tick s := by
    rw [he]; exact rounding s a d hd
  have hp : 0 ≤ value s l := by unfold value; positivity
  have hsmall : value s h ≤ 1/2 := by linarith
  have ll := product s l l
  have uu := product s h h
  have zpos : 0 ≤ z := by linarith
  have sqgap : value s h * value s h - value s l * value s l ≤ tick s := by
    nlinarith [mul_le_mul_of_nonneg_left hg (show 0 ≤ value s h + value s l by linarith)]
  constructor
  · refine ⟨by simpa, by simpa, by linarith, hsmall, ?_, ?_, ?_⟩ <;> simp [value, sum]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact ll.1.trans (by nlinarith)
    · exact le_trans (by nlinarith : z^2 ≤ value s h * value s h) uu.2.1
    · linarith [uu.2.2.2, ll.2.2.1]
    · have : value s h ≤ 17/50 := by linarith
      nlinarith [uu.2.2.2]

theorem step {s i pl ph a b l h : ℕ} {z : ℚ} (hs : 65536 ≤ s) (hz : 0 ≤ z)
    (sq : Square s z l h) (st : State s z i pl ph a b) :
    State s z (i+1) (pl*l / s) (up (ph*h) s) (a + pl / (2*i+1)) (b + up ph (2*i+1)) := by
  obtain ⟨ep, et⟩ := eps s hs
  have plp : 0 ≤ value s pl := by unfold value; positivity
  have lp : 0 ≤ value s l := by unfold value; positivity
  obtain ⟨sl, sh, sw, sm⟩ := sq
  obtain ⟨hl, hh, hw, hp, sa, sb, sg⟩ := st
  have ll := product s pl l
  have uu := product s ph h
  have pw : value s ph * value s h - value s pl * value s l ≤ 2 * tick s := by
    have h1 := mul_le_mul_of_nonneg_left hw (show 0 ≤ value s h by linarith)
    have h2 := mul_le_mul_of_nonneg_left sw plp
    nlinarith [mul_le_mul_of_nonneg_left sm ep.le,
      mul_le_mul_of_nonneg_left (show value s pl ≤ 1/2 by linarith) ep.le]
  have lo := rounding s pl (2*i+1) (by omega)
  have hi := rounding s ph (2*i+1) (by omega)
  push_cast at lo hi
  have hd : (1:ℚ) ≤ 2*i+1 := by simp
  have hdp : (0:ℚ) < 2*i+1 := by positivity
  have gap := div_le_self (show 0 ≤ value s ph - value s pl by linarith) hd
  rw [sub_div] at gap
  have hv (p q : ℕ) : value s (p+q) = value s p + value s q := by simp [value, add_div]
  have se : sum z (i+1) = sum z i + z^(2*i+1)/(2*i+1) := by simp [sum, Finset.sum_range_succ]
  have pe : z^(2*(i+1)+1) = z^(2*i+1)*z^2 := by rw [← pow_add]; ring_nf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pe]; exact ll.1.trans (mul_le_mul hl sl lp (by positivity))
  · rw [pe]; exact le_trans (mul_le_mul hh sh (sq_nonneg _) (by linarith)) uu.2.1
  · linarith only [ll.2.2.1, uu.2.2.2, pw]
  · nlinarith [uu.2.2.2, mul_le_mul hp sm (by linarith) (by norm_num)]
  · rw [hv,se]; exact add_le_add sa (lo.1.trans (div_le_div_of_nonneg_right hl hdp.le))
  · rw [hv,se]; exact add_le_add sb ((div_le_div_of_nonneg_right hh hdp.le).trans hi.2.1)
  · rw [hv,hv]; push_cast; linarith only [sg, lo.1, lo.2.1, lo.2.2, hi.1, hi.2.1, hi.2.2, gap, hw]


/-- For nonnegative z the center is a lower bound, not just an approximation. -/
theorem lower (x : ℚ) (hx : 1 ≤ x) (n : ℕ) :
    (logSeriesCenter x n : ℝ) ≤ Real.log (x : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hz : 0 ≤ (x-1)/(x+1) := div_nonneg (by linarith) (by linarith)
  have mono : Monotone (logSeriesCenter x) := by
    apply monotone_nat_of_le_succ
    intro i
    unfold logSeriesCenter
    simp only [Finset.sum_range_succ]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num)
  by_contra! h
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn h
  have hp : 0 < logSeriesCenter x n - r := sub_pos.mpr (Rat.cast_lt.mp hr')
  obtain ⟨i,hi,hni⟩ := ((Filter.Tendsto.eventually_lt_const hp
    (logSeriesRadius_tendsto_zero x hx0)).and (Filter.eventually_ge_atTop n)).exists
  have hb := (logSeries_encloses x hx0 i).1.trans hr.le
  have he : logSeriesCenter x i - logSeriesRadius x i ≤ r := by exact_mod_cast hb
  linarith [mono hni]

/-- Upper bound on the normalized interval width, independent of the input's size. -/
def error (n : ℕ) : ℚ := (1/9 : ℚ)^n + (12*n+11) * tick (scale n)

theorem error_pos (n : ℕ) : 0 < error n := by
  have := (eps _ (scale_large n)).1
  unfold error; positivity

theorem error_contracts (n : ℕ) : error (n+1) ≤ error n / 4 := by
  have h : tick (scale (n+1)) = tick (scale n) / 16 := by
    unfold tick scale; rw [pow_succ]; push_cast; ring
  have hp := (eps _ (scale_large n)).1
  unfold error; rw [pow_succ, h]; push_cast
  nlinarith [show 0 < (1/9 : ℚ)^n by positivity]

theorem finish {s n ph a b l h : ℕ} {x z : ℚ} (hs : s = scale n)
    (hx : 1 ≤ x) (hx2 : x ≤ 2) (hz : z = (x-1)/(x+1)) (sq : Square s z l h)
    (state : ∃ pl, State s z n pl ph a b) :
    let lo := value s (a+a)
    let hi := value s (b+b + up ((ph+ph)*s) (s-h))
    (lo : ℝ) ≤ Real.log (x : ℝ) ∧ Real.log (x : ℝ) ≤ (hi : ℝ) ∧ hi-lo ≤ error n := by
  intro lo hi
  obtain ⟨pl,st⟩ := state
  have hsp := hs.symm ▸ scale_large n
  have sp : (0:ℚ) < s := by exact_mod_cast (show 0 < s by omega)
  have sh := sq.small
  have hd : h < s := by
    unfold value at sh; rw [div_le_iff₀ sp] at sh
    exact_mod_cast (show (h:ℚ) < s by linarith)
  obtain ⟨tl,tu,tw⟩ := rounding s ((ph+ph)*s) (s-h) (by omega)
  have tv : value s ((ph+ph)*s) / (↑(s-h : ℕ):ℚ) = 2 * value s ph / (1 - value s h) := by
    unfold value; rw [Nat.cast_sub hd.le]; push_cast; field_simp; ring
  rw [tv] at tl tu
  have zn : 0 ≤ z := by rw [hz]; exact div_nonneg (by linarith) (by linarith)
  have z3 : z ≤ 1/3 := by rw [hz, div_le_iff₀ (by linarith : 0 < x+1)]; linarith
  have sqp : 0 < 1 - value s h := by linarith
  have rp : 0 < 1 - z^2 := by linarith [sq.high]
  have radius : logSeriesRadius x n ≤ value s (up ((ph+ph)*s) (s-h)) := by
    dsimp only [logSeriesRadius]
    rw [← hz, abs_of_nonneg zn]
    apply le_trans _ tu
    rw [div_le_div_iff₀ rp sqp]
    exact mul_le_mul (by linarith [st.high]) (by linarith [sq.high]) sqp.le (by unfold value; positivity)
  have center : logSeriesCenter x n = 2 * sum z n := by rw [hz]; rfl
  have vlo : lo = 2 * value s a := by dsimp [lo, value]; push_cast; ring
  have vhi : hi = 2 * value s b + value s (up ((ph+ph)*s) (s-h)) := by
    dsimp [hi, value]; rw [Nat.cast_add, Nat.cast_add]; ring
  refine ⟨le_trans ?_ (lower x hx n), le_trans (logSeries_encloses x (by linarith) n).2 ?_, ?_⟩
  · exact_mod_cast (show lo ≤ logSeriesCenter x n by linarith [st.below])
  · exact_mod_cast (show logSeriesCenter x n + logSeriesRadius x n ≤ hi by linarith [st.above])
  · have p : z^(2*n+1) ≤ (1/9 : ℚ)^n * (1/3) := by
      rw [pow_succ, pow_mul]
      exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) _) z3 zn (by positivity)
    have pp : value s ph ≤ (1/9 : ℚ)^n * (1/3) + 4*tick s := by linarith [st.low,st.width]
    have tail : 2*value s ph / (1-value s h) ≤ (1/9 : ℚ)^n + 10*tick s := by
      rw [div_le_iff₀ sqp]
      have et := (eps s hsp).1
      have ep : (0:ℚ) ≤ (1/9 : ℚ)^n := by positivity
      nlinarith [mul_le_mul_of_nonneg_left sh ep, mul_le_mul_of_nonneg_left sh et.le]
    unfold error
    rw [← hs]
    linarith only [vlo,vhi,st.gap,tail,tl,tw]

end SemArb.World.LogTicks
