import SemArb.Realization.Logarithm

/-! A common outcome prices both alternatives. The affine line under
`-log H` is computed from the upper endpoint of the extracted log evaluator.
The sign restriction on the regional term holds for any point in the
corresponding interval, including a singleton. -/

set_option autoImplicit false

namespace SemArb.Realization.RelativeGrowth

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.Logarithm

theorem hold_line (t upper m endpoint h : ℝ)
    (ht : 0 < t) (hh : 0 < h) (hu : Real.log t ≤ upper)
    (hm : m * (h - endpoint) ≤ 0) :
    1 - upper - m * endpoint + (m - 1 / t) * h ≤ -Real.log h := by
  have bound := Real.log_le_sub_one_of_pos (div_pos hh ht)
  rw [Real.log_div hh.ne' ht.ne'] at bound
  rw [show (1 : ℝ) / t = t⁻¹ from one_div t]
  rw [div_eq_mul_inv] at bound
  linarith

theorem same_law (Ω : Type) [Fintype Ω] (mass x h c lower : Ω → ℝ)
    (hp : ∀ w, 0 ≤ mass w) (hx : ∀ w, 0 < x w) (hh : ∀ w, 0 < h w)
    (hpoint : ∀ w, lower w ≤ (Real.log (x w) + c w) - (Real.log (h w) + c w)) :
    ∑ w, mass w * lower w ≤ ∑ w, mass w * Real.log (x w / h w) := by
  refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (hp w)
  rw [Real.log_div (hx w).ne' (hh w).ne']
  linarith [hpoint w]

theorem tangent_line_spec (t : num.PosQ) (m e : num.Q) (terms : Std.U64) (B : ℕ)
    (ht : PosQWF t) (hm : QWF m) (he : QWF e)
    (htb : posQLimbs t ≤ B) (hmb : qLimbs m ≤ B) (heb : qLimbs e ≤ B)
    (hlog : 1024 * logStorage B terms.val + 4096 < Usize.max)
    (hcap : 64 * (B + logStorage B terms.val + 8) < Usize.max) :
    factored.relative.tangent_line (.Of .Pos t) terms m e ⦃ result =>
      match result with
      | .None => False
      | .Some line => QWF line.1 ∧ QWF line.2 ∧
          ∀ h : ℝ, 0 < h → (absQ m : ℝ) * (h - (absQ e : ℝ)) ≤ 0 →
            (absQ line.1 : ℝ) + (absQ line.2 : ℝ) * h ≤ -Real.log h ⦄ := by
  unfold factored.relative.tangent_line factored.positive
  simp only [posQ_clone_eq, ok_bind]
  apply WP.spec_bind q_one_spec
  intro one ⟨ho, how, hol⟩
  apply WP.spec_bind (q_over_spec one .Pos t how ht (by omega))
  intro inv ⟨hi, hiw, hil⟩
  apply WP.spec_bind (log_interval_spec (.Of .Pos t) terms B ht htb hlog)
  intro result hresult
  cases result with
  | None =>
    have pos : 0 < absQ (.Of .Pos t) := by simpa [absQ, absSignQ] using absPosQ_pos t ht
    exact False.elim (not_le_of_gt pos hresult)
  | Some interval =>
    rcases hresult with ⟨_, hw, henc, _, hsize⟩
    apply WP.spec_bind (q_sub_spec one interval.upper how hw.2 (by omega))
    intro base ⟨hb, hbw, hbl⟩
    apply WP.spec_bind (q_mul_spec m e hm he (by omega))
    intro shift ⟨hs, hsw, hsl⟩
    apply WP.spec_bind (q_sub_spec base shift hbw hsw (by omega))
    intro intercept ⟨hc, hcw, _⟩
    apply WP.spec_bind (q_sub_spec m inv hm hiw (by omega))
    intro slope ⟨ha, haw, _⟩
    rw [spec_ok]
    refine ⟨hcw, haw, ?_⟩
    intro h hh hm'
    have hupper : Real.log (absPosQ t : ℝ) ≤ (absQ interval.upper : ℝ) := by
      simpa [absQ, absSignQ] using henc.2
    have ht' : 0 < (absPosQ t : ℝ) := by exact_mod_cast absPosQ_pos t ht
    simp only [hc, hb, hs, ha, hi, ho, absSignQ, one_mul]
    push_cast
    exact hold_line _ _ _ _ _ ht' hh hupper hm'

/-- The first certified piece starts the minimum. In particular the accumulator's
initial zero is never a competing lower bound. -/
theorem next_minimum_spec (first : Bool) (least floor : num.Q)
    (hl : QWF least) (hf : QWF floor) (hcap : qLimbs least + qLimbs floor < Usize.max) :
    factored.relative.next_minimum first least floor ⦃ q =>
      absQ q = (if first then absQ floor else min (absQ least) (absQ floor)) ∧
      QWF q ∧ qLimbs q ≤ max (qLimbs least) (qLimbs floor) ⦄ := by
  cases first with
  | false =>
    simpa [factored.relative.next_minimum] using q_min_spec least floor hl hf hcap
  | true => simp [factored.relative.next_minimum, hf]

/-- Endpoints may coincide precisely in the one-region case. -/
theorem region_ordered_spec (low upper : num.Q) (single : Bool)
    (hl : QWF low) (hu : QWF upper) (hcap : qLimbs upper + qLimbs low < Usize.max) :
    factored.relative.region_ordered low upper single ⦃ accepted =>
      accepted = true ↔ absQ low < absQ upper ∨ (single = true ∧ absQ low = absQ upper) ⦄ := by
  unfold factored.relative.region_ordered
  apply WP.spec_bind (q_compare_spec upper low hu hl hcap)
  intro c hc
  cases c with
  | Less =>
    change absQ upper < absQ low at hc
    simp [not_lt.mpr hc.le, ne_of_gt hc]
  | Equal =>
    change absQ upper = absQ low at hc
    simp [hc]
  | Greater =>
    change absQ low < absQ upper at hc
    simp [hc]

/-- A regional minorant is evaluated on the entire closed interval. The sign
test in the extracted code must select the correct endpoint, including zero. -/
theorem regional_line_spec (t : num.PosQ) (m low upper : num.Q) (terms : Std.U64) (B : ℕ)
    (ht : PosQWF t) (hm : QWF m) (hl : QWF low) (hu : QWF upper)
    (htb : posQLimbs t ≤ B) (hmb : qLimbs m ≤ B)
    (hlb : qLimbs low ≤ B) (hub : qLimbs upper ≤ B)
    (hlog : 1024 * logStorage B terms.val + 4096 < Usize.max)
    (hcap : 64 * (B + logStorage B terms.val + 8) < Usize.max) :
    factored.relative.regional_line
        { tangent := .Of .Pos t, multiplier := m, upper := upper } low terms ⦃ result =>
      match result with
      | .None => False
      | .Some line => QWF line.1 ∧ QWF line.2 ∧
          ∀ h : ℝ, 0 < h → (absQ low : ℝ) ≤ h → h ≤ (absQ upper : ℝ) →
            (absQ line.1 : ℝ) + (absQ line.2 : ℝ) * h ≤ -Real.log h ⦄ := by
  unfold factored.relative.regional_line
  apply WP.spec_bind (q_is_negative_spec m hm)
  intro b hb
  cases b with
  | true =>
    simp only [↓reduceIte]
    refine spec_mono (tangent_line_spec t m low terms B ht hm hl htb hmb hlb hlog hcap) ?_
    intro r hr
    cases r with
    | None => exact hr
    | Some line =>
      refine ⟨hr.1, hr.2.1, fun h hh hlo _ => hr.2.2 h hh ?_⟩
      have neg : (absQ m : ℝ) < 0 := by exact_mod_cast hb.mp rfl
      exact mul_nonpos_of_nonpos_of_nonneg neg.le (sub_nonneg.mpr hlo)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine spec_mono (tangent_line_spec t m upper terms B ht hm hu htb hmb hub hlog hcap) ?_
    intro r hr
    cases r with
    | None => exact hr
    | Some line =>
      refine ⟨hr.1, hr.2.1, fun h hh _ hhi => hr.2.2 h hh ?_⟩
      have nonneg : (0 : ℝ) ≤ absQ m := by
        exact_mod_cast (le_of_not_gt fun h => Bool.false_ne_true (hb.mpr h))
      exact mul_nonpos_of_nonneg_of_nonpos nonneg (sub_nonpos.mpr hhi)

/-- Unrelated scopes contribute zero even when their world indices do not belong
to the anchored scope. Only the selected scope performs a lookup. -/
theorem held_log_unrelated (a : factored.relative.WorldAnchor) (scope world : Std.Usize)
    (h : a.scope ≠ scope) :
    factored.relative.held_log (.Some a) scope world = ok .Zero := by
  simp [factored.relative.held_log, h, num.Q.zero]

theorem held_log_none (scope world : Std.Usize) :
    factored.relative.held_log .None scope world = ok .Zero := by
  rfl

theorem held_log_selected (a : factored.relative.WorldAnchor) (world : Std.Usize)
    (h : world.val < a.logs.val.length) :
    factored.relative.held_log (.Some a) a.scope world = ok (a.logs.val[world.val]'h) := by
  simp only [factored.relative.held_log, ↓reduceIte, alloc.vec.Vec.index_slice_index]
  have get : alloc.vec.Vec.index_usize a.logs world = ok (a.logs.val[world.val]'h) :=
    eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec a.logs world h)
  rw [get, ok_bind, q_clone_eq]

/-- If an anchor carries the hold log, the affine line must contribute zero.
Without an anchor, the line itself bounds the whole negative hold log. -/
def HoldBound (anchor : opt.Opt factored.relative.WorldAnchor)
    (result : opt.Opt (num.Q × num.Q)) : Prop :=
  match result with
  | .None => False
  | .Some line => QWF line.1 ∧ QWF line.2 ∧
      ∀ h charge : ℝ, 0 < h →
        (match anchor with
         | .None => charge = 0
         | .Some _ => Real.log h ≤ charge) →
        (absQ line.1 : ℝ) + (absQ line.2 : ℝ) * h - charge ≤ -Real.log h

private theorem zero_multiplier_spec (t : num.Q) (terms : Std.U64) (B : ℕ)
    (ht : QWF t) (hp : 0 < absQ t) (htb : qLimbs t ≤ B)
    (hlog : 1024 * logStorage B terms.val + 4096 < Usize.max)
    (hcap : 64 * (B + logStorage B terms.val + 8) < Usize.max) :
    (do let z ← num.Q.zero
        factored.relative.tangent_line t terms z z) ⦃ r => HoldBound .None r ⦄ := by
  have rep : ∃ p, t = num.Q.Of .Pos p := by
    cases t with
    | Zero => simp [absQ] at hp
    | Of sign p =>
      cases sign with
      | Pos => exact ⟨p, rfl⟩
      | Neg =>
        have pos := absPosQ_pos p ht
        simp only [absQ, absSignQ, neg_mul, one_mul] at hp
        linarith
  obtain ⟨p, rfl⟩ := rep
  apply WP.spec_bind q_zero_spec
  intro z ⟨hz, hzw, hzl⟩
  refine spec_mono (tangent_line_spec p z z terms B ht hzw hzw htb (by omega) (by omega)
    hlog hcap) ?_
  intro r hr
  cases r with
  | None => exact hr
  | Some line =>
    refine ⟨hr.1, hr.2.1, ?_⟩
    intro h charge hh he
    change charge = 0 at he
    rw [he, sub_zero]
    exact hr.2.2 h hh (by simp [hz])

/-- A nonpositive proposal uses the upper endpoint. A positive proposal uses
its reciprocal clamped to the closed range. Either yields a valid minorant,
including when both endpoints coincide. Only the anchored path may omit it. -/
theorem adaptive_line_spec (s low high : num.Q) (terms : Std.U64)
    (anchor : opt.Opt factored.relative.WorldAnchor) (B : ℕ)
    (hs : QWF s) (hl : QWF low) (hu : QWF high)
    (hp : 0 < absQ low) (ho : absQ low ≤ absQ high)
    (hsb : qLimbs s + 1 ≤ B) (hlb : qLimbs low ≤ B) (hub : qLimbs high ≤ B)
    (hlog : 1024 * logStorage B terms.val + 4096 < Usize.max)
    (hcap : 64 * (B + logStorage B terms.val + 8) < Usize.max) :
    factored.relative.adaptive_line s (low, high) terms anchor
      ⦃ r => HoldBound anchor r ⦄ := by
  unfold factored.relative.adaptive_line
  cases anchor with
  | Some a =>
    simp only [ok_bind, ↓reduceIte]
    apply WP.spec_bind q_zero_spec
    intro z ⟨hz, hw, _⟩
    rw [spec_ok]
    refine ⟨hw, hw, ?_⟩
    intro h charge _ hc
    change Real.log h ≤ charge at hc
    simpa [hz] using neg_le_neg hc
  | None =>
    have fallback := zero_multiplier_spec high terms B hu (hp.trans_le ho) hub hlog hcap
    simp only [ok_bind, Bool.false_eq_true, ↓reduceIte]
    cases s with
    | Zero =>
      simp only [factored.positive, ok_bind, q_clone_eq]
      change (do let t ← (ok high : Result num.Q)
                 let z ← num.Q.zero
                 factored.relative.tangent_line t terms z z) ⦃ r => HoldBound .None r ⦄
      rw [ok_bind]
      exact fallback
    | Of sign p =>
      cases sign with
      | Neg =>
        simp only [factored.positive, ok_bind, q_clone_eq]
        change (do let t ← (ok high : Result num.Q)
                   let z ← num.Q.zero
                   factored.relative.tangent_line t terms z z) ⦃ r => HoldBound .None r ⦄
        rw [ok_bind]
        exact fallback
      | Pos =>
        simp only [factored.positive, posQ_clone_eq, ok_bind, Aeneas.Std.bind_assoc]
        change posQLimbs p + 1 ≤ B at hsb
        apply WP.spec_bind q_one_spec
        intro one ⟨_, how, hol⟩
        apply WP.spec_bind (q_over_spec one .Pos p how hs (by omega))
        intro inv ⟨_, hiw, hil⟩
        change (do let t ← (do let b ← num.Q.max inv low
                               num.Q.min b high)
                   let z ← num.Q.zero
                   factored.relative.tangent_line t terms z z) ⦃ r => HoldBound .None r ⦄
        simp only [Aeneas.Std.bind_assoc]
        apply WP.spec_bind (q_max_spec inv low hiw hl (by omega))
        intro t ⟨he, hw, hb⟩
        apply WP.spec_bind (q_min_spec t high hw hu (by omega))
        intro u ⟨he', hw', hb'⟩
        have positive : 0 < absQ u := by
          rw [he', he]
          exact lt_min (hp.trans_le (le_max_right _ _)) (hp.trans_le ho)
        exact zero_multiplier_spec u terms B hw' positive (by omega) hlog hcap

/-- The log stored for the selected world must be the upper endpoint actually
computed on the hold wealth in that world. This is a premise on the producer. -/
def AnchorEvidence (anchor : opt.Opt factored.relative.WorldAnchor)
    (scopes : Finset Std.Usize) (world : Std.Usize → Std.Usize)
    (wealth : num.Q) (terms : Std.U64) : Prop :=
  match anchor with
  | .None => True
  | .Some a =>
    a.scope ∈ scopes ∧
    ∃ (i : (world a.scope).val < a.logs.val.length) (interval : logarithm.LogInterval),
      logarithm.log_interval wealth terms = ok (.Some interval) ∧
      a.logs.val[(world a.scope).val]'i = interval.upper

private theorem equal_value {p q : num.Q} (h : ok p = ok q) : p = q := by
  have eq : (ok p) ⦃ r => r = q ⦄ := by rw [h, spec_ok]
  rwa [spec_ok] at eq

/-- Each scope supplies one world in a joint outcome. The selected hold log
appears once, independent of how many other scopes enter that outcome. -/
theorem hold_world_bound (anchor : opt.Opt factored.relative.WorldAnchor)
    (scopes : Finset Std.Usize) (world : Std.Usize → Std.Usize)
    (charge : Std.Usize → num.Q) (wealth : num.Q) (terms : Std.U64) (B : ℕ)
    (line : num.Q × num.Q) (hw : QWF wealth) (hp : 0 < absQ wealth)
    (hb : qLimbs wealth ≤ B) (hcap : 1024 * logStorage B terms.val + 4096 < Usize.max)
    (hanchor : AnchorEvidence anchor scopes world wealth terms)
    (hreads : ∀ s ∈ scopes, factored.relative.held_log anchor s (world s) = ok (charge s))
    (hline : HoldBound anchor (.Some line)) :
    (absQ line.1 : ℝ) + (absQ line.2 : ℝ) * (absQ wealth : ℝ) -
      ∑ s ∈ scopes, (absQ (charge s) : ℝ) ≤ -Real.log (absQ wealth : ℝ) := by
  apply hline.2.2 _ _ (by exact_mod_cast hp)
  cases anchor with
  | None =>
    apply Finset.sum_eq_zero
    intro s hs
    have h := hreads s hs
    rw [held_log_none] at h
    have hz : num.Q.Zero = charge s := equal_value h
    simp [← hz, absQ]
  | Some a =>
    obtain ⟨ha, hi, interval, hlog, hstored⟩ := hanchor
    rw [Finset.sum_eq_single_of_mem a.scope ha]
    · have h := hreads a.scope ha
      rw [held_log_selected a _ hi, hstored] at h
      have hq : interval.upper = charge a.scope := equal_value h
      rw [← hq]
      have enclosure := log_interval_spec wealth terms B hw hb hcap
      rw [hlog, spec_ok] at enclosure
      exact enclosure.2.2.1.2
    · intro s hs hne
      have h := hreads s hs
      rw [held_log_unrelated a _ _ (Ne.symm hne)] at h
      have hz : num.Q.Zero = charge s := equal_value h
      simp [← hz, absQ]

/-- Compose the extracted adaptive hold bound with any pointwise certified
candidate log floor. Every world uses the same mass for both alternatives.
The caller must exhibit the joint outcome, exact reads and anchor provenance. -/
theorem adaptive_same_law (Ω : Type) [Fintype Ω] (mass x candidate : Ω → ℝ)
    (hold : Ω → num.Q) (scopes : Finset Std.Usize)
    (world : Ω → Std.Usize → Std.Usize) (charge : Ω → Std.Usize → num.Q)
    (s low high : num.Q) (terms : Std.U64)
    (anchor : opt.Opt factored.relative.WorldAnchor) (B : ℕ)
    (hmass : ∀ w, 0 ≤ mass w) (hx : ∀ w, 0 < x w)
    (hcandidate : ∀ w, candidate w ≤ Real.log (x w))
    (hs : QWF s) (hl : QWF low) (hu : QWF high)
    (hp : 0 < absQ low) (ho : absQ low ≤ absQ high)
    (hsb : qLimbs s + 1 ≤ B) (hlb : qLimbs low ≤ B) (hub : qLimbs high ≤ B)
    (hlog : 1024 * logStorage B terms.val + 4096 < Usize.max)
    (hcap : 64 * (B + logStorage B terms.val + 8) < Usize.max)
    (hw : ∀ w, QWF (hold w)) (hb : ∀ w, qLimbs (hold w) ≤ B)
    (hlo : ∀ w, absQ low ≤ absQ (hold w))
    (hanchor : ∀ w, AnchorEvidence anchor scopes (world w) (hold w) terms)
    (hreads : ∀ w i, i ∈ scopes →
      factored.relative.held_log anchor i (world w i) = ok (charge w i)) :
    factored.relative.adaptive_line s (low, high) terms anchor ⦃ r =>
      match r with
      | .None => False
      | .Some line =>
        ∑ w, mass w * (candidate w + (absQ line.1 : ℝ) +
          (absQ line.2 : ℝ) * (absQ (hold w) : ℝ) -
          ∑ i ∈ scopes, (absQ (charge w i) : ℝ)) ≤
          ∑ w, mass w * Real.log (x w / (absQ (hold w) : ℝ)) ⦄ := by
  refine spec_mono (adaptive_line_spec s low high terms anchor B hs hl hu hp ho hsb hlb hub
    hlog hcap) ?_
  intro r hr
  cases r with
  | None => exact hr
  | Some line =>
    have pos (w : Ω) : 0 < absQ (hold w) := hp.trans_le (hlo w)
    apply same_law Ω mass x (fun w => (absQ (hold w) : ℝ)) (fun _ => 0) _ hmass hx
    · intro w
      exact_mod_cast pos w
    · intro w
      have cost := hold_world_bound anchor scopes (world w) (charge w) (hold w) terms B
        line (hw w) (pos w) (hb w) hlog (hanchor w) (hreads w) hr
      linarith [hcandidate w]

end SemArb.Realization.RelativeGrowth
