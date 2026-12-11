import SemArb.Realization.PolicyEntropy
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic

/-! Refinement of the recorded-byte policy sampler. The integer grid, byte interpretation,
and first accepted block are properties of the extracted program. Independence and uniformity
of bytes are physical source assumptions, used separately by the counting theorem. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace SemArb.Realization.PolicyEntropyKernel

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.PolicyChoice
open scoped BigOperators

private theorem lcm_from_reduced_ratio (a b p q : Nat) (hq : 0 < q)
    (hcoprime : p.Coprime q) (hratio : p * b = a * q) :
    a * q = a.lcm b := by
  have hdiv : q ∣ p * b := ⟨a, by nlinarith [hratio]⟩
  obtain ⟨k, hk⟩ := hcoprime.symm.dvd_mul_left.mp hdiv
  have ha : p * k = a := Nat.mul_right_cancel hq (by rw [hk] at hratio; nlinarith [hratio])
  rw [← ha, hk, Nat.lcm_mul_right, hcoprime.lcm_eq_mul]
  ring

/-- The actual reduction-and-multiplication helper returns the least common multiple,
including repeated and non-coprime denominators. -/
theorem extend_modulus_spec (current denominator : num.PosMag)
    (hc : PosMagWF current) (hd : PosMagWF denominator)
    (hcap : 2 * (limbCount current.mag + limbCount denominator.mag) + 2 < Usize.max) :
    policy_entropy.extend_modulus current denominator ⦃ result =>
      PosMagWF result ∧
      absPosMag result = (absPosMag current).lcm (absPosMag denominator) ∧
      limbCount result.mag ≤ limbCount current.mag + limbCount denominator.mag ⦄ := by
  unfold policy_entropy.extend_modulus
  rw [posMag_clone_eq, posMag_clone_eq]
  simp only [ok_bind]
  apply WP.spec_bind (posQ_of_spec current denominator hc hd (by omega))
  intro ratio ⟨hrwf, hratio, _, hdenom⟩
  simp only [num.PosQ.impl.denom, ok_bind]
  apply spec_mono (posMag_mul_spec current ratio.denom hc hrwf.2.1 (by omega))
  rintro result ⟨hvalue, hwf, hlimbs⟩
  refine ⟨hwf, ?_, by omega⟩
  rw [hvalue]
  apply lcm_from_reduced_ratio _ _ _ _ hrwf.2.1.2 hrwf.2.2
  have hq : (absPosMag ratio.denom : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hrwf.2.1.2
  have hd' : (absPosMag denominator : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd.2
  have hcross := (div_eq_div_iff hq hd').mp hratio
  exact_mod_cast hcross

def ByteRange (modulus : num.PosMag) (N : Nat) (range : num.Mag) (width : Std.Usize) : Prop :=
  MagWF range ∧ limbCount range ≤ N + 1 ∧ width.val ≤ N ∧
  absMag range = 256 ^ width.val ∧ absPosMag modulus ≤ absMag range ∧
  (width.val = 0 ∨ 256 ^ (width.val - 1) < absPosMag modulus)

theorem byte_domain_loop_spec (modulus : num.PosMag) (radix range : num.Mag)
    (width : Std.Usize) (N : Nat) (hm : PosMagWF modulus)
    (hr : MagWF radix ∧ absMag radix = 256 ∧ limbCount radix ≤ 1)
    (hbound : absPosMag modulus ≤ 256 ^ N)
    (hcap : N + 3 < Usize.max)
    (hstart : width.val ≤ N ∧ MagWF range ∧ limbCount range ≤ width.val + 1 ∧
      absMag range = 256 ^ width.val ∧
      (width.val = 0 ∨ 256 ^ (width.val - 1) < absPosMag modulus)) :
    policy_entropy.byte_domain_loop modulus radix range width
      ⦃ result => ByteRange modulus N result.1 result.2 ⦄ := by
  unfold policy_entropy.byte_domain_loop
  apply loop.spec_decr_nat
    (measure := fun st : num.Mag × Std.Usize => N - st.2.val)
    (inv := fun (value, index) => index.val ≤ N ∧ MagWF value ∧
      limbCount value ≤ index.val + 1 ∧ absMag value = 256 ^ index.val ∧
      (index.val = 0 ∨ 256 ^ (index.val - 1) < absPosMag modulus))
  · rintro ⟨value, index⟩ ⟨hi, hvwf, hvl, hv, hminimal⟩
    dsimp only at *
    unfold policy_entropy.byte_domain_loop.body
    apply WP.spec_bind (posMag_as_mag_spec modulus)
    intro m hm'; subst hm'
    apply WP.spec_bind (mag_compare_spec value modulus.mag hvwf hm.1)
    intro comparison hcomparison
    cases comparison with
    | Less =>
      simp only [ok_bind, ↓reduceIte]
      have hless : absMag value < absPosMag modulus := hcomparison
      have hin : index.val < N := by
        by_contra h
        have heq : index.val = N := by omega
        rw [hv, heq] at hless
        omega
      apply WP.spec_bind (mag_mul_spec value radix hvwf hr.1 (by omega))
      intro next ⟨hn, hnwf, hnl⟩
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro nextIndex hnext
      have hnext' : nextIndex.val = index.val + 1 := by simpa using hnext
      rw [spec_ok]
      refine ⟨⟨by dsimp; omega, hnwf, by dsimp; omega, ?_, ?_⟩, ?_⟩
      · dsimp only
        rw [hn, hv, hr.2.1, hnext', pow_succ]
      · right
        dsimp only
        simpa [hnext', hv] using hless
      · dsimp only; omega
    | Equal =>
      simp only [ok_bind, Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨hvwf, by omega, hi, hv, by dsimp [cmpRel, absPosMag] at *; omega, hminimal⟩
    | Greater =>
      simp only [ok_bind, Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨hvwf, by omega, hi, hv, by dsimp [cmpRel, absPosMag] at *; omega, hminimal⟩
  · exact hstart

structure DrawDomainFacts (domain : policy_entropy.DrawDomain) (D N M : Nat) : Prop where
  modulus_wf : PosMagWF domain.modulus
  modulus_value : absPosMag domain.modulus = D
  modulus_size : limbCount domain.modulus.mag ≤ M
  range_wf : MagWF domain.byte_range
  range_size : limbCount domain.byte_range ≤ N + 1
  accepted_wf : MagWF domain.accepted_range
  accepted_size : limbCount domain.accepted_range ≤ N + M + 1
  width_bound : domain.bytes_per_attempt.val ≤ N
  range_value : absMag domain.byte_range = 256 ^ domain.bytes_per_attempt.val
  fits : D ≤ absMag domain.byte_range
  minimal : domain.bytes_per_attempt.val = 0 ∨
    256 ^ (domain.bytes_per_attempt.val - 1) < D
  accepted_value : absMag domain.accepted_range = absMag domain.byte_range / D * D

/-- The byte width is the first power of 256 covering the modulus. `N` bounds only machine
storage; it is not a limit on the number of attempts or on the rational policy's precision. -/
theorem byte_domain_spec (modulus : num.PosMag) (N M : Nat) (hm : PosMagWF modulus)
    (hsize : limbCount modulus.mag ≤ M) (hbound : absPosMag modulus ≤ 256 ^ N)
    (hcap : N + M + 5 < Usize.max) :
    policy_entropy.byte_domain modulus
      ⦃ domain => DrawDomainFacts domain (absPosMag modulus) N M ⦄ := by
  unfold policy_entropy.byte_domain
  apply WP.spec_bind (mag_from_u64_spec (256#u64))
  intro radix ⟨hr, hrwf, hrl⟩
  apply WP.spec_bind mag_one_spec
  intro one ⟨ho, howf, hol⟩
  apply WP.spec_bind (byte_domain_loop_spec modulus radix one (0#usize) N hm
    ⟨hrwf, by simpa using hr, hrl⟩ hbound (by omega)
    ⟨by simp, howf, by simpa using Nat.le_of_eq hol, by simpa using ho, by simp⟩)
  rintro ⟨range, width⟩ ⟨hrange, hrlimbs, hw, hrvalue, hfits, hminimal⟩
  dsimp only at *
  apply WP.spec_bind (mag_div_rem_spec range modulus hrange hm (by omega))
  intro dr ⟨hquotwf, _, hquotlimbs, _, _, hquot, _⟩
  rw [posMag_clone_eq]
  simp only [ok_bind]
  apply WP.spec_bind (posMag_as_mag_spec modulus)
  intro m hm'; subst hm'
  apply WP.spec_bind (mag_mul_spec dr.quot modulus.mag hquotwf hm.1 (by omega))
  intro accepted ⟨haccepted, hawf, halimbs⟩
  rw [spec_ok]
  exact ⟨hm, rfl, hsize, hrange, hrlimbs, hawf, by dsimp; omega,
    hw, hrvalue, hfits, hminimal, by rw [haccepted, hquot]; rfl⟩

theorem magnitude_fits_bytes (m : num.Mag) (M : Nat) (hsize : limbCount m ≤ M) :
    absMag m ≤ 256 ^ (8 * M) := by
  have hlimb := absMag_lt_pow_limbCount m
  have hpow := Nat.pow_le_pow_right limbBase_pos hsize
  have hbase : limbBase = 256 ^ 8 := by norm_num [limbBase]
  simp only [hbase, ← pow_mul] at hlimb hpow
  exact Nat.le_trans (Nat.le_of_lt hlimb) hpow

/-- Big-endian value of the retained prefix. Missing indices have value zero only in this
total mathematical definition; the actual byte-reader theorem requires all indices present. -/
def bytePrefix (bytes : List Std.U8) (offset : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bytePrefix bytes offset n * 256 + (bytes.getD (offset + n) (0#u8)).val

theorem bytePrefix_lt (bytes : List Std.U8) (offset count : Nat) :
    bytePrefix bytes offset count < 256 ^ count := by
  induction count with
  | zero => simp [bytePrefix]
  | succ n ih =>
    have hb : (bytes.getD (offset + n) (0#u8)).val < 256 :=
      (bytes.getD (offset + n) (0#u8)).bv.isLt
    simp only [bytePrefix, pow_succ]
    omega

theorem byte_value_loop_spec (bytes : Slice Std.U8) (offset length : Std.Usize)
    (radix value : num.Mag) (index : Std.Usize)
    (hr : MagWF radix ∧ absMag radix = 256 ∧ limbCount radix ≤ 1)
    (hbound : offset.val + length.val ≤ bytes.val.length)
    (hindex : bytes.val.length < Usize.max) (hcap : 2 * length.val + 3 < Usize.max)
    (hstart : index.val ≤ length.val ∧ MagWF value ∧ limbCount value ≤ 2 * index.val ∧
      absMag value = bytePrefix bytes.val offset.val index.val) :
    policy_entropy.byte_value_loop bytes offset length radix value index ⦃ result =>
      MagWF result ∧ limbCount result ≤ 2 * length.val ∧
      absMag result = bytePrefix bytes.val offset.val length.val ⦄ := by
  unfold policy_entropy.byte_value_loop
  apply loop.spec_decr_nat
    (measure := fun st : num.Mag × Std.Usize => length.val - st.2.val)
    (inv := fun (value, index) => index.val ≤ length.val ∧ MagWF value ∧
      limbCount value ≤ 2 * index.val ∧
      absMag value = bytePrefix bytes.val offset.val index.val)
  · rintro ⟨current, i⟩ ⟨hi, hcw, hcl, hcv⟩
    dsimp only at *
    unfold policy_entropy.byte_value_loop.body
    by_cases hlt : i < length
    · rw [ite_eq_left hlt]
      have hin : i.val < length.val := by simpa using hlt
      apply WP.spec_bind (mag_mul_spec current radix hcw hr.1 (by omega))
      intro product ⟨hpv, hpw, hpl⟩
      apply WP.spec_bind (Usize.add_spec (x := offset) (y := i) (by omega))
      intro position hposition
      have hpos : position.val < bytes.val.length := by omega
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec bytes position
        (by simpa [Slice.length] using hpos))]
      simp only [ok_bind, lift]
      apply WP.spec_bind (mag_from_u64_spec (core.convert.num.FromU64U8.from _))
      intro digit ⟨hdv, _, hdl⟩
      apply WP.spec_bind (mag_add_spec product digit (by omega))
      intro next ⟨hnv, hnw, hnl⟩
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro nextIndex hnext
      have hnext' : nextIndex.val = i.val + 1 := by simpa using hnext
      rw [spec_ok]
      refine ⟨⟨by dsimp; omega, hnw, by dsimp; omega, ?_⟩, by dsimp; omega⟩
      dsimp only
      rw [hnv, hpv, hr.2.1, hcv, hdv, core.convert.num.FromU64U8.from_val_eq,
        hnext', bytePrefix]
      congr 1
      rw [← hposition, List.getD_eq_getElem _ _ hpos]
    · rw [ite_eq_right hlt, spec_ok]
      have heq : i.val = length.val := by
        have hnot : ¬ i.val < length.val := by simpa using hlt
        omega
      exact ⟨hcw, by omega, by simpa [heq] using hcv⟩
  · exact hstart

theorem byte_value_spec (bytes : Slice Std.U8) (offset length : Std.Usize)
    (hbound : offset.val + length.val ≤ bytes.val.length)
    (hindex : bytes.val.length < Usize.max) (hcap : 2 * length.val + 3 < Usize.max) :
    policy_entropy.byte_value bytes offset length ⦃ result =>
      MagWF result ∧ limbCount result ≤ 2 * length.val ∧
      absMag result = bytePrefix bytes.val offset.val length.val ∧
      absMag result < 256 ^ length.val ⦄ := by
  unfold policy_entropy.byte_value
  apply WP.spec_bind (mag_from_u64_spec (256#u64))
  intro radix ⟨hr, hrw, hrl⟩
  apply WP.spec_bind mag_zero_spec
  intro zero ⟨hz, hzw, hzl⟩
  apply spec_mono (byte_value_loop_spec bytes offset length radix zero (0#usize)
    ⟨hrw, by simpa using hr, hrl⟩ hbound hindex hcap
    ⟨by simp, hzw, by simpa using Nat.le_of_eq hzl, by simpa [bytePrefix] using hz⟩)
  rintro result ⟨hw, hl, hv⟩
  exact ⟨hw, hl, hv, by rw [hv]; exact bytePrefix_lt _ _ _⟩

def rationalDenominator : num.Q → Nat
  | .Zero => 1
  | .Of _ size => absPosMag size.denom

def actionDenominator (actions : List Std.Usize)
    (probabilities : List num.Q) (state : Std.Usize) (index : Nat) : Nat :=
  if hi : index < actions.length then
    if (actions[index]'hi) = state then
      rationalDenominator (probabilities.getD index .Zero)
    else 1
  else 1

def policyModulus (actions : List Std.Usize)
    (probabilities : List num.Q) (state : Std.Usize) : Nat → Nat
  | 0 => 1
  | n + 1 => (policyModulus actions probabilities state n).lcm
      (actionDenominator actions probabilities state n)

theorem policy_modulus_loop_spec (model : policy_binding.ChoiceDomain)
    (probabilities : Slice num.Q) (state : Std.Usize) (modulus : num.PosMag)
    (action : Std.Usize) (B : Nat)
    (hwf : SliceWF probabilities B)
    (hshape : probabilities.val.length = model.actions.val.length)
    (hindex : model.actions.val.length < Usize.max)
    (hcap : 2 * (1 + model.actions.val.length * B + B) + 2 < Usize.max)
    (hstart : action.val ≤ model.actions.val.length ∧ PosMagWF modulus ∧
      limbCount modulus.mag ≤ 1 + action.val * B ∧
      absPosMag modulus = policyModulus model.actions.val probabilities.val state action.val) :
    policy_entropy.policy_draw_domain_loop model probabilities state modulus action ⦃ result =>
      PosMagWF result ∧ limbCount result.mag ≤ 1 + model.actions.val.length * B ∧
      absPosMag result = policyModulus model.actions.val probabilities.val state model.actions.val.length ⦄ := by
  unfold policy_entropy.policy_draw_domain_loop
  apply loop.spec_decr_nat
    (measure := fun st : num.PosMag × Std.Usize => model.actions.val.length - st.2.val)
    (inv := fun (value, index) => index.val ≤ model.actions.val.length ∧ PosMagWF value ∧
      limbCount value.mag ≤ 1 + index.val * B ∧
      absPosMag value = policyModulus model.actions.val probabilities.val state index.val)
  · rintro ⟨value, index⟩ ⟨hi, hvw, hvl, hv⟩
    dsimp only at *
    unfold policy_entropy.policy_draw_domain_loop.body
    by_cases hlt : index < alloc.vec.Vec.len model.actions
    · rw [ite_eq_left hlt]
      have hin : index.val < model.actions.val.length := by
        simpa [alloc.vec.Vec.len] using hlt
      have hip : index.val < probabilities.val.length := by omega
      have hmul : index.val * B ≤ model.actions.val.length * B := Nat.mul_le_mul_right _ hi
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.actions index
        (by simpa [alloc.vec.Vec.length] using hin))]
      simp only [ok_bind]
      have hstep :
          (if (model.actions.val[index.val]'hin) = state then do
            let q ← Slice.index_usize probabilities index
            match q with
            | .Zero => ok value
            | .Of _ size => do
              let denominator ← num.PosQ.impl.denom size
              policy_entropy.extend_modulus value denominator
          else ok value) ⦃ next => PosMagWF next ∧
            limbCount next.mag ≤ 1 + (index.val + 1) * B ∧
            absPosMag next = policyModulus model.actions.val probabilities.val state (index.val + 1) ⦄ := by
        by_cases hs : (model.actions.val[index.val]'hin) = state
        · rw [ite_eq_left hs]
          rw [eq_ok_of_spec_eq (Slice.index_usize_spec probabilities index
            (by simpa [Slice.length] using hip))]
          simp only [ok_bind]
          have hp := hwf _ (List.getElem_mem hip)
          have hget : probabilities.val.getD index.val .Zero = probabilities.val[index.val]'hip :=
            List.getD_eq_getElem _ _ hip
          cases hq : probabilities.val[index.val]'hip with
          | Zero =>
            rw [spec_ok]
            refine ⟨hvw, by nlinarith, ?_⟩
            simpa only [policyModulus, actionDenominator, dite_eq_left hin, ite_eq_left hs,
              hget, hq, rationalDenominator, Nat.lcm_one_right] using hv
          | Of sign size =>
            have hpw : PosQWF size := by simpa [hq, QWF] using hp.1
            have hpl : limbCount size.denom.mag ≤ B := by
              have hp' : posQLimbs size ≤ B := by simpa [hq, qLimbs] using hp.2
              exact le_trans (Nat.le_max_right _ _) hp'
            simp only [num.PosQ.impl.denom, ok_bind]
            apply spec_mono (extend_modulus_spec value size.denom hvw hpw.2.1 (by omega))
            rintro next ⟨hnw, hnv, hnl⟩
            refine ⟨hnw, by nlinarith, ?_⟩
            simpa only [policyModulus, actionDenominator, dite_eq_left hin, ite_eq_left hs,
              hget, hq, rationalDenominator, hv] using hnv
        · rw [ite_eq_right hs, spec_ok]
          refine ⟨hvw, by nlinarith, ?_⟩
          simpa [policyModulus, actionDenominator, hin, hs] using hv
      apply WP.spec_bind hstep
      intro next ⟨hnw, hnl, hnv⟩
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro nextIndex hnext
      have hnext' : nextIndex.val = index.val + 1 := by simpa using hnext
      rw [spec_ok]
      refine ⟨⟨by dsimp; omega, hnw, ?_, ?_⟩, by dsimp; omega⟩
      · dsimp only; simpa [hnext'] using hnl
      · dsimp only; simpa [hnext'] using hnv
    · rw [ite_eq_right hlt, spec_ok]
      have heq : index.val = model.actions.val.length := by
        have hnot : ¬ index.val < model.actions.val.length := by
          simpa [alloc.vec.Vec.len] using hlt
        omega
      exact ⟨hvw, by simpa [heq] using hvl, by simpa [heq] using hv⟩
  · exact hstart

def ValidRow (model : policy_binding.ChoiceDomain) (probabilities : Slice num.Q)
    (state : Std.Usize) : Prop :=
  state.val < model.states.val ∧
  probabilities.val.length = model.actions.val.length ∧
  Row model.actions.val probabilities.val state

def modulusStorage (model : policy_binding.ChoiceDomain) (B : Nat) : Nat :=
  1 + model.actions.val.length * B

def DomainVerdict (model : policy_binding.ChoiceDomain) (probabilities : Slice num.Q)
    (state : Std.Usize) (B : Nat) : certificate.Verdict policy_entropy.DrawDomain → Prop
  | .Established domain => ValidRow model probabilities state ∧
      DrawDomainFacts domain
        (policyModulus model.actions.val probabilities.val state model.actions.val.length)
        (8 * modulusStorage model B) (modulusStorage model B)
  | .Rejected _ => ¬ ValidRow model probabilities state
  | .Refuted _ _ _ => False

/-- The actual public grid constructor checks the complete probability row and then computes
the least common denominator of precisely the actions available at the recorded state. -/
theorem policy_draw_domain_spec (model : policy_binding.ChoiceDomain)
    (probabilities : Slice num.Q) (state : Std.Usize) (B : Nat)
    (hwf : SliceWF probabilities B) (hindex : model.actions.val.length < Usize.max)
    (hcap : 32 * (model.actions.val.length * (B + 1) + B + 4) < Usize.max) :
    policy_entropy.policy_draw_domain model probabilities state
      ⦃ result => DomainVerdict model probabilities state B result ⦄ := by
  unfold policy_entropy.policy_draw_domain
  apply WP.spec_bind q_zero_spec
  intro zero ⟨hz, hzw, hzl⟩
  apply WP.spec_bind (check_policy_choice_spec model probabilities ⟨state, zero⟩ B hzw hwf hindex
    (by dsimp only; omega))
  intro choice hchoice
  cases choice with
  | Refuted kind loc violation => exact False.elim hchoice
  | Rejected reason =>
    rw [spec_ok]
    intro hvalid
    exact hchoice ⟨hvalid.1, hvalid.2.1, by simp [hz], by simp [hz], hvalid.2.2⟩
  | Established selected =>
    have hvalid : ValidRow model probabilities state :=
      ⟨hchoice.1.1, hchoice.1.2.1, hchoice.1.2.2.2.2⟩
    apply WP.spec_bind posMag_one_spec
    intro one ⟨ho, how, hol⟩
    have hresource : 2 * (1 + model.actions.val.length * B + B) + 2 < Usize.max := by
      simp only [Nat.mul_add, Nat.mul_one] at hcap
      omega
    apply WP.spec_bind (policy_modulus_loop_spec model probabilities state one (0#usize) B
      hwf hvalid.2.1 hindex hresource
      ⟨by simp, how, by simpa using Nat.le_of_eq hol, by simpa [policyModulus] using ho⟩)
    intro modulus ⟨hmw, hml, hmv⟩
    apply WP.spec_bind (byte_domain_spec modulus (8 * modulusStorage model B) (modulusStorage model B)
      hmw hml (magnitude_fits_bytes modulus.mag _ hml) (by
        simp only [modulusStorage, Nat.mul_add, Nat.mul_one] at *
        omega))
    intro domain hdomain
    rw [spec_ok]
    exact ⟨hvalid, by simpa [hmv] using hdomain⟩

def RejectedPrefix (entropy : List Std.U8) (width accepted attempts : Nat) : Prop :=
  ∀ attempt, attempt < attempts →
    accepted ≤ bytePrefix entropy (attempt * width) width

structure CompleteFacts (model : policy_binding.ChoiceDomain) (probabilities : Slice num.Q)
    (state : Std.Usize) (entropy : Slice Std.U8) (domain : policy_entropy.DrawDomain)
    (value : policy_entropy.EntropyChoice) : Prop where
  state_eq : value.choice.state = state
  draw_wf : QWF value.choice.draw
  modulus_eq : value.modulus = domain.modulus
  selected : Interval model.actions.val probabilities.val state (absQ value.choice.draw) value.action.val
  attempts_positive : 0 < value.attempts.val
  consumed_present : value.consumed.val ≤ entropy.val.length
  consumed_eq : value.consumed.val = value.attempts.val * domain.bytes_per_attempt.val
  rejected : RejectedPrefix entropy.val domain.bytes_per_attempt.val
    (absMag domain.accepted_range) (value.attempts.val - 1)
  first_accepted : bytePrefix entropy.val
    ((value.attempts.val - 1) * domain.bytes_per_attempt.val) domain.bytes_per_attempt.val <
    absMag domain.accepted_range
  draw_eq : absQ value.choice.draw =
    ((bytePrefix entropy.val ((value.attempts.val - 1) * domain.bytes_per_attempt.val)
      domain.bytes_per_attempt.val % absPosMag domain.modulus : Nat) : ℚ) / absPosMag domain.modulus

def ProgressFacts (model : policy_binding.ChoiceDomain) (probabilities : Slice num.Q)
    (state : Std.Usize) (entropy : Slice Std.U8) (domain : policy_entropy.DrawDomain) :
    policy_entropy.DrawProgress → Prop
  | .Complete value => CompleteFacts model probabilities state entropy domain value
  | .More missing => ∃ attempts : Nat,
      attempts * domain.bytes_per_attempt.val ≤ entropy.val.length ∧
      entropy.val.length - attempts * domain.bytes_per_attempt.val < domain.bytes_per_attempt.val ∧
      missing.val = domain.bytes_per_attempt.val -
        (entropy.val.length - attempts * domain.bytes_per_attempt.val) ∧
      0 < missing.val ∧ RejectedPrefix entropy.val domain.bytes_per_attempt.val
        (absMag domain.accepted_range) attempts

def ProgressVerdict (model : policy_binding.ChoiceDomain) (probabilities : Slice num.Q)
    (state : Std.Usize) (entropy : Slice Std.U8) (domain : policy_entropy.DrawDomain) :
    certificate.Verdict policy_entropy.DrawProgress → Prop
  | .Established progress => ProgressFacts model probabilities state entropy domain progress
  | .Rejected _ => False
  | .Refuted _ _ _ => False

def ScanInvariant (entropy : Slice Std.U8) (domain : policy_entropy.DrawDomain)
    (offset attempts : Std.Usize) : Prop :=
  offset.val ≤ entropy.val.length ∧ attempts.val ≤ offset.val ∧
  offset.val = attempts.val * domain.bytes_per_attempt.val ∧
  RejectedPrefix entropy.val domain.bytes_per_attempt.val (absMag domain.accepted_range) attempts.val

/-- A valid row cannot be rejected by the entropy scan. Each unsuccessful iteration consumes
one complete rejected block; the zero-byte grid returns its unique residue immediately. -/
theorem choice_from_entropy_loop_spec (model : policy_binding.ChoiceDomain)
    (probabilities : Slice num.Q) (state : Std.Usize) (entropy : Slice Std.U8)
    (domain : policy_entropy.DrawDomain) (offset attempts : Std.Usize) (B D N M : Nat)
    (hwf : SliceWF probabilities B) (hrow : ValidRow model probabilities state)
    (hdomain : DrawDomainFacts domain D N M)
    (hindex : model.actions.val.length < Usize.max)
    (hbytes : entropy.val.length < Usize.max)
    (hcap : 8 * (N + M + model.actions.val.length * (B + 1) + B + 4) < Usize.max)
    (hstart : ScanInvariant entropy domain offset attempts) :
    policy_entropy.choice_from_entropy_loop model probabilities state entropy domain offset attempts
      ⦃ result => ProgressVerdict model probabilities state entropy domain result ⦄ := by
  have hmodsize := hdomain.modulus_size
  have hwidth := hdomain.width_bound
  have haccepted_size := hdomain.accepted_size
  have hpositive : 0 < absMag domain.accepted_range := by
    rw [hdomain.accepted_value]
    apply Nat.mul_pos
    · apply Nat.div_pos hdomain.fits
      rw [← hdomain.modulus_value]
      exact hdomain.modulus_wf.2
    · rw [← hdomain.modulus_value]
      exact hdomain.modulus_wf.2
  unfold policy_entropy.choice_from_entropy_loop
  apply loop.spec_decr_nat
    (measure := fun st : Std.Usize × Std.Usize => entropy.val.length - st.1.val)
    (inv := fun (offset, attempts) => ScanInvariant entropy domain offset attempts)
  · rintro ⟨position, count⟩ ⟨hp, hc, hpc, hrejected⟩
    dsimp only at *
    unfold policy_entropy.choice_from_entropy_loop.body
    apply WP.spec_bind (Usize.sub_spec (x := Slice.len entropy) (y := position)
      (by simpa [Slice.len] using hp))
    intro available ⟨havailable, _⟩
    have havailable' : available.val = entropy.val.length - position.val := by
      simpa [Slice.len] using havailable
    by_cases hshort : available < domain.bytes_per_attempt
    · rw [ite_eq_left hshort]
      have hshort' : available.val < domain.bytes_per_attempt.val := by simpa using hshort
      apply WP.spec_bind (Usize.sub_spec (x := domain.bytes_per_attempt) (y := available) (by omega))
      intro missing ⟨hmissing, _⟩
      rw [spec_ok]
      exact ⟨count.val, by omega, by omega, by omega, by omega, hrejected⟩
    · rw [ite_eq_right hshort]
      have hwidthfits : domain.bytes_per_attempt.val ≤ available.val := by
        have hnot : ¬ available.val < domain.bytes_per_attempt.val := by simpa using hshort
        omega
      apply WP.spec_bind (byte_value_spec entropy position domain.bytes_per_attempt
        (by omega) hbytes (by omega))
      intro candidate ⟨hcw, hcl, hcv, hcrange⟩
      apply WP.spec_bind (Usize.add_spec (x := position) (y := domain.bytes_per_attempt) (by omega))
      intro nextPosition hnextPosition
      apply WP.spec_bind (Usize.add_spec (x := count) (y := 1#usize) (by simp; omega))
      intro nextCount hnextCount
      have hnextCount' : nextCount.val = count.val + 1 := by simpa using hnextCount
      have reject_case (hge : absMag domain.accepted_range ≤ absMag candidate) :
          (if domain.bytes_per_attempt = 0#usize then
            ok (ControlFlow.done (.Rejected certificate.RejectReason.InvalidProbabilityLaw))
          else ok (ControlFlow.cont (nextPosition, nextCount))) ⦃ result =>
            match result with
            | .done verdict => ProgressVerdict model probabilities state entropy domain verdict
            | .cont st => ScanInvariant entropy domain st.1 st.2 ∧
                entropy.val.length - st.1.val < entropy.val.length - position.val ⦄ := by
        have hnonzero : domain.bytes_per_attempt ≠ 0#usize := by
          intro hzero
          have hz : absMag candidate = 0 := by simpa [hzero, bytePrefix] using hcv
          omega
        have hwidthpos : 0 < domain.bytes_per_attempt.val := by
          by_contra h
          apply hnonzero
          exact UScalar.eq_of_val_eq (by simp; omega)
        rw [ite_eq_right hnonzero, spec_ok]
        refine ⟨⟨by dsimp; omega, by dsimp; omega, ?_, ?_⟩, by dsimp; omega⟩
        · dsimp only
          rw [hnextPosition, hnextCount', hpc, Nat.add_mul, Nat.one_mul]
        · intro attempt hattempt
          have halt : attempt ≤ count.val := by dsimp at hattempt; omega
          rcases Nat.lt_or_eq_of_le halt with hbefore | hlast
          · exact hrejected attempt hbefore
          · subst attempt
            simpa [hcv, hpc] using hge
      apply WP.spec_bind (mag_compare_spec candidate domain.accepted_range hcw hdomain.accepted_wf)
      intro comparison hcomparison
      cases comparison with
      | Less =>
        simp only [ok_bind, ↓reduceIte]
        have hhit : absMag candidate < absMag domain.accepted_range := hcomparison
        apply WP.spec_bind (mag_div_rem_spec candidate domain.modulus hcw hdomain.modulus_wf (by omega))
        intro dr ⟨_, hrw, _, _, hrl, _, hrv⟩
        rw [posMag_clone_eq]
        simp only [ok_bind]
        apply WP.spec_bind (q_from_ratio_spec .Pos dr.rem domain.modulus hrw hdomain.modulus_wf (by omega))
        intro draw ⟨hdv, hdw, hdl⟩
        have hdraw : absQ draw =
            ((bytePrefix entropy.val position.val domain.bytes_per_attempt.val % absPosMag domain.modulus : Nat) : ℚ) /
              absPosMag domain.modulus := by
          simpa [absSignQ, hrv, hcv] using hdv
        have hmodpos : (0 : ℚ) < absPosMag domain.modulus := by
          exact_mod_cast hdomain.modulus_wf.2
        have hdraw_nonnegative : 0 ≤ absQ draw := by rw [hdraw]; positivity
        have hdraw_lt : absQ draw < 1 := by
          rw [hdraw, div_lt_one hmodpos]
          exact_mod_cast Nat.mod_lt
            (bytePrefix entropy.val position.val domain.bytes_per_attempt.val) hdomain.modulus_wf.2
        apply WP.spec_bind (check_policy_choice_spec model probabilities ⟨state, draw⟩ B hdw hwf hindex
          (by dsimp only; omega))
        intro selected hselected
        cases selected with
        | Rejected reason =>
          exact False.elim (hselected ⟨hrow.1, hrow.2.1, hdraw_nonnegative, hdraw_lt, hrow.2.2⟩)
        | Refuted kind loc violation => exact False.elim hselected
        | Established action =>
          rw [spec_ok]
          refine ⟨rfl, hdw, rfl, hselected.2, by dsimp; omega, by dsimp; omega, ?_, ?_, ?_, ?_⟩
          · dsimp only
            rw [hnextPosition, hnextCount', hpc, Nat.add_mul, Nat.one_mul]
          · simpa [hnextCount'] using hrejected
          · simpa [hnextCount', hpc, hcv] using hhit
          · simpa [hnextCount', hpc] using hdraw
      | Equal =>
        simp only [ok_bind, Bool.false_eq_true, ↓reduceIte]
        apply spec_mono (reject_case (by dsimp [cmpRel] at hcomparison; omega))
        intro result hresult
        cases result <;> simpa [ScanInvariant] using hresult
      | Greater =>
        simp only [ok_bind, Bool.false_eq_true, ↓reduceIte]
        apply spec_mono (reject_case (by dsimp [cmpRel] at hcomparison; omega))
        intro result hresult
        cases result <;> simpa [ScanInvariant] using hresult
  · exact hstart

def EntropyVerdict (model : policy_binding.ChoiceDomain) (probabilities : Slice num.Q)
    (state : Std.Usize) (entropy : Slice Std.U8) (B : Nat) :
    certificate.Verdict policy_entropy.DrawProgress → Prop
  | .Established progress => ValidRow model probabilities state ∧
      ∃ domain, DrawDomainFacts domain
        (policyModulus model.actions.val probabilities.val state model.actions.val.length)
        (8 * modulusStorage model B) (modulusStorage model B) ∧
        ProgressFacts model probabilities state entropy domain progress
  | .Rejected _ => ¬ ValidRow model probabilities state
  | .Refuted _ _ _ => False

/-- Refinement of the actual public sampler, with only representation and machine-resource
premises. Success names the first accepted retained block; `More` accounts for every supplied
complete block and the exact number of missing bytes; an invalid row is rejected. -/
theorem choice_from_entropy_spec (model : policy_binding.ChoiceDomain)
    (probabilities : Slice num.Q) (state : Std.Usize) (entropy : Slice Std.U8) (B : Nat)
    (hwf : SliceWF probabilities B) (hindex : model.actions.val.length < Usize.max)
    (hbytes : entropy.val.length < Usize.max)
    (hcap : 128 * (model.actions.val.length * (B + 1) + B + 4) < Usize.max) :
    policy_entropy.choice_from_entropy model probabilities state entropy
      ⦃ result => EntropyVerdict model probabilities state entropy B result ⦄ := by
  unfold policy_entropy.choice_from_entropy
  apply WP.spec_bind (policy_draw_domain_spec model probabilities state B hwf hindex (by omega))
  intro verdict hverdict
  cases verdict with
  | Rejected reason => simpa [spec_ok, EntropyVerdict, DomainVerdict] using hverdict
  | Refuted kind loc violation => exact False.elim hverdict
  | Established domain =>
    apply spec_mono (choice_from_entropy_loop_spec model probabilities state entropy domain
      (0#usize) (0#usize) B _ _ _ hwf hverdict.1 hverdict.2 hindex hbytes (by
        simp only [modulusStorage, Nat.mul_add, Nat.mul_one] at *
        omega) (by simp [ScanInvariant, RejectedPrefix]))
    intro result hresult
    cases result with
    | Rejected reason => exact False.elim hresult
    | Refuted kind loc violation => exact False.elim hresult
    | Established progress => exact ⟨hverdict.1, domain, hverdict.2, hresult⟩

theorem policyModulus_common (actions : List Std.Usize)
    (probabilities : List num.Q) (state : Std.Usize) (count index : Nat) (hi : index < count) :
    actionDenominator actions probabilities state index ∣ policyModulus actions probabilities state count := by
  induction count with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hbefore | hlast
    · exact dvd_trans (ih hbefore) (Nat.dvd_lcm_left _ _)
    · subst index
      exact Nat.dvd_lcm_right _ _

theorem rational_on_grid (q : num.Q) (D : Nat) (hw : QWF q)
    (hn : 0 ≤ absQ q) (hd : 0 < D) (hdiv : rationalDenominator q ∣ D) :
    ∃ units : Nat, absQ q = (units : ℚ) / D := by
  have hdz : (D : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  cases q with
  | Zero => exact ⟨0, by simp [absQ]⟩
  | Of sign size =>
    have hsize : PosQWF size := hw
    have hden : (absPosMag size.denom : ℚ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hsize.2.1.2
    obtain ⟨k, hk⟩ := hdiv
    cases sign with
    | Neg =>
      have hpositive := absPosQ_pos size hsize
      simp only [absQ, absSignQ, neg_mul, one_mul] at hn
      linarith
    | Pos =>
      refine ⟨absPosMag size.numer * k, (eq_div_iff hdz).mpr ?_⟩
      simp only [absQ, absSignQ, one_mul]
      change D = absPosMag size.denom * k at hk
      rw [hk]
      simp only [absPosQ, Nat.cast_mul]
      field_simp

theorem weight_nonnegative (actions : List Std.Usize)
    (probabilities : List num.Q) (state : Std.Usize) (hrow : Row actions probabilities state)
    (index : Nat) : 0 ≤ weight actions probabilities state index := by
  unfold weight
  split
  · rename_i hi
    split
    · rename_i hs
      exact hrow.1 index hi hi hs
    · exact le_rfl
  · exact le_rfl

theorem mass_monotone (actions : List Std.Usize)
    (probabilities : List num.Q) (state : Std.Usize) (hrow : Row actions probabilities state) :
    Monotone (mass actions probabilities state) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [mass, Finset.sum_range_succ]
  exact le_add_of_nonneg_right (weight_nonnegative actions probabilities state hrow n)

theorem mass_on_grid (model : policy_binding.ChoiceDomain) (probabilities : Slice num.Q)
    (state : Std.Usize) (B : Nat) (hwf : SliceWF probabilities B)
    (hrow : ValidRow model probabilities state)
    (hd : 0 < policyModulus model.actions.val probabilities.val state model.actions.val.length)
    (count : Nat) (hcount : count ≤ model.actions.val.length) :
    ∃ units : Nat, mass model.actions.val probabilities.val state count = (units : ℚ) /
      policyModulus model.actions.val probabilities.val state model.actions.val.length := by
  induction count with
  | zero => exact ⟨0, by simp [mass]⟩
  | succ n ih =>
    have hn : n < model.actions.val.length := by omega
    obtain ⟨before, hbefore⟩ := ih (by omega)
    have hunit : ∃ units : Nat, weight model.actions.val probabilities.val state n = (units : ℚ) /
        policyModulus model.actions.val probabilities.val state model.actions.val.length := by
      by_cases hs : (model.actions.val[n]'hn) = state
      · have hip : n < probabilities.val.length := by have := hrow.2.1; omega
        have hget : probabilities.val.getD n .Zero = probabilities.val[n]'hip := List.getD_eq_getElem _ _ hip
        have hp := hwf _ (List.getElem_mem hip)
        have hnonnegative := hrow.2.2.1 n hn hn hs
        have hdiv := policyModulus_common model.actions.val probabilities.val state model.actions.val.length n hn
        simp only [actionDenominator, dite_eq_left hn, ite_eq_left hs, hget] at hdiv
        obtain ⟨units, hu⟩ := rational_on_grid _ _ hp.1 (by simpa only [hget] using hnonnegative) hd hdiv
        exact ⟨units, by simpa only [weight, dite_eq_left hn, ite_eq_left hs, hget] using hu⟩
      · exact ⟨0, by simp [weight, hn, hs]⟩
    obtain ⟨units, hu⟩ := hunit
    refine ⟨before + units, ?_⟩
    have hstep : mass model.actions.val probabilities.val state (n + 1) =
        mass model.actions.val probabilities.val state n + weight model.actions.val probabilities.val state n := by
      simp only [mass, Finset.sum_range_succ]
    rw [hstep, hbefore, hu, Nat.cast_add, add_div]

theorem action_grid_endpoints (model : policy_binding.ChoiceDomain) (probabilities : Slice num.Q)
    (state : Std.Usize) (B D : Nat) (hwf : SliceWF probabilities B)
    (hrow : ValidRow model probabilities state)
    (hD : D = policyModulus model.actions.val probabilities.val state model.actions.val.length)
    (hd : 0 < D) (action : Nat) (ha : action < model.actions.val.length) :
    ∃ lower upper : Nat, lower ≤ upper ∧ upper ≤ D ∧
      mass model.actions.val probabilities.val state action = (lower : ℚ) / D ∧
      mass model.actions.val probabilities.val state (action + 1) = (upper : ℚ) / D ∧
      weight model.actions.val probabilities.val state action = ((upper - lower : Nat) : ℚ) / D := by
  have hd' : (0 : ℚ) < D := by exact_mod_cast hd
  obtain ⟨lower, hl⟩ := mass_on_grid model probabilities state B hwf hrow (by simpa [hD] using hd) action (by omega)
  obtain ⟨upper, hu⟩ := mass_on_grid model probabilities state B hwf hrow (by simpa [hD] using hd) (action + 1) (by omega)
  rw [← hD] at hl hu
  have hmono := mass_monotone model.actions.val probabilities.val state hrow.2.2
  have hle := hmono (show action ≤ action + 1 by omega)
  rw [hl, hu, div_le_div_iff_of_pos_right hd'] at hle
  have hlu : lower ≤ upper := by exact_mod_cast hle
  have hleone := hmono (show action + 1 ≤ model.actions.val.length by omega)
  rw [hu, hrow.2.2.2, div_le_one hd'] at hleone
  have huD : upper ≤ D := by exact_mod_cast hleone
  refine ⟨lower, upper, hlu, huD, hl, hu, ?_⟩
  have hsucc : mass model.actions.val probabilities.val state (action + 1) =
      mass model.actions.val probabilities.val state action + weight model.actions.val probabilities.val state action := by
    simp [mass, Finset.sum_range_succ]
  rw [hl, hu] at hsucc
  rw [Nat.cast_sub hlu, sub_div]
  linarith

noncomputable def acceptedActionCandidates (actions : List Std.Usize)
    (probabilities : List num.Q) (state : Std.Usize) (accepted D action : Nat) : Finset Nat := by
  classical
  exact (Finset.range accepted).filter (fun candidate =>
    Interval actions probabilities state (((candidate % D : Nat) : ℚ) / D) action)

/-- For an actual constructed domain, the fraction of accepted byte-block integers selecting
each available action equals that action's exact declared probability. Combined with the
first-accepted scan, independent uniform blocks give the same law after any rejected prefix. -/
theorem constructed_domain_action_frequency (model : policy_binding.ChoiceDomain)
    (probabilities : Slice num.Q) (state : Std.Usize) (domain : policy_entropy.DrawDomain)
    (B D N M : Nat) (hwf : SliceWF probabilities B) (hrow : ValidRow model probabilities state)
    (hdomain : DrawDomainFacts domain D N M)
    (hD : D = policyModulus model.actions.val probabilities.val state model.actions.val.length)
    (action : Nat) (ha : action < model.actions.val.length)
    (hs : (model.actions.val[action]'ha) = state) :
    ((acceptedActionCandidates model.actions.val probabilities.val state
      (absMag domain.accepted_range) D action).card : ℚ) /
      (absMag domain.accepted_range : ℚ) = absQ (probabilities.val.getD action .Zero) := by
  classical
  unfold acceptedActionCandidates
  have hd : 0 < D := by rw [← hdomain.modulus_value]; exact hdomain.modulus_wf.2
  have hd' : (0 : ℚ) < D := by exact_mod_cast hd
  obtain ⟨lower, upper, _, huD, hl, hu, hweight⟩ :=
    action_grid_endpoints model probabilities state B D hwf hrow hD hd action ha
  have hinterval (candidate : Nat) :
      Interval model.actions.val probabilities.val state (((candidate % D : Nat) : ℚ) / D) action ↔
      lower ≤ candidate % D ∧ candidate % D < upper := by
    simp only [Interval, hl, hu]
    constructor
    · rintro ⟨_, _, hlo, hup⟩
      rw [div_le_div_iff_of_pos_right hd'] at hlo
      rw [div_lt_div_iff_of_pos_right hd'] at hup
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hup⟩
    · rintro ⟨hlo, hup⟩
      refine ⟨ha, hs, ?_, ?_⟩
      · exact (div_le_div_iff_of_pos_right hd').mpr (by exact_mod_cast hlo)
      · exact (div_lt_div_iff_of_pos_right hd').mpr (by exact_mod_cast hup)
  have hfilter : (Finset.range (absMag domain.accepted_range)).filter (fun candidate =>
      Interval model.actions.val probabilities.val state (((candidate % D : Nat) : ℚ) / D) action) =
      (Finset.range (absMag domain.accepted_range)).filter (fun candidate =>
        lower ≤ candidate % D ∧ candidate % D < upper) := by
    ext candidate
    simp only [Finset.mem_filter, hinterval]
  rw [hfilter, hdomain.accepted_value]
  rw [SemArb.Realization.PolicyEntropy.uniform_policy_interval _ D lower upper hd hdomain.fits huD]
  simpa [weight, ha, hs] using hweight.symm

def blockValue : {width : Nat} → (Fin width → Fin 256) → Nat
  | 0, _ => 0
  | n + 1, bytes => blockValue (fun index => bytes index.castSucc) * 256 + (bytes (Fin.last n)).val

theorem blockValue_bound {width : Nat} (bytes : Fin width → Fin 256) :
    blockValue bytes < 256 ^ width := by
  induction width with
  | zero => simp [blockValue]
  | succ n ih =>
    have hp := ih (fun index => bytes index.castSucc)
    have hd := (bytes (Fin.last n)).isLt
    simp only [blockValue, pow_succ]
    omega

theorem blockValue_injective (width : Nat) :
    Function.Injective (@blockValue width) := by
  intro a b heq
  induction width with
  | zero => funext index; exact Fin.elim0 index
  | succ n ih =>
    have hal := (a (Fin.last n)).isLt
    have hbl := (b (Fin.last n)).isLt
    have hprefix : blockValue (fun index => a index.castSucc) =
        blockValue (fun index => b index.castSucc) := by
      simp only [blockValue] at heq
      omega
    have hlast : a (Fin.last n) = b (Fin.last n) := by
      apply Fin.ext
      simp only [blockValue] at heq
      omega
    have hprevious := ih hprefix
    funext index
    refine Fin.lastCases hlast (fun j => ?_) index
    exact congrFun hprevious j

theorem blockValue_surjective (width value : Nat) (hvalue : value < 256 ^ width) :
    ∃ bytes : Fin width → Fin 256, blockValue bytes = value := by
  induction width generalizing value with
  | zero =>
    have hv : value = 0 := by simpa using hvalue
    exact ⟨fun index => Fin.elim0 index, by simp [blockValue, hv]⟩
  | succ n ih =>
    have hquot : value / 256 < 256 ^ n :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hvalue)
    obtain ⟨initialBytes, hprefix⟩ := ih _ hquot
    let last : Fin 256 := ⟨value % 256, Nat.mod_lt _ (by decide)⟩
    refine ⟨Fin.snoc initialBytes last, ?_⟩
    simp only [blockValue, Fin.snoc_castSucc, Fin.snoc_last, hprefix]
    have hsplit := Nat.div_add_mod value 256
    dsimp only [last]
    omega

def byteCoordinates (bytes : List Std.U8) (offset width : Nat) : Fin width → Fin 256 :=
  fun index => ⟨(bytes.getD (offset + index.val) (0#u8)).val,
    (bytes.getD (offset + index.val) (0#u8)).bv.isLt⟩

/-- The bijective integer encoding is the value computed by the actual native-byte reader. -/
theorem bytePrefix_coordinates (bytes : List Std.U8) (offset width : Nat) :
    blockValue (byteCoordinates bytes offset width) = bytePrefix bytes offset width := by
  induction width with
  | zero => rfl
  | succ n ih =>
    simp only [blockValue, byteCoordinates, Fin.val_castSucc, Fin.val_last, bytePrefix]
    rw [show blockValue (fun index : Fin n =>
      (⟨(bytes.getD (offset + index.val) (0#u8)).val,
        (bytes.getD (offset + index.val) (0#u8)).bv.isLt⟩ : Fin 256)) =
        bytePrefix bytes offset n from ih]

noncomputable def blockPreimages (width : Nat) (candidates : Finset Nat) :
    Finset (Fin width → Fin 256) := by
  classical
  exact Finset.univ.filter (fun bytes => blockValue bytes ∈ candidates)

theorem block_preimage_card (width : Nat) (candidates : Finset Nat)
    (hbound : ∀ candidate ∈ candidates, candidate < 256 ^ width) :
    (blockPreimages width candidates).card = candidates.card := by
  classical
  apply Finset.card_bij (fun bytes _ => blockValue bytes)
  · intro bytes hbytes
    exact (Finset.mem_filter.mp hbytes).2
  · intro a _ b _ heq
    exact blockValue_injective width heq
  · intro candidate hcandidate
    obtain ⟨bytes, hbytes⟩ := blockValue_surjective width candidate (hbound candidate hcandidate)
    exact ⟨bytes, by simp [blockPreimages, hbytes, hcandidate], hbytes⟩

/-- Uniform fixed-width byte tuples induce the exact policy mass among accepted blocks.
The numerator counts native byte values through the same big-endian encoding refined above;
the denominator counts all accepted byte tuples, including the empty tuple for modulus one. -/
theorem uniform_byte_block_action (model : policy_binding.ChoiceDomain)
    (probabilities : Slice num.Q) (state : Std.Usize) (domain : policy_entropy.DrawDomain)
    (B D N M : Nat) (hwf : SliceWF probabilities B) (hrow : ValidRow model probabilities state)
    (hdomain : DrawDomainFacts domain D N M)
    (hD : D = policyModulus model.actions.val probabilities.val state model.actions.val.length)
    (action : Nat) (ha : action < model.actions.val.length)
    (hs : (model.actions.val[action]'ha) = state) :
    ((blockPreimages domain.bytes_per_attempt.val
      (acceptedActionCandidates model.actions.val probabilities.val state
        (absMag domain.accepted_range) D action)).card : ℚ) /
      (blockPreimages domain.bytes_per_attempt.val (Finset.range (absMag domain.accepted_range))).card =
      absQ (probabilities.val.getD action .Zero) := by
  have haccepted : absMag domain.accepted_range ≤ 256 ^ domain.bytes_per_attempt.val := by
    rw [hdomain.accepted_value, ← hdomain.range_value]
    exact Nat.div_mul_le_self _ _
  rw [block_preimage_card _ _ (by
    intro candidate hc
    have hc' : candidate < absMag domain.accepted_range := by
      classical
      exact Finset.mem_range.mp (Finset.mem_filter.mp hc).1
    omega)]
  rw [block_preimage_card _ _ (by
    intro candidate hc
    have hc' := Finset.mem_range.mp hc
    omega), Finset.card_range]
  exact constructed_domain_action_frequency model probabilities state domain B D N M
    hwf hrow hdomain hD action ha hs

end SemArb.Realization.PolicyEntropyKernel
