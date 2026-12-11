import SemArb.Realization.Numbers

/-! Structural clock support and joint occupation moments are separate quantities. A finite
occupation moment is compatible with an unbounded support, while a zero-probability outcome
cannot contribute occupation. These are refinements of the actual extracted checks. -/

set_option autoImplicit false

namespace SemArb.Realization.PolicyCertificate

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers

structure ClockFits (clock : policy_certificate.PolicyClock) (B : Nat) : Prop where
  earliest_wf : QWF clock.earliest
  earliest_size : qLimbs clock.earliest ≤ B
  latest : ∀ value, clock.latest = .Some value → QWF value ∧ qLimbs value ≤ B

def ClockOrdered (clock : policy_certificate.PolicyClock) : Prop :=
  0 ≤ absQ clock.earliest ∧
    match clock.latest with
    | .None => True
    | .Some value => absQ clock.earliest ≤ absQ value

def OccupationUpper (clock : policy_certificate.PolicyClock) (probability occupation : ℚ) : Prop :=
  match clock.latest with
  | .None => True
  | .Some value => absQ clock.earliest ≤ absQ value ∧ occupation ≤ probability * absQ value

def OccupationAllowed (clock : policy_certificate.PolicyClock) (probability occupation : ℚ) : Prop :=
  0 ≤ absQ clock.earliest ∧ 0 ≤ probability ∧ 0 ≤ occupation ∧
    (probability = 0 → occupation = 0) ∧
    probability * absQ clock.earliest ≤ occupation ∧ OccupationUpper clock probability occupation

def SupportVerdict (claim : Prop) : certificate.Verdict Unit → Prop
  | .Established _ => claim
  | .Refuted _ _ _ | .Rejected _ => ¬ claim

private def occupationUpperCheck (clock : policy_certificate.PolicyClock)
    (probability occupation : num.Q) : Result (certificate.Verdict Unit) := do
  match clock.latest with
  | .None => ok (.Established ())
  | .Some value =>
    let difference ← num.Q.sub value clock.earliest
    let unordered ← num.Q.is_negative difference
    if unordered then policy_domain.rejected Unit .PolicyDurationNonPositive
    else
      let upper ← num.Q.mul probability value
      let room ← num.Q.sub upper occupation
      let exceeded ← num.Q.is_negative room
      if exceeded then policy_domain.rejected Unit .PolicyDurationNonPositive
      else ok (.Established ())

private theorem occupation_upper_spec (clock : policy_certificate.PolicyClock)
    (probability occupation : num.Q) (B : Nat)
    (hc : ClockFits clock B) (hp : QWF probability) (hm : QWF occupation)
    (hpl : qLimbs probability ≤ B) (hml : qLimbs occupation ≤ B)
    (hcap : 8 * B + 16 < Usize.max) :
    occupationUpperCheck clock probability occupation ⦃ result =>
      SupportVerdict (OccupationUpper clock (absQ probability) (absQ occupation)) result ⦄ := by
  unfold occupationUpperCheck
  cases hl : clock.latest with
  | None => simp [OccupationUpper, hl, SupportVerdict]
  | Some value =>
    have hv := hc.latest value hl
    apply WP.spec_bind (q_sub_spec value clock.earliest hv.1 hc.earliest_wf (by have := hc.earliest_size; omega))
    intro difference ⟨hd, hdwf, _⟩
    apply WP.spec_bind (q_is_negative_spec difference hdwf)
    intro negative hnegative
    by_cases hn : negative = true
    · rw [ite_eq_left hn]
      simp only [policy_domain.rejected, spec_ok, SupportVerdict, OccupationUpper, hl]
      intro h
      have := hnegative.mp hn
      rw [hd] at this
      linarith [h.1]
    · rw [ite_eq_right hn]
      have hordered : absQ clock.earliest ≤ absQ value := by
        have hnonneg : 0 ≤ absQ difference := le_of_not_gt (fun h => hn (hnegative.mpr h))
        rw [hd] at hnonneg
        linarith
      apply WP.spec_bind (q_mul_spec probability value hp hv.1 (by omega))
      intro upper ⟨hu, huwf, hul⟩
      apply WP.spec_bind (q_sub_spec upper occupation huwf hm (by omega))
      intro room ⟨hr, hrwf, _⟩
      apply WP.spec_bind (q_is_negative_spec room hrwf)
      intro below hbelow
      by_cases hb : below = true
      · rw [ite_eq_left hb]
        simp only [policy_domain.rejected, spec_ok, SupportVerdict, OccupationUpper, hl]
        intro h
        have := hbelow.mp hb
        rw [hr, hu] at this
        linarith [h.2]
      · rw [ite_eq_right hb, spec_ok]
        simp only [SupportVerdict, OccupationUpper, hl]
        refine ⟨hordered, ?_⟩
        have hnonneg : 0 ≤ absQ room := le_of_not_gt (fun h => hb (hbelow.mpr h))
        rw [hr, hu] at hnonneg
        linarith

private def occupationTail (clock : policy_certificate.PolicyClock)
    (probability occupation : num.Q) : Result (certificate.Verdict Unit) := do
  let lower ← num.Q.mul probability clock.earliest
  let room ← num.Q.sub occupation lower
  let negative ← num.Q.is_negative room
  if negative then policy_domain.rejected Unit .PolicyDurationNonPositive
  else occupationUpperCheck clock probability occupation

private theorem occupation_tail_spec (clock : policy_certificate.PolicyClock)
    (probability occupation : num.Q) (B : Nat)
    (hc : ClockFits clock B) (hp : QWF probability) (hm : QWF occupation)
    (hpl : qLimbs probability ≤ B) (hml : qLimbs occupation ≤ B)
    (hcap : 8 * B + 16 < Usize.max) :
    occupationTail clock probability occupation ⦃ result =>
      SupportVerdict (absQ probability * absQ clock.earliest ≤ absQ occupation ∧
        OccupationUpper clock (absQ probability) (absQ occupation)) result ⦄ := by
  unfold occupationTail
  apply WP.spec_bind (q_mul_spec probability clock.earliest hp hc.earliest_wf (by have := hc.earliest_size; omega))
  intro lower ⟨hl, hlwf, hll⟩
  apply WP.spec_bind (q_sub_spec occupation lower hm hlwf (by have := hc.earliest_size; omega))
  intro room ⟨hr, hrwf, _⟩
  apply WP.spec_bind (q_is_negative_spec room hrwf)
  intro negative hnegative
  by_cases hn : negative = true
  · rw [ite_eq_left hn]
    simp only [policy_domain.rejected, spec_ok, SupportVerdict]
    intro h
    have := hnegative.mp hn
    rw [hr, hl] at this
    linarith [h.1]
  · rw [ite_eq_right hn]
    have hbound : absQ probability * absQ clock.earliest ≤ absQ occupation := by
      have hnonneg : 0 ≤ absQ room := le_of_not_gt (fun h => hn (hnegative.mpr h))
      rw [hr, hl] at hnonneg
      linarith
    refine spec_mono (occupation_upper_spec clock probability occupation B hc hp hm hpl hml hcap) ?_
    intro result hresult
    cases result with
    | Established checked => exact ⟨hbound, hresult⟩
    | Refuted kind loc violation => exact fun h => hresult h.2
    | Rejected reason => exact fun h => hresult h.2

theorem check_occupation_support_spec (clock : policy_certificate.PolicyClock)
    (probability occupation : num.Q) (B : Nat)
    (hc : ClockFits clock B) (hp : QWF probability) (hm : QWF occupation)
    (hpl : qLimbs probability ≤ B) (hml : qLimbs occupation ≤ B)
    (hcap : 8 * B + 16 < Usize.max) :
    policy_domain.check_occupation_support clock probability occupation ⦃ result =>
      SupportVerdict (OccupationAllowed clock (absQ probability) (absQ occupation)) result ⦄ := by
  unfold policy_domain.check_occupation_support
  apply WP.spec_bind (q_is_negative_spec clock.earliest hc.earliest_wf)
  intro earliest_negative he
  by_cases hen : earliest_negative = true
  · rw [ite_eq_left hen]
    simp only [policy_domain.rejected, spec_ok, SupportVerdict, OccupationAllowed]
    exact fun h => (not_lt_of_ge h.1) (he.mp hen)
  · rw [ite_eq_right hen]
    have he0 : 0 ≤ absQ clock.earliest := le_of_not_gt (fun h => hen (he.mpr h))
    apply WP.spec_bind (q_is_negative_spec probability hp)
    intro pnegative hpn
    by_cases hnp : pnegative = true
    · rw [ite_eq_left hnp]
      simp only [policy_domain.rejected, spec_ok, SupportVerdict, OccupationAllowed]
      exact fun h => (not_lt_of_ge h.2.1) (hpn.mp hnp)
    · rw [ite_eq_right hnp]
      have hp0 : 0 ≤ absQ probability := le_of_not_gt (fun h => hnp (hpn.mpr h))
      apply WP.spec_bind (q_is_negative_spec occupation hm)
      intro mnegative hmn
      by_cases hnm : mnegative = true
      · rw [ite_eq_left hnm]
        simp only [policy_domain.rejected, spec_ok, SupportVerdict, OccupationAllowed]
        exact fun h => (not_lt_of_ge h.2.2.1) (hmn.mp hnm)
      · rw [ite_eq_right hnm]
        have hm0 : 0 ≤ absQ occupation := le_of_not_gt (fun h => hnm (hmn.mpr h))
        apply WP.spec_bind (q_is_zero_spec probability hp)
        intro pzero hpz
        by_cases hpzero : pzero = true
        · rw [ite_eq_left hpzero]
          apply WP.spec_bind (q_is_zero_spec occupation hm)
          intro mzero hmz
          by_cases hmzero : mzero = true
          · rw [ite_eq_left hmzero]
            change occupationTail clock probability occupation ⦃ _ ⦄
            refine spec_mono (occupation_tail_spec clock probability occupation B hc hp hm hpl hml hcap) ?_
            intro result hresult
            cases result with
            | Established checked => exact ⟨he0, hp0, hm0, fun _ => hmz.mp hmzero, hresult⟩
            | Refuted kind loc violation => exact fun h => hresult h.2.2.2.2
            | Rejected reason => exact fun h => hresult h.2.2.2.2
          · rw [ite_eq_right hmzero]
            simp only [policy_domain.rejected, spec_ok, SupportVerdict, OccupationAllowed]
            exact fun h => hmzero (hmz.mpr (h.2.2.2.1 (hpz.mp hpzero)))
        · rw [ite_eq_right hpzero]
          change occupationTail clock probability occupation ⦃ _ ⦄
          refine spec_mono (occupation_tail_spec clock probability occupation B hc hp hm hpl hml hcap) ?_
          intro result hresult
          cases result with
          | Established checked => exact ⟨he0, hp0, hm0, fun h => False.elim (hpzero (hpz.mpr h)), hresult⟩
          | Refuted kind loc violation => exact fun h => hresult h.2.2.2.2
          | Rejected reason => exact fun h => hresult h.2.2.2.2

/-- Every structural outcome contributes its own probability/occupation support condition. -/
def ActionOccupation (outcomes : Slice policy_certificate.PolicyOutcome)
    (probability occupation : Slice num.Q) : Prop :=
  ∀ (i : Nat) (hi : i < outcomes.val.length),
    OccupationAllowed (outcomes.val[i]'hi).clock
      (absQ (probability.val.getD i .Zero)) (absQ (occupation.val.getD i .Zero))

private def OccupationFailure (claim : Prop) : certificate.Verdict Unit → Prop
  | .Established _ => False
  | .Refuted _ _ _ | .Rejected _ => ¬ claim

private def OccupationScan (outcomes : Slice policy_certificate.PolicyOutcome)
    (probability occupation : Slice num.Q) : opt.Opt (certificate.Verdict Unit) → Prop
  | .None => ActionOccupation outcomes probability occupation
  | .Some result => OccupationFailure (ActionOccupation outcomes probability occupation) result

/-- The stopped scan preserves the first actual invalid outcome, including outcomes with zero
probability. No admissible-support premise is supplied to the executable check. -/
theorem check_action_occupation_spec (outcomes : Slice policy_certificate.PolicyOutcome)
    (probability occupation : Slice num.Q) (B : Nat)
    (hp : probability.val.length = outcomes.val.length)
    (hm : occupation.val.length = outcomes.val.length)
    (hc : ∀ out ∈ outcomes.val, ClockFits out.clock B)
    (hpwf : ∀ p ∈ probability.val, QWF p ∧ qLimbs p ≤ B)
    (hmwf : ∀ m ∈ occupation.val, QWF m ∧ qLimbs m ≤ B)
    (hindex : outcomes.val.length < Usize.max)
    (hcap : 8 * B + 16 < Usize.max) :
    policy_domain.check_action_occupation outcomes probability occupation ⦃ result =>
      SupportVerdict (ActionOccupation outcomes probability occupation) result ⦄ := by
  unfold policy_domain.check_action_occupation
  have hps : Slice.len outcomes = Slice.len probability := UScalar.eq_of_val_eq (by simpa [Slice.len] using hp.symm)
  have hms : Slice.len outcomes = Slice.len occupation := UScalar.eq_of_val_eq (by simpa [Slice.len] using hm.symm)
  simp only [← hps, ← hms, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have scan : policy_domain.check_action_occupation_loop outcomes probability occupation
      0#usize false .None ⦃ result => OccupationScan outcomes probability occupation result ⦄ := by
    unfold policy_domain.check_action_occupation_loop
    apply loop.spec_decr_nat
      (measure := fun st : Std.Usize × Bool × opt.Opt (certificate.Verdict Unit) =>
        outcomes.val.length - st.1.val)
      (inv := fun st => st.1.val ≤ outcomes.val.length ∧
        match st.2.2 with
        | .None => st.2.1 = false ∧ ∀ (i : Nat) (hi : i < outcomes.val.length), i < st.1.val →
            OccupationAllowed (outcomes.val[i]'hi).clock
              (absQ (probability.val.getD i .Zero)) (absQ (occupation.val.getD i .Zero))
        | .Some result => st.2.1 = true ∧
            OccupationFailure (ActionOccupation outcomes probability occupation) result)
    · rintro ⟨index, stopped, failure⟩ ⟨hile, hprior⟩
      dsimp only at *
      unfold policy_domain.check_action_occupation_loop.body
      by_cases hlt : index < Slice.len outcomes
      · rw [ite_eq_left hlt]
        have hi : index.val < outcomes.val.length := by simpa [Slice.len] using hlt
        cases hf : failure with
        | Some failed =>
          rw [hf] at hprior
          rw [hprior.1]
          simpa [OccupationScan] using hprior.2
        | None =>
          rw [hf] at hprior
          rw [hprior.1]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hip : index.val < probability.val.length := by omega
          have him : index.val < occupation.val.length := by omega
          have hpq := hpwf (probability.val[index.val]'hip) (List.getElem_mem hip)
          have hmq := hmwf (occupation.val[index.val]'him) (List.getElem_mem him)
          have hclock := hc (outcomes.val[index.val]'hi) (List.getElem_mem hi)
          rw [eq_ok_of_spec_eq (Slice.index_usize_spec outcomes index hi)]
          simp only [ok_bind]
          rw [eq_ok_of_spec_eq (Slice.index_usize_spec probability index hip)]
          simp only [ok_bind]
          rw [eq_ok_of_spec_eq (Slice.index_usize_spec occupation index him)]
          simp only [ok_bind]
          apply WP.spec_bind (check_occupation_support_spec _ _ _ B hclock hpq.1 hmq.1 hpq.2 hmq.2 hcap)
          intro result hresult
          cases result with
          | Established checked =>
            simp only [ok_bind]
            apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
            intro next hn
            have hnv : next.val = index.val + 1 := by simpa using hn
            rw [spec_ok]
            dsimp only
            refine ⟨⟨by omega, rfl, ?_⟩, by omega⟩
            intro j hj hjn
            by_cases hold : j < index.val
            · exact hprior.2 j hj hold
            · have hjv : j = index.val := by omega
              subst j
              simpa only [SupportVerdict, List.getD_eq_getElem _ _ hip, List.getD_eq_getElem _ _ him] using hresult
          | Refuted kind loc violation =>
            simp only [ok_bind]
            apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
            intro next hn
            have hnv : next.val = index.val + 1 := by simpa using hn
            rw [spec_ok]
            dsimp only
            refine ⟨⟨by omega, rfl, ?_⟩, by omega⟩
            intro hall
            apply hresult
            simpa only [List.getD_eq_getElem _ _ hip, List.getD_eq_getElem _ _ him] using hall index.val hi
          | Rejected reason =>
            simp only [policy_domain.rejected, ok_bind]
            apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
            intro next hn
            have hnv : next.val = index.val + 1 := by simpa using hn
            rw [spec_ok]
            dsimp only
            refine ⟨⟨by omega, rfl, ?_⟩, by omega⟩
            intro hall
            apply hresult
            simpa only [List.getD_eq_getElem _ _ hip, List.getD_eq_getElem _ _ him] using hall index.val hi
      · rw [ite_eq_right hlt, spec_ok]
        have hi : index.val = outcomes.val.length := by
          have : ¬ index.val < outcomes.val.length := by simpa [Slice.len] using hlt
          omega
        cases hf : failure with
        | None =>
          rw [hf] at hprior
          intro j hj
          exact hprior.2 j hj (by omega)
        | Some failed =>
          rw [hf] at hprior
          exact hprior.2
    · simp
  apply WP.spec_bind scan
  intro failure hfailure
  cases failure with
  | None => simpa [OccupationScan, SupportVerdict] using hfailure
  | Some result =>
    cases result with
    | Established checked => exact False.elim hfailure
    | Refuted kind loc violation => simpa [OccupationScan, OccupationFailure, SupportVerdict] using hfailure
    | Rejected reason => simpa [OccupationScan, OccupationFailure, SupportVerdict] using hfailure

end SemArb.Realization.PolicyCertificate
