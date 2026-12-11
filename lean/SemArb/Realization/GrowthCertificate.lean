import SemArb.Realization.Logarithm
import SemArb.Realization.GrowthLinear
import SemArb.Realization.LinearCertificate
import SemArb.World.GrowthCertificate

/-!
# The executable nonlinear growth certificate

The abstractions below are taken from the actual after-cost evaluator and the actual returned
log intervals. The declared payoff rows remain the hard-solvency domain even when a law assigns
them zero probability. The projected real credal domain is interpreted by its complete matrices.
-/

set_option autoImplicit false

namespace SemArb.Realization.GrowthCertificate

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.GrowthLinear SemArb.Realization.Logarithm
open scoped BigOperators

def LogLimbs (B n : ℕ) : ℕ := 3 * (4 * logStorage B n + 8) + 1

theorem candidate_reference_upper_spec (wealth reference candidateUpper : num.Q)
    (terms : Std.U64) (B C : ℕ)
    (hw : QWF wealth) (hr : QWF reference) (hu : QWF candidateUpper)
    (hwl : qLimbs wealth ≤ B) (hrl : qLimbs reference ≤ B) (hul : qLimbs candidateUpper ≤ C)
    (href : 0 < absQ reference)
    (hupper : Real.log (absQ wealth : ℝ) ≤ (absQ candidateUpper : ℝ))
    (hloglimbs : LogLimbs B terms.val ≤ C)
    (hcompare : 2 * B < Usize.max)
    (hlogcap : 1024 * logStorage B terms.val + 4096 < Usize.max) :
    growth_certificate.candidate_reference_upper wealth reference candidateUpper terms ⦃ result =>
      match result with
      | .None => False
      | .Some upper => QWF upper ∧ qLimbs upper ≤ C ∧
          Real.log (absQ reference : ℝ) ≤ (absQ upper : ℝ) ⦄ := by
  unfold growth_certificate.candidate_reference_upper
  apply WP.spec_bind (q_compare_spec wealth reference hw hr (by omega))
  intro comparison hcomparison
  cases comparison with
  | Equal =>
    simp only [ok_bind, ↓reduceIte]
    rw [q_clone_eq candidateUpper]
    simp only [ok_bind, spec_ok]
    simp only [cmpRel] at hcomparison
    exact ⟨hu, hul, by simpa [← hcomparison] using hupper⟩
  | Less | Greater =>
    simp only [ok_bind, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (log_interval_spec reference terms B hr hrl hlogcap)
    intro result hresult
    cases result with
    | None => exact False.elim (not_le_of_gt href hresult)
    | Some interval =>
      rw [spec_ok]
      exact ⟨hresult.2.1.2, le_trans hresult.2.2.2.2 hloglimbs, hresult.2.2.1.2⟩

def CandidateEntry (base contribution reference continuation : num.Q)
    (B C : ℕ) (out : num.Q × num.Q × num.Q) : Prop :=
  QWF out.1 ∧ qLimbs out.1 ≤ 2 * B + 1 ∧
  absQ out.1 = absQ base + absQ contribution ∧ 0 < absQ out.1 ∧ 0 < absQ reference ∧
  QWF out.2.1 ∧ qLimbs out.2.1 ≤ C + B + 1 ∧
  (absQ out.2.1 : ℝ) ≤ Real.log (absQ out.1 : ℝ) + (absQ continuation : ℝ) ∧
  QWF out.2.2 ∧ qLimbs out.2.2 ≤ C ∧
  Real.log (absQ reference : ℝ) ≤ (absQ out.2.2 : ℝ)

def EstablishedClaim {α : Type} (verdict : certificate.Verdict α) (claim : α → Prop) : Prop :=
  match verdict with
  | .Established checked => claim checked
  | .Refuted _ _ _ | .Rejected _ => True

theorem candidate_log_spec (base contribution reference continuation : num.Q)
    (terms : Std.U64) (index : Std.Usize) (B C : ℕ)
    (hb : QWF base) (hc : QWF contribution) (hr : QWF reference) (hv : QWF continuation)
    (hbl : qLimbs base ≤ B) (hcl : qLimbs contribution ≤ B)
    (hrl : qLimbs reference ≤ B) (hvl : qLimbs continuation ≤ B)
    (hloglimbs : LogLimbs (2 * B + 1) terms.val ≤ C)
    (hcap : 16 * (C + B + 1) + 16 < Usize.max)
    (hlogcap : 1024 * logStorage (2 * B + 1) terms.val + 4096 < Usize.max) :
    growth_certificate.candidate_log base contribution reference continuation terms index ⦃ result =>
      EstablishedClaim result (CandidateEntry base contribution reference continuation B C) ⦄ := by
  unfold growth_certificate.candidate_log
  apply WP.spec_bind (q_add_spec base contribution hb hc (by omega))
  intro wealth ⟨hwv, hwwf, hwl⟩
  apply WP.spec_bind (q_is_negative_spec wealth hwwf)
  intro negative hnegative
  by_cases hn : negative = true
  · rw [ite_eq_left hn]
    apply WP.spec_bind (q_neg_spec wealth hwwf)
    intro violation hviolation
    simp [EstablishedClaim]
  · rw [ite_eq_right hn]
    apply WP.spec_bind (q_is_zero_spec wealth hwwf)
    intro zero hzero
    by_cases hz : zero = true
    · rw [ite_eq_left hz]
      simp [EstablishedClaim]
    · rw [ite_eq_right hz]
      apply WP.spec_bind (q_is_positive_spec reference hr)
      intro positive hpositive
      by_cases hp : positive = true
      · rw [ite_eq_left hp]
        have href : 0 < absQ reference := hpositive.mp hp
        have hwealth : 0 < absQ wealth := by
          have hnlt : ¬ absQ wealth < 0 := fun h => hn (hnegative.mpr h)
          have hne : absQ wealth ≠ 0 := fun h => hz (hzero.mpr h)
          exact lt_of_le_of_ne (not_lt.mp hnlt) (Ne.symm hne)
        apply WP.spec_bind (log_interval_spec wealth terms (2 * B + 1) hwwf (by omega) hlogcap)
        intro intervalOption hinterval
        cases intervalOption with
        | None => exact False.elim (not_le_of_gt hwealth hinterval)
        | Some interval =>
          rcases hinterval with ⟨_, hiwf, hiencloses, hill, hiul⟩
          have hillC : qLimbs interval.lower ≤ C := le_trans hill hloglimbs
          apply WP.spec_bind (candidate_reference_upper_spec wealth reference interval.upper terms
            (2 * B + 1) C hwwf hr hiwf.2 (by omega) (by omega)
            (le_trans hiul hloglimbs) href hiencloses.2 hloglimbs (by omega) hlogcap)
          intro upperOption hupper
          cases upperOption with
          | None => exact False.elim hupper
          | Some upper =>
            rcases hupper with ⟨huwf, hul, huvalue⟩
            apply WP.spec_bind (q_add_spec interval.lower continuation hiwf.1 hv (by omega))
            intro lower ⟨hlv, hlwf, hll⟩
            rw [spec_ok]
            change CandidateEntry base contribution reference continuation B C (wealth, lower, upper)
            dsimp only [CandidateEntry]
            refine ⟨hwwf, by omega, hwv, hwealth, href, hlwf, by omega, ?_, huwf, hul, huvalue⟩
            rw [hlv, Rat.cast_add]
            linarith [hiencloses.1]
      · rw [ite_eq_right hp]
        simp [EstablishedClaim]

def VectorProperty (out : alloc.vec.Vec num.Q) (n B : ℕ) (P : ℕ → ℚ → Prop) : Prop :=
  out.val.length = n ∧ SliceWF (alloc.vec.Vec.deref out) B ∧
    ∀ i, i < n → P i (absQ (out.val.getD i .Zero))

private theorem vectorProperty_empty (P : ℕ → ℚ → Prop) (B : ℕ) :
    VectorProperty (alloc.vec.Vec.new num.Q) 0 B P := by
  simp [VectorProperty, SliceWF, alloc.vec.Vec.deref]

private theorem vectorProperty_append (out next : alloc.vec.Vec num.Q) (value : num.Q)
    (n B : ℕ) (P : ℕ → ℚ → Prop) (h : VectorProperty out n B P)
    (hnext : next.val = out.val ++ [value]) (hwf : QWF value)
    (hlimbs : qLimbs value ≤ B) (hvalue : P n (absQ value)) :
    VectorProperty next (n + 1) B P := by
  have hlen := h.1
  refine ⟨by simp [hnext, h.1], ?_, ?_⟩
  · intro q hq
    have hq' : q ∈ out.val ++ [value] := by simpa [alloc.vec.Vec.deref, hnext] using hq
    rcases List.mem_append.mp hq' with hold | hnew
    · exact h.2.1 q (by simpa [alloc.vec.Vec.deref] using hold)
    · have heq : q = value := by simpa using hnew
      subst q
      exact ⟨hwf, hlimbs⟩
  · intro i hi
    rw [hnext]
    by_cases hin : i < n
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact h.2.2 i hin
    · have hieq : i = n := by omega
      subst i
      rw [List.getD_append_right _ _ _ _ (by omega), h.1]
      simpa using hvalue

def candidateWealth (base contribution : Slice num.Q) (i : ℕ) : ℚ :=
  absQ (base.val.getD i .Zero) + absQ (contribution.val.getD i .Zero)

def CandidateVectors (base contribution reference continuation : Slice num.Q)
    (n B C : ℕ) (out : alloc.vec.Vec num.Q × alloc.vec.Vec num.Q × alloc.vec.Vec num.Q) : Prop :=
  VectorProperty out.1 n (2 * B + 1) (fun i value => value = candidateWealth base contribution i ∧ 0 < value) ∧
  VectorProperty out.2.1 n (C + B + 1) (fun i value =>
    (value : ℝ) ≤ Real.log (candidateWealth base contribution i : ℝ) +
      (absQ (continuation.val.getD i .Zero) : ℝ)) ∧
  VectorProperty out.2.2 n C (fun i value =>
    Real.log (absQ (reference.val.getD i .Zero) : ℝ) ≤ (value : ℝ)) ∧
  ∀ i, i < n → 0 < absQ (reference.val.getD i .Zero)

private def Failed {α : Type} : opt.Opt (certificate.Verdict α) → Prop
  | .Some (.Refuted _ _ _) | .Some (.Rejected _) => True
  | .None | .Some (.Established _) => False

theorem candidate_logs_spec (base contribution reference continuation : Slice num.Q)
    (terms : Std.U64) (B C : ℕ)
    (hcontribution : contribution.val.length = base.val.length)
    (hreference : reference.val.length = base.val.length)
    (hcontinuation : continuation.val.length = base.val.length)
    (hb : SliceWF base B) (hc : SliceWF contribution B)
    (hr : SliceWF reference B) (hv : SliceWF continuation B)
    (hn : base.val.length < Usize.max)
    (hloglimbs : LogLimbs (2 * B + 1) terms.val ≤ C)
    (hcap : 16 * (C + B + 1) + 16 < Usize.max)
    (hlogcap : 1024 * logStorage (2 * B + 1) terms.val + 4096 < Usize.max) :
    growth_certificate.candidate_logs base contribution reference continuation terms ⦃ verdict =>
      EstablishedClaim verdict (CandidateVectors base contribution reference continuation base.val.length B C) ⦄ := by
  unfold growth_certificate.candidate_logs
  have hcLen : Slice.len contribution = Slice.len base := by
    apply UScalar.eq_of_val_eq
    simpa [Slice.len] using hcontribution
  have hrLen : Slice.len reference = Slice.len base := by
    apply UScalar.eq_of_val_eq
    simpa [Slice.len] using hreference
  have hvLen : Slice.len continuation = Slice.len base := by
    apply UScalar.eq_of_val_eq
    simpa [Slice.len] using hcontinuation
  simp only [hcLen, hrLen, hvLen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  let valid := CandidateVectors base contribution reference continuation
  let resultClaim := fun out : alloc.vec.Vec num.Q × alloc.vec.Vec num.Q × alloc.vec.Vec num.Q ×
      opt.Opt (certificate.Verdict (alloc.vec.Vec num.Q × alloc.vec.Vec num.Q × alloc.vec.Vec num.Q)) =>
    (out.2.2.2 = .None ∧ valid base.val.length B C (out.1, out.2.1, out.2.2.1)) ∨ Failed out.2.2.2
  apply WP.spec_bind (Pₘ := resultClaim)
  · unfold growth_certificate.candidate_logs_loop
    apply loop.spec_decr_nat
      (measure := fun st : alloc.vec.Vec num.Q × alloc.vec.Vec num.Q × alloc.vec.Vec num.Q ×
        Std.Usize × Bool × opt.Opt (certificate.Verdict (alloc.vec.Vec num.Q × alloc.vec.Vec num.Q × alloc.vec.Vec num.Q)) =>
          base.val.length - st.2.2.2.1.val)
      (inv := fun st : alloc.vec.Vec num.Q × alloc.vec.Vec num.Q × alloc.vec.Vec num.Q ×
        Std.Usize × Bool × opt.Opt (certificate.Verdict (alloc.vec.Vec num.Q × alloc.vec.Vec num.Q × alloc.vec.Vec num.Q)) =>
        st.2.2.2.1.val ≤ base.val.length ∧
        ((st.2.2.2.2.1 = false ∧ st.2.2.2.2.2 = .None ∧ valid st.2.2.2.1.val B C (st.1, st.2.1, st.2.2.1)) ∨
          (st.2.2.2.2.1 = true ∧ Failed st.2.2.2.2.2)))
    · rintro ⟨wealth, lower, upper, i, stopped, failure⟩ ⟨hile, hstate⟩
      dsimp only at *
      unfold growth_certificate.candidate_logs_loop.body
      by_cases hit : i < Slice.len base
      · rw [ite_eq_left hit]
        have hi : i.val < base.val.length := by simpa [Slice.len] using hit
        rcases hstate with ⟨rfl, rfl, hvalid⟩ | ⟨rfl, hfailed⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [valid, CandidateVectors] at hvalid
          have hic : i.val < contribution.val.length := by omega
          have hir : i.val < reference.val.length := by omega
          have hiv : i.val < continuation.val.length := by omega
          rw [eq_ok_of_spec_eq (Slice.index_usize_spec base i (by simpa [Slice.length] using hi)),
            eq_ok_of_spec_eq (Slice.index_usize_spec contribution i (by simpa [Slice.length] using hic)),
            eq_ok_of_spec_eq (Slice.index_usize_spec reference i (by simpa [Slice.length] using hir)),
            eq_ok_of_spec_eq (Slice.index_usize_spec continuation i (by simpa [Slice.length] using hiv))]
          simp only [ok_bind]
          have hbi := hb _ (List.getElem_mem hi)
          have hci := hc _ (List.getElem_mem hic)
          have hri := hr _ (List.getElem_mem hir)
          have hvi := hv _ (List.getElem_mem hiv)
          apply WP.spec_bind (candidate_log_spec _ _ _ _ terms i B C hbi.1 hci.1 hri.1 hvi.1
            hbi.2 hci.2 hri.2 hvi.2 hloglimbs hcap hlogcap)
          intro verdict hentry
          cases verdict with
          | Established entry =>
            rcases entry with ⟨w, l, u⟩
            dsimp only [EstablishedClaim, CandidateEntry] at hentry
            rcases hentry with ⟨hwwf, hwl, hwvalue, hwpositive, hrefpositive, hlwf, hll, hlvalue, huwf, hul, huvalue⟩
            dsimp only
            have hwealthLen := hvalid.1.1
            have hlowerLen := hvalid.2.1.1
            have hupperLen := hvalid.2.2.1.1
            apply WP.spec_bind (Pₘ := fun out : alloc.vec.Vec num.Q × alloc.vec.Vec num.Q ×
              alloc.vec.Vec num.Q × Bool × opt.Opt (certificate.Verdict
                (alloc.vec.Vec num.Q × alloc.vec.Vec num.Q × alloc.vec.Vec num.Q)) =>
              out.2.2.2.1 = false ∧ out.2.2.2.2 = .None ∧
                valid (i.val + 1) B C (out.1, out.2.1, out.2.2.1))
            · change (do
                let wealth1 ← alloc.vec.Vec.push wealth w
                let lower1 ← alloc.vec.Vec.push lower l
                let upper1 ← alloc.vec.Vec.push upper u
                ok (wealth1, lower1, upper1, false, (opt.Opt.None : opt.Opt (certificate.Verdict
                  (alloc.vec.Vec num.Q × alloc.vec.Vec num.Q × alloc.vec.Vec num.Q))))) ⦃ _ ⦄
              apply WP.spec_bind (alloc.vec.Vec.push_spec wealth w (by omega))
              intro wealth1 hw1
              apply WP.spec_bind (alloc.vec.Vec.push_spec lower l (by omega))
              intro lower1 hl1
              apply WP.spec_bind (alloc.vec.Vec.push_spec upper u (by omega))
              intro upper1 hu1
              rw [spec_ok]
              refine ⟨rfl, rfl, ?_⟩
              change valid (i.val + 1) B C (wealth1, lower1, upper1)
              refine ⟨?_, ?_, ?_, ?_⟩
              · apply vectorProperty_append wealth wealth1 w i.val _ _ hvalid.1 hw1 hwwf hwl
                exact ⟨by simpa only [candidateWealth, List.getD_eq_getElem _ _ hi,
                  List.getD_eq_getElem _ _ hic] using hwvalue, hwpositive⟩
              · apply vectorProperty_append lower lower1 l i.val _ _ hvalid.2.1 hl1 hlwf hll
                simpa only [hwvalue, candidateWealth, List.getD_eq_getElem _ _ hi,
                  List.getD_eq_getElem _ _ hic, List.getD_eq_getElem _ _ hiv] using hlvalue
              · apply vectorProperty_append upper upper1 u i.val _ _ hvalid.2.2.1 hu1 huwf hul
                simpa only [List.getD_eq_getElem _ _ hir] using huvalue
              · intro j hj
                by_cases hji : j < i.val
                · exact hvalid.2.2.2 j hji
                · have hjeq : j = i.val := by omega
                  subst j
                  simpa only [List.getD_eq_getElem _ _ hir] using hrefpositive
            · rintro ⟨wealth1, lower1, upper1, stopped1, failure1⟩ ⟨rfl, rfl, hvalid1⟩
              apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
              intro i1 hi1
              have hi1v : i1.val = i.val + 1 := by simpa using hi1
              rw [spec_ok]
              dsimp only
              refine ⟨⟨by omega, Or.inl ⟨rfl, rfl, ?_⟩⟩, by omega⟩
              simpa [hi1v] using hvalid1
          | Refuted kind loc violation =>
            simp only [ok_bind]
            apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
            intro i1 hi1
            have hi1v : i1.val = i.val + 1 := by simpa using hi1
            rw [spec_ok]
            dsimp only
            exact ⟨⟨by omega, Or.inr ⟨rfl, trivial⟩⟩, by omega⟩
          | Rejected reason =>
            simp only [ok_bind]
            apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
            intro i1 hi1
            have hi1v : i1.val = i.val + 1 := by simpa using hi1
            rw [spec_ok]
            dsimp only
            exact ⟨⟨by omega, Or.inr ⟨rfl, trivial⟩⟩, by omega⟩
        · simp only [↓reduceIte, spec_ok]
          exact Or.inr hfailed
      · rw [ite_eq_right hit, spec_ok]
        have hieq : i.val = base.val.length := by
          have : ¬ i.val < base.val.length := by simpa [Slice.len] using hit
          omega
        rcases hstate with ⟨_, hfailure, hvalid⟩ | ⟨_, hfailed⟩
        · exact Or.inl ⟨hfailure, by simpa [hieq] using hvalid⟩
        · exact Or.inr hfailed
    · refine ⟨by simp, Or.inl ⟨rfl, rfl, ?_⟩⟩
      exact ⟨vectorProperty_empty _ _, vectorProperty_empty _ _, vectorProperty_empty _ _, by simp⟩
  · rintro ⟨wealth, lower, upper, failure⟩ hresult
    dsimp only [resultClaim] at hresult
    rcases hresult with ⟨rfl, hvalid⟩ | hfailed
    · change (ok (.Established (wealth, lower, upper)) : Result _) ⦃ verdict =>
        EstablishedClaim verdict (CandidateVectors base contribution reference continuation base.val.length B C) ⦄
      rw [spec_ok]
      exact hvalid
    · cases failure with
      | None => exact False.elim hfailed
      | Some verdict =>
        cases verdict with
        | Established checked => exact False.elim hfailed
        | Refuted kind loc violation => simp [EstablishedClaim]
        | Rejected reason => simp [EstablishedClaim]

def tangentTerm (base reference upper continuation law : Slice num.Q) (i : ℕ) : ℚ :=
  absQ (law.val.getD i .Zero) *
    (absQ (upper.val.getD i .Zero) +
      (absQ (base.val.getD i .Zero) - absQ (reference.val.getD i .Zero)) /
        absQ (reference.val.getD i .Zero) + absQ (continuation.val.getD i .Zero))

def tangentPrefix (base reference upper continuation law : Slice num.Q) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, tangentTerm base reference upper continuation law i

theorem tangent_data_spec (base reference upper continuation law : Slice num.Q) (B : ℕ)
    (hrefLength : reference.val.length = base.val.length)
    (hupperLength : upper.val.length = base.val.length)
    (hcontinuationLength : continuation.val.length = base.val.length)
    (hlawLength : law.val.length = base.val.length)
    (hb : SliceWF base B) (hr : SliceWF reference B) (hu : SliceWF upper B)
    (hv : SliceWF continuation B) (hl : SliceWF law B)
    (href : ∀ i, i < base.val.length → 0 < absQ (reference.val.getD i .Zero))
    (hn : base.val.length < Usize.max)
    (hcap : 2 * (base.val.length * (6 * B + 4) + 6 * B + 3) + 6 < Usize.max) :
    growth_certificate.tangent_data base reference upper continuation law ⦃ result =>
      match result with
      | .None => False
      | .Some out => VectorResult out.1 base.val.length
          (fun i => absQ (law.val.getD i .Zero) / absQ (reference.val.getD i .Zero)) (2 * B) ∧
          QWF out.2 ∧ absQ out.2 = tangentPrefix base reference upper continuation law base.val.length ∧
          qLimbs out.2 ≤ base.val.length * (6 * B + 4) ⦄ := by
  unfold growth_certificate.tangent_data
  have hrLen : Slice.len reference = Slice.len base :=
    UScalar.eq_of_val_eq (by simpa [Slice.len] using hrefLength)
  have huLen : Slice.len upper = Slice.len base :=
    UScalar.eq_of_val_eq (by simpa [Slice.len] using hupperLength)
  have hvLen : Slice.len continuation = Slice.len base :=
    UScalar.eq_of_val_eq (by simpa [Slice.len] using hcontinuationLength)
  have hlLen : Slice.len law = Slice.len base :=
    UScalar.eq_of_val_eq (by simpa [Slice.len] using hlawLength)
  simp only [hrLen, huLen, hvLen, hlLen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind q_zero_spec
  intro zero ⟨hz, hzwf, hzl⟩
  unfold growth_certificate.tangent_data_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec num.Q × num.Q × Std.Usize => base.val.length - st.2.2.val)
    (inv := fun st : alloc.vec.Vec num.Q × num.Q × Std.Usize =>
      st.2.2.val ≤ base.val.length ∧
      VectorResult st.1 st.2.2.val
        (fun i => absQ (law.val.getD i .Zero) / absQ (reference.val.getD i .Zero)) (2 * B) ∧
      QWF st.2.1 ∧ absQ st.2.1 = tangentPrefix base reference upper continuation law st.2.2.val ∧
      qLimbs st.2.1 ≤ st.2.2.val * (6 * B + 4))
  · rintro ⟨scaled, constant, i⟩ ⟨hile, hscaled, hconstantwf, hconstant, hconstantl⟩
    dsimp only at *
    have himul := Nat.mul_le_mul_right (6 * B + 4) hile
    unfold growth_certificate.tangent_data_loop.body
    by_cases hit : i < Slice.len base
    · rw [ite_eq_left hit]
      have hi : i.val < base.val.length := by simpa [Slice.len] using hit
      have hir : i.val < reference.val.length := by omega
      have hiu : i.val < upper.val.length := by omega
      have hiv : i.val < continuation.val.length := by omega
      have hil : i.val < law.val.length := by omega
      have hbi := hb _ (List.getElem_mem hi)
      have hri := hr _ (List.getElem_mem hir)
      have hui := hu _ (List.getElem_mem hiu)
      have hvi := hv _ (List.getElem_mem hiv)
      have hli := hl _ (List.getElem_mem hil)
      have hrpositive := href i.val hi
      rw [List.getD_eq_getElem _ _ hir] at hrpositive
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec reference i (by simpa [Slice.length] using hir))]
      simp only [ok_bind]
      cases hreference : reference.val[i.val]'hir with
      | Zero => simp [hreference, absQ] at hrpositive
      | Of sign size =>
        have hsizewf : PosQWF size := by simpa [hreference, QWF] using hri.1
        have hsizel : posQLimbs size ≤ B := by simpa [hreference, qLimbs] using hri.2
        cases sign with
        | Neg =>
          have hp := absPosQ_pos size hsizewf
          simp [hreference, absQ, absSignQ] at hrpositive
          linarith
        | Pos =>
          have hsizeq : qLimbs (.Of .Pos size) = posQLimbs size := rfl
          rw [eq_ok_of_spec_eq (Slice.index_usize_spec law i (by simpa [Slice.length] using hil))]
          simp only [ok_bind]
          apply WP.spec_bind (q_over_spec _ .Pos size hli.1 hsizewf (by omega))
          intro ratio ⟨hratio, hratiowf, hratiol⟩
          have hscaledLen := hscaled.1
          apply WP.spec_bind (alloc.vec.Vec.push_spec scaled ratio (by omega))
          intro scaled1 hscaled1
          rw [eq_ok_of_spec_eq (Slice.index_usize_spec base i (by simpa [Slice.length] using hi))]
          simp only [ok_bind]
          apply WP.spec_bind (q_sub_spec _ (.Of .Pos size) hbi.1 hsizewf (by rw [hsizeq]; omega))
          intro difference ⟨hdifference, hdifferencewf, hdifferencel⟩
          rw [hsizeq] at hdifferencel
          apply WP.spec_bind (q_over_spec difference .Pos size hdifferencewf hsizewf (by omega))
          intro correction ⟨hcorrection, hcorrectionwf, hcorrectionl⟩
          rw [eq_ok_of_spec_eq (Slice.index_usize_spec upper i (by simpa [Slice.length] using hiu))]
          simp only [ok_bind]
          apply WP.spec_bind (q_add_spec _ correction hui.1 hcorrectionwf (by omega))
          intro subtotal ⟨hsubtotal, hsubtotalwf, hsubtotall⟩
          rw [eq_ok_of_spec_eq (Slice.index_usize_spec continuation i (by simpa [Slice.length] using hiv))]
          simp only [ok_bind]
          apply WP.spec_bind (q_add_spec subtotal _ hsubtotalwf hvi.1 (by omega))
          intro value ⟨hvalue, hvaluewf, hvaluel⟩
          apply WP.spec_bind (q_mul_spec _ value hli.1 hvaluewf (by omega))
          intro weighted ⟨hweighted, hweightedwf, hweightedl⟩
          apply WP.spec_bind (q_add_spec constant weighted hconstantwf hweightedwf
            (by omega))
          intro constant1 ⟨hconstant1, hconstant1wf, hconstant1l⟩
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro i1 hi1
          have hi1v : i1.val = i.val + 1 := by simpa using hi1
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_, hconstant1wf, ?_, ?_⟩, by omega⟩
          · rw [hi1v]
            apply vectorResult_append scaled scaled1 ratio i.val _ _ hscaled hscaled1 hratiowf (by omega)
            rw [List.getD_eq_getElem _ _ hil, List.getD_eq_getElem _ _ hir, hreference]
            simpa only [absQ, absSignQ, one_mul] using hratio
          · rw [hi1v, tangentPrefix, Finset.sum_range_succ]
            rw [hconstant1, hconstant]
            congr 1
            rw [hweighted, hvalue, hsubtotal, hcorrection, hdifference]
            unfold tangentTerm
            rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hir,
              List.getD_eq_getElem _ _ hiu, List.getD_eq_getElem _ _ hiv,
              List.getD_eq_getElem _ _ hil, hreference]
            simp only [absQ, absSignQ, one_mul]
          · rw [hi1v, Nat.add_mul, Nat.one_mul]
            omega
    · rw [ite_eq_right hit, spec_ok]
      have hieq : i.val = base.val.length := by
        have : ¬ i.val < base.val.length := by simpa [Slice.len] using hit
        omega
      exact ⟨by simpa [hieq] using hscaled, hconstantwf,
        by simpa [hieq] using hconstant, by simpa [hieq] using hconstantl⟩
  · refine ⟨by simp, by simpa using vectorResult_empty _ _, hzwf, ?_, ?_⟩
    · simpa [tangentPrefix] using hz
    · simpa using hzl.le

end SemArb.Realization.GrowthCertificate
