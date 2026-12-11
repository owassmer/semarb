import SemArb.Realization.GrowthCash
import SemArb.Realization.LinearCertificate

/-! The executable growth upper witness belongs to the same projected credal domain. -/

set_option autoImplicit false

namespace SemArb.Realization.GrowthAdverse

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.GrowthLinear SemArb.Realization.GrowthCash

def ProbabilityValues (n : Nat) (f : Nat → ℚ) : Prop :=
  (∀ i, i < n → 0 ≤ f i) ∧ ∑ i ∈ Finset.range n, f i = 1

theorem vector_probability_iff (v : alloc.vec.Vec num.Q) (n B : Nat) (f : Nat → ℚ)
    (hv : VectorResult v n f B) :
    Probability (alloc.vec.Vec.deref v) ↔ ProbabilityValues n f := by
  have hlen : (alloc.vec.Vec.deref v).val.length = n := by
    simpa [alloc.vec.Vec.deref] using hv.1
  have heach : ∀ i, i < n → absQ ((alloc.vec.Vec.deref v).val.getD i .Zero) = f i := by
    intro i hi
    simpa [alloc.vec.Vec.deref] using hv.2.2 i hi
  have hsum : sumPrefix (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref v).val.length =
      ∑ i ∈ Finset.range n, f i := by
    rw [hlen, sumPrefix]
    apply Finset.sum_congr rfl
    intro i hi
    exact heach i (Finset.mem_range.mp hi)
  constructor
  · intro h
    refine ⟨?_, by simpa [hsum] using h.2⟩
    intro i hi
    rw [← heach i hi]
    exact h.1 i (by simpa [hlen] using hi)
  · intro h
    refine ⟨?_, by simpa [hsum] using h.2⟩
    intro i hi
    have hi' : i < n := by simpa [hlen] using hi
    rw [heach i hi']
    exact h.1 i hi'

def projectedValue (domain : growth_certificate.ProjectedCredalDomain) (lift : Slice num.Q)
    (i : Nat) : ℚ := dot (rowAt (alloc.vec.Vec.deref domain.projection) i) lift

def FeasibleLift (domain : growth_certificate.ProjectedCredalDomain) (lift : Slice num.Q) : Prop :=
  (Nonnegative lift ∧ RowEquations (alloc.vec.Vec.deref domain.a)
    (alloc.vec.Vec.deref domain.b) lift) ∧
  ProbabilityValues domain.projection.val.length (projectedValue domain lift)

def AdverseSpec (domain : growth_certificate.ProjectedCredalDomain) (lift : Slice num.Q)
    (B : Nat) (verdict : certificate.Verdict (alloc.vec.Vec num.Q)) : Prop :=
  match verdict with
  | .Established law =>
      VectorResult law domain.projection.val.length (projectedValue domain lift)
        (lift.val.length * (2 * B + 1)) ∧ FeasibleLift domain lift
  | .Refuted _ _ _ | .Rejected _ => ¬ FeasibleLift domain lift

theorem check_adverse_law_spec (domain : growth_certificate.ProjectedCredalDomain)
    (lift : Slice num.Q) (B : Nat)
    (hshape : MatrixShape (alloc.vec.Vec.deref domain.a) domain.b.val.length lift.val.length)
    (hproj : MatrixShape (alloc.vec.Vec.deref domain.projection)
      domain.projection.val.length lift.val.length)
    (ha : MatrixWF (alloc.vec.Vec.deref domain.a) B)
    (hb : SliceWF (alloc.vec.Vec.deref domain.b) B)
    (hp : MatrixWF (alloc.vec.Vec.deref domain.projection) B) (hl : SliceWF lift B)
    (hm : domain.a.val.length < Usize.max) (hn : lift.val.length < Usize.max)
    (hw : domain.projection.val.length < Usize.max)
    (hcap : 2 * (lift.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max)
    (hprob : 2 * (domain.projection.val.length * (lift.val.length * (2 * B + 1) + 1) +
      lift.val.length * (2 * B + 1)) + 6 < Usize.max) :
    growth_certificate.check_adverse_law domain lift ⦃ verdict => AdverseSpec domain lift B verdict ⦄ := by
  unfold growth_certificate.check_adverse_law
  apply WP.spec_bind (check_lp_primal_spec (alloc.vec.Vec.deref domain.a)
    (alloc.vec.Vec.deref domain.b) lift B (by simpa [alloc.vec.Vec.deref] using hshape)
    ha hb hl (by simpa [alloc.vec.Vec.deref] using hm) hn hcap)
  intro feasible hfeasible
  cases feasible with
  | Refuted kind loc violation =>
    rw [spec_ok]
    exact fun h => hfeasible h.1
  | Rejected reason =>
    rw [spec_ok]
    exact fun h => hfeasible h.1
  | Established checked =>
    obtain ⟨rfl, hprimal⟩ := hfeasible
    dsimp only
    apply WP.spec_bind (matrix_vector_spec (alloc.vec.Vec.deref domain.projection) lift B
      (by simpa [alloc.vec.Vec.deref] using hproj) hp hl
      (by simpa [alloc.vec.Vec.deref] using hw) hn hcap)
    intro projected hprojected
    cases projected with
    | None => exact False.elim hprojected
    | Some law =>
      dsimp only
      have hlaw : VectorResult law domain.projection.val.length (projectedValue domain lift)
          (lift.val.length * (2 * B + 1)) := by
        unfold projectedValue
        simpa [alloc.vec.Vec.deref] using hprojected
      have hlawlen : (alloc.vec.Vec.deref law).val.length = domain.projection.val.length := by
        simpa [alloc.vec.Vec.deref] using hlaw.1
      apply WP.spec_bind (probability_law_spec (alloc.vec.Vec.deref law)
        (lift.val.length * (2 * B + 1)) hlaw.2.1 (by omega) (by rw [hlawlen]; exact hprob))
      intro accepted haccepted
      have hequiv := vector_probability_iff law _ _ _ hlaw
      by_cases hok : accepted = true
      · rw [ite_eq_left hok, spec_ok]
        exact ⟨hlaw, hprimal, hequiv.mp (haccepted.mp hok)⟩
      · rw [ite_eq_right hok, spec_ok]
        intro h
        exact hok (haccepted.mpr (hequiv.mpr h.2))

def liftAt (lifts : Slice (alloc.vec.Vec num.Q)) (i : Nat) : Slice num.Q :=
  alloc.vec.Vec.deref (lifts.val.getD i (alloc.vec.Vec.new num.Q))

def AllFeasible (domain : growth_certificate.ProjectedCredalDomain)
    (lifts : Slice (alloc.vec.Vec num.Q)) : Prop :=
  ∀ i, i < lifts.val.length → FeasibleLift domain (liftAt lifts i)

def LawPrefix (domain : growth_certificate.ProjectedCredalDomain)
    (lifts : Slice (alloc.vec.Vec num.Q)) (B : Nat)
    (out : alloc.vec.Vec (alloc.vec.Vec num.Q)) (k : Nat) : Prop :=
  out.val.length = k ∧ ∀ i, i < k →
    AdverseSpec domain (liftAt lifts i) B (.Established (out.val.getD i (alloc.vec.Vec.new num.Q)))

theorem lawPrefix_empty (domain : growth_certificate.ProjectedCredalDomain)
    (lifts : Slice (alloc.vec.Vec num.Q)) (B : Nat) :
    LawPrefix domain lifts B (alloc.vec.Vec.new (alloc.vec.Vec num.Q)) 0 := by
  simp [LawPrefix]

theorem lawPrefix_append (domain : growth_certificate.ProjectedCredalDomain)
    (lifts : Slice (alloc.vec.Vec num.Q)) (B k : Nat)
    (out next : alloc.vec.Vec (alloc.vec.Vec num.Q)) (law : alloc.vec.Vec num.Q)
    (h : LawPrefix domain lifts B out k) (hnext : next.val = out.val ++ [law])
    (hlaw : AdverseSpec domain (liftAt lifts k) B (.Established law)) :
    LawPrefix domain lifts B next (k + 1) := by
  have hlen := h.1
  refine ⟨by simp [hnext, hlen], ?_⟩
  intro i hi
  rw [hnext]
  by_cases hik : i < k
  · rw [List.getD_append _ _ _ _ (by omega)]
    exact h.2 i hik
  · have hieq : i = k := by omega
    subst i
    rw [List.getD_append_right _ _ _ _ (by omega), hlen]
    simpa using hlaw

def AdverseLawsSpec (domain : growth_certificate.ProjectedCredalDomain)
    (lifts : Slice (alloc.vec.Vec num.Q)) (B : Nat)
    (verdict : certificate.Verdict (alloc.vec.Vec (alloc.vec.Vec num.Q))) : Prop :=
  match verdict with
  | .Established out => LawPrefix domain lifts B out lifts.val.length
  | .Refuted _ _ _ | .Rejected _ => ¬ AllFeasible domain lifts

private def LawsLoopPost (domain : growth_certificate.ProjectedCredalDomain)
    (lifts : Slice (alloc.vec.Vec num.Q)) (B : Nat)
    (out : alloc.vec.Vec (alloc.vec.Vec num.Q))
    (failure : opt.Opt (certificate.Verdict (alloc.vec.Vec (alloc.vec.Vec num.Q)))) : Prop :=
  match failure with
  | .None => LawPrefix domain lifts B out lifts.val.length
  | .Some (.Established _) => False
  | .Some (.Refuted _ _ _) | .Some (.Rejected _) => ¬ AllFeasible domain lifts

private def LawsLoopInv (domain : growth_certificate.ProjectedCredalDomain)
    (lifts : Slice (alloc.vec.Vec num.Q)) (B : Nat)
    (out : alloc.vec.Vec (alloc.vec.Vec num.Q)) (k : Std.Usize) (stopped : Bool)
    (failure : opt.Opt (certificate.Verdict (alloc.vec.Vec (alloc.vec.Vec num.Q)))) : Prop :=
  k.val ≤ lifts.val.length ∧ match failure with
  | .None => stopped = false ∧ LawPrefix domain lifts B out k.val
  | .Some (.Established _) => False
  | .Some (.Refuted _ _ _) | .Some (.Rejected _) => stopped = true ∧ ¬ AllFeasible domain lifts

private theorem check_adverse_laws_from_single (domain : growth_certificate.ProjectedCredalDomain)
    (lifts : Slice (alloc.vec.Vec num.Q)) (B : Nat)
    (hlen : lifts.val.length < Usize.max)
    (hsingle : ∀ i, i < lifts.val.length →
      growth_certificate.check_adverse_law domain (liftAt lifts i)
        ⦃ verdict => AdverseSpec domain (liftAt lifts i) B verdict ⦄) :
    growth_certificate.check_adverse_laws domain lifts
      ⦃ verdict => AdverseLawsSpec domain lifts B verdict ⦄ := by
  unfold growth_certificate.check_adverse_laws
  apply WP.spec_bind (Pₘ := fun result => LawsLoopPost domain lifts B result.1 result.2)
  · unfold growth_certificate.check_adverse_laws_loop
    apply loop.spec_decr_nat
      (measure := fun (s : alloc.vec.Vec (alloc.vec.Vec num.Q) × Std.Usize × Bool ×
        opt.Opt (certificate.Verdict (alloc.vec.Vec (alloc.vec.Vec num.Q)))) =>
        lifts.val.length - s.2.1.val)
      (inv := fun s => LawsLoopInv domain lifts B s.1 s.2.1 s.2.2.1 s.2.2.2)
    · rintro ⟨out, k, stopped, failure⟩ ⟨hkle, hstate⟩
      dsimp only at *
      cases failure with
      | None =>
        obtain ⟨rfl, hprefix⟩ := hstate
        unfold growth_certificate.check_adverse_laws_loop.body
        dsimp only
        by_cases hlt : k < Slice.len lifts
        · rw [ite_eq_left hlt]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hk : k.val < lifts.val.length := by simpa [Slice.len] using hlt
          rw [eq_ok_of_spec_eq (Slice.index_usize_spec lifts k (by simpa [Slice.length] using hk))]
          simp only [ok_bind]
          have hget : liftAt lifts k.val = alloc.vec.Vec.deref lifts.val[k.val] := by
            simp [liftAt, hk]
          apply WP.spec_bind (by simpa only [hget] using hsingle k.val hk)
          intro verdict hverd
          rw [← hget] at hverd
          cases verdict with
          | Established law =>
            dsimp only
            have houtlen := hprefix.1
            apply WP.spec_bind (Pₘ := fun result => result.2.1 = false ∧
              result.2.2 = opt.Opt.None ∧ LawPrefix domain lifts B result.1 (k.val + 1))
            · apply WP.spec_bind (alloc.vec.Vec.push_spec out law (by omega))
              intro next hnext
              rw [spec_ok]
              exact ⟨rfl, rfl, lawPrefix_append domain lifts B k.val out next law hprefix hnext hverd⟩
            · rintro ⟨next, stopped1, failure1⟩ ⟨rfl, rfl, hnext⟩
              apply WP.spec_bind (Usize.add_spec (x := k) (y := 1#usize) (by simp; omega))
              intro k1 hk1
              have hk1v : k1.val = k.val + 1 := by simpa using hk1
              rw [spec_ok]
              change (k1.val ≤ lifts.val.length ∧ false = false ∧
                LawPrefix domain lifts B next k1.val) ∧
                lifts.val.length - k1.val < lifts.val.length - k.val
              exact ⟨⟨by omega, rfl, by simpa [hk1v] using hnext⟩, by omega⟩
          | Refuted kind loc violation =>
            simp only [ok_bind]
            apply WP.spec_bind (Usize.add_spec (x := k) (y := 1#usize) (by simp; omega))
            intro k1 hk1
            have hk1v : k1.val = k.val + 1 := by simpa using hk1
            rw [spec_ok]
            change (k1.val ≤ lifts.val.length ∧ true = true ∧ ¬ AllFeasible domain lifts) ∧
              lifts.val.length - k1.val < lifts.val.length - k.val
            refine ⟨⟨by omega, rfl, ?_⟩, by omega⟩
            exact fun hall => hverd (hall k.val hk)
          | Rejected reason =>
            simp only [ok_bind]
            apply WP.spec_bind (Usize.add_spec (x := k) (y := 1#usize) (by simp; omega))
            intro k1 hk1
            have hk1v : k1.val = k.val + 1 := by simpa using hk1
            rw [spec_ok]
            change (k1.val ≤ lifts.val.length ∧ true = true ∧ ¬ AllFeasible domain lifts) ∧
              lifts.val.length - k1.val < lifts.val.length - k.val
            refine ⟨⟨by omega, rfl, ?_⟩, by omega⟩
            exact fun hall => hverd (hall k.val hk)
        · rw [ite_eq_right hlt, spec_ok]
          have hkeq : k.val = lifts.val.length := by
            have : ¬ k.val < lifts.val.length := by simpa [Slice.len] using hlt
            omega
          simpa [LawsLoopPost, hkeq] using hprefix
      | Some verdict =>
        cases verdict with
        | Established impossible => exact False.elim hstate
        | Refuted kind loc violation =>
          obtain ⟨rfl, hbad⟩ := hstate
          unfold growth_certificate.check_adverse_laws_loop.body
          dsimp only
          by_cases hlt : k < Slice.len lifts <;>
            simp [hlt, LawsLoopPost, hbad]
        | Rejected reason =>
          obtain ⟨rfl, hbad⟩ := hstate
          unfold growth_certificate.check_adverse_laws_loop.body
          dsimp only
          by_cases hlt : k < Slice.len lifts <;>
            simp [hlt, LawsLoopPost, hbad]
    · exact ⟨by simp, rfl, lawPrefix_empty domain lifts B⟩
  · rintro ⟨out, failure⟩ hresult
    cases failure with
    | None => simpa [LawsLoopPost, AdverseLawsSpec, spec_ok] using hresult
    | Some verdict =>
      cases verdict with
      | Established impossible => exact False.elim hresult
      | Refuted kind loc violation => simpa [LawsLoopPost, AdverseLawsSpec, spec_ok] using hresult
      | Rejected reason => simpa [LawsLoopPost, AdverseLawsSpec, spec_ok] using hresult

theorem check_adverse_laws_spec (domain : growth_certificate.ProjectedCredalDomain)
    (lifts : Slice (alloc.vec.Vec num.Q)) (B : Nat)
    (hshape : ∀ i, i < lifts.val.length → MatrixShape (alloc.vec.Vec.deref domain.a)
      domain.b.val.length (liftAt lifts i).val.length)
    (hproj : ∀ i, i < lifts.val.length → MatrixShape (alloc.vec.Vec.deref domain.projection)
      domain.projection.val.length (liftAt lifts i).val.length)
    (ha : MatrixWF (alloc.vec.Vec.deref domain.a) B)
    (hb : SliceWF (alloc.vec.Vec.deref domain.b) B)
    (hp : MatrixWF (alloc.vec.Vec.deref domain.projection) B)
    (hl : ∀ i, i < lifts.val.length → SliceWF (liftAt lifts i) B)
    (hm : domain.a.val.length < Usize.max) (hw : domain.projection.val.length < Usize.max)
    (hlen : lifts.val.length < Usize.max)
    (hn : ∀ i, i < lifts.val.length → (liftAt lifts i).val.length < Usize.max)
    (hcap : ∀ i, i < lifts.val.length →
      2 * ((liftAt lifts i).val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max)
    (hprob : ∀ i, i < lifts.val.length →
      2 * (domain.projection.val.length * ((liftAt lifts i).val.length * (2 * B + 1) + 1) +
        (liftAt lifts i).val.length * (2 * B + 1)) + 6 < Usize.max) :
    growth_certificate.check_adverse_laws domain lifts
      ⦃ verdict => AdverseLawsSpec domain lifts B verdict ⦄ := by
  apply check_adverse_laws_from_single domain lifts B hlen
  intro i hi
  exact check_adverse_law_spec domain (liftAt lifts i) B (hshape i hi) (hproj i hi)
    ha hb hp (hl i hi) hm (hn i hi) hw (hcap i hi) (hprob i hi)

theorem adverse_laws_established_feasible (domain : growth_certificate.ProjectedCredalDomain)
    (lifts : Slice (alloc.vec.Vec num.Q)) (B : Nat)
    (out : alloc.vec.Vec (alloc.vec.Vec num.Q))
    (h : AdverseLawsSpec domain lifts B (.Established out)) : AllFeasible domain lifts := by
  intro i hi
  exact (h.2 i hi).2

end SemArb.Realization.GrowthAdverse
