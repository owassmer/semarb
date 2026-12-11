import SemArb.Realization.Conservation
import SemArb.World.Conservation

/-! Admission from the actual declared inception inventory, keeper cut and signed postings.

Source completeness is an acquisition fact supplied to the verifier. These refinements establish
exactly which supplied facts it checks: a nonempty inventory, distinct required stream IDs, an
inception cover for every requirement, no matching incomplete cover, unique term applications,
and equality of the signed zero-opening fold with the keeper attestation in its own coordinate.
-/

set_option autoImplicit false

namespace SemArb.Realization.ConservationAdmission

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.Conservation

private theorem prefix_succ {P : Nat → Prop} {n : Nat}
    (h : ∀ i, i < n → P i) (hn : P n) : ∀ i, i < n + 1 → P i := by
  intro i hi
  by_cases hin : i < n
  · exact h i hin
  · have : i = n := by omega
    simpa [this] using hn

def requirementAt (required : Slice conservation.CoverageRequirement) (i : Nat) :
    conservation.CoverageRequirement :=
  required.val.getD i { stream := 0#u64, through := 0#u64 }

def historyAt (observed : Slice conservation.HistoryCoverage) (i : Nat) :
    conservation.HistoryCoverage :=
  observed.val.getD i { stream := 0#u64, from_inception := false, through := 0#u64 }

def postingKeyAt (keys : Slice conservation.PostingKey) (i : Nat) : conservation.PostingKey :=
  keys.val.getD i { occurrence_id := 0#u64, term_id := 0#u64 }

def PostingIdentity (keys : Slice conservation.PostingKey) (i : Nat) : Std.U64 × Std.U64 :=
  ((postingKeyAt keys i).occurrence_id, (postingKeyAt keys i).term_id)

def PostingUniqueBefore (keys : Slice conservation.PostingKey) (index : Nat) : Prop :=
  ∀ i, i < index → PostingIdentity keys i ≠ PostingIdentity keys index

def PostingUnique (keys : Slice conservation.PostingKey) : Prop :=
  ∀ index, index < keys.val.length → PostingUniqueBefore keys index

theorem posting_key_is_new_spec (keys : Slice conservation.PostingKey) (index : Std.Usize)
    (hindex : index.val < keys.val.length) (hlen : keys.val.length < Usize.max) :
    conservation.posting_key_is_new keys index ⦃ accepted =>
      accepted = true ↔ PostingUniqueBefore keys index.val ⦄ := by
  unfold conservation.posting_key_is_new conservation.posting_key_is_new_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => index.val - i.val)
    (inv := fun i : Std.Usize => i.val ≤ index.val ∧
      ∀ j, j < i.val → PostingIdentity keys j ≠ PostingIdentity keys index.val)
  · intro i ⟨hile, hprefix⟩
    unfold conservation.posting_key_is_new_loop.body
    by_cases hi : i < index
    · rw [ite_eq_left hi]
      have hiv : i.val < index.val := by simpa using hi
      have hik : i.val < keys.val.length := by omega
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec keys i (by simpa [Slice.length] using hik)),
        eq_ok_of_spec_eq (Slice.index_usize_spec keys index (by simpa [Slice.length] using hindex))]
      simp only [ok_bind]
      have hki : postingKeyAt keys i.val = keys.val[i.val]'hik := List.getD_eq_getElem _ _ hik
      have hkindex : postingKeyAt keys index.val = keys.val[index.val]'hindex := List.getD_eq_getElem _ _ hindex
      rw [← hki, ← hkindex]
      by_cases ho : (postingKeyAt keys i.val).occurrence_id = (postingKeyAt keys index.val).occurrence_id
      · rw [ite_eq_left ho]
        by_cases ht : (postingKeyAt keys i.val).term_id = (postingKeyAt keys index.val).term_id
        · rw [ite_eq_left ht, spec_ok]
          simp only [Bool.false_eq_true, false_iff]
          intro h
          exact h i.val hiv (Prod.ext ho ht)
        · rw [ite_eq_right ht]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hnextv : next.val = i.val + 1 := by simpa using hnext
          rw [spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          rw [hnextv]
          apply prefix_succ hprefix
          exact fun heq => ht (congrArg Prod.snd heq)
      · rw [ite_eq_right ho]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hnextv : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hnextv]
        apply prefix_succ hprefix
        exact fun heq => ho (congrArg Prod.fst heq)
    · rw [ite_eq_right hi, spec_ok]
      have hieq : i.val = index.val := by
        have : ¬ i.val < index.val := by simpa using hi
        omega
      exact ⟨fun _ => by simpa [PostingUniqueBefore, hieq] using hprefix, fun _ => rfl⟩
  · simp

def PostingUniquenessSpec (keys : Slice conservation.PostingKey) : certificate.Verdict Std.Usize → Prop
  | .Established count => count.val = keys.val.length ∧ PostingUnique keys
  | .Rejected reason => reason = .DuplicatePosting ∧ ¬ PostingUnique keys
  | .Refuted _ _ _ => False

theorem check_posting_uniqueness_spec (keys : Slice conservation.PostingKey)
    (hlen : keys.val.length < Usize.max) :
    conservation.check_posting_uniqueness keys ⦃ result => PostingUniquenessSpec keys result ⦄ := by
  unfold conservation.check_posting_uniqueness conservation.check_posting_uniqueness_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => keys.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ keys.val.length ∧
      ∀ j, j < i.val → PostingUniqueBefore keys j)
  · intro i ⟨hile, hprefix⟩
    unfold conservation.check_posting_uniqueness_loop.body
    by_cases hi : i < Slice.len keys
    · rw [ite_eq_left hi]
      have hiv : i.val < keys.val.length := by simpa [Slice.len] using hi
      apply WP.spec_bind (posting_key_is_new_spec keys i hiv hlen)
      intro accepted haccepted
      by_cases ha : accepted = true
      · rw [ite_eq_left ha]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hnextv : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hnextv]
        exact prefix_succ hprefix (haccepted.mp ha)
      · rw [ite_eq_right ha, spec_ok]
        exact ⟨rfl, fun h => ha (haccepted.mpr (h i.val hiv))⟩
    · rw [ite_eq_right hi, spec_ok]
      have hieq : i.val = keys.val.length := by
        have : ¬ i.val < keys.val.length := by simpa [Slice.len] using hi
        omega
      exact ⟨by simp [Slice.len], by simpa [PostingUnique, hieq] using hprefix⟩
  · simp

def StreamUniqueBefore (required : Slice conservation.CoverageRequirement) (index : Nat) : Prop :=
  ∀ i, i < index → (requirementAt required i).stream ≠ (requirementAt required index).stream

def RequiredStreamsUnique (required : Slice conservation.CoverageRequirement) : Prop :=
  ∀ index, index < required.val.length → StreamUniqueBefore required index

theorem stream_unique_before_spec (required : Slice conservation.CoverageRequirement)
    (index : Std.Usize) (hindex : index.val < required.val.length)
    (hlen : required.val.length < Usize.max) :
    conservation.stream_unique_before required index ⦃ accepted =>
      accepted = true ↔ StreamUniqueBefore required index.val ⦄ := by
  unfold conservation.stream_unique_before conservation.stream_unique_before_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => index.val - i.val)
    (inv := fun i : Std.Usize => i.val ≤ index.val ∧
      ∀ j, j < i.val → (requirementAt required j).stream ≠ (requirementAt required index.val).stream)
  · intro i ⟨hile, hprefix⟩
    unfold conservation.stream_unique_before_loop.body
    by_cases hi : i < index
    · rw [ite_eq_left hi]
      have hiv : i.val < index.val := by simpa using hi
      have hir : i.val < required.val.length := by omega
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec required i (by simpa [Slice.length] using hir)),
        eq_ok_of_spec_eq (Slice.index_usize_spec required index (by simpa [Slice.length] using hindex))]
      simp only [ok_bind]
      have hri : requirementAt required i.val = required.val[i.val]'hir := List.getD_eq_getElem _ _ hir
      have hrindex : requirementAt required index.val = required.val[index.val]'hindex := List.getD_eq_getElem _ _ hindex
      rw [← hri, ← hrindex]
      by_cases hs : (requirementAt required i.val).stream = (requirementAt required index.val).stream
      · rw [ite_eq_left hs, spec_ok]
        simp only [Bool.false_eq_true, false_iff]
        intro h
        exact h i.val hiv hs
      · rw [ite_eq_right hs]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hnextv : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hnextv]
        exact prefix_succ hprefix hs
    · rw [ite_eq_right hi, spec_ok]
      have hieq : i.val = index.val := by
        have : ¬ i.val < index.val := by simpa using hi
        omega
      exact ⟨fun _ => by simpa [StreamUniqueBefore, hieq] using hprefix, fun _ => rfl⟩
  · simp

def ValidCover (required : conservation.CoverageRequirement) (observed : conservation.HistoryCoverage) : Prop :=
  observed.from_inception = true ∧ required.through.val ≤ observed.through.val

def FoundPrefix (required : conservation.CoverageRequirement)
    (observed : Slice conservation.HistoryCoverage) (n : Nat) : Prop :=
  ∃ j, j < n ∧ (historyAt observed j).stream = required.stream

def CoveredPrefix (required : conservation.CoverageRequirement)
    (observed : Slice conservation.HistoryCoverage) (n : Nat) : Prop :=
  ∀ j, j < n → (historyAt observed j).stream = required.stream → ValidCover required (historyAt observed j)

/-- At least one matching cover is present and every matching fact covers inception and the cut. -/
def ObservedCovers (required : conservation.CoverageRequirement)
    (observed : Slice conservation.HistoryCoverage) : Prop :=
  FoundPrefix required observed observed.val.length ∧ CoveredPrefix required observed observed.val.length

theorem observed_covers_spec (required : conservation.CoverageRequirement)
    (observed : Slice conservation.HistoryCoverage) (hlen : observed.val.length < Usize.max) :
    conservation.observed_covers required observed ⦃ accepted =>
      accepted = true ↔ ObservedCovers required observed ⦄ := by
  unfold conservation.observed_covers conservation.observed_covers_loop
  apply loop.spec_decr_nat
    (measure := fun st : Bool × Std.Usize => observed.val.length - st.2.val)
    (inv := fun st : Bool × Std.Usize => st.2.val ≤ observed.val.length ∧
      (st.1 = true ↔ FoundPrefix required observed st.2.val) ∧ CoveredPrefix required observed st.2.val)
  · rintro ⟨covered, j⟩ ⟨hjle, hfound, hcovered⟩
    dsimp only at *
    unfold conservation.observed_covers_loop.body
    by_cases hj : j < Slice.len observed
    · rw [ite_eq_left hj]
      have hjv : j.val < observed.val.length := by simpa [Slice.len] using hj
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec observed j (by simpa [Slice.length] using hjv))]
      simp only [ok_bind]
      have hentry : historyAt observed j.val = observed.val[j.val]'hjv := List.getD_eq_getElem _ _ hjv
      rw [← hentry]
      by_cases hstream : (historyAt observed j.val).stream = required.stream
      · rw [ite_eq_left hstream]
        by_cases hgenesis : (historyAt observed j.val).from_inception = true
        · rw [ite_eq_left hgenesis]
          by_cases hshort : (historyAt observed j.val).through < required.through
          · rw [ite_eq_left hshort, spec_ok]
            simp only [Bool.false_eq_true, false_iff]
            intro h
            have hv := (h.2 j.val hjv hstream).2
            have hlt : (historyAt observed j.val).through.val < required.through.val := by simpa using hshort
            omega
          · rw [ite_eq_right hshort]
            have hcut : required.through.val ≤ (historyAt observed j.val).through.val := by
              have : ¬ (historyAt observed j.val).through.val < required.through.val := by simpa using hshort
              omega
            apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by simp; omega))
            intro next hnext
            have hnextv : next.val = j.val + 1 := by simpa using hnext
            rw [spec_ok]
            dsimp only
            refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
            · exact ⟨fun _ => ⟨j.val, by omega, hstream⟩, fun _ => rfl⟩
            · rw [hnextv]
              exact prefix_succ hcovered (fun _ => ⟨hgenesis, hcut⟩)
        · rw [ite_eq_right hgenesis, spec_ok]
          simp only [Bool.false_eq_true, false_iff]
          intro h
          exact hgenesis (h.2 j.val hjv hstream).1
      · rw [ite_eq_right hstream]
        apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hnextv : next.val = j.val + 1 := by simpa using hnext
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [hnextv]
          refine ⟨fun hc => ?_, fun h => ?_⟩
          · obtain ⟨k, hk, hks⟩ := hfound.mp hc
            exact ⟨k, by omega, hks⟩
          · obtain ⟨k, hk, hks⟩ := h
            have hkj : k < j.val := by
              by_contra hbad
              have hkeq : k = j.val := by omega
              exact hstream (by simpa [hkeq] using hks)
            exact hfound.mpr ⟨k, hkj, hks⟩
        · rw [hnextv]
          exact prefix_succ hcovered (fun hs => False.elim (hstream hs))
    · rw [ite_eq_right hj, spec_ok]
      have hjeq : j.val = observed.val.length := by
        have : ¬ j.val < observed.val.length := by simpa [Slice.len] using hj
        omega
      rw [hjeq] at hfound hcovered
      exact ⟨fun h => ⟨hfound.mp h, hcovered⟩, fun h => hfound.mpr h.1⟩
  · simp [FoundPrefix, CoveredPrefix]

def EveryRequirementCovered (required : Slice conservation.CoverageRequirement)
    (observed : Slice conservation.HistoryCoverage) : Prop :=
  ∀ i, i < required.val.length → ObservedCovers (requirementAt required i) observed

def CoverageReady (required : Slice conservation.CoverageRequirement)
    (observed : Slice conservation.HistoryCoverage) : Prop :=
  0 < required.val.length ∧ RequiredStreamsUnique required ∧ EveryRequirementCovered required observed

def CoverageSpec (required : Slice conservation.CoverageRequirement)
    (observed : Slice conservation.HistoryCoverage) : certificate.Verdict Std.Usize → Prop
  | .Established count => count.val = required.val.length ∧ CoverageReady required observed
  | .Refuted _ _ _ => False
  | .Rejected reason => ¬ CoverageReady required observed ∧
      ((reason = .DimensionMismatch ∧ ¬ RequiredStreamsUnique required) ∨
        (reason = .IncompleteHistory ∧
          (required.val.length = 0 ∨ ¬ EveryRequirementCovered required observed)))

theorem check_inception_coverage_spec (required : Slice conservation.CoverageRequirement)
    (observed : Slice conservation.HistoryCoverage)
    (hr : required.val.length < Usize.max) (ho : observed.val.length < Usize.max) :
    conservation.check_inception_coverage required observed ⦃ verdict => CoverageSpec required observed verdict ⦄ := by
  unfold conservation.check_inception_coverage
  apply WP.spec_bind (core.slice.Slice.is_empty_spec required)
  intro empty hempty
  by_cases he : empty = true
  · rw [ite_eq_left he, spec_ok]
    have hzero : required.val.length = 0 := by
      rw [hempty] at he
      simpa [Slice.length] using he
    exact ⟨fun h => by have := h.1; omega, Or.inr ⟨rfl, Or.inl hzero⟩⟩
  · rw [ite_eq_right he]
    have hnonempty : 0 < required.val.length := by
      by_contra h
      have hzero : required.val.length = 0 := by omega
      apply he
      rw [hempty]
      simp [Slice.length, hzero]
    unfold conservation.check_inception_coverage_loop
    apply loop.spec_decr_nat
      (measure := fun i : Std.Usize => required.val.length - i.val)
      (inv := fun i : Std.Usize => i.val ≤ required.val.length ∧
        ∀ j, j < i.val → StreamUniqueBefore required j ∧ ObservedCovers (requirementAt required j) observed)
    · intro i ⟨hile, hprefix⟩
      unfold conservation.check_inception_coverage_loop.body
      by_cases hi : i < Slice.len required
      · rw [ite_eq_left hi]
        have hiv : i.val < required.val.length := by simpa [Slice.len] using hi
        apply WP.spec_bind (stream_unique_before_spec required i hiv hr)
        intro unique hunique
        by_cases hu : unique = true
        · rw [ite_eq_left hu]
          rw [eq_ok_of_spec_eq (Slice.index_usize_spec required i (by simpa [Slice.length] using hiv))]
          simp only [ok_bind]
          have hri : requirementAt required i.val = required.val[i.val]'hiv := List.getD_eq_getElem _ _ hiv
          rw [← hri]
          apply WP.spec_bind (observed_covers_spec (requirementAt required i.val) observed ho)
          intro covered hcovered
          by_cases hc : covered = true
          · rw [ite_eq_left hc]
            apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
            intro next hnext
            have hnextv : next.val = i.val + 1 := by simpa using hnext
            rw [spec_ok]
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            rw [hnextv]
            exact prefix_succ hprefix ⟨hunique.mp hu, hcovered.mp hc⟩
          · rw [ite_eq_right hc, spec_ok]
            have hbad : ¬ EveryRequirementCovered required observed := fun h => hc (hcovered.mpr (h i.val hiv))
            exact ⟨fun h => hbad h.2.2, Or.inr ⟨rfl, Or.inr hbad⟩⟩
        · rw [ite_eq_right hu, spec_ok]
          have hbad : ¬ RequiredStreamsUnique required := fun h => hu (hunique.mpr (h i.val hiv))
          exact ⟨fun h => hbad h.2.1, Or.inl ⟨rfl, hbad⟩⟩
      · rw [ite_eq_right hi, spec_ok]
        have hieq : i.val = required.val.length := by
          have : ¬ i.val < required.val.length := by simpa [Slice.len] using hi
          omega
        rw [hieq] at hprefix
        exact ⟨by simp [Slice.len], hnonempty, fun j hj => (hprefix j hj).1,
          fun j hj => (hprefix j hj).2⟩
    · simp

def AttestationBindingSpec (covered attested : opt.Opt Std.U64) : certificate.Verdict Std.U64 → Prop
  | .Established cut => covered = .Some cut ∧ attested = .Some cut
  | .Refuted _ _ _ => False
  | .Rejected reason =>
      (covered = .None ∧ reason = .IncompleteHistory) ∨
      (∃ cut, covered = .Some cut ∧ attested = .None ∧ reason = .AttestationMissing) ∨
      (∃ c a, covered = .Some c ∧ attested = .Some a ∧ c ≠ a ∧ reason = .IncompleteHistory)

theorem check_attestation_binding_spec (covered attested : opt.Opt Std.U64) :
    conservation.check_attestation_binding covered attested ⦃ verdict =>
      AttestationBindingSpec covered attested verdict ⦄ := by
  cases covered with
  | None => simp [conservation.check_attestation_binding, AttestationBindingSpec]
  | Some c =>
    cases attested with
    | None => simp [conservation.check_attestation_binding, AttestationBindingSpec]
    | Some a =>
      by_cases h : c = a
      · subst c
        simp [conservation.check_attestation_binding, core.cmp.impls.PartialEqU64.eq,
          lift, AttestationBindingSpec]
      · have hv : c.val ≠ a.val := fun heq => h (UScalar.eq_of_val_eq heq)
        simp [conservation.check_attestation_binding, core.cmp.impls.PartialEqU64.eq,
          lift, h, hv, AttestationBindingSpec]

def ConservationInputsReady (required : Slice conservation.CoverageRequirement)
    (coverage : Slice conservation.HistoryCoverage) (attested : opt.Opt num.Q) (conflict : Bool) : Prop :=
  conflict = false ∧ CoverageReady required coverage ∧ ∃ value, attested = .Some value

def AttestationWF (attested : opt.Opt num.Q) (B : Nat) : Prop :=
  match attested with
  | .None => True
  | .Some value => QWF value ∧ qLimbs value ≤ B

def ConservationSpec (coordinate : conservation.Coordinate)
    (required : Slice conservation.CoverageRequirement) (coverage : Slice conservation.HistoryCoverage)
    (postings : Slice num.Q) (attested : opt.Opt num.Q) (conflict : Bool)
    (verdict : certificate.Verdict num.Q) : Prop :=
  match verdict with
  | .Rejected reason => ¬ ConservationInputsReady required coverage attested conflict ∧
      (reason = .AccountConflict ∨ reason = .IncompleteHistory ∨
        reason = .DimensionMismatch ∨ reason = .AttestationMissing)
  | .Established _ | .Refuted _ _ _ =>
      conflict = false ∧ CoverageReady required coverage ∧ ∃ value, attested = .Some value ∧
        AmountComparisonSpec coordinate (postings.val.map absQ).sum (absQ value) verdict

/-- Structural rejection and either signed residual are distinguished by the actual public check. -/
theorem check_conservation_spec (coordinate : conservation.Coordinate)
    (required : Slice conservation.CoverageRequirement) (coverage : Slice conservation.HistoryCoverage)
    (postings : Slice num.Q) (attested : opt.Opt num.Q) (conflict : Bool) (B : Nat)
    (hr : required.val.length < Usize.max) (ho : coverage.val.length < Usize.max)
    (hp : ∀ q ∈ postings.val, QWF q) (ha : AttestationWF attested B)
    (resources : SumResources postings B) :
    conservation.check_conservation coordinate required coverage postings attested conflict ⦃ verdict =>
      ConservationSpec coordinate required coverage postings attested conflict verdict ⦄ := by
  unfold conservation.check_conservation
  cases conflict with
  | true => simp [ConservationSpec, ConservationInputsReady]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (check_inception_coverage_spec required coverage hr ho)
    intro covered hcovered
    cases covered with
    | Refuted kind loc violation => exact False.elim hcovered
    | Rejected reason =>
      rw [spec_ok]
      refine ⟨fun h => hcovered.1 h.2.1, ?_⟩
      rcases hcovered.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    | Established count =>
      have hcoverage := hcovered.2
      cases attested with
      | None =>
        rw [spec_ok]
        refine ⟨?_, by simp⟩
        rintro ⟨_, _, value, hvalue⟩
        cases hvalue
      | Some value =>
        apply WP.spec_bind (sum_postings_spec postings B hp resources)
        intro total ⟨htotalWF, htotalValue, htotalSize⟩
        have hvalueWF := ha.1
        have hvalueSize := ha.2
        have hcap := resources.2.2
        have hproduct : (postings.val.length + 1) * (B + 1) = postings.val.length * (B + 1) + B + 1 := by ring
        rw [hproduct] at hcap
        refine spec_mono (compare_amounts_spec coordinate total value htotalWF hvalueWF (by omega)) ?_
        intro verdict hverdict
        cases verdict with
        | Rejected reason => exact False.elim hverdict
        | Established checked =>
          exact ⟨rfl, hcoverage, value, rfl, by simpa [htotalValue] using hverdict⟩
        | Refuted kind loc violation =>
          exact ⟨rfl, hcoverage, value, rfl, by simpa [htotalValue] using hverdict⟩

theorem check_posting_uniqueness_positive (keys : Slice conservation.PostingKey)
    (hlen : keys.val.length < Usize.max) (hunique : PostingUnique keys) :
    conservation.check_posting_uniqueness keys = ok (.Established (Slice.len keys)) := by
  obtain ⟨verdict, heq, hspec⟩ := exists_ok_of_spec (check_posting_uniqueness_spec keys hlen)
  cases verdict with
  | Established count =>
    have hcount : count = Slice.len keys := UScalar.eq_of_val_eq (by simpa [Slice.len] using hspec.1)
    simpa [hcount] using heq
  | Rejected reason => exact False.elim (hspec.2 hunique)
  | Refuted kind loc violation => exact False.elim hspec

theorem check_inception_coverage_positive (required : Slice conservation.CoverageRequirement)
    (observed : Slice conservation.HistoryCoverage)
    (hr : required.val.length < Usize.max) (ho : observed.val.length < Usize.max)
    (hready : CoverageReady required observed) :
    conservation.check_inception_coverage required observed = ok (.Established (Slice.len required)) := by
  obtain ⟨verdict, heq, hspec⟩ := exists_ok_of_spec (check_inception_coverage_spec required observed hr ho)
  cases verdict with
  | Established count =>
    have hcount : count = Slice.len required := UScalar.eq_of_val_eq (by simpa [Slice.len] using hspec.1)
    simpa [hcount] using heq
  | Rejected reason => exact False.elim (hspec.1 hready)
  | Refuted kind loc violation => exact False.elim hspec

theorem check_attestation_binding_positive (cut : Std.U64) :
    conservation.check_attestation_binding (.Some cut) (.Some cut) = ok (.Established cut) := by
  simp [conservation.check_attestation_binding, core.cmp.impls.PartialEqU64.eq, lift]

/-- A complete conflict-free history whose signed sum equals its keeper attestation is admitted. -/
theorem check_conservation_positive (coordinate : conservation.Coordinate)
    (required : Slice conservation.CoverageRequirement) (coverage : Slice conservation.HistoryCoverage)
    (postings : Slice num.Q) (attested : num.Q) (B : Nat)
    (hr : required.val.length < Usize.max) (ho : coverage.val.length < Usize.max)
    (hp : ∀ q ∈ postings.val, QWF q) (ha : QWF attested) (hal : qLimbs attested ≤ B)
    (resources : SumResources postings B) (hready : CoverageReady required coverage)
    (hequal : (postings.val.map absQ).sum = absQ attested) :
    ∃ checked, conservation.check_conservation coordinate required coverage postings (.Some attested) false =
      ok (.Established checked) ∧ QWF checked ∧ absQ checked = absQ attested := by
  obtain ⟨verdict, hresult, hspec⟩ := exists_ok_of_spec
    (check_conservation_spec coordinate required coverage postings (.Some attested) false B hr ho hp ⟨ha, hal⟩ resources)
  cases verdict with
  | Established checked =>
    obtain ⟨_, _, value, hvalue, hchecked⟩ := hspec
    cases hvalue
    exact ⟨checked, hresult, hchecked.1, hchecked.2.1.trans hequal⟩
  | Rejected reason =>
    exact False.elim (hspec.1 ⟨rfl, hready, attested, rfl⟩)
  | Refuted kind loc violation =>
    obtain ⟨_, _, value, hvalue, hresidual⟩ := hspec
    cases hvalue
    have hzero : absQ violation = 0 := by simpa [hequal] using hresidual.2.2.1
    have hpositive := hresidual.2.2.2
    exact False.elim (by linarith)

def absRequirement (r : conservation.CoverageRequirement) : World.Conservation.Coverage :=
  { stream := r.stream.val, fromInception := true, through := r.through.val }

def absHistory (h : conservation.HistoryCoverage) : World.Conservation.Coverage :=
  { stream := h.stream.val, fromInception := h.from_inception, through := h.through.val }

theorem coverage_ready_world (required : Slice conservation.CoverageRequirement)
    (observed : Slice conservation.HistoryCoverage) (h : CoverageReady required observed) :
    World.Conservation.InceptionComplete (required.val.map absRequirement) (observed.val.map absHistory) := by
  refine ⟨?_, ?_⟩
  · intro heq
    have hlen := congrArg List.length heq
    simp only [List.length_map, List.length_nil] at hlen
    have := h.1
    omega
  · intro requirement hmem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨i, hi, hri⟩ := List.mem_iff_getElem.mp hr
    have hat : requirementAt required i = r := by
      unfold requirementAt
      rw [List.getD_eq_getElem _ _ hi, hri]
    have hcover := h.2.2 i hi
    rw [hat] at hcover
    obtain ⟨j, hj, hstream⟩ := hcover.1
    have hvalid := hcover.2 j hj hstream
    refine ⟨absHistory (historyAt observed j), ?_, ?_⟩
    · apply List.mem_map.mpr
      refine ⟨historyAt observed j, ?_, rfl⟩
      unfold historyAt
      rw [List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
    · exact ⟨congrArg UScalar.val hstream.symm, hvalid.1, hvalid.2⟩

/-- In particular, every established result is a zero residual of the complete signed history. -/
theorem check_conservation_zero_residual (coordinate : conservation.Coordinate)
    (required : Slice conservation.CoverageRequirement) (coverage : Slice conservation.HistoryCoverage)
    (postings : Slice num.Q) (attested : opt.Opt num.Q) (conflict : Bool) (B : Nat)
    (hr : required.val.length < Usize.max) (ho : coverage.val.length < Usize.max)
    (hp : ∀ q ∈ postings.val, QWF q) (ha : AttestationWF attested B)
    (resources : SumResources postings B) :
    conservation.check_conservation coordinate required coverage postings attested conflict ⦃ verdict =>
      match verdict with
      | .Established checked => conflict = false ∧
          World.Conservation.InceptionComplete (required.val.map absRequirement) (coverage.val.map absHistory) ∧
          ∃ value, attested = .Some value ∧ QWF checked ∧
            absQ checked = World.Conservation.reconstructed (postings.val.map absQ) ∧
            World.Conservation.residual (postings.val.map absQ) (absQ value) = 0
      | .Refuted _ _ _ | .Rejected _ => True ⦄ := by
  refine spec_mono (check_conservation_spec coordinate required coverage postings attested conflict B
    hr ho hp ha resources) ?_
  intro verdict h
  cases verdict with
  | Rejected reason => trivial
  | Refuted kind loc violation => trivial
  | Established checked =>
    obtain ⟨hconflict, hcoverage, value, hattested, hamount⟩ := h
    exact ⟨hconflict, coverage_ready_world required coverage hcoverage, value, hattested,
      hamount.1, hamount.2.1, World.Conservation.residual_zero_iff _ _ |>.mpr hamount.2.2⟩

end SemArb.Realization.ConservationAdmission
