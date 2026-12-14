import SemArb.Realization.Conservation

/-! Term applications admitted into an account's conservation are unique: no occurrence and
term pair is applied twice. -/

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

end SemArb.Realization.ConservationAdmission
