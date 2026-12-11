import SemArb.Realization.LinearKernel

/-!
# Native cash pools and joint reservations

The extracted funding checker adds every additional reservation in its native
pool, retains the greater of existing encumbrance and the post-cancel floor,
and checks the resulting requirement against that pool's cash. Its returned
headroom is the sum of these coordinates, not a currency conversion.

All executable-refinement premises concern rational representation and machine
capacity. Pool identity, signs, solvency, and joint funding are checked outcomes.
-/

set_option autoImplicit false

namespace SemArb.Realization.PoolFunding

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers

def PoolIdsDistinct (pools : List certificate.CertPoolBalance) : Prop :=
  ∀ i (hi : i < pools.length) j (hj : j < pools.length),
    i < j → (pools[i]'hi).pool_id ≠ (pools[j]'hj).pool_id

def PoolResolved (pools : List certificate.CertPoolBalance) (id : Std.U64) : Prop :=
  ∃ p ∈ pools, p.pool_id = id

def EntriesValid (pools : List certificate.CertPoolBalance)
    (entries : List certificate.CertPoolEntry) : Prop :=
  ∀ e ∈ entries, 0 ≤ absQ e.amount ∧ PoolResolved pools e.pool_id

def reserveFor (id : Std.U64) (entries : List certificate.CertPoolEntry) : ℚ :=
  (entries.map (fun e => if e.pool_id = id then absQ e.amount else 0)).sum

def floorFor (id : Std.U64) (entries : List certificate.CertPoolEntry) : ℚ :=
  entries.foldl (fun prior e => if e.pool_id = id then max prior (absQ e.amount) else prior) 0

def required (p : certificate.CertPoolBalance)
    (additional floors : List certificate.CertPoolEntry) : ℚ :=
  max (absQ p.existing_encumbrance) (floorFor p.pool_id floors) +
    reserveFor p.pool_id additional

def FundingAdmissible (pools : List certificate.CertPoolBalance)
    (additional floors : List certificate.CertPoolEntry) : Prop :=
  PoolIdsDistinct pools ∧
  (∀ p ∈ pools, 0 ≤ absQ p.existing_encumbrance) ∧
  EntriesValid pools additional ∧ EntriesValid pools floors ∧
  ∀ p ∈ pools, required p additional floors ≤ absQ p.cash

def totalHeadroom (pools : List certificate.CertPoolBalance)
    (additional floors : List certificate.CertPoolEntry) : ℚ :=
  (pools.map (fun p => absQ p.cash - required p additional floors)).sum

def PoolsWF (pools : List certificate.CertPoolBalance) (B : Nat) : Prop :=
  ∀ p ∈ pools, QWF p.cash ∧ qLimbs p.cash ≤ B ∧
    QWF p.existing_encumbrance ∧ qLimbs p.existing_encumbrance ≤ B

def EntriesWF (entries : List certificate.CertPoolEntry) (B : Nat) : Prop :=
  ∀ e ∈ entries, QWF e.amount ∧ qLimbs e.amount ≤ B

theorem reserveFor_append (id : Std.U64) (entries : List certificate.CertPoolEntry)
    (entry : certificate.CertPoolEntry) :
    reserveFor id (entries ++ [entry]) = reserveFor id entries +
      (if entry.pool_id = id then absQ entry.amount else 0) := by
  simp [reserveFor]

theorem floorFor_append (id : Std.U64) (entries : List certificate.CertPoolEntry)
    (entry : certificate.CertPoolEntry) :
    floorFor id (entries ++ [entry]) =
      if entry.pool_id = id then max (floorFor id entries) (absQ entry.amount)
      else floorFor id entries := by
  simp [floorFor, List.foldl_append]

theorem reserveFor_nonnegative (pools : List certificate.CertPoolBalance)
    (entries : List certificate.CertPoolEntry) (h : EntriesValid pools entries)
    (id : Std.U64) : 0 ≤ reserveFor id entries := by
  unfold reserveFor
  apply List.sum_nonneg
  intro value hvalue
  obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hvalue
  split
  · exact (h entry hentry).1
  · exact le_rfl

private theorem floorFold_nonnegative (id : Std.U64)
    (entries : List certificate.CertPoolEntry) (initial : ℚ) (h : 0 ≤ initial) :
    0 ≤ entries.foldl
      (fun prior e => if e.pool_id = id then max prior (absQ e.amount) else prior) initial := by
  induction entries generalizing initial with
  | nil => exact h
  | cons entry rest ih =>
    simp only [List.foldl_cons]
    apply ih
    split
    · exact le_trans h (le_max_left _ _)
    · exact h

theorem floorFor_nonnegative (id : Std.U64) (entries : List certificate.CertPoolEntry) :
    0 ≤ floorFor id entries := floorFold_nonnegative id entries 0 le_rfl

theorem distinct_index_eq (pools : List certificate.CertPoolBalance)
    (h : PoolIdsDistinct pools) (i j : Nat) (hi : i < pools.length) (hj : j < pools.length)
    (heq : (pools[i]'hi).pool_id = (pools[j]'hj).pool_id) : i = j := by
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact False.elim (h i hi j hj hlt heq)
  · exact he
  · exact False.elim (h j hj i hi hgt heq.symm)

theorem zero_vec_spec (n : Std.Usize) (hcap : n.val < Usize.max) :
    certificate.zero_vec n ⦃ out => out.val.length = n.val ∧
      ∀ q ∈ out.val, absQ q = 0 ∧ QWF q ∧ qLimbs q = 0 ⦄ := by
  unfold certificate.zero_vec certificate.zero_vec_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec num.Q × Std.Usize => n.val - s.2.val)
    (inv := fun s : alloc.vec.Vec num.Q × Std.Usize =>
      s.2.val ≤ n.val ∧ s.1.val.length = s.2.val ∧
      ∀ q ∈ s.1.val, absQ q = 0 ∧ QWF q ∧ qLimbs q = 0)
  · rintro ⟨out, i⟩ ⟨hile, hlen, hvalues⟩
    unfold certificate.zero_vec_loop.body
    dsimp only at *
    by_cases hlt : i < n
    · rw [ite_eq_left hlt]
      have hit : i.val < n.val := hlt
      apply WP.spec_bind q_zero_spec
      intro zero ⟨hz, hzwf, hzlimbs⟩
      apply WP.spec_bind (alloc.vec.Vec.push_spec out zero (by omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro i1 hi1
      have hi1v : i1.val = i.val + 1 := by simpa using hi1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, by simp [hnext, hlen, hi1v], ?_⟩, by omega⟩
      intro q hq
      rw [hnext] at hq
      rcases List.mem_append.mp hq with hprev | hnew
      · exact hvalues q hprev
      · have : q = zero := by simpa using hnew
        subst q
        exact ⟨hz, hzwf, hzlimbs⟩
    · rw [ite_eq_right hlt, spec_ok]
      have hit : ¬i.val < n.val := hlt
      exact ⟨by omega, hvalues⟩
  · simp [alloc.vec.Vec.new]

def FoundPool (pools : List certificate.CertPoolBalance) (id : Std.U64)
    (result : opt.Opt Std.Usize) : Prop :=
  match result with
  | .None => ¬PoolResolved pools id
  | .Some index => ∃ hi : index.val < pools.length,
      (pools[index.val]'hi).pool_id = id ∧
      ∀ j (hj : j < pools.length), j < index.val → (pools[j]'hj).pool_id ≠ id

theorem find_pool_index_spec (pools : Slice certificate.CertPoolBalance)
    (id : Std.U64) (hcap : pools.val.length < Usize.max) :
    certificate.find_pool_index pools id ⦃ result => FoundPool pools.val id result ⦄ := by
  unfold certificate.find_pool_index certificate.find_pool_index_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => pools.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ pools.val.length ∧
      ∀ j (hj : j < pools.val.length), j < i.val → (pools.val[j]'hj).pool_id ≠ id)
  · intro i ⟨hile, hprev⟩
    unfold certificate.find_pool_index_loop.body
    by_cases hlt : i < Slice.len pools
    · rw [ite_eq_left hlt]
      have hi : i.val < pools.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec pools i (by simpa [Slice.length] using hi))]
      simp only [ok_bind]
      by_cases heq : (pools.val[i.val]'hi).pool_id = id
      · rw [ite_eq_left heq, spec_ok]
        exact ⟨hi, heq, hprev⟩
      · rw [ite_eq_right heq]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro i1 hi1
        have hi1v : i1.val = i.val + 1 := by simpa using hi1
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj hji
        by_cases hbefore : j < i.val
        · exact hprev j hj hbefore
        · have : j = i.val := by omega
          subst j
          exact heq
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = pools.val.length := by
        have : ¬i.val < pools.val.length := by simpa [Slice.len] using hlt
        omega
      rintro ⟨p, hp, heq⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      exact hprev j hj (by omega) heq
  · simp

theorem has_pool_id_from_spec (pools : Slice certificate.CertPoolBalance)
    (start : Std.Usize) (id : Std.U64) (hstart : start.val ≤ pools.val.length)
    (hcap : pools.val.length < Usize.max) :
    certificate.has_pool_id_from pools start id ⦃ found =>
      found = true ↔ ∃ j, ∃ hj : j < pools.val.length,
        start.val ≤ j ∧ (pools.val[j]'hj).pool_id = id ⦄ := by
  unfold certificate.has_pool_id_from certificate.has_pool_id_from_loop
  apply loop.spec_decr_nat
    (measure := fun j : Std.Usize => pools.val.length - j.val)
    (inv := fun j : Std.Usize => start.val ≤ j.val ∧ j.val ≤ pools.val.length ∧
      ∀ k (hk : k < pools.val.length), start.val ≤ k → k < j.val →
        (pools.val[k]'hk).pool_id ≠ id)
  · intro j ⟨hstartj, hjle, hprev⟩
    unfold certificate.has_pool_id_from_loop.body
    by_cases hlt : j < Slice.len pools
    · rw [ite_eq_left hlt]
      have hj : j.val < pools.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec pools j (by simpa [Slice.length] using hj))]
      simp only [ok_bind]
      by_cases heq : (pools.val[j.val]'hj).pool_id = id
      · rw [ite_eq_left heq, spec_ok]
        exact ⟨fun _ => ⟨j.val, hj, hstartj, heq⟩, fun _ => rfl⟩
      · rw [ite_eq_right heq]
        apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by simp; omega))
        intro j1 hj1
        have hj1v : j1.val = j.val + 1 := by simpa using hj1
        rw [spec_ok]
        refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
        intro k hk hsk hkj
        by_cases hbefore : k < j.val
        · exact hprev k hk hsk hbefore
        · have : k = j.val := by omega
          subst k
          exact heq
    · rw [ite_eq_right hlt, spec_ok]
      have hend : j.val = pools.val.length := by
        have : ¬j.val < pools.val.length := by simpa [Slice.len] using hlt
        omega
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨k, hk, hsk, heq⟩
      exact hprev k hk hsk (by omega) heq
  · exact ⟨le_rfl, hstart, fun k _ hsk hks => False.elim (by omega)⟩

def BaseAdmissible (pools : List certificate.CertPoolBalance) : Prop :=
  PoolIdsDistinct pools ∧ ∀ p ∈ pools,
    0 ≤ absQ p.existing_encumbrance ∧ absQ p.existing_encumbrance ≤ absQ p.cash

def BaseVerdict (pools : List certificate.CertPoolBalance)
    (verdict : certificate.Verdict Bool) : Prop :=
  match verdict with
  | .Established value => value = true ∧ BaseAdmissible pools
  | .Refuted kind loc violation => kind = .PoolShortfall ∧ QWF violation ∧
      ∃ p ∈ pools, loc = .Pool p.pool_id ∧ 0 ≤ absQ p.existing_encumbrance ∧
        absQ p.cash < absQ p.existing_encumbrance ∧
        absQ violation = absQ p.existing_encumbrance - absQ p.cash
  | .Rejected reason =>
      (reason = .NegativeQuantity ∧ ∃ p ∈ pools, absQ p.existing_encumbrance < 0) ∨
      (reason = .DuplicatePool ∧ ¬PoolIdsDistinct pools)

theorem check_pools_unique_and_solvent_spec (pools : Slice certificate.CertPoolBalance)
    (B : Nat) (hwf : PoolsWF pools.val B) (hlen : pools.val.length < Usize.max)
    (hcap : 4 * B + 4 < Usize.max) :
    certificate.check_pools_unique_and_solvent pools ⦃ verdict => BaseVerdict pools.val verdict ⦄ := by
  unfold certificate.check_pools_unique_and_solvent certificate.check_pools_unique_and_solvent_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => pools.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ pools.val.length ∧
      ∀ j (hj : j < pools.val.length), j < i.val →
        0 ≤ absQ (pools.val[j]'hj).existing_encumbrance ∧
        absQ (pools.val[j]'hj).existing_encumbrance ≤ absQ (pools.val[j]'hj).cash ∧
        ∀ k (hk : k < pools.val.length), j < k →
          (pools.val[j]'hj).pool_id ≠ (pools.val[k]'hk).pool_id)
  · intro i ⟨hile, hprev⟩
    unfold certificate.check_pools_unique_and_solvent_loop.body
    by_cases hlt : i < Slice.len pools
    · rw [ite_eq_left hlt]
      have hi : i.val < pools.val.length := by simpa [Slice.len] using hlt
      have hpool := hwf _ (List.getElem_mem hi)
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec pools i (by simpa [Slice.length] using hi))]
      simp only [ok_bind]
      apply WP.spec_bind (q_is_negative_spec _ hpool.2.2.1)
      intro negative hnegative
      by_cases hneg : negative = true
      · rw [ite_eq_left hneg, spec_ok]
        exact Or.inl ⟨rfl, _, List.getElem_mem hi, hnegative.mp hneg⟩
      · rw [ite_eq_right hneg]
        have hnonneg : 0 ≤ absQ (pools.val[i.val]'hi).existing_encumbrance :=
          le_of_not_gt (fun h => hneg (hnegative.mpr h))
        apply WP.spec_bind (LinearKernel.gt_q_spec _ _ hpool.2.2.1 hpool.1 (by omega))
        intro short hshort
        by_cases hbad : short = true
        · rw [ite_eq_left hbad]
          simp only [certificate.pool_loc, ok_bind]
          apply WP.spec_bind (q_sub_spec _ _ hpool.2.2.1 hpool.1 (by omega))
          intro violation ⟨hv, hvwf, _⟩
          rw [spec_ok]
          exact ⟨rfl, hvwf, _, List.getElem_mem hi, rfl, hnonneg, hshort.mp hbad, hv⟩
        · rw [ite_eq_right hbad]
          have hsolvent : absQ (pools.val[i.val]'hi).existing_encumbrance ≤
              absQ (pools.val[i.val]'hi).cash := le_of_not_gt (fun h => hbad (hshort.mpr h))
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro i1 hi1
          have hi1v : i1.val = i.val + 1 := by simpa using hi1
          apply WP.spec_bind (has_pool_id_from_spec pools i1 _ (by omega) hlen)
          intro duplicate hduplicate
          by_cases hdup : duplicate = true
          · rw [ite_eq_left hdup, spec_ok]
            right
            refine ⟨rfl, ?_⟩
            intro hdistinct
            obtain ⟨j, hj, hij, heq⟩ := hduplicate.mp hdup
            exact hdistinct i.val hi j hj (by omega) heq.symm
          · rw [ite_eq_right hdup, spec_ok]
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            intro j hj hjnext
            by_cases hbefore : j < i.val
            · exact hprev j hj hbefore
            · have : j = i.val := by omega
              subst j
              refine ⟨hnonneg, hsolvent, ?_⟩
              intro k hk hik heq
              exact hdup (hduplicate.mpr ⟨k, hk, by omega, heq.symm⟩)
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = pools.val.length := by
        have : ¬i.val < pools.val.length := by simpa [Slice.len] using hlt
        omega
      refine ⟨rfl, ?_, ?_⟩
      · intro j hj k hk hjk
        exact (hprev j hj (by omega)).2.2 k hk hjk
      · intro p hp
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
        exact ⟨(hprev j hj (by omega)).1, (hprev j hj (by omega)).2.1⟩
  · simp

def VectorWF (values : alloc.vec.Vec num.Q) (B : Nat) : Prop :=
  ∀ q ∈ values.val, QWF q ∧ qLimbs q ≤ B

def VectorValues (pools : List certificate.CertPoolBalance)
    (values : alloc.vec.Vec num.Q) (f : certificate.CertPoolBalance → ℚ) : Prop :=
  values.val.length = pools.length ∧
  ∀ j (hp : j < pools.length) (hv : j < values.val.length),
    absQ (values.val[j]'hv) = f (pools[j]'hp)

private theorem vector_wf_mono (values : alloc.vec.Vec num.Q) (B C : Nat)
    (h : VectorWF values B) (hle : B ≤ C) : VectorWF values C := by
  intro q hq
  exact ⟨(h q hq).1, le_trans (h q hq).2 hle⟩

private theorem vector_wf_set (values : alloc.vec.Vec num.Q) (index : Std.Usize)
    (value : num.Q) (B : Nat) (h : VectorWF values B)
    (hv : QWF value) (hb : qLimbs value ≤ B) : VectorWF (values.set index value) B := by
  intro q hq
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
  simp only [alloc.vec.Vec.set_val_eq, List.getElem_set]
  split
  · exact ⟨hv, hb⟩
  · exact h _ (List.getElem_mem (by simpa using hj))

private theorem pool_vec_index_mut_eq (v : alloc.vec.Vec num.Q) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice num.Q) v i =
      ok (v.val[i.val]'hi, v.set i) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  obtain ⟨⟨value, back⟩, hresult, hvalue, hback⟩ :=
    exists_ok_of_spec (alloc.vec.Vec.index_mut_usize_spec v i hi)
  rw [hresult, hvalue, hback]

private theorem vector_values_set (pools : List certificate.CertPoolBalance)
    (values : alloc.vec.Vec num.Q) (f g : certificate.CertPoolBalance → ℚ)
    (id : Std.U64) (index : Std.Usize) (value : num.Q)
    (hdis : PoolIdsDistinct pools) (hvalues : VectorValues pools values f)
    (hit : index.val < pools.length) (hmatch : (pools[index.val]'hit).pool_id = id)
    (hchanged : absQ value = g (pools[index.val]'hit))
    (hother : ∀ p ∈ pools, p.pool_id ≠ id → g p = f p) :
    VectorValues pools (values.set index value) g := by
  refine ⟨by simpa using hvalues.1, ?_⟩
  intro j hp hv
  simp only [alloc.vec.Vec.set_val_eq, List.getElem_set]
  split
  · rename_i heq
    subst j
    exact hchanged
  · rename_i hne
    have hdifferent : (pools[j]'hp).pool_id ≠ id := by
      intro heq
      exact hne (distinct_index_eq pools hdis index.val j hit hp (hmatch.trans heq.symm))
    rw [hother _ (List.getElem_mem hp) hdifferent]
    exact hvalues.2 j hp (by simpa using hv)

private theorem entries_valid_append (pools : List certificate.CertPoolBalance)
    (entries : List certificate.CertPoolEntry) (entry : certificate.CertPoolEntry)
    (h : EntriesValid pools entries)
    (he : 0 ≤ absQ entry.amount ∧ PoolResolved pools entry.pool_id) :
    EntriesValid pools (entries ++ [entry]) := by
  intro e hem
  rcases List.mem_append.mp hem with hprev | hnew
  · exact h e hprev
  · have : e = entry := by simpa using hnew
    subst e
    exact he

def EntriesError (pools : List certificate.CertPoolBalance)
    (entries : List certificate.CertPoolEntry) (reason : certificate.RejectReason) : Prop :=
  (reason = .NegativeQuantity ∧ ∃ e ∈ entries, absQ e.amount < 0) ∨
  (reason = .PoolMissing ∧ ∃ e ∈ entries, ¬PoolResolved pools e.pool_id)

theorem entries_error_invalid (pools : List certificate.CertPoolBalance)
    (entries : List certificate.CertPoolEntry) (reason : certificate.RejectReason)
    (h : EntriesError pools entries reason) : ¬EntriesValid pools entries := by
  intro hvalid
  rcases h with ⟨_, e, he, hnegative⟩ | ⟨_, e, he, hmissing⟩
  · exact (not_lt_of_ge (hvalid e he).1) hnegative
  · exact hmissing (hvalid e he).2

def AggregateResult (pools : List certificate.CertPoolBalance)
    (entries : List certificate.CertPoolEntry) (f : certificate.CertPoolBalance → ℚ)
    (B : Nat) (result : certificate.Check (alloc.vec.Vec num.Q)) : Prop :=
  match result with
  | .Ok values => EntriesValid pools entries ∧ VectorWF values B ∧ VectorValues pools values f
  | .Err reason => EntriesError pools entries reason

/-- Every additional reservation is added in its pool, including repeated pool IDs. -/
theorem accumulate_pool_reserves_spec (pools : Slice certificate.CertPoolBalance)
    (entries : Slice certificate.CertPoolEntry) (B : Nat)
    (hdis : PoolIdsDistinct pools.val) (hwf : EntriesWF entries.val B)
    (hpools : pools.val.length < Usize.max) (hentries : entries.val.length < Usize.max)
    (hcap : 2 * ((entries.val.length + 1) * (B + 1)) + 4 < Usize.max) :
    certificate.accumulate_pool_reserves pools entries ⦃ result =>
      AggregateResult pools.val entries.val (fun p => reserveFor p.pool_id entries.val)
        (entries.val.length * (B + 1)) result ⦄ := by
  unfold certificate.accumulate_pool_reserves
  apply WP.spec_bind (zero_vec_spec (Slice.len pools) (by simpa [Slice.len] using hpools))
  intro zeroes ⟨hzeroeslen, hzeroes⟩
  have hzl : zeroes.val.length = pools.val.length := by simpa [Slice.len] using hzeroeslen
  unfold certificate.accumulate_pool_reserves_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec num.Q × Std.Usize => entries.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec num.Q × Std.Usize =>
      s.2.val ≤ entries.val.length ∧ EntriesValid pools.val (entries.val.take s.2.val) ∧
      VectorWF s.1 (s.2.val * (B + 1)) ∧
      VectorValues pools.val s.1 (fun p => reserveFor p.pool_id (entries.val.take s.2.val)))
  · rintro ⟨values, i⟩ ⟨hile, hvalid, hvalueswf, hvalues⟩
    dsimp only at *
    unfold certificate.accumulate_pool_reserves_loop.body
    by_cases hlt : i < Slice.len entries
    · rw [ite_eq_left hlt]
      have hi : i.val < entries.val.length := by simpa [Slice.len] using hlt
      have he := hwf _ (List.getElem_mem hi)
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec entries i (by simpa [Slice.length] using hi))]
      simp only [ok_bind]
      apply WP.spec_bind (q_is_negative_spec _ he.1)
      intro negative hnegative
      by_cases hneg : negative = true
      · rw [ite_eq_left hneg, spec_ok]
        exact Or.inl ⟨rfl, _, List.getElem_mem hi, hnegative.mp hneg⟩
      · rw [ite_eq_right hneg]
        have hnonnegative : 0 ≤ absQ (entries.val[i.val]'hi).amount :=
          le_of_not_gt (fun h => hneg (hnegative.mpr h))
        apply WP.spec_bind (find_pool_index_spec pools _ hpools)
        intro found hfound
        cases found with
        | None =>
          rw [spec_ok]
          exact Or.inr ⟨rfl, _, List.getElem_mem hi, hfound⟩
        | Some index =>
          obtain ⟨hit, hmatch, _⟩ := hfound
          have hiv : index.val < values.val.length := by rw [hvalues.1]; exact hit
          have hprior := hvalueswf _ (List.getElem_mem hiv)
          dsimp only
          rw [alloc.vec.Vec.index_slice_index,
            eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec values index hiv)]
          simp only [ok_bind]
          have hib : i.val * (B + 1) ≤ entries.val.length * (B + 1) :=
            Nat.mul_le_mul_right _ hile
          apply WP.spec_bind (q_add_spec _ _ hprior.1 he.1 (by nlinarith))
          intro next ⟨hnext, hnextwf, hnextb⟩
          rw [pool_vec_index_mut_eq values index hiv]
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro i1 hi1
          have hi1v : i1.val = i.val + 1 := by simpa using hi1
          have hprefix : entries.val.take i1.val =
              entries.val.take i.val ++ [entries.val[i.val]'hi] := by
            rw [hi1v, List.take_succ_eq_append_getElem hi]
          have hresolved : PoolResolved pools.val (entries.val[i.val]'hi).pool_id :=
            ⟨_, List.getElem_mem hit, hmatch⟩
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
          · rw [hprefix]
            exact entries_valid_append _ _ _ hvalid ⟨hnonnegative, hresolved⟩
          · apply vector_wf_set values index next (i1.val * (B + 1))
            · exact vector_wf_mono _ _ _ hvalueswf (Nat.mul_le_mul_right _ (by omega))
            · exact hnextwf
            · rw [hi1v, Nat.add_mul, Nat.one_mul]
              omega
          · apply vector_values_set pools.val values
              (fun p => reserveFor p.pool_id (entries.val.take i.val))
              (fun p => reserveFor p.pool_id (entries.val.take i1.val))
              (entries.val[i.val]'hi).pool_id index next hdis hvalues hit hmatch
            · rw [hprefix, reserveFor_append, hmatch, ite_eq_left rfl, hnext,
                hvalues.2 index.val hit hiv]
              dsimp only
              rw [hmatch]
            · intro p _ hne
              rw [hprefix, reserveFor_append, ite_eq_right (Ne.symm hne), add_zero]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = entries.val.length := by
        have : ¬i.val < entries.val.length := by simpa [Slice.len] using hlt
        omega
      simp only [hend, List.take_length] at hvalid hvalueswf hvalues
      exact ⟨hvalid, hvalueswf, hvalues⟩
  · refine ⟨by simp, by simp [EntriesValid], ?_, ?_⟩
    · intro q hq
      exact ⟨(hzeroes q hq).2.1, by simpa using (hzeroes q hq).2.2.le⟩
    · refine ⟨hzl, ?_⟩
      intro j hp hv
      simpa [reserveFor] using (hzeroes _ (List.getElem_mem hv)).1

/-- Cancellation floors take their maximum; they are not additive reservations. -/
theorem max_post_cancel_by_pool_spec (pools : Slice certificate.CertPoolBalance)
    (entries : Slice certificate.CertPoolEntry) (B : Nat)
    (hdis : PoolIdsDistinct pools.val) (hwf : EntriesWF entries.val B)
    (hpools : pools.val.length < Usize.max) (hentries : entries.val.length < Usize.max)
    (hcap : 2 * B < Usize.max) :
    certificate.max_post_cancel_by_pool pools entries ⦃ result =>
      AggregateResult pools.val entries.val (fun p => floorFor p.pool_id entries.val) B result ⦄ := by
  unfold certificate.max_post_cancel_by_pool
  apply WP.spec_bind (zero_vec_spec (Slice.len pools) (by simpa [Slice.len] using hpools))
  intro zeroes ⟨hzeroeslen, hzeroes⟩
  have hzl : zeroes.val.length = pools.val.length := by simpa [Slice.len] using hzeroeslen
  unfold certificate.max_post_cancel_by_pool_loop
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec num.Q × Std.Usize => entries.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec num.Q × Std.Usize =>
      s.2.val ≤ entries.val.length ∧ EntriesValid pools.val (entries.val.take s.2.val) ∧
      VectorWF s.1 B ∧
      VectorValues pools.val s.1 (fun p => floorFor p.pool_id (entries.val.take s.2.val)))
  · rintro ⟨values, i⟩ ⟨hile, hvalid, hvalueswf, hvalues⟩
    dsimp only at *
    unfold certificate.max_post_cancel_by_pool_loop.body
    by_cases hlt : i < Slice.len entries
    · rw [ite_eq_left hlt]
      have hi : i.val < entries.val.length := by simpa [Slice.len] using hlt
      have he := hwf _ (List.getElem_mem hi)
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec entries i (by simpa [Slice.length] using hi))]
      simp only [ok_bind]
      apply WP.spec_bind (q_is_negative_spec _ he.1)
      intro negative hnegative
      by_cases hneg : negative = true
      · rw [ite_eq_left hneg, spec_ok]
        exact Or.inl ⟨rfl, _, List.getElem_mem hi, hnegative.mp hneg⟩
      · rw [ite_eq_right hneg]
        have hnonnegative : 0 ≤ absQ (entries.val[i.val]'hi).amount :=
          le_of_not_gt (fun h => hneg (hnegative.mpr h))
        apply WP.spec_bind (find_pool_index_spec pools _ hpools)
        intro found hfound
        cases found with
        | None =>
          rw [spec_ok]
          exact Or.inr ⟨rfl, _, List.getElem_mem hi, hfound⟩
        | Some index =>
          obtain ⟨hit, hmatch, _⟩ := hfound
          have hiv : index.val < values.val.length := by rw [hvalues.1]; exact hit
          have hprior := hvalueswf _ (List.getElem_mem hiv)
          dsimp only
          rw [alloc.vec.Vec.index_slice_index,
            eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec values index hiv)]
          simp only [ok_bind]
          apply WP.spec_bind (q_max_spec _ _ hprior.1 he.1 (by omega))
          intro next ⟨hnext, hnextwf, hnextb⟩
          rw [pool_vec_index_mut_eq values index hiv]
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro i1 hi1
          have hi1v : i1.val = i.val + 1 := by simpa using hi1
          have hprefix : entries.val.take i1.val =
              entries.val.take i.val ++ [entries.val[i.val]'hi] := by
            rw [hi1v, List.take_succ_eq_append_getElem hi]
          have hresolved : PoolResolved pools.val (entries.val[i.val]'hi).pool_id :=
            ⟨_, List.getElem_mem hit, hmatch⟩
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
          · rw [hprefix]
            exact entries_valid_append _ _ _ hvalid ⟨hnonnegative, hresolved⟩
          · apply vector_wf_set values index next B hvalueswf hnextwf
            exact le_trans hnextb (max_le hprior.2 he.2)
          · apply vector_values_set pools.val values
              (fun p => floorFor p.pool_id (entries.val.take i.val))
              (fun p => floorFor p.pool_id (entries.val.take i1.val))
              (entries.val[i.val]'hi).pool_id index next hdis hvalues hit hmatch
            · rw [hprefix, floorFor_append, hmatch, ite_eq_left rfl, hnext,
                hvalues.2 index.val hit hiv]
              dsimp only
              rw [hmatch]
            · intro p _ hne
              rw [hprefix, floorFor_append, ite_eq_right (Ne.symm hne)]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = entries.val.length := by
        have : ¬i.val < entries.val.length := by simpa [Slice.len] using hlt
        omega
      simp only [hend, List.take_length] at hvalid hvalueswf hvalues
      exact ⟨hvalid, hvalueswf, hvalues⟩
  · refine ⟨by simp, by simp [EntriesValid], ?_, ?_⟩
    · intro q hq
      exact ⟨(hzeroes q hq).2.1, by have := (hzeroes q hq).2.2; omega⟩
    · refine ⟨hzl, ?_⟩
      intro j hp hv
      simpa [floorFor] using (hzeroes _ (List.getElem_mem hv)).1

def indexedRequired (pools : List certificate.CertPoolBalance) (added floors : List num.Q)
    (ha : added.length = pools.length) (hf : floors.length = pools.length)
    (i : Fin pools.length) : ℚ :=
  max (absQ (pools[i.val]'i.isLt).existing_encumbrance)
    (absQ (floors[i.val]'(by omega))) + absQ (added[i.val]'(by omega))

def indexedHeadrooms (pools : List certificate.CertPoolBalance) (added floors : List num.Q)
    (ha : added.length = pools.length) (hf : floors.length = pools.length) : List ℚ :=
  List.ofFn (fun i : Fin pools.length =>
    absQ (pools[i.val]'i.isLt).cash - indexedRequired pools added floors ha hf i)

def CoupledVerdict (pools : List certificate.CertPoolBalance) (added floors : List num.Q)
    (ha : added.length = pools.length) (hf : floors.length = pools.length)
    (verdict : certificate.Verdict num.Q) : Prop :=
  match verdict with
  | .Established value => QWF value ∧
      absQ value = (indexedHeadrooms pools added floors ha hf).sum ∧
      ∀ i : Fin pools.length,
        indexedRequired pools added floors ha hf i ≤ absQ (pools[i.val]'i.isLt).cash
  | .Refuted kind loc violation => kind = .PoolShortfall ∧ QWF violation ∧
      ∃ i : Fin pools.length, loc = .Pool (pools[i.val]'i.isLt).pool_id ∧
        absQ (pools[i.val]'i.isLt).cash < indexedRequired pools added floors ha hf i ∧
        absQ violation = indexedRequired pools added floors ha hf i - absQ (pools[i.val]'i.isLt).cash ∧
        ∀ j : Fin pools.length, j.val < i.val →
          indexedRequired pools added floors ha hf j ≤ absQ (pools[j.val]'j.isLt).cash
  | .Rejected _ => False

/-- The final scan compares each shared pool requirement and returns its first shortfall. -/
theorem check_coupled_pool_headroom_spec (pools : Slice certificate.CertPoolBalance)
    (added floors : Slice num.Q) (B : Nat)
    (ha : added.val.length = pools.val.length) (hf : floors.val.length = pools.val.length)
    (hpwf : PoolsWF pools.val B) (hawf : LinearKernel.SliceWF added B)
    (hfwf : LinearKernel.SliceWF floors B) (hlen : pools.val.length < Usize.max)
    (hcap : 2 * ((pools.val.length + 1) * (3 * B + 3)) + 4 < Usize.max) :
    certificate.check_coupled_pool_headroom pools added floors ⦃ verdict =>
      CoupledVerdict pools.val added.val floors.val ha hf verdict ⦄ := by
  unfold certificate.check_coupled_pool_headroom
  apply WP.spec_bind q_zero_spec
  intro zero ⟨hzero, hzerowf, hzerob⟩
  unfold certificate.check_coupled_pool_headroom_loop
  apply loop.spec_decr_nat
    (measure := fun s : num.Q × Std.Usize => pools.val.length - s.2.val)
    (inv := fun s : num.Q × Std.Usize =>
      s.2.val ≤ pools.val.length ∧ QWF s.1 ∧ qLimbs s.1 ≤ s.2.val * (3 * B + 3) ∧
      absQ s.1 = ((indexedHeadrooms pools.val added.val floors.val ha hf).take s.2.val).sum ∧
      ∀ j : Fin pools.val.length, j.val < s.2.val →
        indexedRequired pools.val added.val floors.val ha hf j ≤ absQ (pools.val[j.val]'j.isLt).cash)
  · rintro ⟨total, i⟩ ⟨hile, htwf, htb, htvalue, hprev⟩
    dsimp only at *
    unfold certificate.check_coupled_pool_headroom_loop.body
    by_cases hlt : i < Slice.len pools
    · rw [ite_eq_left hlt]
      have hi : i.val < pools.val.length := by simpa [Slice.len] using hlt
      have hia : i.val < added.val.length := by omega
      have hif : i.val < floors.val.length := by omega
      have hp := hpwf _ (List.getElem_mem hi)
      have hadded := hawf _ (List.getElem_mem hia)
      have hfloor := hfwf _ (List.getElem_mem hif)
      have hib : i.val * (3 * B + 3) ≤ pools.val.length * (3 * B + 3) :=
        Nat.mul_le_mul_right _ hile
      have hbase : 3 * B + 3 ≤ (pools.val.length + 1) * (3 * B + 3) := by nlinarith
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec pools i (by simpa [Slice.length] using hi)),
        eq_ok_of_spec_eq (Slice.index_usize_spec floors i (by simpa [Slice.length] using hif))]
      simp only [ok_bind]
      apply WP.spec_bind (q_max_spec _ _ hp.2.2.1 hfloor.1 (by omega))
      intro base ⟨hbasevalue, hbasewf, hbaseb⟩
      have hbb : qLimbs base ≤ B := le_trans hbaseb (max_le hp.2.2.2 hfloor.2)
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec added i (by simpa [Slice.length] using hia))]
      simp only [ok_bind]
      apply WP.spec_bind (q_add_spec _ _ hbasewf hadded.1 (by omega))
      intro need ⟨hneed, hneedwf, hneedb⟩
      have hneedvalue : absQ need = indexedRequired pools.val added.val floors.val ha hf ⟨i.val, hi⟩ := by
        simpa only [indexedRequired, hbasevalue] using hneed
      apply WP.spec_bind (LinearKernel.gt_q_spec _ _ hneedwf hp.1 (by omega))
      intro short hshort
      by_cases hbad : short = true
      · rw [ite_eq_left hbad]
        simp only [certificate.pool_loc, ok_bind]
        apply WP.spec_bind (q_sub_spec _ _ hneedwf hp.1 (by omega))
        intro violation ⟨hv, hvwf, _⟩
        rw [spec_ok]
        exact ⟨rfl, hvwf, ⟨i.val, hi⟩, rfl,
          by simpa [hneedvalue] using hshort.mp hbad,
          by simpa [hneedvalue] using hv, hprev⟩
      · rw [ite_eq_right hbad]
        have hfunded : indexedRequired pools.val added.val floors.val ha hf ⟨i.val, hi⟩ ≤
            absQ (pools.val[i.val]'hi).cash := by
          rw [← hneedvalue]
          exact le_of_not_gt (fun h => hbad (hshort.mpr h))
        apply WP.spec_bind (q_sub_spec _ _ hp.1 hneedwf (by omega))
        intro headroom ⟨hheadroom, hheadroomwf, hheadroomb⟩
        apply WP.spec_bind (q_add_spec _ _ htwf hheadroomwf (by nlinarith))
        intro next ⟨hnext, hnextwf, hnextb⟩
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro i1 hi1
        have hi1v : i1.val = i.val + 1 := by simpa using hi1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, hnextwf, ?_, ?_, ?_⟩, by omega⟩
        · rw [hi1v, Nat.add_mul, Nat.one_mul]
          omega
        · rw [hi1v, List.take_succ_eq_append_getElem (by simpa [indexedHeadrooms] using hi)]
          simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]
          rw [hnext, htvalue, hheadroom, hneedvalue]
          simp only [indexedHeadrooms, List.getElem_ofFn]
        · intro j hj
          by_cases hbefore : j.val < i.val
          · exact hprev j hbefore
          · have hjvalue : j.val = i.val := by omega
            have hji : j = ⟨i.val, hi⟩ := Fin.ext hjvalue
            simpa [hji] using hfunded
    · rw [ite_eq_right hlt, spec_ok]
      have hend : i.val = pools.val.length := by
        have : ¬i.val < pools.val.length := by simpa [Slice.len] using hlt
        omega
      refine ⟨htwf, ?_, fun j => hprev j (by have := j.isLt; omega)⟩
      rw [hend, List.take_of_length_le (by simp [indexedHeadrooms])] at htvalue
      exact htvalue
  · refine ⟨by simp, hzerowf, by simp [hzerob], ?_, ?_⟩
    · simpa using hzero
    · intro j hj
      exact False.elim (by simp at hj)

theorem admissible_base (pools : List certificate.CertPoolBalance)
    (additional floors : List certificate.CertPoolEntry)
    (h : FundingAdmissible pools additional floors) : BaseAdmissible pools := by
  refine ⟨h.1, ?_⟩
  intro p hp
  refine ⟨h.2.1 p hp, ?_⟩
  have hr := reserveFor_nonnegative pools additional h.2.2.1 p.pool_id
  have hm := le_max_left (absQ p.existing_encumbrance) (floorFor p.pool_id floors)
  have hf := h.2.2.2.2 p hp
  unfold required at hf
  linarith

private theorem indexed_required_eq (pools : List certificate.CertPoolBalance)
    (added floorValues : alloc.vec.Vec num.Q) (additional floors : List certificate.CertPoolEntry)
    (hadded : VectorValues pools added (fun p => reserveFor p.pool_id additional))
    (hfloor : VectorValues pools floorValues (fun p => floorFor p.pool_id floors))
    (ha : added.val.length = pools.length) (hf : floorValues.val.length = pools.length)
    (i : Fin pools.length) :
    indexedRequired pools added.val floorValues.val ha hf i = required (pools[i.val]'i.isLt) additional floors := by
  unfold indexedRequired required
  rw [hfloor.2 i.val i.isLt (by omega), hadded.2 i.val i.isLt (by omega)]

private theorem indexed_headrooms_eq (pools : List certificate.CertPoolBalance)
    (added floorValues : alloc.vec.Vec num.Q) (additional floors : List certificate.CertPoolEntry)
    (hadded : VectorValues pools added (fun p => reserveFor p.pool_id additional))
    (hfloor : VectorValues pools floorValues (fun p => floorFor p.pool_id floors))
    (ha : added.val.length = pools.length) (hf : floorValues.val.length = pools.length) :
    indexedHeadrooms pools added.val floorValues.val ha hf =
      pools.map (fun p => absQ p.cash - required p additional floors) := by
  apply List.ext_getElem (by simp [indexedHeadrooms])
  intro i hi hj
  simp only [indexedHeadrooms, List.getElem_ofFn, List.getElem_map]
  rw [indexed_required_eq pools added floorValues additional floors hadded hfloor]

def InitialShortfall (pools : List certificate.CertPoolBalance)
    (loc : certificate.WitnessLoc) (violation : num.Q) : Prop :=
  ∃ p ∈ pools, loc = .Pool p.pool_id ∧ 0 ≤ absQ p.existing_encumbrance ∧
    absQ p.cash < absQ p.existing_encumbrance ∧
    absQ violation = absQ p.existing_encumbrance - absQ p.cash

def JointShortfall (pools : List certificate.CertPoolBalance)
    (additional floors : List certificate.CertPoolEntry)
    (loc : certificate.WitnessLoc) (violation : num.Q) : Prop :=
  BaseAdmissible pools ∧ EntriesValid pools additional ∧ EntriesValid pools floors ∧
  ∃ i : Fin pools.length, loc = .Pool (pools[i.val]'i.isLt).pool_id ∧
    absQ (pools[i.val]'i.isLt).cash < required (pools[i.val]'i.isLt) additional floors ∧
    absQ violation = required (pools[i.val]'i.isLt) additional floors - absQ (pools[i.val]'i.isLt).cash ∧
    ∀ j : Fin pools.length, j.val < i.val →
      required (pools[j.val]'j.isLt) additional floors ≤ absQ (pools[j.val]'j.isLt).cash

def FundingVerdict (pools : List certificate.CertPoolBalance)
    (additional floors : List certificate.CertPoolEntry)
    (verdict : certificate.Verdict num.Q) : Prop :=
  match verdict with
  | .Established value => FundingAdmissible pools additional floors ∧ QWF value ∧
      absQ value = totalHeadroom pools additional floors ∧ 0 ≤ absQ value
  | .Refuted kind loc violation => kind = .PoolShortfall ∧ QWF violation ∧ 0 < absQ violation ∧
      (InitialShortfall pools loc violation ∨ JointShortfall pools additional floors loc violation)
  | .Rejected reason =>
      (reason = .NegativeQuantity ∧ ∃ p ∈ pools, absQ p.existing_encumbrance < 0) ∨
      (reason = .DuplicatePool ∧ ¬PoolIdsDistinct pools) ∨
      EntriesError pools additional reason ∨ EntriesError pools floors reason

/-- Representation and machine-resource conditions, with no funding assumption. -/
structure FundingResources (pools : Slice certificate.CertPoolBalance)
    (additional floors : Slice certificate.CertPoolEntry) (B : Nat) : Prop where
  pools_wf : PoolsWF pools.val B
  additional_wf : EntriesWF additional.val B
  floors_wf : EntriesWF floors.val B
  pools_length : pools.val.length < Usize.max
  additional_length : additional.val.length < Usize.max
  floors_length : floors.val.length < Usize.max
  base_capacity : 4 * B + 4 < Usize.max
  reserve_capacity : 2 * ((additional.val.length + 1) * (B + 1)) + 4 < Usize.max
  headroom_capacity :
    2 * ((pools.val.length + 1) * (3 * (additional.val.length * (B + 1) + B + 1) + 3)) + 4 < Usize.max

/-- Actual top-level kernel refinement, including both kinds of early shortfall. -/
theorem check_pool_funding_spec (pools : Slice certificate.CertPoolBalance)
    (additional floors : Slice certificate.CertPoolEntry) (B : Nat)
    (hresources : FundingResources pools additional floors B) :
    certificate.check_pool_funding pools additional floors ⦃ verdict =>
      FundingVerdict pools.val additional.val floors.val verdict ⦄ := by
  unfold certificate.check_pool_funding
  apply WP.spec_bind (check_pools_unique_and_solvent_spec pools B hresources.pools_wf
    hresources.pools_length hresources.base_capacity)
  intro base hbase
  cases base with
  | Rejected reason =>
    rw [spec_ok]
    rcases hbase with hnegative | hduplicate
    · exact Or.inl hnegative
    · exact Or.inr (Or.inl hduplicate)
  | Refuted kind loc violation =>
    rw [spec_ok]
    obtain ⟨hkind, hvwf, hshort⟩ := hbase
    refine ⟨hkind, hvwf, ?_, Or.inl hshort⟩
    obtain ⟨p, _, _, _, hbad, hv⟩ := hshort
    rw [hv]
    linarith
  | Established checked =>
    obtain ⟨_, hbase⟩ := hbase
    dsimp only
    apply WP.spec_bind (accumulate_pool_reserves_spec pools additional B hbase.1
      hresources.additional_wf hresources.pools_length hresources.additional_length hresources.reserve_capacity)
    intro addResult haddResult
    cases addResult with
    | Err reason =>
      rw [spec_ok]
      exact Or.inr (Or.inr (Or.inl haddResult))
    | Ok added =>
      obtain ⟨haddvalid, haddwf, haddvalues⟩ := haddResult
      dsimp only
      apply WP.spec_bind (max_post_cancel_by_pool_spec pools floors B hbase.1 hresources.floors_wf
        hresources.pools_length hresources.floors_length (by have := hresources.base_capacity; omega))
      intro floorResult hfloorResult
      cases floorResult with
      | Err reason =>
        rw [spec_ok]
        exact Or.inr (Or.inr (Or.inr hfloorResult))
      | Ok floorValues =>
        obtain ⟨hfloorvalid, hfloorwf, hfloorvalues⟩ := hfloorResult
        let C := additional.val.length * (B + 1) + B + 1
        have hbc : B ≤ C := by dsimp [C]; omega
        have hac : additional.val.length * (B + 1) ≤ C := by dsimp [C]; omega
        have hpc : PoolsWF pools.val C := by
          intro p hp
          obtain ⟨hcw, hcb, hew, heb⟩ := hresources.pools_wf p hp
          exact ⟨hcw, le_trans hcb hbc, hew, le_trans heb hbc⟩
        have haw : LinearKernel.SliceWF (alloc.vec.Vec.deref added) C := by
          intro q hq
          have hqv : q ∈ added.val := by simpa [alloc.vec.Vec.deref] using hq
          exact ⟨(haddwf q hqv).1, le_trans (haddwf q hqv).2 hac⟩
        have hfw : LinearKernel.SliceWF (alloc.vec.Vec.deref floorValues) C := by
          intro q hq
          have hqv : q ∈ floorValues.val := by simpa [alloc.vec.Vec.deref] using hq
          exact ⟨(hfloorwf q hqv).1, le_trans (hfloorwf q hqv).2 hbc⟩
        have ha : (alloc.vec.Vec.deref added).val.length = pools.val.length := by
          simpa [alloc.vec.Vec.deref] using haddvalues.1
        have hf : (alloc.vec.Vec.deref floorValues).val.length = pools.val.length := by
          simpa [alloc.vec.Vec.deref] using hfloorvalues.1
        dsimp only
        refine spec_mono (check_coupled_pool_headroom_spec pools (alloc.vec.Vec.deref added)
          (alloc.vec.Vec.deref floorValues) C ha hf hpc haw hfw hresources.pools_length
          hresources.headroom_capacity) ?_
        intro verdict hcoupled
        simp only [alloc.vec.Vec.deref, Slice.from_val] at hcoupled
        have hrequired := indexed_required_eq pools.val added floorValues additional.val floors.val
          haddvalues hfloorvalues haddvalues.1 hfloorvalues.1
        have hheadrooms := indexed_headrooms_eq pools.val added floorValues additional.val floors.val
          haddvalues hfloorvalues haddvalues.1 hfloorvalues.1
        cases verdict with
        | Rejected reason => exact False.elim hcoupled
        | Refuted kind loc violation =>
          obtain ⟨hkind, hvwf, i, hloc, hbad, hv, hprior⟩ := hcoupled
          rw [hrequired i] at hbad hv
          refine ⟨hkind, hvwf, by rw [hv]; linarith, Or.inr ?_⟩
          refine ⟨hbase, haddvalid, hfloorvalid, i, hloc, hbad, hv, ?_⟩
          intro j hj
          simpa only [hrequired j] using hprior j hj
        | Established value =>
          obtain ⟨hvwf, hvalue, hfunded⟩ := hcoupled
          have hfundedall : ∀ p ∈ pools.val, required p additional.val floors.val ≤ absQ p.cash := by
            intro p hp
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
            simpa only [hrequired ⟨j, hj⟩] using hfunded ⟨j, hj⟩
          have htotal : absQ value = totalHeadroom pools.val additional.val floors.val := by
            rw [hheadrooms] at hvalue
            exact hvalue
          refine ⟨⟨hbase.1, fun p hp => (hbase.2 p hp).1, haddvalid, hfloorvalid, hfundedall⟩,
            hvwf, htotal, ?_⟩
          rw [htotal]
          apply List.sum_nonneg
          intro q hq
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
          exact sub_nonneg.mpr (hfundedall p hp)

private theorem rejected_invalid (pools : List certificate.CertPoolBalance)
    (additional floors : List certificate.CertPoolEntry) (reason : certificate.RejectReason)
    (h : FundingVerdict pools additional floors (.Rejected reason)) :
    ¬FundingAdmissible pools additional floors := by
  intro hvalid
  rcases h with ⟨_, p, hp, hnegative⟩ | ⟨_, hduplicate⟩ | hadditional | hfloors
  · exact (not_lt_of_ge (hvalid.2.1 p hp)) hnegative
  · exact hduplicate hvalid.1
  · exact entries_error_invalid pools additional reason hadditional hvalid.2.2.1
  · exact entries_error_invalid pools floors reason hfloors hvalid.2.2.2.1

private theorem refuted_invalid (pools : List certificate.CertPoolBalance)
    (additional floors : List certificate.CertPoolEntry)
    (kind : certificate.WitnessKind) (loc : certificate.WitnessLoc) (violation : num.Q)
    (h : FundingVerdict pools additional floors (.Refuted kind loc violation)) :
    ¬FundingAdmissible pools additional floors := by
  intro hvalid
  rcases h.2.2.2 with hinitial | hjoint
  · obtain ⟨p, hp, _, _, hbad, _⟩ := hinitial
    have hbase := admissible_base pools additional floors hvalid
    exact (not_lt_of_ge (hbase.2 p hp).2) hbad
  · obtain ⟨_, _, _, i, _, hbad, _, _⟩ := hjoint
    exact (not_lt_of_ge (hvalid.2.2.2.2 _ (List.getElem_mem i.isLt))) hbad

theorem funding_verdict_iff (pools : List certificate.CertPoolBalance)
    (additional floors : List certificate.CertPoolEntry) (verdict : certificate.Verdict num.Q)
    (h : FundingVerdict pools additional floors verdict) :
    (∃ value, verdict = .Established value) ↔ FundingAdmissible pools additional floors := by
  cases verdict with
  | Established value => exact ⟨fun _ => h.1, fun _ => ⟨value, rfl⟩⟩
  | Rejected reason =>
    have hn := rejected_invalid pools additional floors reason h
    simp [hn]
  | Refuted kind loc violation =>
    have hn := refuted_invalid pools additional floors kind loc violation h
    simp [hn]

/-- The kernel accepts exactly the joint native-pool funding condition. -/
theorem check_pool_funding_iff (pools : Slice certificate.CertPoolBalance)
    (additional floors : Slice certificate.CertPoolEntry) (B : Nat)
    (hresources : FundingResources pools additional floors B) :
    certificate.check_pool_funding pools additional floors ⦃ verdict =>
      (∃ value, verdict = .Established value) ↔ FundingAdmissible pools.val additional.val floors.val ⦄ := by
  exact spec_mono (check_pool_funding_spec pools additional floors B hresources)
    (fun verdict h => funding_verdict_iff pools.val additional.val floors.val verdict h)

/-- A valid joint allocation returns exactly the sum of remaining native coordinates. -/
theorem check_pool_funding_positive (pools : Slice certificate.CertPoolBalance)
    (additional floors : Slice certificate.CertPoolEntry) (B : Nat)
    (hresources : FundingResources pools additional floors B)
    (hvalid : FundingAdmissible pools.val additional.val floors.val) :
    certificate.check_pool_funding pools additional floors ⦃ verdict =>
      ∃ value, verdict = .Established value ∧ QWF value ∧
        absQ value = totalHeadroom pools.val additional.val floors.val ∧ 0 ≤ absQ value ⦄ := by
  refine spec_mono (check_pool_funding_spec pools additional floors B hresources) ?_
  intro verdict h
  obtain ⟨value, rfl⟩ := (funding_verdict_iff _ _ _ verdict h).mpr hvalid
  exact ⟨value, rfl, h.2⟩

/-- Solvent pools and well-formed entries still refute when their joint request is too large. -/
theorem check_pool_funding_refuted (pools : Slice certificate.CertPoolBalance)
    (additional floors : Slice certificate.CertPoolEntry) (B : Nat)
    (hresources : FundingResources pools additional floors B)
    (hbase : BaseAdmissible pools.val) (hadditional : EntriesValid pools.val additional.val)
    (hfloors : EntriesValid pools.val floors.val)
    (hshort : ∃ p ∈ pools.val, absQ p.cash < required p additional.val floors.val) :
    certificate.check_pool_funding pools additional floors ⦃ verdict =>
      ∃ loc violation, verdict = .Refuted .PoolShortfall loc violation ∧ QWF violation ∧
        0 < absQ violation ∧ JointShortfall pools.val additional.val floors.val loc violation ⦄ := by
  refine spec_mono (check_pool_funding_spec pools additional floors B hresources) ?_
  intro verdict h
  cases verdict with
  | Established value =>
    obtain ⟨p, hp, hbad⟩ := hshort
    exact False.elim ((not_lt_of_ge (h.1.2.2.2.2 p hp)) hbad)
  | Rejected reason =>
    rcases h with ⟨_, p, hp, hnegative⟩ | ⟨_, hduplicate⟩ | hadditionalError | hfloorsError
    · exact False.elim ((not_lt_of_ge (hbase.2 p hp).1) hnegative)
    · exact False.elim (hduplicate hbase.1)
    · exact False.elim (entries_error_invalid _ _ _ hadditionalError hadditional)
    · exact False.elim (entries_error_invalid _ _ _ hfloorsError hfloors)
  | Refuted kind loc violation =>
    obtain ⟨rfl, hvwf, hvpositive, hshortfall⟩ := h
    rcases hshortfall with hinitial | hjoint
    · obtain ⟨p, hp, _, _, hbad, _⟩ := hinitial
      exact False.elim ((not_lt_of_ge (hbase.2 p hp).2) hbad)
    · exact ⟨loc, violation, rfl, hvwf, hvpositive, hjoint⟩

theorem certificate_le_q_spec (a b : num.Q) (ha : QWF a) (hb : QWF b)
    (hcap : qLimbs a + qLimbs b < Usize.max) :
    certificate.le_q a b ⦃ le => le = true ↔ absQ a ≤ absQ b ⦄ := by
  unfold certificate.le_q
  apply WP.spec_bind (q_compare_spec a b ha hb hcap)
  intro comparison hcomparison
  cases comparison <;> simp only [cmpRel] at hcomparison <;>
    simp only [spec_ok, true_iff, Bool.false_eq_true, false_iff]
  · exact le_of_lt hcomparison
  · exact le_of_eq hcomparison
  · exact not_le_of_gt hcomparison

def CancelAdmissible (cash existing post : ℚ) : Prop :=
  0 ≤ existing ∧ 0 ≤ post ∧ (post ≤ existing ∨ post ≤ cash)

def CancelVerdict (cash existing post : ℚ) (verdict : certificate.Verdict num.Q) : Prop :=
  match verdict with
  | .Established value => QWF value ∧ absQ value = max 0 (cash - post) ∧
      CancelAdmissible cash existing post
  | .Refuted _ _ _ => False
  | .Rejected reason =>
      (reason = .NegativeQuantity ∧ (existing < 0 ∨ post < 0)) ∨
      (reason = .CancelIncreasesExposure ∧ 0 ≤ existing ∧ 0 ≤ post ∧ existing < post ∧ cash < post)

/-- Cancellation relief is a separate admission law, including an already insolvent pool. -/
theorem check_cancel_relief_spec (cash existing post : num.Q) (B : Nat)
    (hcwf : QWF cash) (hewf : QWF existing) (hpwf : QWF post)
    (hcb : qLimbs cash ≤ B) (heb : qLimbs existing ≤ B) (hpb : qLimbs post ≤ B)
    (hcap : 4 * B + 4 < Usize.max) :
    certificate.check_cancel_relief cash existing post ⦃ verdict =>
      CancelVerdict (absQ cash) (absQ existing) (absQ post) verdict ⦄ := by
  unfold certificate.check_cancel_relief
  apply WP.spec_bind (q_is_negative_spec existing hewf)
  intro existingNegative hexistingNegative
  by_cases hnegative : existingNegative = true
  · rw [ite_eq_left hnegative, spec_ok]
    exact Or.inl ⟨rfl, Or.inl (hexistingNegative.mp hnegative)⟩
  · rw [ite_eq_right hnegative]
    have hexisting : 0 ≤ absQ existing := le_of_not_gt (fun h => hnegative (hexistingNegative.mpr h))
    apply WP.spec_bind (q_is_negative_spec post hpwf)
    intro postNegative hpostNegative
    by_cases hpnegative : postNegative = true
    · rw [ite_eq_left hpnegative, spec_ok]
      exact Or.inl ⟨rfl, Or.inr (hpostNegative.mp hpnegative)⟩
    · rw [ite_eq_right hpnegative]
      have hpost : 0 ≤ absQ post := le_of_not_gt (fun h => hpnegative (hpostNegative.mpr h))
      apply WP.spec_bind (certificate_le_q_spec post existing hpwf hewf (by omega))
      intro reducing hreducing
      by_cases hreduce : reducing = true
      · rw [ite_eq_left hreduce]
        apply WP.spec_bind (q_sub_spec cash post hcwf hpwf (by omega))
        intro difference ⟨hdifference, hdifferencewf, hdifferenceb⟩
        apply WP.spec_bind q_zero_spec
        intro zero ⟨hzero, hzerowf, hzerob⟩
        apply WP.spec_bind (q_max_spec zero difference hzerowf hdifferencewf (by omega))
        intro value ⟨hvalue, hvwf, _⟩
        rw [spec_ok]
        exact ⟨hvwf, by simpa [hzero, hdifference] using hvalue,
          hexisting, hpost, Or.inl (hreducing.mp hreduce)⟩
      · rw [ite_eq_right hreduce]
        have hincreased : absQ existing < absQ post :=
          lt_of_not_ge (fun h => hreduce (hreducing.mpr h))
        apply WP.spec_bind (certificate_le_q_spec post cash hpwf hcwf (by omega))
        intro funded hfunded
        by_cases hfund : funded = true
        · rw [ite_eq_left hfund]
          have hcash := hfunded.mp hfund
          apply WP.spec_bind (q_sub_spec cash post hcwf hpwf (by omega))
          intro value ⟨hvalue, hvwf, _⟩
          rw [spec_ok]
          exact ⟨hvwf, by rw [hvalue, max_eq_right (sub_nonneg.mpr hcash)],
            hexisting, hpost, Or.inr hcash⟩
        · rw [ite_eq_right hfund, spec_ok]
          exact Or.inr ⟨rfl, hexisting, hpost, hincreased, lt_of_not_ge (fun h => hfund (hfunded.mpr h))⟩

/-- Zero cash cannot prevent a nonnegative, non-increasing cancellation. -/
theorem check_cancel_relief_zero_cash (cash existing post : num.Q) (B : Nat)
    (hcwf : QWF cash) (hewf : QWF existing) (hpwf : QWF post)
    (hcb : qLimbs cash ≤ B) (heb : qLimbs existing ≤ B) (hpb : qLimbs post ≤ B)
    (hcap : 4 * B + 4 < Usize.max) (hzero : absQ cash = 0)
    (hpost : 0 ≤ absQ post) (hreduce : absQ post ≤ absQ existing) :
    certificate.check_cancel_relief cash existing post ⦃ verdict =>
      ∃ value, verdict = .Established value ∧ QWF value ∧ absQ value = 0 ⦄ := by
  refine spec_mono (check_cancel_relief_spec cash existing post B hcwf hewf hpwf hcb heb hpb hcap) ?_
  intro verdict h
  cases verdict with
  | Established value =>
    refine ⟨value, rfl, h.1, ?_⟩
    rw [h.2.1, hzero]
    exact max_eq_left (by linarith)
  | Refuted kind loc violation => exact False.elim h
  | Rejected reason =>
    rcases h with ⟨_, he | hp⟩ | ⟨_, _, _, hi, _⟩ <;> exact False.elim (by linarith)

end SemArb.Realization.PoolFunding
