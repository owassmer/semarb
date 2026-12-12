import Std

/-! Closed-open history covers, using issuer-ordered boundary ranks, not
receipt sequence. Results apply to each independently required posting class.
The authoritative source of the requirements and version bindings is a premise. -/
set_option autoImplicit false
namespace SemArb.World.HistoryPartition

def frontier (start : Nat) (stop : Nat → Nat) : Nat → Nat
  | 0 => start
  | n+1 => max (frontier start stop n) (stop n)

theorem covered (start : Nat) (left stop : Nat → Nat) (n t : Nat)
    (joins : ∀ i, i < n → left i ≤ frontier start stop i)
    (lo : start ≤ t) (hi : t < frontier start stop n) :
    ∃ i, i < n ∧ left i ≤ t ∧ t < stop i := by
  induction n with
  | zero => simp [frontier] at hi; omega
  | succ n ih =>
    rw [frontier] at hi
    by_cases h : t < frontier start stop n
    · obtain ⟨i,hi',a,b⟩ := ih (fun i h => joins i (by omega)) h
      exact ⟨i,by omega,a,b⟩
    · have := joins n (by omega)
      exact ⟨n,by omega,by omega,by omega⟩

/-- Adjacent comparisons suffice for the two neighbors of a reported slice
     to certify there are no additional postings at either boundary. -/
theorem ordered (date : Nat → Nat) (n : Nat)
    (adj : ∀ i, i < n → 0 < i → date (i-1) ≤ date i)
    {i j : Nat} (ij : i ≤ j) (hj : j < n) : date i ≤ date j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i; exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · simp [he]
    · exact Nat.le_trans (ih (by omega) (by omega)) (adj _ hj (by omega))

theorem complete (date : Nat → Nat) (n left stop first count : Nat)
    (adj : ∀ i, i < n → 0 < i → date (i-1) ≤ date i)
    (hf : first ≤ n) (prior : 0 < first → date (first-1) < left)
    (next : first + count < n → stop ≤ date (first+count))
    (i : Nat) (hi : i < n) (lo : left ≤ date i) (hu : date i < stop) :
    ∃ j, j < count ∧ first + j = i := by
  have low : first ≤ i := by
    apply Classical.byContradiction
    intro h
    have := ordered date n adj (show i ≤ first-1 by omega) (by omega)
    have := prior (by omega)
    omega
  have high : i < first+count := by
    apply Classical.byContradiction
    intro h
    have := ordered date n adj (show first+count ≤ i by omega) hi
    have := next (by omega)
    omega
  exact ⟨i-first,by omega,by omega⟩

end SemArb.World.HistoryPartition
