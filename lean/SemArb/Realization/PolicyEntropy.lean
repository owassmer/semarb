import SemArb.Realization.PolicyChoice

/-! A rational policy is sampled on a common integer grid. Rejection before reduction is
essential: each residue has exactly the same number of accepted byte-block preimages.
Independence and uniformity of the operating-system bytes are physical source premises. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace SemArb.Realization.PolicyEntropy

open scoped BigOperators

theorem residue_preimages (quotient modulus residue : Nat) (hd : 0 < modulus)
    (hr : residue < modulus) :
    ((Finset.range (quotient * modulus)).filter (fun n => n % modulus = residue)).card =
      quotient := by
  have h := Finset.card_bij
    (s := Finset.range quotient)
    (t := (Finset.range (quotient * modulus)).filter (fun n => n % modulus = residue))
    (fun n _ => n * modulus + residue)
    (by
      intro n hn
      have hn' : n < quotient := Finset.mem_range.mp hn
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_range.mpr
        nlinarith
      · simp [Nat.add_mod, Nat.mod_eq_of_lt hr])
    (by
      intro n hn m hm heq
      nlinarith)
    (by
      intro n hn
      obtain ⟨hnlt, hnmod⟩ := Finset.mem_filter.mp hn
      have hnlt' : n < quotient * modulus := Finset.mem_range.mp hnlt
      refine ⟨n / modulus, ?_, ?_⟩
      · exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr hnlt')
      · have heq := Nat.div_add_mod n modulus
        rw [hnmod] at heq
        nlinarith)
  simpa using h.symm

theorem accepted_residue_preimages (byteRange modulus residue : Nat)
    (hd : 0 < modulus) (hr : residue < modulus) :
    ((Finset.range (byteRange / modulus * modulus)).filter
      (fun n => n % modulus = residue)).card = byteRange / modulus :=
  residue_preimages (byteRange / modulus) modulus residue hd hr

theorem acceptance_range (byteRange modulus : Nat) (hd : 0 < modulus)
    (hfits : modulus ≤ byteRange) :
    0 < byteRange / modulus * modulus ∧
    byteRange / modulus * modulus ≤ byteRange ∧
    byteRange < 2 * (byteRange / modulus * modulus) := by
  have hq : 0 < byteRange / modulus := Nat.div_pos hfits hd
  have hrem : byteRange % modulus < modulus := Nat.mod_lt _ hd
  have heq := Nat.div_add_mod byteRange modulus
  constructor
  · exact Nat.mul_pos hq hd
  constructor
  · exact Nat.div_mul_le_self byteRange modulus
  · nlinarith

theorem uniform_accepted_residue (byteRange modulus residue : Nat)
    (hd : 0 < modulus) (hfits : modulus ≤ byteRange) (hr : residue < modulus) :
    (((Finset.range (byteRange / modulus * modulus)).filter
      (fun n => n % modulus = residue)).card : ℚ) /
      (byteRange / modulus * modulus : Nat) = 1 / (modulus : ℚ) := by
  rw [accepted_residue_preimages byteRange modulus residue hd hr]
  have hq : ((byteRange / modulus : Nat) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.div_pos hfits hd)
  have hm : (modulus : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  push_cast
  field_simp

theorem interval_preimages (quotient modulus lower upper : Nat) (hd : 0 < modulus)
    (hu : upper ≤ modulus) :
    ((Finset.range (quotient * modulus)).filter
      (fun n => lower ≤ n % modulus ∧ n % modulus < upper)).card =
      quotient * (upper - lower) := by
  have h := Finset.card_bij
    (s := (Finset.range quotient) ×ˢ (Finset.Ico lower upper))
    (t := (Finset.range (quotient * modulus)).filter
      (fun n => lower ≤ n % modulus ∧ n % modulus < upper))
    (fun p _ => p.1 * modulus + p.2)
    (by
      intro p hp
      obtain ⟨hq, hr⟩ := Finset.mem_product.mp hp
      have hq' : p.1 < quotient := Finset.mem_range.mp hq
      obtain ⟨hrl, hru⟩ := Finset.mem_Ico.mp hr
      have hrm : p.2 < modulus := by omega
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_range.mpr
        nlinarith
      · simpa [Nat.add_mod, Nat.mod_eq_of_lt hrm] using And.intro hrl hru)
    (by
      intro p hp q hq heq
      obtain ⟨hpl, hpu⟩ := Finset.mem_Ico.mp (Finset.mem_product.mp hp).2
      obtain ⟨hql, hqu⟩ := Finset.mem_Ico.mp (Finset.mem_product.mp hq).2
      have hpm : p.2 < modulus := by omega
      have hqm : q.2 < modulus := by omega
      have hrem := congrArg (fun n => n % modulus) heq
      have hrem' : p.2 = q.2 := by
        simpa [Nat.add_mod, Nat.mod_eq_of_lt hpm, Nat.mod_eq_of_lt hqm] using hrem
      apply Prod.ext
      · nlinarith
      · exact hrem')
    (by
      intro n hn
      obtain ⟨hnlt, hnl, hnu⟩ := Finset.mem_filter.mp hn
      have hnlt' : n < quotient * modulus := Finset.mem_range.mp hnlt
      refine ⟨(n / modulus, n % modulus), ?_, ?_⟩
      · apply Finset.mem_product.mpr
        exact ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr hnlt'),
          Finset.mem_Ico.mpr ⟨hnl, hnu⟩⟩
      · have heq := Nat.div_add_mod n modulus
        nlinarith)
  simpa using h.symm

/-- Every half-open policy interval receives exactly its rational mass. The grid endpoints
are integer cumulative masses on the common denominator, not rounded floating-point CDFs. -/
theorem uniform_policy_interval (byteRange modulus lower upper : Nat) (hd : 0 < modulus)
    (hfits : modulus ≤ byteRange) (hu : upper ≤ modulus) :
    (((Finset.range (byteRange / modulus * modulus)).filter
      (fun n => lower ≤ n % modulus ∧ n % modulus < upper)).card : ℚ) /
      (byteRange / modulus * modulus : Nat) = (upper - lower : Nat) / (modulus : ℚ) := by
  rw [interval_preimages (byteRange / modulus) modulus lower upper hd hu]
  have hq : ((byteRange / modulus : Nat) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.div_pos hfits hd)
  have hm : (modulus : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  push_cast
  field_simp

end SemArb.Realization.PolicyEntropy
