import Mathlib.Data.Real.Basic
import S1.Credal

noncomputable section
namespace S1
variable {I : Type*}

/-- Finite equiprobable worlds. A rational joint distribution can be represented
by repeating worlds with a common denominator. Costs below are summed over worlds. -/
def survivors (n : Nat) (event : I → Finset Nat) : List I → Finset Nat
  | [] => Finset.range n
  | i :: rest => event i ∩ survivors n event rest

def smallest (n : Nat) (q : I → Nat) : List I → Nat
  | [] => n
  | i :: rest => min (q i) (smallest n q rest)

theorem prefixUpper (n : Nat) (event : I → Finset Nat) (is : List I) :
    (survivors n event is).card ≤ smallest n (fun i => (event i).card) is := by
  induction is with
  | nil => simp [survivors, smallest]
  | cons i rest ih =>
    apply le_min (Finset.card_le_card Finset.inter_subset_left)
    exact (Finset.card_le_card Finset.inter_subset_right).trans ih

theorem commonUniform (n : Nat) (q : I → Nat) (is : List I) :
    survivors n (fun i => Finset.range (q i)) is = Finset.range (smallest n q is) := by
  induction is with
  | nil => rfl
  | cons i rest ih =>
    simp only [survivors, ih, smallest]
    ext x; simp [lt_min_iff]

/-- A list of (batch cost, all previously read leaves). The formula works for
every list, hence in particular prefixes induced by any fixed schedule. -/
theorem worstCost (n : Nat) (event : I → Finset Nat) (batches : List (ℝ × List I))
    (nonneg : ∀ b ∈ batches, 0 ≤ b.1) :
    (batches.map (fun b => b.1 * ((survivors n event b.2).card : ℝ))).sum ≤
    (batches.map (fun b => b.1 * (smallest n (fun i => (event i).card) b.2 : ℝ))).sum := by
  induction batches with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (nonneg b (by simp))
      exact_mod_cast prefixUpper n event b.2
    · exact ih (fun t ht => nonneg t (by simp [ht]))

theorem attainsWorstCost (n : Nat) (q : I → Nat) (batches : List (ℝ × List I)) :
    (batches.map (fun b => b.1 * ((survivors n (fun i => Finset.range (q i)) b.2).card : ℝ))).sum =
    (batches.map (fun b => b.1 * (smallest n q b.2 : ℝ))).sum := by
  simp [commonUniform]

theorem wholeOrProbe (h u remaining q : ℝ) (pos : 0 < h + remaining*u) :
    h + u + remaining*u ≤ h + u + q*(h + remaining*u) ↔
      remaining*u/(h+remaining*u) ≤ q := by
  rw [div_le_iff₀ pos]; constructor <;> intro a <;> linarith

theorem twoContexts (c d p q : ℝ) :
    c + p*d ≤ d + q*c ↔ c*(1-q) ≤ d*(1-p) := by constructor <;> intro h <;> linarith

theorem noMixedImprovement {S : Type*} [Fintype S] (w cost : S → ℝ) (opt : ℝ)
    (hw : ∀ s, 0 ≤ w s) (norm : ∑ s, w s = 1) (best : ∀ s, opt ≤ cost s) :
    opt ≤ ∑ s, w s * cost s := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun s _ => mul_le_mul_of_nonneg_left (best s) (hw s))
  rwa [← Finset.sum_mul, norm, one_mul] at h

theorem breakEven (build maintenance exec direct cached repeats : ℝ) :
    build + maintenance + (1+repeats)*exec < direct + repeats*cached ↔
      build + maintenance + exec - direct < repeats*(cached-exec) := by
  constructor <;> intro h <;> linarith

end S1
