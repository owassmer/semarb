import SemArb.World.ContinuationReserve
import SemArb.World.Amount

/-!
# Account conservation and posting closure

Cash and instrument positions are distinct coordinates with the same signed additive law.
An inception claim requires the declared inventory of source streams, not a witnessed opening
balance or the end of a recent-history endpoint. Posting terms read their causing occurrence;
the keeper amount is compared with that independently evaluated value.

The executable refinement is in `SemArb.Realization.Conservation`. The statements here identify
the economic obligations: equality in both directions, funding at every posting prefix, and
release only after the remaining continuations are covered.
-/

set_option autoImplicit false

namespace SemArb.World.Conservation

def reconstructed (postings : List ℚ) : ℚ := postings.sum

def residual (postings : List ℚ) (attested : ℚ) : ℚ :=
  reconstructed postings - attested

theorem residual_zero_iff (postings : List ℚ) (attested : ℚ) :
    residual postings attested = 0 ↔ reconstructed postings = attested :=
  sub_eq_zero

theorem nonzero_residual_detected (postings : List ℚ) (attested : ℚ)
    (h : reconstructed postings ≠ attested) : 0 < |residual postings attested| := by
  exact abs_pos.mpr (sub_ne_zero.mpr h)

theorem reconstruction_append (before after : List ℚ) :
    reconstructed (before ++ after) = reconstructed before + reconstructed after :=
  List.sum_append

theorem position_transition (position change : ℚ) :
    position + change - position = change := by ring

/-- A complete source stream must begin at account inception and cover the requested cut. -/
structure Coverage where
  stream : Nat
  fromInception : Bool
  through : Nat

def Covers (required observed : Coverage) : Prop :=
  required.stream = observed.stream ∧ observed.fromInception = true ∧
    required.through ≤ observed.through

def InceptionComplete (required observed : List Coverage) : Prop :=
  required ≠ [] ∧ ∀ r ∈ required, ∃ o ∈ observed, Covers r o

theorem empty_inventory_not_complete (observed : List Coverage) :
    ¬ InceptionComplete [] observed := by simp [InceptionComplete]

theorem no_recent_window_as_genesis (r o : Coverage) (h : o.fromInception = false) :
    ¬ Covers r o := by simp [Covers, h]

/-- A posted amount is reproduced by the published term applied to its actual cause. -/
def PostingMatches {ι : Type} (term : SemArb.World.ScalarExpr ι)
    (occurrence : ι → ℚ) (posted : ℚ) : Prop := term.eval occurrence = posted

theorem posting_matches_residual {ι : Type} (term : SemArb.World.ScalarExpr ι)
    (occurrence : ι → ℚ) (posted : ℚ) :
    PostingMatches term occurrence posted ↔ posted - term.eval occurrence = 0 := by
  unfold PostingMatches
  rw [sub_eq_zero]
  exact eq_comm

def cashAt (opening : ℚ) (postings : List ℚ) (n : Nat) : ℚ :=
  opening + (postings.take n).sum

def PrefixFunded (opening : ℚ) (postings maintenance : List ℚ) : Prop :=
  maintenance.length = postings.length + 1 ∧
    ∀ i, i < maintenance.length → 0 ≤ maintenance[i]! ∧
      maintenance[i]! ≤ cashAt opening postings i

theorem prefix_nonnegative (opening : ℚ) (postings maintenance : List ℚ)
    (h : PrefixFunded opening postings maintenance) (i : Nat) (hi : i < maintenance.length) :
    0 ≤ cashAt opening postings i := le_trans (h.2 i hi).1 (h.2 i hi).2

/-- The remaining cash reserve is a nonnegative potential satisfying the Bellman step. -/
def ContinuationStep (before debit after : ℚ) : Prop :=
  0 ≤ before ∧ 0 ≤ after ∧ debit + after ≤ before

def releaseSlack (before debit after : ℚ) : ℚ := before - (debit + after)

theorem continuation_step_iff (before debit after : ℚ) :
    ContinuationStep before debit after ↔
      0 ≤ before ∧ 0 ≤ after ∧ 0 ≤ releaseSlack before debit after := by
  simp [ContinuationStep, releaseSlack, sub_nonneg]

theorem release_covers_successor (cash before debit after released : ℚ)
    (hc : before ≤ cash) (h : ContinuationStep before debit after)
    (hr : released ≤ releaseSlack before debit after) :
    after ≤ cash - debit - released ∧ 0 ≤ cash - debit - released := by
  unfold releaseSlack at hr
  obtain ⟨_, ha, hs⟩ := h
  constructor <;> linarith

theorem terminal_status_does_not_pay_outstanding_fee (fee : ℚ) (hf : 0 < fee) :
    ¬ ContinuationStep 0 fee 0 := by
  simp only [ContinuationStep, add_zero, le_refl, true_and]
  exact not_le.mpr hf

end SemArb.World.Conservation
