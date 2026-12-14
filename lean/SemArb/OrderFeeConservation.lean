import SemArb.Realization.ConservationAdmission
import SemArb.Realization.CumulativeFees

/-!
# Source-applied cumulative order fees

The native cumulative quantity orders the execution prefix. Its occurrence IDs
are distinct, every fill is positive, and the keeper's cumulative commission is
the negative sum of the independently recorded signed postings. A successful
application then equates the target posting with the last fee evaluated under
the declared literal per-fill cumulative cap.

One application does not certify earlier postings' agreement with their fee law.
The prefix-cap theorem below concerns the independently evaluated fee vector;
account admission must also establish each earlier application.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace SemArb.OrderFeeConservation

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.Funding
open SemArb.Realization.Conservation
open SemArb.World

def occurrenceAt (entries : List conservation.OrderFeeOccurrence) (i : Nat) :
    conservation.OrderFeeOccurrence :=
  entries.getD i {
    id := 0#u64
    fill := { qty := .Zero, yes_price := .Zero, outlay_price := .Zero }
    cumulative_quantity := .Zero
    cumulative_fee := .Zero
    amount := .Zero
  }

def QuantityPrefix (entries : List conservation.OrderFeeOccurrence) (n : Nat) : ℚ :=
  ((entries.take n).map fun entry => absQ entry.fill.qty).sum

def CommissionPrefix (entries : List conservation.OrderFeeOccurrence) (n : Nat) : ℚ :=
  -((entries.take n).map fun entry => absQ entry.amount).sum

def OccurrenceFresh (entries : List conservation.OrderFeeOccurrence) (index : Nat) : Prop :=
  ∀ j, j < index → (occurrenceAt entries j).id ≠ (occurrenceAt entries index).id

def NativePrefixThrough (entries : List conservation.OrderFeeOccurrence) (n : Nat) : Prop :=
  ∀ i, i < n →
    OccurrenceFresh entries i ∧
    0 < absQ (occurrenceAt entries i).fill.qty ∧
    absQ (occurrenceAt entries i).cumulative_quantity = QuantityPrefix entries (i + 1) ∧
    absQ (occurrenceAt entries i).cumulative_fee = CommissionPrefix entries (i + 1)

def OccurrenceWF (entry : conservation.OrderFeeOccurrence) : Prop :=
  FillTermWF entry.fill ∧ QWF entry.cumulative_quantity ∧
  QWF entry.cumulative_fee ∧ QWF entry.amount

def OccurrenceLimbs (entry : conservation.OrderFeeOccurrence) (B : Nat) : Prop :=
  qLimbs entry.fill.qty ≤ B ∧ qLimbs entry.fill.yes_price ≤ B ∧
  qLimbs entry.cumulative_quantity ≤ B ∧ qLimbs entry.cumulative_fee ≤ B ∧
  qLimbs entry.amount ≤ B

theorem occurrenceAt_eq_getElem (entries : List conservation.OrderFeeOccurrence)
    (i : Nat) (hi : i < entries.length) :
    occurrenceAt entries i = entries[i]'hi :=
  List.getD_eq_getElem _ _ hi

theorem quantityPrefix_succ (entries : List conservation.OrderFeeOccurrence)
    (i : Nat) (hi : i < entries.length) :
    QuantityPrefix entries (i + 1) =
      QuantityPrefix entries i + absQ (occurrenceAt entries i).fill.qty := by
  rw [occurrenceAt_eq_getElem entries i hi]
  simp only [QuantityPrefix, List.take_succ_eq_append_getElem hi,
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

theorem commissionPrefix_succ (entries : List conservation.OrderFeeOccurrence)
    (i : Nat) (hi : i < entries.length) :
    CommissionPrefix entries (i + 1) =
      CommissionPrefix entries i - absQ (occurrenceAt entries i).amount := by
  rw [occurrenceAt_eq_getElem entries i hi]
  simp only [CommissionPrefix, List.take_succ_eq_append_getElem hi,
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  ring

private theorem nativePrefix_succ (entries : List conservation.OrderFeeOccurrence)
    (i : Nat) (hprior : NativePrefixThrough entries i)
    (hlast : OccurrenceFresh entries i ∧
      0 < absQ (occurrenceAt entries i).fill.qty ∧
      absQ (occurrenceAt entries i).cumulative_quantity = QuantityPrefix entries (i + 1) ∧
      absQ (occurrenceAt entries i).cumulative_fee = CommissionPrefix entries (i + 1)) :
    NativePrefixThrough entries (i + 1) := by
  intro j hj
  by_cases hji : j < i
  · exact hprior j hji
  · have hji : j = i := by omega
    simpa [hji] using hlast

/-- The established native prefix gives a strict execution order even when the
source timestamps or the history-page ordering agree. -/
theorem cumulative_quantity_increases (entries : List conservation.OrderFeeOccurrence)
    (hprefix : NativePrefixThrough entries entries.length)
    (i : Nat) (hi : i + 1 < entries.length) :
    absQ (occurrenceAt entries i).cumulative_quantity <
      absQ (occurrenceAt entries (i + 1)).cumulative_quantity := by
  have before := hprefix i (by omega)
  have after := hprefix (i + 1) hi
  rw [before.2.2.1, after.2.2.1, quantityPrefix_succ entries (i + 1) hi]
  linarith [after.2.1]

/-- The extracted duplicate scan establishes occurrence identity, independent of
timestamp ordering, rational representation, or the fee evaluator. -/
theorem order_fee_occurrence_is_new_spec (entries : Slice conservation.OrderFeeOccurrence)
    (index : Std.Usize) (hindex : index.val < entries.val.length)
    (hlen : entries.val.length < Usize.max) :
    conservation.order_fee_occurrence_is_new entries index ⦃ accepted =>
      accepted = true ↔ OccurrenceFresh entries.val index.val ⦄ := by
  unfold conservation.order_fee_occurrence_is_new conservation.order_fee_occurrence_is_new_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => index.val - i.val)
    (inv := fun i : Std.Usize => i.val ≤ index.val ∧
      ∀ j, j < i.val → (occurrenceAt entries.val j).id ≠ (occurrenceAt entries.val index.val).id)
  · intro i ⟨hile, hprior⟩
    unfold conservation.order_fee_occurrence_is_new_loop.body
    by_cases hi : i < index
    · rw [ite_eq_left hi]
      have hiv : i.val < index.val := by simpa using hi
      have hip : i.val < entries.val.length := by omega
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec entries i (by simpa [Slice.length] using hip)),
        eq_ok_of_spec_eq (Slice.index_usize_spec entries index (by simpa [Slice.length] using hindex))]
      simp only [ok_bind]
      rw [← occurrenceAt_eq_getElem entries.val i.val hip,
        ← occurrenceAt_eq_getElem entries.val index.val hindex]
      by_cases hid : (occurrenceAt entries.val i.val).id = (occurrenceAt entries.val index.val).id
      · rw [ite_eq_left hid, spec_ok]
        simp only [Bool.false_eq_true, false_iff]
        intro h
        exact h i.val hiv hid
      · rw [ite_eq_right hid]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hnextv : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj
        by_cases hjold : j < i.val
        · exact hprior j hjold
        · have hji : j = i.val := by omega
          simpa [hji] using hid
    · rw [ite_eq_right hi, spec_ok]
      have hieq : i.val = index.val := by
        have : ¬ i.val < index.val := by simpa using hi
        omega
      exact ⟨fun _ => by simpa [OccurrenceFresh, hieq] using hprior, fun _ => rfl⟩
  · simp

def ComputedFeePrefix (term : conservation.CumulativeFeeTerm)
    (hquantum : PosQWF term.quantum) (fills : List fees.FillTerm)
    (out : alloc.vec.Vec num.Q) : Prop :=
  out.val.length = fills.length ∧
  (∀ fee ∈ out.val, QWF fee ∧ 0 ≤ absQ fee ∧
    ∃ k : ℤ, absQ fee = (k : ℚ) * absPosQ term.quantum) ∧
  ∀ j, j ≤ fills.length →
    ((out.val.take j).map absQ).sum ≤
      (absRounding term.rounding).apply (absQuantum term.quantum hquantum)
        (((fills.take j).map fun fill =>
          quadRaw (absQ term.rate) (absQ fill.qty) (absQ fill.yes_price)
            (absQ term.full_payout)).sum)

/-- Financial facts established by this one posting application. The earlier
actual postings appear in native cumulative sums, not as already proven fees. -/
structure AcceptedPosting (posting : conservation.TermPosting)
    (entries : Slice conservation.OrderFeeOccurrence) (term : conservation.CumulativeFeeTerm)
    (hquantum : PosQWF term.quantum) (perPrice : Bool) (checked : num.Q) : Prop where
  nonempty : 0 < entries.val.length
  term_identity : posting.term_id = term.id
  occurrence_identity : posting.occurrence_id = (occurrenceAt entries.val (entries.val.length - 1)).id
  posting_identity : absQ posting.amount =
    absQ (occurrenceAt entries.val (entries.val.length - 1)).amount
  native_prefix : NativePrefixThrough entries.val entries.val.length
  checked_wf : QWF checked
  checked_value : absQ checked = absQ posting.amount
  evaluated : ∃ (fills : alloc.vec.Vec fees.FillTerm) (out : alloc.vec.Vec num.Q),
    fills.val = entries.val.map conservation.OrderFeeOccurrence.fill ∧
    fees.eval_cumulative_cap_order_fees term.rate term.rounding term.quantum perPrice
      (alloc.vec.Vec.deref fills) term.full_payout = ok (.Some out) ∧
    ComputedFeePrefix term hquantum fills.val out ∧
    absQ checked = -absQ (out.val.getD (entries.val.length - 1) .Zero)

/-- A checked commission is a debit or zero; a fee-law application cannot create
an account credit by reversing its sign. -/
theorem accepted_posting_nonpositive (posting : conservation.TermPosting)
    (entries : Slice conservation.OrderFeeOccurrence) (term : conservation.CumulativeFeeTerm)
    (hquantum : PosQWF term.quantum) (perPrice : Bool) (checked : num.Q)
    (h : AcceptedPosting posting entries term hquantum perPrice checked) :
    absQ posting.amount ≤ 0 := by
  obtain ⟨fills, out, hfills, _, hfees, hchecked⟩ := h.evaluated
  have hlen : out.val.length = entries.val.length := by
    rw [hfees.1, hfills, List.length_map]
  have hlast : entries.val.length - 1 < out.val.length := by
    rw [hlen]
    have := h.nonempty
    omega
  have hmem : out.val.getD (entries.val.length - 1) .Zero ∈ out.val := by
    rw [List.getD_eq_getElem _ _ hlast]
    exact List.getElem_mem hlast
  have hnonneg := (hfees.2.1 _ hmem).2.1
  rw [← h.checked_value, hchecked]
  linarith

/-- The amount reaching cash uses the declared fee quantum, including its debit sign. -/
theorem accepted_posting_quantized (posting : conservation.TermPosting)
    (entries : Slice conservation.OrderFeeOccurrence) (term : conservation.CumulativeFeeTerm)
    (hquantum : PosQWF term.quantum) (perPrice : Bool) (checked : num.Q)
    (h : AcceptedPosting posting entries term hquantum perPrice checked) :
    ∃ k : ℤ, absQ posting.amount = (k : ℚ) * absPosQ term.quantum := by
  obtain ⟨fills, out, hfills, _, hfees, hchecked⟩ := h.evaluated
  have hlen : out.val.length = entries.val.length := by
    rw [hfees.1, hfills, List.length_map]
  have hlast : entries.val.length - 1 < out.val.length := by
    rw [hlen]
    have := h.nonempty
    omega
  have hmem : out.val.getD (entries.val.length - 1) .Zero ∈ out.val := by
    rw [List.getD_eq_getElem _ _ hlast]
    exact List.getElem_mem hlast
  obtain ⟨k, hk⟩ := (hfees.2.1 _ hmem).2.2
  refine ⟨-k, ?_⟩
  rw [← h.checked_value, hchecked, hk]
  push_cast
  ring

def PostingSpec (posting : conservation.TermPosting)
    (entries : Slice conservation.OrderFeeOccurrence) (term : conservation.CumulativeFeeTerm)
    (hquantum : PosQWF term.quantum) (perPrice : Bool) : certificate.Verdict num.Q → Prop
  | .Established checked => AcceptedPosting posting entries term hquantum perPrice checked
  | .Rejected _ | .Refuted _ _ _ => True

/-- Capacity assumptions concern finite machine representations only. No identity,
correct cumulative amount, fee agreement, positivity, or acceptance is assumed. -/
def Resources (posting : conservation.TermPosting)
    (entries : Slice conservation.OrderFeeOccurrence) (term : conservation.CumulativeFeeTerm)
    (B : Nat) : Prop :=
  entries.val.length < Usize.max ∧
  qLimbs posting.amount ≤ B ∧ qLimbs term.rate ≤ B ∧
  posQLimbs term.quantum ≤ B ∧ qLimbs term.full_payout ≤ B ∧
  (∀ entry ∈ entries.val, OccurrenceLimbs entry B) ∧
  (entries.val.length + 2) * (48 * B + 96) < Usize.max

private theorem native_arithmetic_capacity (n B i : Nat)
    (hi : i ≤ n) (hcap : (n + 2) * (48 * B + 96) < Usize.max) :
    2 * (i * (B + 1) + B) + 4 < Usize.max ∧
    2 * (B + (i + 1) * (B + 1)) + 4 < Usize.max ∧
    2 * (B + ((n + 1) * (6 * B + 2) + 3 * B + 2)) + 4 < Usize.max := by
  have hmul := Nat.mul_le_mul_right (B + 1) hi
  have hmulnext := Nat.mul_le_mul_right (B + 1)
    (show i + 1 ≤ n + 1 by omega)
  constructor
  · nlinarith
  constructor <;> nlinarith

private def NativeLoopState (entries : Slice conservation.OrderFeeOccurrence)
    (quantity commission : num.Q) (fills : alloc.vec.Vec fees.FillTerm)
    (i : Std.Usize) (B : Nat) : Prop :=
  i.val ≤ entries.val.length ∧
  QWF quantity ∧ absQ quantity = QuantityPrefix entries.val i.val ∧
  qLimbs quantity ≤ i.val * (B + 1) ∧
  QWF commission ∧ absQ commission = CommissionPrefix entries.val i.val ∧
  qLimbs commission ≤ i.val * (B + 1) ∧
  fills.val = (entries.val.take i.val).map conservation.OrderFeeOccurrence.fill ∧
  NativePrefixThrough entries.val i.val

private def PrefixSpec (entries : Slice conservation.OrderFeeOccurrence) :
    certificate.Verdict (alloc.vec.Vec fees.FillTerm) → Prop
  | .Established fills =>
      fills.val = entries.val.map conservation.OrderFeeOccurrence.fill ∧
      NativePrefixThrough entries.val entries.val.length
  | .Rejected _ | .Refuted _ _ _ => True

private theorem fill_clone_eq (fill : fees.FillTerm) :
    fees.FillTerm.Insts.CoreCloneClone.clone fill = ok fill := by
  cases fill
  simp [fees.FillTerm.Insts.CoreCloneClone.clone, q_clone_eq]

private theorem eq_q_spec (a b : num.Q) (ha : QWF a) (hb : QWF b)
    (hcap : qLimbs a + qLimbs b < Usize.max) :
    conservation.eq_q a b ⦃ equal => equal = true ↔ absQ a = absQ b ⦄ := by
  unfold conservation.eq_q
  apply WP.spec_bind (q_compare_spec a b ha hb hcap)
  intro order horder
  cases order with
  | Less =>
    rw [spec_ok]
    simp only [Bool.false_eq_true, false_iff]
    exact ne_of_lt horder
  | Equal =>
    rw [spec_ok]
    exact ⟨fun _ => horder, fun _ => rfl⟩
  | Greater =>
    rw [spec_ok]
    simp only [Bool.false_eq_true, false_iff]
    exact ne_of_gt horder

private theorem check_order_fee_prefix_loop_spec
    (entries : Slice conservation.OrderFeeOccurrence)
    (quantity commission : num.Q) (fills : alloc.vec.Vec fees.FillTerm)
    (i : Std.Usize) (B : Nat)
    (hwf : ∀ entry ∈ entries.val, OccurrenceWF entry)
    (hlen : entries.val.length < Usize.max)
    (hlimbs : ∀ entry ∈ entries.val, OccurrenceLimbs entry B)
    (hcap : (entries.val.length + 2) * (48 * B + 96) < Usize.max)
    (hstate : NativeLoopState entries quantity commission fills i B) :
    conservation.check_order_fee_prefix_loop entries quantity commission fills i
      ⦃ result => PrefixSpec entries result ⦄ := by
  unfold conservation.check_order_fee_prefix_loop
  apply loop.spec_decr_nat
    (measure := fun st : num.Q × num.Q × alloc.vec.Vec fees.FillTerm × Std.Usize =>
      entries.val.length - st.2.2.2.val)
    (inv := fun st : num.Q × num.Q × alloc.vec.Vec fees.FillTerm × Std.Usize =>
      NativeLoopState entries st.1 st.2.1 st.2.2.1 st.2.2.2 B)
  · rintro ⟨quantity, commission, fills, i⟩
      ⟨hile, hqw, hqv, hql, hcw, hcv, hcl, hfills, hprior⟩
    dsimp only at *
    unfold conservation.check_order_fee_prefix_loop.body
    by_cases hi : i < Slice.len entries
    · rw [ite_eq_left hi]
      have hiv : i.val < entries.val.length := by simpa [Slice.len] using hi
      have hstep : (i.val + 1) * (B + 1) = i.val * (B + 1) + B + 1 := by ring
      obtain ⟨hcap_add, hcap_residual, _⟩ := native_arithmetic_capacity
        entries.val.length B i.val hile hcap
      apply WP.spec_bind (order_fee_occurrence_is_new_spec entries i hiv hlen)
      intro fresh hfresh
      by_cases hfresht : fresh = true
      · rw [ite_eq_left hfresht]
        rw [eq_ok_of_spec_eq
          (Slice.index_usize_spec entries i (by simpa [Slice.length] using hiv))]
        simp only [ok_bind]
        have hentry := occurrenceAt_eq_getElem entries.val i.val hiv
        rw [← hentry]
        have hmem : occurrenceAt entries.val i.val ∈ entries.val := by
          rw [hentry]
          exact List.getElem_mem hiv
        have hew := hwf _ hmem
        have hel := hlimbs _ hmem
        apply WP.spec_bind (q_is_positive_spec (occurrenceAt entries.val i.val).fill.qty hew.1.1)
        intro positive hpositive
        by_cases hpositivet : positive = true
        · rw [ite_eq_left hpositivet]
          apply WP.spec_bind (q_add_spec quantity (occurrenceAt entries.val i.val).fill.qty
            hqw hew.1.1 (by obtain ⟨hq, _, _, _, _⟩ := hel; omega))
          intro next_quantity ⟨hnqv, hnqw, hnql⟩
          apply WP.spec_bind (eq_q_spec next_quantity
            (occurrenceAt entries.val i.val).cumulative_quantity hnqw hew.2.1 (by
              obtain ⟨hq, _, hcq, _, _⟩ := hel
              omega))
          intro equal hequal
          by_cases hequalt : equal = true
          · rw [ite_eq_left hequalt]
            have horder := hequal.mp hequalt
            apply WP.spec_bind (q_sub_spec commission (occurrenceAt entries.val i.val).amount
              hcw hew.2.2.2 (by obtain ⟨_, _, _, _, ha⟩ := hel; omega))
            intro next_commission ⟨hncv, hncw, hncl⟩
            apply WP.spec_bind (q_sub_spec (occurrenceAt entries.val i.val).cumulative_fee
              next_commission hew.2.2.1 hncw (by
                obtain ⟨_, _, _, hcf, ha⟩ := hel
                omega))
            intro residual ⟨hrv, hrw, _⟩
            apply WP.spec_bind (q_is_zero_spec residual hrw)
            intro zero hzero
            by_cases hzerot : zero = true
            · rw [ite_eq_left hzerot, fill_clone_eq]
              simp only [ok_bind]
              have hflen : fills.val.length = i.val := by
                simp only [hfills, List.length_map, List.length_take, Nat.min_eq_left hile]
              apply WP.spec_bind (alloc.vec.Vec.push_spec fills
                (occurrenceAt entries.val i.val).fill (by omega))
              intro next_fills hnext_fills
              apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
              intro next_i hnext_i
              have hnextv : next_i.val = i.val + 1 := by simpa using hnext_i
              rw [spec_ok]
              dsimp only [NativeLoopState]
              refine ⟨⟨by omega, hnqw, ?_, ?_, hncw, ?_, ?_, ?_, ?_⟩, by omega⟩
              · rw [hnqv, hqv, hnextv, quantityPrefix_succ entries.val i.val hiv]
              · rw [hnextv, hstep]
                obtain ⟨hq, _, _, _, _⟩ := hel
                omega
              · rw [hncv, hcv, hnextv, commissionPrefix_succ entries.val i.val hiv]
              · rw [hnextv, hstep]
                obtain ⟨_, _, _, _, ha⟩ := hel
                omega
              · rw [hnext_fills, hfills, hnextv, List.take_succ_eq_append_getElem hiv]
                simp only [List.map_append, List.map_singleton]
                rw [hentry]
              · rw [hnextv]
                apply nativePrefix_succ entries.val i.val hprior
                refine ⟨hfresh.mp hfresht, hpositive.mp hpositivet, ?_, ?_⟩
                · rw [← horder, hnqv, hqv, quantityPrefix_succ entries.val i.val hiv]
                · have heq : absQ (occurrenceAt entries.val i.val).cumulative_fee =
                      absQ next_commission :=
                    sub_eq_zero.mp (hrv.symm.trans (hzero.mp hzerot))
                  rw [heq, hncv, hcv, commissionPrefix_succ entries.val i.val hiv]
            · rw [ite_eq_right hzerot]
              apply WP.spec_bind (q_abs_spec residual hrw)
              intro _ _
              rw [spec_ok]
              trivial
          · rw [ite_eq_right hequalt, spec_ok]
            trivial
        · rw [ite_eq_right hpositivet, spec_ok]
          trivial
      · rw [ite_eq_right hfresht, spec_ok]
        trivial
    · rw [ite_eq_right hi, spec_ok]
      have hieq : i.val = entries.val.length := by
        have : ¬ i.val < entries.val.length := by simpa [Slice.len] using hi
        omega
      exact ⟨by simpa [hieq] using hfills, by simpa [hieq] using hprior⟩
  · exact hstate

private theorem check_order_fee_prefix_spec (entries : Slice conservation.OrderFeeOccurrence)
    (B : Nat) (hwf : ∀ entry ∈ entries.val, OccurrenceWF entry)
    (hlen : entries.val.length < Usize.max)
    (hlimbs : ∀ entry ∈ entries.val, OccurrenceLimbs entry B)
    (hcap : (entries.val.length + 2) * (48 * B + 96) < Usize.max) :
    conservation.check_order_fee_prefix entries ⦃ result => PrefixSpec entries result ⦄ := by
  unfold conservation.check_order_fee_prefix
  apply WP.spec_bind q_zero_spec
  intro zero ⟨hzv, hzw, hzl⟩
  apply check_order_fee_prefix_loop_spec entries zero zero (alloc.vec.Vec.new fees.FillTerm)
    (0#usize) B hwf hlen hlimbs hcap
  refine ⟨by simp, hzw, by simp [QuantityPrefix, hzv], by simp [hzl],
    hzw, by simp [CommissionPrefix, hzv], by simp [hzl],
    by simp [alloc.vec.Vec.new], ?_⟩
  intro i hi
  simp at hi

/-- Direct refinement of the extracted public checker. All financial and identity
facts in `AcceptedPosting` are conclusions of the actual checks. Its premises are
canonical rational representations and input-only machine capacity bounds. -/
theorem check_cumulative_fee_posting_spec (posting : conservation.TermPosting)
    (entries : Slice conservation.OrderFeeOccurrence) (term : conservation.CumulativeFeeTerm)
    (B : Nat) (hposted : QWF posting.amount)
    (hprefix_wf : ∀ entry ∈ entries.val, OccurrenceWF entry)
    (hrate : QWF term.rate) (hquantum : PosQWF term.quantum)
    (hfull : QWF term.full_payout) (hresources : Resources posting entries term B) :
    conservation.check_cumulative_fee_posting posting entries term
      ⦃ result => PostingSpec posting entries term hquantum false result ⦄ := by
  obtain ⟨hlen, hposted_limbs, hrate_limbs, hquantum_limbs, hfull_limbs,
    hprefix_limbs, hcap⟩ := hresources
  obtain ⟨hbasecap, _, hfeecap⟩ := native_arithmetic_capacity
    entries.val.length B 0 (by omega) hcap
  unfold conservation.check_cumulative_fee_posting
  by_cases htid : posting.term_id = term.id
  · simp only [htid, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hempty : entries.length = 0
    · simp [core.slice.Slice.is_empty, hempty, PostingSpec]
    · simp only [core.slice.Slice.is_empty, hempty, decide_false, ok_bind,
        Bool.false_eq_true, ↓reduceIte]
      have hnonempty : 0 < entries.val.length := Nat.pos_of_ne_zero hempty
      apply WP.spec_bind (Usize.sub_spec (x := Slice.len entries) (y := 1#usize) (by
        simp [Slice.len]
        omega))
      intro last hlast
      have hlastv : last.val = entries.val.length - 1 := by simpa [Slice.len] using hlast.1
      have hlastp : last.val < entries.val.length := by omega
      rw [eq_ok_of_spec_eq
        (Slice.index_usize_spec entries last (by simpa [Slice.length] using hlastp))]
      simp only [ok_bind]
      have hentry := occurrenceAt_eq_getElem entries.val last.val hlastp
      rw [← hentry]
      have hlastmem : occurrenceAt entries.val last.val ∈ entries.val := by
        rw [hentry]
        exact List.getElem_mem hlastp
      have hlastwf := hprefix_wf _ hlastmem
      have hlastlimbs := hprefix_limbs _ hlastmem
      by_cases hpid : posting.occurrence_id = (occurrenceAt entries.val last.val).id
      · simp only [hpid, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (eq_q_spec posting.amount (occurrenceAt entries.val last.val).amount
          hposted hlastwf.2.2.2 (by
            obtain ⟨_, _, _, _, ha⟩ := hlastlimbs
            omega))
        intro equal hequal
        by_cases hequalt : equal = true
        · rw [ite_eq_left hequalt]
          apply WP.spec_bind (check_order_fee_prefix_spec entries B hprefix_wf hlen hprefix_limbs hcap)
          intro native hnative
          cases native with
          | Rejected _ => rw [spec_ok]; trivial
          | Refuted _ _ _ => rw [spec_ok]; trivial
          | Established fills =>
            dsimp only
            obtain ⟨hfills, hnative_prefix⟩ := hnative
            have hfilllen : (alloc.vec.Vec.deref fills).val.length = entries.val.length := by
              simp [alloc.vec.Vec.deref, hfills]
            have hfill_wf : ∀ fill ∈ (alloc.vec.Vec.deref fills).val, FillTermWF fill := by
              intro fill hfill
              have hm : fill ∈ entries.val.map conservation.OrderFeeOccurrence.fill := by
                simpa [alloc.vec.Vec.deref, hfills] using hfill
              obtain ⟨entry, hentrymem, rfl⟩ := List.mem_map.mp hm
              exact (hprefix_wf entry hentrymem).1
            have hfill_limbs : ∀ fill ∈ (alloc.vec.Vec.deref fills).val,
                qLimbs fill.qty ≤ B ∧ qLimbs fill.yes_price ≤ B := by
              intro fill hfill
              have hm : fill ∈ entries.val.map conservation.OrderFeeOccurrence.fill := by
                simpa [alloc.vec.Vec.deref, hfills] using hfill
              obtain ⟨entry, hentrymem, rfl⟩ := List.mem_map.mp hm
              exact ⟨(hprefix_limbs entry hentrymem).1, (hprefix_limbs entry hentrymem).2.1⟩
            obtain ⟨evaluated_fees, hevaluation, hfees⟩ := exists_ok_of_spec
              (eval_cumulative_cap_order_fees_bounded term.rate term.rounding term.quantum false
                (alloc.vec.Vec.deref fills) term.full_payout B hrate hquantum hfull hfill_wf
                (by omega) hrate_limbs hquantum_limbs hfull_limbs hfill_limbs
                (by simpa [hfilllen] using hcap))
            rw [hevaluation, ok_bind]
            cases evaluated_fees with
            | None => rw [spec_ok]; trivial
            | Some out =>
              dsimp only
              obtain ⟨_, houtlen, houtfees, houtprefix⟩ := hfees
              have hlen_eq : alloc.vec.Vec.len out = Slice.len entries := by
                apply UScalar.eq_of_val_eq
                simpa [alloc.vec.Vec.len, Slice.len] using houtlen.trans hfilllen
              simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              have hlastout : last.val < out.val.length := by omega
              rw [alloc.vec.Vec.index_slice_index,
                eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec out last (by
                  simpa [alloc.vec.Vec.length] using hlastout))]
              simp only [ok_bind]
              have hfee := houtfees _ (List.getElem_mem hlastout)
              have hfeelimbs : qLimbs (out.val[last.val]'hlastout) ≤
                  (entries.val.length + 1) * (6 * B + 2) + 3 * B + 2 := by
                simpa [hfilllen] using hfee.2.2.2
              apply WP.spec_bind (q_neg_spec (out.val[last.val]'hlastout) hfee.1)
              intro evaluated ⟨hevaluated, hevaluated_wf, hevaluated_limbs⟩
              apply WP.spec_bind (q_sub_spec posting.amount evaluated hposted hevaluated_wf (by omega))
              intro residual ⟨hresidual, hresidual_wf, _⟩
              apply WP.spec_bind (q_is_zero_spec residual hresidual_wf)
              intro zero hzero
              by_cases hzerot : zero = true
              · rw [ite_eq_left hzerot, spec_ok]
                refine {
                  nonempty := hnonempty
                  term_identity := htid
                  occurrence_identity := by simpa [hlastv] using hpid
                  posting_identity := by simpa [hlastv] using hequal.mp hequalt
                  native_prefix := hnative_prefix
                  checked_wf := hevaluated_wf
                  checked_value := (sub_eq_zero.mp (hresidual.symm.trans (hzero.mp hzerot))).symm
                  evaluated := ?_
                }
                refine ⟨fills, out, hfills, hevaluation, ?_, ?_⟩
                · refine ⟨by simpa [alloc.vec.Vec.deref] using houtlen, ?_, ?_⟩
                  · intro fee hmem
                    exact ⟨(houtfees fee hmem).1, (houtfees fee hmem).2.1,
                      (houtfees fee hmem).2.2.1⟩
                  · simpa [alloc.vec.Vec.deref] using houtprefix
                · have hget : out.val.getD (entries.val.length - 1) .Zero =
                      out.val[last.val]'hlastout := by
                    rw [← hlastv]
                    exact List.getD_eq_getElem _ _ hlastout
                  rw [hget]
                  exact hevaluated
              · rw [ite_eq_right hzerot]
                apply WP.spec_bind (q_abs_spec residual hresidual_wf)
                intro _ _
                rw [spec_ok]
                trivial
        · rw [ite_eq_right hequalt, spec_ok]
          trivial
      · simp [hpid, PostingSpec]
  · simp [htid, PostingSpec]

/-- The same refinement of the checker for a declaration that states the venue's per-price
accumulation (`check_cumulative_fee_posting_per_price`): every step is the literal check's, with
the evaluator run in its per-price mode. All financial and identity
facts in `AcceptedPosting` are conclusions of the actual checks. Its premises are
canonical rational representations and input-only machine capacity bounds. -/
theorem check_cumulative_fee_posting_per_price_spec (posting : conservation.TermPosting)
    (entries : Slice conservation.OrderFeeOccurrence) (term : conservation.CumulativeFeeTerm)
    (B : Nat) (hposted : QWF posting.amount)
    (hprefix_wf : ∀ entry ∈ entries.val, OccurrenceWF entry)
    (hrate : QWF term.rate) (hquantum : PosQWF term.quantum)
    (hfull : QWF term.full_payout) (hresources : Resources posting entries term B) :
    conservation.check_cumulative_fee_posting_per_price posting entries term
      ⦃ result => PostingSpec posting entries term hquantum true result ⦄ := by
  obtain ⟨hlen, hposted_limbs, hrate_limbs, hquantum_limbs, hfull_limbs,
    hprefix_limbs, hcap⟩ := hresources
  obtain ⟨hbasecap, _, hfeecap⟩ := native_arithmetic_capacity
    entries.val.length B 0 (by omega) hcap
  unfold conservation.check_cumulative_fee_posting_per_price
  by_cases htid : posting.term_id = term.id
  · simp only [htid, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hempty : entries.length = 0
    · simp [core.slice.Slice.is_empty, hempty, PostingSpec]
    · simp only [core.slice.Slice.is_empty, hempty, decide_false, ok_bind,
        Bool.false_eq_true, ↓reduceIte]
      have hnonempty : 0 < entries.val.length := Nat.pos_of_ne_zero hempty
      apply WP.spec_bind (Usize.sub_spec (x := Slice.len entries) (y := 1#usize) (by
        simp [Slice.len]
        omega))
      intro last hlast
      have hlastv : last.val = entries.val.length - 1 := by simpa [Slice.len] using hlast.1
      have hlastp : last.val < entries.val.length := by omega
      rw [eq_ok_of_spec_eq
        (Slice.index_usize_spec entries last (by simpa [Slice.length] using hlastp))]
      simp only [ok_bind]
      have hentry := occurrenceAt_eq_getElem entries.val last.val hlastp
      rw [← hentry]
      have hlastmem : occurrenceAt entries.val last.val ∈ entries.val := by
        rw [hentry]
        exact List.getElem_mem hlastp
      have hlastwf := hprefix_wf _ hlastmem
      have hlastlimbs := hprefix_limbs _ hlastmem
      by_cases hpid : posting.occurrence_id = (occurrenceAt entries.val last.val).id
      · simp only [hpid, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (eq_q_spec posting.amount (occurrenceAt entries.val last.val).amount
          hposted hlastwf.2.2.2 (by
            obtain ⟨_, _, _, _, ha⟩ := hlastlimbs
            omega))
        intro equal hequal
        by_cases hequalt : equal = true
        · rw [ite_eq_left hequalt]
          apply WP.spec_bind (check_order_fee_prefix_spec entries B hprefix_wf hlen hprefix_limbs hcap)
          intro native hnative
          cases native with
          | Rejected _ => rw [spec_ok]; trivial
          | Refuted _ _ _ => rw [spec_ok]; trivial
          | Established fills =>
            dsimp only
            obtain ⟨hfills, hnative_prefix⟩ := hnative
            have hfilllen : (alloc.vec.Vec.deref fills).val.length = entries.val.length := by
              simp [alloc.vec.Vec.deref, hfills]
            have hfill_wf : ∀ fill ∈ (alloc.vec.Vec.deref fills).val, FillTermWF fill := by
              intro fill hfill
              have hm : fill ∈ entries.val.map conservation.OrderFeeOccurrence.fill := by
                simpa [alloc.vec.Vec.deref, hfills] using hfill
              obtain ⟨entry, hentrymem, rfl⟩ := List.mem_map.mp hm
              exact (hprefix_wf entry hentrymem).1
            have hfill_limbs : ∀ fill ∈ (alloc.vec.Vec.deref fills).val,
                qLimbs fill.qty ≤ B ∧ qLimbs fill.yes_price ≤ B := by
              intro fill hfill
              have hm : fill ∈ entries.val.map conservation.OrderFeeOccurrence.fill := by
                simpa [alloc.vec.Vec.deref, hfills] using hfill
              obtain ⟨entry, hentrymem, rfl⟩ := List.mem_map.mp hm
              exact ⟨(hprefix_limbs entry hentrymem).1, (hprefix_limbs entry hentrymem).2.1⟩
            obtain ⟨evaluated_fees, hevaluation, hfees⟩ := exists_ok_of_spec
              (eval_cumulative_cap_order_fees_bounded term.rate term.rounding term.quantum true
                (alloc.vec.Vec.deref fills) term.full_payout B hrate hquantum hfull hfill_wf
                (by omega) hrate_limbs hquantum_limbs hfull_limbs hfill_limbs
                (by simpa [hfilllen] using hcap))
            rw [hevaluation, ok_bind]
            cases evaluated_fees with
            | None => rw [spec_ok]; trivial
            | Some out =>
              dsimp only
              obtain ⟨_, houtlen, houtfees, houtprefix⟩ := hfees
              have hlen_eq : alloc.vec.Vec.len out = Slice.len entries := by
                apply UScalar.eq_of_val_eq
                simpa [alloc.vec.Vec.len, Slice.len] using houtlen.trans hfilllen
              simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              have hlastout : last.val < out.val.length := by omega
              rw [alloc.vec.Vec.index_slice_index,
                eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec out last (by
                  simpa [alloc.vec.Vec.length] using hlastout))]
              simp only [ok_bind]
              have hfee := houtfees _ (List.getElem_mem hlastout)
              have hfeelimbs : qLimbs (out.val[last.val]'hlastout) ≤
                  (entries.val.length + 1) * (6 * B + 2) + 3 * B + 2 := by
                simpa [hfilllen] using hfee.2.2.2
              apply WP.spec_bind (q_neg_spec (out.val[last.val]'hlastout) hfee.1)
              intro evaluated ⟨hevaluated, hevaluated_wf, hevaluated_limbs⟩
              apply WP.spec_bind (q_sub_spec posting.amount evaluated hposted hevaluated_wf (by omega))
              intro residual ⟨hresidual, hresidual_wf, _⟩
              apply WP.spec_bind (q_is_zero_spec residual hresidual_wf)
              intro zero hzero
              by_cases hzerot : zero = true
              · rw [ite_eq_left hzerot, spec_ok]
                refine {
                  nonempty := hnonempty
                  term_identity := htid
                  occurrence_identity := by simpa [hlastv] using hpid
                  posting_identity := by simpa [hlastv] using hequal.mp hequalt
                  native_prefix := hnative_prefix
                  checked_wf := hevaluated_wf
                  checked_value := (sub_eq_zero.mp (hresidual.symm.trans (hzero.mp hzerot))).symm
                  evaluated := ?_
                }
                refine ⟨fills, out, hfills, hevaluation, ?_, ?_⟩
                · refine ⟨by simpa [alloc.vec.Vec.deref] using houtlen, ?_, ?_⟩
                  · intro fee hmem
                    exact ⟨(houtfees fee hmem).1, (houtfees fee hmem).2.1,
                      (houtfees fee hmem).2.2.1⟩
                  · simpa [alloc.vec.Vec.deref] using houtprefix
                · have hget : out.val.getD (entries.val.length - 1) .Zero =
                      out.val[last.val]'hlastout := by
                    rw [← hlastv]
                    exact List.getD_eq_getElem _ _ hlastout
                  rw [hget]
                  exact hevaluated
              · rw [ite_eq_right hzerot]
                apply WP.spec_bind (q_abs_spec residual hresidual_wf)
                intro _ _
                rw [spec_ok]
                trivial
        · rw [ite_eq_right hequalt, spec_ok]
          trivial
      · simp [hpid, PostingSpec]
  · simp [htid, PostingSpec]

/-- An actual `Established` result entails the ordered native prefix and exact
published last-fee application; no acceptance or correct-fee premise is hidden
inside the numeric representation and capacity assumptions. -/
theorem check_cumulative_fee_posting_established (posting : conservation.TermPosting)
    (entries : Slice conservation.OrderFeeOccurrence) (term : conservation.CumulativeFeeTerm)
    (B : Nat) (hposted : QWF posting.amount)
    (hprefix_wf : ∀ entry ∈ entries.val, OccurrenceWF entry)
    (hrate : QWF term.rate) (hquantum : PosQWF term.quantum)
    (hfull : QWF term.full_payout) (hresources : Resources posting entries term B)
    (checked : num.Q)
    (hchecked : conservation.check_cumulative_fee_posting posting entries term =
      ok (.Established checked)) :
    AcceptedPosting posting entries term hquantum false checked := by
  have hspec := check_cumulative_fee_posting_spec posting entries term B hposted hprefix_wf
    hrate hquantum hfull hresources
  rw [hchecked, spec_ok] at hspec
  exact hspec

/-- An actual `Established` result entails the ordered native prefix and exact
published last-fee application; no acceptance or correct-fee premise is hidden
inside the numeric representation and capacity assumptions. -/
theorem check_cumulative_fee_posting_per_price_established (posting : conservation.TermPosting)
    (entries : Slice conservation.OrderFeeOccurrence) (term : conservation.CumulativeFeeTerm)
    (B : Nat) (hposted : QWF posting.amount)
    (hprefix_wf : ∀ entry ∈ entries.val, OccurrenceWF entry)
    (hrate : QWF term.rate) (hquantum : PosQWF term.quantum)
    (hfull : QWF term.full_payout) (hresources : Resources posting entries term B)
    (checked : num.Q)
    (hchecked : conservation.check_cumulative_fee_posting_per_price posting entries term =
      ok (.Established checked)) :
    AcceptedPosting posting entries term hquantum true checked := by
  have hspec := check_cumulative_fee_posting_per_price_spec posting entries term B hposted hprefix_wf
    hrate hquantum hfull hresources
  rw [hchecked, spec_ok] at hspec
  exact hspec

end SemArb.OrderFeeConservation
