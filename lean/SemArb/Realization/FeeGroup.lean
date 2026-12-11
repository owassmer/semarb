import SemArb.Realization.FeePosting

/-! A complete native assessment can establish aggregate cash even when the source does not
order its simultaneous fills. This certificate is restricted to a proved order-invariant case
of the existing capped accumulator. It establishes no individual allocation or earlier release. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace SemArb.Realization.FeeGroup

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.Conservation
open SemArb.Realization.Funding SemArb.Realization.FeePosting
open SemArb.World.FeeAccumulator

abbrev Quantum := SemArb.World.Quantum

def ComponentAdmissible (balance : Quantum) (component : ℚ × ℚ) : Prop :=
  0 ≤ component.1 ∧ 0 ≤ component.2 ∧ component.2 < balance.val ∧
    (component.2 = 0 ∨ balance.val ≤ component.1 + component.2)

def componentStep (balance : Quantum) (accumulated : ℚ) (component : ℚ × ℚ) : ℚ × ℚ :=
  let rebate := min (SemArb.World.Rounding.down.apply balance (accumulated + component.2))
    (SemArb.World.Rounding.down.apply balance (component.1 + component.2))
  (accumulated + component.2 - rebate, component.1 + component.2 - rebate)

def componentTrace (balance : Quantum) (components : List (ℚ × ℚ)) : ℚ × ℚ :=
  components.foldl (fun state component =>
    let step := componentStep balance state.1 component
    (step.1, state.2 + step.2)) (0, 0)

theorem roundDown_eq_zero_of_nonneg_lt (balance : Quantum) (value : ℚ)
    (hzero : 0 ≤ value) (hlt : value < balance.val) :
    SemArb.World.Rounding.down.apply balance value = 0 := by
  have hfloor : ⌊value / balance.val⌋ = (0 : ℤ) := Int.floor_eq_iff.mpr
    ⟨by simpa using div_nonneg hzero balance.pos.le,
     by simpa using (div_lt_one balance.pos).mpr hlt⟩
  simp [SemArb.World.Rounding.apply, SemArb.World.Rounding.steps, hfloor]

theorem roundDown_le_quantum_of_lt_twice (balance : Quantum) (value : ℚ)
    (hlt : value < 2 * balance.val) :
    SemArb.World.Rounding.down.apply balance value ≤ balance.val := by
  have hfloor := Int.floor_le (value / balance.val)
  have hdiv : value / balance.val < 2 := (div_lt_iff₀ balance.pos).mpr hlt
  have hcast : (⌊value / balance.val⌋ : ℤ) < (2 : ℚ) := lt_of_le_of_lt hfloor hdiv
  have hint : ⌊value / balance.val⌋ ≤ (1 : ℤ) := by
    have : ⌊value / balance.val⌋ < (2 : ℤ) := by exact_mod_cast hcast
    omega
  have hcast' : ((⌊value / balance.val⌋ : ℤ) : ℚ) ≤ 1 := by exact_mod_cast hint
  simpa [SemArb.World.Rounding.apply, SemArb.World.Rounding.steps] using
    mul_le_mul_of_nonneg_left hcast' balance.pos.le

/-- Under the checked member condition, an incoming sub-quantum carry can use every available
whole quantum. The nonnegative-charge cap is still present in the executable transition. -/
theorem rebate_cap_does_not_bind (balance : Quantum) (accumulated : ℚ)
    (component : ℚ × ℚ) (ha0 : 0 ≤ accumulated) (ha : accumulated < balance.val)
    (hc : ComponentAdmissible balance component) :
    min (SemArb.World.Rounding.down.apply balance (accumulated + component.2))
      (SemArb.World.Rounding.down.apply balance (component.1 + component.2)) =
      SemArb.World.Rounding.down.apply balance (accumulated + component.2) := by
  apply min_eq_left
  rcases hc.2.2.2 with hzero | hlarge
  · rw [hzero, add_zero, add_zero, roundDown_eq_zero_of_nonneg_lt balance accumulated ha0 ha]
    exact roundDown_nonneg balance hc.1
  · have hfirst := roundDown_le_quantum_of_lt_twice balance (accumulated + component.2)
      (by linarith [hc.2.2.1])
    have hgrid : OnGrid balance balance.val := ⟨1, by simp⟩
    exact le_trans hfirst (hgrid.le_roundDown hlarge)

theorem component_step_carry (balance : Quantum) (accumulated : ℚ)
    (component : ℚ × ℚ) (ha0 : 0 ≤ accumulated) (ha : accumulated < balance.val)
    (hc : ComponentAdmissible balance component) :
    0 ≤ (componentStep balance accumulated component).1 ∧
      (componentStep balance accumulated component).1 < balance.val := by
  simp only [componentStep, rebate_cap_does_not_bind balance accumulated component ha0 ha hc]
  exact ⟨sub_nonneg.mpr (SemArb.World.Rounding.down_within balance _),
    roundDown_remainder_lt balance _⟩

theorem trace_append (balance : Quantum) (components : List (ℚ × ℚ)) (last : ℚ × ℚ) :
    componentTrace balance (components ++ [last]) =
      let step := componentStep balance (componentTrace balance components).1 last
      (step.1, (componentTrace balance components).2 + step.2) := by
  simp [componentTrace, List.foldl_append]

theorem component_trace_invariant (balance : Quantum) (components : List (ℚ × ℚ))
    (hadmissible : ∀ component ∈ components, ComponentAdmissible balance component) :
    0 ≤ (componentTrace balance components).1 ∧
      (componentTrace balance components).1 < balance.val ∧
      (componentTrace balance components).2 =
        (components.map Prod.fst).sum + (componentTrace balance components).1 ∧
      OnGrid balance ((components.map Prod.snd).sum - (componentTrace balance components).1) := by
  induction components using List.reverseRecOn with
  | nil =>
    change 0 ≤ (0 : ℚ) ∧ 0 < balance.val ∧ (0 : ℚ) = 0 + 0 ∧ OnGrid balance (0 - 0)
    exact ⟨le_refl 0, balance.pos, by ring, by simpa using onGrid_zero balance⟩
  | append_singleton prior last ih =>
    have hp : ∀ component ∈ prior, ComponentAdmissible balance component :=
      fun component h => hadmissible component (List.mem_append_left _ h)
    have hl := hadmissible last (by simp)
    obtain ⟨ha0, halt, htotal, hgrid⟩ := ih hp
    have hnext := component_step_carry balance (componentTrace balance prior).1 last ha0 halt hl
    have hrebate := rebate_cap_does_not_bind balance (componentTrace balance prior).1 last ha0 halt hl
    rw [trace_append]
    refine ⟨hnext.1, hnext.2, ?_, ?_⟩
    · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, add_zero, componentStep, htotal]
      ring
    · have hb := onGrid_round balance SemArb.World.Rounding.down
        ((componentTrace balance prior).1 + last.2)
      have heq : ((prior ++ [last]).map Prod.snd).sum -
          (componentStep balance (componentTrace balance prior).1 last).1 =
          ((prior.map Prod.snd).sum - (componentTrace balance prior).1) +
            SemArb.World.Rounding.down.apply balance ((componentTrace balance prior).1 + last.2) := by
        simp only [componentStep, hrebate, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero]
        ring
      rw [heq]
      exact hgrid.add hb

theorem unique_remainder (balance : Quantum) (total remainder : ℚ)
    (hzero : 0 ≤ remainder) (hlt : remainder < balance.val)
    (hgrid : OnGrid balance (total - remainder)) :
    remainder = total - SemArb.World.Rounding.down.apply balance total := by
  obtain ⟨integer, heq⟩ := hgrid
  have hfloor : ⌊total / balance.val⌋ = integer := Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ balance.pos).mpr (by linarith),
     (div_lt_iff₀ balance.pos).mpr (by nlinarith)⟩
  simp only [SemArb.World.Rounding.apply, SemArb.World.Rounding.steps, hfloor]
  nlinarith

def aggregate (balance : Quantum) (components : List (ℚ × ℚ)) : ℚ :=
  (components.map Prod.fst).sum + ((components.map Prod.snd).sum -
    SemArb.World.Rounding.down.apply balance (components.map Prod.snd).sum)

/-- Exact total of every sequence accepted by the member qualification. -/
theorem component_trace_total (balance : Quantum) (components : List (ℚ × ℚ))
    (hadmissible : ∀ component ∈ components, ComponentAdmissible balance component) :
    (componentTrace balance components).2 = aggregate balance components := by
  obtain ⟨hzero, hlt, htotal, hgrid⟩ := component_trace_invariant balance components hadmissible
  rw [htotal, unique_remainder balance _ _ hzero hlt hgrid]
  rfl

/-- The group theorem quantifies over all permutations. It chooses no native fill order. -/
theorem component_trace_permutation (balance : Quantum) (left right : List (ℚ × ℚ))
    (hperm : left.Perm right)
    (hadmissible : ∀ component ∈ left, ComponentAdmissible balance component) :
    (componentTrace balance left).2 = (componentTrace balance right).2 := by
  rw [component_trace_total balance left hadmissible,
    component_trace_total balance right (fun component h => hadmissible component (hperm.mem_iff.mpr h))]
  unfold aggregate
  rw [(hperm.map Prod.fst).sum_eq, (hperm.map Prod.snd).sum_eq]

def sourceComponents (balancePrecision : num.PosQ) (fullPayout : num.Q)
    (term : fees.AccumulatorFillTerm) : ℚ × ℚ :=
  accumulatorComponents (absQ term.rate) (absRounding term.trade_rounding)
    (absPosQ term.trade_quantum) (absPosQ balancePrecision) (absQ fullPayout)
    (absQ term.fill.qty) (absQ term.fill.yes_price) (absQ term.fill.outlay_price)

def MemberDomain (balancePrecision : num.PosQ) (fullPayout : num.Q)
    (term : fees.AccumulatorFillTerm) : Prop :=
  (0 < absQ fullPayout ∧ AccumulatorTermDomain term (absQ fullPayout)) ∧
    ((sourceComponents balancePrecision fullPayout term).2 = 0 ∨
      absPosQ balancePrecision ≤ (sourceComponents balancePrecision fullPayout term).1 +
        (sourceComponents balancePrecision fullPayout term).2)

theorem source_components_admissible (term : fees.AccumulatorFillTerm)
    (balancePrecision : num.PosQ) (fullPayout : num.Q)
    (ht : AccumulatorFillWF term) (hb : PosQWF balancePrecision)
    (hd : MemberDomain balancePrecision fullPayout term) :
    ComponentAdmissible (absQuantum balancePrecision hb)
      (sourceComponents balancePrecision fullPayout term) := by
  have hraw : 0 ≤ quadRaw (absQ term.rate) (absQ term.fill.qty)
      (absQ term.fill.yes_price) (absQ fullPayout) :=
    quadRaw_nonneg hd.1.2.1 hd.1.2.2.2.1 hd.1.2.2.2.2.1 hd.1.2.2.2.2.2.1 hd.1.1
  have htrade := rounding_apply_nonneg (absRounding term.trade_rounding)
    (absQuantum term.trade_quantum ht.2.1) hraw
  have halign := SemArb.World.Rounding.up_covers (absQuantum balancePrecision hb)
    (absQ term.fill.qty * absQ term.fill.outlay_price +
      roundFee (absRounding term.trade_rounding) (absPosQ term.trade_quantum)
        (quadRaw (absQ term.rate) (absQ term.fill.qty) (absQ term.fill.yes_price) (absQ fullPayout)))
  have hupper := roundUp_lt_add (absQuantum balancePrecision hb)
    (absQ term.fill.qty * absQ term.fill.outlay_price +
      roundFee (absRounding term.trade_rounding) (absPosQ term.trade_quantum)
        (quadRaw (absQ term.rate) (absQ term.fill.qty) (absQ term.fill.yes_price) (absQ fullPayout)))
  refine ⟨?_, ?_, ?_, hd.2⟩
  · simpa [sourceComponents, accumulatorComponents, roundFee, SemArb.World.Rounding.apply,
      absQuantum] using htrade
  · dsimp [sourceComponents, accumulatorComponents]
    simpa [roundFee, SemArb.World.Rounding.apply, absQuantum] using sub_nonneg.mpr halign
  · dsimp [sourceComponents, accumulatorComponents]
    have : SemArb.World.Rounding.up.apply (absQuantum balancePrecision hb)
        (absQ term.fill.qty * absQ term.fill.outlay_price +
          roundFee (absRounding term.trade_rounding) (absPosQ term.trade_quantum)
            (quadRaw (absQ term.rate) (absQ term.fill.qty) (absQ term.fill.yes_price) (absQ fullPayout))) -
        (absQ term.fill.qty * absQ term.fill.outlay_price +
          roundFee (absRounding term.trade_rounding) (absPosQ term.trade_quantum)
            (quadRaw (absQ term.rate) (absQ term.fill.qty) (absQ term.fill.yes_price) (absQ fullPayout))) <
        (absQuantum balancePrecision hb).val := by linarith
    simpa [roundFee, SemArb.World.Rounding.apply, absQuantum] using this

/-- The qualification is checked on the same components consumed by the ordered evaluator. -/
theorem group_member_components_spec (term : fees.AccumulatorFillTerm)
    (balancePrecision : num.PosQ) (fullPayout : num.Q) (B : Nat)
    (htwf : AccumulatorFillWF term) (hbwf : PosQWF balancePrecision)
    (hfwf : QWF fullPayout) (htb : AccumulatorFillBounds term B)
    (hbb : posQLimbs balancePrecision ≤ B) (hfb : qLimbs fullPayout ≤ B)
    (hcap : 128 * B + 256 < Usize.max) :
    fee_group.group_member_components term balancePrecision fullPayout ⦃ output =>
      match output with
      | .None => ¬ MemberDomain balancePrecision fullPayout term
      | .Some result => MemberDomain balancePrecision fullPayout term ∧
          QWF result.1 ∧ QWF result.2 ∧ qLimbs result.1 ≤ 8 * B + 3 ∧
          qLimbs result.2 ≤ 22 * B + 11 ∧
          (absQ result.1, absQ result.2) = sourceComponents balancePrecision fullPayout term ⦄ := by
  unfold fee_group.group_member_components
  apply WP.spec_bind (accumulator_fill_components_spec term balancePrecision fullPayout B
    htwf hbwf hfwf htb hbb hfb hcap)
  intro components hcomponents
  cases components with
  | None =>
    rw [spec_ok]
    intro (h : MemberDomain balancePrecision fullPayout term)
    exact hcomponents h.1
  | Some components =>
    rcases components with ⟨trade, rounding⟩
    obtain ⟨hdomain, htw, hrw, htl, hrl, hvalues⟩ := hcomponents
    dsimp only at htw hrw htl hrl hvalues
    change (absQ trade, absQ rounding) = sourceComponents balancePrecision fullPayout term at hvalues
    have htval := congrArg Prod.fst hvalues
    have hrval := congrArg Prod.snd hvalues
    dsimp only at htval hrval
    apply WP.spec_bind (q_is_zero_spec rounding hrw)
    intro zero hzero
    by_cases hz : zero = true
    · rw [ite_eq_left hz, spec_ok]
      exact ⟨⟨hdomain, Or.inl (hrval.symm.trans (hzero.mp hz))⟩, htw, hrw, htl, hrl, hvalues⟩
    · rw [ite_eq_right hz]
      apply WP.spec_bind (q_add_spec trade rounding htw hrw (by omega))
      intro gross ⟨hgross, hgw, hgl⟩
      apply WP.spec_bind (posQ_to_q_spec balancePrecision hbwf)
      intro balance ⟨hbalance, hbw, hbl⟩
      apply WP.spec_bind (q_compare_spec gross balance hgw hbw (by omega))
      intro compared hcompared
      cases compared with
      | Less =>
        simp only [ok_bind, ite_true, spec_ok]
        intro hdomain'
        rcases hdomain'.2 with hrzero | hlarge
        · exact hz (hzero.mpr (hrval.trans hrzero))
        · simp only [cmpRel] at hcompared
          rw [hgross, hbalance, htval, hrval] at hcompared
          exact not_lt_of_ge hlarge hcompared
      | Equal =>
        simp only [ok_bind, Bool.false_eq_true, ite_false, spec_ok]
        refine ⟨⟨hdomain, Or.inr ?_⟩, htw, hrw, htl, hrl, hvalues⟩
        simp only [cmpRel] at hcompared
        rw [hgross, hbalance, htval, hrval] at hcompared
        exact le_of_eq hcompared.symm
      | Greater =>
        simp only [ok_bind, Bool.false_eq_true, ite_false, spec_ok]
        refine ⟨⟨hdomain, Or.inr ?_⟩, htw, hrw, htl, hrl, hvalues⟩
        simp only [cmpRel] at hcompared
        rw [hgross, hbalance, htval, hrval] at hcompared
        exact le_of_lt hcompared

theorem source_step_eq_component (balancePrecision : num.PosQ) (fullPayout : num.Q)
    (term : fees.AccumulatorFillTerm) (hb : PosQWF balancePrecision) (carry : ℚ) :
    componentStep (absQuantum balancePrecision hb) carry (sourceComponents balancePrecision fullPayout term) =
      accumulatorStep (absQ term.rate) (absRounding term.trade_rounding)
        (absPosQ term.trade_quantum) (absPosQ balancePrecision) (absQ fullPayout) carry
        (absQ term.fill.qty) (absQ term.fill.yes_price) (absQ term.fill.outlay_price) := by
  rfl

theorem source_trace_components (balancePrecision : num.PosQ) (fullPayout : num.Q)
    (fills : List fees.AccumulatorFillTerm) (hb : PosQWF balancePrecision) :
    ((accumulatorTrace (absPosQ balancePrecision) (absQ fullPayout) fills).1,
      (accumulatorTrace (absPosQ balancePrecision) (absQ fullPayout) fills).2.sum) =
      componentTrace (absQuantum balancePrecision hb)
        (fills.map (sourceComponents balancePrecision fullPayout)) := by
  induction fills using List.reverseRecOn with
  | nil => rfl
  | append_singleton prior last ih =>
    have hfst := congrArg Prod.fst ih
    have hsnd := congrArg Prod.snd ih
    have happ : accumulatorTrace (absPosQ balancePrecision) (absQ fullPayout) (prior ++ [last]) =
        let step := accumulatorStep (absQ last.rate) (absRounding last.trade_rounding)
          (absPosQ last.trade_quantum) (absPosQ balancePrecision) (absQ fullPayout)
          (accumulatorTrace (absPosQ balancePrecision) (absQ fullPayout) prior).1
          (absQ last.fill.qty) (absQ last.fill.yes_price) (absQ last.fill.outlay_price)
        (step.1, (accumulatorTrace (absPosQ balancePrecision) (absQ fullPayout) prior).2 ++ [step.2]) := by
      simp [accumulatorTrace, List.foldl_append]
    rw [happ, List.map_append, List.map_singleton, trace_append]
    dsimp only at hfst hsnd ⊢
    rw [← hfst, ← hsnd, source_step_eq_component]
    simp

def GroupDomain (balancePrecision : num.PosQ) (fullPayout : num.Q)
    (fills : List fees.AccumulatorFillTerm) : Prop :=
  0 < absQ fullPayout ∧ ∀ term ∈ fills, MemberDomain balancePrecision fullPayout term

/-- Every allowed ordering has exactly the certified aggregate, while its individual charges
may differ. The same original terms enter the ordered evaluator and the aggregate expression. -/
theorem source_trace_total (balancePrecision : num.PosQ) (fullPayout : num.Q)
    (fills : List fees.AccumulatorFillTerm) (hb : PosQWF balancePrecision)
    (hterms : ∀ term ∈ fills, AccumulatorFillWF term)
    (hdomain : GroupDomain balancePrecision fullPayout fills) :
    (accumulatorTrace (absPosQ balancePrecision) (absQ fullPayout) fills).2.sum =
      aggregate (absQuantum balancePrecision hb) (fills.map (sourceComponents balancePrecision fullPayout)) := by
  have htrace := congrArg Prod.snd (source_trace_components balancePrecision fullPayout fills hb)
  dsimp only at htrace
  rw [htrace]
  apply component_trace_total
  intro component hcomponent
  obtain ⟨term, ht, rfl⟩ := List.mem_map.mp hcomponent
  exact source_components_admissible term balancePrecision fullPayout (hterms _ ht) hb (hdomain.2 _ ht)

theorem source_trace_permutation (balancePrecision : num.PosQ) (fullPayout : num.Q)
    (left right : List fees.AccumulatorFillTerm) (hb : PosQWF balancePrecision)
    (hterms : ∀ term ∈ left, AccumulatorFillWF term)
    (hdomain : GroupDomain balancePrecision fullPayout left) (hperm : left.Perm right) :
    (accumulatorTrace (absPosQ balancePrecision) (absQ fullPayout) left).2.sum =
      (accumulatorTrace (absPosQ balancePrecision) (absQ fullPayout) right).2.sum := by
  have hrwf : ∀ term ∈ right, AccumulatorFillWF term := fun term ht => hterms term (hperm.mem_iff.mpr ht)
  have hrd : GroupDomain balancePrecision fullPayout right :=
    ⟨hdomain.1, fun term ht => hdomain.2 term (hperm.mem_iff.mpr ht)⟩
  rw [source_trace_total balancePrecision fullPayout left hb hterms hdomain,
    source_trace_total balancePrecision fullPayout right hb hrwf hrd]
  unfold aggregate
  rw [((hperm.map (sourceComponents balancePrecision fullPayout)).map Prod.fst).sum_eq,
    ((hperm.map (sourceComponents balancePrecision fullPayout)).map Prod.snd).sum_eq]

def groupSumBound (B n : Nat) : Nat := n * (32 * B + 32)
def groupOutputBound (B n : Nat) : Nat := 3 * groupSumBound B n + 2 * B + 4

def groupValue (balancePrecision : num.PosQ) (fullPayout : num.Q)
    (fills : List fees.AccumulatorFillTerm) : ℚ :=
  let trade := (fills.map fun term => (sourceComponents balancePrecision fullPayout term).1).sum
  let rounding := (fills.map fun term => (sourceComponents balancePrecision fullPayout term).2).sum
  trade + (rounding - roundFee .down (absPosQ balancePrecision) rounding)

/-- Complete actual scan of all native components. Bounds grow linearly with the retained
member count and concern representation storage, never financial admissibility. -/
theorem accumulator_group_total_spec (fills : Slice fees.AccumulatorFillTerm)
    (balancePrecision : num.PosQ) (fullPayout : num.Q) (B : Nat)
    (hterms : ∀ term ∈ fills.val, AccumulatorFillWF term)
    (hbounds : ∀ term ∈ fills.val, AccumulatorFillBounds term B)
    (hb : PosQWF balancePrecision) (hf : QWF fullPayout)
    (hbb : posQLimbs balancePrecision ≤ B) (hfb : qLimbs fullPayout ≤ B)
    (hlen : fills.val.length < Usize.max)
    (hcap : 8 * groupSumBound B (fills.val.length + 1) + 128 * B + 256 < Usize.max) :
    fee_group.accumulator_group_total fills balancePrecision fullPayout ⦃ result =>
      match result with
      | .None => ¬ GroupDomain balancePrecision fullPayout fills.val
      | .Some total => GroupDomain balancePrecision fullPayout fills.val ∧ QWF total ∧
          qLimbs total ≤ groupOutputBound B fills.val.length ∧
          absQ total = groupValue balancePrecision fullPayout fills.val ⦄ := by
  unfold fee_group.accumulator_group_total
  apply WP.spec_bind (q_is_positive_spec fullPayout hf)
  intro positive hpositive
  by_cases hp : positive = true
  · rw [ite_eq_left hp]
    have hfp := hpositive.mp hp
    apply WP.spec_bind q_zero_spec
    intro zero ⟨hz, hzwf, hzlimbs⟩
    unfold fee_group.accumulator_group_total_loop
    apply loop.spec_decr_nat
      (measure := fun st : num.Q × num.Q × Std.Usize => fills.val.length - st.2.2.val)
      (inv := fun st : num.Q × num.Q × Std.Usize => st.2.2.val ≤ fills.val.length ∧
        QWF st.1 ∧ QWF st.2.1 ∧
        qLimbs st.1 ≤ groupSumBound B st.2.2.val ∧ qLimbs st.2.1 ≤ groupSumBound B st.2.2.val ∧
        absQ st.1 = ((fills.val.take st.2.2.val).map fun term => (sourceComponents balancePrecision fullPayout term).1).sum ∧
        absQ st.2.1 = ((fills.val.take st.2.2.val).map fun term => (sourceComponents balancePrecision fullPayout term).2).sum ∧
        ∀ term ∈ fills.val.take st.2.2.val, MemberDomain balancePrecision fullPayout term)
    · rintro ⟨tradeTotal, roundingTotal, index⟩ ⟨hile, htwf, hrwf, htl, hrl, htv, hrv, hprior⟩
      dsimp only at *
      have hlimit : groupSumBound B index.val ≤ groupSumBound B (fills.val.length + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      unfold fee_group.accumulator_group_total_loop.body
      by_cases hi : index < Slice.len fills
      · rw [ite_eq_left hi]
        have hit : index.val < fills.val.length := by simpa [Slice.len] using hi
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec fills index hit)]
        simp only [ok_bind]
        let term := fills.val[index.val]'hit
        apply WP.spec_bind (group_member_components_spec term balancePrecision fullPayout B
          (hterms term (List.getElem_mem hit)) hb hf (hbounds term (List.getElem_mem hit)) hbb hfb (by omega))
        intro member hmember
        cases member with
        | None =>
          rw [spec_ok]
          exact fun h => hmember (h.2 term (List.getElem_mem hit))
        | Some component =>
          rcases component with ⟨trade, rounding⟩
          obtain ⟨hd, htradeWf, hroundWf, htradeBound, hroundBound, hvalues⟩ := hmember
          dsimp only at htradeWf hroundWf htradeBound hroundBound hvalues
          apply WP.spec_bind (q_add_spec tradeTotal trade htwf htradeWf (by omega))
          intro nextTrade ⟨hntv, hntwf, hntl⟩
          apply WP.spec_bind (q_add_spec roundingTotal rounding hrwf hroundWf (by omega))
          intro nextRounding ⟨hnrv, hnrwf, hnrl⟩
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
          intro nextIndex hnext
          have hnextv : nextIndex.val = index.val + 1 := by simpa using hnext
          have htradeValue := congrArg Prod.fst hvalues
          have hroundValue := congrArg Prod.snd hvalues
          dsimp only at htradeValue hroundValue
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, hntwf, hnrwf, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
          · dsimp only [groupSumBound] at htl ⊢
            rw [hnextv, Nat.add_mul, Nat.one_mul]
            omega
          · dsimp only [groupSumBound] at hrl ⊢
            rw [hnextv, Nat.add_mul, Nat.one_mul]
            omega
          · rw [hnextv, List.take_succ_eq_append_getElem hit]
            simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
            rw [hntv, htv, htradeValue]
          · rw [hnextv, List.take_succ_eq_append_getElem hit]
            simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
            rw [hnrv, hrv, hroundValue]
          · rw [hnextv, List.take_succ_eq_append_getElem hit]
            intro t ht
            rcases List.mem_append.mp ht with hold | hlast
            · exact hprior t hold
            · have : t = term := List.mem_singleton.mp hlast
              subst t
              exact hd
      · rw [ite_eq_right hi]
        have hieq : index.val = fills.val.length := by
          have : ¬ index.val < fills.val.length := by simpa [Slice.len] using hi
          omega
        apply WP.spec_bind (rounding_apply_spec .Down balancePrecision roundingTotal hb hrwf (by omega))
        intro rebate ⟨hrebate, hrebateWf, hrebateBound⟩
        apply WP.spec_bind (q_sub_spec roundingTotal rebate hrwf hrebateWf (by omega))
        intro remaining ⟨hremaining, hremainingWf, hremainingBound⟩
        apply WP.spec_bind (q_add_spec tradeTotal remaining htwf hremainingWf (by omega))
        intro total ⟨htotal, htotalWf, htotalBound⟩
        rw [spec_ok]
        refine ⟨⟨hfp, by simpa [hieq] using hprior⟩, htotalWf, ?_, ?_⟩
        · dsimp only [groupOutputBound]
          rw [hieq] at htl hrl
          omega
        · rw [htotal, hremaining, hrebate, htv, hrv, hieq]
          simp [groupValue, roundFee, SemArb.World.Rounding.apply, absRounding, absQuantum]
    · exact ⟨by simp, hzwf, hzwf, by simp [hzlimbs, groupSumBound],
        by simp [hzlimbs, groupSumBound], by simp [hz], by simp [hz], by simp⟩
  · rw [ite_eq_right hp, spec_ok]
    exact fun h => hp (hpositive.mpr h.1)


/-- Complete group cash requires a valid permutation-invariant source domain, nonnegative
native charges and the exact aggregate. This proposition intentionally omits their allocation. -/
def GroupPostingSpec (balancePrecision : num.PosQ) (fullPayout : num.Q)
    (fills : List fees.AccumulatorFillTerm) (charged : List num.Q) :
    certificate.Verdict num.Q → Prop
  | .Rejected reason =>
      (reason = .DimensionMismatch ∧ fills.length ≠ charged.length) ∨
      (reason = .InvalidFeeSchedule ∧ fills.length = charged.length ∧
        ¬ (GroupDomain balancePrecision fullPayout fills ∧ ∀ q ∈ charged, 0 ≤ absQ q))
  | result => fills.length = charged.length ∧ GroupDomain balancePrecision fullPayout fills ∧
      (∀ q ∈ charged, 0 ≤ absQ q) ∧
      AmountComparisonSpec .Cash (groupValue balancePrecision fullPayout fills)
        (charged.map absQ).sum result

structure GroupResources (fills : Slice fees.AccumulatorFillTerm)
    (balancePrecision : num.PosQ) (fullPayout : num.Q) (charged : Slice num.Q) (B : Nat) : Prop where
  fillsWF : ∀ term ∈ fills.val, AccumulatorFillWF term
  fillBounds : ∀ term ∈ fills.val, AccumulatorFillBounds term B
  balanceWF : PosQWF balancePrecision
  payoutWF : QWF fullPayout
  balanceBound : posQLimbs balancePrecision ≤ B
  payoutBound : qLimbs fullPayout ≤ B
  fillsLength : fills.val.length < Usize.max
  chargedWF : ∀ q ∈ charged.val, QWF q
  chargedCapacity : SumResources charged B
  groupCapacity : 8 * groupSumBound B (fills.val.length + 1) + 128 * B + 256 < Usize.max
  comparisonCapacity : 2 * (groupOutputBound B fills.val.length + charged.val.length * (B + 1)) + 4 < Usize.max

/-- The actual extracted checker scans every charge, derives the source total itself and
returns the signed comparison's exact positive residual when the two totals differ. -/
theorem check_accumulator_group_fee_postings_spec (fills : Slice fees.AccumulatorFillTerm)
    (balancePrecision : num.PosQ) (fullPayout : num.Q) (charged : Slice num.Q) (B : Nat)
    (h : GroupResources fills balancePrecision fullPayout charged B) :
    fee_group.check_accumulator_group_fee_postings fills balancePrecision fullPayout charged
      ⦃ result => GroupPostingSpec balancePrecision fullPayout fills.val charged.val result ⦄ := by
  unfold fee_group.check_accumulator_group_fee_postings
  by_cases hsize : Slice.len fills = Slice.len charged
  · simp only [hsize, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hshape : fills.val.length = charged.val.length := by
      simpa [Slice.len] using congrArg UScalar.val hsize
    unfold fee_group.check_accumulator_group_fee_postings_loop
    apply loop.spec_decr_nat
      (measure := fun index : Std.Usize => charged.val.length - index.val)
      (inv := fun index : Std.Usize => index.val ≤ charged.val.length ∧
        ∀ q ∈ charged.val.take index.val, 0 ≤ absQ q)
    · intro index ⟨hile, hprior⟩
      unfold fee_group.check_accumulator_group_fee_postings_loop.body
      by_cases hi : index < Slice.len charged
      · rw [ite_eq_left hi]
        have hit : index.val < charged.val.length := by simpa [Slice.len] using hi
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec charged index hit)]
        simp only [ok_bind]
        apply WP.spec_bind (q_is_negative_spec (charged.val[index.val]'hit)
          (h.chargedWF _ (List.getElem_mem hit)))
        intro negative hnegative
        by_cases hn : negative = true
        · rw [ite_eq_left hn, spec_ok]
          refine Or.inr ⟨rfl, hshape, ?_⟩
          intro hall
          exact (not_lt_of_ge (hall.2 _ (List.getElem_mem hit))) (hnegative.mp hn)
        · rw [ite_eq_right hn]
          have hnonnegative : 0 ≤ absQ (charged.val[index.val]'hit) :=
            le_of_not_gt (fun hlt => hn (hnegative.mpr hlt))
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize)
            (by have := h.chargedCapacity.1; simp; omega))
          intro next hnext
          have hnextv : next.val = index.val + 1 := by simpa using hnext
          rw [spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          rw [hnextv, List.take_succ_eq_append_getElem hit]
          intro q hq
          rcases List.mem_append.mp hq with hprev | hlast
          · exact hprior q hprev
          · have heq : q = charged.val[index.val]'hit := List.mem_singleton.mp hlast
            simpa [heq] using hnonnegative
      · rw [ite_eq_right hi]
        have hieq : index.val = charged.val.length := by
          have : ¬ index.val < charged.val.length := by simpa [Slice.len] using hi
          omega
        have hnonnegative : ∀ q ∈ charged.val, 0 ≤ absQ q := by simpa [hieq] using hprior
        apply WP.spec_bind (accumulator_group_total_spec fills balancePrecision fullPayout B
          h.fillsWF h.fillBounds h.balanceWF h.payoutWF h.balanceBound h.payoutBound
          h.fillsLength h.groupCapacity)
        intro expected hexpected
        cases expected with
        | None =>
          rw [spec_ok]
          exact Or.inr ⟨rfl, hshape, fun hall => hexpected hall.1⟩
        | Some expected =>
          obtain ⟨hdomain, hewf, hebound, hevalue⟩ := hexpected
          apply WP.spec_bind (sum_postings_spec charged B h.chargedWF h.chargedCapacity)
          intro total ⟨htwf, htvalue, htbound⟩
          apply WP.spec_bind (compare_amounts_spec .Cash expected total hewf htwf
            (by have := h.comparisonCapacity; omega))
          intro result hresult
          rw [spec_ok]
          cases result with
          | Established checked => exact ⟨hshape, hdomain, hnonnegative, by simpa [hevalue, htvalue] using hresult⟩
          | Refuted kind loc violation => exact ⟨hshape, hdomain, hnonnegative, by simpa [hevalue, htvalue] using hresult⟩
          | Rejected reason => exact False.elim hresult
    · simp
  · have hne : (Slice.len fills != Slice.len charged) = true := by
      simpa only [bne_iff_ne] using hsize
    rw [ite_eq_left hne, spec_ok]
    refine Or.inl ⟨rfl, ?_⟩
    intro hlength
    apply hsize
    apply UScalar.eq_of_val_eq
    simpa [Slice.len] using hlength

/-- All domain and dimensional failures are included; agreement is only about group cash. -/
theorem check_accumulator_group_fee_postings_iff (fills : Slice fees.AccumulatorFillTerm)
    (balancePrecision : num.PosQ) (fullPayout : num.Q) (charged : Slice num.Q) (B : Nat)
    (h : GroupResources fills balancePrecision fullPayout charged B) :
    (∃ checked, fee_group.check_accumulator_group_fee_postings fills balancePrecision fullPayout charged =
      ok (.Established checked)) ↔
      fills.val.length = charged.val.length ∧ GroupDomain balancePrecision fullPayout fills.val ∧
        (∀ q ∈ charged.val, 0 ≤ absQ q) ∧
        groupValue balancePrecision fullPayout fills.val = (charged.val.map absQ).sum := by
  obtain ⟨result, hresult, hspec⟩ := exists_ok_of_spec
    (check_accumulator_group_fee_postings_spec fills balancePrecision fullPayout charged B h)
  constructor
  · rintro ⟨checked, hchecked⟩
    have heq : result = .Established checked := by simpa using hresult.symm.trans hchecked
    subst result
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.2.2⟩
  · rintro ⟨hshape, hdomain, hnonnegative, htotal⟩
    cases result with
    | Established checked => exact ⟨checked, hresult⟩
    | Refuted kind loc violation =>
      have hzero : absQ violation = 0 := by simpa [htotal] using hspec.2.2.2.2.2.1
      exact False.elim (by have := hspec.2.2.2.2.2.2; linarith)
    | Rejected reason =>
      rcases hspec with hdimension | hinvalid
      · exact False.elim (hdimension.2 hshape)
      · exact False.elim (hinvalid.2.2 ⟨hdomain, hnonnegative⟩)

/-- A changed aggregate gives a positive exact cash residual, not an unspecified rejection. -/
theorem check_accumulator_group_fee_postings_refuted (fills : Slice fees.AccumulatorFillTerm)
    (balancePrecision : num.PosQ) (fullPayout : num.Q) (charged : Slice num.Q) (B : Nat)
    (h : GroupResources fills balancePrecision fullPayout charged B)
    (hshape : fills.val.length = charged.val.length)
    (hdomain : GroupDomain balancePrecision fullPayout fills.val)
    (hnonnegative : ∀ q ∈ charged.val, 0 ≤ absQ q)
    (hne : groupValue balancePrecision fullPayout fills.val ≠ (charged.val.map absQ).sum) :
    ∃ loc violation,
      fee_group.check_accumulator_group_fee_postings fills balancePrecision fullPayout charged =
        ok (.Refuted .CashResidual loc violation) ∧ QWF violation ∧
      absQ violation = |groupValue balancePrecision fullPayout fills.val - (charged.val.map absQ).sum| ∧
      0 < absQ violation := by
  obtain ⟨result, hresult, hspec⟩ := exists_ok_of_spec
    (check_accumulator_group_fee_postings_spec fills balancePrecision fullPayout charged B h)
  cases result with
  | Established checked => exact False.elim (hne hspec.2.2.2.2.2)
  | Refuted kind loc violation =>
    have hkind : kind = .CashResidual := hspec.2.2.2.1
    subst kind
    exact ⟨loc, violation, hresult, hspec.2.2.2.2⟩
  | Rejected reason =>
    rcases hspec with hdimension | hinvalid
    · exact False.elim (hdimension.2 hshape)
    · exact False.elim (hinvalid.2.2 ⟨hdomain, hnonnegative⟩)


/-- An established group returns its exact total and agrees with every admissible native
execution permutation; no particular per-fill allocation follows from this result. -/
theorem check_accumulator_group_fee_postings_permutation (fills : Slice fees.AccumulatorFillTerm)
    (balancePrecision : num.PosQ) (fullPayout : num.Q) (charged : Slice num.Q) (B : Nat)
    (h : GroupResources fills balancePrecision fullPayout charged B)
    (checked : num.Q)
    (hchecked : fee_group.check_accumulator_group_fee_postings fills balancePrecision fullPayout charged =
      ok (.Established checked))
    (permuted : List fees.AccumulatorFillTerm) (hperm : fills.val.Perm permuted) :
    QWF checked ∧ absQ checked = (charged.val.map absQ).sum ∧
      (accumulatorTrace (absPosQ balancePrecision) (absQ fullPayout) permuted).2.sum =
        (charged.val.map absQ).sum := by
  obtain ⟨result, hresult, hspec⟩ := exists_ok_of_spec
    (check_accumulator_group_fee_postings_spec fills balancePrecision fullPayout charged B h)
  have heq : result = .Established checked := by simpa using hresult.symm.trans hchecked
  subst result
  refine ⟨hspec.2.2.2.1, hspec.2.2.2.2.1.trans hspec.2.2.2.2.2, ?_⟩
  rw [← source_trace_permutation balancePrecision fullPayout fills.val permuted
    h.balanceWF h.fillsWF hspec.2.1 hperm,
    source_trace_total balancePrecision fullPayout fills.val h.balanceWF h.fillsWF hspec.2.1]
  have hvalue : aggregate (absQuantum balancePrecision h.balanceWF)
      (fills.val.map (sourceComponents balancePrecision fullPayout)) =
      groupValue balancePrecision fullPayout fills.val := by
    simp [aggregate, groupValue, List.map_map, roundFee, SemArb.World.Rounding.apply,
      absQuantum, Function.comp_def]
  rw [hvalue]
  exact hspec.2.2.2.2.2

end SemArb.Realization.FeeGroup
