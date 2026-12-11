import SemArb.Realization.PolicyPrimitives
import SemArb.Realization.ConservationAdmission
import SemArb.Realization.GrowthLinear
import SemArb.Realization.Logarithm
import SemArb.Realization.PolicyClock

/-!
# Economic inputs of the extracted policy certificate

Values, posting paths and log rewards are derived from the declared native balances and
occurrence-bound governing expressions. Representation and index hypotheses are separate
from the financial properties returned on acceptance.
-/

set_option autoImplicit false

namespace SemArb.Realization.PolicyCertificate

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.Conservation SemArb.Realization.GrowthLinear
open SemArb.Realization.Logarithm
open SemArb.Realization.ConservationAdmission

/-- Every encoded amount is canonical and fits the independently stated representation bound. -/
structure PoolWF (pool : policy_certificate.PolicyPool) (B : Nat) : Prop where
  cash_wf : QWF pool.opening_cash
  rate_wf : QWF pool.numeraire_rate
  cash_size : qLimbs pool.opening_cash ≤ B
  rate_size : qLimbs pool.numeraire_rate ≤ B

def stateValue (state : policy_certificate.PolicyState) : ℚ :=
  (state.pools.val.map fun pool => absQ pool.opening_cash * absQ pool.numeraire_rate).sum

/-- The actual extracted state valuation is the segregated native balances valued at their
own declared numeraire rates. It does not pool funding capacities. -/
theorem value_of_state_spec (state : policy_certificate.PolicyState) (B : Nat)
    (hwf : ∀ pool ∈ state.pools.val, PoolWF pool B)
    (hlen : state.pools.val.length < Usize.max)
    (hcap : 2 * ((state.pools.val.length + 1) * (2 * B + 1)) + 4 < Usize.max) :
    policy_certificate.value_of_state state ⦃ value =>
      absQ value = stateValue state ∧ QWF value ∧
      qLimbs value ≤ state.pools.val.length * (2 * B + 1) ⦄ := by
  unfold policy_certificate.value_of_state
  apply WP.spec_bind q_zero_spec
  intro zero ⟨hz, hzw, hzl⟩
  unfold policy_certificate.value_of_state_loop
  apply loop.spec_decr_nat
    (measure := fun st : num.Q × Std.Usize => state.pools.val.length - st.2.val)
    (inv := fun st : num.Q × Std.Usize =>
      st.2.val ≤ state.pools.val.length ∧ QWF st.1 ∧
      absQ st.1 = ((state.pools.val.take st.2.val).map fun pool =>
        absQ pool.opening_cash * absQ pool.numeraire_rate).sum ∧
      qLimbs st.1 ≤ st.2.val * (2 * B + 1))
  · rintro ⟨wealth, index⟩ ⟨hile, hww, hw, hwl⟩
    dsimp only at *
    unfold policy_certificate.value_of_state_loop.body
    by_cases hlt : index < alloc.vec.Vec.len state.pools
    · rw [ite_eq_left hlt]
      have hi : index.val < state.pools.val.length := by simpa [alloc.vec.Vec.len] using hlt
      let pool := state.pools.val[index.val]'hi
      have hp := hwf pool (List.getElem_mem hi)
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec state.pools index hi)]
      simp only [ok_bind]
      have hmul : (index.val + 1) * (2 * B + 1) ≤ (state.pools.val.length + 1) * (2 * B + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hid : (index.val + 1) * (2 * B + 1) = index.val * (2 * B + 1) + 2 * B + 1 := by ring
      apply WP.spec_bind (q_mul_spec pool.opening_cash pool.numeraire_rate hp.cash_wf hp.rate_wf (by
        have := hp.cash_size; have := hp.rate_size; omega))
      intro term ⟨ht, htw, htl⟩
      have htl' : qLimbs term ≤ 2 * B := by have := hp.cash_size; have := hp.rate_size; omega
      apply WP.spec_bind (q_add_spec wealth term hww htw (by omega))
      intro next ⟨hn, hnw, hnl⟩
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro j hj
      have hjv : j.val = index.val + 1 := by simpa using hj
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, hnw, ?_, by rw [hjv]; omega⟩, by omega⟩
      rw [hn, hw, ht, hjv, List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append]
      simp [pool]
    · rw [ite_eq_right hlt, spec_ok]
      have hi : index.val = state.pools.val.length := by
        have : ¬ index.val < state.pools.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      exact ⟨by simpa [stateValue, hi] using hw, hww, by simpa [hi] using hwl⟩
  · exact ⟨by simp, hzw, by simp [hz], by simp [hzl]⟩

/-- A total mathematical extension of the finite occurrence vector. Accepted expressions only
read valid indices, as established by InputsCovered; other values never enter the computation. -/
def occurrenceEnvironment (occurrence : conservation.Occurrence) (i : Std.Usize) : ℚ :=
  absQ (occurrence.inputs.val.getD i.val .Zero)

/-- Structural and representation validity of a posting; no amount-equality premise. -/
structure PostingDomain (entry : policy_certificate.PolicyPosting) (B T : Nat) : Prop where
  occurrence_id : entry.posting.occurrence_id = entry.occurrence.id
  term_id : entry.posting.term_id = entry.term.id
  arity : entry.occurrence.inputs.val.length = entry.term.input_count.val
  covered : InputsCovered entry.term.expression entry.occurrence.inputs.val.length
  posted_wf : QWF entry.posting.amount
  expression_wf : ScalarExprWF entry.term.expression
  inputs_wf : ∀ q ∈ entry.occurrence.inputs.val, QWF q ∧ qLimbs q ≤ B
  posted_size : qLimbs entry.posting.amount ≤ T
  expression_size : scalarExprLimbCap B entry.term.expression ≤ T

/-- This equality is a conclusion of the checker, not a caller-supplied expected amount. -/
def TermCorrect (entry : policy_certificate.PolicyPosting) : Prop :=
  ∃ he : ScalarExprWF entry.term.expression,
    absQ entry.posting.amount =
      (absScalarExpr id entry.term.expression he).eval (occurrenceEnvironment entry.occurrence)

private theorem check_posting_coordinates_spec (entry : policy_certificate.PolicyPosting)
    (coordinates : policy_certificate.PolicyCoordinates)
    (he : ScalarExprWF entry.term.expression) :
    policy_certificate.check_posting_scaling entry coordinates ⦃ verdict =>
      OnEstablished verdict (coordinates = .CapitalNormalized → TermHomogeneous entry) ⦄ := by
  cases coordinates with
  | NativeBalances => simp [policy_certificate.check_posting_scaling, OnEstablished]
  | CapitalNormalized =>
    refine spec_mono (check_posting_scaling_homogeneous_spec entry he) ?_
    intro verdict h
    cases verdict with
    | Established checked => exact fun _ => h
    | Refuted kind loc violation => trivial
    | Rejected reason => trivial

def pathAmounts (path : policy_certificate.PolicyPoolPath) : List num.Q :=
  path.postings.val.map fun entry => entry.posting.amount

def policyPostingKey (entry : policy_certificate.PolicyPosting) : conservation.PostingKey :=
  { occurrence_id := entry.posting.occurrence_id, term_id := entry.posting.term_id }

/-- A governing term applies at most once to an occurrence within one native funding pool. -/
def PathPostingsUnique (path : policy_certificate.PolicyPoolPath) : Prop :=
  ∀ (index prior : Nat) (hi : index < path.postings.val.length) (hp : prior < index),
    ((path.postings.val[prior]'(Nat.lt_trans hp hi)).posting.occurrence_id,
      (path.postings.val[prior]'(Nat.lt_trans hp hi)).posting.term_id) ≠
    ((path.postings.val[index]'hi).posting.occurrence_id,
      (path.postings.val[index]'hi).posting.term_id)

private theorem policy_posting_keys_spec (path : policy_certificate.PolicyPoolPath)
    (hlen : path.postings.val.length < Usize.max) :
    policy_certificate.policy_posting_keys path ⦃ keys =>
      keys.val = path.postings.val.map policyPostingKey ⦄ := by
  unfold policy_certificate.policy_posting_keys policy_certificate.policy_posting_keys_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec conservation.PostingKey × Std.Usize =>
      path.postings.val.length - st.2.val)
    (inv := fun st : alloc.vec.Vec conservation.PostingKey × Std.Usize =>
      st.2.val ≤ path.postings.val.length ∧
      st.1.val = (path.postings.val.take st.2.val).map policyPostingKey)
  · rintro ⟨keys, index⟩ ⟨hile, hkeys⟩
    dsimp only at *
    unfold policy_certificate.policy_posting_keys_loop.body
    by_cases hlt : index < alloc.vec.Vec.len path.postings
    · rw [ite_eq_left hlt]
      have hi : index.val < path.postings.val.length := by simpa [alloc.vec.Vec.len] using hlt
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec path.postings index hi)]
      simp only [ok_bind]
      have hlength : keys.val.length = index.val := by
        simp [hkeys, List.length_take, Nat.min_eq_left hile]
      apply WP.spec_bind (alloc.vec.Vec.push_spec keys _ (by omega))
      intro next hn
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro j hj
      have hjv : j.val = index.val + 1 := by simpa using hj
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hn, hkeys, hjv, List.take_succ_eq_append_getElem hi]
      simp only [List.map_append, List.map_cons, List.map_nil, policyPostingKey]
    · rw [ite_eq_right hlt, spec_ok]
      have hi : index.val = path.postings.val.length := by
        have : ¬ index.val < path.postings.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa [hi] using hkeys
  · simp

private theorem path_postings_unique_of_keys (path : policy_certificate.PolicyPoolPath)
    (keys : alloc.vec.Vec conservation.PostingKey)
    (hkeys : keys.val = path.postings.val.map policyPostingKey)
    (hunique : PostingUnique (alloc.vec.Vec.deref keys)) : PathPostingsUnique path := by
  intro index prior hi hp
  have hp' : prior < path.postings.val.length := Nat.lt_trans hp hi
  have hi' : index < (alloc.vec.Vec.deref keys).val.length := by
    simpa [alloc.vec.Vec.deref, hkeys] using hi
  have h := hunique index hi' prior hp
  simpa [PostingIdentity, postingKeyAt, alloc.vec.Vec.deref, hkeys, policyPostingKey,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hp'] using h

def CheckedPath (coordinates : policy_certificate.PolicyCoordinates) (path : policy_certificate.PolicyPoolPath) (values : alloc.vec.Vec num.Q)
    (T : Nat) : Prop :=
  VectorResult values path.postings.val.length (fun i => absQ ((pathAmounts path).getD i .Zero)) T ∧
  (∀ entry ∈ path.postings.val, TermCorrect entry ∧
    (coordinates = .CapitalNormalized → TermHomogeneous entry)) ∧ PathPostingsUnique path

/-- The exact path checker visits every posting and derives every accepted amount from its term. -/
theorem checked_path_amounts_spec (path : policy_certificate.PolicyPoolPath)
    (coordinates : policy_certificate.PolicyCoordinates) (action outcome pool : Std.Usize)
    (B T : Nat) (hentries : ∀ entry ∈ path.postings.val, PostingDomain entry B T)
    (hlen : path.postings.val.length < Usize.max) (hcap : 4 * T + 4 < Usize.max)
    (hunique : PathPostingsUnique path) :
    policy_certificate.checked_path_amounts path coordinates action outcome pool ⦃ result =>
      match result with
      | .Established checked => CheckedPath coordinates path checked T
      | .Refuted _ _ _ | .Rejected _ => True ⦄ := by
  unfold policy_certificate.checked_path_amounts policy_certificate.checked_path_amounts_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec num.Q × Std.Usize => path.postings.val.length - st.2.val)
    (inv := fun st : alloc.vec.Vec num.Q × Std.Usize =>
      st.2.val ≤ path.postings.val.length ∧
      VectorResult st.1 st.2.val (fun i => absQ ((pathAmounts path).getD i .Zero)) T ∧
      ∀ (j : Nat) (hj : j < st.2.val) (hp : j < path.postings.val.length),
        TermCorrect (path.postings.val[j]'hp) ∧
          (coordinates = .CapitalNormalized → TermHomogeneous (path.postings.val[j]'hp)))
  · rintro ⟨values, index⟩ ⟨hile, hvalues, hcorrect⟩
    dsimp only at *
    unfold policy_certificate.checked_path_amounts_loop.body
    by_cases hlt : index < alloc.vec.Vec.len path.postings
    · rw [ite_eq_left hlt]
      have hi : index.val < path.postings.val.length := by simpa [alloc.vec.Vec.len] using hlt
      let entry := path.postings.val[index.val]'hi
      have he := hentries entry (List.getElem_mem hi)
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec path.postings index hi)]
      simp only [ok_bind]
      apply WP.spec_bind (check_posting_coordinates_spec entry coordinates he.expression_wf)
      intro scaling hscaling
      cases scaling with
      | Rejected reason => simp [policy_certificate.rejected]
      | Refuted kind loc violation => simp [policy_certificate.refuted]
      | Established checked =>
        apply WP.spec_bind (check_posting_term_bounded_spec entry.posting entry.occurrence entry.term
          (occurrenceEnvironment entry.occurrence) B he.occurrence_id he.term_id he.arity he.covered
          he.posted_wf he.expression_wf he.inputs_wf
          (by intro i hit; unfold occurrenceEnvironment; rw [List.getD_eq_getElem _ _ hit])
          (by have := he.posted_size; have := he.expression_size; omega))
        intro result hresult
        cases result with
        | Rejected reason => simp [policy_certificate.rejected]
        | Refuted kind loc violation => simp [policy_certificate.refuted]
        | Established value =>
          obtain ⟨⟨hvw, hvalue, hposted⟩, hvsize⟩ := hresult
          have htcorrect : TermCorrect entry ∧
              (coordinates = .CapitalNormalized → TermHomogeneous entry) := ⟨⟨he.expression_wf, hposted⟩, hscaling⟩
          have hlenvalues := hvalues.1
          apply WP.spec_bind (alloc.vec.Vec.push_spec values value (by omega))
          intro next hn
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
          intro j hj
          have hjv : j.val = index.val + 1 := by simpa using hj
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
          · rw [hjv]
            apply vectorResult_append values next value index.val T _ hvalues hn hvw
              (by have := he.expression_size; exact le_trans hvsize this)
            rw [hvalue, ← hposted]
            simp [pathAmounts, entry, List.getElem?_eq_getElem hi]
          · intro k hk hkp
            by_cases hki : k < index.val
            · exact hcorrect k hki hkp
            · have hki : k = index.val := by omega
              subst k
              exact htcorrect
    · rw [ite_eq_right hlt, spec_ok]
      have hi : index.val = path.postings.val.length := by
        have : ¬ index.val < path.postings.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      refine ⟨by simpa [hi] using hvalues, ?_, hunique⟩
      intro entry hentry
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hentry
      subst entry
      exact hcorrect j (by omega) hj
  · refine ⟨by simp, vectorResult_empty _ _, ?_⟩
    intro j hj _
    simp at hj


/-- The public path checker first proves uniqueness of actual posting identities, then evaluates
and checks every amount. Distinct funding pools and mutually exclusive outcomes stay separate. -/
theorem checked_path_postings_spec (path : policy_certificate.PolicyPoolPath)
    (coordinates : policy_certificate.PolicyCoordinates) (action outcome pool : Std.Usize)
    (B T : Nat) (hentries : ∀ entry ∈ path.postings.val, PostingDomain entry B T)
    (hlen : path.postings.val.length < Usize.max) (hcap : 4 * T + 4 < Usize.max) :
    policy_certificate.checked_path_postings path coordinates action outcome pool ⦃ result =>
      match result with
      | .Established checked => CheckedPath coordinates path checked T
      | .Refuted _ _ _ | .Rejected _ => True ⦄ := by
  unfold policy_certificate.checked_path_postings
  apply WP.spec_bind (policy_posting_keys_spec path hlen)
  intro keys hkeys
  apply WP.spec_bind (check_posting_uniqueness_spec (alloc.vec.Vec.deref keys) (by
    simpa [alloc.vec.Vec.deref, hkeys] using hlen))
  intro uniqueness hunique
  cases uniqueness with
  | Rejected reason => simp [policy_certificate.rejected]
  | Refuted kind loc violation => simp [policy_certificate.refuted]
  | Established count =>
    exact checked_path_amounts_spec path coordinates action outcome pool B T hentries hlen hcap
      (path_postings_unique_of_keys path keys hkeys hunique.2)


theorem checkedPath_map (coordinates : policy_certificate.PolicyCoordinates) (path : policy_certificate.PolicyPoolPath) (values : alloc.vec.Vec num.Q)
    (T : Nat) (h : CheckedPath coordinates path values T) :
    values.val.map absQ = (pathAmounts path).map absQ := by
  apply List.ext_getElem
  · simp [h.1.1, pathAmounts]
  · intro i hi hj
    have hiv : i < values.val.length := by simpa using hi
    have hip : i < path.postings.val.length := by have := h.1.1; omega
    have hiq : i < (pathAmounts path).length := by simpa [pathAmounts] using hip
    have hv := h.1.2.2 i hip
    dsimp only at hv
    rw [List.getD_eq_getElem _ _ hiv, List.getD_eq_getElem _ _ hiq] at hv
    simpa only [List.getElem_map] using hv

def nativeFinal (opening : num.Q) (path : policy_certificate.PolicyPoolPath) : ℚ :=
  absQ opening + ((pathAmounts path).map absQ).sum

def FundedPath (coordinates : policy_certificate.PolicyCoordinates) (opening : num.Q) (path : policy_certificate.PolicyPoolPath) : Prop :=
  PrefixesCovered (absQ opening) (pathAmounts path) path.maintenance.val path.maintenance.val.length ∧
  (∀ entry ∈ path.postings.val, TermCorrect entry ∧
    (coordinates = .CapitalNormalized → TermHomogeneous entry)) ∧ PathPostingsUnique path

/-- Once a path's amounts are checked, the actual cash checker establishes the prefix funding
property over those same source-derived amounts. -/
theorem checked_cash_path_spec (coordinates : policy_certificate.PolicyCoordinates) (opening : num.Q) (path : policy_certificate.PolicyPoolPath)
    (values : alloc.vec.Vec num.Q) (C T N : Nat)
    (hvalues : CheckedPath coordinates path values T) (how : QWF opening) (hol : qLimbs opening ≤ C)
    (hm : SliceWF (alloc.vec.Vec.deref path.maintenance) C)
    (hshape : path.maintenance.val.length = path.postings.val.length + 1)
    (hn : path.postings.val.length ≤ N) (hindex : N < Usize.max)
    (hcap : 2 * (C + (N + 1) * (max C T + 1)) + 4 < Usize.max) :
    conservation.check_cash_path opening (alloc.vec.Vec.deref values)
      (alloc.vec.Vec.deref path.maintenance) ⦃ result =>
      match result with
      | .Established cash => QWF cash ∧ absQ cash = nativeFinal opening path ∧
          qLimbs cash ≤ C + N * (max C T + 1) ∧ FundedPath coordinates opening path
      | .Refuted _ _ _ | .Rejected _ => True ⦄ := by
  have hl := hvalues.1.1
  have hvwf := hvalues.1.2.1
  have hmap := checkedPath_map coordinates path values T hvalues
  have hvlen : (alloc.vec.Vec.deref values).val.length = path.postings.val.length := by simpa [alloc.vec.Vec.deref] using hl
  have hC : C ≤ max C T := le_max_left _ _
  have hT : T ≤ max C T := le_max_right _ _
  have hmul : (path.postings.val.length + 1) * (max C T + 1) ≤ (N + 1) * (max C T + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  refine spec_mono (check_cash_path_bounded_spec opening (alloc.vec.Vec.deref values)
    (alloc.vec.Vec.deref path.maintenance) (max C T) how
    (fun q hq => (hvwf q hq).1) (fun q hq => (hm q hq).1)
    (by simpa [alloc.vec.Vec.deref, hl] using hshape)
    ⟨by simpa [hvlen] using lt_of_le_of_lt hn hindex,
      fun q hq => le_trans (hvwf q hq).2 hT,
      fun q hq => le_trans (hm q hq).2 hC,
      by rw [hvlen]; omega⟩) ?_
  intro result hresult
  cases result with
  | Rejected reason => trivial
  | Refuted kind loc violation => trivial
  | Established cash =>
    obtain ⟨⟨hcw, hc, hprefix⟩, hcl⟩ := hresult
    refine ⟨hcw, ?_, ?_, ?_, hvalues.2⟩
    · simpa [nativeFinal, alloc.vec.Vec.deref, hmap] using hc
    · have hmul' := Nat.mul_le_mul_right (max C T + 1) hn
      change qLimbs cash ≤ qLimbs opening + (alloc.vec.Vec.deref values).val.length * (max C T + 1) at hcl
      rw [hvlen] at hcl
      omega
    · intro j hj hjm
      have hprefix' : PrefixesCovered (absQ opening) values.val path.maintenance.val path.maintenance.val.length := by
        simpa [alloc.vec.Vec.deref] using hprefix
      have h := hprefix' j hj hjm
      simpa only [CashPrefix, List.map_take, hmap] using h

/-- Index extensions are used only to state finite sums; theorems separately establish bounds. -/
def poolAt (state : policy_certificate.PolicyState) (i : Nat) : policy_certificate.PolicyPool :=
  state.pools.val.getD i { pool_id := 0#u64, unit_id := 0#u64, opening_cash := .Zero, numeraire_rate := .Zero }

def pathAt (paths : alloc.vec.Vec policy_certificate.PolicyPoolPath) (i : Nat) : policy_certificate.PolicyPoolPath :=
  paths.val.getD i { postings := alloc.vec.Vec.new _, maintenance := alloc.vec.Vec.new _ }

def outcomeValue (state next : policy_certificate.PolicyState)
    (paths : alloc.vec.Vec policy_certificate.PolicyPoolPath) (count : Nat) : ℚ :=
  ∑ i ∈ Finset.range count, nativeFinal (poolAt state i).opening_cash (pathAt paths i) *
    absQ (poolAt next i).numeraire_rate

structure OutcomeCashSpec (coordinates : policy_certificate.PolicyCoordinates) (state next : policy_certificate.PolicyState)
    (paths : alloc.vec.Vec policy_certificate.PolicyPoolPath)
    (cash : policy_certificate.OutcomeCash) (cashBound wealthBound : Nat) : Prop where
  native_cash : VectorResult cash.final_cash state.pools.val.length
    (fun i => nativeFinal (poolAt state i).opening_cash (pathAt paths i)) cashBound
  wealth_wf : QWF cash.wealth
  wealth_value : absQ cash.wealth = outcomeValue state next paths state.pools.val.length
  wealth_size : qLimbs cash.wealth ≤ wealthBound
  funded : ∀ (i : Nat) (_ : i < state.pools.val.length),
    FundedPath coordinates (poolAt state i).opening_cash (pathAt paths i)

/-- A representation domain for one outcome's paths. Solvency is deliberately absent. -/
structure OutcomeDomain (state next : policy_certificate.PolicyState)
    (paths : alloc.vec.Vec policy_certificate.PolicyPoolPath) (B C T N : Nat) : Prop where
  path_count : paths.val.length = state.pools.val.length
  next_count : next.pools.val.length = state.pools.val.length
  state_wf : ∀ pool ∈ state.pools.val, PoolWF pool C
  next_wf : ∀ pool ∈ next.pools.val, PoolWF pool C
  path_entries : ∀ path ∈ paths.val, ∀ entry ∈ path.postings.val, PostingDomain entry B T
  maintenance_wf : ∀ path ∈ paths.val, SliceWF (alloc.vec.Vec.deref path.maintenance) C
  maintenance_count : ∀ path ∈ paths.val, path.maintenance.val.length = path.postings.val.length + 1
  postings_count : ∀ path ∈ paths.val, path.postings.val.length ≤ N

/-- The actual per-outcome loop keeps each funding pool separate, checks all its posting prefixes,
and only then values the resulting native balances in the successor numeraire. -/
theorem outcome_cash_loop_spec (coordinates : policy_certificate.PolicyCoordinates)
    (action outcome : Std.Usize) (state next : policy_certificate.PolicyState)
    (paths : alloc.vec.Vec policy_certificate.PolicyPoolPath) (B C T N : Nat)
    (hd : OutcomeDomain state next paths B C T N)
    (hpindex : state.pools.val.length < Usize.max) (hnindex : N < Usize.max)
    (htermcap : 4 * T + 4 < Usize.max)
    (hcashcap : 2 * (C + (N + 1) * (max C T + 1)) + 4 < Usize.max)
    (hwealthcap : 2 * ((state.pools.val.length + 1) * (C + N * (max C T + 1) + C + 1)) + 4 < Usize.max)
    (zero : num.Q) (hzero : absQ zero = 0 ∧ QWF zero ∧ qLimbs zero = 0) :
    policy_certificate.outcome_cash_loop coordinates action outcome paths state next
      (alloc.vec.Vec.new _) zero 0#usize ⦃ result =>
      match result with
      | .Established cash => OutcomeCashSpec coordinates state next paths cash
          (C + N * (max C T + 1))
          (state.pools.val.length * (C + N * (max C T + 1) + C + 1))
      | .Refuted _ _ _ | .Rejected _ => True ⦄ := by
  let F := C + N * (max C T + 1)
  let W := F + C + 1
  unfold policy_certificate.outcome_cash_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec num.Q × num.Q × Std.Usize => state.pools.val.length - st.2.2.val)
    (inv := fun st : alloc.vec.Vec num.Q × num.Q × Std.Usize =>
      st.2.2.val ≤ state.pools.val.length ∧
      VectorResult st.1 st.2.2.val (fun i => nativeFinal (poolAt state i).opening_cash (pathAt paths i)) F ∧
      QWF st.2.1 ∧ absQ st.2.1 = outcomeValue state next paths st.2.2.val ∧
      qLimbs st.2.1 ≤ st.2.2.val * W ∧
      ∀ (i : Nat) (_ : i < st.2.2.val), FundedPath coordinates (poolAt state i).opening_cash (pathAt paths i))
  · rintro ⟨values, wealth, index⟩ ⟨hile, hvalues, hww, hw, hwl, hfunded⟩
    dsimp only at *
    unfold policy_certificate.outcome_cash_loop.body
    by_cases hlt : index < alloc.vec.Vec.len state.pools
    · rw [ite_eq_left hlt]
      have hi : index.val < state.pools.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have hip : index.val < paths.val.length := by rw [hd.path_count]; exact hi
      have hin : index.val < next.pools.val.length := by rw [hd.next_count]; exact hi
      let path := paths.val[index.val]'hip
      let pool := state.pools.val[index.val]'hi
      let nextPool := next.pools.val[index.val]'hin
      have hpool := hd.state_wf pool (List.getElem_mem hi)
      have hnextPool := hd.next_wf nextPool (List.getElem_mem hin)
      have hpathmem : path ∈ paths.val := List.getElem_mem hip
      have hpget : pathAt paths index.val = path := by unfold pathAt; rw [List.getD_eq_getElem _ _ hip]
      have hsget : poolAt state index.val = pool := by unfold poolAt; rw [List.getD_eq_getElem _ _ hi]
      have hnget : poolAt next index.val = nextPool := by unfold poolAt; rw [List.getD_eq_getElem _ _ hin]
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec paths index hip)]
      simp only [ok_bind]
      apply WP.spec_bind (checked_path_postings_spec path coordinates action outcome index B T
        (hd.path_entries path hpathmem) (lt_of_le_of_lt (hd.postings_count path hpathmem) hnindex) htermcap)
      intro postings hpostings
      cases postings with
      | Rejected reason => simp [policy_certificate.rejected]
      | Refuted kind loc violation => simp [policy_certificate.refuted]
      | Established postings =>
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec state.pools index hi)]
        simp only [ok_bind]
        apply WP.spec_bind (checked_cash_path_spec coordinates pool.opening_cash path postings C T N hpostings
          hpool.cash_wf hpool.cash_size (hd.maintenance_wf path hpathmem)
          (hd.maintenance_count path hpathmem) (hd.postings_count path hpathmem) hnindex hcashcap)
        intro cash hcash
        cases cash with
        | Rejected reason => simp [policy_certificate.rejected]
        | Refuted kind loc violation => cases loc <;> simp [policy_certificate.rejected, policy_certificate.refuted]
        | Established cash =>
          obtain ⟨hcw, hc, hcl, hcfunded⟩ := hcash
          rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec next.pools index hin)]
          simp only [ok_bind]
          have hm : (index.val + 1) * W ≤ (state.pools.val.length + 1) * W :=
            Nat.mul_le_mul_right _ (by omega)
          have hmid : (index.val + 1) * W = index.val * W + F + C + 1 := by dsimp [W]; ring
          have hcap : 2 * ((state.pools.val.length + 1) * W) + 4 < Usize.max := hwealthcap
          apply WP.spec_bind (q_mul_spec cash nextPool.numeraire_rate hcw hnextPool.rate_wf (by
            have := hnextPool.rate_size; change qLimbs cash ≤ F at hcl; omega))
          intro term ⟨ht, htw, htl⟩
          have htl' : qLimbs term ≤ F + C := by have := hnextPool.rate_size; change qLimbs cash ≤ F at hcl; omega
          apply WP.spec_bind (q_add_spec wealth term hww htw (by omega))
          intro newWealth ⟨hnw, hnww, hnwl⟩
          have hlv := hvalues.1
          apply WP.spec_bind (alloc.vec.Vec.push_spec values cash (by omega))
          intro newValues hnv
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
          intro j hj
          have hjv : j.val = index.val + 1 := by simpa using hj
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_, hnww, ?_, ?_, ?_⟩, by omega⟩
          · rw [hjv]
            exact vectorResult_append values newValues cash index.val F _ hvalues hnv hcw hcl
              (by simpa [hpget, hsget] using hc)
          · rw [hnw, hw, ht, hc, hjv]
            simp only [outcomeValue, Finset.sum_range_succ, hpget, hsget, hnget]
          · rw [hjv]; omega
          · intro k hk
            by_cases hki : k < index.val
            · exact hfunded k hki
            · have hki : k = index.val := by omega
              subst k
              simpa [hpget, hsget] using hcfunded
    · rw [ite_eq_right hlt, spec_ok]
      have hi : index.val = state.pools.val.length := by
        have : ¬ index.val < state.pools.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      exact ⟨by simpa [hi] using hvalues, hww, by simpa [hi] using hw,
        by simpa [hi] using hwl, by simpa [hi] using hfunded⟩
  · exact ⟨by simp, vectorResult_empty _ _, hzero.2.1, by simp [hzero.1, outcomeValue], by simp [hzero.2.2], by simp⟩


def actionAt (model : policy_certificate.PolicyModel) (i : Nat) : policy_certificate.PolicyAction :=
  model.actions.val.getD i { from_state := 0#usize, decision_id := 0#u64, outcomes := alloc.vec.Vec.new _ }

def outcomeAt (action : policy_certificate.PolicyAction) (i : Nat) : policy_certificate.PolicyOutcome :=
  action.outcomes.val.getD i { next_state := 0#usize, clock := { earliest := .Zero, latest := .None }, pool_paths := alloc.vec.Vec.new _ }

def stateAt (model : policy_certificate.PolicyModel) (i : Nat) : policy_certificate.PolicyState :=
  model.states.val.getD i { information_class := 0#u64, pools := alloc.vec.Vec.new _ }

private theorem vec_index_at {α : Type} (values : alloc.vec.Vec α) (index : Std.Usize)
    (fallback : α) (hi : index.val < values.val.length) :
    alloc.vec.Vec.index_usize values index = ok (values.val.getD index.val fallback) := by
  rw [List.getD_eq_getElem _ _ hi]
  exact eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec values index hi)

def sourceState (model : policy_certificate.PolicyModel) (action : Nat) : policy_certificate.PolicyState :=
  stateAt model (actionAt model action).from_state.val

def successorState (model : policy_certificate.PolicyModel) (action outcome : Nat) : policy_certificate.PolicyState :=
  stateAt model (outcomeAt (actionAt model action) outcome).next_state.val

/-- Public extracted outcome entry point: all index reads refer to the declared action and outcome. -/
theorem outcome_cash_spec (model : policy_certificate.PolicyModel) (action outcome : Std.Usize)
    (B C T N : Nat)
    (ha : action.val < model.actions.val.length)
    (ho : outcome.val < (actionAt model action.val).outcomes.val.length)
    (hs : (actionAt model action.val).from_state.val < model.states.val.length)
    (hn : (outcomeAt (actionAt model action.val) outcome.val).next_state.val < model.states.val.length)
    (hd : OutcomeDomain (sourceState model action.val) (successorState model action.val outcome.val)
      (outcomeAt (actionAt model action.val) outcome.val).pool_paths B C T N)
    (hpindex : (sourceState model action.val).pools.val.length < Usize.max)
    (hnindex : N < Usize.max) (htermcap : 4 * T + 4 < Usize.max)
    (hcashcap : 2 * (C + (N + 1) * (max C T + 1)) + 4 < Usize.max)
    (hwealthcap : 2 * (((sourceState model action.val).pools.val.length + 1) *
      (C + N * (max C T + 1) + C + 1)) + 4 < Usize.max) :
    policy_certificate.outcome_cash model action outcome ⦃ result =>
      match result with
      | .Established cash => OutcomeCashSpec model.coordinates (sourceState model action.val)
          (successorState model action.val outcome.val)
          (outcomeAt (actionAt model action.val) outcome.val).pool_paths cash
          (C + N * (max C T + 1))
          ((sourceState model action.val).pools.val.length * (C + N * (max C T + 1) + C + 1))
      | .Refuted _ _ _ | .Rejected _ => True ⦄ := by
  unfold policy_certificate.outcome_cash
  simp only [alloc.vec.Vec.index_slice_index]
  rw [vec_index_at model.actions action
    { from_state := 0#usize, decision_id := 0#u64, outcomes := alloc.vec.Vec.new _ } ha]; simp only [ok_bind]
  change (do
    let out ← alloc.vec.Vec.index_usize (actionAt model action.val).outcomes outcome
    let state ← alloc.vec.Vec.index_usize model.states (actionAt model action.val).from_state
    let next ← alloc.vec.Vec.index_usize model.states out.next_state
    let wealth ← num.Q.zero
    policy_certificate.outcome_cash_loop model.coordinates action outcome out.pool_paths state next
      (alloc.vec.Vec.new _) wealth 0#usize) ⦃ _ ⦄
  rw [vec_index_at (actionAt model action.val).outcomes outcome
    { next_state := 0#usize, clock := { earliest := .Zero, latest := .None }, pool_paths := alloc.vec.Vec.new _ } ho]; simp only [ok_bind]
  rw [vec_index_at model.states (actionAt model action.val).from_state
    { information_class := 0#u64, pools := alloc.vec.Vec.new _ } hs]; simp only [ok_bind]
  change (do
    let next ← alloc.vec.Vec.index_usize model.states
      (outcomeAt (actionAt model action.val) outcome.val).next_state
    let wealth ← num.Q.zero
    policy_certificate.outcome_cash_loop model.coordinates action outcome
      (outcomeAt (actionAt model action.val) outcome.val).pool_paths
      (sourceState model action.val) next (alloc.vec.Vec.new _) wealth 0#usize) ⦃ _ ⦄
  rw [vec_index_at model.states (outcomeAt (actionAt model action.val) outcome.val).next_state
    { information_class := 0#u64, pools := alloc.vec.Vec.new _ } hn]
  simp only [ok_bind]
  apply WP.spec_bind q_zero_spec
  intro zero hzero
  exact outcome_cash_loop_spec model.coordinates action outcome (sourceState model action.val)
    (successorState model action.val outcome.val)
    (outcomeAt (actionAt model action.val) outcome.val).pool_paths B C T N hd
    hpindex hnindex htermcap hcashcap hwealthcap zero hzero

def allocationDifference (coordinates : policy_certificate.PolicyCoordinates)
    (native successor nextValue wealth : ℚ) : ℚ :=
  match coordinates with
  | .CapitalNormalized => native * nextValue - successor * wealth
  | .NativeBalances => native - successor

def SuccessorAllocation (coordinates : policy_certificate.PolicyCoordinates)
    (next : policy_certificate.PolicyState) (nextValue : num.Q)
    (cash : policy_certificate.OutcomeCash) : Prop :=
  ∀ (i : Nat) (hi : i < cash.final_cash.val.length),
    allocationDifference coordinates (absQ (cash.final_cash.val[i]'hi))
      (absQ (poolAt next i).opening_cash) (absQ nextValue) (absQ cash.wealth) = 0

/-- The actual allocation checker binds closing balances to the successor state. -/
theorem check_successor_allocation_spec (coordinates : policy_certificate.PolicyCoordinates)
    (next : policy_certificate.PolicyState) (nextValue : num.Q)
    (cash : policy_certificate.OutcomeCash) (action outcome : Std.Usize)
    (F C V W : Nat)
    (hcash : SliceWF (alloc.vec.Vec.deref cash.final_cash) F)
    (hnext : ∀ pool ∈ next.pools.val, PoolWF pool C)
    (hvalue : QWF nextValue) (hvl : qLimbs nextValue ≤ V)
    (hwealth : QWF cash.wealth) (hwl : qLimbs cash.wealth ≤ W)
    (hshape : cash.final_cash.val.length = next.pools.val.length)
    (hindex : cash.final_cash.val.length < Usize.max)
    (hcap : 2 * (F + V + C + W) + 4 < Usize.max) :
    policy_certificate.check_successor_allocation coordinates next nextValue cash action outcome
      ⦃ result => OnEstablished result (SuccessorAllocation coordinates next nextValue cash) ⦄ := by
  unfold policy_certificate.check_successor_allocation policy_certificate.check_successor_allocation_loop
  apply loop.spec_decr_nat
    (measure := fun index : Std.Usize => cash.final_cash.val.length - index.val)
    (inv := fun index : Std.Usize => index.val ≤ cash.final_cash.val.length ∧
      ∀ (i : Nat) (_ : i < index.val) (hi : i < cash.final_cash.val.length),
        allocationDifference coordinates (absQ (cash.final_cash.val[i]'hi))
          (absQ (poolAt next i).opening_cash) (absQ nextValue) (absQ cash.wealth) = 0)
  · intro index ⟨hile, hprior⟩
    unfold policy_certificate.check_successor_allocation_loop.body
    by_cases hlt : index < alloc.vec.Vec.len cash.final_cash
    · rw [ite_eq_left hlt]
      have hi : index.val < cash.final_cash.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have hin : index.val < next.pools.val.length := by omega
      let native := cash.final_cash.val[index.val]'hi
      let successor := next.pools.val[index.val]'hin
      have hn := hcash native (by
        simpa only [alloc.vec.Vec.deref, Slice.from_val] using (show native ∈ cash.final_cash.val from List.getElem_mem hi))
      have hs := hnext successor (List.getElem_mem hin)
      have hpool : poolAt next index.val = successor := by unfold poolAt; rw [List.getD_eq_getElem _ _ hin]
      have hdiff : (match coordinates with
          | .CapitalNormalized => do
              let native ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice num.Q) cash.final_cash index
              let a ← num.Q.mul native nextValue
              let successor ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice policy_certificate.PolicyPool) next.pools index
              let b ← num.Q.mul successor.opening_cash cash.wealth
              num.Q.sub a b
          | .NativeBalances => do
              let native ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice num.Q) cash.final_cash index
              let successor ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice policy_certificate.PolicyPool) next.pools index
              num.Q.sub native successor.opening_cash) ⦃ difference => QWF difference ∧
                absQ difference = allocationDifference coordinates (absQ native) (absQ successor.opening_cash)
                  (absQ nextValue) (absQ cash.wealth) ⦄ := by
        cases coordinates with
        | NativeBalances =>
          simp only [alloc.vec.Vec.index_slice_index]
          rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec cash.final_cash index hi)]
          simp only [ok_bind]
          rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec next.pools index hin)]
          simp only [ok_bind]
          refine spec_mono (q_sub_spec native successor.opening_cash hn.1 hs.cash_wf
            (by have := hs.cash_size; omega)) ?_
          intro difference hdifference
          exact ⟨hdifference.2.1, hdifference.1⟩
        | CapitalNormalized =>
          simp only [alloc.vec.Vec.index_slice_index]
          rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec cash.final_cash index hi)]
          simp only [ok_bind]
          apply WP.spec_bind (q_mul_spec native nextValue hn.1 hvalue (by omega))
          intro a ⟨ha, haw, hal⟩
          rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec next.pools index hin)]
          simp only [ok_bind]
          apply WP.spec_bind (q_mul_spec successor.opening_cash cash.wealth hs.cash_wf hwealth
            (by have := hs.cash_size; omega))
          intro b ⟨hb, hbw, hbl⟩
          refine spec_mono (q_sub_spec a b haw hbw (by have := hs.cash_size; omega)) ?_
          intro difference ⟨hdifference, hdw, _⟩
          exact ⟨hdw, by simpa [allocationDifference, ha, hb] using hdifference⟩
      apply WP.spec_bind hdiff
      intro difference ⟨hdw, hd⟩
      apply WP.spec_bind (q_is_zero_spec difference hdw)
      intro zero hzero
      by_cases hz : zero = true
      · rw [ite_eq_left hz]
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro j hj
        have hjv : j.val = index.val + 1 := by simpa using hj
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro k hk hki
        by_cases hki' : k < index.val
        · exact hprior k hki' hki
        · have hk' : k = index.val := by omega
          subst k
          rw [hpool, ← hd]
          exact hzero.mp hz
      · rw [ite_eq_right hz]
        apply WP.spec_bind (q_abs_spec difference hdw)
        intro violation _
        simp [policy_certificate.refuted, OnEstablished]
    · rw [ite_eq_right hlt, spec_ok]
      have hi : index.val = cash.final_cash.val.length := by
        have : ¬ index.val < cash.final_cash.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro j hj
      exact hprior j (by omega) hj
  · simp


def StateValues (model : policy_certificate.PolicyModel) (values : Slice num.Q) (V : Nat) : Prop :=
  values.val.length = model.states.val.length ∧ SliceWF values V ∧
  ∀ i, i < model.states.val.length → absQ (values.val.getD i .Zero) = stateValue (stateAt model i)

def closingWealth (model : policy_certificate.PolicyModel) (action outcome : Nat) : ℚ :=
  outcomeValue (sourceState model action) (successorState model action outcome)
    (outcomeAt (actionAt model action) outcome).pool_paths (sourceState model action).pools.val.length

noncomputable def economicLogGain (model : policy_certificate.PolicyModel) (action outcome : Nat) : ℝ :=
  Real.log ((closingWealth model action outcome / stateValue (sourceState model action) : ℚ) : ℝ)

def OutcomeAllocation (model : policy_certificate.PolicyModel) (action outcome : Nat) : Prop :=
  ∀ i, i < (sourceState model action).pools.val.length →
    allocationDifference model.coordinates
      (nativeFinal (poolAt (sourceState model action) i).opening_cash
        (pathAt (outcomeAt (actionAt model action) outcome).pool_paths i))
      (absQ (poolAt (successorState model action outcome) i).opening_cash)
      (stateValue (successorState model action outcome)) (closingWealth model action outcome) = 0

structure OutcomeEconomics (model : policy_certificate.PolicyModel) (action outcome : Nat) : Prop where
  elapsed_nonnegative : 0 ≤ absQ (outcomeAt (actionAt model action) outcome).clock.earliest
  opening_positive : 0 < stateValue (sourceState model action)
  closing_positive : 0 < closingWealth model action outcome
  funded : ∀ i, i < (sourceState model action).pools.val.length →
    FundedPath model.coordinates (poolAt (sourceState model action) i).opening_cash
      (pathAt (outcomeAt (actionAt model action) outcome).pool_paths i)
  successor : OutcomeAllocation model action outcome

structure GainFacts (model : policy_certificate.PolicyModel) (action outcome : Nat)
    (interval : logarithm.LogInterval) (L : Nat) : Prop where
  interval_wf : IntervalWF interval
  lower_size : qLimbs interval.lower ≤ L
  upper_size : qLimbs interval.upper ≤ L
  lower_bound : (absQ interval.lower : ℝ) ≤ economicLogGain model action outcome
  upper_bound : economicLogGain model action outcome ≤ (absQ interval.upper : ℝ)
  economics : OutcomeEconomics model action outcome

/-- The actual gain function derives its log interval from its checked native cash path. -/
theorem outcome_gain_spec (model : policy_certificate.PolicyModel) (values : Slice num.Q)
    (action outcome : Std.Usize) (terms : Std.U64) (B C T N V : Nat)
    (ha : action.val < model.actions.val.length)
    (ho : outcome.val < (actionAt model action.val).outcomes.val.length)
    (hs : (actionAt model action.val).from_state.val < model.states.val.length)
    (hn : (outcomeAt (actionAt model action.val) outcome.val).next_state.val < model.states.val.length)
    (hd : OutcomeDomain (sourceState model action.val) (successorState model action.val outcome.val)
      (outcomeAt (actionAt model action.val) outcome.val).pool_paths B C T N)
    (hvalues : StateValues model values V)
    (helapsed : ClockFits (outcomeAt (actionAt model action.val) outcome.val).clock C)
    (hpindex : (sourceState model action.val).pools.val.length < Usize.max)
    (hnindex : N < Usize.max) (htermcap : 4 * T + 4 < Usize.max)
    (hcashcap : 2 * (C + (N + 1) * (max C T + 1)) + 4 < Usize.max)
    (hwealthcap : 2 * (((sourceState model action.val).pools.val.length + 1) *
      (C + N * (max C T + 1) + C + 1)) + 4 < Usize.max)
    (hallocationcap : 2 * (C + N * (max C T + 1) + V + C +
      (sourceState model action.val).pools.val.length * (C + N * (max C T + 1) + C + 1)) + 4 < Usize.max)
    (hlogcap : 1024 * logStorage
      ((sourceState model action.val).pools.val.length * (C + N * (max C T + 1) + C + 1) + V)
      terms.val + 4096 < Usize.max) :
    policy_certificate.outcome_gain model values action outcome terms ⦃ result =>
      match result with
      | .Established interval => GainFacts model action.val outcome.val interval
          (3 * (4 * logStorage
            ((sourceState model action.val).pools.val.length * (C + N * (max C T + 1) + C + 1) + V)
            terms.val + 8) + 1)
      | .Refuted _ _ _ | .Rejected _ => True ⦄ := by
  let act := actionAt model action.val
  let out := outcomeAt act outcome.val
  let state := sourceState model action.val
  let next := successorState model action.val outcome.val
  let F := C + N * (max C T + 1)
  let W := state.pools.val.length * (F + C + 1)
  have hsv : act.from_state.val < values.val.length := by have := hvalues.1; dsimp [act]; omega
  have hnv : out.next_state.val < values.val.length := by have := hvalues.1; dsimp [out, act]; omega
  let opening := values.val[act.from_state.val]'hsv
  let nextValue := values.val[out.next_state.val]'hnv
  have how := hvalues.2.1 opening (List.getElem_mem hsv)
  have hnw := hvalues.2.1 nextValue (List.getElem_mem hnv)
  have hoValue : absQ opening = stateValue state := by
    have h := hvalues.2.2 act.from_state.val hs
    rw [List.getD_eq_getElem _ _ hsv] at h
    exact h
  have hnValue : absQ nextValue = stateValue next := by
    have h := hvalues.2.2 out.next_state.val hn
    rw [List.getD_eq_getElem _ _ hnv] at h
    exact h
  have hactread : alloc.vec.Vec.index_usize model.actions action = ok act :=
    vec_index_at model.actions action _ ha
  have houtread : alloc.vec.Vec.index_usize act.outcomes outcome = ok out :=
    vec_index_at act.outcomes outcome _ ho
  have hstateread : alloc.vec.Vec.index_usize model.states act.from_state = ok state :=
    vec_index_at model.states act.from_state _ hs
  have hnextread : alloc.vec.Vec.index_usize model.states out.next_state = ok next :=
    vec_index_at model.states out.next_state _ hn
  have hopenread : Slice.index_usize values act.from_state = ok opening :=
    eq_ok_of_spec_eq (Slice.index_usize_spec values act.from_state hsv)
  have hnvalueread : Slice.index_usize values out.next_state = ok nextValue :=
    eq_ok_of_spec_eq (Slice.index_usize_spec values out.next_state hnv)
  unfold policy_certificate.outcome_gain
  simp only [alloc.vec.Vec.index_slice_index]
  rw [hactread]; simp only [ok_bind]
  rw [houtread]; simp only [ok_bind]
  have hvalidNext : ¬ out.next_state >= alloc.vec.Vec.len model.states := by simpa [alloc.vec.Vec.len] using Nat.not_le_of_lt hn
  rw [ite_eq_right hvalidNext]
  apply WP.spec_bind (q_is_negative_spec out.clock.earliest helapsed.earliest_wf)
  intro negative hnegative
  by_cases hneg : negative = true
  · rw [ite_eq_left hneg]; simp [policy_certificate.rejected]
  · rw [ite_eq_right hneg]
    have htime : 0 ≤ absQ out.clock.earliest := le_of_not_gt (fun h => hneg (hnegative.mpr h))
    cases hlatest : out.clock.latest with
    | None =>
      simp only []
      rw [hstateread]; simp only [ok_bind]
      have hshape : alloc.vec.Vec.len out.pool_paths = alloc.vec.Vec.len state.pools :=
        UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using hd.path_count)
      simp only [hshape, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (outcome_cash_spec model action outcome B C T N ha ho hs hn hd
        hpindex hnindex htermcap hcashcap hwealthcap)
      intro cash hcash
      cases cash with
      | Rejected reason => simp [policy_certificate.rejected]
      | Refuted kind loc violation => simp [policy_certificate.refuted]
      | Established cash =>
        apply WP.spec_bind (q_is_positive_spec cash.wealth hcash.wealth_wf)
        intro positive hpositive
        by_cases hpos : positive = true
        · rw [ite_eq_left hpos]
          have hclosing : 0 < absQ cash.wealth := hpositive.mp hpos
          rw [hnextread]; simp only [ok_bind]
          rw [hnvalueread]; simp only [ok_bind]
          have hcashshape : cash.final_cash.val.length = next.pools.val.length :=
            hcash.native_cash.1.trans hd.next_count.symm
          apply WP.spec_bind (check_successor_allocation_spec model.coordinates next nextValue cash action outcome
            F C V W hcash.native_cash.2.1 hd.next_wf hnw.1 hnw.2 hcash.wealth_wf hcash.wealth_size
            hcashshape (by rw [hcash.native_cash.1]; exact hpindex) hallocationcap)
          intro allocation hallocation
          cases allocation with
          | Rejected reason => simp [policy_certificate.rejected]
          | Refuted kind loc violation => simp [policy_certificate.refuted]
          | Established checked =>
            have hsuccessor : OutcomeAllocation model action.val outcome.val := by
              intro i hi
              have hic : i < cash.final_cash.val.length := by rw [hcash.native_cash.1]; exact hi
              have hv := hcash.native_cash.2.2 i hi
              rw [List.getD_eq_getElem _ _ hic] at hv
              have h := hallocation i hic
              dsimp only at hv
              rw [hv, hnValue, hcash.wealth_value] at h
              exact h
            rw [hopenread]; simp only [ok_bind]
            cases hopening : opening with
            | Zero => simp [policy_certificate.rejected]
            | Of sign size =>
              cases sign with
              | Neg => simp [policy_certificate.rejected]
              | Pos =>
                have hsize : PosQWF size := by simpa [hopening, QWF] using how.1
                have hsl : posQLimbs size ≤ V := by simpa [hopening, qLimbs] using how.2
                have hopenValue : absPosQ size = stateValue state := by
                  simpa [hopening, absQ, absSignQ] using hoValue
                have hopenPos : 0 < stateValue state := by rw [← hopenValue]; exact absPosQ_pos size hsize
                apply WP.spec_bind (q_over_spec cash.wealth .Pos size hcash.wealth_wf hsize
                  (by have := hcash.wealth_size; change qLimbs cash.wealth ≤ W at this; dsimp [W, F, state] at *; omega))
                intro factor ⟨hf, hfw, hfl⟩
                have hfl' : qLimbs factor ≤ W + V := by
                  have hcwl : qLimbs cash.wealth ≤ W := hcash.wealth_size
                  omega
                apply WP.spec_bind (log_interval_spec factor terms (W + V) hfw hfl' hlogcap)
                intro interval hinterval
                cases interval with
                | None => simp [policy_certificate.rejected]
                | Some interval =>
                  obtain ⟨_, hiw, hlog, hlow, hupp⟩ := hinterval
                  rw [spec_ok]
                  have hfactor : absQ factor = closingWealth model action.val outcome.val / stateValue state := by
                    simpa [absSignQ, hopenValue, hcash.wealth_value, closingWealth] using hf
                  have hbounds : (absQ interval.lower : ℝ) ≤ economicLogGain model action.val outcome.val ∧
                      economicLogGain model action.val outcome.val ≤ (absQ interval.upper : ℝ) := by
                    simpa [Encloses, economicLogGain, hfactor, state] using hlog
                  exact ⟨hiw, hlow, hupp, hbounds.1, hbounds.2,
                    htime, hopenPos, by simpa [hcash.wealth_value, closingWealth] using hclosing,
                    hcash.funded, hsuccessor⟩
        · rw [ite_eq_right hpos]; simp [policy_certificate.rejected]
    | Some latest =>
      simp only []
      have hlatestwf := helapsed.latest latest hlatest
      have he : qLimbs out.clock.earliest ≤ C := helapsed.earliest_size
      have hsize : 2 * (qLimbs latest + qLimbs out.clock.earliest) + 4 < Usize.max := by
        have hm : C ≤ max C T := le_max_left _ _
        have hm' : max C T + 1 ≤ (N + 1) * (max C T + 1) := by nlinarith
        omega
      apply WP.spec_bind (q_sub_spec latest out.clock.earliest hlatestwf.1 helapsed.earliest_wf hsize)
      intro difference ⟨_, hdwf, _⟩
      apply WP.spec_bind (q_is_negative_spec difference hdwf)
      intro unordered hunordered
      by_cases hu : unordered = true
      · rw [ite_eq_left hu]; simp [policy_certificate.rejected]
      · rw [ite_eq_right hu]
        rw [hstateread]; simp only [ok_bind]
        have hshape : alloc.vec.Vec.len out.pool_paths = alloc.vec.Vec.len state.pools :=
          UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using hd.path_count)
        simp only [hshape, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (outcome_cash_spec model action outcome B C T N ha ho hs hn hd
          hpindex hnindex htermcap hcashcap hwealthcap)
        intro cash hcash
        cases cash with
        | Rejected reason => simp [policy_certificate.rejected]
        | Refuted kind loc violation => simp [policy_certificate.refuted]
        | Established cash =>
          apply WP.spec_bind (q_is_positive_spec cash.wealth hcash.wealth_wf)
          intro positive hpositive
          by_cases hpos : positive = true
          · rw [ite_eq_left hpos]
            have hclosing : 0 < absQ cash.wealth := hpositive.mp hpos
            rw [hnextread]; simp only [ok_bind]
            rw [hnvalueread]; simp only [ok_bind]
            have hcashshape : cash.final_cash.val.length = next.pools.val.length :=
              hcash.native_cash.1.trans hd.next_count.symm
            apply WP.spec_bind (check_successor_allocation_spec model.coordinates next nextValue cash action outcome
              F C V W hcash.native_cash.2.1 hd.next_wf hnw.1 hnw.2 hcash.wealth_wf hcash.wealth_size
              hcashshape (by rw [hcash.native_cash.1]; exact hpindex) hallocationcap)
            intro allocation hallocation
            cases allocation with
            | Rejected reason => simp [policy_certificate.rejected]
            | Refuted kind loc violation => simp [policy_certificate.refuted]
            | Established checked =>
              have hsuccessor : OutcomeAllocation model action.val outcome.val := by
                intro i hi
                have hic : i < cash.final_cash.val.length := by rw [hcash.native_cash.1]; exact hi
                have hv := hcash.native_cash.2.2 i hi
                rw [List.getD_eq_getElem _ _ hic] at hv
                have h := hallocation i hic
                dsimp only at hv
                rw [hv, hnValue, hcash.wealth_value] at h
                exact h
              rw [hopenread]; simp only [ok_bind]
              cases hopening : opening with
              | Zero => simp [policy_certificate.rejected]
              | Of sign size =>
                cases sign with
                | Neg => simp [policy_certificate.rejected]
                | Pos =>
                  have hsize : PosQWF size := by simpa [hopening, QWF] using how.1
                  have hsl : posQLimbs size ≤ V := by simpa [hopening, qLimbs] using how.2
                  have hopenValue : absPosQ size = stateValue state := by
                    simpa [hopening, absQ, absSignQ] using hoValue
                  have hopenPos : 0 < stateValue state := by rw [← hopenValue]; exact absPosQ_pos size hsize
                  apply WP.spec_bind (q_over_spec cash.wealth .Pos size hcash.wealth_wf hsize
                    (by have := hcash.wealth_size; change qLimbs cash.wealth ≤ W at this; dsimp [W, F, state] at *; omega))
                  intro factor ⟨hf, hfw, hfl⟩
                  have hfl' : qLimbs factor ≤ W + V := by
                    have hcwl : qLimbs cash.wealth ≤ W := hcash.wealth_size
                    omega
                  apply WP.spec_bind (log_interval_spec factor terms (W + V) hfw hfl' hlogcap)
                  intro interval hinterval
                  cases interval with
                  | None => simp [policy_certificate.rejected]
                  | Some interval =>
                    obtain ⟨_, hiw, hlog, hlow, hupp⟩ := hinterval
                    rw [spec_ok]
                    have hfactor : absQ factor = closingWealth model action.val outcome.val / stateValue state := by
                      simpa [absSignQ, hopenValue, hcash.wealth_value, closingWealth] using hf
                    have hbounds : (absQ interval.lower : ℝ) ≤ economicLogGain model action.val outcome.val ∧
                        economicLogGain model action.val outcome.val ≤ (absQ interval.upper : ℝ) := by
                      simpa [Encloses, economicLogGain, hfactor, state] using hlog
                    exact ⟨hiw, hlow, hupp, hbounds.1, hbounds.2,
                      htime, hopenPos, by simpa [hcash.wealth_value, closingWealth] using hclosing,
                      hcash.funded, hsuccessor⟩
          · rw [ite_eq_right hpos]; simp [policy_certificate.rejected]


private theorem pool_is_duplicate_spec (state : policy_certificate.PolicyState) (pool : Std.Usize)
    (hp : pool.val < state.pools.val.length) (hlen : state.pools.val.length < Usize.max) :
    policy_certificate.pool_is_duplicate state pool ⦃ duplicate =>
      duplicate = true ↔ ∃ j, j < pool.val ∧ (poolAt state j).pool_id = (poolAt state pool.val).pool_id ⦄ := by
  unfold policy_certificate.pool_is_duplicate policy_certificate.pool_is_duplicate_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => pool.val - i.val)
    (inv := fun i : Std.Usize => i.val ≤ pool.val ∧
      ∀ j, j < i.val → (poolAt state j).pool_id ≠ (poolAt state pool.val).pool_id)
  · intro i ⟨hile, hprior⟩
    unfold policy_certificate.pool_is_duplicate_loop.body
    by_cases hlt : i < pool
    · rw [ite_eq_left hlt]
      have hi : i.val < pool.val := hlt
      have hil : i.val < state.pools.val.length := by omega
      have hpool : poolAt state pool.val = state.pools.val[pool.val]'hp := by
        unfold poolAt; rw [List.getD_eq_getElem _ _ hp]
      have hcurrent : poolAt state i.val = state.pools.val[i.val]'hil := by
        unfold poolAt; rw [List.getD_eq_getElem _ _ hil]
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec state.pools i hil)]
      simp only [ok_bind]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec state.pools pool hp)]
      simp only [ok_bind]
      by_cases heq : (state.pools.val[i.val]'hil).pool_id = (state.pools.val[pool.val]'hp).pool_id
      · rw [ite_eq_left heq, spec_ok]
        exact ⟨fun _ => ⟨i.val, hi, by simpa [hcurrent, hpool] using heq⟩, fun _ => rfl⟩
      · rw [ite_eq_right heq]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hn
        have hnv : next.val = i.val + 1 := by simpa using hn
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj
        by_cases hji : j < i.val
        · exact hprior j hji
        · have hji : j = i.val := by omega
          subst j
          simpa [hcurrent, hpool] using heq
    · rw [ite_eq_right hlt, spec_ok]
      have hi : i.val = pool.val := by have : ¬ i.val < pool.val := hlt; omega
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨j, hj, heq⟩
      exact hprior j (by omega) heq
  · simp

def PoolFacts (state reference : policy_certificate.PolicyState) (count : Nat) : Prop :=
  ∀ j, j < count →
    (poolAt state j).pool_id = (poolAt reference j).pool_id ∧
    (poolAt state j).unit_id = (poolAt reference j).unit_id ∧
    0 ≤ absQ (poolAt state j).opening_cash ∧ 0 < absQ (poolAt state j).numeraire_rate ∧
    ∀ k, k < j → (poolAt state k).pool_id ≠ (poolAt state j).pool_id

structure StateFacts (state reference : policy_certificate.PolicyState) : Prop where
  pool_count : state.pools.val.length = reference.pools.val.length
  pool_facts : PoolFacts state reference state.pools.val.length
  positive : 0 < stateValue state

/-- State domain admission verifies identities, unique segregation, and positive valuation. -/
theorem check_state_spec (state reference : policy_certificate.PolicyState) (C : Nat)
    (hwf : ∀ pool ∈ state.pools.val, PoolWF pool C)
    (hlen : state.pools.val.length < Usize.max)
    (hcap : 2 * ((state.pools.val.length + 1) * (2 * C + 1)) + 4 < Usize.max) :
    policy_certificate.check_state state reference ⦃ result =>
      match result with
      | .Established value => QWF value ∧ absQ value = stateValue state ∧
          qLimbs value ≤ state.pools.val.length * (2 * C + 1) ∧ StateFacts state reference
      | .Refuted _ _ _ | .Rejected _ => True ⦄ := by
  unfold policy_certificate.check_state
  by_cases hshape : alloc.vec.Vec.len state.pools = alloc.vec.Vec.len reference.pools
  · simp only [hshape, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hshapev : state.pools.val.length = reference.pools.val.length := by
      simpa [alloc.vec.Vec.len] using congrArg UScalar.val hshape
    unfold policy_certificate.check_state_loop
    apply loop.spec_decr_nat
      (measure := fun i : Std.Usize => state.pools.val.length - i.val)
      (inv := fun i : Std.Usize => i.val ≤ state.pools.val.length ∧ PoolFacts state reference i.val)
    · intro i ⟨hile, hprior⟩
      unfold policy_certificate.check_state_loop.body
      by_cases hlt : i < alloc.vec.Vec.len state.pools
      · rw [ite_eq_left hlt]
        have hi : i.val < state.pools.val.length := by simpa [alloc.vec.Vec.len] using hlt
        have hir : i.val < reference.pools.val.length := by omega
        let pool := state.pools.val[i.val]'hi
        let ref := reference.pools.val[i.val]'hir
        have hw := hwf pool (List.getElem_mem hi)
        have hpget : poolAt state i.val = pool := by unfold poolAt; rw [List.getD_eq_getElem _ _ hi]
        have hrget : poolAt reference i.val = ref := by unfold poolAt; rw [List.getD_eq_getElem _ _ hir]
        simp only [alloc.vec.Vec.index_slice_index]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec state.pools i hi)]
        simp only [ok_bind]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec reference.pools i hir)]
        simp only [ok_bind]
        by_cases hpid : pool.pool_id = ref.pool_id
        · dsimp only [pool, ref] at hpid
          simp only [hpid, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          by_cases huid : pool.unit_id = ref.unit_id
          · dsimp only [pool, ref] at huid
            simp only [huid, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            apply WP.spec_bind (q_is_negative_spec pool.opening_cash hw.cash_wf)
            intro negative hnegative
            by_cases hneg : negative = true
            · rw [ite_eq_left hneg]; simp [policy_certificate.rejected]
            · rw [ite_eq_right hneg]
              have hnonneg : 0 ≤ absQ pool.opening_cash := le_of_not_gt (fun h => hneg (hnegative.mpr h))
              apply WP.spec_bind (q_is_positive_spec pool.numeraire_rate hw.rate_wf)
              intro positive hpositive
              by_cases hpos : positive = true
              · rw [ite_eq_left hpos]
                apply WP.spec_bind (pool_is_duplicate_spec state i hi hlen)
                intro duplicate hduplicate
                by_cases hdup : duplicate = true
                · rw [ite_eq_left hdup]; simp [policy_certificate.rejected]
                · rw [ite_eq_right hdup]
                  apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
                  intro next hn
                  have hnv : next.val = i.val + 1 := by simpa using hn
                  rw [spec_ok]
                  refine ⟨⟨by omega, ?_⟩, by omega⟩
                  intro j hj
                  by_cases hji : j < i.val
                  · exact hprior j hji
                  · have hji : j = i.val := by omega
                    subst j
                    refine ⟨by simpa [hpget, hrget] using hpid, by simpa [hpget, hrget] using huid,
                      by simpa [hpget] using hnonneg, by simpa [hpget] using hpositive.mp hpos, ?_⟩
                    intro k hk heq
                    exact hdup (hduplicate.mpr ⟨k, hk, heq⟩)
              · rw [ite_eq_right hpos]; simp [policy_certificate.rejected]
          · have hne : (pool.unit_id != ref.unit_id) = true := by simp [huid]
            rw [ite_eq_left hne]; simp [policy_certificate.rejected]
        · have hne : (pool.pool_id != ref.pool_id) = true := by simp [hpid]
          rw [ite_eq_left hne]; simp [policy_certificate.rejected]
      · rw [ite_eq_right hlt]
        have hi : i.val = state.pools.val.length := by
          have : ¬ i.val < state.pools.val.length := by simpa [alloc.vec.Vec.len] using hlt
          omega
        apply WP.spec_bind (value_of_state_spec state C hwf hlen hcap)
        intro value ⟨hv, hvw, hvl⟩
        apply WP.spec_bind (q_is_positive_spec value hvw)
        intro positive hpositive
        by_cases hpos : positive = true
        · rw [ite_eq_left hpos, spec_ok]
          exact ⟨hvw, hv, hvl, hshapev, by simpa [hi] using hprior,
            by rw [← hv]; exact hpositive.mp hpos⟩
        · rw [ite_eq_right hpos]; simp [policy_certificate.rejected]
    · simp [PoolFacts]
  · have hne : (alloc.vec.Vec.len state.pools != alloc.vec.Vec.len reference.pools) = true := by simp [hshape]
    rw [ite_eq_left hne]; simp [policy_certificate.rejected]


structure ModelStateDomain (model : policy_certificate.PolicyModel) (C P : Nat) : Prop where
  state_wf : ∀ state ∈ model.states.val, ∀ pool ∈ state.pools.val, PoolWF pool C
  pool_count : ∀ state ∈ model.states.val, state.pools.val.length ≤ P

/-- The state collection returned by the actual validator carries computed, positive values and
one common, unique pool identity layout. None of those financial conclusions is assumed. -/
theorem check_state_domains_spec (model : policy_certificate.PolicyModel) (C P : Nat)
    (hd : ModelStateDomain model C P)
    (hsnonempty : 0 < model.states.val.length)
    (hanonempty : 0 < model.actions.val.length)
    (hlnonempty : 0 < model.laws.val.length)
    (hpnonempty : 0 < (stateAt model 0).pools.val.length)
    (hsindex : model.states.val.length < Usize.max) (hpindex : P < Usize.max)
    (hcap : 2 * ((P + 1) * (2 * C + 1)) + 4 < Usize.max) :
    policy_certificate.check_state_domains model ⦃ result =>
      match result with
      | .Established values => StateValues model (alloc.vec.Vec.deref values) (P * (2 * C + 1)) ∧
          ∀ state ∈ model.states.val, StateFacts state (stateAt model 0)
      | .Refuted _ _ _ | .Rejected _ => True ⦄ := by
  have hsne : model.states.length ≠ 0 := by simpa [alloc.vec.Vec.length] using Nat.ne_of_gt hsnonempty
  have hane : model.actions.length ≠ 0 := by simpa [alloc.vec.Vec.length] using Nat.ne_of_gt hanonempty
  have hlne : model.laws.length ≠ 0 := by simpa [alloc.vec.Vec.length] using Nat.ne_of_gt hlnonempty
  have hpne : (stateAt model 0).pools.length ≠ 0 := by simpa [alloc.vec.Vec.length] using Nat.ne_of_gt hpnonempty
  unfold policy_certificate.check_state_domains
  simp only [alloc.vec.Vec.is_empty, hsne, hane, hlne, decide_false, ok_bind, Bool.false_eq_true, ↓reduceIte]
  simp only [alloc.vec.Vec.index_slice_index]
  have hzero : (0#usize).val < model.states.val.length := by simpa using hsnonempty
  have hzread : alloc.vec.Vec.index_usize model.states (0#usize) = ok (stateAt model 0) :=
    vec_index_at model.states (0#usize) _ hzero
  rw [hzread]
  simp only [ok_bind, hpne, decide_false, Bool.false_eq_true, ↓reduceIte]
  unfold policy_certificate.check_state_domains_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec num.Q × Std.Usize => model.states.val.length - st.2.val)
    (inv := fun st : alloc.vec.Vec num.Q × Std.Usize => st.2.val ≤ model.states.val.length ∧
      VectorResult st.1 st.2.val (fun i => stateValue (stateAt model i)) (P * (2 * C + 1)) ∧
      ∀ (j : Nat) (_ : j < st.2.val), StateFacts (stateAt model j) (stateAt model 0))
  · rintro ⟨values, index⟩ ⟨hile, hvalues, hfacts⟩
    dsimp only at *
    unfold policy_certificate.check_state_domains_loop.body
    by_cases hlt : index < alloc.vec.Vec.len model.states
    · rw [ite_eq_left hlt]
      have hi : index.val < model.states.val.length := by simpa [alloc.vec.Vec.len] using hlt
      let state := stateAt model index.val
      have hget : state = model.states.val[index.val]'hi := by unfold state stateAt; rw [List.getD_eq_getElem _ _ hi]
      have hmem : state ∈ model.states.val := by rw [hget]; exact List.getElem_mem hi
      have hcount := hd.pool_count state hmem
      have hmul : (state.pools.val.length + 1) * (2 * C + 1) ≤ (P + 1) * (2 * C + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [alloc.vec.Vec.index_slice_index]
      have hread : alloc.vec.Vec.index_usize model.states index = ok state :=
        vec_index_at model.states index _ hi
      rw [hread]; simp only [ok_bind]
      rw [hzread]; simp only [ok_bind]
      apply WP.spec_bind (check_state_spec state (stateAt model 0) C (hd.state_wf state hmem)
        (by omega) (by omega))
      intro checked hchecked
      cases checked with
      | Rejected reason => simp [policy_certificate.rejected]
      | Refuted kind loc violation => simp [policy_certificate.refuted]
      | Established value =>
        obtain ⟨hvw, hv, hvl, hstatefacts⟩ := hchecked
        have hlv := hvalues.1
        apply WP.spec_bind (alloc.vec.Vec.push_spec values value (by omega))
        intro next hn
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro j hj
        have hjv : j.val = index.val + 1 := by simpa using hj
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [hjv]
          apply vectorResult_append values next value index.val _ _ hvalues hn hvw
            (le_trans hvl (Nat.mul_le_mul_right _ hcount)) hv
        · intro k hk
          by_cases hki : k < index.val
          · exact hfacts k hki
          · have hki : k = index.val := by omega
            subst k
            exact hstatefacts
    · rw [ite_eq_right hlt, spec_ok]
      have hi : index.val = model.states.val.length := by
        have : ¬ index.val < model.states.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      refine ⟨?_, ?_⟩
      · have hvalues' : VectorResult values model.states.val.length
          (fun i => stateValue (stateAt model i)) (P * (2 * C + 1)) := by simpa [hi] using hvalues
        exact ⟨by simpa [alloc.vec.Vec.deref] using hvalues'.1,
          hvalues'.2.1, by simpa [alloc.vec.Vec.deref] using hvalues'.2.2⟩
      · intro state hmem
        obtain ⟨i, hil, heq⟩ := List.mem_iff_getElem.mp hmem
        subst state
        have h := hfacts i (by omega)
        simpa [stateAt, List.getElem?_eq_getElem hil] using h
  · refine ⟨by simp, vectorResult_empty _ _, ?_⟩
    intro i hi
    simp at hi


def actionKey (action : policy_certificate.PolicyAction) : Std.Usize × Std.U64 :=
  (action.from_state, action.decision_id)

private theorem action_is_duplicate_spec (model : policy_certificate.PolicyModel) (action : Std.Usize)
    (ha : action.val < model.actions.val.length) (hlen : model.actions.val.length < Usize.max) :
    policy_certificate.action_is_duplicate model action ⦃ duplicate =>
      duplicate = true ↔ ∃ j, j < action.val ∧ actionKey (actionAt model j) = actionKey (actionAt model action.val) ⦄ := by
  unfold policy_certificate.action_is_duplicate policy_certificate.action_is_duplicate_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => action.val - i.val)
    (inv := fun i : Std.Usize => i.val ≤ action.val ∧
      ∀ j, j < i.val → actionKey (actionAt model j) ≠ actionKey (actionAt model action.val))
  · intro i ⟨hile, hprior⟩
    unfold policy_certificate.action_is_duplicate_loop.body
    by_cases hlt : i < action
    · rw [ite_eq_left hlt]
      have hi : i.val < action.val := hlt
      have hil : i.val < model.actions.val.length := by omega
      have haGet : actionAt model action.val = model.actions.val[action.val]'ha := by
        unfold actionAt; rw [List.getD_eq_getElem _ _ ha]
      have hiGet : actionAt model i.val = model.actions.val[i.val]'hil := by
        unfold actionAt; rw [List.getD_eq_getElem _ _ hil]
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.actions i hil)]
      simp only [ok_bind]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.actions action ha)]
      simp only [ok_bind]
      by_cases hfrom : (model.actions.val[i.val]'hil).from_state = (model.actions.val[action.val]'ha).from_state
      · rw [ite_eq_left hfrom]
        by_cases hdecision : (model.actions.val[i.val]'hil).decision_id = (model.actions.val[action.val]'ha).decision_id
        · rw [ite_eq_left hdecision, spec_ok]
          exact ⟨fun _ => ⟨i.val, hi, by simp [actionKey, haGet, hiGet, hfrom, hdecision]⟩, fun _ => rfl⟩
        · rw [ite_eq_right hdecision]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro next hn
          have hnv : next.val = i.val + 1 := by simpa using hn
          rw [spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro j hj
          by_cases hji : j < i.val
          · exact hprior j hji
          · have hji : j = i.val := by omega
            subst j
            intro heq
            have heq' := congrArg Prod.snd heq
            exact hdecision (by simpa [actionKey, hiGet, haGet] using heq')
      · rw [ite_eq_right hfrom]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hn
        have hnv : next.val = i.val + 1 := by simpa using hn
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj
        by_cases hji : j < i.val
        · exact hprior j hji
        · have hji : j = i.val := by omega
          subst j
          intro heq
          have heq' := congrArg Prod.fst heq
          exact hfrom (by simpa [actionKey, hiGet, haGet] using heq')
    · rw [ite_eq_right hlt, spec_ok]
      have hi : i.val = action.val := by have : ¬ i.val < action.val := hlt; omega
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨j, hj, heq⟩
      exact hprior j (by omega) heq
  · simp

structure ActionDomain (model : policy_certificate.PolicyModel) (action B C T N : Nat) : Prop where
  from_index : (actionAt model action).from_state.val < model.states.val.length
  nonempty : 0 < (actionAt model action).outcomes.val.length
  outcome_index : (actionAt model action).outcomes.val.length < Usize.max
  next_index : ∀ o, o < (actionAt model action).outcomes.val.length →
    (outcomeAt (actionAt model action) o).next_state.val < model.states.val.length
  clock_fits : ∀ o, o < (actionAt model action).outcomes.val.length → ClockFits (outcomeAt (actionAt model action) o).clock C
  outcome_domain : ∀ o, o < (actionAt model action).outcomes.val.length →
    OutcomeDomain (sourceState model action) (successorState model action o)
      (outcomeAt (actionAt model action) o).pool_paths B C T N

structure ActionResources (model : policy_certificate.PolicyModel) (action C T N V : Nat)
    (terms : Std.U64) : Prop where
  pool_index : (sourceState model action).pools.val.length < Usize.max
  posting_index : N < Usize.max
  term_cap : 4 * T + 4 < Usize.max
  cash_cap : 2 * (C + (N + 1) * (max C T + 1)) + 4 < Usize.max
  wealth_cap : 2 * (((sourceState model action).pools.val.length + 1) *
    (C + N * (max C T + 1) + C + 1)) + 4 < Usize.max
  allocation_cap : 2 * (C + N * (max C T + 1) + V + C +
    (sourceState model action).pools.val.length * (C + N * (max C T + 1) + C + 1)) + 4 < Usize.max
  log_cap : 1024 * logStorage
    ((sourceState model action).pools.val.length * (C + N * (max C T + 1) + C + 1) + V)
    terms.val + 4096 < Usize.max

def actionGainStorage (model : policy_certificate.PolicyModel) (action C T N V : Nat)
    (terms : Std.U64) : Nat :=
  3 * (4 * logStorage
    ((sourceState model action).pools.val.length * (C + N * (max C T + 1) + C + 1) + V)
    terms.val + 8) + 1

def intervalAt (intervals : alloc.vec.Vec logarithm.LogInterval) (i : Nat) : logarithm.LogInterval :=
  intervals.val.getD i { lower := .Zero, upper := .Zero }

def GainRow (model : policy_certificate.PolicyModel) (action count : Nat)
    (intervals : alloc.vec.Vec logarithm.LogInterval) (L : Nat) : Prop :=
  intervals.val.length = count ∧ ∀ o, o < count → GainFacts model action o (intervalAt intervals o) L

private theorem gainRow_append (model : policy_certificate.PolicyModel) (action count L : Nat)
    (row next : alloc.vec.Vec logarithm.LogInterval) (interval : logarithm.LogInterval)
    (hrow : GainRow model action count row L) (hnext : next.val = row.val ++ [interval])
    (hinterval : GainFacts model action count interval L) : GainRow model action (count + 1) next L := by
  refine ⟨by simp [hnext, hrow.1], ?_⟩
  intro j hj
  unfold intervalAt
  rw [hnext]
  by_cases hjn : j < count
  · rw [List.getD_append _ _ _ _ (by have := hrow.1; omega)]
    exact hrow.2 j hjn
  · have hjeq : j = count := by omega
    subst j
    rw [List.getD_append_right _ _ _ _ (by have := hrow.1; omega), hrow.1]
    simpa using hinterval

/-- Every structural outcome is evaluated before any law's probabilities are read. -/
theorem action_gains_spec (model : policy_certificate.PolicyModel) (values : Slice num.Q)
    (action : Std.Usize) (terms : Std.U64) (B C T N V : Nat)
    (ha : action.val < model.actions.val.length) (haindex : model.actions.val.length < Usize.max)
    (hd : ActionDomain model action.val B C T N)
    (hr : ActionResources model action.val C T N V terms)
    (hvalues : StateValues model values V) :
    policy_certificate.action_gains model values action terms ⦃ result =>
      match result with
      | .Established row => GainRow model action.val (actionAt model action.val).outcomes.val.length row
          (actionGainStorage model action.val C T N V terms) ∧
          ∀ j, j < action.val → actionKey (actionAt model j) ≠ actionKey (actionAt model action.val)
      | .Refuted _ _ _ | .Rejected _ => True ⦄ := by
  let act := actionAt model action.val
  have houtcomeindex : act.outcomes.val.length < Usize.max := hd.outcome_index
  have haread : alloc.vec.Vec.index_usize model.actions action = ok act :=
    vec_index_at model.actions action _ ha
  unfold policy_certificate.action_gains
  simp only [alloc.vec.Vec.index_slice_index]
  rw [haread]; simp only [ok_bind]
  have hfrom : ¬ act.from_state >= alloc.vec.Vec.len model.states := by
    simpa [alloc.vec.Vec.len] using Nat.not_le_of_lt hd.from_index
  rw [ite_eq_right hfrom]
  have hne : act.outcomes.length ≠ 0 := by simpa [alloc.vec.Vec.length] using Nat.ne_of_gt hd.nonempty
  simp only [alloc.vec.Vec.is_empty, hne, decide_false, ok_bind, Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (action_is_duplicate_spec model action ha haindex)
  intro duplicate hduplicate
  by_cases hdup : duplicate = true
  · rw [ite_eq_left hdup]; simp [policy_certificate.rejected]
  · rw [ite_eq_right hdup]
    have hnew : ∀ j, j < action.val → actionKey (actionAt model j) ≠ actionKey (actionAt model action.val) := by
      intro j hj heq
      exact hdup (hduplicate.mpr ⟨j, hj, heq⟩)
    unfold policy_certificate.action_gains_loop
    apply loop.spec_decr_nat
      (measure := fun st : alloc.vec.Vec logarithm.LogInterval × Std.Usize => act.outcomes.val.length - st.2.val)
      (inv := fun st : alloc.vec.Vec logarithm.LogInterval × Std.Usize =>
        st.2.val ≤ act.outcomes.val.length ∧
        GainRow model action.val st.2.val st.1 (actionGainStorage model action.val C T N V terms))
    · rintro ⟨row, outcome⟩ ⟨hile, hrow⟩
      dsimp only at *
      unfold policy_certificate.action_gains_loop.body
      simp only [alloc.vec.Vec.index_slice_index]
      rw [haread]; simp only [ok_bind]
      by_cases hlt : outcome < alloc.vec.Vec.len act.outcomes
      · rw [ite_eq_left hlt]
        have ho : outcome.val < act.outcomes.val.length := by simpa [alloc.vec.Vec.len] using hlt
        apply WP.spec_bind (outcome_gain_spec model values action outcome terms B C T N V
          ha ho hd.from_index (hd.next_index outcome.val ho) (hd.outcome_domain outcome.val ho)
          hvalues (hd.clock_fits outcome.val ho) hr.pool_index hr.posting_index hr.term_cap hr.cash_cap
          hr.wealth_cap hr.allocation_cap hr.log_cap)
        intro gain hgain
        cases gain with
        | Rejected reason => simp [policy_certificate.rejected]
        | Refuted kind loc violation => simp [policy_certificate.refuted]
        | Established interval =>
          have hlen := hrow.1
          apply WP.spec_bind (alloc.vec.Vec.push_spec row interval (by omega))
          intro next hn
          apply WP.spec_bind (Usize.add_spec (x := outcome) (y := 1#usize) (by simp; omega))
          intro j hj
          have hjv : j.val = outcome.val + 1 := by simpa using hj
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          rw [hjv]
          exact gainRow_append model action.val outcome.val _ row next interval hrow hn hgain
      · rw [ite_eq_right hlt, spec_ok]
        have hi : outcome.val = act.outcomes.val.length := by
          have : ¬ outcome.val < act.outcomes.val.length := by simpa [alloc.vec.Vec.len] using hlt
          omega
        exact ⟨by simpa [hi] using hrow, hnew⟩
    · simp [GainRow, alloc.vec.Vec.new]


theorem GainFacts.enlarge {model : policy_certificate.PolicyModel} {action outcome L M : Nat}
    {interval : logarithm.LogInterval} (h : GainFacts model action outcome interval L) (hle : L ≤ M) :
    GainFacts model action outcome interval M :=
  ⟨h.interval_wf, le_trans h.lower_size hle, le_trans h.upper_size hle,
    h.lower_bound, h.upper_bound, h.economics⟩

theorem GainRow.enlarge {model : policy_certificate.PolicyModel} {action count L M : Nat}
    {row : alloc.vec.Vec logarithm.LogInterval} (h : GainRow model action count row L) (hle : L ≤ M) :
    GainRow model action count row M := ⟨h.1, fun i hi => (h.2 i hi).enlarge hle⟩

def gainRowAt (rows : alloc.vec.Vec (alloc.vec.Vec logarithm.LogInterval)) (i : Nat) : alloc.vec.Vec logarithm.LogInterval :=
  rows.val.getD i (alloc.vec.Vec.new _)

def ActionGains (model : policy_certificate.PolicyModel) (action : Nat)
    (row : alloc.vec.Vec logarithm.LogInterval) (L : Nat) : Prop :=
  GainRow model action (actionAt model action).outcomes.val.length row L ∧
  ∀ j, j < action → actionKey (actionAt model j) ≠ actionKey (actionAt model action)

def AllGains (model : policy_certificate.PolicyModel)
    (rows : alloc.vec.Vec (alloc.vec.Vec logarithm.LogInterval)) (L : Nat) : Prop :=
  rows.val.length = model.actions.val.length ∧
  ∀ action, action < model.actions.val.length → ActionGains model action (gainRowAt rows action) L

/-- This collection covers all declared outcomes of all actions independently of every law's
probabilities. A zero posterior weight cannot remove a path from its funding proof. -/
theorem all_action_gains_spec (model : policy_certificate.PolicyModel) (values : Slice num.Q)
    (terms : Std.U64) (B C T N V L : Nat)
    (hd : ∀ action, action < model.actions.val.length → ActionDomain model action B C T N)
    (hr : ∀ action, action < model.actions.val.length → ActionResources model action C T N V terms)
    (hbound : ∀ action, action < model.actions.val.length → actionGainStorage model action C T N V terms ≤ L)
    (hindex : model.actions.val.length < Usize.max) (hvalues : StateValues model values V) :
    policy_certificate.all_action_gains model values terms ⦃ result =>
      match result with
      | .Established rows => AllGains model rows L
      | .Refuted _ _ _ | .Rejected _ => True ⦄ := by
  unfold policy_certificate.all_action_gains policy_certificate.all_action_gains_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec (alloc.vec.Vec logarithm.LogInterval) × Std.Usize => model.actions.val.length - st.2.val)
    (inv := fun st : alloc.vec.Vec (alloc.vec.Vec logarithm.LogInterval) × Std.Usize =>
      st.2.val ≤ model.actions.val.length ∧ st.1.val.length = st.2.val ∧
      ∀ action, action < st.2.val → ActionGains model action (gainRowAt st.1 action) L)
  · rintro ⟨rows, action⟩ ⟨hile, hlength, hprior⟩
    dsimp only at *
    unfold policy_certificate.all_action_gains_loop.body
    by_cases hlt : action < alloc.vec.Vec.len model.actions
    · rw [ite_eq_left hlt]
      have ha : action.val < model.actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
      apply WP.spec_bind (action_gains_spec model values action terms B C T N V ha hindex
        (hd action.val ha) (hr action.val ha) hvalues)
      intro row hrow
      cases row with
      | Rejected reason => simp [policy_certificate.rejected]
      | Refuted kind loc violation => simp [policy_certificate.refuted]
      | Established row =>
        have hcurrent : ActionGains model action.val row L :=
          ⟨hrow.1.enlarge (hbound action.val ha), hrow.2⟩
        apply WP.spec_bind (alloc.vec.Vec.push_spec rows row (by omega))
        intro next hn
        apply WP.spec_bind (Usize.add_spec (x := action) (y := 1#usize) (by simp; omega))
        intro j hj
        have hjv : j.val = action.val + 1 := by simpa using hj
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, by simp [hn, hlength, hjv], ?_⟩, by omega⟩
        intro k hk
        unfold gainRowAt
        rw [hn]
        by_cases hki : k < action.val
        · rw [List.getD_append _ _ _ _ (by omega)]
          exact hprior k hki
        · have hki : k = action.val := by omega
          subst k
          rw [List.getD_append_right _ _ _ _ (by omega), hlength]
          simpa using hcurrent
    · rw [ite_eq_right hlt, spec_ok]
      have hi : action.val = model.actions.val.length := by
        have : ¬ action.val < model.actions.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      exact ⟨by omega, by simpa [hi] using hprior⟩
  · simp

end SemArb.Realization.PolicyCertificate
