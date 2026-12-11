import SemArb.Realization.PolicyChoice

/-! Binding a certified action to its complete native execution plan. The predicates use
the actual occurrence, governing-term and segregated-pool identities. Source interpretation
remains a premise of the source compiler, rather than a consequence of having an identifier. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace SemArb.Realization.PolicyBinding

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open scoped BigOperators

abbrev PostingKey := Std.U64 × Std.U64 × Std.U64

def postingKey (reference : policy_binding.PolicyPostingRef) : PostingKey :=
  (reference.pool_id, reference.occurrence_id, reference.term_id)

theorem ref_matches_spec (reference : policy_binding.PolicyPostingRef)
    (pool occurrence term : Std.U64) :
    policy_binding.ref_matches reference pool occurrence term
      ⦃ found => found = true ↔ postingKey reference = (pool, occurrence, term) ⦄ := by
  unfold policy_binding.ref_matches
  split <;> simp_all [spec_ok, postingKey, Prod.mk.injEq]
  split <;> simp_all [spec_ok]

def matchCount (claim : Nat → Prop) [DecidablePred claim] (count : Nat) : Nat :=
  ∑ index ∈ Finset.range count, if claim index then 1 else 0

theorem matchCount_le (claim : Nat → Prop) [DecidablePred claim] (count : Nat) :
    matchCount claim count ≤ count := by
  calc
    matchCount claim count ≤ ∑ _index ∈ Finset.range count, 1 := by
      apply Finset.sum_le_sum
      intro index _
      split <;> omega
    _ = count := by simp

def countIndicesBody (length : Std.Usize) (test : Std.Usize → Result Bool)
    (count index : Std.Usize) : Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize) := do
  if index < length then
    let found ← test index
    let nextCount ← if found then count + 1#usize else ok count
    let nextIndex ← index + 1#usize
    ok (.cont (nextCount, nextIndex))
  else ok (.done count)

def countIndices (length : Std.Usize) (test : Std.Usize → Result Bool) : Result Std.Usize :=
  loop (fun (count, index) => countIndicesBody length test count index) (0#usize, 0#usize)

private theorem count_increment_spec (count : Std.Usize) (found : Bool)
    (hcap : count.val < Usize.max) :
    (if found then count + 1#usize else ok count)
      ⦃ result => result.val = count.val + (if found then 1 else 0) ⦄ := by
  cases found
  · simp [spec_ok]
  · simp only [↓reduceIte]
    apply spec_mono (Usize.add_spec (x := count) (y := 1#usize) (by simp; omega))
    intro result hr
    simpa using hr

theorem countIndices_spec (length : Std.Usize) (test : Std.Usize → Result Bool)
    (claim : Nat → Prop) [DecidablePred claim] (hlen : length.val < Usize.max)
    (htest : ∀ index : Std.Usize, index.val < length.val →
      test index ⦃ found => found = true ↔ claim index.val ⦄) :
    countIndices length test ⦃ result => result.val = matchCount claim length.val ⦄ := by
  unfold countIndices
  apply loop.spec_decr_nat
    (measure := fun st : Std.Usize × Std.Usize => length.val - st.2.val)
    (inv := fun st : Std.Usize × Std.Usize => st.2.val ≤ length.val ∧
      st.1.val = matchCount claim st.2.val)
  · rintro ⟨count, index⟩ ⟨hile, hcount⟩
    dsimp only at *
    unfold countIndicesBody
    by_cases hi : index < length
    · rw [ite_eq_left hi]
      have hiv : index.val < length.val := by simpa using hi
      have hcountle : count.val ≤ index.val := by rw [hcount]; exact matchCount_le claim index.val
      apply WP.spec_bind (htest index hiv)
      intro found hfound
      apply WP.spec_bind (count_increment_spec count found (by omega))
      intro nextCount hnextCount
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro nextIndex hnextIndex
      have hn : nextIndex.val = index.val + 1 := by simpa using hnextIndex
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hnextCount, hn, hcount]
      simp only [matchCount, Finset.sum_range_succ]
      congr 1
      simp only [hfound]
    · rw [ite_eq_right hi, spec_ok]
      have hieq : index.val = length.val := by
        have : ¬ index.val < length.val := by simpa using hi
        omega
      simpa [hieq] using hcount
  · simp [matchCount]

def referenceKeyAt (references : List policy_binding.PolicyPostingRef) (index : Nat) :
    Option PostingKey := (references[index]?).map postingKey

def referenceCount (references : List policy_binding.PolicyPostingRef)
    (reference : policy_binding.PolicyPostingRef) : Nat :=
  matchCount (fun index => referenceKeyAt references index = some (postingKey reference)) references.length

theorem referenceCount_le (references : List policy_binding.PolicyPostingRef)
    (reference : policy_binding.PolicyPostingRef) :
    referenceCount references reference ≤ references.length := matchCount_le _ _

theorem refs_count_spec (references : Slice policy_binding.PolicyPostingRef)
    (reference : policy_binding.PolicyPostingRef) (hlen : references.val.length < Usize.max) :
    policy_binding.refs_count references reference
      ⦃ result => result.val = referenceCount references.val reference ⦄ := by
  let test : Std.Usize → Result Bool := fun index => do
    let entry ← Slice.index_usize references index
    policy_binding.ref_matches entry reference.pool_id reference.occurrence_id reference.term_id
  have htest : ∀ index : Std.Usize, index.val < (Slice.len references).val →
      test index ⦃ found => found = true ↔
        referenceKeyAt references.val index.val = some (postingKey reference) ⦄ := by
    intro index hi
    have hiv : index.val < references.val.length := by simpa [Slice.len] using hi
    dsimp only [test]
    apply WP.spec_bind (Slice.index_usize_spec references index (by simpa [Slice.length] using hiv))
    intro entry hentry
    subst entry
    apply spec_mono (ref_matches_spec (references.val[index.val]'hiv)
      reference.pool_id reference.occurrence_id reference.term_id)
    intro result hr
    simpa [referenceKeyAt, List.getElem?_eq_getElem hiv, postingKey] using hr
  have hs := countIndices_spec (Slice.len references) test
    (fun index => referenceKeyAt references.val index = some (postingKey reference)) hlen htest
  simpa [countIndices, countIndicesBody, test, policy_binding.refs_count,
    policy_binding.refs_count_loop, policy_binding.refs_count_loop.body,
    Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_assoc, referenceCount, Slice.len] using hs

def cashPostingKey (pool : Std.U64) (posting : policy_certificate.PolicyPosting) : PostingKey :=
  (pool, posting.posting.occurrence_id, posting.posting.term_id)

def cashPostingKeyAt (pool : Std.U64) (postings : List policy_certificate.PolicyPosting)
    (index : Nat) : Option PostingKey := (postings[index]?).map (cashPostingKey pool)

def cashPostingCount (pool : Std.U64) (postings : List policy_certificate.PolicyPosting)
    (reference : policy_binding.PolicyPostingRef) : Nat :=
  matchCount (fun index => cashPostingKeyAt pool postings index = some (postingKey reference)) postings.length

theorem cashPostingCount_le (pool : Std.U64) (postings : List policy_certificate.PolicyPosting)
    (reference : policy_binding.PolicyPostingRef) :
    cashPostingCount pool postings reference ≤ postings.length := matchCount_le _ _

theorem postings_count_spec (pool : Std.U64) (postings : Slice policy_certificate.PolicyPosting)
    (reference : policy_binding.PolicyPostingRef) (hlen : postings.val.length < Usize.max) :
    policy_binding.postings_count pool postings reference
      ⦃ result => result.val = cashPostingCount pool postings.val reference ⦄ := by
  let test : Std.Usize → Result Bool := fun index => do
    let entry ← Slice.index_usize postings index
    policy_binding.ref_matches reference pool entry.posting.occurrence_id entry.posting.term_id
  have htest : ∀ index : Std.Usize, index.val < (Slice.len postings).val →
      test index ⦃ found => found = true ↔
        cashPostingKeyAt pool postings.val index.val = some (postingKey reference) ⦄ := by
    intro index hi
    have hiv : index.val < postings.val.length := by simpa [Slice.len] using hi
    dsimp only [test]
    apply WP.spec_bind (Slice.index_usize_spec postings index (by simpa [Slice.length] using hiv))
    intro entry hentry
    subst entry
    apply spec_mono (ref_matches_spec reference pool
      (postings.val[index.val]'hiv).posting.occurrence_id (postings.val[index.val]'hiv).posting.term_id)
    intro result hr
    simpa [cashPostingKeyAt, List.getElem?_eq_getElem hiv, cashPostingKey, eq_comm] using hr
  have hs := countIndices_spec (Slice.len postings) test
    (fun index => cashPostingKeyAt pool postings.val index = some (postingKey reference)) hlen htest
  simpa [countIndices, countIndicesBody, test, policy_binding.postings_count,
    policy_binding.postings_count_loop, policy_binding.postings_count_loop.body,
    Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_assoc, cashPostingCount, Slice.len] using hs

def sumBefore (quantity : Nat → Nat) (count : Nat) : Nat :=
  ∑ index ∈ Finset.range count, quantity index

theorem sumBefore_mono (quantity : Nat → Nat) {a b : Nat} (hle : a ≤ b) :
    sumBefore quantity a ≤ sumBefore quantity b := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
    (fun _ _ _ => Nat.zero_le _)

def sumIndicesBody (length : Std.Usize) (term : Std.Usize → Result Std.Usize)
    (total index : Std.Usize) : Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize) := do
  if index < length then
    let value ← term index
    let nextTotal ← total + value
    let nextIndex ← index + 1#usize
    ok (.cont (nextTotal, nextIndex))
  else ok (.done total)

def sumIndices (length : Std.Usize) (term : Std.Usize → Result Std.Usize) : Result Std.Usize :=
  loop (fun (total, index) => sumIndicesBody length term total index) (0#usize, 0#usize)

theorem sumIndices_spec (length : Std.Usize) (term : Std.Usize → Result Std.Usize)
    (quantity : Nat → Nat) (hlen : length.val < Usize.max)
    (hcap : sumBefore quantity length.val < Usize.max)
    (hterm : ∀ index : Std.Usize, index.val < length.val →
      term index ⦃ value => value.val = quantity index.val ⦄) :
    sumIndices length term ⦃ result => result.val = sumBefore quantity length.val ⦄ := by
  unfold sumIndices
  apply loop.spec_decr_nat
    (measure := fun st : Std.Usize × Std.Usize => length.val - st.2.val)
    (inv := fun st : Std.Usize × Std.Usize => st.2.val ≤ length.val ∧
      st.1.val = sumBefore quantity st.2.val)
  · rintro ⟨total, index⟩ ⟨hile, htotal⟩
    dsimp only at *
    unfold sumIndicesBody
    by_cases hi : index < length
    · rw [ite_eq_left hi]
      have hiv : index.val < length.val := by simpa using hi
      have hsumle := sumBefore_mono quantity (show index.val + 1 ≤ length.val by omega)
      have hstep : sumBefore quantity (index.val + 1) =
          sumBefore quantity index.val + quantity index.val := by
        simp only [sumBefore, Finset.sum_range_succ]
      apply WP.spec_bind (hterm index hiv)
      intro value hvalue
      apply WP.spec_bind (Usize.add_spec (x := total) (y := value) (by omega))
      intro nextTotal hnextTotal
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro nextIndex hnextIndex
      have hn : nextIndex.val = index.val + 1 := by simpa using hnextIndex
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hn, hstep]
      simpa [htotal, hvalue] using hnextTotal
    · rw [ite_eq_right hi, spec_ok]
      have hieq : index.val = length.val := by
        have : ¬ index.val < length.val := by simpa using hi
        omega
      simpa [hieq] using htotal
  · simp [sumBefore]

def planReferencesAt (plan : policy_binding.PolicyPlanBinding) (outcome leg : Nat) :
    List policy_binding.PolicyPostingRef :=
  match plan.legs.val[leg]? with
  | none => []
  | some native =>
    match native.outcome_postings.val[outcome]? with
    | none => []
    | some references => references.val

def planReferenceCount (plan : policy_binding.PolicyPlanBinding) (outcome : Nat)
    (reference : policy_binding.PolicyPostingRef) : Nat :=
  sumBefore (fun leg => referenceCount (planReferencesAt plan outcome leg) reference) plan.legs.val.length

def planReferenceSize (plan : policy_binding.PolicyPlanBinding) (outcome : Nat) : Nat :=
  sumBefore (fun leg => (planReferencesAt plan outcome leg).length) plan.legs.val.length

theorem planReferenceCount_le (plan : policy_binding.PolicyPlanBinding) (outcome : Nat)
    (reference : policy_binding.PolicyPostingRef) :
    planReferenceCount plan outcome reference ≤ planReferenceSize plan outcome := by
  unfold planReferenceCount planReferenceSize sumBefore
  apply Finset.sum_le_sum
  intro leg _
  exact referenceCount_le _ _

theorem plan_ref_count_spec (plan : policy_binding.PolicyPlanBinding) (outcome : Std.Usize)
    (reference : policy_binding.PolicyPostingRef)
    (hlegs : plan.legs.val.length < Usize.max)
    (houtcome : ∀ leg ∈ plan.legs.val, outcome.val < leg.outcome_postings.val.length)
    (hrefs : ∀ leg ∈ plan.legs.val, ∀ references ∈ leg.outcome_postings.val,
      references.val.length < Usize.max)
    (hcap : planReferenceSize plan outcome.val < Usize.max) :
    policy_binding.plan_ref_count plan outcome reference
      ⦃ result => result.val = planReferenceCount plan outcome.val reference ⦄ := by
  let term : Std.Usize → Result Std.Usize := fun index => do
    let leg ← alloc.vec.Vec.index_usize plan.legs index
    let references ← alloc.vec.Vec.index_usize leg.outcome_postings outcome
    policy_binding.refs_count (alloc.vec.Vec.deref references) reference
  have hterm : ∀ index : Std.Usize, index.val < (alloc.vec.Vec.len plan.legs).val →
      term index ⦃ value => value.val =
        referenceCount (planReferencesAt plan outcome.val index.val) reference ⦄ := by
    intro index hi
    have hiv : index.val < plan.legs.val.length := by simpa [alloc.vec.Vec.len] using hi
    have ho := houtcome _ (List.getElem_mem hiv)
    dsimp only [term]
    apply WP.spec_bind (alloc.vec.Vec.index_usize_spec plan.legs index hiv)
    intro leg hleg
    subst leg
    apply WP.spec_bind (alloc.vec.Vec.index_usize_spec
      (plan.legs.val[index.val]'hiv).outcome_postings outcome ho)
    intro references hreferences
    subst references
    apply spec_mono (refs_count_spec (alloc.vec.Vec.deref
      ((plan.legs.val[index.val]'hiv).outcome_postings.val[outcome.val]'ho)) reference
      (by simpa [alloc.vec.Vec.deref] using
        hrefs _ (List.getElem_mem hiv) _ (List.getElem_mem ho)))
    intro result hr
    simpa [planReferencesAt, List.getElem?_eq_getElem hiv, List.getElem?_eq_getElem ho,
      alloc.vec.Vec.deref] using hr
  have hsum : sumBefore
      (fun leg => referenceCount (planReferencesAt plan outcome.val leg) reference)
      (alloc.vec.Vec.len plan.legs).val < Usize.max :=
    lt_of_le_of_lt (planReferenceCount_le plan outcome.val reference) hcap
  have hs := sumIndices_spec (alloc.vec.Vec.len plan.legs) term
    (fun leg => referenceCount (planReferencesAt plan outcome.val leg) reference) hlegs hsum hterm
  simpa [sumIndices, sumIndicesBody, term, policy_binding.plan_ref_count,
    policy_binding.plan_ref_count_loop, policy_binding.plan_ref_count_loop.body,
    alloc.vec.Vec.index_slice_index, Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_assoc,
    planReferenceCount, alloc.vec.Vec.len] using hs

def pathPostingsAt (paths : List policy_certificate.PolicyPoolPath) (pool : Nat) :
    List policy_certificate.PolicyPosting :=
  match paths[pool]? with
  | none => []
  | some path => path.postings.val

def poolReferenceCount (state : policy_certificate.PolicyState)
    (paths : List policy_certificate.PolicyPoolPath) (reference : policy_binding.PolicyPostingRef)
    (pool : Nat) : Nat :=
  match state.pools.val[pool]? with
  | none => 0
  | some source => cashPostingCount source.pool_id (pathPostingsAt paths pool) reference

def modelReferenceCount (state : policy_certificate.PolicyState)
    (paths : List policy_certificate.PolicyPoolPath) (reference : policy_binding.PolicyPostingRef) : Nat :=
  sumBefore (poolReferenceCount state paths reference) paths.length

def modelReferenceSize (paths : List policy_certificate.PolicyPoolPath) : Nat :=
  sumBefore (fun pool => (pathPostingsAt paths pool).length) paths.length

theorem modelReferenceCount_le (state : policy_certificate.PolicyState)
    (paths : List policy_certificate.PolicyPoolPath) (reference : policy_binding.PolicyPostingRef) :
    modelReferenceCount state paths reference ≤ modelReferenceSize paths := by
  unfold modelReferenceCount modelReferenceSize sumBefore
  apply Finset.sum_le_sum
  intro pool _
  unfold poolReferenceCount
  split
  · omega
  · exact cashPostingCount_le _ _ _

theorem model_ref_count_loop_spec (states : alloc.vec.Vec policy_certificate.PolicyState)
    (state : Std.Usize) (paths : alloc.vec.Vec policy_certificate.PolicyPoolPath)
    (reference : policy_binding.PolicyPostingRef)
    (hs : state.val < states.val.length)
    (hpaths : paths.val.length < Usize.max)
    (hshape : paths.val.length = (states.val[state.val]'hs).pools.val.length)
    (hpostings : ∀ path ∈ paths.val, path.postings.val.length < Usize.max)
    (hcap : modelReferenceSize paths.val < Usize.max) :
    policy_binding.model_ref_count_loop states reference state paths (0#usize) (0#usize)
      ⦃ result => result.val = modelReferenceCount (states.val[state.val]'hs) paths.val reference ⦄ := by
  let term : Std.Usize → Result Std.Usize := fun index => do
    let source ← alloc.vec.Vec.index_usize states state
    let pool ← alloc.vec.Vec.index_usize source.pools index
    let path ← alloc.vec.Vec.index_usize paths index
    policy_binding.postings_count pool.pool_id (alloc.vec.Vec.deref path.postings) reference
  have hterm : ∀ index : Std.Usize, index.val < (alloc.vec.Vec.len paths).val →
      term index ⦃ value => value.val =
        poolReferenceCount (states.val[state.val]'hs) paths.val reference index.val ⦄ := by
    intro index hi
    have hip : index.val < paths.val.length := by simpa [alloc.vec.Vec.len] using hi
    have hpool : index.val < (states.val[state.val]'hs).pools.val.length := by omega
    dsimp only [term]
    apply WP.spec_bind (alloc.vec.Vec.index_usize_spec states state hs)
    intro source hsource
    subst source
    apply WP.spec_bind (alloc.vec.Vec.index_usize_spec (states.val[state.val]'hs).pools index hpool)
    intro pool hsourcepool
    subst pool
    apply WP.spec_bind (alloc.vec.Vec.index_usize_spec paths index hip)
    intro path hpath
    subst path
    apply spec_mono (postings_count_spec
      ((states.val[state.val]'hs).pools.val[index.val]'hpool).pool_id
      (alloc.vec.Vec.deref (paths.val[index.val]'hip).postings) reference
      (by simpa [alloc.vec.Vec.deref] using hpostings _ (List.getElem_mem hip)))
    intro result hr
    simpa [poolReferenceCount, pathPostingsAt, List.getElem?_eq_getElem hip,
      List.getElem?_eq_getElem hpool, alloc.vec.Vec.deref] using hr
  have hsum : sumBefore (poolReferenceCount (states.val[state.val]'hs) paths.val reference)
      (alloc.vec.Vec.len paths).val < Usize.max :=
    lt_of_le_of_lt (modelReferenceCount_le _ _ _) hcap
  have h := sumIndices_spec (alloc.vec.Vec.len paths) term
    (poolReferenceCount (states.val[state.val]'hs) paths.val reference) hpaths hsum hterm
  simpa [sumIndices, sumIndicesBody, term, policy_binding.model_ref_count_loop,
    policy_binding.model_ref_count_loop.body, alloc.vec.Vec.index_slice_index,
    Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_assoc, modelReferenceCount, alloc.vec.Vec.len] using h

theorem model_ref_count_spec (model : policy_certificate.PolicyModel) (action outcome : Std.Usize)
    (reference : policy_binding.PolicyPostingRef)
    (ha : action.val < model.actions.val.length)
    (ho : outcome.val < (model.actions.val[action.val]'ha).outcomes.val.length)
    (hs : (model.actions.val[action.val]'ha).from_state.val < model.states.val.length)
    (hpaths : ((model.actions.val[action.val]'ha).outcomes.val[outcome.val]'ho).pool_paths.val.length < Usize.max)
    (hshape : ((model.actions.val[action.val]'ha).outcomes.val[outcome.val]'ho).pool_paths.val.length =
      (model.states.val[(model.actions.val[action.val]'ha).from_state.val]'hs).pools.val.length)
    (hpostings : ∀ path ∈ ((model.actions.val[action.val]'ha).outcomes.val[outcome.val]'ho).pool_paths.val,
      path.postings.val.length < Usize.max)
    (hcap : modelReferenceSize ((model.actions.val[action.val]'ha).outcomes.val[outcome.val]'ho).pool_paths.val < Usize.max) :
    policy_binding.model_ref_count model action outcome reference ⦃ result =>
      result.val = modelReferenceCount
        (model.states.val[(model.actions.val[action.val]'ha).from_state.val]'hs)
        ((model.actions.val[action.val]'ha).outcomes.val[outcome.val]'ho).pool_paths.val reference ⦄ := by
  unfold policy_binding.model_ref_count
  simp only [alloc.vec.Vec.index_slice_index]
  apply WP.spec_bind (alloc.vec.Vec.index_usize_spec model.actions action ha)
  intro source hsource
  subst source
  apply WP.spec_bind (alloc.vec.Vec.index_usize_spec (model.actions.val[action.val]'ha).outcomes outcome ho)
  intro completion hcompletion
  subst completion
  exact model_ref_count_loop_spec model.states (model.actions.val[action.val]'ha).from_state
    ((model.actions.val[action.val]'ha).outcomes.val[outcome.val]'ho).pool_paths reference
    hs hpaths hshape hpostings hcap

def allIndicesBody (count : Std.Usize) (test : Std.Usize → Result Bool)
    (index : Std.Usize) : Result (ControlFlow Std.Usize Bool) := do
  if index < count then
    let accepted ← test index
    if accepted then
      let next ← index + 1#usize
      ok (.cont next)
    else ok (.done false)
  else ok (.done true)

def allIndices (count : Std.Usize) (test : Std.Usize → Result Bool) : Result Bool :=
  loop (allIndicesBody count test) 0#usize

theorem allIndices_spec (count : Std.Usize) (test : Std.Usize → Result Bool)
    (claim : Nat → Prop) (hlen : count.val < Usize.max)
    (htest : ∀ index : Std.Usize, index.val < count.val →
      test index ⦃ accepted => accepted = true ↔ claim index.val ⦄) :
    allIndices count test ⦃ accepted =>
      accepted = true ↔ ∀ index < count.val, claim index ⦄ := by
  unfold allIndices
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => count.val - i.val)
    (inv := fun i : Std.Usize => i.val ≤ count.val ∧ ∀ j < i.val, claim j)
  · intro i ⟨hile, hprevious⟩
    unfold allIndicesBody
    by_cases hlt : i < count
    · rw [ite_eq_left hlt]
      have hi : i.val < count.val := by simpa using hlt
      apply WP.spec_bind (htest i hi)
      intro accepted haccepted
      by_cases hyes : accepted = true
      · rw [ite_eq_left hyes]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hn : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj
        by_cases hold : j < i.val
        · exact hprevious j hold
        · have heq : j = i.val := by omega
          subst j
          exact haccepted.mp hyes
      · rw [ite_eq_right hyes, spec_ok]
        simp only [Bool.false_eq_true, false_iff]
        exact fun hall => hyes (haccepted.mpr (hall i.val hi))
    · rw [ite_eq_right hlt, spec_ok]
      have hieq : i.val = count.val := by
        have : ¬ i.val < count.val := by simpa using hlt
        omega
      simp only [hieq] at hprevious
      exact ⟨fun _ => hprevious, fun _ => rfl⟩
  · simp

def UniqueBefore {α β : Type} (values : Slice α) (identity : α → β) (index : Nat) : Prop :=
  ∀ (i : Nat) (hi : i < values.val.length) (hindex : index < values.val.length),
    i < index → identity (values.val[i]'hi) ≠ identity (values.val[index]'hindex)

def newIdentityBody {α β : Type} [DecidableEq β] (values : Slice α) (identity : α → β)
    (index i : Std.Usize) : Result (ControlFlow Std.Usize Bool) := do
  if i < index then
    let earlier ← Slice.index_usize values i
    let current ← Slice.index_usize values index
    if identity earlier = identity current then ok (.done false)
    else
      let next ← i + 1#usize
      ok (.cont next)
  else ok (.done true)

def newIdentity {α β : Type} [DecidableEq β] (values : Slice α) (identity : α → β)
    (index : Std.Usize) : Result Bool := loop (newIdentityBody values identity index) 0#usize

theorem newIdentity_spec {α β : Type} [DecidableEq β] (values : Slice α) (identity : α → β)
    (index : Std.Usize) (hindex : index.val < values.val.length)
    (hlen : values.val.length < Usize.max) :
    newIdentity values identity index ⦃ accepted =>
      accepted = true ↔ UniqueBefore values identity index.val ⦄ := by
  unfold newIdentity
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => index.val - i.val)
    (inv := fun i : Std.Usize => i.val ≤ index.val ∧
      ∀ (j : Nat) (hj : j < values.val.length), j < i.val →
        identity (values.val[j]'hj) ≠ identity (values.val[index.val]'hindex))
  · intro i ⟨hile, hprefix⟩
    unfold newIdentityBody
    by_cases hi : i < index
    · rw [ite_eq_left hi]
      have hiv : i.val < index.val := by simpa using hi
      have hik : i.val < values.val.length := by omega
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec values i (by simpa [Slice.length] using hik)),
        eq_ok_of_spec_eq (Slice.index_usize_spec values index (by simpa [Slice.length] using hindex))]
      simp only [ok_bind]
      by_cases heq : identity (values.val[i.val]'hik) = identity (values.val[index.val]'hindex)
      · rw [ite_eq_left heq, spec_ok]
        simp only [Bool.false_eq_true, false_iff]
        exact fun h => h i.val hik hindex hiv heq
      · rw [ite_eq_right heq]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hn : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj hjnext
        by_cases hjold : j < i.val
        · exact hprefix j hj hjold
        · have hji : j = i.val := by omega
          subst j
          exact heq
    · rw [ite_eq_right hi, spec_ok]
      have hieq : i.val = index.val := by
        have : ¬ i.val < index.val := by simpa using hi
        omega
      constructor
      · intro _ j hj _ hjindex
        exact hprefix j hj (by omega)
      · intro _; rfl
  · simp

theorem acts_distinct_spec (legs : Slice policy_binding.PolicyPlanLeg) (index : Std.Usize)
    (hindex : index.val < legs.val.length) (hlen : legs.val.length < Usize.max) :
    policy_binding.acts_distinct legs index ⦃ accepted =>
      accepted = true ↔ UniqueBefore legs (·.act_id) index.val ⦄ := by
  unfold policy_binding.acts_distinct policy_binding.acts_distinct_loop
  change newIdentity legs (·.act_id) index ⦃ accepted =>
    accepted = true ↔ UniqueBefore legs (·.act_id) index.val ⦄
  exact newIdentity_spec legs (·.act_id) index hindex hlen

theorem actions_distinct_spec (plans : Slice policy_binding.PolicyPlanBinding) (index : Std.Usize)
    (hindex : index.val < plans.val.length) (hlen : plans.val.length < Usize.max) :
    policy_binding.actions_distinct plans index ⦃ accepted =>
      accepted = true ↔ UniqueBefore plans (·.action) index.val ⦄ := by
  unfold policy_binding.actions_distinct policy_binding.actions_distinct_loop
  change newIdentity plans (·.action) index ⦃ accepted =>
    accepted = true ↔ UniqueBefore plans (·.action) index.val ⦄
  exact newIdentity_spec plans (·.action) index hindex hlen

def OutcomePoolCount (outcomes : Slice policy_certificate.PolicyOutcome) (count : Nat) : Prop :=
  ∀ outcome ∈ outcomes.val, outcome.pool_paths.val.length = count

theorem outcomes_have_pool_count_spec (outcomes : Slice policy_certificate.PolicyOutcome)
    (count : Std.Usize) (hlen : outcomes.val.length < Usize.max) :
    policy_binding.outcomes_have_pool_count outcomes count ⦃ accepted =>
      accepted = true ↔ OutcomePoolCount outcomes count.val ⦄ := by
  unfold policy_binding.outcomes_have_pool_count policy_binding.outcomes_have_pool_count_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => outcomes.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ outcomes.val.length ∧
      ∀ (j : Nat) (hj : j < outcomes.val.length), j < i.val →
        (outcomes.val[j]'hj).pool_paths.val.length = count.val)
  · intro i ⟨hile, hprevious⟩
    unfold policy_binding.outcomes_have_pool_count_loop.body
    by_cases hi : i < Slice.len outcomes
    · rw [ite_eq_left hi]
      have hiv : i.val < outcomes.val.length := by simpa [Slice.len] using hi
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec outcomes i (by simpa [Slice.length] using hiv))]
      simp only [ok_bind]
      by_cases heq : alloc.vec.Vec.len (outcomes.val[i.val]'hiv).pool_paths = count
      · simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hc : (outcomes.val[i.val]'hiv).pool_paths.val.length = count.val := by
          simpa [alloc.vec.Vec.len] using congrArg UScalar.val heq
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hn : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj hjnext
        by_cases hold : j < i.val
        · exact hprevious j hj hold
        · have hji : j = i.val := by omega
          subst j
          exact hc
      · have hne : (alloc.vec.Vec.len (outcomes.val[i.val]'hiv).pool_paths != count) = true :=
          by simp [heq]
        rw [hne, ite_eq_left rfl, spec_ok]
        simp only [Bool.false_eq_true, false_iff]
        intro hall
        exact heq (UScalar.eq_of_val_eq (by
          simpa [alloc.vec.Vec.len] using hall _ (List.getElem_mem hiv)))
    · rw [ite_eq_right hi, spec_ok]
      have hieq : i.val = outcomes.val.length := by
        have : ¬ i.val < outcomes.val.length := by simpa [Slice.len] using hi
        omega
      constructor
      · intro _ outcome hmem
        obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
        subst outcome
        exact hprevious j hj (by omega)
      · intro _; rfl
  · simp

def LegsShape (legs : Slice policy_binding.PolicyPlanLeg) (outcomes : Nat) : Prop :=
  (∀ leg ∈ legs.val, leg.outcome_postings.val.length = outcomes) ∧
    ∀ index < legs.val.length, UniqueBefore legs (·.act_id) index

theorem legs_have_shape_spec (legs : Slice policy_binding.PolicyPlanLeg)
    (outcomes : Std.Usize) (hlen : legs.val.length < Usize.max) :
    policy_binding.legs_have_shape legs outcomes ⦃ accepted =>
      accepted = true ↔ LegsShape legs outcomes.val ⦄ := by
  unfold policy_binding.legs_have_shape policy_binding.legs_have_shape_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => legs.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ legs.val.length ∧
      ∀ (j : Nat) (hj : j < legs.val.length), j < i.val →
        (legs.val[j]'hj).outcome_postings.val.length = outcomes.val ∧
          UniqueBefore legs (·.act_id) j)
  · intro i ⟨hile, hprevious⟩
    unfold policy_binding.legs_have_shape_loop.body
    by_cases hi : i < Slice.len legs
    · rw [ite_eq_left hi]
      have hiv : i.val < legs.val.length := by simpa [Slice.len] using hi
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec legs i (by simpa [Slice.length] using hiv))]
      simp only [ok_bind]
      by_cases heq : alloc.vec.Vec.len (legs.val[i.val]'hiv).outcome_postings = outcomes
      · simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hc : (legs.val[i.val]'hiv).outcome_postings.val.length = outcomes.val := by
          simpa [alloc.vec.Vec.len] using congrArg UScalar.val heq
        apply WP.spec_bind (acts_distinct_spec legs i hiv hlen)
        intro fresh hfresh
        by_cases hyes : fresh = true
        · rw [ite_eq_left hyes]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hn : next.val = i.val + 1 := by simpa using hnext
          rw [spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro j hj hjnext
          by_cases hold : j < i.val
          · exact hprevious j hj hold
          · have hji : j = i.val := by omega
            subst j
            exact ⟨hc, hfresh.mp hyes⟩
        · rw [ite_eq_right hyes, spec_ok]
          simp only [Bool.false_eq_true, false_iff]
          exact fun hshape => hyes (hfresh.mpr (hshape.2 i.val hiv))
      · have hne : (alloc.vec.Vec.len (legs.val[i.val]'hiv).outcome_postings != outcomes) = true :=
          by simp [heq]
        rw [hne, ite_eq_left rfl, spec_ok]
        simp only [Bool.false_eq_true, false_iff]
        intro hshape
        exact heq (UScalar.eq_of_val_eq (by
          simpa [alloc.vec.Vec.len] using hshape.1 _ (List.getElem_mem hiv)))
    · rw [ite_eq_right hi, spec_ok]
      have hieq : i.val = legs.val.length := by
        have : ¬ i.val < legs.val.length := by simpa [Slice.len] using hi
        omega
      constructor
      · intro _
        constructor
        · intro leg hmem
          obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
          subst leg
          exact (hprevious j hj (by omega)).1
        · intro j hj
          exact (hprevious j hj (by omega)).2
      · intro _; rfl
  · simp

def PlanShape (model : policy_certificate.PolicyModel)
    (plan : policy_binding.PolicyPlanBinding) : Prop :=
  ∃ ha : plan.action.val < model.actions.val.length,
    ∃ hs : (model.actions.val[plan.action.val]'ha).from_state.val < model.states.val.length,
      OutcomePoolCount (alloc.vec.Vec.deref (model.actions.val[plan.action.val]'ha).outcomes)
        (model.states.val[(model.actions.val[plan.action.val]'ha).from_state.val]'hs).pools.val.length ∧
      LegsShape (alloc.vec.Vec.deref plan.legs)
        (model.actions.val[plan.action.val]'ha).outcomes.val.length

theorem plan_shape_matches_spec (model : policy_certificate.PolicyModel)
    (plan : policy_binding.PolicyPlanBinding)
    (hlegs : plan.legs.val.length < Usize.max)
    (houtcomes : ∀ action ∈ model.actions.val, action.outcomes.val.length < Usize.max) :
    policy_binding.plan_shape_matches model plan ⦃ accepted =>
      accepted = true ↔ PlanShape model plan ⦄ := by
  unfold policy_binding.plan_shape_matches
  simp only [alloc.vec.Vec.index_slice_index]
  by_cases ha : plan.action ≥ alloc.vec.Vec.len model.actions
  · rw [ite_eq_left ha, spec_ok]
    simp only [Bool.false_eq_true, false_iff]
    have ha' : model.actions.val.length ≤ plan.action.val := by simpa [alloc.vec.Vec.len] using ha
    exact fun ⟨hvalid, _⟩ => (Nat.not_lt_of_ge ha') hvalid
  · rw [ite_eq_right ha]
    have hav : plan.action.val < model.actions.val.length := by
      have : ¬ model.actions.val.length ≤ plan.action.val := by simpa [alloc.vec.Vec.len] using ha
      omega
    rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.actions plan.action hav)]
    simp only [ok_bind]
    by_cases hs : (model.actions.val[plan.action.val]'hav).from_state ≥ alloc.vec.Vec.len model.states
    · rw [ite_eq_left hs, spec_ok]
      simp only [Bool.false_eq_true, false_iff]
      have hs' : model.states.val.length ≤ (model.actions.val[plan.action.val]'hav).from_state.val := by
        simpa [alloc.vec.Vec.len] using hs
      exact fun ⟨_, hvalid, _⟩ => (Nat.not_lt_of_ge hs') hvalid
    · rw [ite_eq_right hs]
      have hsv : (model.actions.val[plan.action.val]'hav).from_state.val < model.states.val.length := by
        have : ¬ model.states.val.length ≤ (model.actions.val[plan.action.val]'hav).from_state.val := by
          simpa [alloc.vec.Vec.len] using hs
        omega
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.states
        (model.actions.val[plan.action.val]'hav).from_state hsv)]
      simp only [ok_bind]
      apply WP.spec_bind (outcomes_have_pool_count_spec
        (alloc.vec.Vec.deref (model.actions.val[plan.action.val]'hav).outcomes)
        (alloc.vec.Vec.len (model.states.val[(model.actions.val[plan.action.val]'hav).from_state.val]'hsv).pools)
        (by simpa [alloc.vec.Vec.deref] using houtcomes _ (List.getElem_mem hav)))
      intro shaped hshaped
      by_cases hyes : shaped = true
      · rw [ite_eq_left hyes]
        apply spec_mono (legs_have_shape_spec (alloc.vec.Vec.deref plan.legs)
          (alloc.vec.Vec.len (model.actions.val[plan.action.val]'hav).outcomes)
          (by simpa [alloc.vec.Vec.deref] using hlegs))
        intro result hr
        constructor
        · intro hresult
          exact ⟨hav, hsv, hshaped.mp hyes, hr.mp hresult⟩
        · rintro ⟨_, _, _, hshape⟩
          exact hr.mpr hshape
      · rw [ite_eq_right hyes, spec_ok]
        simp only [Bool.false_eq_true, false_iff]
        exact fun ⟨_, _, hshape, _⟩ => hyes (hshaped.mpr hshape)

structure BindingResources (model : policy_certificate.PolicyModel)
    (plan : policy_binding.PolicyPlanBinding) : Prop where
  legs : plan.legs.val.length < Usize.max
  references : ∀ leg ∈ plan.legs.val, ∀ references ∈ leg.outcome_postings.val,
    references.val.length < Usize.max
  native_size : ∀ outcome, planReferenceSize plan outcome < Usize.max
  outcomes : ∀ action ∈ model.actions.val, action.outcomes.val.length < Usize.max
  paths : ∀ action ∈ model.actions.val, ∀ outcome ∈ action.outcomes.val,
    outcome.pool_paths.val.length < Usize.max
  postings : ∀ action ∈ model.actions.val, ∀ outcome ∈ action.outcomes.val,
    ∀ path ∈ outcome.pool_paths.val, path.postings.val.length < Usize.max
  model_size : ∀ action ∈ model.actions.val, ∀ outcome ∈ action.outcomes.val,
    modelReferenceSize outcome.pool_paths.val < Usize.max

structure OutcomeDomain (model : policy_certificate.PolicyModel)
    (plan : policy_binding.PolicyPlanBinding) (outcome : Std.Usize) : Prop where
  resources : BindingResources model plan
  action_index : plan.action.val < model.actions.val.length
  state_index : (model.actions.val[plan.action.val]'action_index).from_state.val < model.states.val.length
  outcome_index : outcome.val < (model.actions.val[plan.action.val]'action_index).outcomes.val.length
  pool_count : ((model.actions.val[plan.action.val]'action_index).outcomes.val[outcome.val]'outcome_index).pool_paths.val.length =
    (model.states.val[(model.actions.val[plan.action.val]'action_index).from_state.val]'state_index).pools.val.length
  native_outcome : ∀ leg ∈ plan.legs.val, outcome.val < leg.outcome_postings.val.length

def outcomeState {model : policy_certificate.PolicyModel} {plan : policy_binding.PolicyPlanBinding}
    {outcome : Std.Usize} (domain : OutcomeDomain model plan outcome) : policy_certificate.PolicyState :=
  model.states.val[(model.actions.val[plan.action.val]'domain.action_index).from_state.val]'domain.state_index

def outcomePaths {model : policy_certificate.PolicyModel} {plan : policy_binding.PolicyPlanBinding}
    {outcome : Std.Usize} (domain : OutcomeDomain model plan outcome) : List policy_certificate.PolicyPoolPath :=
  ((model.actions.val[plan.action.val]'domain.action_index).outcomes.val[outcome.val]'domain.outcome_index).pool_paths.val

def NativeEntryMatches {model : policy_certificate.PolicyModel} {plan : policy_binding.PolicyPlanBinding}
    {outcome : Std.Usize} (domain : OutcomeDomain model plan outcome)
    (reference : policy_binding.PolicyPostingRef) : Prop :=
  planReferenceCount plan outcome.val reference = 1 ∧
    modelReferenceCount (outcomeState domain) (outcomePaths domain) reference = 1

def LegEntriesMatch {model : policy_certificate.PolicyModel} {plan : policy_binding.PolicyPlanBinding}
    {outcome : Std.Usize} (domain : OutcomeDomain model plan outcome) (leg : Nat) : Prop :=
  ∀ reference ∈ planReferencesAt plan outcome.val leg, NativeEntryMatches domain reference

theorem plan_ref_count_domain_spec (model : policy_certificate.PolicyModel)
    (plan : policy_binding.PolicyPlanBinding) (outcome : Std.Usize)
    (domain : OutcomeDomain model plan outcome) (reference : policy_binding.PolicyPostingRef) :
    policy_binding.plan_ref_count plan outcome reference
      ⦃ result => result.val = planReferenceCount plan outcome.val reference ⦄ :=
  plan_ref_count_spec plan outcome reference domain.resources.legs domain.native_outcome
    domain.resources.references (domain.resources.native_size outcome.val)

theorem model_ref_count_domain_spec (model : policy_certificate.PolicyModel)
    (plan : policy_binding.PolicyPlanBinding) (outcome : Std.Usize)
    (domain : OutcomeDomain model plan outcome) (reference : policy_binding.PolicyPostingRef) :
    policy_binding.model_ref_count model plan.action outcome reference ⦃ result =>
      result.val = modelReferenceCount (outcomeState domain) (outcomePaths domain) reference ⦄ :=
  model_ref_count_spec model plan.action outcome reference domain.action_index domain.outcome_index
    domain.state_index (domain.resources.paths _ (List.getElem_mem domain.action_index)
      _ (List.getElem_mem domain.outcome_index)) domain.pool_count
    (domain.resources.postings _ (List.getElem_mem domain.action_index)
      _ (List.getElem_mem domain.outcome_index))
    (domain.resources.model_size _ (List.getElem_mem domain.action_index)
      _ (List.getElem_mem domain.outcome_index))

theorem leg_postings_match_spec (model : policy_certificate.PolicyModel)
    (plan : policy_binding.PolicyPlanBinding) (outcome leg : Std.Usize)
    (domain : OutcomeDomain model plan outcome) (hl : leg.val < plan.legs.val.length) :
    policy_binding.leg_postings_match model plan outcome leg
      ⦃ accepted => accepted = true ↔ LegEntriesMatch domain leg.val ⦄ := by
  have ho := domain.native_outcome _ (List.getElem_mem hl)
  let references := (plan.legs.val[leg.val]'hl).outcome_postings.val[outcome.val]'ho
  have hlength : references.val.length < Usize.max :=
    domain.resources.references _ (List.getElem_mem hl) _ (List.getElem_mem ho)
  have hrefs : planReferencesAt plan outcome.val leg.val = references.val := by
    simp [planReferencesAt, List.getElem?_eq_getElem hl, List.getElem?_eq_getElem ho, references]
  unfold policy_binding.leg_postings_match
  simp only [alloc.vec.Vec.index_slice_index]
  rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec plan.legs leg hl)]
  simp only [ok_bind]
  rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec (plan.legs.val[leg.val]'hl).outcome_postings outcome ho)]
  simp only [ok_bind, LegEntriesMatch, hrefs]
  change policy_binding.leg_postings_match_loop model plan.action plan.legs outcome references (0#usize)
    ⦃ accepted => accepted = true ↔ ∀ reference ∈ references.val, NativeEntryMatches domain reference ⦄
  unfold policy_binding.leg_postings_match_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => references.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ references.val.length ∧
      ∀ (j : Nat) (hj : j < references.val.length), j < i.val →
        NativeEntryMatches domain (references.val[j]'hj))
  · intro i ⟨hile, hprevious⟩
    unfold policy_binding.leg_postings_match_loop.body
    by_cases hi : i < alloc.vec.Vec.len references
    · rw [ite_eq_left hi]
      have hiv : i.val < references.val.length := by simpa [alloc.vec.Vec.len] using hi
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec references i hiv)]
      simp only [ok_bind]
      apply WP.spec_bind (plan_ref_count_domain_spec model plan outcome domain (references.val[i.val]'hiv))
      intro native hn
      by_cases hn1 : native = 1#usize
      · simp only [hn1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (model_ref_count_domain_spec model plan outcome domain (references.val[i.val]'hiv))
        intro compiled hc
        by_cases hc1 : compiled = 1#usize
        · simp only [hc1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          have hentry : NativeEntryMatches domain (references.val[i.val]'hiv) := by
            constructor
            · simpa [hn1] using hn.symm
            · simpa [hc1] using hc.symm
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hnv : next.val = i.val + 1 := by simpa using hnext
          rw [spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro j hj hjnext
          by_cases hold : j < i.val
          · exact hprevious j hj hold
          · have hji : j = i.val := by omega
            subst j
            exact hentry
        · have hne : (compiled != 1#usize) = true := by simp [hc1]
          rw [hne, ite_eq_left rfl, spec_ok]
          simp only [Bool.false_eq_true, false_iff]
          intro hall
          apply hc1
          apply UScalar.eq_of_val_eq
          simpa [hc] using (hall _ (List.getElem_mem hiv)).2
      · have hne : (native != 1#usize) = true := by simp [hn1]
        rw [hne, ite_eq_left rfl, spec_ok]
        simp only [Bool.false_eq_true, false_iff]
        intro hall
        apply hn1
        apply UScalar.eq_of_val_eq
        simpa [hn] using (hall _ (List.getElem_mem hiv)).1
    · rw [ite_eq_right hi, spec_ok]
      have hieq : i.val = references.val.length := by
        have : ¬ i.val < references.val.length := by simpa [alloc.vec.Vec.len] using hi
        omega
      constructor
      · intro _ reference hmem
        obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
        subst reference
        exact hprevious j hj (by omega)
      · intro _; rfl
  · simp

theorem native_postings_match_spec (model : policy_certificate.PolicyModel)
    (plan : policy_binding.PolicyPlanBinding) (outcome : Std.Usize)
    (domain : OutcomeDomain model plan outcome) :
    policy_binding.native_postings_match model plan outcome ⦃ accepted =>
      accepted = true ↔ ∀ leg < plan.legs.val.length, LegEntriesMatch domain leg ⦄ := by
  unfold policy_binding.native_postings_match policy_binding.native_postings_match_loop
  change allIndices (alloc.vec.Vec.len plan.legs)
    (fun leg => policy_binding.leg_postings_match model plan outcome leg) ⦃ accepted =>
      accepted = true ↔ ∀ leg < plan.legs.val.length, LegEntriesMatch domain leg ⦄
  exact allIndices_spec (alloc.vec.Vec.len plan.legs)
    (fun leg => policy_binding.leg_postings_match model plan outcome leg)
    (LegEntriesMatch domain) domain.resources.legs
    (fun leg hi => leg_postings_match_spec model plan outcome leg domain hi)

def PoolEntriesMatch (plan : policy_binding.PolicyPlanBinding) (outcome : Nat)
    (pool : Std.U64) (postings : List policy_certificate.PolicyPosting) : Prop :=
  ∀ entry ∈ postings, planReferenceCount plan outcome
    ⟨pool, entry.posting.occurrence_id, entry.posting.term_id⟩ = 1

theorem pool_postings_match_spec (model : policy_certificate.PolicyModel)
    (plan : policy_binding.PolicyPlanBinding) (outcome : Std.Usize)
    (domain : OutcomeDomain model plan outcome) (pool : Std.U64)
    (postings : Slice policy_certificate.PolicyPosting) (hlen : postings.val.length < Usize.max) :
    policy_binding.pool_postings_match plan outcome pool postings ⦃ accepted =>
      accepted = true ↔ PoolEntriesMatch plan outcome.val pool postings.val ⦄ := by
  unfold policy_binding.pool_postings_match policy_binding.pool_postings_match_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => postings.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ postings.val.length ∧
      ∀ (j : Nat) (hj : j < postings.val.length), j < i.val →
        planReferenceCount plan outcome.val
          ⟨pool, (postings.val[j]'hj).posting.occurrence_id, (postings.val[j]'hj).posting.term_id⟩ = 1)
  · intro i ⟨hile, hprevious⟩
    unfold policy_binding.pool_postings_match_loop.body
    by_cases hi : i < Slice.len postings
    · rw [ite_eq_left hi]
      have hiv : i.val < postings.val.length := by simpa [Slice.len] using hi
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec postings i (by simpa [Slice.length] using hiv))]
      simp only [ok_bind]
      apply WP.spec_bind (plan_ref_count_domain_spec model plan outcome domain
        ⟨pool, (postings.val[i.val]'hiv).posting.occurrence_id, (postings.val[i.val]'hiv).posting.term_id⟩)
      intro count hc
      by_cases hc1 : count = 1#usize
      · simp only [hc1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hentry : planReferenceCount plan outcome.val
            ⟨pool, (postings.val[i.val]'hiv).posting.occurrence_id, (postings.val[i.val]'hiv).posting.term_id⟩ = 1 :=
          by simpa [hc1] using hc.symm
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hnv : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj hjnext
        by_cases hold : j < i.val
        · exact hprevious j hj hold
        · have hji : j = i.val := by omega
          subst j
          exact hentry
      · have hne : (count != 1#usize) = true := by simp [hc1]
        rw [hne, ite_eq_left rfl, spec_ok]
        simp only [Bool.false_eq_true, false_iff]
        intro hall
        apply hc1
        apply UScalar.eq_of_val_eq
        simpa [hc] using hall _ (List.getElem_mem hiv)
    · rw [ite_eq_right hi, spec_ok]
      have hieq : i.val = postings.val.length := by
        have : ¬ i.val < postings.val.length := by simpa [Slice.len] using hi
        omega
      constructor
      · intro _ posting hmem
        obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
        subst posting
        exact hprevious j hj (by omega)
      · intro _; rfl
  · simp

def ModelPoolEntriesMatch {model : policy_certificate.PolicyModel}
    {plan : policy_binding.PolicyPlanBinding} {outcome : Std.Usize}
    (domain : OutcomeDomain model plan outcome) (pool : Nat) : Prop :=
  ∀ (hp : pool < (outcomePaths domain).length)
    (hs : pool < (outcomeState domain).pools.val.length),
    PoolEntriesMatch plan outcome.val ((outcomeState domain).pools.val[pool]'hs).pool_id
      ((outcomePaths domain)[pool]'hp).postings.val

theorem model_postings_match_spec (model : policy_certificate.PolicyModel)
    (plan : policy_binding.PolicyPlanBinding) (outcome : Std.Usize)
    (domain : OutcomeDomain model plan outcome) :
    policy_binding.model_postings_match model plan outcome ⦃ accepted =>
      accepted = true ↔ ∀ pool < (outcomePaths domain).length, ModelPoolEntriesMatch domain pool ⦄ := by
  let paths := ((model.actions.val[plan.action.val]'domain.action_index).outcomes.val[outcome.val]'domain.outcome_index).pool_paths
  let pools := (outcomeState domain).pools
  have hlength : paths.val.length < Usize.max := domain.resources.paths
    _ (List.getElem_mem domain.action_index) _ (List.getElem_mem domain.outcome_index)
  let test : Std.Usize → Result Bool := fun index => do
    let pool ← alloc.vec.Vec.index_usize pools index
    let path ← alloc.vec.Vec.index_usize paths index
    policy_binding.pool_postings_match plan outcome pool.pool_id (alloc.vec.Vec.deref path.postings)
  have htest : ∀ index : Std.Usize, index.val < (alloc.vec.Vec.len paths).val →
      test index ⦃ accepted => accepted = true ↔ ModelPoolEntriesMatch domain index.val ⦄ := by
    intro index hi
    have hip : index.val < paths.val.length := by simpa [alloc.vec.Vec.len] using hi
    have hpool : index.val < pools.val.length := by
      have hc := domain.pool_count
      dsimp only [pools, paths, outcomeState] at *
      omega
    dsimp only [test]
    apply WP.spec_bind (alloc.vec.Vec.index_usize_spec pools index hpool)
    intro pool hsourcepool
    subst pool
    apply WP.spec_bind (alloc.vec.Vec.index_usize_spec paths index hip)
    intro path hpath
    subst path
    apply spec_mono (pool_postings_match_spec model plan outcome domain
      (pools.val[index.val]'hpool).pool_id
      (alloc.vec.Vec.deref (paths.val[index.val]'hip).postings)
      (by simpa [alloc.vec.Vec.deref, paths] using (domain.resources.postings
        _ (List.getElem_mem domain.action_index) _ (List.getElem_mem domain.outcome_index)
        _ (List.getElem_mem hip))))
    intro result hr
    constructor
    · intro hresult _ _
      simpa [alloc.vec.Vec.deref, pools, paths, outcomePaths] using hr.mp hresult
    · intro hall
      apply hr.mpr
      simpa [alloc.vec.Vec.deref, pools, paths, outcomePaths] using hall hip hpool
  have hs := allIndices_spec (alloc.vec.Vec.len paths) test
    (ModelPoolEntriesMatch domain) hlength htest
  unfold policy_binding.model_postings_match
  simp only [alloc.vec.Vec.index_slice_index]
  apply WP.spec_bind (alloc.vec.Vec.index_usize_spec model.actions plan.action domain.action_index)
  intro action haction
  subst action
  apply WP.spec_bind (alloc.vec.Vec.index_usize_spec
    (model.actions.val[plan.action.val]'domain.action_index).outcomes outcome domain.outcome_index)
  intro completion hcompletion
  subst completion
  apply WP.spec_bind (alloc.vec.Vec.index_usize_spec model.states
    (model.actions.val[plan.action.val]'domain.action_index).from_state domain.state_index)
  intro source hsource
  subst source
  have hbody :
      (fun index => policy_binding.model_postings_match_loop.body plan.action plan.legs
        outcome paths pools index) = allIndicesBody (alloc.vec.Vec.len paths) test := by
    funext index
    simp [allIndicesBody, test, policy_binding.model_postings_match_loop.body,
      alloc.vec.Vec.index_slice_index, Aeneas.Std.bind_assoc]
  change policy_binding.model_postings_match_loop plan.action plan.legs outcome paths pools
    0#usize ⦃ accepted =>
      accepted = true ↔ ∀ pool < (outcomePaths domain).length, ModelPoolEntriesMatch domain pool ⦄
  unfold policy_binding.model_postings_match_loop
  rw [hbody]
  exact hs

def OutcomeEntriesMatch {model : policy_certificate.PolicyModel}
    {plan : policy_binding.PolicyPlanBinding} {outcome : Std.Usize}
    (domain : OutcomeDomain model plan outcome) : Prop :=
  (∀ leg < plan.legs.val.length, LegEntriesMatch domain leg) ∧
    ∀ pool < (outcomePaths domain).length, ModelPoolEntriesMatch domain pool

theorem makeOutcomeDomain (model : policy_certificate.PolicyModel)
    (plan : policy_binding.PolicyPlanBinding) (resources : BindingResources model plan)
    (shape : PlanShape model plan) (outcome : Std.Usize)
    (ha : plan.action.val < model.actions.val.length)
    (ho : outcome.val < (model.actions.val[plan.action.val]'ha).outcomes.val.length) :
    OutcomeDomain model plan outcome := by
  rcases shape with ⟨_, hs, hpools, hlegs⟩
  refine ⟨resources, ha, hs, ho, hpools _ (by simp [alloc.vec.Vec.deref]), ?_⟩
  intro leg hleg
  have hc := hlegs.1 leg (by simpa [alloc.vec.Vec.deref] using hleg)
  simpa [hc] using ho

def PlanEntriesMatch (model : policy_certificate.PolicyModel)
    (plan : policy_binding.PolicyPlanBinding) (resources : BindingResources model plan)
    (shape : PlanShape model plan) : Prop :=
  ∀ (outcome : Std.Usize) (ha : plan.action.val < model.actions.val.length)
    (ho : outcome.val < (model.actions.val[plan.action.val]'ha).outcomes.val.length),
    OutcomeEntriesMatch (makeOutcomeDomain model plan resources shape outcome ha ho)

theorem plan_postings_match_spec (model : policy_certificate.PolicyModel)
    (plan : policy_binding.PolicyPlanBinding) (resources : BindingResources model plan)
    (shape : PlanShape model plan) :
    policy_binding.plan_postings_match model plan ⦃ accepted =>
      accepted = true ↔ PlanEntriesMatch model plan resources shape ⦄ := by
  have ha := shape.choose
  let outcomes := (model.actions.val[plan.action.val]'ha).outcomes
  have hlength : outcomes.val.length < Usize.max :=
    resources.outcomes _ (List.getElem_mem ha)
  unfold policy_binding.plan_postings_match
  simp only [alloc.vec.Vec.index_slice_index]
  rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.actions plan.action ha)]
  simp only [ok_bind]
  unfold policy_binding.plan_postings_match_loop
  apply loop.spec_decr_nat
    (measure := fun index : Std.Usize => outcomes.val.length - index.val)
    (inv := fun index : Std.Usize => index.val ≤ outcomes.val.length ∧
      ∀ (earlier : Std.Usize) (ho : earlier.val < outcomes.val.length),
        earlier.val < index.val →
          OutcomeEntriesMatch (makeOutcomeDomain model plan resources shape earlier ha ho))
  · intro index ⟨hile, hprevious⟩
    unfold policy_binding.plan_postings_match_loop.body
    by_cases hi : index < alloc.vec.Vec.len outcomes
    · rw [ite_eq_left hi]
      have hiv : index.val < outcomes.val.length := by simpa [alloc.vec.Vec.len] using hi
      let domain := makeOutcomeDomain model plan resources shape index ha hiv
      apply WP.spec_bind (native_postings_match_spec model plan index domain)
      intro native hn
      by_cases hn1 : native = true
      · rw [ite_eq_left hn1]
        apply WP.spec_bind (model_postings_match_spec model plan index domain)
        intro compiled hc
        by_cases hc1 : compiled = true
        · rw [ite_eq_left hc1]
          have hentry : OutcomeEntriesMatch domain := ⟨hn.mp hn1, hc.mp hc1⟩
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hnv : next.val = index.val + 1 := by simpa using hnext
          rw [spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro earlier ho hbefore
          by_cases hold : earlier.val < index.val
          · exact hprevious earlier ho hold
          · have heq : earlier = index := UScalar.eq_of_val_eq (by omega)
            subst earlier
            exact hentry
        · rw [ite_eq_right hc1, spec_ok]
          simp only [Bool.false_eq_true, false_iff]
          exact fun hall => hc1 (hc.mpr (hall index ha hiv).2)
      · rw [ite_eq_right hn1, spec_ok]
        simp only [Bool.false_eq_true, false_iff]
        exact fun hall => hn1 (hn.mpr (hall index ha hiv).1)
    · rw [ite_eq_right hi, spec_ok]
      have hieq : index.val = outcomes.val.length := by
        have : ¬ index.val < outcomes.val.length := by simpa [alloc.vec.Vec.len] using hi
        omega
      constructor
      · intro _ outcome _ ho
        change outcome.val < outcomes.val.length at ho
        exact hprevious outcome ho (by omega)
      · intro _; rfl
  · simp

def CompletePlan (model : policy_certificate.PolicyModel)
    (plan : policy_binding.PolicyPlanBinding) (resources : BindingResources model plan) : Prop :=
  ∃ shape : PlanShape model plan, PlanEntriesMatch model plan resources shape

def PlansResources (model : policy_certificate.PolicyModel)
    (plans : Slice policy_binding.PolicyPlanBinding) : Prop :=
  plans.val.length < Usize.max ∧ ∀ plan ∈ plans.val, BindingResources model plan

def AllPlansMatch (model : policy_certificate.PolicyModel)
    (plans : Slice policy_binding.PolicyPlanBinding) (resources : PlansResources model plans) : Prop :=
  ∀ (index : Nat) (hi : index < plans.val.length),
    CompletePlan model (plans.val[index]'hi) (resources.2 _ (List.getElem_mem hi)) ∧
      UniqueBefore plans (·.action) index

theorem all_plans_match_spec (model : policy_certificate.PolicyModel)
    (plans : Slice policy_binding.PolicyPlanBinding) (resources : PlansResources model plans) :
    policy_binding.all_plans_match model plans ⦃ accepted =>
      accepted = true ↔ AllPlansMatch model plans resources ⦄ := by
  unfold policy_binding.all_plans_match policy_binding.all_plans_match_loop
  apply loop.spec_decr_nat
    (measure := fun index : Std.Usize => plans.val.length - index.val)
    (inv := fun index : Std.Usize => index.val ≤ plans.val.length ∧
      ∀ (earlier : Nat) (hi : earlier < plans.val.length), earlier < index.val →
        CompletePlan model (plans.val[earlier]'hi) (resources.2 _ (List.getElem_mem hi)) ∧
          UniqueBefore plans (·.action) earlier)
  · intro index ⟨hile, hprevious⟩
    unfold policy_binding.all_plans_match_loop.body
    by_cases hi : index < Slice.len plans
    · rw [ite_eq_left hi]
      have hiv : index.val < plans.val.length := by simpa [Slice.len] using hi
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec plans index (by simpa [Slice.length] using hiv))]
      simp only [ok_bind]
      let plan := plans.val[index.val]'hiv
      have resource := resources.2 plan (List.getElem_mem hiv)
      apply WP.spec_bind (plan_shape_matches_spec model plan resource.legs resource.outcomes)
      intro shaped hshaped
      by_cases hshape : shaped = true
      · rw [ite_eq_left hshape]
        have shape := hshaped.mp hshape
        apply WP.spec_bind (actions_distinct_spec plans index hiv resources.1)
        intro fresh hfresh
        by_cases hnew : fresh = true
        · rw [ite_eq_left hnew]
          apply WP.spec_bind (plan_postings_match_spec model plan resource shape)
          intro matched hmatched
          by_cases hmatch : matched = true
          · rw [ite_eq_left hmatch]
            have hentry : CompletePlan model plan resource ∧ UniqueBefore plans (·.action) index.val :=
              ⟨⟨shape, hmatched.mp hmatch⟩, hfresh.mp hnew⟩
            apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by
              have hlength := resources.1
              simp
              omega))
            intro next hnext
            have hnv : next.val = index.val + 1 := by simpa using hnext
            rw [spec_ok]
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            intro earlier ho hbefore
            by_cases hold : earlier < index.val
            · exact hprevious earlier ho hold
            · have heq : earlier = index.val := by omega
              subst earlier
              exact hentry
          · rw [ite_eq_right hmatch, spec_ok]
            simp only [Bool.false_eq_true, false_iff]
            intro hall
            obtain ⟨_, hcomplete⟩ := (hall index.val hiv).1
            exact hmatch (hmatched.mpr hcomplete)
        · rw [ite_eq_right hnew, spec_ok]
          simp only [Bool.false_eq_true, false_iff]
          exact fun hall => hnew (hfresh.mpr (hall index.val hiv).2)
      · rw [ite_eq_right hshape, spec_ok]
        simp only [Bool.false_eq_true, false_iff]
        exact fun hall => hshape (hshaped.mpr (hall index.val hiv).1.choose)
    · rw [ite_eq_right hi, spec_ok]
      have hieq : index.val = plans.val.length := by
        have : ¬ index.val < plans.val.length := by simpa [Slice.len] using hi
        omega
      constructor
      · intro _ earlier ho
        exact hprevious earlier ho (by omega)
      · intro _; rfl
  · simp

def AdmissibleBindings (model : policy_certificate.PolicyModel)
    (plans : Slice policy_binding.PolicyPlanBinding) (resources : PlansResources model plans) : Prop :=
  plans.val.length = model.actions.val.length ∧ AllPlansMatch model plans resources

def BindingVerdict (model : policy_certificate.PolicyModel)
    (plans : Slice policy_binding.PolicyPlanBinding) (resources : PlansResources model plans)
    (result : certificate.Verdict Std.Usize) : Prop :=
  match result with
  | .Established checked => checked.val = plans.val.length ∧ AdmissibleBindings model plans resources
  | .Rejected .DimensionMismatch => plans.val.length ≠ model.actions.val.length
  | .Rejected .PolicyModelMismatch =>
      plans.val.length = model.actions.val.length ∧ ¬ AllPlansMatch model plans resources
  | _ => False

theorem check_policy_bindings_spec (model : policy_certificate.PolicyModel)
    (plans : Slice policy_binding.PolicyPlanBinding) (resources : PlansResources model plans) :
    policy_binding.check_policy_bindings model plans ⦃ result =>
      BindingVerdict model plans resources result ⦄ := by
  unfold policy_binding.check_policy_bindings
  dsimp only
  by_cases hlength : Slice.len plans = alloc.vec.Vec.len model.actions
  · simp only [hlength, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hshape : plans.val.length = model.actions.val.length := by
      simpa [Slice.len, alloc.vec.Vec.len] using congrArg UScalar.val hlength
    apply WP.spec_bind (all_plans_match_spec model plans resources)
    intro matched hmatched
    by_cases hyes : matched = true
    · rw [ite_eq_left hyes, spec_ok]
      exact ⟨by simpa [alloc.vec.Vec.len] using hshape.symm, hshape, hmatched.mp hyes⟩
    · rw [ite_eq_right hyes, spec_ok]
      exact ⟨hshape, fun hall => hyes (hmatched.mpr hall)⟩
  · have hne : (Slice.len plans != alloc.vec.Vec.len model.actions) = true := by simp [hlength]
    rw [hne, ite_eq_left rfl, spec_ok]
    intro heq
    exact hlength (UScalar.eq_of_val_eq (by simpa [Slice.len, alloc.vec.Vec.len] using heq))

theorem check_policy_bindings_positive (model : policy_certificate.PolicyModel)
    (plans : Slice policy_binding.PolicyPlanBinding) (resources : PlansResources model plans)
    (valid : AdmissibleBindings model plans resources) :
    policy_binding.check_policy_bindings model plans = ok (.Established (Slice.len plans)) := by
  obtain ⟨result, hresult, hspec⟩ := exists_ok_of_spec (check_policy_bindings_spec model plans resources)
  cases result with
  | Established checked =>
    have heq : checked = Slice.len plans := UScalar.eq_of_val_eq (by simpa [Slice.len] using hspec.1)
    simpa [heq] using hresult
  | Rejected reason =>
    cases reason <;> simp_all [BindingVerdict, AdmissibleBindings]
  | Refuted kind loc violation => exact False.elim hspec

theorem check_policy_bindings_rejects (model : policy_certificate.PolicyModel)
    (plans : Slice policy_binding.PolicyPlanBinding) (resources : PlansResources model plans)
    (invalid : ¬ AdmissibleBindings model plans resources) :
    ∃ reason, policy_binding.check_policy_bindings model plans = ok (.Rejected reason) := by
  obtain ⟨result, hresult, hspec⟩ := exists_ok_of_spec (check_policy_bindings_spec model plans resources)
  cases result with
  | Established checked => exact False.elim (invalid hspec.2)
  | Rejected reason => exact ⟨reason, hresult⟩
  | Refuted kind loc violation => exact False.elim hspec

end SemArb.Realization.PolicyBinding
