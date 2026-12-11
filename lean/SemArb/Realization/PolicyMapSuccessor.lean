import SemArb.Realization.PolicyMapCoordinates
import SemArb.Realization.PolicyMapSubstitution

/-! A selected native map cell and the original global state share one simultaneous source
event. Every replacement expression is evaluated in the original environment. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyMapSuccessor

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyEvent
open SemArb.Realization.PolicyEventUpdate SemArb.Realization.PolicySubstitution
open SemArb.Realization.PolicyMapCoordinates SemArb.Realization.PolicyMapSubstitution
open scoped BigOperators

attribute [local instance] Classical.propDecidable

def UpdatesIn (globals updated : List Std.Usize) (count : Nat) : Prop :=
  ∀ index, index < count → updated.getD index 0#usize ∈ globals

theorem updates_in_succ (globals updated : List Std.Usize) (count : Nat) :
    UpdatesIn globals updated (count + 1) ↔ UpdatesIn globals updated count ∧
      updated.getD count 0#usize ∈ globals := by
  constructor
  · intro h
    exact ⟨fun index hi => h index (by omega), h count (by omega)⟩
  · rintro ⟨h, last⟩ index hi
    by_cases same : index = count
    · simpa only [same] using last
    · exact h index (by omega)

theorem updates_in_all (globals updated : List Std.Usize) :
    UpdatesIn globals updated updated.length ↔ ∀ coordinate ∈ updated, coordinate ∈ globals := by
  constructor
  · intro h coordinate hmember
    obtain ⟨index, hi, rfl⟩ := List.mem_iff_getElem.mp hmember
    simpa only [List.getD_eq_getElem _ _ hi] using h index hi
  · intro h index hi
    simpa only [List.getD_eq_getElem _ _ hi] using h _ (List.getElem_mem hi)

theorem original_successor_loop_spec (globals : alloc.vec.Vec Std.Usize)
    (source : policy_invariant.InvariantEvent) (hglobals : globals.val.length < Usize.max)
    (hupdated : source.updated.val.length < Usize.max) :
    policy_map.original_successor_loop globals source 0#usize true ⦃ result =>
      result.1 = source.updated ∧ result.2.1 = source.transition ∧
      (result.2.2 = true ↔ ∀ coordinate ∈ source.updated.val, coordinate ∈ globals.val) ⦄ := by
  unfold policy_map.original_successor_loop
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool => source.updated.val.length - s.1.val)
    (inv := fun s => s.1.val ≤ source.updated.val.length ∧
      (s.2 = true ↔ UpdatesIn globals.val source.updated.val s.1.val))
  · rintro ⟨index, valid⟩ ⟨hile, hvalid⟩
    dsimp only at *
    unfold policy_map.original_successor_loop.body
    by_cases hlt : index < alloc.vec.Vec.len source.updated
    · rw [ite_eq_left hlt]
      have hi : index.val < source.updated.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        refine ⟨trivial, trivial, ?_⟩
        constructor
        · intro impossible
          exact False.elim impossible
        · intro hall
          have impossible : false = true := hvalid.mpr (by
            intro previous hp
            have hj : previous < source.updated.val.length := by omega
            simpa only [List.getD_eq_getElem _ _ hj] using hall _ (List.getElem_mem hj))
          cases impossible
      | true =>
        simp only [↓reduceIte, alloc.vec.Vec.index_slice_index]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec source.updated index hi)]
        simp only [ok_bind]
        apply WP.spec_bind (contains_spec (alloc.vec.Vec.deref globals) (source.updated.val[index.val]'hi)
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hglobals))
        intro nextValid hnextValid
        simp only [alloc.vec.Vec.deref, Slice.from_val] at hnextValid
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hn : next.val = index.val + 1 := by simpa using hnext
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hn, updates_in_succ]
        have hbefore := hvalid.mp rfl
        simpa only [hbefore, true_and, List.getD_eq_getElem _ _ hi] using hnextValid
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = source.updated.val.length := by
        have : ¬index.val < source.updated.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      exact ⟨rfl, rfl, by simpa only [hend, updates_in_all] using hvalid⟩
  · simp [UpdatesIn]

def OriginalSuccessorResult (program : policy_invariant.InvariantProgram)
    (source : policy_invariant.InvariantEvent) (hwf : TransitionWF source.transition) :
    opt.Opt (alloc.vec.Vec Expression) → Prop
  | .None => True
  | .Some substitution =>
      (∀ coordinate ∈ source.updated.val, coordinate ∈ program.state.val) ∧
      source.transition.coordinates.val.length = source.updated.val.length ∧
      StatePrefix program.dimension (alloc.vec.Vec.deref source.updated) source.updated.val.length ∧
      SubstitutionsThrough program.dimension source.updated.val source.transition hwf
        source.updated.val.length substitution

/-- The original successor uses exactly the native event's retained posting paths and
rejects any update outside the declared global state. No independent successor is supplied. -/
theorem original_successor_spec (program : policy_invariant.InvariantProgram) (event : Std.Usize)
    (hevent : event.val < program.events.val.length)
    (hwf : TransitionWF (program.events.val[event.val]'hevent).transition)
    (hdimension : program.dimension.val < Usize.max) (hstate : program.state.val.length < Usize.max)
    (hupdated : (program.events.val[event.val]'hevent).updated.val.length < Usize.max)
    (hpaths : ∀ path ∈ (program.events.val[event.val]'hevent).transition.coordinates.val,
      path.postings.val.length < Usize.max) :
    policy_map.original_successor program event ⦃ result =>
      OriginalSuccessorResult program (program.events.val[event.val]'hevent) hwf result ⦄ := by
  unfold policy_map.original_successor
  have hgood : ¬event >= alloc.vec.Vec.len program.events := by
    simpa [alloc.vec.Vec.len] using not_le.mpr hevent
  rw [ite_eq_right hgood]
  simp only [alloc.vec.Vec.index_slice_index]
  rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec program.events event hevent)]
  simp only [ok_bind]
  apply WP.spec_bind (original_successor_loop_spec program.state (program.events.val[event.val]'hevent)
    hstate hupdated)
  rintro ⟨updated, transition, valid⟩ ⟨rfl, rfl, hvalid⟩
  simp only [Aeneas.Std.uncurry]
  cases valid with
  | false => simp [OriginalSuccessorResult]
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (event_update_spec program.dimension
      (alloc.vec.Vec.deref (program.events.val[event.val]'hevent).updated)
      (program.events.val[event.val]'hevent).transition hwf hdimension
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hupdated) hpaths)
    intro result hresult
    cases result with
    | None => simp [OriginalSuccessorResult]
    | Some output =>
      rw [spec_ok]
      simp only [EventUpdateResult, alloc.vec.Vec.deref, Slice.from_val] at hresult
      simp only [OriginalSuccessorResult, alloc.vec.Vec.deref]
      exact ⟨hvalid.mp rfl, hresult.1, hresult.2.1, hresult.2.2.1⟩

def GlobalIndependentPrefix (globals : List Std.Usize) (substitution : List Expression)
    (templates : List Std.Usize) (count : Nat) : Prop :=
  ∀ index, index < count → ∀ coordinate ∈ templates,
    PolicyExpression.CoordinateFree coordinate
      (expressionAt substitution (globals.getD index 0#usize).val)

theorem global_independent_succ (globals : List Std.Usize) (substitution : List Expression)
    (templates : List Std.Usize) (count : Nat) :
    GlobalIndependentPrefix globals substitution templates (count + 1) ↔
      GlobalIndependentPrefix globals substitution templates count ∧
      (∀ coordinate ∈ templates, PolicyExpression.CoordinateFree coordinate
        (expressionAt substitution (globals.getD count 0#usize).val)) := by
  constructor
  · intro h
    exact ⟨fun index hi => h index (by omega), h count (by omega)⟩
  · rintro ⟨h, last⟩ index hi
    by_cases same : index = count
    · simpa only [same] using last
    · exact h index (by omega)

/-- Every global successor is independent of the quantified cell template. Lookups remain
ordinary source coordinates and are not silently substituted with an arbitrary cell. -/
theorem global_independent_spec (globals : alloc.vec.Vec Std.Usize)
    (substitution : alloc.vec.Vec Expression) (templates : alloc.vec.Vec Std.Usize)
    (hglobals : globals.val.length < Usize.max) (htemplates : templates.val.length < Usize.max)
    (hindices : ∀ coordinate ∈ globals.val, coordinate.val < substitution.val.length) :
    policy_map.map_event_predicate_loop globals substitution templates 0#usize true ⦃ result =>
      result = true ↔ GlobalIndependentPrefix globals.val substitution.val templates.val globals.val.length ⦄ := by
  unfold policy_map.map_event_predicate_loop
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool => globals.val.length - s.1.val)
    (inv := fun s => s.1.val ≤ globals.val.length ∧
      (s.2 = true ↔ GlobalIndependentPrefix globals.val substitution.val templates.val s.1.val))
  · rintro ⟨index, valid⟩ ⟨hile, hvalid⟩
    dsimp only at *
    unfold policy_map.map_event_predicate_loop.body
    by_cases hlt : index < alloc.vec.Vec.len globals
    · rw [ite_eq_left hlt]
      have hi : index.val < globals.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        constructor
        · intro impossible
          exact False.elim impossible
        · intro hall
          have impossible : false = true := hvalid.mpr (by
            intro previous hp
            exact hall previous (by omega))
          cases impossible
      | true =>
        simp only [↓reduceIte, alloc.vec.Vec.index_slice_index]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec globals index hi)]
        simp only [ok_bind]
        have hcoordinate := hindices (globals.val[index.val]'hi) (List.getElem_mem hi)
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec substitution (globals.val[index.val]'hi) hcoordinate)]
        simp only [ok_bind]
        apply WP.spec_bind (independent_spec (substitution.val[(globals.val[index.val]'hi).val]'hcoordinate)
          (alloc.vec.Vec.deref templates)
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using htemplates))
        intro nextValid hnextValid
        simp only [alloc.vec.Vec.deref, Slice.from_val] at hnextValid
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hn : next.val = index.val + 1 := by simpa using hnext
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hn, global_independent_succ]
        have hbefore := hvalid.mp rfl
        simpa only [hbefore, true_and, List.getD_eq_getElem _ _ hi, expressionAt,
          List.getD_eq_getElem _ _ hcoordinate] using hnextValid
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = globals.val.length := by
        have : ¬index.val < globals.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend] using hvalid
  · simp [GlobalIndependentPrefix]

noncomputable def nativeEnvironment (dimension : Std.Usize)
    (source : policy_invariant.InvariantEvent) (hwf : TransitionWF source.transition)
    (env : Std.Usize → ℚ) (coordinate : Std.Usize) : ℚ :=
  if coordinate.val < dimension.val then
    nativeNext source.updated.val source.transition hwf source.updated.val.length env coordinate else 0

theorem original_successor_environment (program : policy_invariant.InvariantProgram)
    (source : policy_invariant.InvariantEvent) (hwf : TransitionWF source.transition)
    (substitution : alloc.vec.Vec Expression)
    (result : OriginalSuccessorResult program source hwf (.Some substitution)) (env : Std.Usize → ℚ) :
    expressionEnvironment substitution.val env = nativeEnvironment program.dimension source hwf env := by
  have hsub := result.2.2.2
  funext coordinate
  by_cases hi : coordinate.val < program.dimension.val
  · rw [← input_env_expression_environment substitution.val hsub.2.1 env]
    simpa only [nativeEnvironment, ite_eq_left hi] using
      substitution_environment program.dimension source.updated.val source.transition hwf
        source.updated.val.length substitution hsub env coordinate hi
  · have hnot : ¬coordinate.val < substitution.val.length := by simpa only [hsub.1] using hi
    simp only [expressionEnvironment, List.getElem?_eq_none (Nat.le_of_not_gt hnot),
      nativeEnvironment, ite_eq_right hi]

def nextValuesSourceCost (B : Nat) (accesses : List policy_map.MapAccess)
    (chosen : policy_map.MapAccess) : Nat :=
  ∑ component ∈ Finset.range chosen.values.val.length,
    nextComponentCost B accesses chosen component accesses.length

theorem next_values_source_cost (B : Nat) (accesses : List policy_map.MapAccess)
    (chosen : policy_map.MapAccess) (values : alloc.vec.Vec Expression)
    (result : NextValuesResult accesses chosen B values chosen.values.val.length) :
    ∀ expression ∈ values.val, expressionCost B expression ≤ nextValuesSourceCost B accesses chosen := by
  intro expression hmember
  obtain ⟨component, hc, rfl⟩ := List.mem_iff_getElem.mp hmember
  have hcomponent : component < chosen.values.val.length := by simpa only [result.1] using hc
  have hcost := (result.2 component hcomponent).2
  rw [expressionAt, List.getD_eq_getElem _ _ hc] at hcost
  exact hcost.trans (Finset.single_le_sum (f := fun component =>
    nextComponentCost B accesses chosen component accesses.length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hcomponent))

def selectedSubstitutionCost (B : Nat) (source : policy_invariant.InvariantEvent)
    (accesses : List policy_map.MapAccess) (chosen : policy_map.MapAccess) : Nat :=
  updateSourceCost B source.transition source.updated.val.length +
    inputSourceCost B chosen.key.val + nextValuesSourceCost B accesses chosen

theorem selected_substitution_resources (program : policy_invariant.InvariantProgram)
    (source : policy_invariant.InvariantEvent) (hwf : TransitionWF source.transition)
    (schema : policy_map.MapSchema) (accesses : List policy_map.MapAccess) (chosen : policy_map.MapAccess)
    (original values output : alloc.vec.Vec Expression) (B : Nat)
    (hsource : OriginalSuccessorResult program source hwf (.Some original))
    (hkey : InputsWF chosen.key.val)
    (hvalues : NextValuesResult accesses chosen B values chosen.values.val.length)
    (binding : CellBindingResult schema chosen.key.val values.val original.val output) :
    output.val.length = program.dimension.val ∧ InputsWF output.val ∧
      ∀ expression ∈ output.val,
        expressionCost B expression ≤ selectedSubstitutionCost B source accesses chosen + 1 := by
  have hsub := hsource.2.2.2
  refine ⟨binding.1.trans hsub.1, cell_binding_wf schema _ _ _ output binding hsub.2.1 hkey
    (next_values_wf accesses chosen B values chosen.values.val.length hvalues), ?_⟩
  apply cell_binding_cost schema _ _ _ output binding B
    (selectedSubstitutionCost B source accesses chosen + 1)
  · intro expression hmember
    have hcost := hsub.2.2.2 B expression hmember
    unfold selectedSubstitutionCost
    omega
  · intro expression hmember
    have hcost := input_cost_le B chosen.key.val expression hmember
    unfold selectedSubstitutionCost
    omega
  · intro expression hmember
    have hcost := next_values_source_cost B accesses chosen values hvalues expression hmember
    unfold selectedSubstitutionCost
    omega

noncomputable def overrideValues (coordinates : List Std.Usize) (values : Nat → ℚ)
    (original : Std.Usize → ℚ) : Nat → Std.Usize → ℚ
  | 0 => original
  | count + 1 => fun coordinate =>
      if coordinate = coordinates.getD count 0#usize then values count
      else overrideValues coordinates values original count coordinate

theorem override_environment_values (coordinates : List Std.Usize) (expressions : List Expression)
    (env original : Std.Usize → ℚ) (values : Nat → ℚ) (count : Nat)
    (hvalues : ∀ index, index < count → expressionValue (expressionAt expressions index) env = values index) :
    overrideEnvironment coordinates expressions env original count = overrideValues coordinates values original count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    funext coordinate
    simp only [overrideEnvironment, overrideValues, hvalues count (by omega),
      ih (fun index hi => hvalues index (by omega))]

noncomputable def cellEnvironment (schema : policy_map.MapSchema) (key values : Nat → ℚ)
    (globals : Std.Usize → ℚ) : Std.Usize → ℚ :=
  overrideValues schema.values.val values
    (overrideValues schema.key.val key globals schema.key.val.length) schema.values.val.length

/-- A selected-cell binding combines the original native global successor with the
actual map successor at that exact key. The stored map is not replaced by one scalar cell. -/
theorem selected_cell_environment (program : policy_invariant.InvariantProgram)
    (source : policy_invariant.InvariantEvent) (hwf : TransitionWF source.transition)
    (schema : policy_map.MapSchema) (accesses : List policy_map.MapAccess) (chosen : policy_map.MapAccess)
    (substitution values output : alloc.vec.Vec Expression) (B : Nat)
    (hsource : OriginalSuccessorResult program source hwf (.Some substitution))
    (hvalues : NextValuesResult accesses chosen B values chosen.values.val.length)
    (binding : CellBindingResult schema chosen.key.val values.val substitution.val output)
    (hkshape : schema.key.val.length = chosen.key.val.length)
    (hvshape : schema.values.val.length = chosen.values.val.length)
    (hkvalid : ∀ coordinate ∈ schema.key.val, coordinate.val < substitution.val.length)
    (hvvalid : ∀ coordinate ∈ schema.values.val, coordinate.val < substitution.val.length)
    (hout : InputsWF output.val) (native : SemArb.World.PolicyMap.State (List ℚ) Nat)
    (hchosen : chosen ∈ accesses) (env : Std.Usize → ℚ) (hlookup : LookupCorrespondence native accesses env) :
    inputEnv output.val hout env = cellEnvironment schema
      (fun component => expressionValue (expressionAt chosen.key.val component) env)
      (SemArb.World.PolicyMap.next native (nativeUpdates accesses env) (keyValues chosen.key.val env))
      (nativeEnvironment program.dimension source hwf env) := by
  rw [cell_binding_environment schema chosen.key.val values.val substitution.val output binding
    hkshape (by simpa only [hvalues.1] using hvshape) hkvalid hvvalid hout env,
    original_successor_environment program source hwf substitution hsource env]
  rw [override_environment_values schema.values.val values.val env _
    (SemArb.World.PolicyMap.next native (nativeUpdates accesses env) (keyValues chosen.key.val env)) values.val.length
    (by
      intro component hc
      exact next_values_native native accesses chosen B values hvalues hchosen component
        (by simpa only [hvalues.1] using hc) env hlookup)]
  rw [override_environment_values schema.key.val chosen.key.val env _
    (fun component => expressionValue (expressionAt chosen.key.val component) env) chosen.key.val.length
    (by intros; rfl)]
  simp only [cellEnvironment, ← hkshape, hvalues.1, ← hvshape]

theorem selected_source_environment (program : policy_invariant.InvariantProgram)
    (source : policy_invariant.InvariantEvent) (hwf : TransitionWF source.transition)
    (schema : policy_map.MapSchema) (accesses : List policy_map.MapAccess) (chosen : policy_map.MapAccess)
    (substitution values output : alloc.vec.Vec Expression) (B : Nat)
    (hsource : OriginalSuccessorResult program source hwf (.Some substitution))
    (hvalues : NextValuesResult accesses chosen B values chosen.values.val.length)
    (binding : CellBindingResult schema chosen.key.val values.val substitution.val output)
    (hkshape : schema.key.val.length = chosen.key.val.length)
    (hvshape : schema.values.val.length = chosen.values.val.length)
    (hkvalid : ∀ coordinate ∈ schema.key.val, coordinate.val < substitution.val.length)
    (hvvalid : ∀ coordinate ∈ schema.values.val, coordinate.val < substitution.val.length)
    (hout : InputsWF output.val) (env : Std.Usize → ℚ) :
    inputEnv output.val hout env = cellEnvironment schema
      (fun component => expressionValue (expressionAt chosen.key.val component) env)
      (fun component => nextComponentValue accesses chosen component accesses.length env)
      (nativeEnvironment program.dimension source hwf env) := by
  rw [cell_binding_environment schema chosen.key.val values.val substitution.val output binding
    hkshape (by simpa only [hvalues.1] using hvshape) hkvalid hvvalid hout env,
    original_successor_environment program source hwf substitution hsource env]
  rw [override_environment_values schema.values.val values.val env _
    (fun component => nextComponentValue accesses chosen component accesses.length env) values.val.length
    (by
      intro component hc
      obtain ⟨hw, hv⟩ := (hvalues.2 component (by simpa only [hvalues.1] using hc)).1
      simp only [expressionValue, dite_eq_left hw, hv env])]
  rw [override_environment_values schema.key.val chosen.key.val env _
    (fun component => expressionValue (expressionAt chosen.key.val component) env) chosen.key.val.length
    (by intros; rfl)]
  simp only [cellEnvironment, ← hkshape, hvalues.1, ← hvshape]

theorem coordinates_member_bound (dimension : Std.Usize) (globals : Slice Std.Usize)
    (schema : policy_map.MapSchema) (accesses : Slice policy_map.MapAccess)
    (coordinates : alloc.vec.Vec Std.Usize)
    (established : CoordinatesEstablished dimension globals schema accesses coordinates)
    (coordinate : Std.Usize) (member : coordinate ∈ mapLayout globals.val schema accesses.val) :
    coordinate.val < dimension.val := by
  have hm : coordinate ∈ coordinates.val := by simpa only [established.layout] using member
  obtain ⟨index, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  have hbound := (established.state_valid index hi).1
  simpa only [alloc.vec.Vec.deref, Slice.from_val, List.getD_eq_getElem _ _ hi, UScalar.lt_equiv] using hbound

def SelectionValid (accesses : List policy_map.MapAccess) : opt.Opt Std.Usize → Prop
  | .None => True
  | .Some index => index.val < accesses.length

noncomputable def eventEnvironment (dimension : Std.Usize)
    (source : policy_invariant.InvariantEvent) (hwf : TransitionWF source.transition)
    (schema : policy_map.MapSchema) (accesses : List policy_map.MapAccess)
    (selected : opt.Opt Std.Usize) (env : Std.Usize → ℚ) : Std.Usize → ℚ :=
  match selected with
  | .None => nativeEnvironment dimension source hwf env
  | .Some index => if hi : index.val < accesses.length then
      let chosen := accesses[index.val]'hi
      cellEnvironment schema (fun component => expressionValue (expressionAt chosen.key.val component) env)
        (fun component => nextComponentValue accesses chosen component accesses.length env)
        (nativeEnvironment dimension source hwf env)
    else nativeEnvironment dimension source hwf env

def eventPredicateCost (B : Nat) (source : policy_invariant.InvariantEvent)
    (accesses : List policy_map.MapAccess) (selected : opt.Opt Std.Usize) (predicate : Expression) : Nat :=
  match selected with
  | .None => expressionCost (updateSourceCost B source.transition source.updated.val.length) predicate
  | .Some index => if hi : index.val < accesses.length then
      expressionCost (selectedSubstitutionCost B source accesses (accesses[index.val]'hi)) predicate
    else 0

def EventPredicateResult (program : policy_invariant.InvariantProgram)
    (source : policy_invariant.InvariantEvent) (hwf : TransitionWF source.transition)
    (schema : policy_map.MapSchema) (accesses : Slice policy_map.MapAccess)
    (selected : opt.Opt Std.Usize) (predicate : Expression) (B : Nat) : opt.Opt Expression → Prop
  | .None => True
  | .Some output =>
      (∃ coordinates, CoordinatesEstablished program.dimension (alloc.vec.Vec.deref program.state)
        schema accesses coordinates) ∧
      (∃ substitution, OriginalSuccessorResult program source hwf (.Some substitution) ∧
        GlobalIndependentPrefix program.state.val substitution.val (schema.key.val ++ schema.values.val)
          program.state.val.length) ∧
      SelectionValid accesses.val selected ∧
      Represents output (fun env => expressionValue predicate
        (eventEnvironment program.dimension source hwf schema accesses.val selected env)) ∧
      expressionCost B output ≤ eventPredicateCost B source accesses.val selected predicate

theorem deref_input_environment (values : alloc.vec.Vec Expression)
    (hslice : InputsWF (alloc.vec.Vec.deref values).val) (hvalues : InputsWF values.val)
    (env : Std.Usize → ℚ) :
    inputEnv (alloc.vec.Vec.deref values).val hslice env = inputEnv values.val hvalues env := by
  rw [input_env_expression_environment, input_env_expression_environment]
  simp only [alloc.vec.Vec.deref, Slice.from_val]

/-- The actual map predicate constructor binds a selected native cell to the same
original event as every global update. Its arbitrary-cell branch preserves the template,
while still applying the complete global successor. -/
theorem map_event_predicate_spec (program : policy_invariant.InvariantProgram) (event : Std.Usize)
    (hevent : event.val < program.events.val.length)
    (hwf : TransitionWF (program.events.val[event.val]'hevent).transition)
    (schema : policy_map.MapSchema) (accesses : Slice policy_map.MapAccess)
    (selected : opt.Opt Std.Usize) (predicate : Expression) (B : Nat)
    (hpredicate : ScalarExprWF predicate)
    (haccesses : ∀ access ∈ accesses.val, AccessRepresentation access)
    (hdimension : program.dimension.val < Usize.max) (hlen : accesses.val.length < Usize.max)
    (hlayout : (mapLayout program.state.val schema accesses.val).length < Usize.max)
    (hupdated : (program.events.val[event.val]'hevent).updated.val.length < Usize.max)
    (hpaths : ∀ path ∈ (program.events.val[event.val]'hevent).transition.coordinates.val,
      path.postings.val.length < Usize.max) :
    policy_map.map_event_predicate program event schema accesses selected predicate ⦃ result =>
      EventPredicateResult program (program.events.val[event.val]'hevent) hwf
        schema accesses selected predicate B result ⦄ := by
  have hlength : program.state.val.length + schema.key.val.length + schema.values.val.length +
      (lookupCoordinates accesses.val).length < Usize.max := by
    simpa only [mapLayout, List.length_append] using hlayout
  unfold policy_map.map_event_predicate
  apply WP.spec_bind (map_coordinates_spec program.dimension (alloc.vec.Vec.deref program.state)
    schema accesses hlen (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hlayout))
  intro coordinateResult hcoordinates
  cases coordinateResult with
  | None => simp [EventPredicateResult]
  | Some coordinates =>
    apply WP.spec_bind (original_successor_spec program event hevent hwf hdimension (by omega) hupdated hpaths)
    intro sourceResult hsource
    cases sourceResult with
    | None => simp [EventPredicateResult]
    | Some original =>
      have hsub := hsource.2.2.2
      simp only [vector_clone_eq core.clone.CloneUsize schema.key (fun _ _ => rfl), ok_bind]
      apply WP.spec_bind (append_indices_spec schema.key (alloc.vec.Vec.deref schema.values)
        (by simp only [alloc.vec.Vec.deref, Slice.from_val]; omega))
      intro templates htemplates
      have ht : templates.val = schema.key.val ++ schema.values.val := by
        simpa only [alloc.vec.Vec.deref, Slice.from_val] using htemplates
      have hglobalindices : ∀ coordinate ∈ program.state.val, coordinate.val < original.val.length := by
        intro coordinate hm
        rw [hsub.1]
        exact coordinates_member_bound _ _ _ _ _ hcoordinates coordinate
          (by simp [mapLayout, alloc.vec.Vec.deref, Slice.from_val, hm])
      have hkeyindices : ∀ coordinate ∈ schema.key.val, coordinate.val < original.val.length := by
        intro coordinate hm
        rw [hsub.1]
        exact coordinates_member_bound _ _ _ _ _ hcoordinates coordinate
          (by simp [mapLayout, alloc.vec.Vec.deref, Slice.from_val, hm])
      have hvalueindices : ∀ coordinate ∈ schema.values.val, coordinate.val < original.val.length := by
        intro coordinate hm
        rw [hsub.1]
        exact coordinates_member_bound _ _ _ _ _ hcoordinates coordinate
          (by simp [mapLayout, alloc.vec.Vec.deref, Slice.from_val, hm])
      apply WP.spec_bind (global_independent_spec program.state original templates
        (by omega) (by rw [ht, List.length_append]; omega) hglobalindices)
      intro independent hindependent
      cases independent with
      | false => simp [EventPredicateResult]
      | true =>
        simp only [↓reduceIte]
        have hind : GlobalIndependentPrefix program.state.val original.val
            (schema.key.val ++ schema.values.val) program.state.val.length := by
          simpa only [ht] using hindependent.mp rfl
        cases selected with
        | None =>
          refine spec_mono (substitute_expression_spec predicate (alloc.vec.Vec.deref original)
            hpredicate (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hsub.2.1)
            B (updateSourceCost B (program.events.val[event.val]'hevent).transition
              (program.events.val[event.val]'hevent).updated.val.length)
            (by
              intro expression hm
              have hcost := hsub.2.2.2 B expression (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hm)
              omega)) ?_
          intro result hresult
          cases result with
          | None => trivial
          | Some output =>
            refine ⟨⟨coordinates, hcoordinates⟩, ⟨original, hsource, hind⟩, trivial, ?_, hresult.2⟩
            refine represents_congr _ _ _ hresult.1 ?_
            intro env
            simp only [eventEnvironment]
            rw [deref_input_environment original _ hsub.2.1 env, input_env_expression_environment,
              original_successor_environment program _ hwf original hsource env]
        | Some index =>
          by_cases hi : index.val < accesses.val.length
          · have hchosen := hcoordinates.access_shapes _ (List.getElem_mem hi)
            have hshapes : ∀ access ∈ accesses.val,
                AccessRepresentation access ∧ PolicyMapSubstitution.AccessShape (accesses.val[index.val]'hi) access := by
              intro access hmember
              have hshape := hcoordinates.access_shapes access hmember
              exact ⟨haccesses access hmember, hshape.1.trans hchosen.1.symm,
                hshape.2.1.trans hchosen.2.1.symm, hshape.2.2.trans hchosen.2.1.symm⟩
            apply WP.spec_bind (map_next_values_spec accesses index B hi hshapes hlen
              (by rw [hchosen.1]; omega) (by rw [hchosen.2.1]; omega))
            intro nextResult hnext
            cases nextResult with
            | None => exact False.elim hnext
            | Some values =>
              rw [eq_ok_of_spec_eq (Slice.index_usize_spec accesses index hi)]
              simp only [ok_bind]
              apply WP.spec_bind (bind_map_cell_spec schema (alloc.vec.Vec.deref (accesses.val[index.val]'hi).key)
                (alloc.vec.Vec.deref values) original
                (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hchosen.1.symm)
                (by simpa only [alloc.vec.Vec.deref, Slice.from_val, hnext.1] using hchosen.2.1.symm)
                hkeyindices hvalueindices
                (by simp only [alloc.vec.Vec.deref, Slice.from_val, hchosen.1]; omega)
                (by simp only [alloc.vec.Vec.deref, Slice.from_val, hnext.1, hchosen.2.1]; omega))
              intro bindingResult hbinding
              simp only [alloc.vec.Vec.deref, Slice.from_val] at hbinding
              cases bindingResult with
              | None => exact False.elim hbinding
              | Some substitution =>
                have hstorage := selected_substitution_resources program _ hwf schema accesses.val
                  (accesses.val[index.val]'hi) original values substitution B hsource
                  (haccesses _ (List.getElem_mem hi)).1 hnext hbinding
                refine spec_mono (substitute_expression_spec predicate (alloc.vec.Vec.deref substitution)
                  hpredicate (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hstorage.2.1)
                  B (selectedSubstitutionCost B (program.events.val[event.val]'hevent)
                    accesses.val (accesses.val[index.val]'hi))
                  (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hstorage.2.2)) ?_
                intro result hresult
                cases result with
                | None => trivial
                | Some output =>
                  refine ⟨⟨coordinates, hcoordinates⟩, ⟨original, hsource, hind⟩, hi, ?_, ?_⟩
                  · refine represents_congr _ _ _ hresult.1 ?_
                    intro env
                    simp only [eventEnvironment, dite_eq_left hi]
                    rw [deref_input_environment substitution _ hstorage.2.1 env,
                      selected_source_environment program _ hwf schema accesses.val (accesses.val[index.val]'hi)
                      original values substitution B hsource hnext hbinding hchosen.1.symm hchosen.2.1.symm
                      hkeyindices hvalueindices hstorage.2.1 env]
                  · simpa only [eventPredicateCost, dite_eq_left hi] using hresult.2
          · have hbad : index >= Slice.len accesses := by
              simpa [Slice.len] using Nat.le_of_not_gt hi
            simp only [policy_map.map_next_values, ite_eq_left hbad, ok_bind, spec_ok, EventPredicateResult]

noncomputable def dimensionEnvironment (dimension : Std.Usize) (env : Std.Usize → ℚ)
    (coordinate : Std.Usize) : ℚ :=
  if coordinate.val < dimension.val then env coordinate else 0

theorem identity_environment (dimension : Std.Usize) (identity : alloc.vec.Vec Expression)
    (result : IdentityVector identity dimension.val) (env : Std.Usize → ℚ) :
    expressionEnvironment identity.val env = dimensionEnvironment dimension env := by
  funext coordinate
  by_cases hi : coordinate.val < dimension.val
  · have hindex : coordinate.val < identity.val.length := by simpa only [result.1] using hi
    simp only [expressionEnvironment, List.getElem?_eq_getElem hindex,
      result.2.2.1 coordinate hindex, dimensionEnvironment, ite_eq_left hi]
    simp [expressionValue, ScalarExprWF, absScalarExpr, SemArb.World.ScalarExpr.eval]
  · have hindex : ¬coordinate.val < identity.val.length := by simpa only [result.1] using hi
    simp only [expressionEnvironment, List.getElem?_eq_none (Nat.le_of_not_gt hindex),
      dimensionEnvironment, ite_eq_right hi]

theorem values_at_resources (chosen : policy_map.MapAccess) (values : alloc.vec.Vec Expression)
    (result : values.val = chosen.values.val.map amount.ScalarExpr.Input) (B : Nat) :
    values.val.length = chosen.values.val.length ∧ InputsWF values.val ∧
      (∀ expression ∈ values.val, expressionCost B expression = B + 1) ∧
      ∀ component, component < values.val.length → ∀ env,
        expressionValue (expressionAt values.val component) env = env (chosen.values.val.getD component 0#usize) := by
  refine ⟨by simp only [result, List.length_map], ?_, ?_, ?_⟩
  · intro expression member
    rw [result] at member
    obtain ⟨coordinate, _, rfl⟩ := List.mem_map.mp member
    trivial
  · intro expression member
    rw [result] at member
    obtain ⟨coordinate, _, rfl⟩ := List.mem_map.mp member
    rfl
  · intro component hc env
    have hchosen : component < chosen.values.val.length := by simpa only [result, List.length_map] using hc
    rw [expressionAt, List.getD_eq_getElem _ _ hc]
    simp only [result, List.getElem_map, List.getD_eq_getElem _ _ hchosen]
    simp [expressionValue, ScalarExprWF, absScalarExpr, SemArb.World.ScalarExpr.eval]

def lookupSubstitutionCost (B : Nat) (chosen : policy_map.MapAccess) : Nat :=
  B + inputSourceCost B chosen.key.val

def lookupPredicateCost (B : Nat) (chosen : policy_map.MapAccess) (predicate : Expression) : Nat :=
  expressionCost (lookupSubstitutionCost B chosen) predicate

noncomputable def lookupEnvironment (dimension : Std.Usize) (schema : policy_map.MapSchema)
    (chosen : policy_map.MapAccess) (env : Std.Usize → ℚ) : Std.Usize → ℚ :=
  cellEnvironment schema (fun component => expressionValue (expressionAt chosen.key.val component) env)
    (fun component => env (chosen.values.val.getD component 0#usize)) (dimensionEnvironment dimension env)

structure LookupBindingResult (dimension : Std.Usize) (schema : policy_map.MapSchema)
    (chosen : policy_map.MapAccess) (B : Nat) (output : alloc.vec.Vec Expression) : Prop where
  length : output.val.length = dimension.val
  wf : InputsWF output.val
  cost : ∀ expression ∈ output.val, expressionCost B expression ≤ lookupSubstitutionCost B chosen + 1
  environment : ∀ env, inputEnv output.val wf env = lookupEnvironment dimension schema chosen env

/-- The before-cell expression uses the original global environment and the original
native lookup, with the same key binding as the event successor. -/
theorem lookup_binding_result (dimension : Std.Usize) (schema : policy_map.MapSchema)
    (chosen : policy_map.MapAccess) (B : Nat) (identity values output : alloc.vec.Vec Expression)
    (hidentity : IdentityVector identity dimension.val)
    (hvalues : values.val = chosen.values.val.map amount.ScalarExpr.Input)
    (hkey : InputsWF chosen.key.val)
    (binding : CellBindingResult schema chosen.key.val values.val identity.val output)
    (hkshape : schema.key.val.length = chosen.key.val.length)
    (hvshape : schema.values.val.length = chosen.values.val.length)
    (hkvalid : ∀ coordinate ∈ schema.key.val, coordinate.val < identity.val.length)
    (hvvalid : ∀ coordinate ∈ schema.values.val, coordinate.val < identity.val.length) :
    LookupBindingResult dimension schema chosen B output := by
  have hlookups := values_at_resources chosen values hvalues B
  have hout := cell_binding_wf schema chosen.key.val values.val identity.val output binding
    hidentity.2.1 hkey hlookups.2.1
  refine ⟨binding.1.trans hidentity.1, hout, ?_, ?_⟩
  · apply cell_binding_cost schema _ _ _ output binding B (lookupSubstitutionCost B chosen + 1)
    · intro expression member
      rw [hidentity.2.2.2 B expression member]
      unfold lookupSubstitutionCost
      omega
    · intro expression member
      have hcost := input_cost_le B chosen.key.val expression member
      unfold lookupSubstitutionCost
      omega
    · intro expression member
      rw [hlookups.2.2.1 expression member]
      unfold lookupSubstitutionCost
      omega
  · intro env
    rw [cell_binding_environment schema chosen.key.val values.val identity.val output binding
      hkshape (by simpa only [hlookups.1] using hvshape) hkvalid hvvalid hout env,
      identity_environment dimension identity hidentity env]
    rw [override_environment_values schema.values.val values.val env _
      (fun component => env (chosen.values.val.getD component 0#usize)) values.val.length
      (fun component hc => hlookups.2.2.2 component hc env)]
    rw [override_environment_values schema.key.val chosen.key.val env _
      (fun component => expressionValue (expressionAt chosen.key.val component) env) chosen.key.val.length
      (by intros; rfl)]
    simp only [lookupEnvironment, cellEnvironment, ← hkshape, hlookups.1, ← hvshape]

end SemArb.Realization.PolicyMapSuccessor
