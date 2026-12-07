import SemArb.World.Amount

/-!
# World and realization separation witnesses

Concrete separation theorems establishing the distinctions that the world, evidence, funding,
measurement, and information-use contracts must preserve:

- **Realization:** first-appearance interning order is not a function of the semantic set of names;
  per-field separation does not imply global `NothingExtra`; eventual account invariance does not
  collapse cut-sensitive availability queries.
- **Evidence:** receipt does not establish availability; existential observations do not fix a
  selection; complete coverage of a key can still leave conflicting assertions unresolved; a fixed
  complete trace establishes its answer on an inhabited set; divergence within one trace's fiber
  witnesses a missing dependency.
- **Funding:** acknowledgment-only cash checks miss later economic prefix deficits; prefix-closed
  invariants lift by induction; checked projected claims lift through enclosures; repeated unit
  postings exceed any fixed capacity.
- **Measurement:** agreement on a measured scope leaves reads outside that scope unconstrained.
- **Information use:** class summaries and observed results cannot decide independence; decisions
  whose inputs factor through the permitted projection inherit independence.
-/

set_option autoImplicit false

namespace SemArb.World.Witnesses

section Realization

def semanticHistory (entries : List Bool) : Bool → Bool := entries.contains

def firstAppearance (entries : List Bool) : List Bool := entries.eraseDups

/-- The same set of names supports both arrival orders and their distinct layouts. -/
theorem noEncodeForFirstAppearance :
    ¬ ∃ encode : (Bool → Bool) → List Bool,
        ∀ entries, encode (semanticHistory entries) = firstAppearance entries := by
  rintro ⟨encode, h⟩
  have same : semanticHistory [false, true] = semanticHistory [true, false] := by
    funext name
    cases name <;> decide
  have different : firstAppearance [false, true] ≠ firstAppearance [true, false] := by decide
  exact different ((h _).symm.trans ((congrArg encode same).trans (h _)))

def sees (state : Bool × Bool) : Bool := xor state.1 state.2

def inertAfter (state : Bool × Bool) (us : List Unit) : Bool × Bool :=
  us.foldl (fun w _ => w) state

theorem after_identity (state : Bool × Bool) (us : List Unit) : inertAfter state us = state := by
  induction us with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem eachFieldSeparates :
    sees (false, false) ≠ sees (true, false) ∧
    sees (false, false) ≠ sees (false, true) := by decide

/-- The two states agree throughout the observation language under every continuation. -/
theorem fieldWitnessesDoNotImplyNothingExtra :
    (false, false) ≠ (true, true) ∧
      ∀ us : List Unit,
        sees (inertAfter (false, false) us) = sees (inertAfter (true, true) us) := by
  refine ⟨by decide, ?_⟩
  intro us
  rw [after_identity, after_identity]
  decide

def heldBy (records : List Bool) (cut : Nat) (fact : Bool) : Bool :=
  (records.take cut).contains fact

/-- The resolved views agree at the final cut and distinguish availability at the earlier cut. -/
theorem eventual_account_and_past_cut_distinguish_different_queries :
    (∀ fact, heldBy [true, false] 2 fact = heldBy [false, true] 2 fact) ∧
      heldBy [true, false] 1 true ≠ heldBy [false, true] 1 true := by
  constructor
  · intro fact
    cases fact <;> decide
  · decide

end Realization

section Evidence

def avail (receipt release cut : Nat) : Bool := receipt ≤ cut && release ≤ cut

/-- A received record becomes usable at the cut that includes its release. -/
theorem receiptDoesNotEstablishAvailability :
    (8 : Nat) ≤ 10 ∧ avail 8 20 10 = false ∧ avail 8 20 20 = true := by decide

inductive ReadKind where
  | witnessed
  | exhaustive
  deriving DecidableEq

def Included (observed history : List Nat) : Prop :=
  ∀ entry ∈ observed, entry ∈ history

def Covered (closed : List Nat) (trace : List (ReadKind × Nat)) : Prop :=
  ∀ key, (ReadKind.exhaustive, key) ∈ trace → key ∈ closed

theorem known_occurrence_survives {observed history : List Nat}
    (h : Included observed history) {entry : Nat} (he : entry ∈ observed) :
    entry ∈ history :=
  h entry he

/-- The witnessed occurrence survives in both histories while their selected entries differ. -/
theorem existential_evidence_does_not_fix_selection :
    Included [1] [1] ∧ Included [1] [2, 1] ∧
      Covered [] [(ReadKind.witnessed, 0)] ∧
      ([1] : List Nat).head? ≠ ([2, 1] : List Nat).head? := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro entry h
    exact h
  · intro entry h
    exact List.mem_cons_of_mem 2 h
  · intro key h
    simp at h

/-- Complete coverage of one key can preserve two distinct assertions at that key. -/
theorem complete_assertions_can_leave_resolution_open :
    let assertions := [false, true]
    Covered [0] [(ReadKind.exhaustive, 0)] ∧
      false ∈ assertions ∧ true ∈ assertions ∧ false ≠ true := by
  intro assertions
  refine ⟨?_, by decide, by decide, by decide⟩
  intro key hk
  simp_all

/-- A complete trace with fixed replies determines an answer throughout an inhabited set. -/
theorem fixedCompleteReadEstablishes
    {History Trace Answer : Type}
    (compatible : History → Prop) (trace : History → Trace)
    (read : History → Answer) (interpret : Trace → Answer)
    (complete : ∀ h, read h = interpret (trace h))
    (h₀ : History) (inhabited : compatible h₀)
    (replies : ∀ h, compatible h → trace h = trace h₀) :
    (∃ h, compatible h) ∧ ∀ h, compatible h → read h = read h₀ := by
  exact ⟨⟨h₀, inhabited⟩, fun h hh => by rw [complete h, complete h₀, replies h hh]⟩

/-- A disagreement within one trace's fiber witnesses a missing dependency. -/
theorem divergentReadCannotFactorThroughTrace
    {History Trace Answer : Type}
    (trace : History → Trace) (read : History → Answer)
    {first second : History}
    (sameTrace : trace first = trace second)
    (distinctRead : read first ≠ read second) :
    ¬ ∃ interpret : Trace → Answer, ∀ h, read h = interpret (trace h) := by
  rintro ⟨interpret, complete⟩
  apply distinctRead
  rw [complete first, complete second, sameTrace]

end Evidence

section Funding

def choseAct (tick : Nat) : Bool := tick == 0

def freeCash (tick : Nat) : Int := if tick == 2 then -1 else 0

/-- The acknowledgment preserves free cash and the later economic prefix has a deficit. -/
theorem ackSafetyAllowsBadPrefix :
    (∀ tick, choseAct tick = true → 0 ≤ freeCash (tick + 1)) ∧
      freeCash 2 < 0 := by
  refine ⟨?_, by decide⟩
  intro tick h
  have hzero : tick = 0 := by simpa [choseAct] using h
  subst tick
  decide

inductive Reach {S : Type} (step : S → S → Prop) (start : S) : S → Prop where
  | initial : Reach step start start
  | advance {x y : S} : Reach step start x → step x y → Reach step start y

theorem invariantAtEveryPrefix
    {S : Type} (step : S → S → Prop) (holds : S → Prop) (start : S)
    (initial : holds start)
    (preserved : ∀ {x y}, step x y → holds x → holds y) :
    ∀ x, Reach step start x → holds x := by
  intro x reaches
  induction reaches with
  | initial => exact initial
  | advance _ transition ih => exact preserved transition ih

/-- An enclosure lifts its checked projected claim to every compatible history's projection. -/
theorem checkedClaimLifts
    {H Y : Type}
    (compatible : H → Prop) (project : H → Y)
    (enclosure claim : Y → Prop)
    (covers : ∀ h, compatible h → enclosure (project h))
    (checked : ∀ y, enclosure y → claim y) :
    ∀ h, compatible h → claim (project h) :=
  fun h hh => checked (project h) (covers h hh)

/-- Repeated unit postings eventually exceed any fixed capacity. -/
theorem unitPostingsUnbounded (capacity : Nat) :
    ∃ count : Nat, capacity < count * 1 :=
  ⟨capacity + 1, by omega⟩

/-- Repeated unit postings evaluated by `Amount.Expr.const 1` exceed any fixed rational capacity. -/
theorem unitExprPostingsUnbounded (capacity : ℚ) :
    ∃ count : Nat, capacity < (count : ℚ) * (Expr.const (ι := Empty) (κ := Empty) 1).eval Empty.elim [] := by
  refine ⟨⌈capacity⌉.toNat + 1, ?_⟩
  simp only [Expr.eval, mul_one]
  have h1 : capacity ≤ (⌈capacity⌉ : ℚ) := Int.le_ceil capacity
  have h2 : (⌈capacity⌉ : ℚ) ≤ ((⌈capacity⌉.toNat : ℤ) : ℚ) :=
    Int.cast_le.mpr (Int.self_le_toNat ⌈capacity⌉)
  rw [Int.cast_natCast] at h2
  have h3 : ((⌈capacity⌉.toNat : Nat) : ℚ) < ((⌈capacity⌉.toNat + 1 : Nat) : ℚ) :=
    Nat.cast_lt.mpr (Nat.lt_succ_self _)
  exact lt_of_le_of_lt (le_trans h1 h2) h3

end Funding

/-- Exact agreement on the measured set leaves a read outside that set free to differ. -/
theorem measuredAgreementLeavesUntestedReadFree
    {History Question : Type} [DecidableEq History] [DecidableEq Question]
    (measured : History → Question → Prop)
    (reference : History → Question → Bool)
    (h₀ : History) (q₀ : Question) (outside : ¬ measured h₀ q₀) :
    ∃ candidate : History → Question → Bool,
      (∀ h q, measured h q → candidate h q = reference h q) ∧
        candidate h₀ q₀ ≠ reference h₀ q₀ := by
  let candidate := fun h q =>
    if h = h₀ ∧ q = q₀ then !(reference h q) else reference h q
  refine ⟨candidate, ?_, ?_⟩
  · intro h q onScope
    have different : ¬ (h = h₀ ∧ q = q₀) := by
      rintro ⟨rfl, rfl⟩
      exact outside onScope
    simp [candidate, different]
  · cases h : reference h₀ q₀ <;> simp [candidate, h]

section InformationUse

/-- Equal permitted information fixes the policy's effect across compatible histories. -/
def Independent {History Permitted Effect : Type}
    (compatible : History → Prop) (permitted : History → Permitted)
    (choose : History → Effect) : Prop :=
  ∀ left right, compatible left → compatible right →
    permitted left = permitted right → choose left = choose right

def observed {History Classes : Type} (atCut : History)
    (decision : Classes × (History → Bool)) : Classes × Bool :=
  (decision.1, decision.2 atCut)

/-- The same class summary and reply can come from policies with different dependencies. -/
theorem classesAndObservedResultCannotDecideIndependence
    {History Permitted Classes : Type}
    (compatible : History → Prop) (permitted : History → Permitted)
    (classes : Classes) (signal : History → Bool)
    (first second : History) (firstValid : compatible first)
    (secondValid : compatible second) (samePermitted : permitted first = permitted second)
    (signalChanges : signal first ≠ signal second) :
    ¬ ∃ check : Classes × Bool → Prop,
      ∀ decision : Classes × (History → Bool),
        check (observed first decision) ↔ Independent compatible permitted decision.2 := by
  rintro ⟨check, verifies⟩
  let quiet : Classes × (History → Bool) := (classes, fun _ => signal first)
  let throughArtifact : Classes × (History → Bool) := (classes, signal)
  have quietIndependent : Independent compatible permitted quiet.2 := by
    intro _ _ _ _ _
    rfl
  have accepted : check (observed first quiet) :=
    (verifies quiet).mpr quietIndependent
  have traceEqual : observed first quiet = observed first throughArtifact := rfl
  have acceptedArtifact : check (observed first throughArtifact) := traceEqual ▸ accepted
  have independentArtifact := (verifies throughArtifact).mp acceptedArtifact
  exact signalChanges (independentArtifact first second firstValid secondValid samePermitted)

/-- A decision on inputs derived from the permitted projection inherits their independence. -/
theorem policyIndependenceOfFactoredInputs
    {History Permitted Inputs Effect : Type}
    (compatible : History → Prop) (permitted : History → Permitted)
    (inputs : History → Inputs) (derive : Permitted → Inputs)
    (factor : ∀ w, compatible w → inputs w = derive (permitted w))
    (choose : Inputs → Effect) :
    Independent compatible permitted (fun w => choose (inputs w)) := by
  intro left right leftValid rightValid samePermitted
  change choose (inputs left) = choose (inputs right)
  rw [factor left leftValid, factor right rightValid, samePermitted]

end InformationUse

end SemArb.World.Witnesses
