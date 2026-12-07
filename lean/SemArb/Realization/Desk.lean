import SemArb.World.Evidence
import SemArb.World.Query
import S1.CanonicalRealization

/-!
# Realization.Desk: the exact core as a term of `S1.Realization` on tape prefixes

Specifies the exact realization contract between the Rust desk fold (`exact` + interner over
`Establishes` rows) and the world-system on ordered tape prefixes (Plan §1.1 & §1.4):

- **World-system:** `W := List Record` (ordered tape prefixes), `U := Record`, `step := appendOne`
  (`prefix ++ [r]`), `obs : QueryId → List Record → Answer` (the specified query evaluated on the
  folded view at that cut).
- **Two links, each with its grade:**
  1. Decoder + interner under `Establishes` rows (`decode : Record → Decoded`), where dense local
     integer IDs live strictly inside the abstraction map `abs : State → View` and NEVER leak into
     queries or answers typed in writers' scoped identities (`noEncodeForFirstAppearance`).
  2. The Aeneas-modeled fold (`foldStep : State → Record → State`) over `init : State`.
- **Equivariance holds by construction** (`foldl_appendOne`), so the proof obligation on every
  extracted Rust fold is **faithfulness**: `readState q (encode prefix) = obs q prefix` together
  with read-trace certificate soundness (`readTraceCertificateSound`).
- **Canonical terminal quotient (`desk_maps_uniquely_to_canonical`):** instantiates
  `S1.canonicalTerminal` on `deskRealization`, yielding the unique surjective homomorphism onto
  `Z* = S1.canonicalRealization`.
-/

set_option autoImplicit false

namespace SemArb
namespace Realization

open SemArb.World

/-! ## 1. The tape-prefix world-system -/

/-- Append one arrived record to a tape prefix. -/
def appendRecord (prefixRecs : List Record) (r : Record) : List Record :=
  prefixRecs ++ [r]

lemma foldl_appendRecord {State : Type} (step : State → Record → State)
    (init : State) (prefixRecs : List Record) (r : Record) :
    (appendRecord prefixRecs r).foldl step init = step (prefixRecs.foldl step init) r := by
  unfold appendRecord
  rw [List.foldl_append]
  rfl

/-! ## 2. Exact desk fold contract up to dense-id abstraction -/

/-- The formal contract an Aeneas-modeled Rust desk fold satisfies for a query family
`obs : QueryId → List Record → Answer` over tape prefixes:
- `State` is the concrete Rust state (including dense first-appearance interning tables);
- `abs : State → View` abstracts `State` back to the writers' scoped-identity `View`, discarding
  dense-id gauge;
- `encode` is defined as `List.foldl step init`, so equivariance holds by construction;
- `abs_fold` states that `abs` commutes with appending a record to the specified view fold;
- `faithful` states that every Rust query answer matches the specification `obs`. -/
structure DeskFold (QueryId Answer : Type) (obs : QueryId → List Record → Answer) where
  State : Type
  init : State
  step : State → Record → State
  read : QueryId → State → Answer
  abs : State → View
  specView : List Record → View
  abs_correct : ∀ prefixRecs, abs (prefixRecs.foldl step init) = specView prefixRecs
  faithful : ∀ q prefixRecs, read q (prefixRecs.foldl step init) = obs q prefixRecs

/-- The encoding function of a `DeskFold`: folding the prefix from `init`. -/
def DeskFold.encode {QueryId Answer : Type} {obs : QueryId → List Record → Answer}
    (D : DeskFold QueryId Answer obs) (prefixRecs : List Record) : D.State :=
  prefixRecs.foldl D.step D.init

/-- **Equivariance holds by construction** for any `DeskFold`. -/
theorem DeskFold.equivariant {QueryId Answer : Type} {obs : QueryId → List Record → Answer}
    (D : DeskFold QueryId Answer obs) (prefixRecs : List Record) (r : Record) :
    D.encode (appendRecord prefixRecs r) = D.step (D.encode prefixRecs) r :=
  foldl_appendRecord D.step D.init prefixRecs r

/-- Reachable concrete states of `D` (the image of `D.encode` over all finite tape prefixes). -/
def DeskFold.ReachableState {QueryId Answer : Type} {obs : QueryId → List Record → Answer}
    (D : DeskFold QueryId Answer obs) : Type :=
  { s : D.State // ∃ prefixRecs : List Record, D.encode prefixRecs = s }

/-- **The exact core realizes `(List Record, appendRecord, obs)` as a term of `S1.Realization`.**
Constructed on `D.ReachableState`, so surjectivity, equivariance, and faithfulness all hold with
zero unproved obligations beyond `D.faithful`. -/
def deskRealization {QueryId Answer : Type} {obs : QueryId → List Record → Answer}
    (D : DeskFold QueryId Answer obs) : S1.Realization appendRecord obs where
  Z := D.ReachableState
  encode := fun p => ⟨D.encode p, ⟨p, rfl⟩⟩
  stepZ := fun ⟨s, hs⟩ r =>
    ⟨D.step s r, by
      rcases hs with ⟨p, rfl⟩
      exact ⟨appendRecord p r, D.equivariant p r⟩⟩
  readZ := fun q ⟨s, _⟩ => D.read q s
  surj := fun ⟨s, hs⟩ => by
    rcases hs with ⟨p, rfl⟩
    exact ⟨p, rfl⟩
  equivariant := fun p r => by
    apply Subtype.ext
    exact D.equivariant p r
  faithful := fun q p => D.faithful q p

/-- **Universal map onto `Z*` (`desk_maps_uniquely_to_canonical`).** Every faithful `DeskFold`
admits a unique surjective structure-preserving homomorphism onto `S1.canonicalRealization`
(`Z* = W / ~_{Q,T}`). -/
theorem desk_maps_uniquely_to_canonical {QueryId Answer : Type}
    {obs : QueryId → List Record → Answer}
    (D : DeskFold QueryId Answer obs) :
    ∃ π : S1.RealizationHom (deskRealization D) (S1.canonicalRealization appendRecord obs),
      Function.Surjective π.toFun ∧
      ∀ π' : S1.RealizationHom (deskRealization D) (S1.canonicalRealization appendRecord obs),
        π'.toFun = π.toFun :=
  S1.canonicalTerminal appendRecord obs (deskRealization D)

/-! ## 3. Read-trace certificate soundness (Plan §1.2) -/

/-- **Read-trace certificate soundness (`readTraceCertificateSound`).** When a law `eval` factors
through its recorded read trace `trace` (`complete`) and every compatible history in `Γ(view, cs)`
returns the recorded trace replies on an inhabited `Γ(view, cs)`, the law's answer is established
identically across every compatible history. -/
theorem readTraceCertificateSound
    {Trace Answer : Type}
    (view : View) (cs : List Constraint)
    (trace : History → Trace)
    (eval : History → Answer)
    (interpret : Trace → Answer)
    (complete : ∀ h, eval h = interpret (trace h))
    (h₀ : History) (h₀_mem : h₀ ∈ admittedBy view cs)
    (hReplies : ∀ h, h ∈ admittedBy view cs → trace h = trace h₀) :
    (∃ h, h ∈ admittedBy view cs) ∧ ∀ h, h ∈ admittedBy view cs → eval h = eval h₀ :=
  Witnesses.fixedCompleteReadEstablishes
    (fun h => h ∈ admittedBy view cs) trace eval interpret complete h₀ h₀_mem hReplies

end Realization
end SemArb
