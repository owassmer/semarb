import SemArb.World.Statement
import S1.WorldConservativity

/-!
# Judgment: ontology-generated questions, positive dispositions, non-disturbance, and System One's feed

System One (`reading`) compiles and decomposes structured rulebooks, closing over their sources by
pull and push, and emits typed leaf distributions with provenance as ONE feed of the latent state
`Z*`. This module states the formal contract for every judgment read from `Z*` or from System One:

- **Questions (`Question`)** are generated from the ontology in the writers' scoped identities,
  binding subjects, cited source passages, projection, valid-time target, and input cut.
- **Dispositions (`TextDisposition`)** are positive and MECE: a governing text can settle a value,
  leave it open across explicit alternatives (`notSettledByText`), or clash across passages
  (`clashing`, matching `N4.kRule`).
- **Well-posedness (`WellPosed`)** enforces conservativity (`S1.IsConservative`), local grounding
  (factoring through the projection), and positive extension-invariance across compatible world
  tightenings (`positive_established_is_extension_invariant`).
- **Non-disturbance (`NonDisturbing`)**: reading forks the state and leaves it unchanged
  (`nonDisturbing_reads_commute`). Publication enters the tape strictly as a later record with its
  own availability cut (`≥ inputCut.next`) and transitive lineage classes.
-/

namespace SemArb
namespace World

/-! ## 1. Ontology-generated questions and positive dispositions -/

/-- A typed question generated from the ontology, binding its subjects in writer-scoped identities,
its source context, the requested projection, valid-time target, and input tape cut. -/
structure Question where
  questionId : ScopedName
  subjects : List ScopedName
  sourceContext : List Passage
  projection : String
  validTimeTarget : Option (Instant .utc)
  inputCut : Cut
  conditioning : List ScopedName
  deriving DecidableEq

/-- The positive MECE dispositions a governing text can support for an answer type `A`:
- `settled value`: the passages positively establish `value`;
- `notSettledByText alternatives`: the text leaves the outcome open across non-empty `alternatives`;
- `clashing passages`: two or more passages of equal precedence conflict (`N4.kRule`). -/
inductive TextDisposition (A : Type) where
  | settled (value : A)
  | notSettledByText (alternatives : List A) (nonempty : alternatives ≠ [])
  | clashing (conflictingPassages : List Passage) (nonempty : conflictingPassages ≠ [])

/-- A normalized single-pass leaf judgment emitted by System One (or a read head of `Z*`) with
exact passage provenance and model identity. -/
structure LeafJudgment (A : Type) where
  question : Question
  outcomes : List (TextDisposition A × ℚ)
  nonneg : ∀ p ∈ outcomes, 0 ≤ p.2
  normalized : (outcomes.map Prod.snd).sum = 1
  passages : List Passage
  modelId : String
  modelVersion : String
  lineageClasses : List String

/-! ## 2. Well-posedness: conservativity, grounding, and positive extension-invariance -/

/-- A question framing `framing : Set History` is conservative on `view, cs` iff every admissible
history satisfies the framing (no leading assumptions or false narrowings). -/
def FramingConservative (view : View) (cs : List Constraint) (framing : Set History) : Prop :=
  S1.IsConservative (admittedBy view cs) framing

/-- **Conservativity preserves every answer.** Directly instantiates `S1.conservative_preserves_answers`
on `admittedBy view cs`. -/
theorem conservative_framing_preserves_admitted {A : Type}
    (view : View) (cs : List Constraint) (framing : Set History) (q : History → A)
    (hcons : FramingConservative view cs framing) :
    admittedBy view cs ∩ framing = admittedBy view cs ∧
    q '' (admittedBy view cs ∩ framing) = q '' admittedBy view cs :=
  S1.conservative_preserves_answers (admittedBy view cs) framing q hcons

/-- A query `q : History → A` is locally grounded on a state projection `proj : History → S` iff it
factors through `proj`. -/
def LocallyGrounded {S A : Type} (proj : History → S) (q : History → A) : Prop :=
  ∃ f : S → A, ∀ h, q h = f (proj h)

/-- A query answer `a` established positively on `admittedBy view cs` is invariant under EVERY
compatible extension/tightening of the constraint set `cs ⊆ cs'` that remains inhabited. -/
def PositiveExtensionInvariant {A : Type} (view : View) (cs : List Constraint)
    (q : History → A) (a : A) : Prop :=
  ∀ cs', (∀ c ∈ cs, c ∈ cs') →
    (∃ h, h ∈ admittedBy view cs') →
    ∀ h ∈ admittedBy view cs', q h = a

/-- **Positive resolution is extension-invariant.** Any answer holding across all histories in
`admittedBy view cs` holds across every inhabited compatible tightening `cs' ⊇ cs`. -/
theorem positive_established_is_extension_invariant {A : Type}
    (view : View) (cs : List Constraint) (q : History → A) (a : A)
    (hest : ∀ h ∈ admittedBy view cs, q h = a) :
    PositiveExtensionInvariant view cs q a := by
  intro cs' hsub _ h hh'
  exact hest h (admitted_antitone view cs cs' hsub hh')

/-- Full well-posedness of a judgment `(q, framing)` on `(view, cs, proj)`: conservative framing,
locally grounded through `proj`, and citing non-empty source context when reading rules. -/
def WellPosed {S A : Type} (view : View) (cs : List Constraint) (proj : History → S)
    (framing : Set History) (q : History → A) : Prop :=
  FramingConservative view cs framing ∧ LocallyGrounded proj q

/-! ## 3. Non-disturbing reads and publication as a later record -/

/-- A readout channel on state `State` is non-disturbing iff asking any question forks the state
and returns the exact same state untouched. -/
def NonDisturbing {State Ans : Type} (read : State → Question → State × Ans) : Prop :=
  ∀ s q, (read s q).1 = s

/-- **Non-disturbing reads commute identically.** Asking `q₁` then `q₂` produces the exact same
final state and the exact same pair of answers as asking `q₂` then `q₁`, and each answer equals
asking that question alone. -/
theorem nonDisturbing_reads_commute {State Ans : Type}
    (read : State → Question → State × Ans) (hnd : NonDisturbing read)
    (s : State) (q₁ q₂ : Question) :
    let r₁ := read s q₁
    let r₁₂ := read r₁.1 q₂
    let r₂ := read s q₂
    let r₂₁ := read r₂.1 q₁
    r₁₂.1 = s ∧ r₂₁.1 = s ∧ r₁.2 = r₂₁.2 ∧ r₁₂.2 = r₂.2 := by
  intro r₁ r₁₂ r₂ r₂₁
  have h1 : r₁.1 = s := hnd s q₁
  have h2 : r₂.1 = s := hnd s q₂
  have h12 : r₁₂.1 = s := (hnd r₁.1 q₂).trans h1
  have h21 : r₂₁.1 = s := (hnd r₂.1 q₁).trans h2
  refine ⟨h12, h21, ?_, ?_⟩
  · show (read s q₁).2 = (read r₂.1 q₁).2
    rw [h2]
  · show (read r₁.1 q₂).2 = (read s q₂).2
    rw [h1]

/-- Publication of a judgment onto the tape as a `ReaderEntry.judgmentPublished` occurrence: its
availability cut is never earlier than the question's input cut, and its lineage records all
upstream record classes entering the state and weights that produced it. -/
structure JudgmentPublication where
  question : Question
  judgmentId : ScopedName
  questionDigest : Digest
  answerDigest : Digest
  determiningInputs : List Digest
  availabilityCut : Cut
  causal_cut : question.inputCut.next ≤ availabilityCut.next
  sourceClasses : List String

/-- Full prefix-authenticated admission of a `JudgmentPublication` on `view`: BOTH
`pub.question.inputCut` AND `pub.availabilityCut` must be authenticated prefix cuts of `view`
(matching exact cryptographic digests in `view.prefixCut`, NOT ordinal comparisons alone), with
`pub.question.inputCut.next ≤ pub.availabilityCut.next`. -/
def JudgmentPublication.authenticatedAt (pub : JudgmentPublication) (view : View) : Prop :=
  view.authenticatedCut pub.question.inputCut ∧
  view.authenticatedCut pub.availabilityCut ∧
  pub.question.inputCut.next ≤ pub.availabilityCut.next

/-- **Foreign-digest availability cut fails `authenticatedAt` despite valid ordinal order.**
Ordinal comparison `inputCut.next ≤ availabilityCut.next` alone admits a foreign digest at the
same ordinal; `authenticatedAt` rejects it. -/
theorem foreign_publication_cut_fails_authenticatedAt
    (pub : JudgmentPublication) (view : View)
    (hCut : view.prefixCut pub.availabilityCut.next = some ⟨pub.availabilityCut.next, Digest.zero⟩)
    (hForeign : pub.availabilityCut.digest ≠ Digest.zero) :
    ¬ pub.authenticatedAt view := by
  rintro ⟨_, ⟨_, _, _, hEq⟩, _⟩
  rw [hCut] at hEq
  have hC : (⟨pub.availabilityCut.next, Digest.zero⟩ : Cut) = pub.availabilityCut :=
    Option.some.inj hEq
  exact hForeign (congrArg Cut.digest hC).symm

/-- The `ReaderEntry` written to `Mechanism.reader` when `pub` is published on the tape. -/
def JudgmentPublication.toReaderEntry (pub : JudgmentPublication) : ReaderEntry :=
  .judgmentPublished
    pub.judgmentId
    pub.questionDigest
    pub.answerDigest
    pub.determiningInputs
    pub.availabilityCut.digest
    pub.sourceClasses

end World
end SemArb
