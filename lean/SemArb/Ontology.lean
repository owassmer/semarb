import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# The ontology: its schema, and the proof that its cut is the best one

`docs/ONTOLOGY_SPEC.md` selects among faithful ontologies by one rule: take the finest cut in
which each part is moved by one mechanism. This module states that rule as mathematics, proves
that it selects exactly one cut, declares the schema, and proves that the schema's cut is the
selected one and that each alternative the specification turned down fails.

1. **The selection theorem** (any world, any attribution of moves to mechanisms).
   - `ownPart_onlyMovedBy`: the part a mechanism moves is left as it was by every other mechanism.
   - `ownPart_finest`: every reading of the world that only `m` can change is computed, in exactly
     one way, from `m`'s part. So `m`'s part is the finest such reading.
   - `finest_part_unique`: any reading with that property identifies exactly the same worlds.
   - `independent_of_faithful_cut`: a cut that determines the world and whose every reading has
     one writer exists only when the mechanisms' parts already determine the world.
   - `move_changes_exactly_own_part`, `ownPart_changes_of_move`: then a move changes its own
     mechanism's part and that part alone, so each part is needed.
   - `merged_parts_have_two_writers`: merging the parts of two active mechanisms gives a reading
     with two writers. `two_writers_of_one_fact_not_independent`: one fact with two writers admits
     zero such cuts.
2. **The schema**: the primitive types, the relations among them, the defined types, the derived
   role names, and what happens.
3. **The tape theorem** (`tape_cut_is_best`): for a world held as a tape of occurrences, the log of
   each kind is moved by that kind alone, the logs together determine the world, and each log is
   the finest reading its kind alone moves.
4. **The decisions**: for each alternative the specification turned down, the query it answers
   wrongly or the state it carries that is zero worlds.

What these theorems take as given is the attribution itself: which party makes each kind of
occurrence happen. That is established by sources (rulebooks, clearing rules, filings), and the
hypothesis register of the specification holds it.
-/

namespace SemArb
namespace Ontology

/-! ## 1. The selection theorem -/

section Selection

variable {W U M : Type*}

/-- `w'` is reached from `w` by one move of a mechanism other than `m`. -/
def MovedByOther (step : W → U → W) (mech : U → M) (m : M) (w w' : W) : Prop :=
  ∃ u, mech u ≠ m ∧ step w u = w'

/-- The part of the world that mechanism `m` alone moves: the world, with everything the other
mechanisms can change forgotten. -/
def OwnPart (step : W → U → W) (mech : U → M) (m : M) : Type _ :=
  Quot (MovedByOther step mech m)

/-- A world's value in the part `m` alone moves. -/
def ownPart (step : W → U → W) (mech : U → M) (m : M) (w : W) : OwnPart step mech m :=
  Quot.mk (MovedByOther step mech m) w

/-- A reading `f` of the world has `m` as its only writer: every other mechanism leaves it as
it was. -/
def OnlyMovedBy (step : W → U → W) (mech : U → M) (m : M) {X : Type*} (f : W → X) : Prop :=
  ∀ (w : W) (u : U), mech u ≠ m → f (step w u) = f w

/-- **Locality.** The part `m` moves is left as it was by every other mechanism. -/
theorem ownPart_onlyMovedBy (step : W → U → W) (mech : U → M) (m : M) :
    OnlyMovedBy step mech m (ownPart step mech m) := by
  intro w u h
  have hr : MovedByOther step mech m w (step w u) := ⟨u, h, rfl⟩
  exact (Quot.sound hr).symm

/-- **Finest.** Every reading that only `m` can change is computed from `m`'s part, in exactly
one way. -/
theorem ownPart_finest (step : W → U → W) (mech : U → M) (m : M) {X : Type*} (f : W → X)
    (hf : OnlyMovedBy step mech m f) :
    ∃! g : OwnPart step mech m → X, ∀ w, g (ownPart step mech m w) = f w := by
  have hwell : ∀ a b : W, MovedByOther step mech m a b → f a = f b := by
    rintro a b ⟨u, hu, rfl⟩
    exact (hf a u hu).symm
  refine ⟨Quot.lift f hwell, fun w => rfl, ?_⟩
  intro g hg
  funext q
  obtain ⟨w, rfl⟩ := Quot.exists_rep q
  exact hg w

/-- **Unique.** A reading that only `m` can change, and from which `m`'s part can be computed,
identifies exactly the worlds `m`'s part identifies. The finest part is one thing, whatever it
is called. -/
theorem finest_part_unique (step : W → U → W) (mech : U → M) (m : M) {P : Type*} (p : W → P)
    (hp : OnlyMovedBy step mech m p)
    (hfine : ∃ g : P → OwnPart step mech m, ∀ w, g (p w) = ownPart step mech m w) :
    ∀ w w', p w = p w' ↔ ownPart step mech m w = ownPart step mech m w' := by
  obtain ⟨g, hg⟩ := hfine
  obtain ⟨k, hk, -⟩ := ownPart_finest step mech m p hp
  intro w w'
  constructor
  · intro h
    exact (hg w).symm.trans ((congrArg g h).trans (hg w'))
  · intro h
    exact (hk w).symm.trans ((congrArg k h).trans (hk w'))

/-- The mechanisms are independent when the parts they move, taken together, determine the
world. -/
def Independent (step : W → U → W) (mech : U → M) : Prop :=
  ∀ w w' : W, (∀ m, ownPart step mech m w = ownPart step mech m w') → w = w'

/-- **Existence.** A cut that determines the world, each of whose readings has one writer,
exists only when the mechanisms are independent. With `ownPart_finest`, every such cut is then
computed from the mechanisms' own parts. -/
theorem independent_of_faithful_cut (step : W → U → W) (mech : U → M)
    {ι : Type*} {X : ι → Type*} (c : ∀ i, W → X i)
    (hsingle : ∀ i, ∃ m, OnlyMovedBy step mech m (c i))
    (hfaithful : ∀ w w', (∀ i, c i w = c i w') → w = w') :
    Independent step mech := by
  intro w w' h
  apply hfaithful
  intro i
  obtain ⟨m, hm⟩ := hsingle i
  obtain ⟨g, hg, -⟩ := ownPart_finest step mech m (c i) hm
  exact (hg w).symm.trans ((congrArg g (h m)).trans (hg w'))

/-- **Each part is needed.** With independent mechanisms, a move that changes the world changes
its own mechanism's part. -/
theorem ownPart_changes_of_move (step : W → U → W) (mech : U → M)
    (hind : Independent step mech) (w : W) (u : U) (hmove : step w u ≠ w) :
    ownPart step mech (mech u) (step w u) ≠ ownPart step mech (mech u) w := by
  intro heq
  apply hmove
  apply hind
  intro m
  by_cases hm : mech u = m
  · rw [← hm]
    exact heq
  · exact ownPart_onlyMovedBy step mech m w u hm

/-- **One move, one part.** With independent mechanisms, a move that changes the world changes
the part of its own mechanism and that part alone. -/
theorem move_changes_exactly_own_part (step : W → U → W) (mech : U → M)
    (hind : Independent step mech) (w : W) (u : U) (hmove : step w u ≠ w) (m : M) :
    ownPart step mech m (step w u) ≠ ownPart step mech m w ↔ m = mech u := by
  constructor
  · intro hne
    by_contra hm
    exact hne (ownPart_onlyMovedBy step mech m w u (fun h => hm h.symm))
  · intro hm
    rw [hm]
    exact ownPart_changes_of_move step mech hind w u hmove

/-- A reading that two different mechanisms each change has zero single writers. -/
theorem no_single_writer_of_two_writers (step : W → U → W) (mech : U → M) {X : Type*}
    (f : W → X) (w₁ : W) (u₁ : U) (w₂ : W) (u₂ : U)
    (h₁ : f (step w₁ u₁) ≠ f w₁) (h₂ : f (step w₂ u₂) ≠ f w₂) (hdiff : mech u₁ ≠ mech u₂) :
    ¬ ∃ m, OnlyMovedBy step mech m f := by
  rintro ⟨m, hm⟩
  by_cases h : mech u₁ = m
  · exact h₂ (hm w₂ u₂ (fun h' => hdiff (h.trans h'.symm)))
  · exact h₁ (hm w₁ u₁ h)

/-- **A coarser cut is worse.** Merging the parts of two active mechanisms gives a reading with
two writers. -/
theorem merged_parts_have_two_writers (step : W → U → W) (mech : U → M)
    (hind : Independent step mech)
    (w₁ : W) (u₁ : U) (hmove₁ : step w₁ u₁ ≠ w₁)
    (w₂ : W) (u₂ : U) (hmove₂ : step w₂ u₂ ≠ w₂) (hne : mech u₁ ≠ mech u₂) :
    ¬ ∃ m, OnlyMovedBy step mech m
        (fun w => (ownPart step mech (mech u₁) w, ownPart step mech (mech u₂) w)) := by
  refine no_single_writer_of_two_writers step mech _ w₁ u₁ w₂ u₂ ?_ ?_ hne
  · intro h
    exact ownPart_changes_of_move step mech hind w₁ u₁ hmove₁ (congrArg Prod.fst h)
  · intro h
    exact ownPart_changes_of_move step mech hind w₂ u₂ hmove₂ (congrArg Prod.snd h)

/-- **One fact, two writers.** A world of one bit that two mechanisms can each flip has zero
cuts that determine the world with one writer per reading. A value that an agency reports and
an exchange determines, held as one "observable", is this world. So is an order held as one
record that the desk and the venue both write. -/
theorem two_writers_of_one_fact_not_independent :
    ¬ Independent (fun (w : Bool) (_ : Bool) => !w) (id : Bool → Bool) := by
  intro hind
  have h : (true : Bool) = false := by
    apply hind
    intro m
    have hr : MovedByOther (fun (w : Bool) (_ : Bool) => !w) (id : Bool → Bool) m true false :=
      ⟨!m, by cases m <;> decide, rfl⟩
    exact Quot.sound hr
  exact absurd h (by decide)

end Selection

/-! ## 2. The schema -/

/-- The four pairs of legal relation a term can create (Hohfeld). -/
inductive LegalRelation where
  /-- Right and duty: a payment, a rule of conduct. -/
  | duty
  /-- Permission: eligibility to act. -/
  | permission
  /-- Power and subjection: to determine, amend, halt, bust, liquidate, admit an action. -/
  | power
  /-- Immunity: finality of settlement, segregation of customer funds. -/
  | immunity
  deriving DecidableEq, Repr

/-- The three kinds of change. -/
inductive Change where
  | worldChanged
  | ruleChanged
  | deskLearned
  deriving DecidableEq, Repr

/-- What happens. -/
inductive Occurrence where
  /-- A publisher states a value of a quantity. -/
  | report
  /-- A party exercises a power: fixes the value a claim pays on, halts, amends, busts,
  liquidates. -/
  | determination
  /-- A match under a protocol. -/
  | trade
  /-- A keeper changes a balance or an encumbrance. -/
  | posting
  /-- An order, transfer, interest, or listing changes lifecycle state. -/
  | transition
  /-- The desk acts. -/
  | action
  /-- A source version is issued, takes effect, or is withdrawn. -/
  | sourceVersion
  /-- An agreement begins or ends. -/
  | agreementChange
  /-- A record reaches the desk. -/
  | arrival
  /-- A read completes, a proof or a counterexample returns, a tie-out closes. -/
  | derivation
  deriving DecidableEq, Repr

/-- Each occurrence is one kind of change. -/
def Occurrence.change : Occurrence → Change
  | .report => .worldChanged
  | .determination => .worldChanged
  | .trade => .worldChanged
  | .posting => .worldChanged
  | .transition => .worldChanged
  | .action => .worldChanged
  | .sourceVersion => .ruleChanged
  | .agreementChange => .ruleChanged
  | .arrival => .deskLearned
  | .derivation => .deskLearned

/-- The primitive types of a world and the relations among them. A world at an instant is a
term of this structure. -/
structure Schema where
  /-- A legal person or a mechanism. -/
  Party : Type
  /-- A document, record series, or program with one issuer. -/
  Source : Type
  /-- The exact bytes of a source at one publication. -/
  Version : Type
  /-- An addressable span of a version. -/
  Passage : Type
  /-- A legal relationship among parties, each in a role it names. -/
  Agreement : Type
  /-- A role an agreement names. -/
  Role : Type
  /-- One legal relation an agreement creates between two of its roles. -/
  Term : Type
  /-- Something that is the case in the world and takes a value on a clock. -/
  Quantity : Type
  /-- What a balance is an amount of. -/
  Asset : Type
  /-- The party is a mechanism: a procedure whose behavior a source fixes. -/
  isMechanism : Party → Prop
  versionOf : Version → Source
  issuer : Source → Party
  passageOf : Passage → Version
  constitutedBy : Agreement → Version
  /-- The party that fills a role of an agreement. -/
  fills : Agreement → Role → Option Party
  termOf : Term → Agreement
  statedAt : Term → Passage
  relation : Term → LegalRelation
  /-- The role a term binds. -/
  bound : Term → Role
  /-- The role a term is owed to or exercised by. -/
  holder : Term → Role
  /-- The issuer or obligor of an asset. -/
  backing : Asset → Party
  /-- The term is a duty to record and pay another's balances. -/
  recordsBalances : Term → Prop
  /-- The term is a duty to pay the flows of a claim. -/
  paysFlows : Term → Prop
  /-- Opposite holdings of the agreement offset. -/
  transferable : Agreement → Prop
  /-- The term is a permission to trade an instrument under a rulebook. -/
  admitsToTrading : Term → Prop
  /-- The term is a power to accept or refuse an action on a stated rule. -/
  admission : Term → Prop
  /-- The term is a duty to keep what the standing balances require. -/
  maintenance : Term → Prop
  /-- The term is a duty to move an asset between two accounts. -/
  movesAsset : Term → Prop

namespace Schema

variable (S : Schema)

/-- The party a term binds. -/
def boundParty (t : S.Term) : Option S.Party := S.fills (S.termOf t) (S.bound t)

/-- The party a term is owed to or exercised by. -/
def holdingParty (t : S.Term) : Option S.Party := S.fills (S.termOf t) (S.holder t)

/-- An account: an agreement with a duty to record and pay another's balances. -/
def IsAccount (a : S.Agreement) : Prop := ∃ t, S.termOf t = a ∧ S.recordsBalances t

/-- An instrument: a transferable agreement with a duty to pay the flows of a claim. -/
def IsInstrument (a : S.Agreement) : Prop :=
  S.transferable a ∧ ∃ t, S.termOf t = a ∧ S.paysFlows t

/-- A listing: an agreement that admits an instrument to trading under a rulebook. -/
def IsListing (a : S.Agreement) : Prop := ∃ t, S.termOf t = a ∧ S.admitsToTrading t

/-- A rail: an agreement with a duty to move an asset between two accounts. -/
def IsRail (a : S.Agreement) : Prop := ∃ t, S.termOf t = a ∧ S.movesAsset t

/-- A pool rule of an account: its admission rule or its maintenance rule. -/
def IsPoolRule (t : S.Term) : Prop := S.admission t ∨ S.maintenance t

/-- The operator of a venue is the issuer of its rulebook. A derived name. -/
def operator (rulebook : S.Source) : S.Party := S.issuer rulebook

/-- `p` is the central counterparty or issuer of instrument `a`: it is bound to pay its flows. -/
def Owes (p : S.Party) (a : S.Agreement) : Prop :=
  ∃ t, S.termOf t = a ∧ S.paysFlows t ∧ S.boundParty t = some p

/-- `p` is the keeper of account `a`: it is bound to record and pay its balances. -/
def Keeps (p : S.Party) (a : S.Agreement) : Prop :=
  ∃ t, S.termOf t = a ∧ S.recordsBalances t ∧ S.boundParty t = some p

/-- `p` is the holder of account `a`: its balances are owed to `p`. -/
def Holds (p : S.Party) (a : S.Agreement) : Prop :=
  ∃ t, S.termOf t = a ∧ S.recordsBalances t ∧ S.holdingParty t = some p

/-- A derived name is stored in one place: the operator is the issuer, by definition. -/
theorem operator_is_issuer (rulebook : S.Source) : S.operator rulebook = S.issuer rulebook := rfl

end Schema

/-- A world of one party, one rulebook, and one instrument. -/
def oneParty : Schema where
  Party := Unit
  Source := Unit
  Version := Unit
  Passage := Unit
  Agreement := Unit
  Role := Unit
  Term := Unit
  Quantity := Unit
  Asset := Unit
  isMechanism := fun _ => False
  versionOf := fun _ => ()
  issuer := fun _ => ()
  passageOf := fun _ => ()
  constitutedBy := fun _ => ()
  fills := fun _ _ => some ()
  termOf := fun _ => ()
  statedAt := fun _ => ()
  relation := fun _ => LegalRelation.duty
  bound := fun _ => ()
  holder := fun _ => ()
  backing := fun _ => ()
  recordsBalances := fun _ => True
  paysFlows := fun _ => True
  transferable := fun _ => True
  admitsToTrading := fun _ => True
  admission := fun _ => True
  maintenance := fun _ => True
  movesAsset := fun _ => True

/-- **Roles are relations.** The schema holds a world in which one party issues a venue's
rulebook and owes its instruments, as one legal person does where it is both the contract market
and the clearing organization. -/
theorem one_party_can_hold_two_terms :
    ∃ (S : Schema) (p : S.Party) (rulebook : S.Source) (a : S.Agreement),
      S.operator rulebook = p ∧ S.Owes p a :=
  ⟨oneParty, (), (), (), rfl, (), rfl, trivial, rfl⟩

/-! ## 3. The tape theorem -/

section Tape

variable {K : Type*} [DecidableEq K] {E : K → Type*}

/-- The tape: for each kind of occurrence, what has happened, newest first. -/
abbrev Tape (E : K → Type*) := ∀ k, List (E k)

/-- One occurrence happens: it joins the log of its kind. -/
def happen (t : Tape E) (o : Σ k, E k) : Tape E :=
  Function.update t o.1 (o.2 :: t o.1)

/-- The log of a kind is moved by occurrences of that kind alone. -/
theorem log_has_one_writer (k : K) :
    OnlyMovedBy (happen (E := E)) Sigma.fst k (fun t : Tape E => t k) := by
  intro t o ho
  show Function.update t o.1 (o.2 :: t o.1) k = t k
  exact Function.update_noteq (fun h => ho h.symm) _ _

/-- The kinds of occurrence are independent: the logs together determine the tape. -/
theorem tape_kinds_independent : Independent (happen (E := E)) Sigma.fst :=
  independent_of_faithful_cut (happen (E := E)) Sigma.fst (fun (k : K) (t : Tape E) => t k)
    (fun k => ⟨k, log_has_one_writer k⟩) (fun _ _ h => funext h)

/-- Occurrences of another kind `j` take a tape with an empty `j` log to any `j` log. -/
theorem joined_to_empty_log (k j : K) (hj : j ≠ k) (t : Tape E) (l : List (E j)) :
    ownPart (happen (E := E)) Sigma.fst k (Function.update t j []) =
      ownPart (happen (E := E)) Sigma.fst k (Function.update t j l) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have hstep : happen (Function.update t j l) ⟨j, e⟩ = Function.update t j (e :: l) := by
      simp [happen]
    have hmove : MovedByOther (happen (E := E)) Sigma.fst k
        (Function.update t j l) (Function.update t j (e :: l)) := ⟨⟨j, e⟩, hj, hstep⟩
    exact ih.trans (Quot.sound hmove)

/-- Replacing the log of another kind leaves the part `k` moves as it was. -/
theorem joined_update (k j : K) (hj : j ≠ k) (t : Tape E) (l : List (E j)) :
    ownPart (happen (E := E)) Sigma.fst k t =
      ownPart (happen (E := E)) Sigma.fst k (Function.update t j l) := by
  have h1 := joined_to_empty_log k j hj t (t j)
  have h2 := joined_to_empty_log k j hj t l
  rw [Function.update_eq_self] at h1
  exact h1.symm.trans h2

/-- The tape that agrees with `t'` on the kinds in `T` and with `t` elsewhere. -/
def blend (t t' : Tape E) (T : Finset K) : Tape E := fun j => if j ∈ T then t' j else t j

theorem blend_empty (t t' : Tape E) : blend t t' ∅ = t := by
  funext j
  simp [blend]

theorem blend_univ [Fintype K] (t t' : Tape E) : blend t t' Finset.univ = t' := by
  funext j
  simp [blend]

theorem blend_insert (t t' : Tape E) (a : K) (s : Finset K) :
    blend t t' (insert a s) = Function.update (blend t t' s) a (t' a) := by
  funext j
  by_cases hj : j = a
  · subst hj
    simp [blend]
  · simp [blend, hj, Function.update_noteq hj]

/-- Two tapes with equal `k` logs are joined, kind by kind, by occurrences of other kinds. -/
theorem joined_blend (k : K) (t t' : Tape E) (hk : t k = t' k) (T : Finset K) :
    ownPart (happen (E := E)) Sigma.fst k t =
      ownPart (happen (E := E)) Sigma.fst k (blend t t' T) := by
  refine Finset.induction_on T ?_ ?_
  · rw [blend_empty]
  · intro a s ha ih
    rw [blend_insert]
    by_cases hak : a = k
    · have h1 : blend t t' s a = t a := by simp [blend, ha]
      have hval : blend t t' s a = t' a := by
        rw [h1, hak]
        exact hk
      have hsame : Function.update (blend t t' s) a (t' a) = blend t t' s := by
        rw [← hval]
        exact Function.update_eq_self a _
      rw [hsame]
      exact ih
    · exact ih.trans (joined_update k a hak (blend t t' s) (t' a))

/-- **The log is the finest part.** Two tapes agree on the log of kind `k` exactly when they
agree on the finest reading that kind `k` alone moves. -/
theorem log_is_the_finest_part [Fintype K] (k : K) (t t' : Tape E) :
    t k = t' k ↔
      ownPart (happen (E := E)) Sigma.fst k t = ownPart (happen (E := E)) Sigma.fst k t' := by
  constructor
  · intro h
    have hb := joined_blend k t t' h Finset.univ
    rw [blend_univ] at hb
    exact hb
  · intro h
    obtain ⟨g, hg, -⟩ :=
      ownPart_finest (happen (E := E)) Sigma.fst k (fun s : Tape E => s k) (log_has_one_writer k)
    exact (hg t).symm.trans ((congrArg g h).trans (hg t'))

/-- **The specification's cut is the best cut.** For a world held as a tape of occurrences:
each log is moved by its own kind alone; the logs together determine the world; and every
reading that kind `k` alone moves is computed from the log of kind `k`. -/
theorem tape_cut_is_best [Fintype K] (k : K) :
    OnlyMovedBy (happen (E := E)) Sigma.fst k (fun t : Tape E => t k) ∧
    (∀ t t' : Tape E, (∀ j, t j = t' j) → t = t') ∧
    (∀ {X : Type*} (f : Tape E → X), OnlyMovedBy (happen (E := E)) Sigma.fst k f →
      ∃ h : List (E k) → X, ∀ t, h (t k) = f t) := by
  refine ⟨log_has_one_writer k, fun _ _ h => funext h, ?_⟩
  intro X f hf
  obtain ⟨g, hg, -⟩ := ownPart_finest (happen (E := E)) Sigma.fst k f hf
  refine ⟨fun l => f (Function.update (fun _ => []) k l), fun t => ?_⟩
  have hsame : (Function.update (fun _ => []) k (t k) : Tape E) k = t k := by simp
  have hpart := (log_is_the_finest_part k (Function.update (fun _ => []) k (t k)) t).mp hsame
  exact (hg (Function.update (fun _ => []) k (t k))).symm.trans ((congrArg g hpart).trans (hg t))

end Tape

/-- What makes an occurrence happen in a world of the schema: the exercise of one term, or the
world moving one quantity. Every occurrence has exactly one, so the attribution of occurrences
to mechanisms is a relation of the world and is the same from every vantage. -/
abbrev Schema.Mechanism (S : Schema) := S.Term ⊕ S.Quantity

/-- **The schema's cut is the best cut.** Hold a world of the schema as a tape with one log per
term exercised and per quantity moved. Then each log is moved by its own mechanism alone, the
logs together determine the world, and every reading that one mechanism alone moves is computed
from that mechanism's log. By `finest_part_unique`, any other cut with these properties carries
the same parts. -/
theorem schema_cut_is_best (S : Schema) [DecidableEq S.Mechanism] [Fintype S.Mechanism]
    {E : S.Mechanism → Type*} (m : S.Mechanism) :
    OnlyMovedBy (happen (E := E)) Sigma.fst m (fun t : Tape E => t m) ∧
    (∀ t t' : Tape E, (∀ j, t j = t' j) → t = t') ∧
    (∀ {X : Type*} (f : Tape E → X), OnlyMovedBy (happen (E := E)) Sigma.fst m f →
      ∃ h : List (E m) → X, ∀ t, h (t m) = f t) :=
  tape_cut_is_best m

/-! ## 4. The decisions -/

section Decisions

/-- Of three worlds, two share a code when there are two codes. -/
theorem two_codes_merge_two_worlds (e : Bool × Bool → Bool) :
    ∃ w w' : Bool × Bool, w ≠ w' ∧ e w = e w' := by
  cases h1 : e (false, false) <;> cases h2 : e (false, true) <;> cases h3 : e (true, false)
  all_goals
    first
    | exact ⟨(false, false), (false, true), by decide, h1.trans h2.symm⟩
    | exact ⟨(false, false), (true, false), by decide, h1.trans h3.symm⟩
    | exact ⟨(false, true), (true, false), by decide, h2.trans h3.symm⟩

/-- Two facts that vary independently need two values: one value answers at most one of them
in every world. -/
theorem one_value_cannot_carry_two_facts :
    ¬ ∃ (e : Bool × Bool → Bool) (g h : Bool → Bool),
      ∀ w, g (e w) = w.1 ∧ h (e w) = w.2 := by
  rintro ⟨e, g, h, hfaith⟩
  obtain ⟨w, w', hne, heq⟩ := two_codes_merge_two_worlds e
  apply hne
  have h1 := (hfaith w).1
  have h2 := (hfaith w).2
  have h1' := (hfaith w').1
  have h2' := (hfaith w').2
  rw [heq] at h1 h2
  exact Prod.ext (h1.symm.trans h1') (h2.symm.trans h2')

/-- What one party does on one market. -/
structure PartyTerms where
  issuesRulebook : Bool
  owesInstruments : Bool

/-- **One kind per party is unfaithful.** File each party under one of two kinds, exchange or
clearing house, and some world is answered wrongly: either who issues the rulebook or who owes
the instruments. -/
theorem one_kind_per_party_unfaithful :
    ¬ ∃ (kind : PartyTerms → Bool) (issues owes : Bool → Bool),
      ∀ p, issues (kind p) = p.issuesRulebook ∧ owes (kind p) = p.owesInstruments := by
  rintro ⟨kind, issues, owes, h⟩
  exact one_value_cannot_carry_two_facts
    ⟨fun w => kind ⟨w.1, w.2⟩, issues, owes, fun w => h ⟨w.1, w.2⟩⟩

/-- What an agency printed, and what the exchange fixed for payment. -/
structure Settlement where
  report : Bool
  determination : Bool

/-- **One observable is unfaithful.** Hold a report and a determination as one value, and some
world is answered wrongly: either what the agency printed, which the terms' review clause reads,
or what the claim pays on. -/
theorem one_observable_unfaithful :
    ¬ ∃ (observable : Settlement → Bool) (printed pays : Bool → Bool),
      ∀ s, printed (observable s) = s.report ∧ pays (observable s) = s.determination := by
  rintro ⟨observable, printed, pays, h⟩
  exact one_value_cannot_carry_two_facts
    ⟨fun w => observable ⟨w.1, w.2⟩, printed, pays, fun w => h ⟨w.1, w.2⟩⟩

/-- **A closed enumeration merges the next instance.** A schema that carries the first `n`
roles (or venues, or kinds) and those alone gives one state to two worlds that differ in the
next one. -/
theorem closed_enumeration_merges_the_next_instance (n : ℕ) :
    ¬ Function.Injective (fun (w : ℕ → Bool) (i : Fin n) => w i) := by
  intro hinj
  have h : (fun _ : ℕ => false) = (fun k : ℕ => decide (k = n)) := by
    apply hinj
    funext i
    have hi : (i : ℕ) ≠ n := Nat.ne_of_lt i.isLt
    simp [hi]
  have hn := congrFun h n
  simp at hn

/-- **A stored role has states that are zero worlds.** Store a venue's operator beside its
rulebook's issuer, and the pair (one party operates, another issues) is a state of the schema
that encodes zero worlds. -/
theorem stored_operator_has_states_that_are_no_world :
    ¬ Function.Surjective (fun issuer : Bool => (issuer, issuer)) := by
  intro hsurj
  obtain ⟨p, hp⟩ := hsurj (true, false)
  cases p <;> simp at hp

/-- **Positions are keyed by instrument.** Two instruments at two central counterparties can
carry one claim, and each side is then collateralized on its own. A schema that keys positions
by claim sees a long of one and a short of the other as a flat book, and so states the
collateral wrongly. -/
theorem claim_keyed_positions_cannot_state_collateral :
    ¬ ∃ required : ℤ → ℤ, ∀ a b : ℤ, required (a + b) = |a| + |b| := by
  rintro ⟨required, h⟩
  have h1 : required 0 = 2 := by simpa using h 1 (-1)
  have h2 : required 0 = 0 := by simpa using h 0 0
  rw [h2] at h1
  exact absurd h1 (by norm_num)

/-- **Discretion is a fact about the determiner.** A mechanism fixes the determination as a
function of the report. A legal person with a power of review can fix either value. A schema
without the distinction states the admitted determinations wrongly for one of them. -/
theorem discretion_is_not_a_function_of_the_report :
    ¬ ∃ admitted : Bool → Bool → Prop,
      ∀ (isMechanism report determination : Bool),
        admitted report determination ↔ (isMechanism = true → determination = report) := by
  rintro ⟨admitted, h⟩
  have h1 := h true true false
  have h2 := h false true false
  have h3 : (true = true → false = true) ↔ (false = true → false = true) := h1.symm.trans h2
  simp at h3

/-- The keeper's check before a fill: the order's standalone need against cash, with zero
credit for the relief the fill brings. -/
def prefillAdmits (cash need : ℚ) : Prop := need ≤ cash

/-- One number per pool: an action is fundable when the requirement after it fits the cash. -/
def scalarAdmits (cash requirementAfter : ℚ) : Prop := requirementAfter ≤ cash

/-- **One free-balance number admits what the keeper rejects.** Buy 100 of the lower strike at
45 cents and sell 100 of the higher at 50 cents with 10 dollars. After both fill, the requirement
is zero, so the one-number rule admits it. Before the fill the order needs 95 dollars, and the
keeper refuses it. -/
theorem scalar_rule_admits_what_the_keeper_rejects :
    scalarAdmits 10 0 ∧ ¬ prefillAdmits 10 (100 * ((45 : ℚ) / 100 + (1 - 50 / 100))) := by
  constructor
  · show (0 : ℚ) ≤ 10
    norm_num
  · show ¬ ((100 : ℚ) * (45 / 100 + (1 - 50 / 100)) ≤ 10)
    norm_num

/-- **Admission is a rule on the action.** Zero rules stated on the cash and the state after the
fill agree with the keeper's check on every order: two orders reach one state, and the keeper
admits one of them. -/
theorem no_rule_on_the_state_after_reproduces_admission :
    ¬ ∃ fundable : ℚ → ℚ → Prop,
      ∀ cash need requirementAfter : ℚ,
        fundable cash requirementAfter ↔ prefillAdmits cash need := by
  rintro ⟨fundable, h⟩
  have h1 := h 10 95 0
  have h2 := h 10 5 0
  have h3 : prefillAdmits 10 95 ↔ prefillAdmits 10 5 := h1.symm.trans h2
  unfold prefillAdmits at h3
  norm_num at h3

/-- **The admitted worlds are a part of their own.** Two worlds: one pays 1, the other loses 10.
The law gives the losing world zero weight. Whether evidence admits the losing world sets the
certified floor, and zero functions of the law state it. A law treated as a constraint
fabricates a floor. -/
theorem admitted_worlds_are_not_a_function_of_the_law :
    ¬ ∃ floor : (Bool → ℚ) → ℚ,
      ∀ (admitsLoss : Bool) (law : Bool → ℚ), law true = 0 →
        floor law = if admitsLoss then -10 else 1 := by
  rintro ⟨floor, h⟩
  have h1 := h true (fun b => if b then 0 else 1) (by simp)
  have h2 := h false (fun b => if b then 0 else 1) (by simp)
  rw [h1] at h2
  norm_num at h2

/-- **The law is a part of its own.** One set of admitted worlds, two laws, expected payoffs of
1 and of minus 10. Zero functions of the admitted worlds state the expected payoff, so a
constraint cannot stand in for a law. -/
theorem law_is_not_a_function_of_the_admitted_worlds :
    ¬ ∃ value : (Bool → Prop) → ℚ,
      ∀ (admitted : Bool → Prop) (law : Bool → ℚ),
        (∀ b, 0 < law b → admitted b) →
        value admitted = law false * 1 + law true * (-10) := by
  rintro ⟨value, h⟩
  have h1 := h (fun _ => True) (fun b => if b then 0 else 1) (fun _ _ => trivial)
  have h2 := h (fun _ => True) (fun b => if b then 1 else 0) (fun _ _ => trivial)
  rw [h1] at h2
  norm_num at h2

end Decisions

end Ontology
end SemArb
