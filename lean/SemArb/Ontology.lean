import SemArb.OntologySelection
import Mathlib.Data.Rat.Floor

/-!
# The ontology

`docs/ONTOLOGY_SPEC.md` specifies the world the desk's theorems are applied to. This module is
its source: every other layer is checked against what is declared here.

A world is what sources state and what has happened. What is stated is a value of each relation
at each name that has one. What has happened is a history: one log for each mechanism, each
entry under the name its writer gave it. Everything else is a function of the two.

1. **Amounts.** Expressions over typed inputs, with one domain: an expression has a value or it
   has none. Rounding to a quantum.
2. **Names and what is stated.** The kinds of thing, the relations among them as data
   (`Relation.dom`, `Relation.cod`), and a fact as a relation, its subject, and its value. A
   term is one of Hohfeld's relations over a conduct, and a conduct that pays is typed by its
   cause: its amount reads what that cause gives.
3. **What happens.** The mechanisms, the type of what each one writes, and the history as a tape
   keyed by mechanism.
4. **What the desk holds.** Strata, force, bounds, beliefs, propositions, constraints, laws,
   certificates, records.
5. **Readings.** Instants on clocks, what a mechanism has written by an instant, the standing of
   an agreement, the terms in force, who fills a role, balances, the state of an interest.
6. **The cash law.** The postings an account's terms provide on every cause in the history
   (`World.dues`), and the tie-out as a statement about a history (`World.KeeperConforms`,
   `balance_of_conforming`).
7. **What may happen next.** Whether the desk may do an act now (`World.admits`), what each other
   mechanism may write (`World.Lawful`), a policy as a function of the desk's own side of the
   history, and funding along every lawful continuation (`Funded`).
8. **What a statement means.** The worlds a constraint admits and the laws a belief contains.
-/

namespace SemArb
namespace Ontology

/-! ## 1. Amounts -/

/-- How an amount is rounded to a multiple of a quantum. -/
inductive Rounding where
  /-- To the multiple at or below. -/
  | down
  /-- To the multiple at or above. -/
  | up
  /-- To the nearest multiple, a half going up. -/
  | halfUp
  /-- To the nearest multiple, a half going to the even multiple. -/
  | halfEven
  deriving DecidableEq, Repr

/-- The whole number of quanta that `x` quanta round to. -/
def Rounding.steps (mode : Rounding) (x : ℚ) : ℤ :=
  match mode with
  | .down => ⌊x⌋
  | .up => ⌈x⌉
  | .halfUp => ⌊x + 1 / 2⌋
  | .halfEven =>
    if x - ((⌊x⌋ : ℤ) : ℚ) < 1 / 2 then ⌊x⌋
    else if 1 / 2 < x - ((⌊x⌋ : ℤ) : ℚ) then ⌊x⌋ + 1
    else if ⌊x⌋ % 2 = 0 then ⌊x⌋
    else ⌊x⌋ + 1

/-- Round `x` to a multiple of a positive `quantum`. -/
def Rounding.apply (mode : Rounding) (quantum x : ℚ) : Option ℚ :=
  if 0 < quantum then some (quantum * ((mode.steps (x / quantum) : ℤ) : ℚ)) else none

/-- Rounding up charges at least the amount. -/
theorem Rounding.up_covers (quantum x y : ℚ) (h : Rounding.up.apply quantum x = some y) :
    x ≤ y := by
  unfold Rounding.apply at h
  by_cases hq : 0 < quantum
  · rw [if_pos hq] at h
    have hy : quantum * ((⌈x / quantum⌉ : ℤ) : ℚ) = y := Option.some.inj h
    rw [← hy]
    have h2 := (div_le_iff₀ hq).mp (Int.le_ceil (x / quantum))
    calc x ≤ ((⌈x / quantum⌉ : ℤ) : ℚ) * quantum := h2
      _ = quantum * ((⌈x / quantum⌉ : ℤ) : ℚ) := mul_comm _ _
  · rw [if_neg hq] at h
    cases h

/-- Rounding down pays at most the amount. -/
theorem Rounding.down_within (quantum x y : ℚ) (h : Rounding.down.apply quantum x = some y) :
    y ≤ x := by
  unfold Rounding.apply at h
  by_cases hq : 0 < quantum
  · rw [if_pos hq] at h
    have hy : quantum * ((⌊x / quantum⌋ : ℤ) : ℚ) = y := Option.some.inj h
    rw [← hy]
    have h2 := (le_div_iff₀ hq).mp (Int.floor_le (x / quantum))
    calc quantum * ((⌊x / quantum⌋ : ℤ) : ℚ) = ((⌊x / quantum⌋ : ℤ) : ℚ) * quantum := mul_comm _ _
      _ ≤ x := h2
  · rw [if_neg hq] at h
    cases h

/-- An amount expression over inputs of type `ι`. -/
inductive Expr (ι : Type) where
  | const (value : ℚ)
  | input (name : ι)
  | add (a b : Expr ι)
  | mul (a b : Expr ι)
  | neg (a : Expr ι)
  | div (a b : Expr ι)
  | least (a b : Expr ι)
  | greatest (a b : Expr ι)
  /-- `whenLe` if `a` is at most `b`, and `otherwise` if it is greater. -/
  | ifLe (a b whenLe otherwise : Expr ι)
  | round (mode : Rounding) (quantum : ℚ) (a : Expr ι)

/-- The amount an expression takes. It has a value when every input it reads has one, every
divisor differs from zero, and every quantum is positive. -/
def Expr.eval {ι : Type} (env : ι → Option ℚ) : Expr ι → Option ℚ
  | .const value => some value
  | .input name => env name
  | .add a b => do
    let x ← a.eval env
    let y ← b.eval env
    pure (x + y)
  | .mul a b => do
    let x ← a.eval env
    let y ← b.eval env
    pure (x * y)
  | .neg a => do
    let x ← a.eval env
    pure (-x)
  | .div a b => do
    let x ← a.eval env
    let y ← b.eval env
    if y = 0 then none else pure (x / y)
  | .least a b => do
    let x ← a.eval env
    let y ← b.eval env
    pure (min x y)
  | .greatest a b => do
    let x ← a.eval env
    let y ← b.eval env
    pure (max x y)
  | .ifLe a b whenLe otherwise => do
    let x ← a.eval env
    let y ← b.eval env
    if x ≤ y then whenLe.eval env else otherwise.eval env
  | .round mode quantum a => do
    let x ← a.eval env
    mode.apply quantum x

/-- The expression reads an input. -/
def Expr.reads {ι : Type} [DecidableEq ι] (i : ι) : Expr ι → Bool
  | .const _ => false
  | .input name => decide (name = i)
  | .add a b => a.reads i || b.reads i
  | .mul a b => a.reads i || b.reads i
  | .neg a => a.reads i
  | .div a b => a.reads i || b.reads i
  | .least a b => a.reads i || b.reads i
  | .greatest a b => a.reads i || b.reads i
  | .ifLe a b whenLe otherwise => a.reads i || b.reads i || whenLe.reads i || otherwise.reads i
  | .round _ _ a => a.reads i

/-- An expression takes one amount under two bindings that agree on every input it reads. -/
theorem Expr.eval_eq_of_not_reads {ι : Type} [DecidableEq ι] (i : ι) (env env' : ι → Option ℚ)
    (h : ∀ j, j ≠ i → env j = env' j) (e : Expr ι) (hr : e.reads i = false) :
    e.eval env = e.eval env' := by
  induction e with
  | const value => simp only [Expr.eval]
  | input name =>
    have hne : name ≠ i := by
      intro heq
      simp [Expr.reads, heq] at hr
    simp only [Expr.eval]
    exact h name hne
  | add a b iha ihb =>
    simp only [Expr.reads, Bool.or_eq_false_iff] at hr
    simp only [Expr.eval, iha hr.1, ihb hr.2]
  | mul a b iha ihb =>
    simp only [Expr.reads, Bool.or_eq_false_iff] at hr
    simp only [Expr.eval, iha hr.1, ihb hr.2]
  | neg a iha =>
    simp only [Expr.reads] at hr
    simp only [Expr.eval, iha hr]
  | div a b iha ihb =>
    simp only [Expr.reads, Bool.or_eq_false_iff] at hr
    simp only [Expr.eval, iha hr.1, ihb hr.2]
  | least a b iha ihb =>
    simp only [Expr.reads, Bool.or_eq_false_iff] at hr
    simp only [Expr.eval, iha hr.1, ihb hr.2]
  | greatest a b iha ihb =>
    simp only [Expr.reads, Bool.or_eq_false_iff] at hr
    simp only [Expr.eval, iha hr.1, ihb hr.2]
  | ifLe a b whenLe otherwise iha ihb ihc ihd =>
    simp only [Expr.reads, Bool.or_eq_false_iff] at hr
    simp only [Expr.eval, iha hr.1.1.1, ihb hr.1.1.2, ihc hr.1.2, ihd hr.2]
  | round mode quantum a iha =>
    simp only [Expr.reads] at hr
    simp only [Expr.eval, iha hr]

/-! ## 2. Names and what is stated -/

/-- The kinds of thing that have names. -/
inductive Kind where
  /-- A legal person or a mechanism. -/
  | party
  /-- A document, record series, or program with one issuer. -/
  | source
  /-- The exact bytes of a source at one publication, named by their SHA-256. -/
  | version
  /-- An addressable span of a version, named by the version and the span. -/
  | passage
  /-- A legal relationship among parties, each in a role it names. -/
  | agreement
  /-- A role an agreement or a protocol names. -/
  | role
  /-- One legal relation an agreement creates between two of its roles. -/
  | term
  /-- Something that is the case in the world and takes a value over time. -/
  | quantity
  /-- What a balance is an amount of. -/
  | asset
  /-- A count of ticks at a rate, on a scale. -/
  | clock
  /-- A procedure a rulebook fixes for turning interest into trades, or for moving an asset. -/
  | protocol
  /-- A state of a protocol. -/
  | state
  /-- A step of a protocol: a message that takes an interest from one state to another. -/
  | step
  /-- A standing offer, request, order, or transfer under a protocol, named by the mechanism that
  holds it. -/
  | interest
  /-- Something that happened, named by the mechanism that wrote it. -/
  | occurrence
  deriving DecidableEq, Repr

/-- A name of a thing of a kind. That two names are of one thing is a statement the desk holds
with its evidence. -/
structure Name (kind : Kind) where
  name : String
  deriving DecidableEq, Repr

/-- An instant: a tick count on a clock. -/
structure Instant where
  clock : Name .clock
  tick : ℤ
  deriving DecidableEq

/-- The four pairs of legal relation a term can create (Hohfeld). -/
inductive LegalRelation where
  /-- The bound role must. -/
  | duty
  /-- The bound role may. -/
  | permission
  /-- The bound role can, and the holder role is subject to it. -/
  | power
  /-- The bound role is safe from it. -/
  | immunity
  deriving DecidableEq, Repr

/-- A party is a legal person, or a mechanism whose behavior a source fixes. -/
inductive PartyKind where
  | legalPerson
  | mechanism (governedBy : Name .source)
  deriving DecidableEq

/-- An asset is a currency, a token of an issuer, or holdings of an instrument. -/
inductive AssetKind where
  | currency (code : String)
  | token (issuer : Name .party) (symbol : String)
  | instrument (agreement : Name .agreement)
  deriving DecidableEq

/-- A key by which a protocol orders standing interest. -/
inductive PriorityKey where
  | price
  | time
  | size
  | proRata
  | requester
  deriving DecidableEq, Repr

/-- What a fill gives a term to read. -/
inductive FillInput where
  /-- The absolute quantity filled. -/
  | quantity
  /-- The price of the trade. -/
  | price
  /-- One when the interest filled was standing, and zero when it took. -/
  | maker
  /-- One when the fill buys, and zero when it sells. -/
  | buys
  deriving DecidableEq, Repr

/-- What a step of an interest gives a term to read. -/
inductive StepInput where
  /-- The absolute quantity of the interest. -/
  | quantity
  /-- The limit price of the interest. -/
  | limit
  /-- One when the interest buys, and zero when it sells. -/
  | buys
  /-- The account's balance in the asset the interest is on. -/
  | holding
  /-- The quantity of the interest still to fill. -/
  | remaining
  deriving DecidableEq, Repr

/-- What a holder's exercise gives a term to read. -/
inductive ExerciseInput where
  /-- The quantity exercised. -/
  | quantity
  deriving DecidableEq, Repr

/-- What makes a term pay. -/
inductive Cause where
  /-- A fill of an interest routed through the term's agreement. -/
  | fill
  /-- A value fixed under a power. -/
  | determination (power : Name .term)
  /-- Each whole period on a clock. -/
  | tick (clock : Name .clock) (period : ℤ)
  /-- A step of an interest routed through the term's agreement. -/
  | step (taken : Name .step)
  /-- The holder's own exercise. -/
  | exercise
  deriving DecidableEq

/-- What a cause of each kind gives a term to read. -/
def Cause.Own : Cause → Type
  | .fill => FillInput
  | .determination _ => Empty
  | .tick _ _ => Empty
  | .step _ => StepInput
  | .exercise => ExerciseInput

instance Cause.decEqOwn : (cause : Cause) → DecidableEq cause.Own
  | .fill => inferInstanceAs (DecidableEq FillInput)
  | .determination _ => inferInstanceAs (DecidableEq Empty)
  | .tick _ _ => inferInstanceAs (DecidableEq Empty)
  | .step _ => inferInstanceAs (DecidableEq StepInput)
  | .exercise => inferInstanceAs (DecidableEq ExerciseInput)

/-- What an expression of a term can read: what its cause gives, what the term carried, what the
account's other terms post on the same cause, and the standing of the world when the cause
happened. -/
inductive Input (Own : Type) where
  /-- An input the term's cause gives. -/
  | own (input : Own)
  /-- What the term carried from the earlier fills of the same interest. -/
  | carried (slot : ℕ)
  /-- What the account's other terms post to the balance of the term's asset on this cause. -/
  | net
  /-- The account's balance in an asset. -/
  | balance (asset : Name .asset)
  /-- The encumbrance on the account's balance in an asset. -/
  | encumbrance (asset : Name .asset)
  /-- The latest value fixed under a power. -/
  | determined (power : Name .term)
  /-- The latest value a publisher reported of a quantity. -/
  | reported (quantity : Name .quantity) (publisher : Name .party)
  deriving DecidableEq

/-- What a term is about: something the bound role does. -/
inductive Conduct where
  /-- Pay the holder role: on each cause, an amount of an asset, to the balance or to the
  encumbrance on it, with what the term carries to the next fill of the same interest. -/
  | pay (cause : Cause) (asset : Name .asset) (encumbers : Bool)
      (amount : Expr (Input cause.Own)) (carries : List (Expr (Input cause.Own)))
  /-- Record and pay the holder role's balances, under the rules of a pool. -/
  | keep (pool : Name .agreement)
  /-- Send the steps of a protocol on an asset, at a tick and a minimum quantity. -/
  | trade (asset : Name .asset) (protocol : Name .protocol) (tick minimum : ℚ)
  /-- Accept a step of an interest charged to the pool: the shortfall is at most zero. -/
  | accept (taken : Name .step) (shortfall : Expr (Input StepInput))
  /-- Keep a limit at most zero. -/
  | hold (limit : Expr (Input Empty))
  /-- Move an asset between two accounts by a protocol. -/
  | move (asset : Name .asset) (protocol : Name .protocol)
  /-- Report a quantity. -/
  | report (quantity : Name .quantity)
  /-- Fix the value a quantity is paid on. -/
  | fix (quantity : Name .quantity)
  /-- Halt and resume trading on a listing. -/
  | halt (listing : Name .agreement)
  /-- Bust a trade on a listing. -/
  | bust (listing : Name .agreement)
  /-- Liquidate the holdings of an account. -/
  | liquidate (account : Name .agreement)
  /-- Issue versions of a source. -/
  | amend (source : Name .source)
  /-- End an agreement. -/
  | terminate (agreement : Name .agreement)

/-- What a term provides: a legal relation over a conduct. A payment is a duty to pay, an
admission to trading a permission to trade, a determination a power to fix, a market maker's
obligation a duty to trade, and finality an immunity from a bust. -/
structure TermContent where
  relation : LegalRelation
  conduct : Conduct

/-- The types a relation's value ranges over. -/
inductive Ty where
  | thing (kind : Kind)
  | truth
  | natural
  | rational
  | list (of : Ty)
  | partyKind
  | assetKind
  | termContent
  | priorityKey
  deriving DecidableEq, Repr

/-- What a type is. -/
def Ty.interp : Ty → Type
  | .thing kind => Name kind
  | .truth => Bool
  | .natural => ℕ
  | .rational => ℚ
  | .list of => List of.interp
  | .partyKind => PartyKind
  | .assetKind => AssetKind
  | .termContent => TermContent
  | .priorityKey => PriorityKey

/-- The relations sources state. Each has one subject and one value. -/
inductive Relation where
  /-- Whether a party is a legal person or a mechanism. -/
  | partyKind
  /-- The party that issues a source. -/
  | issuer
  /-- The version a passage is a span of. -/
  | passageOf
  /-- The terms of an agreement, across the versions of its sources. -/
  | terms
  /-- The passage that states a term. -/
  | statedAt
  /-- The role a term binds. -/
  | bound
  /-- The role a term is owed to or exercised by. -/
  | holder
  /-- What a term provides. -/
  | content
  /-- What an asset is. -/
  | assetKind
  /-- The rulebook passage that fixes a protocol. -/
  | fixedBy
  /-- The keys by which a protocol orders standing interest, first key first. -/
  | priority
  /-- An interest under the protocol fills whole. -/
  | atomic
  /-- Interest in this state is standing: others can act on it. -/
  | rests
  /-- The protocol a step is of. -/
  | stepOf
  /-- The state a step leaves. A step that opens an interest has none. -/
  | stepFrom
  /-- The state a step enters. -/
  | stepTo
  /-- The role that sends a step. -/
  | sentBy
  /-- The seconds after entering the state a step leaves within which the step is taken. -/
  | within
  /-- The scale a clock realizes. Instants on clocks of one scale are compared. -/
  | scale
  /-- The ticks of a clock in one second. -/
  | perSecond
  deriving DecidableEq, Repr

/-- The kind of a relation's subject. -/
def Relation.dom : Relation → Kind
  | .partyKind => .party
  | .issuer => .source
  | .passageOf => .passage
  | .terms => .agreement
  | .statedAt => .term
  | .bound => .term
  | .holder => .term
  | .content => .term
  | .assetKind => .asset
  | .fixedBy => .protocol
  | .priority => .protocol
  | .atomic => .protocol
  | .rests => .state
  | .stepOf => .step
  | .stepFrom => .step
  | .stepTo => .step
  | .sentBy => .step
  | .within => .step
  | .scale => .clock
  | .perSecond => .clock

/-- The type of a relation's value. -/
def Relation.cod : Relation → Ty
  | .partyKind => .partyKind
  | .issuer => .thing .party
  | .passageOf => .thing .version
  | .terms => .list (.thing .term)
  | .statedAt => .thing .passage
  | .bound => .thing .role
  | .holder => .thing .role
  | .content => .termContent
  | .assetKind => .assetKind
  | .fixedBy => .thing .passage
  | .priority => .list .priorityKey
  | .atomic => .truth
  | .rests => .truth
  | .stepOf => .thing .protocol
  | .stepFrom => .thing .state
  | .stepTo => .thing .state
  | .sentBy => .thing .role
  | .within => .rational
  | .scale => .thing .clock
  | .perSecond => .natural

/-- Every relation, once. -/
def Relation.all : List Relation :=
  [.partyKind, .issuer, .passageOf, .terms, .statedAt, .bound, .holder, .content, .assetKind,
   .fixedBy, .priority, .atomic, .rests, .stepOf, .stepFrom, .stepTo, .sentBy, .within, .scale,
   .perSecond]

theorem Relation.all_complete (r : Relation) : r ∈ Relation.all := by
  cases r <;> decide

/-- What sources state and what things are: the value of each relation at each subject that has
one. -/
structure Stated where
  rel : (r : Relation) → Name r.dom → Option r.cod.interp

/-- One fact: a relation, its subject, and its value. The statement language has exactly the
relations the signature has. -/
structure Fact where
  relation : Relation
  subject : Name relation.dom
  value : relation.cod.interp

/-- The fact is stated. -/
def Fact.holds (s : Stated) (f : Fact) : Prop := s.rel f.relation f.subject = some f.value

namespace Stated

/-- What is stated, from rows: for each relation, its subjects with their values. -/
def ofRows (rows : (r : Relation) → List (Name r.dom × r.cod.interp)) : Stated :=
  ⟨fun r subject => (rows r).lookup subject⟩

variable (s : Stated)

def partyKind (p : Name .party) : Option PartyKind := s.rel .partyKind p
def issuer (x : Name .source) : Option (Name .party) := s.rel .issuer x
def passageOf (p : Name .passage) : Option (Name .version) := s.rel .passageOf p
def terms (a : Name .agreement) : Option (List (Name .term)) := s.rel .terms a
def statedAt (t : Name .term) : Option (Name .passage) := s.rel .statedAt t
def bound (t : Name .term) : Option (Name .role) := s.rel .bound t
def holder (t : Name .term) : Option (Name .role) := s.rel .holder t
def content (t : Name .term) : Option TermContent := s.rel .content t
def assetKind (x : Name .asset) : Option AssetKind := s.rel .assetKind x
def fixedBy (p : Name .protocol) : Option (Name .passage) := s.rel .fixedBy p
def priority (p : Name .protocol) : Option (List PriorityKey) := s.rel .priority p
def atomic (p : Name .protocol) : Option Bool := s.rel .atomic p
def rests (x : Name .state) : Option Bool := s.rel .rests x
def stepOf (x : Name .step) : Option (Name .protocol) := s.rel .stepOf x
def stepFrom (x : Name .step) : Option (Name .state) := s.rel .stepFrom x
def stepTo (x : Name .step) : Option (Name .state) := s.rel .stepTo x
def sentBy (x : Name .step) : Option (Name .role) := s.rel .sentBy x
def within (x : Name .step) : Option ℚ := s.rel .within x
def scale (c : Name .clock) : Option (Name .clock) := s.rel .scale c
def perSecond (c : Name .clock) : Option ℕ := s.rel .perSecond c

/-- Where an instant stands: the scale its clock realizes, and the seconds on it. -/
def onScale (i : Instant) : Option (Name .clock × ℚ) :=
  match s.scale i.clock, s.perSecond i.clock with
  | some scale, some per =>
    if per = 0 then none else some (scale, ((i.tick : ℤ) : ℚ) / ((per : ℕ) : ℚ))
  | _, _ => none

/-- `a` is at or before `b`. It has a value where their clocks realize one scale. -/
def notAfter (a b : Instant) : Option Bool :=
  match s.onScale a, s.onScale b with
  | some (ka, ta), some (kb, tb) => if ka = kb then some (decide (ta ≤ tb)) else none
  | _, _ => none

/-- The tick of a clock at an instant of its scale: the last tick at or before it. -/
def tickOn (clock : Name .clock) (i : Instant) : Option ℤ :=
  match s.onScale i, s.scale clock, s.perSecond clock with
  | some (k, seconds), some scale, some per =>
    if k = scale then some ⌊seconds * ((per : ℕ) : ℚ)⌋ else none
  | _, _, _ => none

end Stated

/-! ## 3. What happens -/

/-- What a mechanism wrote, with the instant it wrote it at. -/
structure Stamped (α : Type) where
  instant : Instant
  what : α

/-- A publisher states a value of a quantity. -/
structure Report where
  value : ℚ
  /-- The earlier report this one revises. -/
  revises : Option (Name .occurrence)

/-- The holder of a power exercises it. What it can do is the conduct of its term. -/
inductive Exercise where
  /-- It fixes the value the quantity is paid on. -/
  | fixes (value : ℚ)
  | halts
  | resumes
  | busts (trade : Name .occurrence)
  | liquidates

/-- The conduct provides for the exercise. -/
def Conduct.licenses : Conduct → Exercise → Bool
  | .fix _, .fixes _ => true
  | .halt _, .halts => true
  | .halt _, .resumes => true
  | .bust _, .busts _ => true
  | .liquidate _, .liquidates => true
  | _, _ => false

/-- Every kind of exercise has a conduct that provides for it. -/
theorem every_exercise_is_licensed (e : Exercise) : ∃ c : Conduct, c.licenses e = true := by
  cases e with
  | fixes value => exact ⟨.fix ⟨""⟩, rfl⟩
  | halts => exact ⟨.halt ⟨""⟩, rfl⟩
  | resumes => exact ⟨.halt ⟨""⟩, rfl⟩
  | busts trade => exact ⟨.bust ⟨""⟩, rfl⟩
  | liquidates => exact ⟨.liquidate ⟨""⟩, rfl⟩

/-- What a venue's protocol writes on a listing. -/
inductive MarketEvent where
  /-- The quantity now standing at a price. Signed: positive bids, negative offers. -/
  | level (price quantity : ℚ)
  /-- A match. -/
  | trade (price quantity : ℚ)
  /-- The allocation of a trade to an interest. Signed: positive buys. -/
  | fill (trade : Name .occurrence) (interest : Name .interest) (quantity : ℚ) (maker : Bool)
  /-- An interest takes a step of the protocol. A step the desk sent names the act that sent
  it. -/
  | step (interest : Name .interest) (taken : Name .step) (sent : Option (Name .occurrence))

/-- A transfer takes a step of its rail's protocol. -/
structure RailEvent where
  transfer : Name .interest
  taken : Name .step
  /-- The act of the desk that sent the step. -/
  sent : Option (Name .occurrence)

/-- A keeper changes a balance or the encumbrance on it. What an account's terms provide on a
cause is a list of these. -/
structure Posting where
  asset : Name .asset
  amount : ℚ
  /-- The posting changes the encumbrance on the balance, and the balance stays. -/
  encumbers : Bool
  /-- The term the posting performs. -/
  performs : Name .term
  /-- The occurrence that caused it. A posting a clock caused has none. -/
  cause : Option (Name .occurrence)
  deriving DecidableEq

/-- An issuer publishes or withdraws a version of its source. -/
inductive SourceEvent where
  | issued (version : Name .version) (effective : Option Instant)
      (supersedes : List (Name .version))
  | withdrawn (version : Name .version)

/-- The parties begin an agreement under its sources, change who fills a role, or end it. -/
inductive AgreementEvent where
  | began (sources : List (Name .source)) (fills : List (Name .role × Name .party))
  | assigned (role : Name .role) (party : Name .party)
  | ended

/-- The desk's own work. -/
inductive Work where
  | read
  | inquire
  | acquire
  | compute
  | train
  deriving DecidableEq, Repr

/-- One act of the desk. It takes effect once, under the name it is written with. -/
inductive Act where
  /-- Open an interest on a listing by a protocol's opening step, from an account, by a route.
  The quantity is signed: positive buys. -/
  | opens (account listing : Name .agreement) (through : List (Name .agreement))
      (taken : Name .step) (quantity limit : ℚ)
  /-- Send a later step of the protocol on an interest. -/
  | sends (interest : Name .interest) (listing : Name .agreement) (taken : Name .step)
  /-- Open a transfer on a rail by its protocol's opening step. -/
  | transfers (rail origin destination : Name .agreement) (taken : Name .step)
      (asset : Name .asset) (amount : ℚ)
  | exercises (account instrument : Name .agreement) (quantity : ℚ)
  /-- Work on the desk's own state, with its cost. -/
  | works (work : Work) (cost : ℚ)

/-! ## 4. What the desk holds -/

/-- What a statement that restricts the admitted worlds rests on. The five strata, with the
names their non-interference theorems are proved under. -/
inductive Stratum where
  /-- A record of a fact. -/
  | recordObs
  /-- A declaration of a rule. -/
  | corpusDecl
  /-- A definitional equality. -/
  | defEq
  /-- A normative consequence. -/
  | normConseq
  /-- A hypothesis a query assumed. -/
  | queryHyp
  deriving DecidableEq, Repr

/-- The height of a stratum. The two primary strata share the lowest. -/
def Stratum.rank : Stratum → ℕ
  | .recordObs => 0
  | .corpusDecl => 0
  | .defEq => 1
  | .normConseq => 2
  | .queryHyp => 3

/-- A statement of stratum `a` may be a premise of a statement of stratum `b`. -/
def Stratum.flowsTo (a b : Stratum) : Prop := a = b ∨ a.rank < b.rank

instance (a b : Stratum) : Decidable (a.flowsTo b) := by
  unfold Stratum.flowsTo
  infer_instance

theorem Stratum.flowsTo_refl (a : Stratum) : a.flowsTo a := Or.inl rfl

theorem Stratum.flowsTo_trans {a b c : Stratum} (h1 : a.flowsTo b) (h2 : b.flowsTo c) :
    a.flowsTo c := by
  rcases h1 with h1 | h1
  · rw [h1]
    exact h2
  · rcases h2 with h2 | h2
    · rw [← h2]
      exact Or.inr h1
    · exact Or.inr (lt_trans h1 h2)

/-- **Upward flow.** Premises come from the same stratum or a lower one, and each of the two
primary strata is its own. -/
theorem Stratum.no_flow_down :
    ¬ Stratum.queryHyp.flowsTo .normConseq ∧ ¬ Stratum.normConseq.flowsTo .defEq ∧
    ¬ Stratum.defEq.flowsTo .recordObs ∧ ¬ Stratum.defEq.flowsTo .corpusDecl ∧
    ¬ Stratum.recordObs.flowsTo .corpusDecl ∧ ¬ Stratum.corpusDecl.flowsTo .recordObs := by
  decide

/-- Whether stating a thing makes it so. Held on the two primary strata. -/
inductive Force where
  /-- The statement of a party exercising a power, or of a keeper about what it keeps. -/
  | constitutive
  /-- A description of what was made elsewhere. -/
  | reportive
  deriving DecidableEq, Repr

/-- What a constraint rests on: a primary statement with its force, or a consequence. -/
inductive Basis where
  | record (force : Force)
  | declaration (force : Force)
  | definition
  | consequence
  | hypothesis
  deriving DecidableEq, Repr

/-- The stratum of a basis. -/
def Basis.stratum : Basis → Stratum
  | .record _ => .recordObs
  | .declaration _ => .corpusDecl
  | .definition => .defEq
  | .consequence => .normConseq
  | .hypothesis => .queryHyp

/-- A closed interval of amounts. -/
structure Interval where
  lo : ℚ
  hi : ℚ

/-- What is known of one amount: the amounts the evidence admits. -/
inductive Bound where
  | exactly (value : ℚ)
  | within (interval : Interval)
  | among (values : List ℚ)

/-- The bound admits the amount. -/
def Bound.admits : Bound → ℚ → Prop
  | .exactly value, x => x = value
  | .within interval, x => interval.lo ≤ x ∧ x ≤ interval.hi
  | .among values, x => x ∈ values

/-- An amount a world has at an instant. -/
inductive Reading where
  /-- The value of a quantity. -/
  | quantity (quantity : Name .quantity)
  /-- The latest value a publisher reported of a quantity. -/
  | reported (quantity : Name .quantity) (publisher : Name .party)
  /-- The latest value fixed under a power. -/
  | determined (power : Name .term)
  /-- The balance of an account in an asset. -/
  | balance (account : Name .agreement) (asset : Name .asset)
  /-- The encumbrance on an account's balance in an asset. -/
  | encumbrance (account : Name .agreement) (asset : Name .asset)
  /-- The quantity of an interest filled on a listing. Signed: positive bought. -/
  | filled (listing : Name .agreement) (interest : Name .interest)
  /-- What one unit of an instrument has paid its holder. -/
  | completion (instrument : Name .agreement)

/-- What a statement says, in the schema's terms. -/
inductive Proposition where
  /-- A relation takes a value at a subject. -/
  | fact (fact : Fact)
  /-- An amount the world has lies in a bound. -/
  | amount (of : Reading) (bound : Bound)
  /-- An interest on a listing is in a state. -/
  | state (listing : Name .agreement) (interest : Name .interest) (state : Name .state)
  /-- The joint completion of these instruments lies in a union of pieces. -/
  | jointImage (instruments : List (Name .agreement)) (pieces : List (List (Expr ℕ)))

/-- What a statement or a certificate covers. -/
structure Scope where
  instruments : List (Name .agreement)
  quantities : List (Name .quantity)
  versions : List (Name .version)

/-- What a statement rests on. -/
structure Evidence where
  passages : List (Name .passage)
  /-- The records, each named by the SHA-256 of its bytes. -/
  records : List (Name .occurrence)
  /-- The read trace: each accessor with the digest of its reply, empty lookups included. -/
  trace : List (String × String)

/-- A statement that restricts the admitted worlds. Where a reading leaves alternatives, the
statement holds all of them, and a world is admitted when one of them holds in it. -/
structure Constraint where
  alternatives : List Proposition
  basis : Basis
  evidence : Evidence
  validFrom : Option Instant
  validUntil : Option Instant
  knownAt : Instant
  scope : Scope

/-- The stratum a constraint rests on. -/
def Constraint.stratum (c : Constraint) : Stratum := c.basis.stratum

/-- A cell of a discretization: the worlds in which each of its propositions holds. -/
structure Cell where
  holds : List Proposition

/-- A focal element of a random set: an interval with its mass. -/
structure Focal where
  support : Interval
  mass : ℚ

/-- A point of a p-box: the probability of being at most `threshold` lies in `[lower, upper]`. -/
structure BoxPoint where
  threshold : ℚ
  lower : ℚ
  upper : ℚ

/-- A set of laws over the cells of a discretization. -/
inductive LawSet where
  | exactly (weights : List ℚ)
  /-- The laws `p` with `coefficients · p ≤ bound` for each row. -/
  | linear (rows : List (List ℚ × ℚ))
  /-- The laws `p` whose Kullback–Leibler divergence from the center, `KL(center ‖ p)`, is at
  most the radius. -/
  | ball (center : List ℚ) (radius : ℚ)

/-- What the desk believes of the admitted worlds: a set of laws. -/
inductive Belief where
  /-- Over the cells of a discretization: a union of law sets. -/
  | cells (cells : List Cell) (laws : List LawSet)
  /-- Over one amount: masses on intervals. -/
  | randomSet (of : Reading) (focals : List Focal)
  /-- Over one amount: bounds on its distribution function. -/
  | pbox (of : Reading) (points : List BoxPoint)

/-- A statement that weights the admitted worlds: a belief with its calibration evidence. -/
structure Law where
  belief : Belief
  /-- The records it was fitted on. -/
  fittedOn : List (Name .occurrence)
  /-- Out-of-sample coverage. -/
  coverage : ℚ
  /-- Out-of-sample score. -/
  score : ℚ
  knownAt : Instant
  scope : Scope

/-- A proof object the exact core checks for a scope. -/
inductive Certificate where
  | lower (bound : ℚ) (portfolio : List (Name .agreement × ℚ))
  | upper (bound : ℚ) (measure : List ℚ)
  | bracket (lower upper : ℚ)
  | counterexample (cell : Cell)

/-- What the reader and the exact core add to what the desk holds. -/
inductive Derivation where
  | constraint (constraint : Constraint)
  | law (law : Law)
  | certificate (scope : Scope) (certificate : Certificate)

/-- Bytes received from one origin over one channel. The record is named by the SHA-256 of its
bytes. -/
structure Record where
  origin : Name .party
  channel : String
  sourceInstant : Option Instant
  receivedMonotonic : Instant
  receivedWall : Instant
  available : Instant

/-! ### The history -/

/-- What makes an occurrence happen. Every occurrence has exactly one. -/
inductive Mechanism where
  /-- The world moving a quantity. -/
  | nature (quantity : Name .quantity)
  /-- A publisher reporting a quantity. -/
  | publisher (quantity : Name .quantity) (party : Name .party)
  /-- The holder of a power exercising it. -/
  | power (term : Name .term)
  /-- A venue's protocol on a listing. -/
  | venue (listing : Name .agreement)
  /-- A rail's protocol. -/
  | rail (rail : Name .agreement)
  /-- The keeper of an account. -/
  | keeper (account : Name .agreement)
  /-- The issuer of a source. -/
  | issuer (source : Name .source)
  /-- The parties to an agreement. -/
  | parties (agreement : Name .agreement)
  /-- The desk's policy. -/
  | desk
  /-- Arrival of an origin's bytes at the desk. -/
  | arrival (origin : Name .party)
  /-- The desk's reader and exact core. -/
  | reader
  deriving DecidableEq

/-- What each mechanism writes. -/
def Entry : Mechanism → Type
  | .nature _ => Stamped ℚ
  | .publisher _ _ => Stamped Report
  | .power _ => Stamped Exercise
  | .venue _ => Stamped MarketEvent
  | .rail _ => Stamped RailEvent
  | .keeper _ => Stamped Posting
  | .issuer _ => Stamped SourceEvent
  | .parties _ => Stamped AgreementEvent
  | .desk => Stamped Act
  | .arrival _ => Record
  | .reader => Stamped Derivation

/-- The instant an entry was written at. A record's is the instant it became available to
decisions. -/
def writtenAt : (m : Mechanism) → Entry m → Instant
  | .nature _, e => Stamped.instant (α := ℚ) e
  | .publisher _ _, e => Stamped.instant (α := Report) e
  | .power _, e => Stamped.instant (α := Exercise) e
  | .venue _, e => Stamped.instant (α := MarketEvent) e
  | .rail _, e => Stamped.instant (α := RailEvent) e
  | .keeper _, e => Stamped.instant (α := Posting) e
  | .issuer _, e => Stamped.instant (α := SourceEvent) e
  | .parties _, e => Stamped.instant (α := AgreementEvent) e
  | .desk, e => Stamped.instant (α := Act) e
  | .arrival _, e => Record.available e
  | .reader, e => Stamped.instant (α := Derivation) e

/-- History: for each mechanism, the log of what it has written. -/
abbrev History := Tape (Name .occurrence) Entry

/-- One occurrence: the mechanism that wrote it, the name it wrote it under, and what it
wrote. -/
abbrev Occurrence := Σ m : Mechanism, Name .occurrence × Entry m

/-- A world: what sources state, and what has happened. -/
structure World where
  stated : Stated
  history : History

namespace World

/-- The world before anything has happened. -/
def start (s : Stated) : World := ⟨s, fun _ => Log.empty⟩

/-- The world after an occurrence. -/
def after (w : World) (o : Occurrence) : World := { w with history := happen w.history o }

/-- The world after a sequence of occurrences, first to last. -/
def afterAll (w : World) (os : List Occurrence) : World := os.foldl after w

/-- **An occurrence that arrives twice is one occurrence.** -/
theorem after_idem (w : World) (o : Occurrence) : (w.after o).after o = w.after o := by
  show ({ w with history := happen (happen w.history o) o } : World) =
    { w with history := happen w.history o }
  rw [happen_idem]

/-! ## 5. Readings -/

variable (w : World)

/-- What a mechanism has written at or before an instant, oldest first. It has a value where
every entry's clock and the instant's realize one scale. -/
def logAt (now : Instant) (m : Mechanism) : Option (List (Name .occurrence × Entry m)) :=
  (w.history m).entries.reverse.filterM
    (fun (e : Name .occurrence × Entry m) => w.stated.notAfter (writtenAt m e.2) now)

def natureLog (now : Instant) (q : Name .quantity) : Option (List (Name .occurrence × Stamped ℚ)) :=
  w.logAt now (.nature q)

def publisherLog (now : Instant) (q : Name .quantity) (p : Name .party) :
    Option (List (Name .occurrence × Stamped Report)) :=
  w.logAt now (.publisher q p)

def powerLog (now : Instant) (t : Name .term) :
    Option (List (Name .occurrence × Stamped Exercise)) :=
  w.logAt now (.power t)

def venueLog (now : Instant) (listing : Name .agreement) :
    Option (List (Name .occurrence × Stamped MarketEvent)) :=
  w.logAt now (.venue listing)

def railLog (now : Instant) (rail : Name .agreement) :
    Option (List (Name .occurrence × Stamped RailEvent)) :=
  w.logAt now (.rail rail)

def keeperLog (now : Instant) (account : Name .agreement) :
    Option (List (Name .occurrence × Stamped Posting)) :=
  w.logAt now (.keeper account)

def issuerLog (now : Instant) (source : Name .source) :
    Option (List (Name .occurrence × Stamped SourceEvent)) :=
  w.logAt now (.issuer source)

def partiesLog (now : Instant) (a : Name .agreement) :
    Option (List (Name .occurrence × Stamped AgreementEvent)) :=
  w.logAt now (.parties a)

def deskLog (now : Instant) : Option (List (Name .occurrence × Stamped Act)) :=
  w.logAt now .desk

/-- What an agreement is at an instant: the sources it stands under, who fills its roles, and
whether it has ended. -/
structure _root_.SemArb.Ontology.Standing where
  sources : List (Name .source)
  fills : List (Name .role × Name .party)
  ended : Bool

/-- The standing of an agreement at an instant. It has one from when its parties began it. -/
def standingAt (now : Instant) (a : Name .agreement) : Option Standing :=
  match w.partiesLog now a with
  | none => none
  | some entries =>
    entries.foldl
      (fun (standing : Option Standing) e =>
        match e.2.what, standing with
        | .began sources fills, _ => some ⟨sources, fills, false⟩
        | .assigned role party, some st => some { st with fills := (role, party) :: st.fills }
        | .ended, some st => some { st with ended := true }
        | _, none => none)
      none

/-- A version is in force in a source at an instant: issued and effective by then, and since then
neither withdrawn nor superseded by a version effective by then. -/
def versionInForce (now : Instant) (source : Name .source) (v : Name .version) : Option Bool :=
  match w.issuerLog now source with
  | none => none
  | some entries =>
    let rows := entries.mapM (fun e =>
      match e.2.what with
      | .issued v' effective supersedes =>
        match effective with
        | none => some (v', true, supersedes, false)
        | some i => (w.stated.notAfter i now).map (fun ok => (v', ok, supersedes, false))
      | .withdrawn v' => some (v', true, [], true))
    match rows with
    | none => none
    | some rows =>
      let issued := rows.any (fun r => r.1 == v && r.2.1 && !r.2.2.2)
      let withdrawn := rows.any (fun r => r.1 == v && r.2.2.2)
      let superseded := rows.any (fun r => r.2.1 && !r.2.2.2 && r.2.2.1.contains v)
      some (issued && !withdrawn && !superseded)

/-- A passage is in force under a list of sources at an instant: its version is in force in one
of them. -/
def passageInForce (now : Instant) (sources : List (Name .source)) (passage : Name .passage) :
    Option Bool :=
  match w.stated.passageOf passage with
  | none => some false
  | some v =>
    (sources.mapM (fun source => w.versionInForce now source v)).map (fun flags => flags.any id)

/-- The terms of an agreement in force at an instant: those a version in force in one of its
sources states. An agreement that has ended has none. -/
def termsInForce (now : Instant) (a : Name .agreement) : Option (List (Name .term)) :=
  match w.standingAt now a with
  | none => none
  | some st =>
    if st.ended then some []
    else
      ((w.stated.terms a).getD []).filterM (fun t =>
        match w.stated.statedAt t with
        | none => some false
        | some passage => w.passageInForce now st.sources passage)

/-- The party that fills a role along a path of agreements: the first of them that fills it.
Roles are bound through agreements: an account fills the roles its holder plays through it. -/
def fillerAlong (now : Instant) (path : List (Name .agreement)) (role : Name .role) :
    Option (Option (Name .party)) :=
  (path.mapM (w.standingAt now)).map
    (fun standings => standings.findSome? (fun st => st.fills.lookup role))

/-- What an account is under: its pool, and the party its balances are owed to. -/
structure _root_.SemArb.Ontology.Keeping where
  pool : Name .agreement
  keeper : Option (Name .party)
  holder : Name .party

/-- The keeping of an account at an instant, from its term to record and pay balances. -/
def keeping (now : Instant) (account : Name .agreement) : Option Keeping :=
  match w.termsInForce now account with
  | none => none
  | some terms =>
    terms.findSome? (fun t =>
      match w.stated.content t, w.stated.bound t, w.stated.holder t with
      | some ⟨_, .keep pool⟩, some bound, some holder =>
        match w.fillerAlong now [account] bound, w.fillerAlong now [account] holder with
        | some keeper, some (some party) => some ⟨pool, keeper, party⟩
        | _, _ => none
      | _, _, _ => none)

/-- What a listing admits to trading. -/
structure _root_.SemArb.Ontology.Trading where
  asset : Name .asset
  protocol : Name .protocol
  tick : ℚ
  minimum : ℚ

/-- What a listing admits to trading at an instant: one for each of its terms to trade in force,
under a protocol that a passage in force in the listing's sources fixes. A listing can admit its
instrument under several protocols. -/
def tradings (now : Instant) (listing : Name .agreement) : Option (List Trading) :=
  match w.standingAt now listing, w.termsInForce now listing with
  | some st, some terms =>
    let candidates : List Trading := terms.filterMap (fun t =>
      match w.stated.content t with
      | some ⟨_, .trade asset protocol tick minimum⟩ => some ⟨asset, protocol, tick, minimum⟩
      | _ => none)
    match candidates.mapM (fun (tr : Trading) =>
      match w.stated.fixedBy tr.protocol with
      | none => some false
      | some passage => w.passageInForce now st.sources passage) with
    | none => none
    | some flags =>
      some (((candidates.zip flags).filter (fun (c : Trading × Bool) => c.2)).map Prod.fst)
  | _, _ => none

/-- What a listing admits to trading under the protocol a step is of, where it admits that
protocol. -/
def trading (now : Instant) (listing : Name .agreement) (taken : Name .step) :
    Option (Option Trading) :=
  (w.tradings now listing).map (fun admitted =>
    admitted.find? (fun (tr : Trading) => w.stated.stepOf taken == some tr.protocol))

/-- The step that opened an interest on a listing: the first the venue wrote for it. -/
def openingOf (now : Instant) (listing : Name .agreement) (interest : Name .interest) :
    Option (Name .step) :=
  match w.venueLog now listing with
  | none => none
  | some venue =>
    venue.findSome? (fun (e : Name .occurrence × Stamped MarketEvent) =>
      match e.2.what with
      | .step i taken _ => if i = interest then some taken else none
      | _ => none)

/-- The party that writes a mechanism's log, where what is stated names it: a publisher itself,
the issuer of a source, the keeper of an account, the party that admits a listing to trading,
and the origin of what arrives. -/
def writer (now : Instant) : Mechanism → Option (Name .party)
  | .publisher _ party => some party
  | .issuer source => w.stated.issuer source
  | .keeper account => (w.keeping now account).bind (fun k => k.keeper)
  | .venue listing =>
    match w.termsInForce now listing with
    | none => none
    | some terms =>
      terms.findSome? (fun t =>
        match w.stated.content t, w.stated.bound t with
        | some ⟨_, .trade _ _ _ _⟩, some role => (w.fillerAlong now [listing] role).bind id
        | _, _ => none)
  | .arrival origin => some origin
  | _ => none

/-- **Force.** What a record states of a mechanism is constitutive where its origin writes that
mechanism's log, and reportive where another party does. -/
def forceOf (now : Instant) (record : Record) (about : Mechanism) : Option Force :=
  (w.writer now about).map
    (fun party => if party = record.origin then Force.constitutive else Force.reportive)

/-- What the powers of an agreement's terms in force have done by an instant, oldest first within
each power. -/
def exercisesAt (now : Instant) (a : Name .agreement) (select : Conduct → Bool) :
    Option (List (Stamped Exercise)) :=
  match w.termsInForce now a with
  | none => none
  | some terms =>
    ((terms.filter (fun t =>
        match w.stated.content t with
        | some content => select content.conduct
        | none => false)).mapM (fun t => w.powerLog now t)).map
      (fun logs => (logs.map (fun entries => entries.map (fun e => e.2))).join)

/-- Trading on a listing is halted at an instant. -/
def haltedAt (now : Instant) (listing : Name .agreement) : Option Bool :=
  (w.exercisesAt now listing (fun c => match c with | .halt _ => true | _ => false)).map
    (fun exercises =>
      match (exercises.filterMap (fun e =>
        match e.what with
        | .halts => some true
        | .resumes => some false
        | _ => none)).getLast? with
      | some halted => halted
      | none => false)

/-- The trades on a listing busted by an instant. -/
def bustedAt (now : Instant) (listing : Name .agreement) : Option (List (Name .occurrence)) :=
  (w.exercisesAt now listing (fun c => match c with | .bust _ => true | _ => false)).map
    (fun exercises => exercises.filterMap (fun e =>
      match e.what with
      | .busts trade => some trade
      | _ => none))

/-- The postings a keeper has made to an account by an instant, oldest first. -/
def postingsAt (now : Instant) (account : Name .agreement) : Option (List Posting) :=
  (w.keeperLog now account).map (fun entries => entries.map (fun e => e.2.what))

end World

/-- The balance of an asset in a list of postings: the sum of those to that balance. -/
def balanceOf (postings : List Posting) (asset : Name .asset) : ℚ :=
  ((postings.filter (fun p => p.asset == asset && !p.encumbers)).map (fun p => p.amount)).sum

/-- The encumbrance on an asset in a list of postings. -/
def encumbranceOf (postings : List Posting) (asset : Name .asset) : ℚ :=
  ((postings.filter (fun p => p.asset == asset && p.encumbers)).map (fun p => p.amount)).sum

namespace World

variable (w : World)

/-- The postings to an account when a cause happens: those made by then, apart from the
postings that cause itself brought. -/
def beforeCause (now : Instant) (account : Name .agreement) (cause : Option (Name .occurrence)) :
    Option (List Posting) :=
  (w.postingsAt now account).map (fun postings =>
    postings.filter (fun p => cause.isNone || p.cause != cause))

/-- The value of a quantity at an instant. -/
def quantityAt (now : Instant) (q : Name .quantity) : Option ℚ :=
  match w.natureLog now q with
  | none => none
  | some entries => (entries.map (fun e => e.2.what)).getLast?

/-- The latest value a publisher reported of a quantity by an instant. -/
def reportedAt (now : Instant) (q : Name .quantity) (p : Name .party) : Option ℚ :=
  match w.publisherLog now q p with
  | none => none
  | some entries => (entries.map (fun e => e.2.what.value)).getLast?

/-- The latest value fixed under a power by an instant. -/
def determinedAt (now : Instant) (power : Name .term) : Option ℚ :=
  match w.powerLog now power with
  | none => none
  | some entries =>
    (entries.filterMap (fun e =>
      match e.2.what with
      | .fixes value => some value
      | _ => none)).getLast?

/-- The quantity of an interest filled on a listing by an instant. Signed: positive bought. -/
def filledAt (now : Instant) (listing : Name .agreement) (interest : Name .interest) : Option ℚ :=
  (w.venueLog now listing).map (fun entries =>
    (entries.filterMap (fun e =>
      match e.2.what with
      | .fill _ i quantity _ => if i = interest then some quantity else none
      | _ => none)).sum)

/-- The state an interest on a listing is in at an instant, and the instant it entered it. An
interest still to open has neither. -/
def stateAt (now : Instant) (listing : Name .agreement) (interest : Name .interest) :
    Option (Option (Name .state) × Option Instant) :=
  (w.venueLog now listing).map (fun entries =>
    match (entries.filterMap (fun e =>
      match e.2.what with
      | .step i taken _ => if i = interest then some (w.stated.stepTo taken, e.2.instant) else none
      | _ => none)).getLast? with
    | some (state, entered) => (state, some entered)
    | none => (none, none))

/-- The quantity standing at each price on a listing at an instant: the latest level written at
each price. -/
def bookAt (now : Instant) (listing : Name .agreement) : Option (List (ℚ × ℚ)) :=
  (w.venueLog now listing).map (fun entries =>
    entries.foldl
      (fun (book : List (ℚ × ℚ)) e =>
        match e.2.what with
        | .level price quantity => (price, quantity) :: book.filter (fun l => l.1 != price)
        | _ => book)
      [])

/-- What a term reads: what its cause gives, what it carried, what the account's other terms
post on the cause, and the standing of the world when the cause happened. -/
def env {Own : Type} (now : Instant) (account : Name .agreement)
    (cause : Option (Name .occurrence)) (own : Own → Option ℚ) (carried : List ℚ)
    (net : Option ℚ) : Input Own → Option ℚ
  | .own input => own input
  | .carried slot => carried[slot]?
  | .net => net
  | .balance asset => (w.beforeCause now account cause).map (fun ps => balanceOf ps asset)
  | .encumbrance asset => (w.beforeCause now account cause).map (fun ps => encumbranceOf ps asset)
  | .determined power => w.determinedAt now power
  | .reported quantity publisher => w.reportedAt now quantity publisher

/-! ## 6. The cash law -/

/-- A term that pays on a cause, as one account sees it: the sign is plus one where the party
the account's balances are owed to holds the term, and minus one where the term binds it. -/
structure _root_.SemArb.Ontology.Payer (Own : Type) where
  term : Name .term
  sign : ℚ
  asset : Name .asset
  encumbers : Bool
  amount : Expr (Input Own)
  carries : List (Expr (Input Own))

/-- The terms that pay a party on a cause of one kind, along a path of agreements: the duties to
pay in force in those agreements whose bound role or holder role the party fills along the
path. -/
def payers (now : Instant) (path : List (Name .agreement)) (party : Name .party)
    (cause : Cause) : Option (List (Payer cause.Own)) :=
  match path.mapM (w.termsInForce now) with
  | none => none
  | some termLists =>
    (termLists.join.mapM (fun t =>
      match w.stated.content t, w.stated.bound t, w.stated.holder t with
      | some ⟨.duty, .pay cause' asset encumbers amount carries⟩, some bound, some holder =>
        if h : cause' = cause then
          match w.fillerAlong now path bound, w.fillerAlong now path holder with
          | some payer, some payee =>
            let sign : ℚ :=
              (if payee = some party then 1 else 0) - (if payer = some party then 1 else 0)
            some (if sign = 0 then none
              else some (⟨t, sign, asset, encumbers, h ▸ amount, h ▸ carries⟩ : Payer cause.Own))
          | _, _ => none
        else some none
      | _, _, _ => some none)).map
      (fun (rows : List (Option (Payer cause.Own))) => rows.filterMap id)

end World

/-- What the payers post on one cause, and what each carries from it. A payer that reads what the
others post is charged after them, and reads the sum of their postings to the balance of its
asset. A term that has carried nothing yet starts each slot at zero. -/
def charge {Own : Type} [DecidableEq Own] (env : List ℚ → Option ℚ → Input Own → Option ℚ)
    (cause : Option (Name .occurrence)) (carried : List (Name .term × List ℚ))
    (payers : List (Payer Own)) : Option (List Posting × List (Name .term × List ℚ)) :=
  let readsNet (p : Payer Own) : Bool :=
    p.amount.reads .net || p.carries.any (fun e => e.reads .net)
  let run (net : Name .asset → Option ℚ) (p : Payer Own) :
      Option (Posting × (Name .term × List ℚ)) :=
    let e := env ((carried.lookup p.term).getD (List.replicate p.carries.length 0)) (net p.asset)
    match p.amount.eval e, p.carries.mapM (fun c => c.eval e) with
    | some amount, some next =>
      some (⟨p.asset, p.sign * amount, p.encumbers, p.term, cause⟩, (p.term, next))
    | _, _ => none
  match (payers.filter (fun p => !readsNet p)).mapM (run (fun _ => none)) with
  | none => none
  | some first =>
    let net (asset : Name .asset) : Option ℚ := some (balanceOf (first.map (fun r => r.1)) asset)
    match (payers.filter readsNet).mapM (run net) with
    | none => none
    | some second =>
      some ((first ++ second).map (fun r => r.1), (first ++ second).map (fun r => r.2) ++ carried)

namespace World

variable (w : World)

/-- The act of the desk that opened an interest. -/
structure _root_.SemArb.Ontology.Opened where
  act : Name .occurrence
  account : Name .agreement
  through : List (Name .agreement)
  taken : Name .step
  quantity : ℚ
  limit : ℚ

/-- The act of the desk that opened an interest on a listing: the one the venue's first step for
the interest names. -/
def opened (now : Instant) (listing : Name .agreement) (interest : Name .interest) :
    Option Opened :=
  match w.venueLog now listing, w.deskLog now with
  | some venue, some desk =>
    match venue.findSome? (fun e =>
      match e.2.what with
      | .step i _ (some act) => if i = interest then some act else none
      | _ => none) with
    | none => none
    | some act =>
      desk.findSome? (fun e =>
        if e.1 = act then
          match e.2.what with
          | .opens account listing' through taken quantity limit =>
            if listing' = listing then some ⟨act, account, through, taken, quantity, limit⟩
            else none
          | _ => none
        else none)
  | _, _ => none

/-- What a fill gives a term to read, with its name and its instant. -/
structure _root_.SemArb.Ontology.FillFacts where
  occurrence : Name .occurrence
  instant : Instant
  /-- The absolute quantity filled. -/
  quantity : ℚ
  price : ℚ
  maker : Bool
  buys : Bool
  /-- The fill's trade was busted. -/
  busted : Bool

/-- The inputs a fill binds. -/
def fillOwn (f : FillFacts) : FillInput → Option ℚ
  | .quantity => some f.quantity
  | .price => some f.price
  | .maker => some (if f.maker then 1 else 0)
  | .buys => some (if f.buys then 1 else 0)

/-- The fills of an interest on a listing by an instant, in the venue's sequence. Each takes its
price from its trade. -/
def fillsOf (now : Instant) (listing : Name .agreement) (interest : Name .interest) :
    Option (List FillFacts) :=
  match w.venueLog now listing, w.bustedAt now listing with
  | some entries, some busted =>
    (entries.filterMap (fun e =>
      match e.2.what with
      | .fill trade i quantity maker =>
        if i = interest then some (e.1, e.2.instant, trade, quantity, maker) else none
      | _ => none)).mapM (fun (fill : Name .occurrence × Instant × Name .occurrence × ℚ × Bool) =>
        (entries.findSome? (fun t =>
          match t.2.what with
          | .trade price _ => if t.1 = fill.2.2.1 then some price else none
          | _ => none)).map (fun price =>
            (⟨fill.1, fill.2.1, |fill.2.2.2.1|, price, fill.2.2.2.2, decide (0 < fill.2.2.2.1),
              busted.contains fill.2.2.1⟩ : FillFacts)))
  | _, _ => none

/-- The agreements a cause of an account passes through: the account, the pool it is charged in,
and the route to what the cause is on. -/
def _root_.SemArb.Ontology.Keeping.path (k : Keeping) (account : Name .agreement)
    (route : List (Name .agreement)) : List (Name .agreement) :=
  account :: k.pool :: route

/-- What an account's terms provide on the fills of an interest: on each fill, in the venue's
sequence, the postings of the duties to pay in force in the account, its pool, and the interest's
route, each carrying across the interest's fills. A busted fill brings its postings and their
reversal. -/
def duesOfFills (now : Instant) (listing : Name .agreement) (interest : Name .interest) :
    Option (List Posting) :=
  match w.opened now listing interest, w.fillsOf now listing interest with
  | some o, some fills =>
    (fills.foldlM
      (fun (acc : List Posting × List (Name .term × List ℚ)) (f : FillFacts) =>
        match w.keeping f.instant o.account with
        | none => none
        | some k =>
          match w.payers f.instant (k.path o.account (o.through ++ [listing])) k.holder .fill with
          | none => none
          | some payers =>
            match charge (w.env f.instant o.account (some f.occurrence) (fillOwn f))
              (some f.occurrence) acc.2 payers with
            | none => none
            | some (posted, carried) =>
              some (acc.1 ++
                (if f.busted then
                  posted ++ posted.map (fun (p : Posting) => { p with amount := -p.amount })
                 else posted), carried))
      ([], [])).map Prod.fst
  | _, _ => none

/-- The inputs a step of an interest binds. -/
def stepOwn (quantity : ℚ) (limit holding remaining : Option ℚ) : StepInput → Option ℚ
  | .quantity => some |quantity|
  | .limit => limit
  | .buys => some (if 0 < quantity then 1 else 0)
  | .holding => holding
  | .remaining => remaining

/-- What an account's terms provide on the steps of an interest on a listing. -/
def duesOfSteps (now : Instant) (listing : Name .agreement) (interest : Name .interest) :
    Option (List Posting) :=
  match w.opened now listing interest, w.venueLog now listing with
  | some o, some venue =>
    ((venue.filterMap (fun (e : Name .occurrence × Stamped MarketEvent) =>
      match e.2.what with
      | .step i taken _ => if i = interest then some (e.1, e.2.instant, taken) else none
      | _ => none)).mapM (fun (step : Name .occurrence × Instant × Name .step) =>
        match w.keeping step.2.1 o.account, w.trading step.2.1 listing step.2.2 with
        | some k, some (some tr) =>
          match w.payers step.2.1 (k.path o.account (o.through ++ [listing])) k.holder
            (.step step.2.2) with
          | none => none
          | some payers =>
            let holding := (w.beforeCause step.2.1 o.account (some step.1)).map
              (fun ps => balanceOf ps tr.asset)
            let remaining := (w.filledAt step.2.1 listing interest).map
              (fun filled => |o.quantity| - |filled|)
            (charge (w.env step.2.1 o.account (some step.1)
                (stepOwn o.quantity (some o.limit) holding remaining))
              (some step.1) [] payers).map Prod.fst
        | _, _ => none)).map List.join
  | _, _ => none

/-- The interests the desk has opened from an account by an instant: each with its listing. -/
def interestsOf (now : Instant) (account : Name .agreement) :
    Option (List (Name .agreement × Name .interest)) :=
  match w.deskLog now with
  | none => none
  | some desk =>
    ((desk.filterMap (fun e =>
      match e.2.what with
      | .opens account' listing _ _ _ _ => if account' = account then some (e.1, listing) else none
      | _ => none)).mapM (fun (opening : Name .occurrence × Name .agreement) =>
        (w.venueLog now opening.2).map (fun venue =>
          venue.findSome? (fun v =>
            match v.2.what with
            | .step i _ (some act) => if act = opening.1 then some (opening.2, i) else none
            | _ => none)))).map (fun found => found.filterMap id)

/-- The instruments an account holds or has held by an instant: those of the assets its keeper
has posted. -/
def heldAt (now : Instant) (account : Name .agreement) : Option (List (Name .agreement)) :=
  (w.postingsAt now account).map (fun postings =>
    (postings.filterMap (fun p =>
      match w.stated.assetKind p.asset with
      | some (.instrument a) => some a
      | _ => none)).eraseDups)

/-- What an account's terms provide on the values fixed for the instruments it holds. -/
def duesOfDeterminations (now : Instant) (account : Name .agreement) : Option (List Posting) :=
  match w.heldAt now account with
  | none => none
  | some held =>
    (held.mapM (fun (a : Name .agreement) =>
      let powers := (((w.stated.terms a).getD []).filterMap (fun (t : Name .term) =>
        match w.stated.content t with
        | some ⟨_, .pay (.determination power) _ _ _ _⟩ => some power
        | _ => none)).eraseDups
      (powers.mapM (fun (power : Name .term) =>
        match w.powerLog now power with
        | none => none
        | some entries =>
          ((entries.filterMap (fun (e : Name .occurrence × Stamped Exercise) =>
            match e.2.what with
            | .fixes _ => some (e.1, e.2.instant)
            | _ => none)).mapM (fun (fixed : Name .occurrence × Instant) =>
              match w.keeping fixed.2 account with
              | none => none
              | some k =>
                match w.payers fixed.2 (k.path account [a]) k.holder (.determination power) with
                | none => none
                | some payers =>
                  (charge (w.env fixed.2 account (some fixed.1) (fun (i : Empty) => nomatch i))
                    (some fixed.1) [] payers).map Prod.fst)).map List.join)).map
        List.join)).map List.join

/-- What an account's terms provide on its holder's own exercises. -/
def duesOfExercises (now : Instant) (account : Name .agreement) : Option (List Posting) :=
  match w.deskLog now with
  | none => none
  | some desk =>
    ((desk.filterMap (fun (e : Name .occurrence × Stamped Act) =>
      match e.2.what with
      | .exercises account' instrument quantity =>
        if account' = account then some (e.1, e.2.instant, instrument, quantity) else none
      | _ => none)).mapM
      (fun (exercise : Name .occurrence × Instant × Name .agreement × ℚ) =>
        match w.keeping exercise.2.1 account with
        | none => none
        | some k =>
          match w.payers exercise.2.1 (k.path account [exercise.2.2.1]) k.holder .exercise with
          | none => none
          | some payers =>
            (charge (w.env exercise.2.1 account (some exercise.1)
                (fun (i : ExerciseInput) => match i with | .quantity => some exercise.2.2.2))
              (some exercise.1) [] payers).map Prod.fst)).map List.join

/-- What an account's terms provide on the steps of the transfers the desk has opened to or from
it. -/
def duesOfTransfers (now : Instant) (account : Name .agreement) : Option (List Posting) :=
  match w.deskLog now with
  | none => none
  | some desk =>
    ((desk.filterMap (fun (e : Name .occurrence × Stamped Act) =>
      match e.2.what with
      | .transfers rail origin destination _ asset amount =>
        if origin = account ∨ destination = account then some (e.1, rail, asset, amount) else none
      | _ => none)).mapM
      (fun (transfer : Name .occurrence × Name .agreement × Name .asset × ℚ) =>
        match w.railLog now transfer.2.1 with
        | none => none
        | some rail =>
          match rail.findSome? (fun (e : Name .occurrence × Stamped RailEvent) =>
            if e.2.what.sent = some transfer.1 then some e.2.what.transfer else none) with
          | none => some []
          | some interest =>
            ((rail.filter (fun (e : Name .occurrence × Stamped RailEvent) =>
                e.2.what.transfer == interest)).mapM
              (fun (e : Name .occurrence × Stamped RailEvent) =>
              match w.keeping e.2.instant account with
              | none => none
              | some k =>
                match w.payers e.2.instant (k.path account [transfer.2.1]) k.holder
                  (.step e.2.what.taken) with
                | none => none
                | some payers =>
                  let holding := (w.beforeCause e.2.instant account (some e.1)).map
                    (fun ps => balanceOf ps transfer.2.2.1)
                  (charge (w.env e.2.instant account (some e.1)
                      (stepOwn transfer.2.2.2 none holding none))
                    (some e.1) [] payers).map Prod.fst)).map List.join)).map List.join

/-- What an account's terms provide on the clock: at each whole period since the account began, the
postings of the duties that pay each period, in force in the account, its pool, and the
instruments it holds. -/
def duesOfTicks (now : Instant) (account : Name .agreement) : Option (List Posting) :=
  match w.keeping now account, w.heldAt now account, w.partiesLog now account with
  | some k, some held, some entries =>
    match entries.head? with
    | none => none
    | some first =>
      let path := k.path account held
      let clocks := ((path.map (fun (a : Name .agreement) =>
        ((w.stated.terms a).getD []).filterMap (fun (t : Name .term) =>
          match w.stated.content t with
          | some ⟨_, .pay (.tick clock period) _ _ _ _⟩ => some (clock, period)
          | _ => none))).join).eraseDups
      (clocks.mapM (fun (ticking : Name .clock × ℤ) =>
        if ticking.2 ≤ 0 then none
        else
          match w.stated.tickOn ticking.1 first.2.instant, w.stated.tickOn ticking.1 now with
          | some began, some current =>
            let period : ℚ := ((ticking.2 : ℤ) : ℚ)
            let from' : ℤ := ⌊((began : ℤ) : ℚ) / period⌋
            let to' : ℤ := ⌊((current : ℤ) : ℚ) / period⌋
            (((List.range (to' - from').toNat).map
              (fun (j : ℕ) => (⟨ticking.1, (from' + 1 + (j : ℤ)) * ticking.2⟩ : Instant))).mapM
              (fun (instant : Instant) =>
                match w.keeping instant account with
                | none => none
                | some k' =>
                  match w.payers instant path k'.holder (.tick ticking.1 ticking.2) with
                  | none => none
                  | some payers =>
                    (charge (w.env instant account none (fun (i : Empty) => nomatch i))
                      none [] payers).map Prod.fst)).map List.join
          | _, _ => none)).map List.join
  | _, _, _ => none

/-- **The cash law.** What an account's terms provide by an instant: the postings due on every
step and fill of the interests the desk opened from it, on every value fixed for an instrument it
holds, on its holder's exercises, on its transfers, and on the clock. It has a value where every
term it evaluates has one. -/
def dues (now : Instant) (account : Name .agreement) : Option (List Posting) :=
  match w.interestsOf now account with
  | none => none
  | some interests =>
    match interests.mapM (fun i => w.duesOfSteps now i.1 i.2),
        interests.mapM (fun i => w.duesOfFills now i.1 i.2),
        w.duesOfDeterminations now account, w.duesOfExercises now account,
        w.duesOfTransfers now account, w.duesOfTicks now account with
    | some steps, some fills, some fixed, some exercised, some moved, some ticked =>
      some (steps.join ++ fills.join ++ fixed ++ exercised ++ moved ++ ticked)
    | _, _, _, _, _, _ => none

/-- **The tie-out.** The keeper of an account has posted what the account's terms provide: each
due once, and each posting due. -/
def KeeperConforms (now : Instant) (account : Name .agreement) : Prop :=
  ∃ posted due, w.postingsAt now account = some posted ∧ w.dues now account = some due ∧
    posted.Perm due

/-- **One term per posting.** Where the keeper conforms, the balance it holds is the balance the
terms provide: the keeper's log is computed from the causes and the terms. -/
theorem balance_of_conforming (now : Instant) (account : Name .agreement) (asset : Name .asset)
    (h : w.KeeperConforms now account) :
    ∃ due, w.dues now account = some due ∧
      (w.postingsAt now account).map (fun ps => balanceOf ps asset) = some (balanceOf due asset) := by
  obtain ⟨posted, due, hposted, hdue, hperm⟩ := h
  refine ⟨due, hdue, ?_⟩
  rw [hposted]
  show some (balanceOf posted asset) = some (balanceOf due asset)
  congr 1
  unfold balanceOf
  exact ((hperm.filter _).map _).sum_eq

/-! ## 7. What may happen next -/

/-- A step is one of a protocol, taken from the state an interest is in, within its timer. -/
def stepAllowed (now : Instant) (protocol : Name .protocol) (current : Option (Name .state))
    (entered : Option Instant) (taken : Name .step) : Option Bool :=
  if w.stated.stepOf taken ≠ some protocol then some false
  else if w.stated.stepFrom taken ≠ current then some false
  else
    match w.stated.within taken, entered with
    | some limit, some entered =>
      match w.stated.onScale entered, w.stated.onScale now with
      | some (k, t0), some (k', t1) => if k = k' then some (decide (t1 ≤ t0 + limit)) else none
      | _, _ => none
    | _, _ => some true

/-- A party may send a step: it fills, along the path, the role that sends it. -/
def maySend (now : Instant) (path : List (Name .agreement)) (party : Name .party)
    (taken : Name .step) : Option Bool :=
  match w.stated.sentBy taken with
  | none => some false
  | some role => (w.fillerAlong now path role).map (fun filler => decide (filler = some party))

/-- A pool accepts a step of an interest charged to an account: each of its rules for that step
has a shortfall at most zero. -/
def accepts (now : Instant) (account pool : Name .agreement) (taken : Name .step)
    (own : StepInput → Option ℚ) : Option Bool :=
  match w.termsInForce now pool with
  | none => none
  | some terms =>
    ((terms.filterMap (fun t =>
      match w.stated.content t with
      | some ⟨_, .accept taken' shortfall⟩ => if taken' = taken then some shortfall else none
      | _ => none)).mapM (fun (shortfall : Expr (Input StepInput)) =>
        shortfall.eval (w.env now account none own [] none))).map
      (fun (shortfalls : List ℚ) => shortfalls.all (fun x => decide (x ≤ 0)))

/-- An account keeps its pool's limits: each is at most zero. -/
def holds (now : Instant) (account : Name .agreement) : Option Bool :=
  match w.keeping now account with
  | none => none
  | some k =>
    match w.termsInForce now k.pool with
    | none => none
    | some terms =>
      ((terms.filterMap (fun t =>
        match w.stated.content t with
        | some ⟨_, .hold limit⟩ => some limit
        | _ => none)).mapM (fun (limit : Expr (Input Empty)) =>
          limit.eval (w.env now account none (fun (i : Empty) => nomatch i) [] none))).map
        (fun (limits : List ℚ) => limits.all (fun x => decide (x ≤ 0)))

end World

/-- Every one of the answers is yes. It has a value when each of them has. -/
def allOf (answers : List (Option Bool)) : Option Bool :=
  (answers.mapM id).map (fun xs => xs.all id)

/-- `x` is a whole multiple of a positive unit. -/
def isMultipleOf (unit x : ℚ) : Bool := decide (0 < unit) && decide ((x / unit).den = 1)

namespace World

variable (w : World)

/-- **Admission.** The desk may do an act now. It may open an interest when trading on the
listing is on, the step opens the listing's protocol, the account's holder fills the role that
sends it along the route, the quantity and the limit are on the listing's grid, and the account's
pool accepts the step. It may send a later step from the state the interest is in, within the
step's timer. It may open a transfer on a rail that moves the asset. -/
def admits (now : Instant) : Act → Option Bool
  | .opens account listing through taken quantity limit =>
    match w.keeping now account, w.trading now listing taken with
    | some _, some none => some false
    | some k, some (some tr) =>
      let path := k.path account (through ++ [listing])
      let holding := (w.beforeCause now account none).map (fun ps => balanceOf ps tr.asset)
      allOf [
        (w.haltedAt now listing).map (fun halted => !halted),
        w.stepAllowed now tr.protocol none none taken,
        w.maySend now path k.holder taken,
        some (decide (quantity ≠ 0) && isMultipleOf tr.minimum |quantity| &&
          isMultipleOf tr.tick limit),
        w.accepts now account k.pool taken
          (stepOwn quantity (some limit) holding (some |quantity|))]
    | _, _ => none
  | .sends interest listing taken =>
    match w.opened now listing interest, w.trading now listing taken,
        w.stateAt now listing interest with
    | some _, some none, some _ => some false
    | some o, some (some tr), some (current, entered) =>
      match w.keeping now o.account with
      | none => none
      | some k =>
        let path := k.path o.account (o.through ++ [listing])
        let holding := (w.beforeCause now o.account none).map (fun ps => balanceOf ps tr.asset)
        let remaining := (w.filledAt now listing interest).map
          (fun filled => |o.quantity| - |filled|)
        allOf [
          w.stepAllowed now tr.protocol current entered taken,
          w.maySend now path k.holder taken,
          w.accepts now o.account k.pool taken
            (stepOwn o.quantity (some o.limit) holding remaining)]
    | _, _, _ => none
  | .transfers rail origin _ taken asset amount =>
    match w.keeping now origin, w.termsInForce now rail with
    | some k, some terms =>
      match terms.findSome? (fun t =>
        match w.stated.content t with
        | some ⟨_, .move asset' protocol⟩ => if asset' = asset then some protocol else none
        | _ => none) with
      | none => some false
      | some protocol =>
        let holding := (w.beforeCause now origin none).map (fun ps => balanceOf ps asset)
        allOf [
          w.stepAllowed now protocol none none taken,
          w.maySend now (k.path origin [rail]) k.holder taken,
          some (decide (0 < amount)),
          w.accepts now origin k.pool taken (stepOwn amount none holding (some amount))]
    | _, _ => none
  | .exercises account instrument quantity =>
    match w.keeping now account with
    | none => none
    | some k =>
      (w.payers now (k.path account [instrument]) k.holder .exercise).map
        (fun payers => !payers.isEmpty && decide (0 < quantity))
  | .works _ _ => some true

/-- A venue's protocol may write an entry on a listing. A fill is of a trade written, to an
interest that is open under one of the listing's protocols, standing where it made, within the
quantity the desk opened it for, and whole under an atomic protocol; under a protocol that serves
price first, its trade is at the best standing bid or the best standing offer. A step is taken
from the state its interest is in, within its timer. -/
def venueAllows (listing : Name .agreement) (e : Stamped MarketEvent) : Option Bool :=
  match e.what with
  | .level _ _ => some true
  | .trade _ _ => some true
  | .fill trade interest quantity maker =>
    match w.venueLog e.instant listing, w.stateAt e.instant listing interest,
        w.bookAt e.instant listing with
    | some entries, some (current, _), some book =>
      match w.openingOf e.instant listing interest with
      | none => some false
      | some opening =>
        match w.trading e.instant listing opening with
        | none => none
        | some none => some false
        | some (some tr) =>
          let standing :=
            match current with
            | some state => !maker || decide (w.stated.rests state = some true)
            | none => false
          let within :=
            match w.opened e.instant listing interest, w.filledAt e.instant listing interest with
            | some o, some filled =>
              decide (|filled| + |quantity| ≤ |o.quantity|) &&
                (!decide (w.stated.atomic tr.protocol = some true) ||
                  decide (|quantity| = |o.quantity|))
            | _, _ => true
          let atBest :=
            match entries.findSome? (fun (t : Name .occurrence × Stamped MarketEvent) =>
              match t.2.what with
              | .trade price _ => if t.1 = trade then some price else none
              | _ => none) with
            | none => false
            | some price =>
              if (w.stated.priority tr.protocol).bind List.head? = some .price then
                let bids := (book.filter (fun l => decide (0 < l.2))).map Prod.fst
                let offers := (book.filter (fun l => decide (l.2 < 0))).map Prod.fst
                (bids.contains price && bids.all (fun b => decide (b ≤ price))) ||
                  (offers.contains price && offers.all (fun a => decide (price ≤ a)))
              else true
          some (standing && within && atBest)
    | _, _, _ => none
  | .step interest taken _ =>
    match w.trading e.instant listing taken, w.stateAt e.instant listing interest with
    | some none, some _ => some false
    | some (some tr), some (current, entered) =>
      w.stepAllowed e.instant tr.protocol current entered taken
    | _, _ => none

/-- The state a transfer on a rail is in at an instant, and the instant it entered it. -/
def transferStateAt (now : Instant) (rail : Name .agreement) (transfer : Name .interest) :
    Option (Option (Name .state) × Option Instant) :=
  (w.railLog now rail).map (fun entries =>
    match (entries.filterMap (fun (e : Name .occurrence × Stamped RailEvent) =>
      if e.2.what.transfer = transfer then some (w.stated.stepTo e.2.what.taken, e.2.instant)
      else none)).getLast? with
    | some (state, entered) => (state, some entered)
    | none => (none, none))

/-- A rail's protocol may write a step of a transfer: one of a protocol the rail moves an asset
by, taken from the state the transfer is in, within its timer. -/
def railAllows (rail : Name .agreement) (e : Stamped RailEvent) : Option Bool :=
  match w.termsInForce e.instant rail, w.transferStateAt e.instant rail e.what.transfer with
  | some terms, some (current, entered) =>
    ((terms.filterMap (fun (t : Name .term) =>
      match w.stated.content t with
      | some ⟨_, .move _ protocol⟩ => some protocol
      | _ => none)).mapM (fun (protocol : Name .protocol) =>
        w.stepAllowed e.instant protocol current entered e.what.taken)).map
      (fun (flags : List Bool) => flags.any id)
  | _, _ => none

/-- The keeper of an account may post under a term at its own discretion: the keeper is a legal
person, and the term is a power to pay in force in the account or its pool. A mechanism posts
what its source fixes. -/
def mayAdjust (now : Instant) (account : Name .agreement) (term : Name .term) : Option Bool :=
  match w.keeping now account with
  | none => none
  | some k =>
    match w.termsInForce now account, w.termsInForce now k.pool with
    | some own, some pooled =>
      let discretion :=
        match k.keeper with
        | some party => decide (w.stated.partyKind party = some PartyKind.legalPerson)
        | none => false
      let power :=
        match w.stated.content term with
        | some ⟨.power, .pay _ _ _ _ _⟩ => true
        | _ => false
      some (discretion && power && (own ++ pooled).contains term)
    | _, _ => none

/-- **What may be written next** by each mechanism other than the desk. A keeper posts what is
due and still to post, and a keeper with discretion posts under its powers to pay. A venue and a
rail write what their protocols allow. The holder of a power does what its term's conduct
provides. The world, publishers, issuers, parties, and arrival write freely. -/
def Lawful : Occurrence → Prop
  | ⟨.keeper account, _, e⟩ =>
    let posting : Stamped Posting := e
    (∃ due posted, w.dues posting.instant account = some due ∧
      w.postingsAt posting.instant account = some posted ∧
      posted.count posting.what < due.count posting.what) ∨
    w.mayAdjust posting.instant account posting.what.performs = some true
  | ⟨.venue listing, _, e⟩ => w.venueAllows listing e = some true
  | ⟨.rail rail, _, e⟩ => w.railAllows rail e = some true
  | ⟨.power t, _, e⟩ =>
    let exercise : Stamped Exercise := e
    ∃ content, w.stated.content t = some content ∧
      content.conduct.licenses exercise.what = true
  | ⟨.desk, _, _⟩ => False
  | _ => True

end World

/-- The mechanisms whose logs the desk reads directly: its own acts, what arrived, and what it
derived. -/
def Mechanism.deskSide : Mechanism → Bool
  | .desk => true
  | .arrival _ => true
  | .reader => true
  | _ => false

/-- A policy: what the desk does next, given what has happened. -/
abbrev Policy := History → Option (Name .occurrence × Stamped Act)

/-- **As-of.** The policy chooses from the desk's own side of the history: its acts, the records
that have arrived, and what it derived from them. -/
def Policy.Causal (π : Policy) : Prop :=
  ∀ h h' : History, (∀ m, m.deskSide = true → h m = h' m) → π h = π h'

/-- A policy that reads the desk's own side chooses the same after another mechanism writes: the
desk learns of an occurrence when a record of it arrives. -/
theorem Policy.Causal.unmoved_by_others {π : Policy} (hπ : π.Causal) (h : History)
    (o : Occurrence) (ho : o.1.deskSide = false) : π (happen h o) = π h := by
  apply hπ
  intro m hm
  have hne : m ≠ o.1 := by
    intro heq
    rw [heq] at hm
    rw [ho] at hm
    cases hm
  show Function.update h o.1 ((h o.1).insert o.2.1 o.2.2) m = h m
  exact Function.update_noteq hne _ _

/-- One thing happens next under a policy: the desk does what the policy chooses, or another
mechanism writes what it lawfully may. -/
inductive Next (π : Policy) : World → World → Prop
  | acts (w : World) (name : Name .occurrence) (act : Stamped Act) :
      π w.history = some (name, act) → Next π w (w.after ⟨.desk, name, act⟩)
  | writes (w : World) (o : Occurrence) : w.Lawful o → Next π w (w.after o)

/-- A world is reached from another under a policy. -/
def Reaches (π : Policy) : World → World → Prop := _root_.Relation.ReflTransGen (Next π)

/-- **Funding.** A policy is funded from a world when, along every lawful continuation, each act
it chooses is admitted when it chooses it. What the policy does next, and whether that is
admitted, depend on what has happened. -/
def Funded (π : Policy) (w : World) : Prop :=
  ∀ w', Reaches π w w' → ∀ name act, π w'.history = some (name, act) →
    w'.admits act.instant act.what = some true

/-- **Funding at every prefix.** A policy funded from a world is funded from every world it
reaches. -/
theorem funded_of_reaches {π : Policy} {w w' : World} (h : Funded π w) (hr : Reaches π w w') :
    Funded π w' :=
  fun w'' hr' => h w'' (_root_.Relation.ReflTransGen.trans hr hr')

/-! ## 8. What a statement means -/

/-- A joint completion lies in a union of pieces, each the amounts at which every expression of
the piece is at most zero. Expressions read the completions by position. -/
def inJoint (pieces : List (List (Expr ℕ))) (y : List ℚ) : Prop :=
  ∃ piece ∈ pieces, ∀ e ∈ piece, ∃ v, e.eval (fun i => y[i]?) = some v ∧ v ≤ 0

/-- The set `c = a · b` is a joint bound: a combination of two legs pays the product of its
legs, and the bound language states it. -/
theorem product_of_legs_is_a_joint_bound (a b c : ℚ) :
    inJoint
      [[Expr.add (.input 2) (.neg (.mul (.input 0) (.input 1))),
        Expr.add (.mul (.input 0) (.input 1)) (.neg (.input 2))]]
      [a, b, c] ↔ c = a * b := by
  constructor
  · rintro ⟨piece, hpiece, hall⟩
    simp only [List.mem_singleton] at hpiece
    subst hpiece
    obtain ⟨v1, hv1, h1⟩ := hall _ (List.mem_cons_self _ _)
    obtain ⟨v2, hv2, h2⟩ := hall _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
    simp [Expr.eval] at hv1 hv2
    linarith
  · intro h
    refine ⟨_, List.mem_cons_self _ _, ?_⟩
    intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with he | he
    · subst he
      exact ⟨c + -(a * b), by simp [Expr.eval], by linarith⟩
    · subst he
      exact ⟨a * b + -c, by simp [Expr.eval], by linarith⟩

namespace World

variable (w : World)

/-- What one unit of an instrument has paid its holder by an instant: the sum of its duties to
pay cash on a value fixed, each evaluated on a holding of one unit. A duty to pay in holdings of
an instrument, as the redemption of the contract itself is, is left out. It has a value once each
of those values is fixed. -/
def completion (now : Instant) (instrument : Name .agreement) : Option ℚ :=
  match w.termsInForce now instrument with
  | none => none
  | some terms =>
    let unit : Input Empty → Option ℚ := fun input =>
      match input with
      | .own i => nomatch i
      | .carried _ => none
      | .net => none
      | .balance asset =>
        some (if w.stated.assetKind asset = some (.instrument instrument) then 1 else 0)
      | .encumbrance _ => some 0
      | .determined power => w.determinedAt now power
      | .reported quantity publisher => w.reportedAt now quantity publisher
    let amounts : List (Expr (Input Empty)) := terms.filterMap (fun (t : Name .term) =>
      match w.stated.content t with
      | some ⟨.duty, .pay (.determination _) asset false amount _⟩ =>
        match w.stated.assetKind asset with
        | some (.instrument _) => none
        | _ => some amount
      | _ => none)
    (amounts.mapM (fun (amount : Expr (Input Empty)) => amount.eval unit)).map List.sum

/-- An amount the world has at an instant. -/
def read (now : Instant) : Reading → Option ℚ
  | .quantity q => w.quantityAt now q
  | .reported q p => w.reportedAt now q p
  | .determined power => w.determinedAt now power
  | .balance account asset => (w.postingsAt now account).map (fun ps => balanceOf ps asset)
  | .encumbrance account asset => (w.postingsAt now account).map (fun ps => encumbranceOf ps asset)
  | .filled listing interest => w.filledAt now listing interest
  | .completion instrument => w.completion now instrument

end World

/-- The proposition holds in a world at an instant. A proposition about an amount speaks once the
amount has a value. -/
def Proposition.holds (w : World) (now : Instant) : Proposition → Prop
  | .fact stated => stated.holds w.stated
  | .amount of bound => ∀ v, w.read now of = some v → bound.admits v
  | .state listing interest inState =>
    ∃ entered, w.stateAt now listing interest = some (some inState, entered)
  | .jointImage instruments pieces =>
    ∀ ys, instruments.mapM (w.completion now) = some ys → inJoint pieces ys

/-- A constraint is in effect at an instant: within its valid interval. -/
def Constraint.inEffect (c : Constraint) (s : Stated) (now : Instant) : Prop :=
  (∀ i, c.validFrom = some i → s.notAfter i now = some true) ∧
  (∀ i, c.validUntil = some i → s.notAfter now i = some true)

/-- **What a constraint means.** The worlds it admits: those in which, at every instant it is in
effect, one of its alternatives holds. -/
def Constraint.admits (c : Constraint) (w : World) : Prop :=
  ∀ now, c.inEffect w.stated now → ∃ p ∈ c.alternatives, p.holds w now

/-- The worlds a set of constraints admits. -/
def admitted (constraints : List Constraint) (w : World) : Prop :=
  ∀ c ∈ constraints, c.admits w

/-- **Learning narrows.** A constraint more admits a subset of the worlds. -/
theorem admitted_antitone (c : Constraint) (constraints : List Constraint) (w : World)
    (h : admitted (c :: constraints) w) : admitted constraints w :=
  fun c' hc' => h c' (List.mem_cons_of_mem c hc')

/-- A value is a certified floor of a reading of the world: it holds in every world the
constraints admit. -/
def CertifiedFloor (constraints : List Constraint) (value : World → ℚ) (floor : ℚ) : Prop :=
  ∀ w, admitted constraints w → floor ≤ value w

/-- A certified floor stays one as the desk learns. -/
theorem certifiedFloor_of_more (c : Constraint) (constraints : List Constraint)
    (value : World → ℚ) (floor : ℚ) (h : CertifiedFloor constraints value floor) :
    CertifiedFloor (c :: constraints) value floor :=
  fun w hw => h w (admitted_antitone c constraints w hw)

/-- A cell holds a world at an instant. -/
def Cell.contains (cell : Cell) (w : World) (now : Instant) : Prop :=
  ∀ p ∈ cell.holds, p.holds w now

/-- A law of one amount: values with their weights. -/
abbrev Weights := List (ℚ × ℚ)

/-- The weights are a law: each is at least zero and they sum to one. -/
def Weights.IsLaw (p : Weights) : Prop := (∀ vw ∈ p, 0 ≤ vw.2) ∧ (p.map Prod.snd).sum = 1

/-- The weight a law gives to amounts at most a threshold. -/
def Weights.atMost (p : Weights) (threshold : ℚ) : ℚ :=
  ((p.filter (fun vw => decide (vw.1 ≤ threshold))).map Prod.snd).sum

/-- A p-box holds a law of its amount: at each point, the law's weight at most the threshold lies
between the point's bounds. -/
def boxHolds (points : List BoxPoint) (p : Weights) : Prop :=
  p.IsLaw ∧ ∀ point ∈ points,
    point.lower ≤ p.atMost point.threshold ∧ p.atMost point.threshold ≤ point.upper

/-- A random set holds a law of its amount: the law is a sum of parts, one for each focal
element, each within its interval and of its mass. -/
def randomSetHolds (focals : List Focal) (p : Weights) : Prop :=
  p.IsLaw ∧ ∃ parts : List Weights,
    List.Forall₂ (fun (focal : Focal) (part : Weights) =>
      (∀ vw ∈ part, focal.support.lo ≤ vw.1 ∧ vw.1 ≤ focal.support.hi ∧ 0 ≤ vw.2) ∧
      (part.map Prod.snd).sum = focal.mass) focals parts ∧
    ∀ threshold, p.atMost threshold = Weights.atMost parts.join threshold

/-! ## 9. One writer for each reading -/

/-- A balance is moved by its account's keeper alone. -/
theorem balance_has_one_writer (s : Stated) (now : Instant) (account : Name .agreement)
    (asset : Name .asset) :
    OnlyMovedBy (happen (I := Name .occurrence) (E := Entry)) Sigma.fst (.keeper account)
      (fun h : History => (World.mk s h).read now (.balance account asset)) := by
  intro h o ho
  have hlog : happen h o (.keeper account) = h (.keeper account) :=
    Function.update_noteq (fun e => ho e.symm) _ _
  show (World.mk s (happen h o)).read now (.balance account asset) =
    (World.mk s h).read now (.balance account asset)
  simp only [World.read, World.postingsAt, World.keeperLog, World.logAt, hlog]

/-- The quantity of an interest filled is moved by its listing's venue alone. -/
theorem filled_has_one_writer (s : Stated) (now : Instant) (listing : Name .agreement)
    (interest : Name .interest) :
    OnlyMovedBy (happen (I := Name .occurrence) (E := Entry)) Sigma.fst (.venue listing)
      (fun h : History => (World.mk s h).read now (.filled listing interest)) := by
  intro h o ho
  have hlog : happen h o (.venue listing) = h (.venue listing) :=
    Function.update_noteq (fun e => ho e.symm) _ _
  show (World.mk s (happen h o)).read now (.filled listing interest) =
    (World.mk s h).read now (.filled listing interest)
  simp only [World.read, World.filledAt, World.venueLog, World.logAt, hlog]

/-- **Each log is its mechanism's finest part.** Each mechanism's log is moved by that mechanism
alone, the logs together determine the history, and on every history finitely many mechanisms
have written, every reading one mechanism alone moves is computed from its log. By
`finest_part_unique`, every cut with these properties carries the same parts. -/
theorem history_logs_are_finest (m : Mechanism) :
    OnlyMovedBy (happen (I := Name .occurrence) (E := Entry)) Sigma.fst m
      (fun h : History => h m) ∧
    (∀ h h' : History, (∀ j, h j = h' j) → h = h') ∧
    (∀ {X : Type*} (f : History → X),
      OnlyMovedBy (happen (I := Name .occurrence) (E := Entry)) Sigma.fst m f →
      ∃ g : Log (Name .occurrence) (Entry m) → X, ∀ h, Written h → g (h m) = f h) :=
  tape_logs_are_finest m

/-- Every history the world reaches from its start is one finitely many mechanisms have
written. -/
theorem written_afterAll (s : Stated) (os : List Occurrence) :
    Written ((World.start s).afterAll os).history := by
  have key : ∀ (w : World), Written w.history → Written (w.afterAll os).history := by
    induction os with
    | nil => exact fun _ h => h
    | cons o _ ih => exact fun w h => ih (w.after o) (written_happen h o)
  exact key (World.start s) written_empty

end Ontology
end SemArb
