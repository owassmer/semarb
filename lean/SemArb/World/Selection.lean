import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic
import S1.CanonicalRealization

/-!
# Selection: which cut of a world, and what a law may read of it

This file is generic in the world-system. `Schema`, `History` and `Evidence` say which
world-system the desk lives in; nothing here names a party, a venue or an instrument.

1. **The selection theorem** (any world, any attribution of moves to mechanisms). Among the
   faithful ways to divide a world, take the finest cut in which each part is moved by one
   mechanism.
   - `ownPart_onlyMovedBy`: the part a mechanism moves is left as it was by every other one.
   - `ownPart_finest`: every reading that only `m` can change is computed, in exactly one way,
     from `m`'s part. `finest_part_unique`: any reading with that property identifies exactly
     the same worlds.
   - `independent_of_faithful_cut`: a cut that determines the world and whose every reading
     has one writer exists only when the mechanisms' parts already determine the world.
   - `move_changes_exactly_own_part`: then a move changes its own mechanism's part and that
     part alone.
   - `merged_parts_have_two_writers`, `two_writers_of_one_fact_not_independent`: a coarser cut
     has a reading with two writers, and one fact with two writers admits no such cut.
2. **The logs.** A log is the set of entries one mechanism has written, each under the key its
   writer gave it. It is a set: the order in which entries arrived is no part of it, so an
   occurrence that arrives twice is one occurrence (`happen_idem`) and two occurrences in
   either order leave the same logs (`happen_comm`). Each log is moved by its mechanism alone,
   the logs together determine the world, and each log is the finest reading its mechanism
   alone moves (`logs_are_finest`). Whether a set of entries is one a lawful world can hold
   (one entry to a key, and what `History` adds) is a condition on the set, not on its type:
   evidence that departs from it is still held, and the departure is a finding.
3. **What a law reads.** A law is a program of reads of the logs (`Law`). Running it gives its
   answer with its trace: each read, and the reply it was given (`Law.run`). Any logs that
   reply to each recorded read as recorded give the same answer and the same trace
   (`answer_of_trace`), so a trace is a certificate of everything the answer depended on, and
   an occurrence that changes no recorded reply leaves the answer as it was
   (`revision_is_local`). A read is of the entries under one key (`Read.some`) or of every
   entry whose key lies in a range (`Read.whole`).
4. **Nothing extra.** Two worlds that no query separates under any continuation are one world
   (`NothingExtra`), which holds exactly when the world is its own canonical realization
   (`canonical_iff_nothingExtra`). That each field is read somewhere does not give it
   (`each_field_read_and_something_extra`).
5. **The separations**: for each alternative the specification turned down, the query it
   answers wrongly or the state it carries that belongs to no world.
-/

namespace SemArb
namespace World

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

/-- A reading computed from a reading that only `m` moves is itself moved by `m` alone. -/
theorem onlyMovedBy_of_reads (step : W → U → W) (mech : U → M) (m : M) {X Y : Type*}
    (f : W → X) (g : X → Y) (hf : OnlyMovedBy step mech m f) :
    OnlyMovedBy step mech m (fun w => g (f w)) := by
  intro w u h
  show g (f (step w u)) = g (f w)
  rw [hf w u h]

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

/-- A reading that two different mechanisms each change has no single writer. -/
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

/-- **One fact, two writers.** A world of one bit that two mechanisms can each flip has no cut
that determines the world with one writer per reading. A value that an agency reports and an
exchange determines, held as one "observable", is this world. So is an order held as one record
that the desk and the venue both write. -/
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

/-! ## 2. The logs -/

section Logs

variable {M : Type*} {K : M → Type*} {E : M → Type*}

/-- The logs: for each mechanism, the set of entries it has written, each under the key its
writer gave it. -/
abbrev Logs (K : M → Type*) (E : M → Type*) := ∀ m, Finset (K m × E m)

/-- What happens: one mechanism writes one entry under one key. -/
abbrev Occurrence (K : M → Type*) (E : M → Type*) := Σ m, K m × E m

/-- An occurrence happens: its entry joins the log of its mechanism. -/
def happen [DecidableEq M] [∀ m, DecidableEq (K m)] [∀ m, DecidableEq (E m)]
    (h : Logs K E) (o : Occurrence K E) : Logs K E :=
  Function.update h o.1 (insert o.2 (h o.1))

/-- The entries after an occurrence are the entries before it and the one it wrote. -/
theorem mem_happen [DecidableEq M] [∀ m, DecidableEq (K m)] [∀ m, DecidableEq (E m)]
    (h : Logs K E) (o : Occurrence K E) (m : M) (x : K m × E m) :
    x ∈ happen h o m ↔ x ∈ h m ∨ (⟨m, x⟩ : Occurrence K E) = o := by
  obtain ⟨m', y⟩ := o
  by_cases hm : m = m'
  · subst hm
    simp [happen, or_comm]
  · have hne : (⟨m, x⟩ : Occurrence K E) ≠ ⟨m', y⟩ := fun heq => hm (congrArg Sigma.fst heq)
    simp [happen, Function.update_of_ne hm, hne]

/-- **An occurrence happens once.** The logs after an occurrence arrives a second time are the
logs after it arrived the first time. -/
theorem happen_idem [DecidableEq M] [∀ m, DecidableEq (K m)] [∀ m, DecidableEq (E m)]
    (h : Logs K E) (o : Occurrence K E) : happen (happen h o) o = happen h o := by
  funext m
  ext x
  simp only [mem_happen, or_assoc, or_self]

/-- **Arrival order is no part of the world.** Two occurrences in either order leave the same
logs. -/
theorem happen_comm [DecidableEq M] [∀ m, DecidableEq (K m)] [∀ m, DecidableEq (E m)]
    (h : Logs K E) (o o' : Occurrence K E) :
    happen (happen h o) o' = happen (happen h o') o := by
  funext m
  ext x
  simp only [mem_happen]
  exact or_right_comm

/-- The log of a mechanism is moved by occurrences of that mechanism alone. -/
theorem log_has_one_writer [DecidableEq M] [∀ m, DecidableEq (K m)] [∀ m, DecidableEq (E m)]
    (m : M) :
    OnlyMovedBy (happen (K := K) (E := E)) Sigma.fst m (fun h : Logs K E => h m) := by
  intro h o ho
  show Function.update h o.1 (insert o.2 (h o.1)) m = h m
  exact Function.update_of_ne (fun e => ho e.symm) _ _

/-- The mechanisms are independent: the logs together determine the world. -/
theorem logs_independent [DecidableEq M] [∀ m, DecidableEq (K m)] [∀ m, DecidableEq (E m)] :
    Independent (happen (K := K) (E := E)) Sigma.fst :=
  independent_of_faithful_cut (happen (K := K) (E := E)) Sigma.fst
    (fun (m : M) (h : Logs K E) => h m)
    (fun m => ⟨m, log_has_one_writer m⟩) (fun _ _ h => funext h)

/-- Occurrences of another mechanism `j` take logs with an empty `j` log to any `j` log. -/
theorem joined_to_empty_log [DecidableEq M] [∀ m, DecidableEq (K m)] [∀ m, DecidableEq (E m)]
    (m j : M) (hj : j ≠ m) (h : Logs K E) (l : Finset (K j × E j)) :
    ownPart (happen (K := K) (E := E)) Sigma.fst m (Function.update h j ∅) =
      ownPart (happen (K := K) (E := E)) Sigma.fst m (Function.update h j l) := by
  refine Finset.induction_on l rfl ?_
  intro a s _ ih
  have hstep : happen (Function.update h j s) ⟨j, a⟩ = Function.update h j (insert a s) := by
    simp [happen]
  exact ih.trans (Quot.sound ⟨⟨j, a⟩, hj, hstep⟩)

/-- Replacing the log of another mechanism leaves the part `m` moves as it was. -/
theorem joined_update [DecidableEq M] [∀ m, DecidableEq (K m)] [∀ m, DecidableEq (E m)]
    (m j : M) (hj : j ≠ m) (h : Logs K E) (l : Finset (K j × E j)) :
    ownPart (happen (K := K) (E := E)) Sigma.fst m h =
      ownPart (happen (K := K) (E := E)) Sigma.fst m (Function.update h j l) := by
  have h1 := joined_to_empty_log m j hj h (h j)
  have h2 := joined_to_empty_log m j hj h l
  rw [Function.update_eq_self] at h1
  exact h1.symm.trans h2

/-- The logs that agree with `h'` on the mechanisms in `T` and with `h` elsewhere. -/
def blend [DecidableEq M] (h h' : Logs K E) (T : Finset M) : Logs K E :=
  fun j => if j ∈ T then h' j else h j

theorem blend_empty [DecidableEq M] (h h' : Logs K E) : blend h h' ∅ = h := by
  funext j
  simp [blend]

/-- Two worlds that agree outside `T` blend, over `T`, into the second. -/
theorem blend_of_agree [DecidableEq M] (h h' : Logs K E) (T : Finset M)
    (hT : ∀ j, j ∉ T → h j = h' j) : blend h h' T = h' := by
  funext j
  by_cases hj : j ∈ T
  · simp [blend, hj]
  · simp [blend, hj, hT j hj]

theorem blend_insert [DecidableEq M] (h h' : Logs K E) (a : M) (s : Finset M) :
    blend h h' (insert a s) = Function.update (blend h h' s) a (h' a) := by
  funext j
  by_cases hj : j = a
  · subst hj
    simp [blend]
  · simp [blend, hj]

/-- Two worlds with equal `m` logs are joined, mechanism by mechanism, by occurrences of other
mechanisms. -/
theorem joined_blend [DecidableEq M] [∀ m, DecidableEq (K m)] [∀ m, DecidableEq (E m)]
    (m : M) (h h' : Logs K E) (hm : h m = h' m) (T : Finset M) :
    ownPart (happen (K := K) (E := E)) Sigma.fst m h =
      ownPart (happen (K := K) (E := E)) Sigma.fst m (blend h h' T) := by
  refine Finset.induction_on T ?_ ?_
  · rw [blend_empty]
  · intro a s ha ih
    rw [blend_insert]
    by_cases ham : a = m
    · have h1 : blend h h' s a = h a := by simp [blend, ha]
      have hval : blend h h' s a = h' a := by
        rw [h1, ham]
        exact hm
      have hsame : Function.update (blend h h' s) a (h' a) = blend h h' s := by
        rw [← hval]
        exact Function.update_eq_self a _
      rw [hsame]
      exact ih
    · exact ih.trans (joined_update m a ham (blend h h' s) (h' a))

/-- **The log is the finest part.** Two worlds that differ on finitely many mechanisms agree on
the log of mechanism `m` exactly when they agree on the finest reading that `m` alone moves. -/
theorem log_is_the_finest_part [DecidableEq M] [∀ m, DecidableEq (K m)]
    [∀ m, DecidableEq (E m)] (m : M) (h h' : Logs K E) (T : Finset M)
    (hT : ∀ j, j ∉ T → h j = h' j) :
    h m = h' m ↔
      ownPart (happen (K := K) (E := E)) Sigma.fst m h =
        ownPart (happen (K := K) (E := E)) Sigma.fst m h' := by
  constructor
  · intro heq
    have hb := joined_blend m h h' heq T
    rw [blend_of_agree h h' T hT] at hb
    exact hb
  · intro heq
    obtain ⟨g, hg, -⟩ :=
      ownPart_finest (happen (K := K) (E := E)) Sigma.fst m (fun s : Logs K E => s m)
        (log_has_one_writer m)
    exact (hg h).symm.trans ((congrArg g heq).trans (hg h'))

/-- Finitely many mechanisms have written. Every world reached from the empty one by
occurrences is such. -/
def Written (h : Logs K E) : Prop := ∃ T : Finset M, ∀ j, j ∉ T → h j = ∅

theorem written_empty : Written (fun _ => ∅ : Logs K E) := ⟨∅, fun _ _ => rfl⟩

theorem written_happen [DecidableEq M] [∀ m, DecidableEq (K m)] [∀ m, DecidableEq (E m)]
    {h : Logs K E} (hw : Written h) (o : Occurrence K E) : Written (happen h o) := by
  obtain ⟨T, hT⟩ := hw
  refine ⟨insert o.1 T, fun j hj => ?_⟩
  have hne : j ≠ o.1 := fun e => hj (Finset.mem_insert.mpr (Or.inl e))
  have hnot : j ∉ T := fun hm => hj (Finset.mem_insert_of_mem hm)
  show Function.update h o.1 (insert o.2 (h o.1)) j = ∅
  rw [Function.update_of_ne hne]
  exact hT j hnot

/-- **Each log is its mechanism's finest part.** Each log is moved by its own mechanism alone;
the logs together determine the world; and on every world that finitely many mechanisms have
written to, every reading that mechanism `m` alone moves is computed from the log of `m`. -/
theorem logs_are_finest [DecidableEq M] [∀ m, DecidableEq (K m)] [∀ m, DecidableEq (E m)]
    (m : M) :
    OnlyMovedBy (happen (K := K) (E := E)) Sigma.fst m (fun h : Logs K E => h m) ∧
    (∀ h h' : Logs K E, (∀ j, h j = h' j) → h = h') ∧
    (∀ {X : Type*} (f : Logs K E → X),
      OnlyMovedBy (happen (K := K) (E := E)) Sigma.fst m f →
      ∃ g : Finset (K m × E m) → X, ∀ h, Written h → g (h m) = f h) := by
  refine ⟨log_has_one_writer m, fun _ _ h => funext h, ?_⟩
  intro X f hf
  obtain ⟨g, hg, -⟩ := ownPart_finest (happen (K := K) (E := E)) Sigma.fst m f hf
  refine ⟨fun l => f (Function.update (fun _ => ∅) m l), fun h hw => ?_⟩
  obtain ⟨T, hT⟩ := hw
  have hsame : (Function.update (fun _ => ∅) m (h m) : Logs K E) m = h m := by simp
  have hagree : ∀ j, j ∉ insert m T →
      (Function.update (fun _ => ∅) m (h m) : Logs K E) j = h j := by
    intro j hj
    have hne : j ≠ m := fun e => hj (Finset.mem_insert.mpr (Or.inl e))
    have hnot : j ∉ T := fun hmem => hj (Finset.mem_insert_of_mem hmem)
    rw [Function.update_of_ne hne]
    exact (hT j hnot).symm
  have hpart :=
    (log_is_the_finest_part m (Function.update (fun _ => ∅) m (h m)) h (insert m T)
      hagree).mp hsame
  exact (hg (Function.update (fun _ => ∅) m (h m))).symm.trans
    ((congrArg g hpart).trans (hg h))

/-- One entry to a key: what a mechanism wrote under a key, it wrote once. A lawful world's
logs satisfy it. Evidence that asserts two entries under one key does not, and is held all the
same. -/
def OneEntryToAKey (h : Logs K E) : Prop :=
  ∀ m k e e', (k, e) ∈ h m → (k, e') ∈ h m → e = e'

end Logs

/-! ## 3. What a law reads -/

section Reads

/-- A program of reads: it ends with its answer, or asks one read and goes on from the reply.
A law is such a program, so everything its answer depends on passes through a read. -/
inductive Law (R : Type) (Reply : R → Type) (A : Type) : Type
  | done (answer : A) : Law R Reply A
  | ask (read : R) (next : Reply read → Law R Reply A) : Law R Reply A

/-- What a run read: each read, with the reply it was given, in order. -/
abbrev Trace (R : Type) (Reply : R → Type) := List (Σ r, Reply r)

/-- Run a law against what replies to its reads. Its answer, and its trace. -/
def Law.run {R : Type} {Reply : R → Type} {A : Type} (reply : ∀ r, Reply r) :
    Law R Reply A → A × Trace R Reply
  | .done answer => (answer, [])
  | .ask read next =>
    (((next (reply read)).run reply).1, ⟨read, reply read⟩ :: ((next (reply read)).run reply).2)

/-- **A trace certifies its answer.** Whatever replies to each recorded read as recorded gives
the same answer and the same trace. The replies to reads the run did not make are free. -/
theorem answer_of_trace {R : Type} {Reply : R → Type} {A : Type} (law : Law R Reply A)
    (reply reply' : ∀ r, Reply r)
    (same : ∀ x ∈ (law.run reply).2, reply' x.1 = x.2) :
    law.run reply' = law.run reply := by
  induction law with
  | done answer => rfl
  | ask read next ih =>
    have here : reply' read = reply read := same ⟨read, reply read⟩ (by simp [Law.run])
    have rest := ih (reply read) (fun x hx => same x (by simp [Law.run, hx]))
    simp only [Law.run, here, rest]

variable {M : Type} {K : M → Type} {E : M → Type}

/-- A read of the logs: of the entries one mechanism wrote under one key, or of every entry it
wrote under the keys of a range. -/
inductive Read (M : Type) (K : M → Type) : Type
  | some (m : M) (k : K m)
  | whole (m : M) (range : K m → Bool)

/-- What replies to a read: the entries under the key, or the entries of the range each with
its key. -/
def Read.Reply (E : M → Type) : Read M K → Type
  | .some m _ => Finset (E m)
  | .whole m _ => Finset (K m × E m)

/-- The logs' reply to a read. -/
def reply [∀ m, DecidableEq (K m)] [∀ m, DecidableEq (E m)] (h : Logs K E) :
    (r : Read M K) → Read.Reply E r
  | .some m k => ((h m).filter (fun x => x.1 = k)).image Prod.snd
  | .whole m range => (h m).filter (fun x => range x.1 = true)

/-- **Revision is local.** An occurrence that changes no reply a law's run recorded leaves the
law's answer and its trace as they were. -/
theorem revision_is_local [DecidableEq M] [∀ m, DecidableEq (K m)] [∀ m, DecidableEq (E m)]
    {A : Type} (law : Law (Read M K) (Read.Reply E) A) (h : Logs K E) (o : Occurrence K E)
    (unread : ∀ x ∈ (law.run (reply h)).2, reply (happen h o) x.1 = x.2) :
    law.run (reply (happen h o)) = law.run (reply h) :=
  answer_of_trace law (reply h) (reply (happen h o)) unread

end Reads

/-! ## 4. Nothing extra -/

section NothingExtra

variable {W U I Y : Type}

/-- **Nothing extra.** Two worlds that no query separates, now or after any sequence of
updates, are one world. -/
def NothingExtra (step : W → U → W) (obs : I → W → Y) : Prop :=
  ∀ w w', S1.behavioralEq step obs w w' → w = w'

/-- A world-system has nothing extra exactly when it is its own canonical realization: the map
onto the canonical state merges no two worlds. -/
theorem canonical_iff_nothingExtra (step : W → U → W) (obs : I → W → Y) :
    NothingExtra step obs ↔ Function.Injective (S1.canonicalEncode step obs) := by
  constructor
  · intro nothing w w' same
    apply nothing
    have joined := Quot.eqvGen_exact same
    clear same
    induction joined with
    | rel _ _ related => exact related
    | refl w => exact S1.behavioralEq_refl step obs w
    | symm _ _ _ ih => exact S1.behavioralEq_symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact S1.behavioralEq_trans ih₁ ih₂
  · intro injective w w' same
    exact injective (Quot.sound same)

/-- **Each field read, and something extra.** A world of two bits whose one query is their
exclusive or, and which nothing updates. Each bit changes the query's answer, so each field is
read. The worlds with both bits clear and both bits set are answered alike for ever, and are
two worlds. A check field by field passes a schema that this condition fails. -/
theorem each_field_read_and_something_extra :
    let step : Bool × Bool → Unit → Bool × Bool := fun w _ => w
    let obs : Unit → Bool × Bool → Bool := fun _ w => xor w.1 w.2
    (obs () (false, false) ≠ obs () (true, false) ∧
      obs () (false, false) ≠ obs () (false, true)) ∧
    ¬ NothingExtra step obs := by
  intro step obs
  refine ⟨by decide, ?_⟩
  intro nothing
  have fixed : ∀ (us : List Unit) (w : Bool × Bool), S1.after step w us = w := by
    intro us
    induction us with
    | nil => intro w; rfl
    | cons u us ih => intro w; exact ih (step w u)
  have same : S1.behavioralEq step obs (false, false) (true, true) := by
    intro us i
    rw [fixed, fixed]
    rfl
  exact absurd (nothing _ _ same) (by decide)

end NothingExtra

/-! ## 5. The separations -/

section Separations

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
structure ReportAndDetermination where
  report : Bool
  determination : Bool

/-- **One observable is unfaithful.** Hold a report and a determination as one value, and some
world is answered wrongly: either what the agency printed, which the terms' review clause reads,
or what the claim pays on. -/
theorem one_observable_unfaithful :
    ¬ ∃ (observable : ReportAndDetermination → Bool) (printed pays : Bool → Bool),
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

/-- **A stored role has states that are no world.** Store a venue's operator beside its
rulebook's issuer, and the pair (one party operates, another issues) is a state of the schema
that encodes no world. -/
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

/-- The keeper's check before a fill: the order's standalone need against cash, with no credit
for the relief the fill brings. -/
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

/-- **Admission is a rule on the action.** No rule stated on the cash and the state after the
fill agrees with the keeper's check on every order: two orders reach one state, and the keeper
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
The law gives the losing world no weight. Whether evidence admits the losing world sets the
certified floor, and no function of the law states it. A law treated as a constraint fabricates
a floor. -/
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
1 and of minus 10. No function of the admitted worlds states the expected payoff, so a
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

end Separations

end World
end SemArb
