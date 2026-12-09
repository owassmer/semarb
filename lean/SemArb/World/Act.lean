import SemArb.World.Evidence

/-!
# Act: the desk's acts on its own tape

An act of the desk reaches an origin through two of the desk's own logs on its tape, the desk's
instructions and its custodian's statements, and its effect there is settled by the origin's own
log. This module states what a prefix of the tape makes eligible, what it expires, what it keeps,
and when an act's effect is closed, and proves the safety that rests on it. It is stated over the
act as an opaque effect: whatever an act is, its lifecycle is this one, and an act's protocol terms
supply the one relation this module takes from outside, whether a record of the origin's under the
act's key is terminal for it.

**Time is what the tape proves, on the clock it was read on.** Every record is placed by a run of
the tape's appender, and carries the reading that run took on its clock: a clock of one boot of one
host, which is never set and counts through sleep. A reading is exact on its own clock, so readings
of one clock are compared directly, and readings of two clocks not at all. Records are placed on
the tape in an order that is not the order their readings were taken, so what the tape knows of the
present is, for each clock, the greatest reading of it applied so far: each was taken before now.

**A clock ends with its boot.** A tape has one appender at a time, so its runs are successive, and a
host runs one boot at a time and never returns to one. So the beginning of a run (`began`) on a
boot of a host proves that every clock of every other boot of that host the tape has already read
will never be read again: each was read before this run began, so by a run of an earlier boot.
Every clock domain of the earlier boot ends at that cut, whichever run read it last, while a change
of run or of clock domain within one boot ends nothing. A clock the tape has not yet read is proved
nothing of: it may be a later boot's. The module takes the relation of boots as a parameter,
`ends c c'`, which holds where `c` and `c'` are clocks of two boots of one host; the beginning of a
run reading `c'` ends `c` where the tape has read `c`.

**An instruction is judged once, at its record.** The desk names each instruction by the digest of
its bytes, which state its deadline: the last reading of one clock at which its act may be
committed, that is, tied and durable. An instruction whose deadline is on another clock than its
own record's, or that the tape already proves over, is kept by no one. Otherwise it is admitted
where its claim's law admits it there (`admits`), and refused where it does not. The same bytes
again change nothing.

**A tie is judged at its place.** The custodian states the venue key an admitted act goes under,
and the tape makes that statement durable before any of its bytes leave. The tie makes the act
eligible where, at the tie's place, the act is admitted and not yet tied, and the tie's own reading
(the appender's, as the tie took its place) is within the deadline. Otherwise the tie spends the
act. Either way the act is never tied again, and it is bound to the run that wrote the tie.

**An eligible act has one right, with two uses, and only the tying run holds it.** The run that
appended the tie holds the tape's witness that the tie is durable, which is linear, and with the
eligible verdict it makes the one right to send the act. The right dies with that run. Its use
reads the clock after the run's last wait (`before`): the commitment was durable before the right
existed, and the right existed before `before` was read, so a `before` within the deadline bounds
the commitment within it, and no write is begun at a reading past it. For the same reason
`before` is at or after the tie's own reading, so a use stated as read before it is no use the
right permits, whatever became of its write. There the run attempts: it
enters the write at once, and records `before`, the stream the write went on, and the reading taken
after the call returned, which with `before` encloses entry. Where `before` is past the deadline,
the readiness sample was late: the run withholds, and whether the commitment itself was on time is
not settled unless something else evidences it. It also withholds where the transport could not
enter the write, or where the run carries no such act, stating why. A use stated by any other run
changes nothing: that run held no right of the act, so its statement is no evidence of what became
of the first run's write, and the act's effect stays open. That one right exists per eligible tie
within the tying run is the custody boundary's premise; the fold holds its side, that it accepts
at most one use per act, and only from that run.

**What a reading does not bound.** Neither reading bounds how long local entry itself takes, which
this host does not. An origin's own expiry under its clock bounds the event at the origin that its
terms govern, and nothing local; a term that governs local entry needs a local bound.

**An admitted act expires** at the first record that proves its deadline over, where no tie has
reached it: a reading of its clock past the deadline, or the beginning of a run on a later boot of
its host. The desk reads that off its tape and instructs again if it still wants the act.

**An effect stays open until the origin settles it, where it outlives its sending.** An act that
asks its origin to change state (an order, a cancel, a transfer) has an effect there that its
sending does not complete. Such an act's effect, eligible or attempted, may have reached the
origin; a record of the origin's under the act's key that its protocol's terms make terminal
settles it, and until then the log keeps it and the funding law carries its exposure. An act that
only asks its origin for information (a read, a subscription's command) asks no change of state
there, and its claim's law has fixed at its admission all it can cost, so no financial exposure of
it remains once it is sent, and its use settles it. Its reply, its draw on an allowance and what its
read covers are other consequences of the act, which the laws that read them hold. Whether an act
leaves a financial exposure after its sending is its claim's law's to say, read at its instruction
(`lasting`).

**A run carries what it states it carries.** The custodian states, at its run's beginning, each
scope it carries: an origin, under a key it holds for that origin, or under none where the origin
authenticates nothing (`holding`). The log keeps each run's holdings as that run's own records state
them, and a run's holdings only grow: a key dropped or rotated ends the run, and the next run states
what it carries. An instruction's bytes state the act's origin and the key it goes under or none, so
the act's identity fixes its scope (`keyOf`); the right's use by entering the write is permitted
only where the tying run has stated that scope, since a run cannot sign under a key it does not
hold, and carries no origin it has not stated, a public one included. Which reasons a withhold may
state, and when each is the use the right permits, the realization judges; this module takes a
withhold as the use it is.

**The log keeps an act while a law reads it**: from its record until the tape proves its deadline
over, since until then the same bytes could be delivered again; and beyond that while its effect
is open. An act whose effect does not outlive its sending is kept beyond its deadline only while
the run that tied it can still state its use, so that statement finds it however late it is
placed: until a record of another run is placed, which proves the tying run over, since a tape's
runs are successive (`current`). A run that dies between its tie and its statement of the use
leaves nothing behind.
-/

set_option autoImplicit false

namespace SemArb
namespace World

/-! ## 1. The forms -/

/-- A reading of a clock: which clock, and the value it read, in nanoseconds. -/
structure Reading (C : Type) where
  clock : C
  ns : Int

/-- A deadline: a clock, and the last reading of it at which an act may be committed. -/
structure Deadline (C : Type) where
  clock : C
  last : Int

/-- What a prefix of the tape proves of time: each clock's greatest reading on it, and which
clocks it proves ended. -/
structure Time (C : Type) where
  passed : C → Option Int
  ended : C → Bool

/-- One record of the tape as the desk's acts see it. -/
inductive DeskRecord (C K : Type) where
  /-- An instruction: its identity (the digest of its bytes), its deadline, whether its claim's law
  admits it at its place, and whether, by that law, its effect outlives its sending. -/
  | instruction (id : Digest) (deadline : Deadline C) (admits : Bool) (lasting : Bool)
  /-- The custodian's durable statement of the venue key an act goes under. -/
  | tie (id : Digest)
  /-- The custodian's record of the right's use by entering the write, as the lifecycle reads it:
  the reading taken after its last wait, just before entry (`before`), of the clock of the record
  that carries it. -/
  | attempt (id : Digest) (before : Int)
  /-- The custodian's statement that the attempt was ruled out before transport entry. -/
  | withhold (id : Digest)
  /-- The custodian's statement that the run that writes it carries a scope: an origin, under a
  key it holds for it or under none. -/
  | holding (k : K)
  /-- A record of the origin's under the act's key, and whether the act's protocol terms make it
  terminal for the act. -/
  | outcome (id : Digest) (terminal : Bool)
  /-- The beginning of a run of the tape's appender: its reading proves every clock of another boot
  of its host ended. -/
  | began
  /-- Any other record: its reading still advances what the tape proves of time. -/
  | other

/-- A record at its place: the run that placed it, that run's reading, and the record. -/
structure Placed (C R K : Type) where
  reading : Reading C
  writer : R
  record : DeskRecord C K

/-- Where an act stands. -/
inductive Standing where
  | admitted
  | refused
  | spent
  | eligible
  | attempted
  | withheld
  | settled
  deriving DecidableEq

/-- An act the log keeps: its deadline, where it stands, the run that tied it and the reading its
tie was placed at, where one did, and whether its effect outlives its sending. -/
structure Entry (C R : Type) where
  deadline : Deadline C
  standing : Standing
  tiedBy : Option R
  tiedAt : Option Int
  lasting : Bool

/-- The desk's acts at a cut: what the prefix proves of time, the run that wrote the latest record
(the one run that can still use a right, since a tape's runs are successive), each act it keeps,
and each scope each run has stated it carries, by that run's own records. -/
structure ActLog (C R K : Type) where
  time : Time C
  current : Option R
  acts : Digest → Option (Entry C R)
  holds : List (R × K)

variable {C : Type} [DecidableEq C] {R : Type} [DecidableEq R] {K : Type}

/-! ## 2. Time on the tape -/

/-- Whether a reading is within a deadline: of the deadline's clock, and at or before its last
reading. -/
def Reading.within (r : Reading C) (d : Deadline C) : Bool :=
  decide (r.clock = d.clock) && decide (r.ns ≤ d.last)

/-- A clock's greatest reading so far, with one more reading of it. -/
def bump : Option Int → Int → Option Int
  | none, n => some n
  | some p, n => some (max p n)

/-- Whether a clock's greatest reading so far is past a last reading. -/
def pastLast : Option Int → Int → Bool
  | none, _ => false
  | some p, last => decide (last < p)

def Time.empty : Time C := ⟨fun _ => none, fun _ => false⟩

/-- What the prefix proves with one more record's reading, and whether that record begins a run.
A run's beginning ends each clock of another boot of its host that the tape has already read. -/
def Time.step (ends : C → C → Bool) (t : Time C) (r : Reading C) (begins : Bool) : Time C where
  passed := fun c => if c = r.clock then bump (t.passed c) r.ns else t.passed c
  ended := fun c => t.ended c || (begins && (t.passed c).isSome && ends c r.clock)

/-- Whether a prefix proves a deadline over: its clock read past it, or its clock ended. -/
def Time.over (t : Time C) (d : Deadline C) : Bool :=
  pastLast (t.passed d.clock) d.last || t.ended d.clock

theorem pastLast_bump (p : Option Int) (n last : Int) (h : pastLast p last = true) :
    pastLast (bump p n) last = true := by
  cases p with
  | none => simp [pastLast] at h
  | some q =>
    simp only [pastLast, bump, decide_eq_true_eq] at h ⊢
    exact lt_of_lt_of_le h (le_max_left _ _)

/-- What a prefix proves over stays over. -/
theorem Time.over_step (ends : C → C → Bool) (t : Time C) (r : Reading C) (begins : Bool)
    (d : Deadline C) (h : t.over d = true) : (t.step ends r begins).over d = true := by
  simp only [Time.over, Time.step, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · left
    split
    · exact pastLast_bump _ _ _ h
    · exact h
  · right
    simp [h]

/-- A prefix's greatest reading of each clock is at or before any bound on every reading of it. -/
theorem Time.step_passed_le (ends : C → C → Bool) (t : Time C) (r : Reading C) (begins : Bool)
    (T : C → Int) (ht : ∀ c p, t.passed c = some p → p ≤ T c) (hr : r.ns ≤ T r.clock) :
    ∀ c p, (t.step ends r begins).passed c = some p → p ≤ T c := by
  intro c p hp
  simp only [Time.step] at hp
  split at hp
  · rename_i hc
    subst hc
    cases hq : t.passed r.clock with
    | none =>
      rw [hq] at hp
      simp only [bump, Option.some.injEq] at hp
      rw [← hp]
      exact hr
    | some q =>
      rw [hq] at hp
      simp only [bump, Option.some.injEq] at hp
      rw [← hp]
      exact max_le (ht _ q hq) hr
  · exact ht c p hp

/-- **A run's beginning ends no clock the tape has not read.** A clock no record has read, and
none has ended, is not ended by the beginning of a run on any clock: it may be a later boot's, so
an act whose deadline is on it is admissible at its first record. -/
theorem begin_ends_no_unread_clock (ends : C → C → Bool) (t : Time C) (r : Reading C)
    (begins : Bool) (c : C) (hunread : t.passed c = none) (hlive : t.ended c = false) :
    (t.step ends r begins).ended c = false := by
  simp [Time.step, hunread, hlive]

/-! ## 3. The desk's own records -/

/-- The act a record is about, where it is about one. -/
def DeskRecord.about : DeskRecord C K → Option Digest
  | .instruction id _ _ _ => some id
  | .tie id => some id
  | .attempt id _ => some id
  | .withhold id => some id
  | .holding _ => none
  | .outcome id _ => some id
  | .began => none
  | .other => none

/-- Whether a record begins a run. -/
def DeskRecord.begins : DeskRecord C K → Bool
  | .began => true
  | .instruction _ _ _ _ => false
  | .tie _ => false
  | .attempt _ _ => false
  | .withhold _ => false
  | .holding _ => false
  | .outcome _ _ => false
  | .other => false

/-- The key a record states its writer holds, where it is a holding. -/
def DeskRecord.held : DeskRecord C K → Option K
  | .holding k => some k
  | .instruction _ _ _ _ => none
  | .tie _ => none
  | .attempt _ _ => none
  | .withhold _ => none
  | .outcome _ _ => none
  | .began => none
  | .other => none

/-- Whether an act's effect is closed: nothing more of it can reach the origin. An admitted act no
tie reached is closed once its deadline is over; eligible and attempted acts are open until the
origin settles them. -/
def Standing.closed : Standing → Bool
  | .admitted => true
  | .refused => true
  | .spent => true
  | .withheld => true
  | .settled => true
  | .eligible => false
  | .attempted => false

def ActLog.empty : ActLog C R K := ⟨Time.empty, none, fun _ => none, []⟩

/-- Whether nothing can change what an act's entry says: its effect is closed, or its effect does
not outlive its sending and the run that tied it is not the current one, so no use of its right
can still be stated. -/
def Entry.done (current : Option R) (e : Entry C R) : Bool :=
  e.standing.closed || (!e.lasting && decide (e.tiedBy ≠ current))

/-! ## 4. The fold -/

/-- What an origin's record does to an act whose effect may have reached it. -/
def settledBy (terminal : Bool) : Standing :=
  if terminal then .settled else .attempted

/-- What the right's use by entering the write makes of an act: open where its effect outlives its
sending, and settled where it does not. -/
def usedBy (lasting : Bool) : Standing :=
  if lasting then .attempted else .settled

theorem usedBy_ne_admitted (b : Bool) : usedBy b ≠ .admitted := by
  cases b <;> simp [usedBy]

theorem usedBy_used (b : Bool) :
    usedBy b = .attempted ∨ usedBy b = .withheld ∨ usedBy b = .settled := by
  cases b <;> simp [usedBy]

/-- What a record does to the one act it is about, given that act as the log holds it, what the
prefix proves of time with the record's own reading, that reading, and the run that wrote it. -/
def judgeOne (t : Time C) (reading : Reading C) (writer : R) (cur : Option (Entry C R)) :
    DeskRecord C K → Option (Entry C R)
  | .instruction _ d ok lasting =>
    match cur with
    | some e => some e
    | none =>
      if (decide (d.clock ≠ reading.clock) || t.over d) = true then none
      else some ⟨d, if ok then .admitted else .refused, none, none, lasting⟩
  | .tie _ =>
    match cur with
    | some e =>
      if e.standing = .admitted then
        some ⟨e.deadline, if reading.within e.deadline then .eligible else .spent, some writer,
          some reading.ns, e.lasting⟩
      else some e
    | none => none
  | .attempt _ _ =>
    match cur with
    | some e =>
      if e.standing = .eligible ∧ e.tiedBy = some writer then
        some ⟨e.deadline, usedBy e.lasting, e.tiedBy, e.tiedAt, e.lasting⟩
      else some e
    | none => none
  | .withhold _ =>
    match cur with
    | some e =>
      if e.standing = .eligible ∧ e.tiedBy = some writer then
        some ⟨e.deadline, .withheld, e.tiedBy, e.tiedAt, e.lasting⟩
      else some e
    | none => none
  | .outcome _ terminal =>
    match cur with
    | some e =>
      if e.standing = .eligible ∨ e.standing = .attempted then
        some ⟨e.deadline, settledBy terminal, e.tiedBy, e.tiedAt, e.lasting⟩
      else some e
    | none => none
  | .holding _ => cur
  | .began => cur
  | .other => cur

theorem judgeOne_attempt_of (t : Time C) (reading : Reading C) (writer : R) (e : Entry C R)
    (id : Digest) (before : Int) (hu : e.standing = .eligible ∧ e.tiedBy = some writer) :
    judgeOne t reading writer (some e) (.attempt id before : DeskRecord C K) =
      some ⟨e.deadline, usedBy e.lasting, e.tiedBy, e.tiedAt, e.lasting⟩ := by
  show (if e.standing = .eligible ∧ e.tiedBy = some writer then
    some ⟨e.deadline, usedBy e.lasting, e.tiedBy, e.tiedAt, e.lasting⟩ else some e) = _
  split
  · rfl
  · rename_i h
    exact absurd hu h

theorem judgeOne_attempt_not (t : Time C) (reading : Reading C) (writer : R) (e : Entry C R)
    (id : Digest) (before : Int) (hu : ¬ (e.standing = .eligible ∧ e.tiedBy = some writer)) :
    judgeOne t reading writer (some e) (.attempt id before : DeskRecord C K) = some e := by
  show (if e.standing = .eligible ∧ e.tiedBy = some writer then
    some ⟨e.deadline, usedBy e.lasting, e.tiedBy, e.tiedAt, e.lasting⟩ else some e) = some e
  split
  · rename_i h
    exact absurd h hu
  · rfl

theorem judgeOne_withhold_of (t : Time C) (reading : Reading C) (writer : R) (e : Entry C R)
    (id : Digest) (hu : e.standing = .eligible ∧ e.tiedBy = some writer) :
    judgeOne t reading writer (some e) (.withhold id : DeskRecord C K) =
      some ⟨e.deadline, .withheld, e.tiedBy, e.tiedAt, e.lasting⟩ := by
  show (if e.standing = .eligible ∧ e.tiedBy = some writer then
    some ⟨e.deadline, .withheld, e.tiedBy, e.tiedAt, e.lasting⟩ else some e) = _
  split
  · rfl
  · rename_i h
    exact absurd hu h

theorem judgeOne_withhold_not (t : Time C) (reading : Reading C) (writer : R) (e : Entry C R)
    (id : Digest) (hu : ¬ (e.standing = .eligible ∧ e.tiedBy = some writer)) :
    judgeOne t reading writer (some e) (.withhold id : DeskRecord C K) = some e := by
  show (if e.standing = .eligible ∧ e.tiedBy = some writer then
    some ⟨e.deadline, .withheld, e.tiedBy, e.tiedAt, e.lasting⟩ else some e) = some e
  split
  · rename_i h
    exact absurd h hu
  · rfl

/-- What the log keeps of an act once a record's reading is applied: an act whose deadline the tape
proves over, and whose entry nothing can change, is read by no law, and goes. -/
def retainOne (t : Time C) (current : Option R) : Option (Entry C R) → Option (Entry C R)
  | some e => if (t.over e.deadline && e.done current) = true then none else some e
  | none => none

omit [DecidableEq C] in
theorem retainOne_drop (t : Time C) (current : Option R) (e : Entry C R)
    (h : (t.over e.deadline && e.done current) = true) :
    retainOne t current (some e) = none := by
  show (if (t.over e.deadline && e.done current) = true then none else some e) = none
  split
  · rfl
  · rename_i hc
    exact absurd h hc

omit [DecidableEq C] in
theorem retainOne_keep (t : Time C) (current : Option R) (e : Entry C R)
    (h : ¬ (t.over e.deadline && e.done current) = true) :
    retainOne t current (some e) = some e := by
  show (if (t.over e.deadline && e.done current) = true then none else some e) = some e
  split
  · rename_i hc
    exact absurd hc h
  · rfl

/-- What the prefix proves of time with one more record. -/
def ActLog.timeWith (ends : C → C → Bool) (log : ActLog C R K) (r : Placed C R K) : Time C :=
  log.time.step ends r.reading r.record.begins

/-- The act `id` as a record judges it, before the record's reading closes anything. -/
def ActLog.judged (ends : C → C → Bool) (log : ActLog C R K) (r : Placed C R K) (id : Digest) :
    Option (Entry C R) :=
  if r.record.about = some id then
    judgeOne (log.timeWith ends r) r.reading r.writer (log.acts id) r.record
  else log.acts id

/-- The run that can still use a right once a record is applied: the run that wrote it. Any record
of another run proves every earlier run over. -/
def ActLog.currentWith (_log : ActLog C R K) (r : Placed C R K) : Option R :=
  some r.writer

/-- Each scope each run carries once a record is applied: the record's writer carries the scope it
states it carries, beside what every run carried before. -/
def ActLog.holdsWith (log : ActLog C R K) (r : Placed C R K) : List (R × K) :=
  match r.record.held with
  | some k => (r.writer, k) :: log.holds
  | none => log.holds

/-- The log with one more record. -/
def ActLog.step (ends : C → C → Bool) (log : ActLog C R K) (r : Placed C R K) : ActLog C R K where
  time := log.timeWith ends r
  current := log.currentWith r
  acts := fun id => retainOne (log.timeWith ends r) (log.currentWith r) (log.judged ends r id)
  holds := log.holdsWith r

/-- The log of a prefix of the tape. -/
def ActLog.after (ends : C → C → Bool) (tape : List (Placed C R K)) : ActLog C R K :=
  tape.foldl (ActLog.step ends) ActLog.empty

/-! ## 5. What a record makes eligible, expires, uses and settles -/

/-- A tie that makes its act eligible. -/
def ActLog.EligibleAt (log : ActLog C R K) (r : Placed C R K) (id : Digest) : Prop :=
  ∃ e, log.acts id = some e ∧ e.standing = .admitted ∧ r.record = .tie id ∧
    r.reading.within e.deadline = true

/-- A record that proves the deadline of an admitted act over before any tie reached it. -/
def ActLog.ExpiresAt (ends : C → C → Bool) (log : ActLog C R K) (r : Placed C R K) (id : Digest) :
    Prop :=
  ∃ e, log.judged ends r id = some e ∧ e.standing = .admitted ∧
    (log.timeWith ends r).over e.deadline = true

/-- A record that uses an eligible act's right: an attempt, or a withhold, by the run that tied
it. -/
def ActLog.UsedAt (log : ActLog C R K) (r : Placed C R K) (id : Digest) : Prop :=
  ∃ e, log.acts id = some e ∧ e.standing = .eligible ∧ e.tiedBy = some r.writer ∧
    ((∃ s, r.record = .attempt id s) ∨ r.record = .withhold id)

/-- An attempt the right's use permitted: by the tying run, at a reading after its last wait that
is at or after the tie's own reading and within the deadline, of an act whose scope (`keyOf`: its
origin and the key it goes under or none, which the identity fixes, since the bytes it is the digest
of state the act) the tying run has stated it carries. -/
def ActLog.PermittedAt (keyOf : Digest → K) (log : ActLog C R K) (r : Placed C R K)
    (id : Digest) : Prop :=
  ∃ e before tie, log.acts id = some e ∧ e.standing = .eligible ∧ e.tiedBy = some r.writer ∧
    e.tiedAt = some tie ∧ r.record = .attempt id before ∧ tie ≤ before ∧
    (⟨r.reading.clock, before⟩ : Reading C).within e.deadline = true ∧
    (r.writer, keyOf id) ∈ log.holds

/-- Every instruction of `id` among these records states deadline `d`: an identity is the digest of
bytes that state the deadline. -/
def DeadlineOf (tape : List (Placed C R K)) (id : Digest) (d : Deadline C) : Prop :=
  ∀ r ∈ tape, ∀ d' ok ls, r.record = .instruction id d' ok ls → d' = d

/-! ## 6. The act can never await a tie again -/

/-- `id`'s act is past awaiting a tie: the log holds it in another standing, or dropped it once the
tape proved its deadline over. -/
def NeverAwaits (t : Time C) (v : Option (Entry C R)) (d : Deadline C) : Prop :=
  (∃ e, v = some e ∧ e.deadline = d ∧ e.standing ≠ .admitted) ∨
  (v = none ∧ t.over d = true)

theorem judged_neverAwaits (ends : C → C → Bool) (log : ActLog C R K) (r : Placed C R K)
    (id : Digest) (d : Deadline C)
    (hd : ∀ d' ok ls, r.record = .instruction id d' ok ls → d' = d)
    (h : NeverAwaits log.time (log.acts id) d) :
    NeverAwaits (log.timeWith ends r) (log.judged ends r id) d := by
  have hmono : ∀ x, log.time.over x = true → (log.timeWith ends r).over x = true :=
    fun x hx => Time.over_step ends log.time r.reading r.record.begins x hx
  unfold ActLog.judged
  split
  · rename_i habout
    rcases h with ⟨e, he, hed, hes⟩ | ⟨hn, hp⟩
    · rw [he]
      cases hrec : r.record with
      | instruction id' d' ok ls =>
        exact Or.inl ⟨e, by simp [judgeOne], hed, hes⟩
      | tie id' =>
        exact Or.inl ⟨e, by simp [judgeOne, hes], hed, hes⟩
      | attempt id' s₁ =>
        by_cases hu : e.standing = .eligible ∧ e.tiedBy = some r.writer
        · exact Or.inl ⟨⟨e.deadline, usedBy e.lasting, e.tiedBy, e.tiedAt, e.lasting⟩,
            judgeOne_attempt_of _ _ _ _ _ _ hu, hed, usedBy_ne_admitted _⟩
        · exact Or.inl ⟨e, judgeOne_attempt_not _ _ _ _ _ _ hu, hed, hes⟩
      | withhold id' =>
        by_cases hu : e.standing = .eligible ∧ e.tiedBy = some r.writer
        · exact Or.inl ⟨⟨e.deadline, .withheld, e.tiedBy, e.tiedAt, e.lasting⟩,
            judgeOne_withhold_of _ _ _ _ _ hu, hed, by simp⟩
        · exact Or.inl ⟨e, judgeOne_withhold_not _ _ _ _ _ hu, hed, hes⟩
      | outcome id' terminal =>
        by_cases hopen : e.standing = .eligible ∨ e.standing = .attempted
        · refine Or.inl ⟨⟨e.deadline, settledBy terminal, e.tiedBy, e.tiedAt, e.lasting⟩,
            by simp [judgeOne, hopen], hed, ?_⟩
          cases terminal <;> simp [settledBy]
        · exact Or.inl ⟨e, by simp [judgeOne, hopen], hed, hes⟩
      | holding k =>
        exact Or.inl ⟨e, by simp [judgeOne], hed, hes⟩
      | began =>
        exact Or.inl ⟨e, by simp [judgeOne], hed, hes⟩
      | other =>
        exact Or.inl ⟨e, by simp [judgeOne], hed, hes⟩
    · rw [hn]
      refine Or.inr ⟨?_, hmono d hp⟩
      cases hrec : r.record with
      | instruction id' d' ok ls =>
        rw [hrec] at habout
        simp only [DeskRecord.about, Option.some.injEq] at habout
        subst habout
        have hdd := hd d' ok ls hrec
        subst hdd
        have hover := hmono d' hp
        simp [judgeOne, hover]
      | tie id' => simp [judgeOne]
      | attempt id' s₁ => simp [judgeOne]
      | withhold id' => simp [judgeOne]
      | outcome id' terminal => simp [judgeOne]
      | holding k => simp [judgeOne]
      | began => simp [judgeOne]
      | other => simp [judgeOne]
  · rcases h with ⟨e, he, hed, hes⟩ | ⟨hn, hp⟩
    · exact Or.inl ⟨e, he, hed, hes⟩
    · exact Or.inr ⟨hn, hmono d hp⟩

theorem step_neverAwaits (ends : C → C → Bool) (log : ActLog C R K) (r : Placed C R K)
    (id : Digest) (d : Deadline C)
    (hd : ∀ d' ok ls, r.record = .instruction id d' ok ls → d' = d)
    (h : NeverAwaits log.time (log.acts id) d) :
    NeverAwaits (log.step ends r).time ((log.step ends r).acts id) d := by
  have hj := judged_neverAwaits ends log r id d hd h
  show NeverAwaits (log.timeWith ends r)
    (retainOne (log.timeWith ends r) (log.currentWith r) (log.judged ends r id)) d
  rcases hj with ⟨e, he, hed, hes⟩ | ⟨hn, hp⟩
  · rw [he]
    by_cases hdrop : ((log.timeWith ends r).over e.deadline && e.done (log.currentWith r)) = true
    · rw [retainOne_drop _ _ e hdrop]
      simp only [Bool.and_eq_true] at hdrop
      refine Or.inr ⟨rfl, ?_⟩
      rw [← hed]
      exact hdrop.1
    · rw [retainOne_keep _ _ e hdrop]
      exact Or.inl ⟨e, rfl, hed, hes⟩
  · rw [hn]
    exact Or.inr ⟨rfl, hp⟩

theorem foldl_neverAwaits (ends : C → C → Bool) (id : Digest) (d : Deadline C) :
    ∀ (mid : List (Placed C R K)) (log : ActLog C R K), DeadlineOf mid id d →
      NeverAwaits log.time (log.acts id) d →
      NeverAwaits (mid.foldl (ActLog.step ends) log).time
        ((mid.foldl (ActLog.step ends) log).acts id) d
  | [], _, _, h => h
  | x :: rest, log, hd, h =>
    foldl_neverAwaits ends id d rest (log.step ends x)
      (fun y hy => hd y (List.mem_cons_of_mem _ hy))
      (step_neverAwaits ends log x id d (hd x List.mem_cons_self) h)

theorem eligibleAt_neverAwaits (ends : C → C → Bool) (log : ActLog C R K) (r : Placed C R K)
    (id : Digest) (e : Entry C R) (he : log.acts id = some e) (h : log.EligibleAt r id) :
    NeverAwaits (log.step ends r).time ((log.step ends r).acts id) e.deadline := by
  obtain ⟨e', he', hadm, hrec, hwithin⟩ := h
  rw [he] at he'
  cases he'
  have hjudged : log.judged ends r id =
      some ⟨e.deadline, .eligible, some r.writer, some r.reading.ns, e.lasting⟩ := by
    unfold ActLog.judged
    rw [hrec]
    simp [DeskRecord.about, judgeOne, he, hadm, hwithin]
  show NeverAwaits (log.timeWith ends r)
    (retainOne (log.timeWith ends r) (log.currentWith r) (log.judged ends r id)) e.deadline
  rw [hjudged]
  by_cases hdrop : ((log.timeWith ends r).over e.deadline &&
      (⟨e.deadline, .eligible, some r.writer, some r.reading.ns, e.lasting⟩ : Entry C R).done (log.currentWith r))
      = true
  · rw [retainOne_drop _ _ ⟨e.deadline, .eligible, some r.writer, some r.reading.ns, e.lasting⟩ hdrop]
    simp only [Bool.and_eq_true] at hdrop
    exact Or.inr ⟨rfl, hdrop.1⟩
  · rw [retainOne_keep _ _ ⟨e.deadline, .eligible, some r.writer, some r.reading.ns, e.lasting⟩ hdrop]
    exact Or.inl ⟨⟨e.deadline, .eligible, some r.writer, some r.reading.ns, e.lasting⟩, rfl, rfl, by simp⟩

theorem expiresAt_neverAwaits (ends : C → C → Bool) (log : ActLog C R K) (r : Placed C R K)
    (id : Digest) (e : Entry C R) (hj : log.judged ends r id = some e)
    (hadm : e.standing = .admitted) (hp : (log.timeWith ends r).over e.deadline = true) :
    NeverAwaits (log.step ends r).time ((log.step ends r).acts id) e.deadline := by
  refine Or.inr ⟨?_, hp⟩
  show retainOne (log.timeWith ends r) (log.currentWith r) (log.judged ends r id) = none
  rw [hj]
  exact retainOne_drop _ _ _ (by simp [hp, hadm, Entry.done, Standing.closed])

omit [DecidableEq R] in
theorem not_eligibleAt_of_neverAwaits (log : ActLog C R K) (r : Placed C R K) (id : Digest)
    (d : Deadline C) (h : NeverAwaits log.time (log.acts id) d) :
    ¬ log.EligibleAt r id := by
  rintro ⟨e, he, hadm, _, _⟩
  rcases h with ⟨e', he', _, hes⟩ | ⟨hn, _⟩
  · rw [he] at he'
    cases he'
    exact hes hadm
  · rw [he] at hn
    cases hn

theorem not_expiresAt_of_neverAwaits (ends : C → C → Bool) (log : ActLog C R K) (r : Placed C R K)
    (id : Digest) (d : Deadline C)
    (hd : ∀ d' ok ls, r.record = .instruction id d' ok ls → d' = d)
    (h : NeverAwaits log.time (log.acts id) d) :
    ¬ log.ExpiresAt ends r id := by
  rintro ⟨e, he, hadm, _⟩
  rcases judged_neverAwaits ends log r id d hd h with ⟨e', he', _, hes⟩ | ⟨hn, _⟩
  · rw [he] at he'
    cases he'
    exact hes hadm
  · rw [he] at hn
    cases hn

/-! ## 7. Eligibility and expiry -/

/-- The log after a record, then more records, is the fold of the more from the log after the
record. -/
theorem after_append_cons (ends : C → C → Bool) (pre mid : List (Placed C R K)) (r : Placed C R K) :
    ActLog.after ends (pre ++ r :: mid) =
      mid.foldl (ActLog.step ends) ((ActLog.after ends pre).step ends r) := by
  simp [ActLog.after, List.foldl_append]

/-- **An act is made eligible at most once.** Once a tie has made an act eligible, no later tie
does, whatever records follow, since every instruction of the act states its deadline. -/
theorem eligible_at_most_once (ends : C → C → Bool) (pre mid : List (Placed C R K))
    (r r' : Placed C R K) (id : Digest) (e : Entry C R)
    (he : (ActLog.after ends pre).acts id = some e) (hd : DeadlineOf mid id e.deadline)
    (h : (ActLog.after ends pre).EligibleAt r id) :
    ¬ (ActLog.after ends (pre ++ r :: mid)).EligibleAt r' id := by
  rw [after_append_cons]
  exact not_eligibleAt_of_neverAwaits _ r' id e.deadline
    (foldl_neverAwaits ends id e.deadline mid _ hd (eligibleAt_neverAwaits ends _ r id e he h))

/-- **An eligible act never expires.** -/
theorem eligible_never_expires (ends : C → C → Bool) (pre mid : List (Placed C R K))
    (r r' : Placed C R K) (id : Digest) (e : Entry C R)
    (he : (ActLog.after ends pre).acts id = some e) (hd : DeadlineOf (mid ++ [r']) id e.deadline)
    (h : (ActLog.after ends pre).EligibleAt r id) :
    ¬ (ActLog.after ends (pre ++ r :: mid)).ExpiresAt ends r' id := by
  rw [after_append_cons]
  have hmid : DeadlineOf mid id e.deadline :=
    fun x hx => hd x (List.mem_append_left _ hx)
  exact not_expiresAt_of_neverAwaits ends _ r' id e.deadline
    (fun d' ok ls hrec => hd r' (List.mem_append_right _ List.mem_cons_self) d' ok ls hrec)
    (foldl_neverAwaits ends id e.deadline mid _ hmid (eligibleAt_neverAwaits ends _ r id e he h))

/-- **An expired act is never made eligible.** Once a record has proved an untied act's deadline
over, no tie makes it eligible: the desk that reads the expiry and instructs again cannot have two
acts on the wire. -/
theorem expired_never_eligible (ends : C → C → Bool) (pre mid : List (Placed C R K))
    (r r' : Placed C R K) (id : Digest) (e : Entry C R)
    (hj : (ActLog.after ends pre).judged ends r id = some e) (hadm : e.standing = .admitted)
    (hp : ((ActLog.after ends pre).timeWith ends r).over e.deadline = true)
    (hd : DeadlineOf mid id e.deadline) :
    ¬ (ActLog.after ends (pre ++ r :: mid)).EligibleAt r' id := by
  rw [after_append_cons]
  exact not_eligibleAt_of_neverAwaits _ r' id e.deadline
    (foldl_neverAwaits ends id e.deadline mid _ hd
      (expiresAt_neverAwaits ends _ r id e hj hadm hp))

/-! ## 8. One use of the right, by the run that tied the act -/

/-- `id`'s right is used: the log holds the act attempted, withheld or settled, or dropped it once
its deadline was over. -/
def RightUsed (t : Time C) (v : Option (Entry C R)) (d : Deadline C) : Prop :=
  (∃ e, v = some e ∧ e.deadline = d ∧
    (e.standing = .attempted ∨ e.standing = .withheld ∨ e.standing = .settled)) ∨
  (v = none ∧ t.over d = true)

theorem step_rightUsed (ends : C → C → Bool) (log : ActLog C R K) (r : Placed C R K) (id : Digest)
    (d : Deadline C) (hd : ∀ d' ok ls, r.record = .instruction id d' ok ls → d' = d)
    (h : RightUsed log.time (log.acts id) d) :
    RightUsed (log.step ends r).time ((log.step ends r).acts id) d := by
  have hmono : ∀ x, log.time.over x = true → (log.timeWith ends r).over x = true :=
    fun x hx => Time.over_step ends log.time r.reading r.record.begins x hx
  have hj : RightUsed (log.timeWith ends r) (log.judged ends r id) d := by
    unfold ActLog.judged
    split
    · rename_i habout
      rcases h with ⟨e, he, hed, hes⟩ | ⟨hn, hp⟩
      · rw [he]
        have hnadm : e.standing ≠ .admitted := by
          rcases hes with hes | hes | hes <;> rw [hes] <;> decide
        have hnel : e.standing ≠ .eligible := by
          rcases hes with hes | hes | hes <;> rw [hes] <;> decide
        have hnu : ¬ (e.standing = .eligible ∧ e.tiedBy = some r.writer) :=
          fun hu => hnel hu.1
        cases hrec : r.record with
        | instruction id' d' ok ls => exact Or.inl ⟨e, by simp [judgeOne], hed, hes⟩
        | tie id' => exact Or.inl ⟨e, by simp [judgeOne, hnadm], hed, hes⟩
        | attempt id' s₁ =>
          exact Or.inl ⟨e, judgeOne_attempt_not _ _ _ _ _ _ hnu, hed, hes⟩
        | withhold id' =>
          exact Or.inl ⟨e, judgeOne_withhold_not _ _ _ _ _ hnu, hed, hes⟩
        | outcome id' terminal =>
          by_cases hatt : e.standing = .attempted
          · refine Or.inl ⟨⟨e.deadline, settledBy terminal, e.tiedBy, e.tiedAt, e.lasting⟩,
              by simp [judgeOne, hatt], hed, ?_⟩
            cases terminal <;> simp [settledBy]
          · have hopen : ¬ (e.standing = .eligible ∨ e.standing = .attempted) := by
              rintro (h1 | h1)
              · exact hnel h1
              · exact hatt h1
            exact Or.inl ⟨e, by simp [judgeOne, hopen], hed, hes⟩
        | holding k => exact Or.inl ⟨e, by simp [judgeOne], hed, hes⟩
        | began => exact Or.inl ⟨e, by simp [judgeOne], hed, hes⟩
        | other => exact Or.inl ⟨e, by simp [judgeOne], hed, hes⟩
      · rw [hn]
        refine Or.inr ⟨?_, hmono d hp⟩
        cases hrec : r.record with
        | instruction id' d' ok ls =>
          rw [hrec] at habout
          simp only [DeskRecord.about, Option.some.injEq] at habout
          subst habout
          have hdd := hd d' ok ls hrec
          subst hdd
          have hover := hmono d' hp
          simp [judgeOne, hover]
        | tie id' => simp [judgeOne]
        | attempt id' s₁ => simp [judgeOne]
        | withhold id' => simp [judgeOne]
        | outcome id' terminal => simp [judgeOne]
        | holding k => simp [judgeOne]
        | began => simp [judgeOne]
        | other => simp [judgeOne]
    · rcases h with ⟨e, he, hed, hes⟩ | ⟨hn, hp⟩
      · exact Or.inl ⟨e, he, hed, hes⟩
      · exact Or.inr ⟨hn, hmono d hp⟩
  show RightUsed (log.timeWith ends r)
    (retainOne (log.timeWith ends r) (log.currentWith r) (log.judged ends r id)) d
  rcases hj with ⟨e, he, hed, hes⟩ | ⟨hn, hp⟩
  · rw [he]
    by_cases hdrop : ((log.timeWith ends r).over e.deadline && e.done (log.currentWith r)) = true
    · rw [retainOne_drop _ _ e hdrop]
      simp only [Bool.and_eq_true] at hdrop
      refine Or.inr ⟨rfl, ?_⟩
      rw [← hed]
      exact hdrop.1
    · rw [retainOne_keep _ _ e hdrop]
      exact Or.inl ⟨e, rfl, hed, hes⟩
  · rw [hn]
    exact Or.inr ⟨rfl, hp⟩

theorem foldl_rightUsed (ends : C → C → Bool) (id : Digest) (d : Deadline C) :
    ∀ (mid : List (Placed C R K)) (log : ActLog C R K), DeadlineOf mid id d →
      RightUsed log.time (log.acts id) d →
      RightUsed (mid.foldl (ActLog.step ends) log).time
        ((mid.foldl (ActLog.step ends) log).acts id) d
  | [], _, _, h => h
  | x :: rest, log, hd, h =>
    foldl_rightUsed ends id d rest (log.step ends x)
      (fun y hy => hd y (List.mem_cons_of_mem _ hy))
      (step_rightUsed ends log x id d (hd x List.mem_cons_self) h)

theorem usedAt_rightUsed (ends : C → C → Bool) (log : ActLog C R K) (r : Placed C R K) (id : Digest)
    (e : Entry C R) (he : log.acts id = some e) (h : log.UsedAt r id) :
    RightUsed (log.step ends r).time ((log.step ends r).acts id) e.deadline := by
  obtain ⟨e', he', hel, htied, huse⟩ := h
  rw [he] at he'
  cases he'
  have hj : log.judged ends r id = some ⟨e.deadline, usedBy e.lasting, e.tiedBy, e.tiedAt, e.lasting⟩ ∨
      log.judged ends r id = some ⟨e.deadline, .withheld, e.tiedBy, e.tiedAt, e.lasting⟩ := by
    unfold ActLog.judged
    split
    · rw [he]
      rcases huse with ⟨s₁, hrec⟩ | hrec
      · left
        rw [hrec]
        exact judgeOne_attempt_of _ _ _ _ _ _ ⟨hel, htied⟩
      · right
        rw [hrec]
        exact judgeOne_withhold_of _ _ _ _ _ ⟨hel, htied⟩
    · rename_i hnot
      rcases huse with ⟨s₁, hrec⟩ | hrec <;> simp [hrec, DeskRecord.about] at hnot
  have hjudged : ∃ st, (st = .attempted ∨ st = .withheld ∨ st = .settled) ∧
      log.judged ends r id = some ⟨e.deadline, st, e.tiedBy, e.tiedAt, e.lasting⟩ := by
    rcases hj with hj | hj
    · exact ⟨usedBy e.lasting, usedBy_used _, hj⟩
    · exact ⟨.withheld, Or.inr (Or.inl rfl), hj⟩
  obtain ⟨st, hst, hj'⟩ := hjudged
  show RightUsed (log.timeWith ends r)
    (retainOne (log.timeWith ends r) (log.currentWith r) (log.judged ends r id)) e.deadline
  rw [hj']
  by_cases hdrop : ((log.timeWith ends r).over e.deadline &&
      (⟨e.deadline, st, e.tiedBy, e.tiedAt, e.lasting⟩ : Entry C R).done (log.currentWith r)) = true
  · rw [retainOne_drop _ _ ⟨e.deadline, st, e.tiedBy, e.tiedAt, e.lasting⟩ hdrop]
    simp only [Bool.and_eq_true] at hdrop
    exact Or.inr ⟨rfl, hdrop.1⟩
  · rw [retainOne_keep _ _ ⟨e.deadline, st, e.tiedBy, e.tiedAt, e.lasting⟩ hdrop]
    exact Or.inl ⟨⟨e.deadline, st, e.tiedBy, e.tiedAt, e.lasting⟩, rfl, rfl, hst⟩

omit [DecidableEq C] [DecidableEq R] in
theorem not_usedAt_of_rightUsed (log : ActLog C R K) (r : Placed C R K) (id : Digest)
    (d : Deadline C) (h : RightUsed log.time (log.acts id) d) : ¬ log.UsedAt r id := by
  rintro ⟨e, he, hel, _, _⟩
  rcases h with ⟨e', he', _, hes⟩ | ⟨hn, _⟩
  · rw [he] at he'
    cases he'
    rcases hes with hes | hes | hes <;> rw [hes] at hel <;> cases hel
  · rw [he] at hn
    cases hn

/-- **The right is used at most once.** Once an act's right has been used, by an attempt or a
withhold, the fold accepts no other use of it, whatever records follow. -/
theorem right_used_at_most_once (ends : C → C → Bool) (pre mid : List (Placed C R K))
    (r r' : Placed C R K) (id : Digest) (e : Entry C R)
    (he : (ActLog.after ends pre).acts id = some e) (hd : DeadlineOf mid id e.deadline)
    (h : (ActLog.after ends pre).UsedAt r id) :
    ¬ (ActLog.after ends (pre ++ r :: mid)).UsedAt r' id := by
  rw [after_append_cons]
  exact not_usedAt_of_rightUsed _ r' id e.deadline
    (foldl_rightUsed ends id e.deadline mid _ hd (usedAt_rightUsed ends _ r id e he h))

/-- **A withheld act contributes no external exposure.** Where the tying run has stated that the
act's attempt was ruled out before transport entry, the fold accepts no attempt of it afterwards,
and the act's effect is closed. -/
theorem withheld_never_attempted (ends : C → C → Bool) (pre mid : List (Placed C R K))
    (r r' : Placed C R K) (id : Digest) (e : Entry C R)
    (he : (ActLog.after ends pre).acts id = some e) (hel : e.standing = .eligible)
    (htied : e.tiedBy = some r.writer) (hw : r.record = .withhold id)
    (hd : DeadlineOf mid id e.deadline) :
    ¬ (ActLog.after ends (pre ++ r :: mid)).UsedAt r' id :=
  right_used_at_most_once ends pre mid r r' id e he hd ⟨e, he, hel, htied, Or.inr hw⟩

/-- **A use counts only from the run that tied the act.** An attempt or a withhold stated by any
other run changes nothing: that run held no right of the act, so its statement is no evidence of
what became of the tying run's write, and an eligible act's effect stays open until the origin
settles it. -/
theorem use_by_another_run_changes_nothing (ends : C → C → Bool) (log : ActLog C R K)
    (r : Placed C R K) (id : Digest) (e : Entry C R) (he : log.acts id = some e)
    (hother : e.tiedBy ≠ some r.writer)
    (huse : (∃ s, r.record = .attempt id s) ∨ r.record = .withhold id) :
    log.judged ends r id = some e := by
  have hu : ¬ (e.standing = .eligible ∧ e.tiedBy = some r.writer) := fun h => hother h.2
  unfold ActLog.judged
  split
  · rw [he]
    rcases huse with ⟨s, hrec⟩ | hrec
    · rw [hrec]
      exact judgeOne_attempt_not _ _ _ _ _ _ hu
    · rw [hrec]
      exact judgeOne_withhold_not _ _ _ _ _ hu
  · exact he

/-! ## 9. An open effect until the origin settles it -/

/-- **An open effect is kept until the origin settles it.** Across records none of which is a
record of the origin's that its protocol terms make terminal for the act, the log keeps an
attempted act whose effect outlives its sending attempted. -/
theorem attempted_kept_until_settled (ends : C → C → Bool) (id : Digest) (e : Entry C R)
    (hatt : e.standing = .attempted) (hlast : e.lasting = true) :
    ∀ (mid : List (Placed C R K)) (log : ActLog C R K), (∀ x ∈ mid, x.record ≠ .outcome id true) →
      log.acts id = some e → (mid.foldl (ActLog.step ends) log).acts id = some e
  | [], _, _, h => h
  | x :: rest, log, hno, h => by
    apply attempted_kept_until_settled ends id e hatt hlast rest (log.step ends x)
      (fun y hy => hno y (List.mem_cons_of_mem _ hy))
    show retainOne (log.timeWith ends x) (log.currentWith x) (log.judged ends x id) = some e
    have hx := hno x List.mem_cons_self
    have hnu : ¬ (e.standing = .eligible ∧ e.tiedBy = some x.writer) := by
      rintro ⟨hel, _⟩
      rw [hatt] at hel
      cases hel
    have hj : log.judged ends x id = some e := by
      unfold ActLog.judged
      split
      · rename_i habout
        rw [h]
        cases hrec : x.record with
        | instruction _ _ _ _ => simp [judgeOne]
        | tie _ => simp [judgeOne, hatt]
        | attempt _ _ => exact judgeOne_attempt_not _ _ _ _ _ _ hnu
        | withhold _ => exact judgeOne_withhold_not _ _ _ _ _ hnu
        | outcome id' terminal =>
          rw [hrec] at habout
          simp only [DeskRecord.about, Option.some.injEq] at habout
          subst habout
          cases terminal with
          | true => exact absurd hrec hx
          | false =>
            cases e with
            | mk dl st tb ta ls =>
              simp only at hatt
              subst hatt
              simp [judgeOne, settledBy]
        | holding _ => simp [judgeOne]
        | began => simp [judgeOne]
        | other => simp [judgeOne]
      · exact h
    rw [hj]
    exact retainOne_keep _ _ _ (by simp [Entry.done, hatt, hlast, Standing.closed])

/-- **A terminal record of the origin's settles an open effect.** It closes the act, which the log
then keeps only until the tape proves its deadline over. -/
theorem terminal_outcome_settles (ends : C → C → Bool) (log : ActLog C R K) (r : Placed C R K)
    (id : Digest) (e : Entry C R) (he : log.acts id = some e)
    (hopen : e.standing = .eligible ∨ e.standing = .attempted)
    (hrec : r.record = .outcome id true) :
    log.judged ends r id = some ⟨e.deadline, .settled, e.tiedBy, e.tiedAt, e.lasting⟩ := by
  unfold ActLog.judged
  rw [hrec]
  simp [DeskRecord.about, judgeOne, he, hopen, settledBy]

/-- **An act whose effect does not outlive its sending is settled by its use.** An act that only
asks its origin for information leaves nothing of its effect there once it is sent: its attempt by
the run that tied it settles it, so it is closed, and the log keeps it only until the tape proves
its deadline over (`kept_closed_is_live`). -/
theorem use_settles_an_act_that_does_not_last (ends : C → C → Bool) (log : ActLog C R K)
    (r : Placed C R K) (id : Digest) (e : Entry C R) (he : log.acts id = some e)
    (hel : e.standing = .eligible) (htied : e.tiedBy = some r.writer) (hlast : e.lasting = false)
    (before : Int) (hrec : r.record = .attempt id before) :
    log.judged ends r id = some ⟨e.deadline, .settled, e.tiedBy, e.tiedAt, false⟩ := by
  have hj : judgeOne (log.timeWith ends r) r.reading r.writer (log.acts id)
      (.attempt id before : DeskRecord C K) = some ⟨e.deadline, .settled, e.tiedBy, e.tiedAt, false⟩ := by
    rw [he, judgeOne_attempt_of _ _ _ _ _ _ ⟨hel, htied⟩, hlast]
    simp [usedBy]
  unfold ActLog.judged
  rw [hrec]
  simp [DeskRecord.about, hj]

/-- **An act whose effect outlives its sending is left open by its use**, until a record of the
origin's that its protocol's terms make terminal settles it (`attempted_kept_until_settled`). -/
theorem use_leaves_open_an_act_that_lasts (ends : C → C → Bool) (log : ActLog C R K)
    (r : Placed C R K) (id : Digest) (e : Entry C R) (he : log.acts id = some e)
    (hel : e.standing = .eligible) (htied : e.tiedBy = some r.writer) (hlast : e.lasting = true)
    (before : Int) (hrec : r.record = .attempt id before) :
    log.judged ends r id = some ⟨e.deadline, .attempted, e.tiedBy, e.tiedAt, true⟩ := by
  have hj : judgeOne (log.timeWith ends r) r.reading r.writer (log.acts id)
      (.attempt id before : DeskRecord C K) = some ⟨e.deadline, .attempted, e.tiedBy, e.tiedAt, true⟩ := by
    rw [he, judgeOne_attempt_of _ _ _ _ _ _ ⟨hel, htied⟩, hlast]
    simp [usedBy]
  unfold ActLog.judged
  rw [hrec]
  simp [DeskRecord.about, hj]

/-- **An act whose effect does not outlive its sending goes once its deadline is over and its tying
run can no longer use its right.** The right dies with the run that tied the act, and a record of
another run proves that run over, since a tape's runs are successive. So a run that dies between
its tie and its statement of the use leaves nothing behind: the act goes at its deadline, or at
the successor's first record where that comes later. -/
theorem act_that_does_not_last_goes (ends : C → C → Bool) (log : ActLog C R K) (r : Placed C R K)
    (id : Digest) (e : Entry C R) (hj : log.judged ends r id = some e)
    (hlast : e.lasting = false) (hrun : e.tiedBy ≠ log.currentWith r)
    (hover : (log.timeWith ends r).over e.deadline = true) :
    (log.step ends r).acts id = none := by
  show retainOne (log.timeWith ends r) (log.currentWith r) (log.judged ends r id) = none
  rw [hj]
  exact retainOne_drop _ _ _ (by simp [Entry.done, hlast, hrun, hover])

/-- **While its tying run lives, an eligible act keeps its place for that run's use.** An eligible
act tied by the run that wrote the latest record is kept, whatever its deadline, so that run's
statement of its use finds it though other records have proved the deadline over before the
statement is placed. -/
theorem tying_run_finds_its_act (ends : C → C → Bool) (log : ActLog C R K) (r : Placed C R K)
    (id : Digest) (e : Entry C R) (hj : log.judged ends r id = some e)
    (hel : e.standing = .eligible) (hrun : e.tiedBy = log.currentWith r) :
    (log.step ends r).acts id = some e := by
  show retainOne (log.timeWith ends r) (log.currentWith r) (log.judged ends r id) = some e
  rw [hj]
  exact retainOne_keep _ _ _ (by simp [Entry.done, hel, hrun, Standing.closed])

/-! ## 10. Time -/

/-- What a prefix proves of each clock's reading is at or before any bound on every reading of that
clock in it. -/
theorem time_passed_le (ends : C → C → Bool) (T : C → Int) :
    ∀ (tape : List (Placed C R K)) (log : ActLog C R K),
      (∀ c p, log.time.passed c = some p → p ≤ T c) →
      (∀ x ∈ tape, x.reading.ns ≤ T x.reading.clock) →
      ∀ c p, (tape.foldl (ActLog.step ends) log).time.passed c = some p → p ≤ T c
  | [], _, hlog, _ => hlog
  | x :: rest, log, hlog, hread =>
    time_passed_le ends T rest (log.step ends x)
      (Time.step_passed_le ends log.time x.reading x.record.begins T hlog
        (hread x List.mem_cons_self))
      (fun y hy => hread y (List.mem_cons_of_mem _ hy))

/-- **Expiry is sound.** Where a record expires an act, the act's clock had truly read past its
deadline when the record was placed, or the beginning of a run on a later boot had proved the clock
ended. `T c` is clock `c`'s value when the record was placed: at or after every reading of it on the
prefix, since each was taken before its record was placed and the clock is never set back. -/
theorem expiry_is_sound (ends : C → C → Bool) (pre : List (Placed C R K)) (r : Placed C R K)
    (id : Digest) (T : C → Int)
    (hread : ∀ x ∈ pre ++ [r], x.reading.ns ≤ T x.reading.clock)
    (h : (ActLog.after ends pre).ExpiresAt ends r id) :
    ∃ e, (ActLog.after ends pre).judged ends r id = some e ∧
      (e.deadline.last < T e.deadline.clock ∨
        ((ActLog.after ends pre).timeWith ends r).ended e.deadline.clock = true) := by
  obtain ⟨e, hj, _, hp⟩ := h
  refine ⟨e, hj, ?_⟩
  have hpre : ∀ c p, (ActLog.after ends pre).time.passed c = some p → p ≤ T c :=
    time_passed_le ends T pre ActLog.empty
      (fun c p hp' => by simp [ActLog.empty, Time.empty] at hp')
      (fun x hx => hread x (List.mem_append_left _ hx))
  have hnow := Time.step_passed_le ends (ActLog.after ends pre).time r.reading r.record.begins T
    hpre (hread r (List.mem_append_right _ List.mem_cons_self))
  simp only [Time.over, Bool.or_eq_true] at hp
  rcases hp with hp | hp
  · left
    revert hp
    cases hq : ((ActLog.after ends pre).timeWith ends r).passed e.deadline.clock with
    | none => simp [pastLast]
    | some q =>
      intro hp
      simp only [pastLast, decide_eq_true_eq] at hp
      exact lt_of_lt_of_le hp (hnow _ q hq)
  · exact Or.inr hp

omit [DecidableEq R] in
/-- **A tie that makes its act eligible was placed within the deadline**: the appender's reading
as the tie took its place is of the deadline's clock and at or before its last reading. -/
theorem eligible_tie_placed_within_deadline (log : ActLog C R K) (r : Placed C R K) (id : Digest)
    (e : Entry C R) (he : log.acts id = some e) (h : log.EligibleAt r id) :
    r.reading.clock = e.deadline.clock ∧ r.reading.ns ≤ e.deadline.last := by
  obtain ⟨e', he', _, _, hwithin⟩ := h
  rw [he] at he'
  cases he'
  simp only [Reading.within, Bool.and_eq_true, decide_eq_true_eq] at hwithin
  exact hwithin

omit [DecidableEq R] in
/-- **A permitted attempt's commitment was durable, and its write was decided, within the
deadline.** The commitment was durable before the right existed, and the right existed before
`before` was read on the record's clock; so every event of that clock at or before `before`, the
commitment's completion and the decision to write among them, is within the deadline, whatever the
tying run waited for in between. -/
theorem permitted_attempt_within_deadline (keyOf : Digest → K) (log : ActLog C R K)
    (r : Placed C R K) (id : Digest) (e : Entry C R) (he : log.acts id = some e) (before : Int)
    (hrec : r.record = .attempt id before) (h : log.PermittedAt keyOf r id)
    (bound : Int) (hbound : bound ≤ before) :
    r.reading.clock = e.deadline.clock ∧ bound ≤ e.deadline.last := by
  obtain ⟨e', before', _, he', _, _, _, hrec', _, hwithin, _⟩ := h
  rw [he] at he'
  cases he'
  rw [hrec] at hrec'
  cases hrec'
  simp only [Reading.within, Bool.and_eq_true, decide_eq_true_eq] at hwithin
  exact ⟨hwithin.1, le_trans hbound hwithin.2⟩

/-- **The log keeps a closed act only while its deadline is open.** Every act a log keeps whose
effect is closed has a deadline the tape does not yet prove over. -/
theorem kept_closed_is_live (ends : C → C → Bool) (log : ActLog C R K) (r : Placed C R K)
    (id : Digest) (e : Entry C R) (he : (log.step ends r).acts id = some e)
    (hclosed : e.standing.closed = true) :
    (log.step ends r).time.over e.deadline = false := by
  show (log.timeWith ends r).over e.deadline = false
  have he' : retainOne (log.timeWith ends r) (log.currentWith r) (log.judged ends r id) =
      some e := he
  cases hj : log.judged ends r id with
  | none =>
    rw [hj] at he'
    cases he'
  | some e₀ =>
    rw [hj] at he'
    by_cases hdrop : ((log.timeWith ends r).over e₀.deadline && e₀.done (log.currentWith r))
        = true
    · rw [retainOne_drop _ _ e₀ hdrop] at he'
      cases he'
    · rw [retainOne_keep _ _ e₀ hdrop] at he'
      cases he'
      cases hp : (log.timeWith ends r).over e.deadline with
      | false => rfl
      | true => simp [hp, hclosed, Entry.done] at hdrop

/-! ## 11. The keys a run holds -/

/-- **A run's holdings only grow.** No record takes a scope from a run that has stated it carries
it: a key dropped ends the run. -/
theorem holds_grow (ends : C → C → Bool) (log : ActLog C R K) (r : Placed C R K) (w : R) (k : K)
    (h : (w, k) ∈ log.holds) : (w, k) ∈ (log.step ends r).holds := by
  show (w, k) ∈ log.holdsWith r
  unfold ActLog.holdsWith
  split
  · exact List.mem_cons_of_mem _ h
  · exact h

/-- **A holding is its writer's alone.** After a record, a run carries a scope where it carried it
before, or where the record is that run's own statement that it carries it: no run's statement
gives another run a scope. -/
theorem held_after_step (ends : C → C → Bool) (log : ActLog C R K) (r : Placed C R K) (w : R)
    (k : K) :
    (w, k) ∈ (log.step ends r).holds ↔
      (w, k) ∈ log.holds ∨ (w = r.writer ∧ r.record = .holding k) := by
  show (w, k) ∈ log.holdsWith r ↔ _
  unfold ActLog.holdsWith
  cases hrec : r.record with
  | holding k' =>
    simp only [DeskRecord.held, List.mem_cons, Prod.mk.injEq, DeskRecord.holding.injEq]
    constructor
    · rintro (⟨hw, hk⟩ | hm)
      · exact Or.inr ⟨hw, hk.symm⟩
      · exact Or.inl hm
    · rintro (hm | ⟨hw, hk⟩)
      · exact Or.inr hm
      · exact Or.inl ⟨hw, hk.symm⟩
  | instruction _ _ _ _ => simp [DeskRecord.held]
  | tie _ => simp [DeskRecord.held]
  | attempt _ _ => simp [DeskRecord.held]
  | withhold _ => simp [DeskRecord.held]
  | outcome _ _ => simp [DeskRecord.held]
  | began => simp [DeskRecord.held]
  | other => simp [DeskRecord.held]

omit [DecidableEq R] in
/-- **A permitted attempt is in a scope its tying run carries.** The run that entered the write had
stated, before the attempt's place, that it carries the act's origin under the key the act goes
under, or under none: a public origin included. -/
theorem permitted_attempt_in_a_held_scope (keyOf : Digest → K) (log : ActLog C R K)
    (r : Placed C R K) (id : Digest) (h : log.PermittedAt keyOf r id) :
    (r.writer, keyOf id) ∈ log.holds := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hheld⟩ := h
  exact hheld

omit [DecidableEq R] in
/-- **A permitted attempt was read after its tie.** Its readiness reading is at or after the reading
the tie that made its act eligible was placed at: the tie was durable before the right existed, and
the right existed before the readiness was read. A use stated as read before its own tie is no use
the right permits, though its write, once entered, is evidence of an effect all the same. -/
theorem permitted_attempt_read_after_its_tie (keyOf : Digest → K) (log : ActLog C R K)
    (r : Placed C R K) (id : Digest) (e : Entry C R) (he : log.acts id = some e) (before : Int)
    (hrec : r.record = .attempt id before) (h : log.PermittedAt keyOf r id) :
    ∃ tie, e.tiedAt = some tie ∧ tie ≤ before := by
  obtain ⟨e', before', tie, he', _, _, htie, hrec', hle, _, _⟩ := h
  rw [he] at he'
  cases he'
  rw [hrec] at hrec'
  cases hrec'
  exact ⟨tie, htie, hle⟩

end World
end SemArb
