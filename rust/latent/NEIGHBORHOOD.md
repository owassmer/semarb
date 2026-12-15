# What bears on an observation: kNN attention over every tracked subject

## The defect this replaces

`History::observation` built one `related` vector per observation: the arithmetic mean of the
latest feature vectors of the subjects an exact declared identity links to the listing (its
constituting source, legs, `Agreement` and `Source` parameters, and reporters of an identical
`ParamValue::Quantity`). Two things were wrong with it.

- The mean adds feature vectors of different kinds slot by slot (a governing document's, an event's,
  a published series'), so which subject said what, and of what kind it was, is lost before the
  network sees it.
- Only an exact declared identity links anything. A Kalshi KXBTCD ladder declares no BRTI
  quantity, so the BRTI publications on the same tape, the Coinbase BTC-USD book, CME futures, and
  other venues' ladders on the same coin never reach it. Almost every upstream signal is missing.

## The mechanism

Each observation attends over a set of neighbours, each a token of its own.

- **A neighbour** is a tracked subject (`Subject`: an agreement's book, the desk's own orders on it,
  a governing source, a published series, the desk) as it stands at the observation's cut: its kind,
  its latest encoded event, how long ago that was, and whether the listing's declaration links it.
  The network embeds the kind, projects the features through the kind's own projection, and never
  averages two neighbours.
- **The neighbour set** is the listing's declared links (as before, now kept apart) together with the
  subjects retrieval finds among *every* subject the history tracks.
- **Retrieval** is kNN attention over an external memory (Memorizing Transformers, Wu et al. 2022).
  Every tracked subject has a key: the attention layer's own key projection of its token. A row's
  query is the same layer's query projection of the row's own features. The memory returns the `k`
  subjects whose keys score highest against the query, scored with the current weights (see
  "Recall at the universe's scale": the memory indexes what keys are maps of, so new weights
  rekey nothing).
- **Causality.** Retrieval reads only subjects tracked at or before the row's cut, and each
  neighbour's features are copied into the observation at its cut, so a minibatch never sees a later
  state.
- **Attention.** The row's tokens cross-attend over its neighbour tokens before the row's own blocks.
  Which upstream signal moves which read is learned end to end against Z*'s objective: a signal that
  predicts the next bid gets weight, one that doesn't gets none.

## Controls on the real recording

1. On the Dec 11 Ashburn tape, every KXBTCD observation's neighbours include the BRTI series Kalshi
   publishes on the tape and at least one BTC book on another venue.
2. With the keys permuted across subjects, they don't.
3. Held-out next-bid and next-ask scores with neighbour attention beat the mean at equal training.

Checkpoints become `semarb world 5`; a world 4 checkpoint is refused, not reinterpreted.

## Text in the keys (Owen, 2026-12-14: "add the reader-encoded text to the keys")

A key that reads only a subject's numeric state makes two unrelated markets at the same price and
size identical. Every subject that the tape states text about carries a **text code**: its own
statements (a listing's declared texts, such as title and rules; a governing source's passages
that the venue terms cite, read as rows read them, or its whole text where nothing cites it)
pooled through the reader and mapped to `C` dimensions by the network's learned `text_code`. The
`text_code` map trains through each row's own language token; a neighbour's code is computed once,
by the coder current when the subject is first tracked (open: in training the coder moves, so stored
codes go stale; see the end of the next section). Subjects the tape states no text about (published
series, the desk's own orders, the desk) carry none.

- key = A_kind · latest + T_kind · code + b_kind; query = Q · latest + T_q · own code + c. Both are
  learned, and both enter the cross-attention logits, so the text maps train with the attention.
- A neighbour's token adds its kind's projecti## Recall at the universe's scale (reviewer, #2488; Owen, 2026-12-14)

Nothing a row, an event or an optimizer step does may cost time that grows with the number of
tracked subjects n faster than √n. The first version broke this three ways: every optimizer step
rebuilt the memory (rekeyed every subject, then a single-threaded k-means over every code, O(n^1.5)
each step); coding a subject counted every code and scanned the uncoded list (O(n) each, so O(n²)
over a catalog burst); and every subject without a code was scanned whole by every recall.

- **Index content, not keys.** A key is linear in the subject's content, its latest features and its
  code: key = A_kind · latest + T_kind · code + b_kind. So the score q · key equals w_kind · content
  + β_kind, with w_kind = [A_kindᵀ q; T_kindᵀ q] and β_kind = q · b_kind pulled back once per row.
  The memory indexes content, which no learned map changes: the maps an optimizer step hands over
  replace four small matrices per kind and move no subject.
- **Lists hold exact sums.** Each kind's subjects are partitioned into inverted-file lists: by text
  code where the subject has one (fixed once computed), and by latest features where it has none
  (such a subject moves to its nearest list as it moves, at the cost of one distance per list of its partition). Every list
  keeps the sum of its members' content as it stands, so its score under any query is exactly its
  members' mean score, with no staleness.
- **Two stages.** A row ranks every list by that mean score (about √n lists per partition), reads
  the members of the best `probes` lists (about `probes` · √n subjects), rescores each exactly with
  the current maps, and keeps the best `neighbors`. Ties go to the subject tracked first.
- **Builds.** A partition is rebuilt (k-means from members evenly spaced in first-tracked order,
  `ITERATIONS` Lloyd steps, assignment on every core and the same on any number of cores) once as
  many subjects have arrived in it since its last build as that build placed, so its builds cost
  O(n^1.5) per doubling of its members. New subjects are placed when the history next recalls, after
  they are coded.
- **Controls** (`memory.rs`): with every list probed, recall is the exhaustive ranking by the
  network's own forward score (query times key), with and without the row's code; new maps move no
  subject and the ranking under them is again exhaustive; every list's sum equals its members'
  content after thousands of moves, and a state-placed subject is always in its nearest list;
  partitions rebuild at 1, 2, 4, … 256 members; one probe reads exactly one list.
- **Open: code staleness in training.** A stored code comes from the coder current when its subject
  was first tracked. Serving holds one checkpoint, so its codes are exact; training moves the
  reader, the pooling and `text_code` every step, so neighbours' codes drift from the row's own,
  which is computed in the step. The faithful mechanism is REALM's (Guu et al. 2020): the stored
  codes only propose candidates, and each recalled neighbour's code is recomputed from its
  statements in the training forward, so the reader learns through neighbours too.

anything lands.

## Training on the real tape (Owen, 2026-12-14)

"get training running on the real tape: from the bus, as one path for live and archived tapes, on a
machine that holds the whole-universe state (and achieving that whole-universe state if none
currently does)".

- **One path.** Z* trains as a follower of the bus. Live, it follows capture's ring. An archived
  tape is published onto a ring by the same `intake::bus::Publisher` capture uses (decode pool and
  session stage included), and the same follower trains from it. `zstar-state replay`'s own fold
  goes; its label and observation machinery moves onto the follower.
- **The state's size, from the code.** A track holds 3 feature vectors plus 2 per filter scale,
  9 × F (F = 169), about 6.1 KB. With 12.4M declared subjects on the operating tape, that is about
  75 GB, almost all of it redundant: a subject that has only been declared has a mean, variance and
  filters equal to its one vector. A declared-only subject is kept as that vector alone and becomes a
  full track at its first market event, about 9 GB at 12.4M. The replica View is capture's state
  (24.8 GB at minute 26 of tape-20261214T0244Z before the bounded live set).
- **The machine.** Sized from the measured state on the real tape, with a GPU for the reader; if no
  machine in the project holds it, one is provisioned.

### What the one path replaces, read from the code (2026-12-14)

`zstar-state replay` folds the tape itself (`desk.take(&env)`) and uses, per record: the envelope's
seq and stamp, its record kind (`Began`/`Stopped` interrupt pending labels; a frame's origin and
stream), the outcome's decode error and transition, markout's latency panel
(`routes_mut().observe(&env, &out)`, brachium's `desk/src/markout/latency.rs`), and a SHA-256 over
the raw envelopes that binds a checkpoint to its evidence prefix. An `intake::bus::Step` carries the
same: `receipt` (record kind, frame origin and stream), `transition` (cut, stamp, ops),
`decode_error`, `routes` and `latency` (capture's latency report rows), and `Published.chain`, a hash
chain over every step, which binds a checkpoint to its prefix in place of the envelope hash.

So the one path is a follower loop over `(Step, chain)` from a `Follower` on a ring, live (capture's
ring) or archived (a publisher thread folding the tape onto a private ring with capture's decode
pool and session stage). Replay's label, panel and training machinery moves onto it, and its own fold
is deleted. markout's latency panel needs a step-based `observe` (brachium's file: a seam to agree).
Serving reads (today's `follow`) and training are the same loop: it trains while labels mature before
`--through`, and issues reads once trained.

## Readings (2026-12-14)

A subject's code is the code map of the mean of its texts' readings, and a text's reading (its tokens
read by the reader, pooled by learned attention) is a function of three things only: the reader's
weights, the pooling's weights and the token ids. So a reading is kept on disk
(`world/readings.rs`, `--readings DIR`) under two digests: the coder's, over the reader's and the
pooling's weights as they stand, and the tokens', over the ids in order. A text is read once per
coder, whichever run, tape or device meets it next. A label pass whose texts an earlier run of the
same weights read runs without the reader, on the CPU.

- **The first reading kept is the reading.** A writer links its file into place only where none is
  there; one that finds a reading already kept uses that one. Runs that read one text at once, on
  any device, use the same numbers, and a run repeated later reads what the first one did. That
  also settles a GPU's readings, which are not bit-reproducible run to run, at their first value.
- **One network per architecture.** `World::new` draws every parameter on the CPU from one seed, in
  the module's order, under a lock, and only then moves the network to the run's device. Burn draws a
  parameter when it is first read, so the draw reads each one before the move. A fresh network is
  then a function of its architecture and its reader, and so is its coder's digest: every label pass
  that starts from no training shares its readings.
- **Only where the weights stand still.** `examples` and `serve` keep readings; a run that trains
  refuses `--readings`, since its reader and pooling move every step and a reading kept under them
  would never be found again.
- **A file is what it states.** Each states its coder, its tokens and the digest of its contents;
  one that does not (altered, cut short, or under another tokens' name) is refused, never read.
- **A combination is read through its legs.** A listing the venue states as a combination of others
  (its `legs`, each naming the listing it holds and its side) says what its legs say: its own texts
  render them (a Kalshi combination's title is each leg's side and subtitle, joined). So its
  statements are its legs' own passages, each once, and it makes no reading of its own. That is
  what keeps the coder's work proportional to the markets a venue states and not to the
  combinations built from them: 387,297 of tape 2002Z's 696,492 listings by receipt 10M were Kalshi
  cross-category combinations (lionrock's census, 2026-12-14). A leg the view does not hold when the
  combination is read says nothing of it and is counted (`unstated_legs`). Its side is in its
  state, not its code: a combination is about its legs' markets.
- **Read ahead, in full batches.** A pass reads a text the first time it codes a subject that states
  it, a few at a time as subjects appear, so over a catalog of hundreds of thousands of listings the
  reader runs on batches of a few texts. `zstar-state texts` reads every passage the recordings'
  declarations state inline (`ListingDeclared` and `AgreementTerms`, from their ops stores' ledger
  streams), each distinct token sequence once across every recording named, in order of length and
  `SWEEP_TOKENS` tokens a call, so the reader's padded batches are full, and keeps them where the
  passes find them (`Coder::keep`). Its control: on a recording whose texts are all inline, a pass
  after the sweep reads nothing and finds every reading a pass alone made. A governing document's
  passages are read by the pass that codes it, since which are read depends on the venue terms that
  cite it at that cut.
