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
  subjects whose keys score highest against the query. Keys are computed with the weights of the
  latest checkpoint, so the index is refreshed when the weights change, and a subject first tracked
  since the refresh is keyed on arrival.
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
statements (a listing's declared texts, such as title and rules; a governing source's document)
pooled through the reader and mapped to `C` dimensions by the network's learned `text_code`. The
`text_code` map trains through each row's own language token; a neighbour's code is computed with
the current weights when the subject first needs one, and again when the recall maps are refreshed.
Subjects the tape states no text about (published series, the desk's own orders, the desk) carry
none.

- key = A_kind · latest + T_kind · code + b_kind; query = Q · latest + T_q · own code + c. Both are
  learned, and both enter the cross-attention logits, so the text maps train with the attention.
- A neighbour's token adds its kind's projection of its code.

## Recall cost (reviewer, #2488): two stages

`recall()` must not scan every tracked subject per observation. Candidates come from an inverted
file over the *text part* of the keys (T_kind · code): centroids rebuilt deterministically when the
maps are refreshed (k-means from subjects in first-tracked order), each subject appended to its
nearest centroid's list as it arrives. A row probes a fixed number of lists nearest its text query
(T_q · own code), so cost grows with √n, not n. Kinds with no text are few and are scanned whole.
Candidates are then rescored with the full key (text and current state), and the top `neighbors`
are kept. Measured cost per observation on the real tape is posted before anything lands.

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
