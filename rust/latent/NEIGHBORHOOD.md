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
