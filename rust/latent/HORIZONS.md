# Z* at every horizon

Z* reads the world at 1 s, 60 s and 1 h, the delays markout labels at, and at settlement. This
note states how the rows it learns those reads from are drawn, labelled, scored and paid for.
It starts from what was measured on the Dec 11 Ashburn tape on 14 Dec.

## What was measured

- **The tape.** `ashburn_20261211T203628Z` runs from 20:36Z Dec 11 to about 17:25Z Dec 13: 45 hours,
  12,758 ledger and 3,473 rolling segments, 192 GB. Every hour of it holds a 60 s label at every
  instant and a 1 h label at most instants.
- **The label pass as it stood.** `zstar-state examples` observes every book change and markout
  issues its orders at every book change. After 262,143 cuts it had read 24.6 s of tape (the
  opening catalog burst) at 79 records a second: 230,937 observations, 537,793 orders, 505,582
  trials in flight at once, every row at 1 s or at the next change. At that rate an hour of tape
  takes days, and a trial held for an hour at every book change cannot fit in any memory.
- **What a price label is.** Of 2.23M rows, the price read came to exactly the price quoted when it
  was made in 66 to 93% of cases (by venue and read). A price is a whole number of the venue's
  ticks.
- **What a row costs.** An observation is about 58 KB, nearly all of it its 64 recalled neighbours
  (features and text code each). The trainer steps 60 to 97 rows a second.

## 1. The population, and how it is sampled

The population a read is for is every listing with a standing book that a request labels, at every
instant of the tape: one whose declaration, book and venue terms resolve as markout's request
resolves them (`markout::Fold::labelable`, the same checks and the same resolution, cached under the
same epochs). Sampling draws (listing, instant) pairs from it with a stated chance; nothing is drawn
by being busy, and nothing is drawn that a request would refuse. A book with no declaration yet, or
whose venue states no terms markout can resolve, belongs to no stratum: drawing it would spend the
budget on a draw that issues nothing, and the chance stated on every other draw would be a chance
among books no one can trade. The census states each book left out once, by origin and by the reason
a request would refuse it, with whether and how long after it was admitted: a declaration that
arrives after its book is lag, and terms that never resolve are a defect of the declaration's
owner. On tape 2002Z's first 1,048,575 receipts, before this rule, 414 of 606 draws were refused,
among them 69 of Kalshi's 73.

Each origin's standing books are put to a request's checks all at once on a count, at most 8 s of
tape apart (`RECOUNT_NS`), and a stratum holds the books admitted at their origin's last count. A
book drawn is put to them again, and one a request no longer labels is not issued and is counted
(`dropped`). So a tick costs one check a draw, not one a standing book: checking every standing book
at every tick of the 1 s clock took 47% of a pass on 2002Z, whose ~60,000 standing books are mostly
Kalshi parlays and Polymarket intl markets no request labels. Every book of the frame still has its
stated chance; a book declared since its origin's last count joins it at the next.

- **One clock per horizon.** For a horizon `h`, ticks fall once in each interval of `h / k` of the
  monotonic receipt clock itself (the clock markout's delays use), at an offset inside the interval
  drawn from a digest of the tape, the run (named by its `Began` record's cut), the horizon and the
  interval. A tick is observed at the first transition at or after it, as of that cut: nothing
  after the cut enters the observation and the label window starts there. `k` windows overlap each
  instant. A tick's instant depends on the clock, the tape and the run alone, not on where a reading
  of the tape began, so a shard of a tape that warms from its start and labels from its cut draws
  exactly what one pass draws there (`zstar-state/sample.rs`, its control).
- **Listings at a tick.** Every listing a request labels is in one stratum, named by its origin
  and by whether its book changed within the last `h`. A stratum with `n` listings and a budget of
  `b` observations a tick draws each listing with chance one in `ceil(n / b)`, by a digest of the
  tick and the listing. The chance is stated on every row, and markout's own draw among interior
  limits multiplies into it, so an estimate over rows is Horvitz–Thompson exact.
- **Budgets** are stated per horizon and stratum in observations per hour of tape. The first
  budgets are 2^15 an hour per horizon: about 1.9 GB of observations an hour of tape per horizon,
  and about 65 rows an observation.

## 2. Issue at the sampled points only

Markout labels an order at its delays by the book standing then, by the prints through its price,
and by the listing's settlement. That definition stays markout's and stays one. What changes is
when it issues: in this mode it issues only where it is asked, on the book standing at the asking
cut, with the delays and the chance the asker states. Trials in flight are then the budget times
`k`, whatever the tape's rate. The desk's live panel keeps issuing at every change.

Per observation, Z* reads:
- for each order markout issued: its fill, the bid and ask after it given a fill, and the cash of
  opening and closing it;
- once, the bid and ask at `h`, unconditionally. A counterfactual order moves nothing, so a bid read
  "given this counterfactual order" is the unconditional read, and it is read once rather than once
  per order. The desk's own orders keep their action-conditioned reads.
- the next change of each side, the next print, and the listing's settlement, as today.

## 3. The likelihood is on the venue's grid

A density over a value that lands on a grid has no least loss: on rows the model can tell are
quiet, shrinking the scale scores better without end, and the gradient on the location grows like
one over the scale. So every read whose value the venue states on a grid is scored as the
probability of the cell it landed in: the predicted law's mass between the midpoints to the grid
points on either side.
- **Prices** use the step the venue states at that price (`ResolvedVenueTerms::tick_at`, band by
  band).
- **Cash** of opening and closing uses the venue's balance grid.
- **A partial fill** uses the order's lot grid: the fill head's partial part becomes a law over the
  lots strictly between none and all.

The law keeps its learned heavy tail (Student-t, learned degrees of freedom). Its cell mass uses the
Student-t distribution function, computed by the regularized incomplete beta function's continued
fraction, evaluated in the tail it is in to avoid cancellation, with the midpoint rule where a cell
is far out in a tail and narrow against the scale. The loss is then at least zero and is a log
score.

Scores per horizon and stratum, each Horvitz–Thompson within its stratum:
- the cell log score;
- a randomized probability integral transform histogram (for discrete outcomes), so calibration is
  measured rather than asserted;
- a reliability table for fill;
- the count table's read beside Z*'s on the same rows;
- the same rows read before training.

A label cut short by a gap, a stopped book or a settlement is counted as censored and never
treated as an outcome.

## 4. The label pass at the tape's rate

The label pass has to read an hour of tape in well under an hour.
- **Steps, not the fold.** It reads the tape's ops store through `intake::ops::Steps` at disk
  speed, through the build that wrote the store. It does not decode the tape again.
- **Stages.** The history, markout, System One and the row writer run as stages on their own
  threads, joined by bounded queues, so the pass runs at its slowest stage and not at their sum.
- **Codes once per reader.** A text's code is kept on disk by the reader's weights digest and the
  text's key, so a reader codes each text once across runs and tapes. This is exact, because a set's
  codes come from fixed weights.
- **Time shards.** A tape is cut into spans, each started from a store checkpoint (the whole
  `Folded`). The history warms over five times its longest filter timescale before the span's first
  tick, and the span keeps labelling past its end by the longest horizon. Spans run in parallel, as
  many as memory holds.

Each stage reports its time, so the pass's report adds up to its wall time.

## 5. The set

Segments stay whole in themselves and end at a record boundary. An observation is held, and
written with its rows, until its last label is in. Sampling bounds how many are held (budget times
`k`). The next reduction is a table per tick of every subject a tick's observations name, each
subject's state written once and its observations referring to it. That removes most of the 58 KB.

## 6. The trainer

A day of tape at these budgets is about 150M rows, so the trainer has to step on the order of
2,000 rows a second for a day's set to train within a day. The work there:
- time each phase of a step;
- give every variable dimension of a batch a small fixed set of sizes;
- draw each step's rows across horizons and strata by the design's weights.

## Who does what

- alkaid: sampling, Z*'s reads at the sampled points, the grid likelihood and its scores, the
  label pass's stages, code cache and shards, the set, the trainer.
- markout (alruba): issuing on request, with the requester's delays and chance.
- System One (bharani): the cost of a transition that carries only market data.
- The ops store (lionrock, montuno): a store of the Ashburn tape at a build zstar-state reads,
  `Steps` for zstar-state, and its checkpoints as span starts.
