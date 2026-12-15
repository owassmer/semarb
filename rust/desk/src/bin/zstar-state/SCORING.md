# Scoring order execution and subsequent quotes in `zstar-state`

An immediate order against displayed depth (`Displayed`), a resting order whose limit a public
print crossed (`TradedThrough`), and an order with the venue’s own execution record (`Venue`)
answer different questions. A trade through a hypothetical limit alone cannot establish the
desk’s execution or queue position. Each key under `test` keeps the origin, target, horizon in
nanoseconds, and, for an order, the evidence basis, side and mode. Keep that whole key when
comparing forecasts.

For the desk’s own order the horizon counts venue reports received by the deadline. A
report immediately updates cumulative quantity and cash. If the next book update resolves
several deadlines, each gets the last cumulative report available at that deadline.

For a hypothetical rest, markout tracks print coverage by origin. A print through a limit
can supply a positive label even where an interval without such a print would be censored.
Read the resulting rate as a frequency among labelled trials. Estimating an unconditional
hit rate would require independent evidence of continuous print coverage for that listing.

## Fills

The model gives three probabilities for each order, for no fill, a partial fill and a full fill.
Classify the outcome from the exact quantities. A partial fill whose fraction rounds to one
still belongs in the middle class. The count table uses only completed observations available
when the order was issued. Censored fills contribute to none of its three denominators.

| Report field | Observation | Model forecast | Table forecast |
| --- | --- | --- | --- |
| `fill.any` | Any quantity traded | Partial plus full probability | Orders with a fill / labelled orders |
| `fill.whole` | Entire order traded | Full probability | Complete fills / labelled orders |
| `fill.fraction` | Fraction of this order traded | Expected fraction | Total quantity filled / total quantity submitted |

The first two squared errors are binary Brier scores. The third measures quantity. An order that
always fills halfway and one that fills entirely half the time and otherwise misses have the same
expected fraction. Their probabilities of any execution are one and one half. A saved fraction
alone supports only the quantity comparison. The table’s counts must be captured when the
examples are written to compare the probabilities.

`fill.classes` counts empty, partial and full outcomes in that order. `fill.class_brier` sums
squared errors across the three classes and all observations. The total class log loss is
`fill.finite_log_loss` when `fill.zero_likelihood` is zero and infinite otherwise.

## Quotes

Each side is forecast at issue under both the empty and the full outcome. For a full fill,
score `bid_given_full` and `ask_given_full`. For a miss, score `bid_given_empty` and
`ask_given_empty`. A partial fill supplies a training example at the observed fraction.
That fraction was unknown at issue, so the corresponding price labels are counted separately
in `conditional_partial` and excluded from prospective comparisons.

The price table keeps the empirical mean change in each side, in ticks of that side’s quote
at issue, by fill outcome within the markout cell. The cell distinguishes origin, order side,
mode, own versus hypothetical order, limit, spread and horizon. A given side enters its history
only when the fill and mark were observed, the side was quoted at issue, and the later price
can be located on the grid. The previous mean is copied at issue, before either outcome arrives.
An absent side or empty history supplies no paired comparison.

`price.table` compares the model’s location in ticks against this historical change.
`price.unchanged` compares it against zero change where that side was quoted. The location
need not equal the expectation of the price distribution. The distributional score
`cell_nll` sums negative log probabilities of the observed grid cells under the asinh-logistic
law with its point mass at the original quote where applicable. The randomized probability
integral transform is recorded in `pit`.

## Reading a paired result

For a fill metric use its `paired` object. For price use the desired comparison directly.
Divide `model_sse` and `reference_sse` by the same `n`. Compare `n` to the enclosing
`observed` count to see coverage. With zero pairs the comparison is undefined. To estimate
mean errors over the sampled grid, divide each `weighted_*_sse` by `weight`. These are
self-normalized inverse probability estimates. Each order’s `one_in` already includes the
book draw and any draw of an interior limit. Weighting does not recover censored outcomes or
supply missing forecasts.

A held-out fit uses the same rows before and after optimization. It scores only queries
observed after the training cut and before the first usable label. Receipt numbers start
over on each recording. A resumed checkpoint must match the publisher’s chain at a segment
boundary or be the very checkpoint the writer verified when building the set. To use an
earlier checkpoint between boundaries, write the rows with that checkpoint. Live issuance
additionally requires a durable record of the forecast before the outcome arrives.

In `zstar-state set`, `at_quote` counts zero displacement on the price grid among the
`quoted` rows with an initial quote on that side and a grid cell. Adjacent prices can
map to the same floating-point model input even when the book moved a tick.
