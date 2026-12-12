# Paired period training census

The sampling unit is a coupled period of play: both teams, participating players' statistic vectors and the sequence of scoring increments on one game clock. The starting population is **all completed games in the dated regular-season history manifest**. A qualifying game supplies four regulation periods and every overtime. A source conflict is not a criterion for selecting that population. An unresolvable inconsistency stops publication of a new library.

## What identifies each observation

* The scheduled day and ordered teams bind a unique NBA game on the league calendar. Check the game code, ID, completion and the entire line score on both sides. Preserve schedule revisions. A provider's aggregate `period` label alone is not evidence of overtime. NBA `0022600003` and ESPN `401909090` disagree by 20 minutes on scheduled start. ESPN `401909860` maps to a league header claiming five periods while its action rows, both line scores and official game book all establish four.
* Parse scoring clocks from the official game book, checking signed lead, prefix changes and period totals. Take player credits directly from the official scorer's period tables. Period sums must agree with final tables **and** the separately archived NBA player totals. Do not count a repeated 00:00 placeholder as participation. A recorded substitution can establish a genuine zero-second appearance (DeAndre Jordan, ESPN `401910058`).
* One league PDF, `20261104_UTANOP_book.pdf`, is the literal unrendered template. The alternative evidence is the complete league action stream for [0022600179](https://www.nba.com/game/uta-vs-nop-0022600179/play-by-play) including player IDs, shots, assists, rebounds, blocks, steals and substitutions, reconciled to both teams' lines and all six final stat fields per player. A malformed ordinary PDF is not silently accepted as that template.
* [NYK at MIN, Nov 19](https://statsdmz.nba.com/pdfs/20261119/20261119_NYKMIN_book.pdf): the provider play feed lacks LaMelo Ball's 10:19 first-quarter basket. Its final play says 102–97; the official first quarter credits Ball nine points and the final score is 102–99. The provider's final box also says 102–99. Never infer points from a change in a running total on a non-scoring play.

## Estimator and controls

Regulation samples periods involving either target team, orienting paired sides consistently. Overtime pools all overtime periods. Draw another overtime iff tied. A trajectory reuses one roster per side, with participation roles drawn from the learned recency law. Preserve eligible identities and reallocate other roles by minutes rank. If a donor has more participants than available recipients, a pair can share a recipient only if the outgoing player's last substitution out strictly precedes the incoming player's first substitution in on that period clock. Ambiguous mappings and equal-clock transitions cannot supply that witness. No donor is dropped to fit a roster. This is an empirical model, **not** proof of current eligibility, physically exhaustive support, causal effects, or actual settlement cash.

The Dec 12 comparison fixes the previous recency fit and target definitions. The original `periods1` trial remains immutable. `periods5` is restricted to questions whose every game starts at or after 00:00 UTC Dec 13. The 22:00 game is excluded from that forward comparison, not historical training. Both score against the same first provider-completed boxes under the original experimental target, not official contract grades. The 356 games and 1,440 periods describe the library, not the number of independent validation trials.

## Reproduction

From the study directory on the research worker, set `T` to the checkout's `.agents/tools` absolute path. Use Python 3 with assertions enabled and Poppler `pdftotext -layout`. The input directories `sport-history`, `slate1`, `slate2` and `periods1` are pinned observations and controls. Reuse the original `league` and `nba-events` raw archives and sidecars for replay. Fresh network responses have their own provenance.

```sh
python3 "$T/zs_gamebooks.py" sport-history league
python3 "$T/zs_league_events.py" sport-history league nba-events
python3 "$T/zs_reconcile.py" sport-history league nba-events census.json
python3 "$T/zs_periods.py" sport-history slate2 trial census.json 2048
zstar scenarios trial/study.json trial/forecast.jsonl
python3 "$T/zs_census_check.py" census.json trial
python3 "$T/zs_weighted_check.py" trial
```

Use new output paths. Do not re-register a historical trial. The frozen research worker copies in `periods1/code` and `periods5/code` preserve the issuance programs. The repository parser uses structural HTML and literal score fields; compare the complete `rows` objects (program digests differ) and forecast bytes against `census4.json` and `periods5/forecast.jsonl`, respectively. The pregame registration and grader also bind the original `fast` scenario binary, cohort, programs, input digests and cloud generations.
