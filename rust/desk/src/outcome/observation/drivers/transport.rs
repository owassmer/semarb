//! An observable price is evidence even when its venue cannot take an order.
//! Transport only the cash events forced by a stated row of the relation.
//! A wildcard on either side keeps every compatible outcome possible.
use super::{touch, BTreeMap, BTreeSet, GuardSource, Key, Market, QuoteGuard};
use crate::outcome::{
    credal::Law,
    menu::{claim_key, resolution_of},
    observation::{down, plans::Projection, q_f64, up},
    Resolution,
};
use exact::{
    name::{Agreement, Scoped as ScopedName},
    num::{Cmp, Q},
};
use reading::semantic::egraph::{Allowed, JointFactor, NormativeOutcome, WallAuthority};
use view::{scoped_key, StreamTickState};

struct Indication {
    bid: f64,
    ask: f64,
    guards: Vec<QuoteGuard>,
    engine: String,
}

impl Indication {
    fn price(&self, full: &Q, error: f64) -> Option<(f64, f64)> {
        let scale = q_f64(full);
        if !scale.is_finite()
            || scale <= 0.0
            || self.bid < 0.0
            || self.ask < self.bid
            || self.ask > scale
        {
            return None;
        }
        let lo = self.bid / scale;
        let hi = self.ask / scale;
        // Source spread already bounds touch width; add only execution/priority
        // staleness and the System One relation's measured disagreement error.
        let ambiguity = super::QUOTE_EXECUTION_BUFFER + error;
        Some(((lo - ambiguity).max(0.0), (hi + ambiguity).min(1.0)))
    }
}

#[derive(Clone, Copy)]
enum SrcRow {
    Void,
    Zero,
    Pos,
    Wild,
}

struct SourceColumn {
    full: Q,
    rows: Vec<SrcRow>,
}

fn prepare_source_column(rows: &[Vec<NormativeOutcome>], i: usize) -> Result<SourceColumn, &'static str> {
    let mut full: Option<&Q> = None;
    let mut zero = false;
    let mut classes = Vec::with_capacity(rows.len());
    for row in rows {
        let src = row.get(i).ok_or("short source row")?;
        let class = match src {
            NormativeOutcome::Void => SrcRow::Void,
            NormativeOutcome::Cash(q) => {
                if q.is_zero() {
                    zero = true;
                    SrcRow::Zero
                } else if q.is_positive() && full.is_none_or(|prior| prior == q) {
                    full = Some(q);
                    SrcRow::Pos
                } else {
                    return Err("market quote requires declared conversion for graded cash");
                }
            }
            NormativeOutcome::Undefined | NormativeOutcome::Review => SrcRow::Wild,
        };
        classes.push(class);
    }
    let full = full
        .filter(|_| zero)
        .ok_or("no two cash endpoints in quoted relation")?
        .clone();
    Ok(SourceColumn {
        full,
        rows: classes,
    })
}

struct PairOutcome {
    outcome: Resolution,
    allowed: [bool; 2],
    excluded: [bool; 2],
}

/// Single `O(|rows|)` sweep computing exact `(allowed[2], excluded[2])` for every distinct target
/// resolution in column `j`, algebraically identical to scanning `rows` per target outcome.
fn pair_outcomes(
    rows: &[Vec<NormativeOutcome>],
    src: &SourceColumn,
    j: usize,
) -> Result<Vec<PairOutcome>, &'static str> {
    let mut outcomes: Vec<Resolution> = Vec::new();
    let mut seen_outcome: Vec<[bool; 2]> = Vec::new();
    let mut wild_dst = [false; 2];
    let mut first_dst: [Option<usize>; 2] = [None; 2];
    let mut multi_dst = [false; 2];

    for (row, &src_class) in rows.iter().zip(&src.rows) {
        let dst = row.get(j).ok_or("short target row")?;
        let dst_idx = match resolution_of(dst) {
            Some(res) => {
                let idx = match outcomes.iter().position(|o| o == &res) {
                    Some(pos) => pos,
                    None => {
                        let pos = outcomes.len();
                        outcomes.push(res);
                        seen_outcome.push([false; 2]);
                        pos
                    }
                };
                Some(idx)
            }
            None => None,
        };
        let active_paid: [bool; 2] = match src_class {
            SrcRow::Void => [false, false],
            SrcRow::Zero => [true, false],
            SrcRow::Pos => [false, true],
            SrcRow::Wild => [true, true],
        };
        for paid in [0usize, 1usize] {
            if !active_paid[paid] {
                continue;
            }
            match dst_idx {
                Some(idx) => {
                    seen_outcome[idx][paid] = true;
                    match first_dst[paid] {
                        None => first_dst[paid] = Some(idx),
                        Some(first) if first != idx => multi_dst[paid] = true,
                        Some(_) => {}
                    }
                }
                None => wild_dst[paid] = true,
            }
        }
    }

    let mut out = Vec::with_capacity(outcomes.len());
    for (idx, outcome) in outcomes.into_iter().enumerate() {
        let mut allowed = [false; 2];
        let mut excluded = [false; 2];
        for paid in [0usize, 1usize] {
            allowed[paid] = wild_dst[paid] || seen_outcome[idx][paid];
            excluded[paid] = wild_dst[paid]
                || multi_dst[paid]
                || first_dst[paid].is_some_and(|first| first != idx);
        }
        out.push(PairOutcome {
            outcome,
            allowed,
            excluded,
        });
    }
    Ok(out)
}

fn project_from_pair(
    outcomes: &[PairOutcome],
    full: &Q,
    price: &Indication,
    error: f64,
) -> Result<Vec<(Resolution, Q, Q)>, &'static str> {
    let (lo, hi) = price
        .price(full, error)
        .ok_or("public quote outside settlement unit")?;
    let floor = |outside: [bool; 2]| match outside {
        [true, true] => 0.0,
        [false, true] => 1.0 - hi,
        [true, false] => lo,
        [false, false] => 1.0 - super::QUOTE_EXECUTION_BUFFER - error,
    };
    let mut projected = Vec::new();
    for item in outcomes {
        if item.allowed == [true, true] && item.excluded == [true, true] {
            continue;
        }
        let lower = down(floor(item.excluded).max(0.0));
        let upper = up((1.0 - floor(item.allowed)).min(1.0));
        if lower.is_positive() || upper != Q::one() {
            projected.push((item.outcome.clone(), lower, upper));
        }
    }
    Ok(projected)
}

/// Return all target resolutions forced (or excluded) by the low and high
/// source grades, including non-bijective rows and explicit refund states.
#[cfg(test)]
fn project(
    rows: &[Vec<NormativeOutcome>],
    i: usize,
    j: usize,
    price: &Indication,
    error: f64,
) -> Result<Vec<(Resolution, Q, Q)>, &'static str> {
    let mut full = None;
    let mut zero = false;
    let mut targets = Vec::new();
    for row in rows {
        let src = row.get(i).ok_or("short source row")?;
        let dst = row.get(j).ok_or("short target row")?;
        if let NormativeOutcome::Cash(q) = src {
            if q.is_zero() {
                zero = true;
            } else if q.is_positive() && full.is_none_or(|prior| prior == q) {
                full = Some(q);
            } else {
                return Err("market quote requires declared conversion for graded cash");
            }
        }
        if let Some(outcome) = resolution_of(dst) {
            if !targets.contains(&outcome) {
                targets.push(outcome);
            }
        }
    }
    let full = full
        .filter(|_| zero)
        .ok_or("no two cash endpoints in quoted relation")?;
    let (lo, hi) = price
        .price(full, error)
        .ok_or("public quote outside settlement unit")?;
    let mut projected = Vec::new();
    for outcome in targets {
        let mut allowed = [false; 2];
        let mut excluded = [false; 2];
        for row in rows {
            let dest = resolution_of(&row[j]);
            let possible = dest.as_ref().is_none_or(|q| *q == outcome);
            let other = dest.as_ref().is_none_or(|q| *q != outcome);
            for (index, paid) in [false, true].into_iter().enumerate() {
                if matches!(&row[i], NormativeOutcome::Cash(q) if q.is_positive() != paid) {
                    continue;
                }
                if matches!(&row[i], NormativeOutcome::Void) {
                    continue;
                }
                allowed[index] |= possible;
                excluded[index] |= other;
            }
        }
        let floor = |outside: [bool; 2]| match outside {
            [true, true] => 0.0,
            [false, true] => 1.0 - hi,
            [true, false] => lo,
            [false, false] => 1.0 - super::QUOTE_EXECUTION_BUFFER - error,
        };
        let lower = down(floor(excluded).max(0.0));
        let upper = up((1.0 - floor(allowed)).min(1.0));
        if lower.is_positive() || upper != Q::one() {
            projected.push((outcome, lower, upper));
        }
    }
    Ok(projected)
}

/// Classify a `:`-delimited quote stream field into bid (`false`) or ask (`true`).
fn quote_side(qcode: &str, label: &str) -> Option<bool> {
    let (lhs, tag) = qcode.rsplit_once(':')?;
    if lhs != label {
        return None;
    }
    match tag {
        "bestBid" | "bid" => Some(false),
        "bestAsk" | "ask" => Some(true),
        _ => None,
    }
}

impl Market<'_> {
    fn quotes(&self, needed: &BTreeSet<Key>) -> BTreeMap<Key, Vec<Indication>> {
        let mut quotes = BTreeMap::<Key, Vec<Indication>>::new();
        if needed.is_empty() {
            return quotes;
        }
        for key in needed {
            for slot in self.view.slots_of(key) {
                let Some(cell) = self.view.cell_at(slot) else {
                    continue;
                };
                let Some(t) = touch(self.view, &cell.origin, &cell.listing) else {
                    continue;
                };
                quotes.entry(key.clone()).or_default().push(Indication {
                    bid: t.bid,
                    ask: t.ask,
                    guards: vec![t.guard],
                    engine: cell.origin.clone(),
                });
            }
        }
        // Discover indicative bid/ask quote streams generically from View listings and
        // stream_ticks without any static venue or field-name lookup table.
        let mut needed_by_code = BTreeMap::<&[u8], Vec<(&Key, Vec<u8>)>>::new();
        for key in needed {
            let id = Agreement::of(ScopedName::of(&key.0, &key.1));
            let Some(listing) = self.view.listing(&id) else {
                continue;
            };
            needed_by_code
                .entry(key.1.as_slice())
                .or_default()
                .push((key, listing.constituting_source.id().registry().to_vec()));
        }
        if needed_by_code.is_empty() {
            return quotes;
        }
        type StreamPairKey<'a> = (&'a Key, Key, Vec<u8>, u64);
        let mut pairs = BTreeMap::<
            StreamPairKey<'_>,
            (Option<&StreamTickState>, Option<&StreamTickState>),
        >::new();
        for tick in needed_by_code
            .keys()
            .flat_map(|label| self.surfaces.labeled(label))
            .filter_map(|id| self.view.stream_ticks().get(id))
        {
            let Some(targets) = needed_by_code.get(tick.stream_label.as_bytes()) else {
                continue;
            };
            let Ok(qcode) = std::str::from_utf8(tick.quantity.id().code()) else {
                continue;
            };
            let Some(is_ask) = quote_side(qcode, &tick.stream_label) else {
                continue;
            };
            let party_key = scoped_key(tick.party.id());
            let qty_space = tick.quantity.id().registry().to_vec();
            for (key, source_space) in targets {
                if source_space.as_slice() != tick.party.id().code() {
                    continue;
                }
                let slot = pairs
                    .entry((*key, party_key.clone(), qty_space.clone(), tick.cut))
                    .or_default();
                if is_ask {
                    slot.1 = Some(tick);
                } else {
                    slot.0 = Some(tick);
                }
            }
        }
        for ((key, party_key, _, _), (bid_tick, ask_tick)) in pairs {
            let (Some(b), Some(a)) = (bid_tick, ask_tick) else {
                continue;
            };
            if a.cut != b.cut || a.unit != b.unit {
                continue;
            }
            let bid = b.unit.quantity(&b.value);
            let ask = a.unit.quantity(&a.value);
            let Ok(engine) = String::from_utf8(party_key.1) else {
                continue;
            };
            quotes.entry(key.clone()).or_default().push(Indication {
                bid: q_f64(&bid),
                ask: q_f64(&ask),
                engine,
                guards: vec![
                    QuoteGuard {
                        source: GuardSource::Stream {
                            party: b.party.clone(),
                            quantity: b.quantity.clone(),
                        },
                        low: Some(bid),
                        high: None,
                    },
                    QuoteGuard {
                        source: GuardSource::Stream {
                            party: a.party.clone(),
                            quantity: a.quantity.clone(),
                        },
                        low: None,
                        high: Some(ask),
                    },
                ],
            });
        }
        quotes
    }

    /// Transport public quote indications across all dirty `targets` in one batch: fetches
    /// `self.quotes` once across the union of all participating claims and sweeps each unique
    /// `(factor, quoted_source_i, active_target_j)` pair in `O(|rows|)` instead of `O(K^3 + K^2 R)`.
    pub(in crate::outcome::observation) fn transport_batch(
        &self,
        targets: &BTreeSet<Key>,
        factors_by_target: &BTreeMap<Key, Vec<std::sync::Arc<JointFactor>>>,
        index: &Projection,
    ) -> BTreeMap<Key, super::super::delta::Block> {
        let active = &index.members;
        let mut active_targets: BTreeSet<Key> = BTreeSet::new();
        let mut unique_factors: Vec<&JointFactor> = Vec::new();
        let mut seen_ptrs: std::collections::HashSet<*const JointFactor> =
            std::collections::HashSet::new();
        let mut needed: BTreeSet<Key> = BTreeSet::new();
        for key in targets {
            if !active.contains_key(key) {
                continue;
            }
            let Some(factors) = factors_by_target.get(key) else {
                continue;
            };
            active_targets.insert(key.clone());
            for factor in factors {
                let ptr = std::sync::Arc::as_ptr(factor);
                if seen_ptrs.insert(ptr) {
                    unique_factors.push(factor.as_ref());
                    for c in &factor.claims {
                        needed.insert(claim_key(c));
                    }
                }
            }
        }
        let mut blocks: BTreeMap<Key, super::super::delta::Block> = active_targets
            .iter()
            .map(|k| (k.clone(), super::super::delta::Block::default()))
            .collect();
        if unique_factors.is_empty() {
            return blocks;
        }
        let sources = self.quotes(&needed);
        type EngineTarget = (String, (String, Key));
        let mut uniques: BTreeMap<Key, BTreeSet<EngineTarget>> = BTreeMap::new();
        for factor in unique_factors {
            let Allowed::Rows(rows) = &factor.allowed else {
                continue;
            };
            let mut error = 0.0;
            for authority in &factor.authorities {
                if authority.validate().is_err() {
                    error = 1.0;
                    break;
                }
                if let WallAuthority::Inferred {
                    pairs,
                    disagreements,
                    ..
                } = authority
                {
                    error += super::measurement_error(*disagreements, *pairs);
                }
            }
            let mut target_cols: Vec<(usize, Key, &BTreeSet<String>)> = Vec::new();
            for (j, target) in factor.claims.iter().enumerate() {
                let key = claim_key(target);
                if !active_targets.contains(&key) {
                    continue;
                }
                if let Some(origins) = active.get(&key) {
                    target_cols.push((j, key, origins));
                }
            }
            if target_cols.is_empty() {
                continue;
            }
            if error >= 1.0 {
                let mut refused_keys = BTreeSet::new();
                for (_, key, _) in &target_cols {
                    if refused_keys.insert(key) {
                        if let Some(block) = blocks.get_mut(key) {
                            *block
                                .refusals
                                .entry("unreliable public quote relation".to_owned())
                                .or_default() += 1;
                        }
                    }
                }
                continue;
            }
            let mut source_cols: Vec<(usize, &[Indication])> = Vec::new();
            for (i, source) in factor.claims.iter().enumerate() {
                if let Some(books) = sources.get(&claim_key(source)) {
                    source_cols.push((i, books.as_slice()));
                }
            }
            if source_cols.is_empty() {
                continue;
            }
            for (i, books) in source_cols {
                let prepared_src = prepare_source_column(rows, i);
                for &(j, ref target_key, origins) in &target_cols {
                    if factor.claims[i] == factor.claims[j] {
                        continue;
                    }
                    let Some(block) = blocks.get_mut(target_key) else {
                        continue;
                    };
                    let src_col = match &prepared_src {
                        Ok(col) => col,
                        Err(why) => {
                            *block.refusals.entry((*why).to_owned()).or_default() +=
                                u64::try_from(books.len()).expect("quote count fits u64");
                            continue;
                        }
                    };
                    let pair = match pair_outcomes(rows, src_col, j) {
                        Ok(pair) => pair,
                        Err(why) => {
                            *block.refusals.entry(why.to_owned()).or_default() +=
                                u64::try_from(books.len()).expect("quote count fits u64");
                            continue;
                        }
                    };
                    let target_unique = uniques.entry(target_key.clone()).or_default();
                    for quote in books {
                        let bounds = match project_from_pair(&pair, &src_col.full, quote, error) {
                            Ok(bounds) => bounds,
                            Err(why) => {
                                *block.refusals.entry(why.to_owned()).or_default() += 1;
                                continue;
                            }
                        };
                        for origin in origins {
                            for (outcome, lower, upper) in &bounds {
                                if lower.compare(upper) == Cmp::Greater {
                                    *block
                                        .refusals
                                        .entry("contradictory market relation".to_owned())
                                        .or_default() += 1;
                                    continue;
                                }
                                let target = (origin.clone(), target_key.clone());
                                target_unique.insert((quote.engine.clone(), target.clone()));
                                let guards = block.guards.entry(target).or_default();
                                for guard in &quote.guards {
                                    if !guards.contains(guard) {
                                        guards.push(guard.clone());
                                    }
                                }
                                block.laws.push(Law::World {
                                    at: std::sync::Arc::from([(
                                        origin.clone(),
                                        target_key.clone(),
                                        outcome.clone(),
                                    )]),
                                    lower: lower.clone(),
                                    upper: upper.clone(),
                                });
                            }
                        }
                    }
                }
            }
        }
        for (key, unique) in uniques {
            if let Some(block) = blocks.get_mut(&key) {
                for (engine, _) in unique {
                    *block.engines.entry(format!("{engine} cross-claim")).or_default() += 1;
                }
            }
        }
        blocks
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outcome::observation::drivers::Public;

    #[test]
    fn real_public_quote_projects_only_the_rows_its_source_forces() {
        let fixture: serde_json::Value = serde_json::from_slice(include_bytes!(
            "../../../../../../rows/evidence/fixtures/polymarket-intl/rest_markets_keyset.json"
        ))
        .unwrap();
        let payload = &fixture["payload"];
        let slug = payload["markets"][0]["slug"].as_str().unwrap();
        let events = intake::declared_codecs()
            .unwrap()
            .decode(
                "polymarket-intl",
                "rest/markets_active",
                "",
                1,
                &serde_json::to_vec(payload).unwrap(),
            )
            .unwrap();
        let mut folded = view::Folded::default();
        for event in &events {
            folded.apply(
                1,
                view::Stamp {
                    wall_ns: 1,
                    monotonic_ns: 1,
                },
                event,
            );
        }
        let key = (b"polymarket-intl market".to_vec(), slug.as_bytes().to_vec());
        let prices = Public::default()
            .at(&folded, &BTreeMap::new())
            .quotes(&BTreeSet::from([key.clone()]));
        let quote = &prices[&key][0];
        assert_eq!((quote.bid, quote.ask), (0.38, 0.39));
        assert_eq!(quote.guards.len(), 2);
        let yes = NormativeOutcome::Cash(Q::one());
        let no = NormativeOutcome::Cash(Q::zero());
        let mut rows = vec![vec![yes.clone(), no.clone()], vec![no.clone(), yes.clone()]];
        let high = |rows: &[Vec<NormativeOutcome>]| {
            project(rows, 0, 1, quote, 0.0)
                .unwrap()
                .into_iter()
                .find(|(r, _, _)| *r == Resolution::Determined(Q::one()))
        };
        let (_, lo, hi) = high(&rows).expect("complement");
        assert!(q_f64(&lo) > 0.60 && q_f64(&hi) < 0.63);
        rows.push(vec![no, NormativeOutcome::Review]);
        assert!(high(&rows).unwrap().1.is_zero());
        rows.push(vec![yes, NormativeOutcome::Review]);
        assert!(high(&rows).is_none());

        // Verify O(|rows|) single-sweep `pair_outcomes` + `project_from_pair` matches reference
        // `project` bit-for-bit across complement, void, review wildcard, and multi-outcome rows.
        let half = NormativeOutcome::Cash(intake::forecast::number("1/2").unwrap());
        let cases = [
            vec![
                vec![NormativeOutcome::Cash(Q::one()), NormativeOutcome::Cash(Q::zero())],
                vec![NormativeOutcome::Cash(Q::zero()), NormativeOutcome::Cash(Q::one())],
            ],
            vec![
                vec![NormativeOutcome::Cash(Q::one()), NormativeOutcome::Cash(Q::zero())],
                vec![NormativeOutcome::Cash(Q::zero()), NormativeOutcome::Cash(Q::one())],
                vec![NormativeOutcome::Cash(Q::zero()), NormativeOutcome::Void],
                vec![NormativeOutcome::Void, NormativeOutcome::Cash(Q::one())],
            ],
            vec![
                vec![NormativeOutcome::Cash(Q::one()), NormativeOutcome::Cash(Q::zero())],
                vec![NormativeOutcome::Cash(Q::zero()), NormativeOutcome::Review],
                vec![NormativeOutcome::Undefined, half],
            ],
        ];
        for case_rows in &cases {
            let expected = project(case_rows, 0, 1, quote, 0.0);
            let src = prepare_source_column(case_rows, 0).expect("valid binary source");
            let pair = pair_outcomes(case_rows, &src, 1).expect("pair outcomes");
            let got = project_from_pair(&pair, &src.full, quote, 0.0);
            assert!(got == expected, "fast O(|rows|) transport must match reference bit-for-bit");
        }
    }
}
