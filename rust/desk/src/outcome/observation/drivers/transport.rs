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

/// Return all target resolutions forced (or excluded) by the low and high
/// source grades, including non-bijective rows and explicit refund states.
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
    fn quotes(&self, needed: &BTreeSet<Key>, index: &Projection) -> BTreeMap<Key, Vec<Indication>> {
        let mut quotes = BTreeMap::<Key, Vec<Indication>>::new();
        if needed.is_empty() {
            return quotes;
        }
        for key in needed {
            for &slot in index.slots.get(key).into_iter().flatten() {
                let Some(cell) = self.view.market.cell(slot) else {
                    continue;
                };
                let Some(t) = touch(&self.view.market, &cell.origin, &cell.listing) else {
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
            .filter_map(|id| self.view.market.stream_ticks().get(id))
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

    pub(in crate::outcome::observation) fn transport(
        &self,
        target_key: &Key,
        factors: &[std::sync::Arc<JointFactor>],
        index: &Projection,
        output: &mut super::super::delta::Block,
    ) {
        let super::super::delta::Block {
            laws,
            guards: dependencies,
            engines,
            refusals,
            ..
        } = output;
        let mut refuse = |why: &str| *refusals.entry(why.to_owned()).or_default() += 1;
        let active = &index.members;
        let needed = factors
            .iter()
            .filter(|factor| {
                factor
                    .claims
                    .iter()
                    .any(|c| active.contains_key(&claim_key(c)))
            })
            .flat_map(|factor| factor.claims.iter().map(claim_key))
            .collect();
        let sources = self.quotes(&needed, index);
        let mut unique = BTreeSet::new();
        for factor in factors {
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
            if error >= 1.0 {
                refuse("unreliable public quote relation");
                continue;
            }
            for (i, source) in factor.claims.iter().enumerate() {
                let Some(books) = sources.get(&claim_key(source)) else {
                    continue;
                };
                for (j, target) in factor.claims.iter().enumerate() {
                    if source == target {
                        continue;
                    }
                    let key = claim_key(target);
                    if key != *target_key {
                        continue;
                    }
                    let Some(origins) = active.get(&key) else {
                        continue;
                    };
                    for quote in books {
                        let bounds = match project(rows, i, j, quote, error) {
                            Ok(bounds) => bounds,
                            Err(why) => {
                                refuse(why);
                                continue;
                            }
                        };
                        for origin in origins {
                            for (outcome, lower, upper) in &bounds {
                                if lower.compare(upper) == Cmp::Greater {
                                    refuse("contradictory market relation");
                                    continue;
                                }
                                let target = (origin.clone(), key.clone());
                                unique.insert((quote.engine.clone(), target.clone()));
                                let guards = dependencies.entry(target).or_default();
                                for guard in &quote.guards {
                                    if !guards.contains(guard) {
                                        guards.push(guard.clone());
                                    }
                                }
                                laws.push(Law::World {
                                    at: vec![(origin.clone(), key.clone(), outcome.clone())],
                                    lower: lower.clone(),
                                    upper: upper.clone(),
                                });
                            }
                        }
                    }
                }
            }
        }
        for (engine, _) in unique {
            *engines.entry(format!("{engine} cross-claim")).or_default() += 1;
        }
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
            .quotes(&BTreeSet::from([key.clone()]), &Projection::default());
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
    }
}
