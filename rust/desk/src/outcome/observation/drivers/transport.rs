//! An observable price is evidence even when its venue cannot take an order.
//! Transport only the cash events forced by a stated row of the relation.
//! A wildcard on either side keeps every compatible outcome possible.
use super::{touch, BTreeMap, BTreeSet, GuardSource, Key, Market, QuoteGuard};
use crate::outcome::{
    credal::Law,
    menu::{claim_key, resolution_of, Scoped},
    observation::{down, q_f64, up},
    Resolution,
};
use exact::num::{Cmp, Q};
use reading::semantic::egraph::{Allowed, LoweredJointRelation, NormativeOutcome, WallAuthority};
use view::scoped_key;

type Target = (String, Key);
type Guards = BTreeMap<Target, Vec<QuoteGuard>>;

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
        // Quote bias, loss of priority and settlement disagreement are model
        // uncertainty. Neither touch states a frequency or executable fill.
        let ambiguity = super::CONTAMINATION + error;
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
                zero = true
            } else if q.is_positive() && full.is_none_or(|prior| prior == q) {
                full = Some(q)
            } else {
                return Err("market quote requires declared conversion for graded cash");
            }
        }
        if let Some(outcome) = resolution_of(dst) {
            if !targets.contains(&outcome) {
                targets.push(outcome)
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
                if matches!(&row[i],NormativeOutcome::Cash(q) if q.is_positive()!=paid) {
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
            [false, false] => 1.0 - super::CONTAMINATION - error,
        };
        let lower = down(floor(excluded).max(0.0));
        let upper = up((1.0 - floor(allowed)).min(1.0));
        if lower.is_positive() || upper != Q::one() {
            projected.push((outcome, lower, upper))
        }
    }
    Ok(projected)
}

impl Market<'_> {
    fn quotes(&self, needed: &BTreeSet<Key>) -> BTreeMap<Key, Vec<Indication>> {
        let mut quotes = BTreeMap::<Key, Vec<Indication>>::new();
        if needed.is_empty() {
            return quotes;
        }
        for cell in self.view.market.cells() {
            let key = scoped_key(cell.listing.id());
            if !needed.contains(&key) {
                continue;
            }
            let Some(t) = touch(self.view, &cell.origin, &cell.listing) else {
                continue;
            };
            quotes.entry(key).or_default().push(Indication {
                bid: t.bid,
                ask: t.ask,
                guards: vec![t.guard],
                engine: cell.origin.clone(),
            });
        }
        let ticks = self.view.market.stream_ticks();
        // Native Gamma quotes refer to the listed market, not to its title,
        // event, or a token which happens to have a similar name.
        for key in needed {
            let Ok(code) = std::str::from_utf8(&key.1) else {
                continue;
            };
            for row in include_str!("quotes.tsv")
                .lines()
                .filter(|r| r.as_bytes().first() != Some(&b'#'))
            {
                let fields: Vec<_> = row.split('\t').collect();
                let [registry, issuer, origin, measure, bid_key, ask_key] = fields.as_slice()
                else {
                    panic!("invalid quote declaration")
                };
                if key.0 != registry.as_bytes() {
                    continue;
                }
                let get = |name: &str| {
                    let identity = (
                        (issuer.as_bytes().to_vec(), origin.as_bytes().to_vec()),
                        (
                            measure.as_bytes().to_vec(),
                            format!("{code}:{name}").into_bytes(),
                        ),
                        code.to_owned(),
                    );
                    ticks.get(&identity)
                };
                let (Some(b), Some(a)) = (get(bid_key), get(ask_key)) else {
                    continue;
                };
                if a.cut != b.cut || a.unit != b.unit {
                    continue;
                }
                let bid = b.unit.quantity(&b.value);
                let ask = a.unit.quantity(&a.value);
                quotes.entry(key.clone()).or_default().push(Indication {
                    bid: q_f64(&bid),
                    ask: q_f64(&ask),
                    engine: origin.to_string(),
                    guards: vec![
                        QuoteGuard {
                            source: GuardSource::Stream {
                                party: b.party.clone(),
                                quantity: b.quantity.clone(),
                            },
                            low: Some(b.value.clone()),
                            high: None,
                        },
                        QuoteGuard {
                            source: GuardSource::Stream {
                                party: a.party.clone(),
                                quantity: a.quantity.clone(),
                            },
                            low: None,
                            high: Some(a.value.clone()),
                        },
                    ],
                });
            }
        }
        quotes
    }

    pub(in crate::outcome::observation) fn transport(
        &self,
        lowered: &LoweredJointRelation,
        scoped: &Scoped,
        laws: &mut Vec<Law>,
        dependencies: &mut Guards,
        engines: &mut BTreeMap<String, u64>,
        refuse: &mut impl FnMut(&str),
    ) {
        let mut active = BTreeMap::<Key, BTreeSet<String>>::new();
        let mut scales = BTreeMap::new();
        for claim in scoped.menus.iter().flat_map(|m| &m.domain.claims) {
            if let reading::outcome::Law::Complement { full, .. } = &claim.settlement.law {
                scales.insert((claim.origin.clone(), claim.listing.clone()), full.clone());
            }
            active
                .entry(claim.listing.clone())
                .or_default()
                .insert(claim.origin.clone());
        }
        let factors = || lowered.factors.iter().chain(&lowered.credal_factors);
        let needed = factors()
            .filter(|factor| {
                factor
                    .claims
                    .iter()
                    .any(|c| active.contains_key(&claim_key(c)))
            })
            .flat_map(|factor| factor.claims.iter().map(claim_key))
            .collect();
        let sources = self.quotes(&needed);
        let mut unique = BTreeSet::new();
        for price in self.contests(&scales) {
            let (origin, listing) = &price.target;
            let (lower, upper) = price.bounds;
            let guards = dependencies.entry(price.target.clone()).or_default();
            for guard in price.guards {
                if !guards.contains(&guard) {
                    guards.push(guard)
                }
            }
            laws.push(Law::World {
                at: vec![(
                    origin.clone(),
                    listing.clone(),
                    Resolution::Determined(price.full),
                )],
                lower,
                upper,
            });
            unique.insert((price.engine, price.target));
        }
        for factor in factors() {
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
                                        guards.push(guard.clone())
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
            .at(&folded)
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
        assert!(q_f64(&lo) > 0.55 && q_f64(&hi) < 0.68);
        rows.push(vec![no, NormativeOutcome::Review]);
        assert!(high(&rows).unwrap().1.is_zero());
        rows.push(vec![yes, NormativeOutcome::Review]);
        assert!(high(&rows).is_none());
    }
}
