//! Public forecasts, including first-contact assumptions. None of these statistical
//! relationships move collateral, convert cash, or remove a settlement world.
use super::{f, instant_ns, q_f64, Law, Path, Series};
use crate::outcome::upstream::Lognormal;
use exact::name::{Agreement, Scoped};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::OnceLock,
};
use view::{Event, Folded, GuardSource, Key, QuoteGuard};

mod contest;
pub(super) mod hypothesis;
mod surface;
mod transport;

// classified(wire_fact): the annual IV convention is 365 twenty-four-hour days.
const YEAR: f64 = 31_536_000.0;
// classified(estimated_band): annualized 25%-150% volatility envelope before first returns.
pub(super) const INITIAL_VARIANCE: (f64, f64) = (0.25 * 0.25 / YEAR, 1.5 * 1.5 / YEAR);
// classified(estimated_band): prior precision of the model quantile map, in independent windows.
const PRIOR_WINDOWS: f64 = 32.0;
// classified(estimated_band): reserve 5% arbitrary jump or model-failure mass before calibration.
pub(super) const CONTAMINATION: f64 = 0.05;

pub(super) fn calibrate(model: (f64, f64), empirical: (f64, f64), n: u64) -> (f64, f64) {
    let weight = PRIOR_WINDOWS / (PRIOR_WINDOWS + f(n));
    let good = weight * (1.0 - CONTAMINATION);
    (
        good * model.0 + (1.0 - weight) * empirical.0,
        good * model.1 + weight * CONTAMINATION + (1.0 - weight) * empirical.1,
    )
}

/// Beta(1,99) disagreement model on two readings of the same declared publisher.
/// This two-standard-deviation predictive envelope is a prior in K.
pub(super) fn measurement_error(misses: u64, n: u64) -> f64 {
    // classified(estimated_band): one discrepancy in a hundred windows, plus two posterior SDs.
    let count = f(n) + 100.0;
    let p = (f(misses) + 1.0) / count;
    (p + 2.0 * (p * (1.0 - p) / (count + 1.0)).sqrt()).min(1.0)
}

#[derive(Clone)]
struct Input {
    origin: String,
    instrument: Agreement,
    quote: String,
}

struct Exposure {
    base: String,
    counter: String,
    books: Vec<Input>,
}

fn exposures() -> &'static BTreeMap<Series, Exposure> {
    static INDEX: OnceLock<BTreeMap<Series, Exposure>> = OnceLock::new();
    INDEX.get_or_init(|| {
        let mut map = BTreeMap::new();
        for row in include_str!("drivers/exposures.tsv")
            .lines()
            .filter(|r| r.as_bytes().first() != Some(&b'#'))
        {
            let fields: Vec<_> = row.split('\t').collect();
            let [publisher, index, base, counter, origin, registry, code, quote] =
                fields.as_slice()
            else {
                panic!("malformed predictive exposure row")
            };
            let series = Series {
                publisher: super::key(super::PUBLISHER, publisher.as_bytes()),
                id: index.as_bytes().to_vec(),
            };
            let e = map.entry(series).or_insert_with(|| Exposure {
                base: base.to_string(),
                counter: counter.to_string(),
                books: Vec::new(),
            });
            assert!(e.base == *base && e.counter == *counter);
            e.books.push(Input {
                origin: origin.to_string(),
                instrument: Agreement::of(Scoped::of(registry.as_bytes(), code.as_bytes())),
                quote: quote.to_string(),
            });
        }
        map
    })
}

struct Touch {
    guard: QuoteGuard,
    bid: f64,
    ask: f64,
    cut: u64,
    wall_ns: u64,
}

fn touch(market: &view::Market, origin: &str, instrument: &Agreement) -> Option<Touch> {
    let book = market.book(origin, instrument);
    let top = market.top(origin, instrument);
    let (bid, ask, cut, stamp) = match (book, top) {
        (Some(b), t) if t.is_none_or(|q| q.cut <= b.cut) => {
            (b.bids.first()?, b.asks.first()?, b.cut, b.updated_at)
        }
        (_, Some(t)) => (t.bids.first()?, t.asks.first()?, t.cut, t.updated_at),
        _ => return None,
    };
    if !bid.qty.is_positive()
        || !ask.qty.is_positive()
        || bid.price.compare(&ask.price) == exact::num::Cmp::Greater
    {
        return None;
    }
    Some(Touch {
        cut,
        wall_ns: stamp.wall_ns,
        bid: q_f64(&bid.price),
        ask: q_f64(&ask.price),
        guard: QuoteGuard {
            source: GuardSource::Book {
                origin: origin.to_owned(),
                listing: instrument.clone(),
            },
            low: Some(bid.price),
            high: Some(ask.price),
        },
    })
}

#[derive(Clone, Copy)]
struct Midpoint {
    value: f64,
    cut: u64,
    wall_ns: u64,
}

impl Input {
    fn midpoint(&self, market: &view::Market) -> Option<Midpoint> {
        let t = touch(market, &self.origin, &self.instrument)?;
        (t.bid > 0.0).then_some(Midpoint {
            value: (t.bid + t.ask) * 0.5,
            cut: t.cut,
            wall_ns: t.wall_ns,
        })
    }
}

#[derive(Clone)]
struct Anchor {
    listing: &'static Agreement,
    midpoint: Option<Midpoint>,
}

#[derive(Clone, Default)]
pub(super) struct Anchors(BTreeMap<&'static str, Vec<Anchor>>);

impl Anchors {
    pub(super) fn new(market: Option<&view::Market>) -> Self {
        let mut out = Self::default();
        for input in exposures().values().flat_map(|exposure| &exposure.books) {
            out.0.entry(&input.origin).or_default().push(Anchor {
                listing: &input.instrument,
                midpoint: market.and_then(|m| input.midpoint(m)),
            });
        }
        out
    }

    pub(super) fn book(
        &mut self,
        origin: &str,
        listing: &Agreement,
        top: tape::shm::changes::Top,
        made: tape::shm::changes::Made,
    ) {
        let Some(entries) = self.0.get_mut(origin) else {
            return;
        };
        for anchor in entries.iter_mut().filter(|a| a.listing == listing) {
            anchor.midpoint = match (top.held, top.bid, top.ask) {
                (true, Some(bid), Some(ask))
                    if bid.quantity > 0 && ask.quantity > 0 && bid.price > 0 =>
                {
                    let price = |level: tape::shm::changes::Level| {
                        super::fi(level.price) / 10.0_f64.powi(i32::from(level.price_scale))
                    };
                    let (bid, ask) = (price(bid), price(ask));
                    (bid <= ask).then_some(Midpoint {
                        value: (bid + ask) * 0.5,
                        cut: made.receipt,
                        wall_ns: made.wall_ns,
                    })
                }
                _ => None,
            }
        }
    }
}

#[derive(Default, Clone)]
struct Basis {
    reference_ms: i64,
    cut: u64,
    price: f64,
    reference: f64,
    reference_error: f64,
    error: f64,
    trials: u64,
}

#[derive(Default, Clone)]
pub(super) struct Public {
    basis: BTreeMap<(Series, String, Key), Basis>,
}

impl Public {
    pub(super) fn retire(
        &mut self,
        anchors: &mut Anchors,
        origin: &str,
        listing: Option<&Agreement>,
    ) {
        let applies = |who: &str, key: &Key| {
            who == origin
                && listing.is_none_or(|id| id.id().registry() == key.0 && id.id().code() == key.1)
        };
        if let Some(entries) = anchors.0.get_mut(origin) {
            for a in entries
                .iter_mut()
                .filter(|a| listing.is_none_or(|id| id == a.listing))
            {
                a.midpoint = None;
            }
        }
        self.basis.retain(|(_, who, key), _| !applies(who, key));
    }

    pub(super) fn digest(&self) -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(include_bytes!("drivers/exposures.tsv"));
        for ((series, origin, key), b) in &self.basis {
            h.update(origin.len().to_le_bytes());
            h.update(origin.as_bytes());
            for field in [
                &series.publisher.0,
                &series.publisher.1,
                &series.id,
                &key.0,
                &key.1,
            ] {
                h.update(field.len().to_le_bytes());
                h.update(field);
            }
            h.update(b.cut.to_le_bytes());
            h.update(b.reference_ms.to_le_bytes());
            h.update(b.price.to_le_bytes());
            h.update(b.reference.to_le_bytes());
            h.update(b.reference_error.to_le_bytes());
            h.update(b.error.to_le_bytes());
            h.update(b.trials.to_le_bytes());
        }
        h.finalize().into()
    }

    /// Anchor the whole universe of declared leading books at the instant the benchmark
    /// becomes usable. Future book changes predict the next publication through returns,
    /// so neither a price level nor a conversion ratio transfers between quote currencies.
    pub(super) fn record(
        &mut self,
        view: &Folded,
        events: &[Event],
        cut: u64,
        stamp: view::Stamp,
        paths: &BTreeMap<Series, Path>,
    ) -> Result<(), String> {
        self.record_at(
            |input| input.midpoint(&view.market),
            events,
            cut,
            stamp,
            paths,
        )
    }

    pub(super) fn publication(
        &mut self,
        anchors: &Anchors,
        event: &Event,
        cut: u64,
        stamp: view::Stamp,
        paths: &BTreeMap<Series, Path>,
    ) -> Result<(), String> {
        self.record_at(
            |input| {
                anchors
                    .0
                    .get(input.origin.as_str())?
                    .iter()
                    .find(|a| *a.listing == input.instrument)?
                    .midpoint
            },
            std::slice::from_ref(event),
            cut,
            stamp,
            paths,
        )
    }

    fn record_at(
        &mut self,
        midpoint: impl Fn(&Input) -> Option<Midpoint>,
        events: &[Event],
        cut: u64,
        stamp: view::Stamp,
        paths: &BTreeMap<Series, Path>,
    ) -> Result<(), String> {
        for event in events {
            let Event::StreamTick {
                party,
                quantity,
                valid_at: Some(at),
                value,
                unit,
                ..
            } = event
            else {
                continue;
            };
            if party.id().registry() != super::PUBLISHER {
                continue;
            }
            let series = Series {
                publisher: view::scoped_key(party.id()),
                id: quantity.id().code().to_vec(),
            };
            let Some(exposure) = exposures().get(&series) else {
                continue;
            };
            let at_ms = i64::try_from(instant_ns(at)?.div_euclid(1_000_000))
                .map_err(|_| "publisher clock overflow")?;
            let spot = q_f64(&unit.quantity(value));
            if spot <= 0.0 || !spot.is_finite() || !paths.contains_key(&series) {
                continue;
            }
            for input in &exposure.books {
                let Some(t) = midpoint(input) else {
                    continue;
                };
                if t.cut > cut || t.wall_ns > stamp.wall_ns {
                    continue;
                }
                let basis = self
                    .basis
                    .entry((
                        series.clone(),
                        input.origin.clone(),
                        view::scoped_key(input.instrument.id()),
                    ))
                    .or_default();
                if basis.cut != 0 && basis.reference_ms >= at_ms {
                    continue;
                }
                let ratio = t.value / spot;
                if basis.price > 0.0 {
                    let residual = (ratio / basis.price).ln();
                    let unchanged = (spot / basis.reference).ln();
                    basis.trials += 1;
                    basis.reference_error +=
                        (unchanged * unchanged - basis.reference_error) / f(basis.trials);
                    basis.error += (residual * residual - basis.error) / f(basis.trials);
                }
                basis.reference_ms = at_ms;
                basis.reference = spot;
                basis.price = ratio;
                basis.cut = t.cut;
            }
        }
        Ok(())
    }

    pub(super) fn at<'a>(&'a self, view: &'a Folded) -> Market<'a> {
        Market {
            view,
            public: self,
            surfaces: surface::Surfaces::read(view),
        }
    }
}

pub(super) struct Market<'a> {
    view: &'a Folded,
    public: &'a Public,
    surfaces: surface::Surfaces,
}

#[derive(Default)]
pub(super) struct Price {
    pub model: Option<Lognormal>,
    pub engines: BTreeSet<String>,
    pub guards: Vec<QuoteGuard>,
}

impl Market<'_> {
    pub(super) fn condition(
        &self,
        series: &Series,
        calibrated: &mut super::Calibrated,
        knots: &[exact::num::Q],
    ) -> Result<(BTreeSet<String>, Vec<QuoteGuard>), super::Refusal> {
        let mut engines = BTreeSet::new();
        let mut guards = Vec::new();
        let law = &calibrated.law;
        if law.n_observed == law.n_window {
            return Ok((engines, guards));
        }
        for k in knots {
            for strict in [true, false] {
                let cut = law.boundary(k, strict)?;
                let tie = law.program.places.is_none().then_some(strict);
                if calibrated.statistic.crossed(&cut, tie).is_some() {
                    continue;
                }
                let c = q_f64(&cut);
                if calibrated.market.contains_key(&c.to_bits()) {
                    continue;
                }
                // The remaining samples can have a very different break-even
                // level from the final strike, especially in the last seconds.
                let levels = calibrated.statistic.thresholds(law, c)?;
                let price = self.price(series, law, levels);
                if let Some(model) = price.model {
                    calibrated.market.insert(c.to_bits(), model);
                    engines.extend(price.engines);
                    for guard in price.guards {
                        if !guards.contains(&guard) {
                            guards.push(guard)
                        }
                    }
                }
            }
        }
        Ok((engines, guards))
    }

    pub(super) fn price(&self, series: &Series, law: &Law, levels: (f64, f64)) -> Price {
        let mut out = Price::default();
        if law.n_window == law.n_observed {
            return out;
        }
        let Some(exposure) = exposures().get(series) else {
            return out;
        };
        let mut variance = (law.s2_lo, law.s2_hi);
        for (i, level) in [levels.0, levels.1].into_iter().enumerate() {
            if i > 0 && level == levels.0 {
                continue;
            }
            let Some(iv) = self.surfaces.at(exposure, law, level) else {
                continue;
            };
            // A real smile supersedes the initial volatility prior. Retain
            // disagreement with observed variance and both ends of a flat rank.
            if !law.realized_variance && out.engines.is_empty() {
                variance = iv.variance;
            } else {
                variance.0 = variance.0.min(iv.variance.0);
                variance.1 = variance.1.max(iv.variance.1);
            }
            out.guards.extend(iv.guards);
            out.engines.insert("options surface".into());
        }
        // Compare each basis-adjusted quote with persistence on identical benchmark
        // increments. Pool correlated venues as a convex mixture, never independent
        // confirmations. Include disagreement between forecasts in the envelope.
        let mut lower = 0.0;
        let mut upper = 0.0;
        let mut weight = 0.0;
        for input in &exposure.books {
            let Some(t) = touch(&self.view.market, &input.origin, &input.instrument) else {
                continue;
            };
            let Some(b) = self.public.basis.get(&(
                series.clone(),
                input.origin.clone(),
                view::scoped_key(input.instrument.id()),
            )) else {
                continue;
            };
            if b.reference_ms != law.reference_ms || t.cut <= b.cut || t.bid <= 0.0 {
                continue;
            }
            // classified(estimated_band): one bp initial common-quote basis error,
            // three for a distinct quote asset, updated by realized log-basis changes.
            let prior = if input.quote == exposure.counter {
                0.0001_f64
            } else {
                0.0003_f64
            };
            let risk = prior.powi(2) + b.error * f(b.trials);
            let persistence = prior.powi(2) + b.reference_error * f(b.trials);
            let noise = (risk / (1.0 + f(b.trials))).sqrt();
            let w = persistence / (persistence + risk);
            lower += w * (t.bid / b.price * (-noise).exp() - law.reference);
            upper += w * (t.ask / b.price * noise.exp() - law.reference);
            weight += 1.0;
            out.guards.push(t.guard);
            out.engines.insert(format!("{} lead", input.origin));
        }
        if !out.engines.is_empty() {
            let mean = if weight > 0.0 {
                (
                    law.reference + lower / weight,
                    law.reference + upper / weight,
                )
            } else {
                (law.reference, law.reference)
            };
            let Ok(model) = Lognormal::new(mean, variance) else {
                return Price::default();
            };
            out.model = Some(model);
        }
        out
    }
}
