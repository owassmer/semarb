//! Signed public measurement exposures. Bind full observation identities as
//! data; names are never parsed. The direction is a predictive hypothesis,
//! not an assertion of settlement equivalence. Innovations use arrival-time
//! buckets, with source timestamps used to reject repeats and late vintages.
use super::{count, real, Error, Market, Window};
use exact::instant::UtcInstant;
use exact::num::Cmp;
use std::collections::{BTreeMap, VecDeque};
use view::{scoped_key, Event, Key, Stamp};

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Source {
    pub publisher: Key,
    pub quantity: Key,
    pub stream: String,
}

pub struct Binding {
    pub origin: String,
    pub listing: Key,
    pub source: Source,
    pub increasing: bool,
}

struct Point {
    source_time: UtcInstant,
    at: Stamp,
    seq: u64,
    value: f64,
}

#[derive(Default)]
struct Series {
    last: Option<Point>,
    returns: VecDeque<(u64, f64)>,
    levels: VecDeque<(Stamp, u64, f64)>,
}

#[derive(Default)]
pub(super) struct Drivers {
    series: BTreeMap<Source, Series>,
    links: BTreeMap<Market, BTreeMap<Source, bool>>,
    pub observations: u64,
    pub stale: u64,
}

#[derive(Default)]
pub(super) struct Reading {
    pub records: Vec<u64>,
    pub factors: BTreeMap<u64, f64>,
    pub momentum: f64,
}

impl Drivers {
    pub fn bind(&mut self, link: Binding) -> Result<(), Error> {
        if link.origin.is_empty()
            || link.listing.0.is_empty()
            || link.listing.1.is_empty()
            || link.source.stream.is_empty()
        {
            return Err(Error::MissingSelection);
        }
        let links = self.links.entry((link.origin, link.listing)).or_default();
        if links.contains_key(&link.source) {
            return Err(Error::DuplicateLeg);
        }
        self.series.entry(link.source.clone()).or_default();
        links.insert(link.source, link.increasing);
        Ok(())
    }
    pub fn reset(&mut self) {
        for trace in self.series.values_mut() {
            *trace = Series::default();
        }
    }
    pub fn observe(
        &mut self,
        ev: &Event,
        at: Stamp,
        seq: u64,
        window: Window,
    ) -> Result<(), Error> {
        if self.series.is_empty() {
            return Ok(());
        }
        let Event::StreamTick {
            party,
            quantity,
            stream_label,
            value,
            unit,
            valid_at,
        } = ev
        else {
            return Ok(());
        };
        let key = Source {
            publisher: scoped_key(party.id()),
            quantity: scoped_key(quantity.id()),
            stream: stream_label.clone(),
        };
        let Some(s) = self.series.get_mut(&key) else {
            return Ok(());
        };
        let Some(time) = valid_at else {
            self.stale += 1;
            return Ok(());
        };
        let q = unit.quantity(value);
        let x = if q.is_negative() {
            -real(&q.neg()).map_err(|_| Error::Numerical)?
        } else {
            real(&q).map_err(|_| Error::Numerical)?
        };
        let now = at.monotonic_ns;
        if let Some(prev) = &s.last {
            if time.ticks_ns().compare(prev.source_time.ticks_ns()) != Cmp::Greater
                || now < prev.at.monotonic_ns
            {
                // Do not treat a revised same-time value as a new increment.
                if time == &prev.source_time && x != prev.value {
                    *s = Series::default();
                }
                self.stale += 1;
                return Ok(());
            }
            if now - prev.at.monotonic_ns > window.max_age_ns {
                s.returns.clear();
                s.levels.clear();
            } else {
                let bin = now / window.bucket_ns;
                while s
                    .returns
                    .front()
                    .is_some_and(|(b, _)| bin - *b > window.lookback_ns / window.bucket_ns)
                {
                    s.returns.pop_front();
                }
                let change = x - prev.value;
                if !change.is_finite() {
                    return Err(Error::Numerical);
                }
                if let Some((_, r)) = s.returns.back_mut().filter(|(b, _)| *b == bin) {
                    *r += change;
                } else {
                    s.returns.push_back((bin, change));
                }
            }
        }
        while s
            .levels
            .front()
            .is_some_and(|(stamp, _, _)| now - stamp.monotonic_ns > window.lookback_ns)
        {
            s.levels.pop_front();
        }
        s.levels.push_back((at, seq, x));
        s.last = Some(Point {
            source_time: time.clone(),
            at,
            seq,
            value: x,
        });
        self.observations += 1;
        Ok(())
    }
    pub(super) fn levels(
        &self,
        source: &Source,
    ) -> Result<impl Iterator<Item = &(Stamp, u64, f64)>, Error> {
        Ok(self
            .series
            .get(source)
            .ok_or(Error::MissingDriver)?
            .levels
            .iter())
    }
    pub fn read(&self, key: &Market, at: Stamp, window: Window) -> Result<Reading, Error> {
        let mut out = Reading::default();
        let Some(links) = self.links.get(key) else {
            return Ok(out);
        };
        let now = at.monotonic_ns;
        let bucket = now / window.bucket_ns;
        let mut components = Vec::new();
        for (source, increasing) in links {
            let series = self.series.get(source).ok_or(Error::MissingDriver)?;
            let point = series.last.as_ref().ok_or(Error::MissingDriver)?;
            if point.at.wall_ns > at.wall_ns
                || now
                    .checked_sub(point.at.monotonic_ns)
                    .is_none_or(|d| d > window.max_age_ns)
            {
                return Err(Error::MissingDriver);
            }
            let mut changes = Vec::new();
            for &(b, x) in &series.returns {
                if b <= bucket && bucket - b <= window.lookback_ns / window.bucket_ns && x != 0.0 {
                    changes.push((b, if *increasing { x } else { -x }));
                }
            }
            out.records.push(point.seq);
            if changes.is_empty() {
                continue;
            }
            let norm = changes.iter().fold(0.0_f64, |s, (_, x)| s.hypot(*x));
            if !norm.is_finite() {
                return Err(Error::Numerical);
            }
            for (b, x) in changes {
                components.push((b, x / norm));
            }
        }
        components.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.total_cmp(&b.1)));
        let scale = count(links.len()).sqrt();
        for (b, x) in components {
            if b == bucket {
                out.momentum += x / scale;
            } else {
                *out.factors.entry(b).or_default() += x / scale;
            }
        }
        out.momentum = out.momentum.tanh();
        out.records.sort_unstable();
        Ok(out)
    }
}
