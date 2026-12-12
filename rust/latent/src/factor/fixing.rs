//! Continuous source prior for an equally spaced arithmetic-average fixing.
//! A driftless level diffusion is a predictive hypothesis, never a venue rule.
use super::{count, real, Error, Filter, Market};
use exact::name::Agreement;
use exact::num::Q;
use std::collections::{BTreeMap, VecDeque};
use std::time::Duration;
use view::{scoped_key, TopQuote, View};

pub struct Average {
    pub start_ns: u64,
    pub length_ns: u64,
    pub samples: usize,
    pub strike: Q,
    pub lookback_ns: u64,
    pub min_span_ns: u64,
    pub max_age_ns: u64,
}

struct Point {
    seq: u64,
    wall: u64,
    mono: u64,
    level: f64,
    width: f64,
}
#[derive(Default)]
pub(super) struct Quotes(BTreeMap<Market, VecDeque<Point>>);
impl Quotes {
    pub fn update(&mut self, key: Market, q: &TopQuote, history: u64) -> Result<(), Error> {
        let series = self.0.entry(key).or_default();
        let (Some(b), Some(a)) = (q.bids.first(), q.asks.first()) else {
            series.clear();
            return Ok(());
        };
        let (bid, ask) = (
            real(&b.price).map_err(|_| Error::InvalidTouch)?,
            real(&a.price).map_err(|_| Error::InvalidTouch)?,
        );
        if ask <= bid || !b.qty.is_positive() || !a.qty.is_positive() {
            series.clear();
            return Ok(());
        }
        let now = q.updated_at.monotonic_ns;
        if series
            .back()
            .is_some_and(|p| p.mono >= now || p.wall >= q.updated_at.wall_ns)
        {
            series.clear();
        }
        while series.front().is_some_and(|p| now - p.mono > history) {
            series.pop_front();
        }
        series.push_back(Point {
            seq: q.cut,
            wall: q.updated_at.wall_ns,
            mono: now,
            level: 0.5 * (bid + ask),
            width: ask - bid,
        });
        Ok(())
    }
}

impl Filter {
    /// Variance of an average of future diffusion levels is variance rate
    /// times integral of the squared fraction of still-unseen sample weights.
    /// This query is deliberately pre-window: it never guesses past fixings.
    pub fn average_above(
        &self,
        view: &View,
        origin: &str,
        source: &Agreement,
        a: &Average,
    ) -> Result<(Q, Vec<u64>), Error> {
        let (p, records, _) = self.average_factors(view, origin, source, a)?;
        Ok((p, records))
    }

    /// The covariance is the Gram matrix of synchronized changes plus
    /// independent spread noise. A common receipt is one shock, not one
    /// independent draw per constituent. These loadings require equal horizons.
    pub fn average_factors(
        &self,
        view: &View,
        origin: &str,
        source: &Agreement,
        a: &Average,
    ) -> Result<(Q, Vec<u64>, super::Exposure), Error> {
        let mut loadings = BTreeMap::new();
        if a.samples == 0
            || a.length_ns == 0
            || a.min_span_ns == 0
            || a.min_span_ns > a.lookback_ns
            || a.lookback_ns > self.window.lookback_ns
            || a.max_age_ns == 0
        {
            return Err(Error::Dimension);
        }
        let quotes = self
            .quotes
            .0
            .get(&(origin.to_owned(), scoped_key(source.id())))
            .ok_or(Error::MissingDriver)?;
        let last = quotes.back().ok_or(Error::MissingDriver)?;
        if view
            .top_quote(origin, source)
            .is_none_or(|q| q.cut != last.seq)
            || last.wall >= a.start_ns
            || view.is_in_maintenance(origin)
        {
            return Err(Error::MissingDriver);
        }
        let mut first = last;
        let mut variation = last.width * last.width;
        let mut seqs = vec![last.seq];
        for prev in quotes.iter().rev().skip(1) {
            if last.mono - prev.mono > a.lookback_ns {
                break;
            }
            if first.mono - prev.mono > a.max_age_ns {
                return Err(Error::StaleBook);
            }
            variation += (first.level - prev.level).powi(2);
            let movement = (first.level - prev.level) / last.width;
            if movement != 0.0 {
                loadings.insert(first.seq, movement);
            }
            first = prev;
            seqs.push(prev.seq);
        }
        let span = last.mono - first.mono;
        if span < a.min_span_ns {
            return Err(Error::MissingDriver);
        }
        let n = count(a.samples);
        let seconds = |ns| Duration::from_nanos(ns).as_secs_f64();
        let horizon = seconds(a.start_ns - last.wall)
            + seconds(a.length_ns) * (n - 1.0) * (2.0 * n - 1.0) / (6.0 * n * n);
        let var = variation / seconds(span) * horizon;
        let strike = real(&a.strike).map_err(|_| Error::Numerical)?;
        if !var.is_finite() || var <= 0.0 {
            return Err(Error::Numerical);
        }
        let z = (last.level - strike) / var.sqrt();
        let p = 0.5 * libm::erfc(-z * std::f64::consts::FRAC_1_SQRT_2);
        let smoothed = (1_000_000.0 * p + 0.5) / 1_000_001.0;
        seqs.reverse();
        Ok((
            crate::projection::dyadic(smoothed).map_err(|_| Error::Numerical)?,
            seqs,
            super::Exposure {
                yes: smoothed,
                select_yes: true,
                loadings,
            },
        ))
    }
}
