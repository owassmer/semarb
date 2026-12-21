//! Open-universe cross-venue link calibration & live cross-oracle empirical basis tracking for
//! System One (`ACCEPTANCE.md` D2–D4/C2).
//!
//! Zero closed venue/ticker enumerations, zero hand-written stop-word/phrase tables, and zero
//! hardcoded basis constants:
//! - Cross-venue candidate discovery runs in GLiNER2.5's dense semantic embedding space (inside
//!   [`crate::semantic::native::live_reader::AsyncLiveReader`]) and scores pairs with exact
//!   permutation-equivariant 5-way zero-decode classification. [`CrossVenueIndex`] stores verified
//!   links and tracks real empirical settlement calibration `(resolved_pairs, disagreements)`
//!   strictly inside calibrated credal `K`.
//! - [`OracleBasisTracker`] observes live co-timed `StreamTick`s across distinct publishers of one
//!   price scale (e.g., CF Benchmarks vs. Chainlink) and computes exact empirical basis bands
//!   `(samples, min_diff, max_diff)` directly from live ticks so cross-oracle threshold claims
//!   couple cleanly inside calibrated credal `K`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use exact::num::{Cmp, Q};

use super::egraph::ClaimKey;

// classified(estimated_band): minimum co-timed tick samples before emitting a cross-oracle empirical basis band
const MIN_BASIS_SAMPLES: u64 = 10;
// classified(measured_machine): rolling co-timed tick window retained per live publisher series
const MAX_SERIES_RING: usize = 256;
// classified(estimated_band): maximum relative discrepancy (5% = 1/20) to recognize two distinct publishers track one underlying price scale
const MAX_SCALE_RATIO_DENOM: u64 = 20;

/// Verified cross-venue settlement relationship strictly inside calibrated credal `K`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CrossVenueLinkKind {
    SameYes,
    Opposite,
    LeftImpliesRight,
    RightImpliesLeft,
}

impl CrossVenueLinkKind {
    pub fn flip(self) -> Self {
        match self {
            Self::SameYes => Self::SameYes,
            Self::Opposite => Self::Opposite,
            Self::LeftImpliesRight => Self::RightImpliesLeft,
            Self::RightImpliesLeft => Self::LeftImpliesRight,
        }
    }
}

#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct CrossVenueStats {
    pub indexed_listings: usize,
    pub links: usize,
    pub resolved_pairs: u64,
    pub disagreements: u64,
    pub oracle_bands: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CrossVenueLink {
    pub left: ClaimKey,
    pub right: ClaimKey,
    pub kind: CrossVenueLinkKind,
    pub reader_version: String,
}

/// Verified cross-venue link table and empirical settlement-pair calibrator.
#[derive(Default)]
pub struct CrossVenueIndex {
    /// Active listings currently tracked for cross-venue discovery.
    active: BTreeSet<ClaimKey>,
    /// Verified active cross-venue links keyed by canonical ordered pair `(min, max)`.
    links: BTreeMap<(ClaimKey, ClaimKey), CrossVenueLink>,
    /// Reverse adjacency `claim -> peer claims` for O(degree) restatement.
    peers: BTreeMap<ClaimKey, BTreeSet<ClaimKey>>,
    /// Settled boolean payout (`true` = positive award, `false` = zero award) for calibration.
    settled_paid: BTreeMap<ClaimKey, bool>,
    /// Pairs already counted in empirical `(resolved_pairs, disagreements)`.
    counted_pairs: BTreeSet<(ClaimKey, ClaimKey)>,
    pub resolved_pairs: u64,
    pub disagreements: u64,
}

impl CrossVenueIndex {
    /// Track an active listing in the cross-venue registry set.
    pub fn track_listing(&mut self, claim: ClaimKey) {
        self.active.insert(claim);
    }

    /// Retract an ended or withdrawn listing from the active set (retaining settled outcomes
    /// for empirical pair calibration).
    pub fn remove_listing(&mut self, claim: &ClaimKey) {
        self.active.remove(claim);
    }

    /// Install a verified cross-venue link, returning `true` if newly inserted or updated.
    pub fn install_link(
        &mut self,
        left: ClaimKey,
        right: ClaimKey,
        kind: CrossVenueLinkKind,
        reader_version: String,
    ) -> bool {
        if left.registry == right.registry || left == right {
            return false;
        }
        let key = ordered_pair(&left, &right);
        let oriented = if left <= right { kind } else { kind.flip() };
        let link = CrossVenueLink {
            left: key.0.clone(),
            right: key.1.clone(),
            kind: oriented,
            reader_version,
        };
        let changed = self.links.get(&key) != Some(&link);
        if changed {
            self.links.insert(key.clone(), link);
            self.peers.entry(key.0.clone()).or_default().insert(key.1.clone());
            self.peers.entry(key.1.clone()).or_default().insert(key.0.clone());
            self.maybe_score_settled(&key);
        }
        changed
    }

    /// Record a claim's final binary settlement outcome (`paid_positive`), scoring any linked
    /// cross-venue pair whose other leg has also settled to maintain exact empirical
    /// `(resolved_pairs, disagreements)` for `WallAuthority::Inferred`.
    pub fn observe_settlement(&mut self, claim: &ClaimKey, paid_positive: bool) -> bool {
        self.settled_paid.insert(claim.clone(), paid_positive);
        let Some(peers) = self.peers.get(claim).cloned() else {
            return false;
        };
        let mut updated = false;
        for peer in peers {
            let pair = ordered_pair(claim, &peer);
            if self.maybe_score_settled(&pair) {
                updated = true;
            }
        }
        updated
    }

    fn maybe_score_settled(&mut self, pair: &(ClaimKey, ClaimKey)) -> bool {
        if self.counted_pairs.contains(pair) {
            return false;
        }
        let Some(link) = self.links.get(pair) else {
            return false;
        };
        let (Some(&left_paid), Some(&right_paid)) = (
            self.settled_paid.get(&pair.0),
            self.settled_paid.get(&pair.1),
        ) else {
            return false;
        };
        let agrees = match link.kind {
            CrossVenueLinkKind::SameYes => left_paid == right_paid,
            CrossVenueLinkKind::Opposite => left_paid != right_paid,
            CrossVenueLinkKind::LeftImpliesRight => !left_paid || right_paid,
            CrossVenueLinkKind::RightImpliesLeft => !right_paid || left_paid,
        };
        self.counted_pairs.insert(pair.clone());
        self.resolved_pairs += 1;
        if !agrees {
            self.disagreements += 1;
        }
        true
    }

    /// Every verified cross-venue link anchored on `claim` (where `claim == link.left`, avoiding
    /// duplicate edge emission across the two clauses).
    pub fn anchored_links(&self, claim: &ClaimKey) -> Vec<&CrossVenueLink> {
        let Some(peers) = self.peers.get(claim) else {
            return Vec::new();
        };
        peers
            .iter()
            .filter_map(|peer| {
                let pair = ordered_pair(claim, peer);
                let link = self.links.get(&pair)?;
                (&link.left == claim).then_some(link)
            })
            .collect()
    }

    pub fn link_count(&self) -> usize {
        self.links.len()
    }

    pub fn indexed_count(&self) -> usize {
        self.active.len()
    }

    pub fn linked_claims(&self) -> Vec<ClaimKey> {
        self.peers.keys().cloned().collect()
    }
}

fn ordered_pair(a: &ClaimKey, b: &ClaimKey) -> (ClaimKey, ClaimKey) {
    if a <= b {
        (a.clone(), b.clone())
    } else {
        (b.clone(), a.clone())
    }
}

/// Live publisher series identity `(publisher_code, series_id)`.
pub type PublisherSeries = (Vec<u8>, String);

/// Empirical basis band between two distinct live publishers of one price scale:
/// across `samples` co-timed seconds, `min_diff <= S_left(t) - S_right(t) <= max_diff`.
#[derive(Clone, PartialEq, Eq)]
pub struct OracleBasisBand {
    pub left: PublisherSeries,
    pub right: PublisherSeries,
    pub samples: u64,
    pub min_diff: Q,
    pub max_diff: Q,
}

/// Pure data-driven live cross-oracle basis tracker (zero hardcoded publisher or ticker names).
#[derive(Default)]
pub struct OracleBasisTracker {
    /// Rolling window of recent `(second_ms, value)` ticks per live publisher series.
    recent: BTreeMap<PublisherSeries, VecDeque<(i64, Q)>>,
    /// Co-timed lookup `second_ms -> Vec<(series, value)>` bounded to the active rolling horizon.
    by_second: BTreeMap<i64, Vec<(PublisherSeries, Q)>>,
    /// Observed empirical basis bands keyed by canonical ordered `(left, right)` with `left.0 != right.0`.
    bands: BTreeMap<(PublisherSeries, PublisherSeries), OracleBasisBand>,
    /// Already-observed `(left, right, second_ms)` to guarantee each second counts at most once.
    seen_seconds: BTreeMap<(PublisherSeries, PublisherSeries), i64>,
}

impl OracleBasisTracker {
    /// Observe one whole-second live publisher tick and update any empirical cross-publisher basis
    /// band whose series published a value at the same second within 5% price scale.
    /// Returns any newly updated `(left, right)` series pair that reached `MIN_BASIS_SAMPLES`.
    pub fn observe_tick(
        &mut self,
        series: PublisherSeries,
        second_ms: i64,
        value: Q,
    ) -> Vec<(PublisherSeries, PublisherSeries)> {
        if !value.is_positive() {
            return Vec::new();
        }
        let ring = self.recent.entry(series.clone()).or_default();
        if ring.back().is_some_and(|(ts, _)| *ts == second_ms) {
            return Vec::new();
        }
        if ring.len() >= MAX_SERIES_RING {
            if let Some((old_ts, _)) = ring.pop_front() {
                if let Some(entries) = self.by_second.get_mut(&old_ts) {
                    entries.retain(|(s, _)| s != &series);
                    if entries.is_empty() {
                        self.by_second.remove(&old_ts);
                    }
                }
            }
        }
        ring.push_back((second_ms, value.clone()));

        let mut updated = Vec::new();
        if let Some(peers) = self.by_second.get(&second_ms) {
            for (other_series, other_val) in peers {
                // Only couple distinct publishers (different oracle feeds).
                if other_series.0 == series.0 {
                    continue;
                }
                if !same_price_scale(&value, other_val) {
                    continue;
                }
                let (left, right, diff) = if series <= *other_series {
                    (series.clone(), other_series.clone(), value.sub(other_val))
                } else {
                    (other_series.clone(), series.clone(), other_val.sub(&value))
                };
                let key = (left.clone(), right.clone());
                if self.seen_seconds.get(&key) == Some(&second_ms) {
                    continue;
                }
                self.seen_seconds.insert(key.clone(), second_ms);
                let band = self.bands.entry(key.clone()).or_insert_with(|| OracleBasisBand {
                    left,
                    right,
                    samples: 0,
                    min_diff: diff.clone(),
                    max_diff: diff.clone(),
                });
                let widened = band.samples == 0
                    || diff.compare(&band.min_diff) == Cmp::Less
                    || diff.compare(&band.max_diff) == Cmp::Greater;
                if diff.compare(&band.min_diff) == Cmp::Less {
                    band.min_diff = diff.clone();
                }
                if diff.compare(&band.max_diff) == Cmp::Greater {
                    band.max_diff = diff;
                }
                band.samples += 1;
                if band.samples == MIN_BASIS_SAMPLES
                    || (band.samples > MIN_BASIS_SAMPLES
                        && (widened || band.samples.is_power_of_two()))
                {
                    updated.push(key);
                }
            }
        }
        self.by_second
            .entry(second_ms)
            .or_default()
            .push((series, value));
        updated
    }

    /// Return the calibrated empirical basis band `(samples, min_diff, max_diff)` for
    /// `S_a - S_b` when at least `MIN_BASIS_SAMPLES` co-timed observations exist.
    pub fn basis_band(
        &self,
        a: &PublisherSeries,
        b: &PublisherSeries,
    ) -> Option<(u64, Q, Q)> {
        if a.0 == b.0 {
            return None;
        }
        if a <= b {
            let band = self.bands.get(&(a.clone(), b.clone()))?;
            (band.samples >= MIN_BASIS_SAMPLES)
                .then(|| (band.samples, band.min_diff.clone(), band.max_diff.clone()))
        } else {
            let band = self.bands.get(&(b.clone(), a.clone()))?;
            (band.samples >= MIN_BASIS_SAMPLES).then(|| {
                (
                    band.samples,
                    band.max_diff.neg(),
                    band.min_diff.neg(),
                )
            })
        }
    }

    /// All distinct publisher series empirically coupled to `series` with `samples >= MIN_BASIS_SAMPLES`.
    pub fn coupled_peers(&self, series: &PublisherSeries) -> Vec<(PublisherSeries, u64, Q, Q)> {
        let mut out = Vec::new();
        for band in self.bands.values() {
            if band.samples < MIN_BASIS_SAMPLES {
                continue;
            }
            if &band.left == series {
                out.push((
                    band.right.clone(),
                    band.samples,
                    band.min_diff.clone(),
                    band.max_diff.clone(),
                ));
            } else if &band.right == series {
                out.push((
                    band.left.clone(),
                    band.samples,
                    band.max_diff.neg(),
                    band.min_diff.neg(),
                ));
            }
        }
        out
    }

    pub fn active_band_count(&self) -> usize {
        self.bands
            .values()
            .filter(|b| b.samples >= MIN_BASIS_SAMPLES)
            .count()
    }
}

/// True iff `|a - b| * 20 <= max(a, b)` (within 5% price scale, exact rational arithmetic).
fn same_price_scale(a: &Q, b: &Q) -> bool {
    let diff = a.sub(b);
    let abs_diff = if diff.is_negative() { diff.neg() } else { diff };
    let scale = if a.compare(b) == Cmp::Greater { a } else { b };
    let scaled = abs_diff.mul(&Q::from_u64(MAX_SCALE_RATIO_DENOM));
    scaled.compare(scale) != Cmp::Greater
}

#[cfg(test)]
mod tests {
    use super::*;

    fn claim(reg: &str, code: &str) -> ClaimKey {
        ClaimKey {
            registry: reg.to_owned(),
            code: code.to_owned(),
        }
    }

    fn q_i64(v: i64) -> Q {
        if v >= 0 {
            Q::from_u64(v.unsigned_abs())
        } else {
            Q::from_u64(v.unsigned_abs()).neg()
        }
    }

    #[test]
    fn cross_venue_index_calibrates_settlements_and_flips_implication_direction() {
        let mut idx = CrossVenueIndex::default();
        let k = claim("kalshi/market", "KXNBA-LAL-BOS-20261220");
        let p = claim("polymarket-us/market", "nba-lakers-celtics-20261220");

        idx.track_listing(k.clone());
        idx.track_listing(p.clone());
        assert_eq!(idx.indexed_count(), 2);

        // Passing (p, k) where p > k with LeftImpliesRight canonicalizes to (k, p) RightImpliesLeft.
        assert!(idx.install_link(
            p.clone(),
            k.clone(),
            CrossVenueLinkKind::LeftImpliesRight,
            "semarb/gliner2.5/test".to_owned(),
        ));
        let anchored = idx.anchored_links(&k);
        assert_eq!(anchored.len(), 1);
        assert_eq!(anchored[0].kind, CrossVenueLinkKind::RightImpliesLeft);
        assert!(idx.anchored_links(&p).is_empty());

        // Empirical settlement: p=YES, k=YES agrees with p => k.
        assert!(!idx.observe_settlement(&k, true));
        assert_eq!(idx.resolved_pairs, 0);
        assert!(idx.observe_settlement(&p, true));
        assert_eq!(idx.resolved_pairs, 1);
        assert_eq!(idx.disagreements, 0);
    }

    #[test]
    fn oracle_basis_tracker_computes_exact_cross_publisher_basis_band_without_hardcoding() {
        let mut tracker = OracleBasisTracker::default();
        let cfb: PublisherSeries = (b"cf benchmarks".to_vec(), "BRTI".to_owned());
        let cl: PublisherSeries = (b"chainlink".to_vec(), "BTC/USD".to_owned());
        let eth: PublisherSeries = (b"chainlink".to_vec(), "ETH/USD".to_owned());

        for sec in 0..12i64 {
            let ts = 1_797_800_000_000 + sec * 1_000;
            let base = Q::from_u64(95_000 + u64::try_from(sec).expect("pos") * 10);
            let basis = q_i64(sec - 5); // basis in [-5, +6]
            let _ = tracker.observe_tick(cfb.clone(), ts, base.add(&basis));
            let _ = tracker.observe_tick(cl.clone(), ts, base);
            // ETH at $3,500 is >5% away from $95,000 -> never falsely paired with BTC!
            let _ = tracker.observe_tick(eth.clone(), ts, Q::from_u64(3_500));
        }

        let (samples, min_d, max_d) = tracker
            .basis_band(&cfb, &cl)
            .expect("empirical basis band established after >= 10 co-timed ticks");
        assert_eq!(samples, 12);
        assert!(min_d == q_i64(-5));
        assert!(max_d == q_i64(6));
        assert!(
            tracker.basis_band(&cfb, &eth).is_none(),
            "different-scale asset must never couple"
        );
        // Antisymmetry check: basis(cl - cfb) == [-max_d, -min_d] = [-6, +5].
        let (s2, rev_min, rev_max) = tracker.basis_band(&cl, &cfb).expect("reverse band");
        assert_eq!(s2, 12);
        assert!(rev_min == q_i64(-6));
        assert!(rev_max == q_i64(5));
    }
}
