//! A queue is depleted by aggressive flow on its own side. Treat market
//! prints as evidence about that flow, never as fills of our own order.
use super::{q_f64, Side, Trials};
use crate::outcome::{bootstrap::print_probability, sleeve::u64_to_f64, Leg};
use exact::num::{Cmp, Q};
use std::collections::{BTreeMap, HashMap};
use view::Key;

// classified(measured_machine): cap per-listing print dirty log before one bulk evidence sync
const MAX_DIRTY_PRINTS: usize = 32_768;

#[derive(Clone, Default)]
struct Volume {
    count: u64,
    units: f64,
}

use crate::markout::Limit as Price;

/// Prints are counted only over observed time. A gap in the feed closes the
/// current segment: its observed time is banked with its prints, and the
/// gap itself counts neither as time nor as missing prints.
#[derive(Clone, Default)]
pub(super) struct Flow {
    /// The first observation of the current segment, and the latest.
    start: Option<u64>,
    last: Option<u64>,
    /// Nanoseconds observed in segments a gap closed.
    banked_ns: u64,
    // One key for each *resting* side. An aggressive buy consumes an ask.
    prices: BTreeMap<(String, Key, bool), BTreeMap<Price, Volume>>,
    evidence: sha2_checkpoint::Sha256,
    /// Per-listing print counter for incremental snapshot reuse (derived, not persisted).
    versions: BTreeMap<(String, Key), u64>,
    /// Derived incremental dirty tracking for O(|changed|) `FillEvidence` sealing.
    change_seq: u64,
    bulk_gen: u32,
    dirty_log: Vec<(u64, (String, Key))>,
    dirty_pos: HashMap<(String, Key), usize>,
}

#[derive(Clone, Copy)]
pub(crate) struct Contact {
    pub whole: f64,
    pub any: f64,
}

impl Flow {
    pub fn start(&mut self, monotonic_ns: u64) {
        self.start.get_or_insert(monotonic_ns);
        if self.last.is_none_or(|last| last < monotonic_ns) {
            self.last = Some(monotonic_ns);
        }
    }

    /// The feed skipped observations: bank the segment observed before them.
    pub fn gap(&mut self) {
        use sha2_checkpoint::Digest;
        if let (Some(start), Some(last)) = (self.start.take(), self.last.take()) {
            let observed = last.checked_sub(start).expect("a segment ends after it starts");
            self.banked_ns = self.banked_ns.checked_add(observed).expect("observed nanoseconds fit in 64 bits");
        }
        self.evidence.update(b"G");
    }

    pub fn digest(&self) -> [u8; 32] {
        use sha2_checkpoint::Digest;
        let mut digest = self.evidence.clone();
        if let Some(start) = self.start {
            digest.update(start.to_le_bytes());
        }
        digest.update(self.banked_ns.to_le_bytes());
        digest.finalize().into()
    }

    pub fn print(&mut self, origin: &str, key: Key, taker: Option<Side>, price: &Q, quantity: &Q) {
        use sha2_checkpoint::Digest;
        use view::encoding::Encoded;
        let Some(taker) = taker else { return };
        if !quantity.is_positive() {
            return;
        }
        let mut bytes = Vec::new();
        origin.to_owned().encode(&mut bytes);
        key.encode(&mut bytes);
        taker.encode(&mut bytes);
        price.encode(&mut bytes);
        quantity.encode(&mut bytes);
        self.evidence.update(&bytes);
        let name = (origin.to_owned(), key.clone());
        let counter = self.versions.entry(name.clone()).or_default();
        *counter += 1;
        self.change_seq = self.change_seq.wrapping_add(1);
        if let Some(&pos) = self.dirty_pos.get(&name) {
            self.dirty_log[pos].0 = self.change_seq;
        } else if self.dirty_log.len() < MAX_DIRTY_PRINTS {
            let pos = self.dirty_log.len();
            self.dirty_log.push((self.change_seq, name.clone()));
            self.dirty_pos.insert(name, pos);
        } else {
            self.bulk_gen = self.bulk_gen.wrapping_add(1);
            self.dirty_log.clear();
            self.dirty_pos.clear();
        }
        let volume = self
            .prices
            .entry((origin.to_owned(), key, taker == Side::Sell))
            .or_default()
            .entry(Price(price.clone()))
            .or_default();
        volume.count += 1;
        volume.units += q_f64(quantity);
    }

    pub(super) fn tracks(&self, name: &(String, Key)) -> bool {
        [true, false].iter().any(|&buy| self.prices.contains_key(&(name.0.clone(), name.1.clone(), buy)))
    }

    pub fn contact(&self, snapshot: &crate::outcome::menu::PricingSnapshot, leg: &Leg, now: view::Stamp) -> Option<Contact> {
        let name = (leg.origin.clone(), leg.listing.clone());
        let (bids, asks) = book_of(snapshot, &name)?;
        contact_of(&self.prints_of(&name), &bids, &asks, &close_of(snapshot, &name), self.clock(), leg, now)
    }

    /// The flow's clock: the current segment's first observation and the banked time.
    pub(super) fn clock(&self) -> FlowClock {
        FlowClock { start: self.start, banked_ns: self.banked_ns }
    }

    /// Per-listing print revision for incremental evidence snapshots.
    pub(super) fn version(&self, name: &(String, Key)) -> Option<u64> {
        self.versions.get(name).copied()
    }

    pub(super) fn tracking(&self) -> (u32, u64) {
        (self.bulk_gen, self.change_seq)
    }

    pub(super) fn dirty_since(
        &self,
        bulk_gen: u32,
        since_seq: u64,
    ) -> Option<impl Iterator<Item = &(String, Key)> + '_> {
        if bulk_gen != self.bulk_gen {
            return None;
        }
        Some(
            self.dirty_log
                .iter()
                .filter(move |(seq, _)| *seq > since_seq)
                .map(|(_, name)| name),
        )
    }

    /// Every listing key currently tracked by `Flow` (used only on cold `FillsSnapshot` build).
    pub(super) fn all_tracked_names(&self) -> impl Iterator<Item = &(String, Key)> + '_ {
        self.versions.keys()
    }

    /// The prints counted on one listing, by resting side.
    pub(super) fn prints_of(&self, name: &(String, Key)) -> ListingPrints {
        let side = |buy: bool| self.prices.get(&(name.0.clone(), name.1.clone(), buy)).cloned();
        ListingPrints { buy: side(true), sell: side(false) }
    }
}

/// The flow's clock, as a snapshot holds it.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct FlowClock {
    start: Option<u64>,
    banked_ns: u64,
}

/// The prints counted on one listing, by resting side.
#[derive(Clone, Default)]
pub(super) struct ListingPrints {
    buy: Option<BTreeMap<Price, Volume>>,
    sell: Option<BTreeMap<Price, Volume>>,
}

impl ListingPrints {
    pub(super) fn any(&self) -> bool {
        self.buy.is_some() || self.sell.is_some()
    }
}

/// A listing's scheduled trading close, as the print flow reads it.
#[derive(Clone, PartialEq, Eq)]
pub(super) enum Close {
    Declared(exact::instant::UtcInstant),
    Absent,
    Conflicting,
}

/// The listing's book levels, bids then asks, from a pricing snapshot.
pub(super) fn book_of(
    snapshot: &crate::outcome::menu::PricingSnapshot,
    name: &(String, Key),
) -> Option<(Vec<exact::schema::BookLevel>, Vec<exact::schema::BookLevel>)> {
    let cell = snapshot.index.cell(name)?;
    let book = cell.book.as_ref()?;
    Some((book.bids.iter().collect(), book.asks.iter().collect()))
}

/// The listing's scheduled trading close from a pricing snapshot.
pub(super) fn close_of(
    snapshot: &crate::outcome::menu::PricingSnapshot,
    name: &(String, Key),
) -> Close {
    let close = match snapshot.listing(name) {
        Some(listing) => listing.scheduled_trading_close(),
        None => view::state::ScheduledTradingClose::Absent,
    };
    match close {
        view::state::ScheduledTradingClose::Declared(t) => Close::Declared(t),
        view::state::ScheduledTradingClose::Absent => Close::Absent,
        view::state::ScheduledTradingClose::Conflicting(_) => Close::Conflicting,
    }
}

/// The contact rate of a resting leg at `now`, from the listing's prints, its book and close,
/// and the flow's clock: the live flow and a cut's evidence both price through this.
pub(super) fn contact_of(
    prints: &ListingPrints,
    bids: &[exact::schema::BookLevel],
    asks: &[exact::schema::BookLevel],
    close: &Close,
    clock: FlowClock,
    leg: &Leg,
    now: view::Stamp,
) -> Option<Contact> {
    {
        let buy = leg.side == Side::Buy;
        let prices = if buy { prints.buy.as_ref() } else { prints.sell.as_ref() }?;
        let mut volume = Volume::default();
        let crosses = |price: &Q| match price.compare(&leg.limit) {
            Cmp::Less => buy,
            Cmp::Equal => true,
            Cmp::Greater => !buy,
        };
        for (price, v) in prices {
            if crosses(&price.0) {
                volume.count += v.count;
                volume.units += v.units;
            }
        }
        if volume.count == 0 {
            return None;
        }
        let ahead = if buy { bids } else { asks };
        let queue: f64 = ahead
            .iter()
            .take_while(|l| {
                if buy {
                    l.price.compare(&leg.limit) != Cmp::Less
                } else {
                    l.price.compare(&leg.limit) != Cmp::Greater
                }
            })
            .map(|l| q_f64(&l.qty))
            .sum();
        let current = now.monotonic_ns.checked_sub(clock.start?)?;
        let elapsed = u64_to_f64(clock.banked_ns.checked_add(current)?);
        if elapsed <= 0.0 {
            return None;
        }
        // A full-fill floor uses no more future time than the flow
        // observed. Do not extrapolate today's rate to an annual expiry.
        let ns = match close {
            Close::Declared(t) => q_f64(&t.ticks_ns().to_q().sub(&Q::from_u64(now.wall_ns))).min(elapsed),
            Close::Absent => elapsed,
            Close::Conflicting => return None,
        };
        if ns <= 0.0 {
            return None;
        }
        Some(Contact {
            whole: print_probability(
                volume.count,
                volume.units,
                queue + q_f64(&leg.quantity),
                ns / elapsed,
            ),
            any: print_probability(volume.count, volume.units, 0.0, ns / elapsed),
        })
    }
}

pub(super) fn floor(trials: Trials, center: f64) -> Q {
    super::down(trials.contact_floor(center))
}

use crate::outcome::observation::checkpoint::record;
record!(Flow { start, last, banked_ns, prices, evidence; derive versions, change_seq, bulk_gen, dirty_log, dirty_pos });
record!(Volume { count, units });

#[cfg(test)]
mod tests {
    use super::Flow;

    #[test]
    fn a_gap_banks_observed_time_and_counts_none_of_its_own() {
        let mut flow = Flow::default();
        flow.start(10);
        flow.start(25);
        flow.gap();
        assert_eq!((flow.start, flow.last, flow.banked_ns), (None, None, 15));
        // Prints in the gap were never counted; its time is not either.
        flow.start(100);
        flow.start(130);
        assert_eq!((flow.start, flow.last, flow.banked_ns), (Some(100), Some(130), 15));
        flow.gap();
        flow.gap();
        assert_eq!(flow.banked_ns, 45);
    }
}
