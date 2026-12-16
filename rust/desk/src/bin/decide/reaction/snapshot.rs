//! Maintain the revisions and freshness clocks behind execution grants. The
//! market may advance while the portfolio worker solves. That changes the
//! exercise of a grant, never the publications used to price it.
use desk::{
    hot_path::market::{Dependency, Input, Publication, Source},
    outcome::menu::Scoped,
};
use exact::name::{Agreement, Party, Quantity, Scoped as Name};
use intake::markets::Markets;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    sync::{mpsc::Sender, Arc},
};
use tape::shm::cells::CellsReader;
use view::{encoding::Encoded, scoped_key, GuardSource, Key, Market};

struct Priced {
    slot: u32,
    stream_id: Option<u64>,
    cut: u64,
    stamp: view::Stamp,
    sequence: u64,
    input: Input,
}

pub(crate) struct Snapshot {
    pub(super) tracker: super::wire::Tracker,
    pub(super) run: u64,
    pub(super) chain: Option<[u8; 32]>,
    pub(super) feed: PathBuf,
    pub(super) prepare: Sender<super::Registration>,
    pub(crate) clocks: Arc<view::market::MarketClocks>,
    menu: Option<(u64, [u8; 32])>,
    prices: Arc<BTreeMap<Source, Result<Priced, &'static str>>>,
    // The next cut is maintained beside the immutable priced cut. A
    // withdrawal is kept explicitly until that new cut becomes current.
    pending: BTreeMap<Source, Option<Result<Priced, &'static str>>>,
    reset: bool,
}

impl Snapshot {
    pub(super) fn open(
        ring: &Path,
        prepare: Sender<super::Registration>,
        tracker: super::wire::Tracker,
    ) -> Result<Self, String> {
        Ok(Self {
            feed: ring.with_extension("changes"),
            prepare,
            tracker,
            chain: None,
            run: CellsReader::open(&ring.with_extension("cells"))
                .map_err(|e| e.to_string())?
                .run(),
            prices: Arc::default(),
            pending: BTreeMap::new(),
            reset: false,
            clocks: Arc::default(),
            menu: None,
        })
    }

    /// The worker binds this exact menu even while a later drain updates
    /// the pending changes. It releases the shared index before completion.
    pub(crate) fn publication(&self) -> Self {
        Self {
            tracker: self.tracker.clone(),
            run: self.run,
            chain: self.chain,
            feed: self.feed.clone(),
            prepare: self.prepare.clone(),
            clocks: Arc::clone(&self.clocks),
            menu: self.menu,
            prices: Arc::clone(&self.prices),
            pending: BTreeMap::new(),
            reset: false,
        }
    }

    pub(crate) fn register(&self, orders: &[view::OrderRequest], record: &serde_json::Value) {
        self.tracker.register(orders, record);
    }

    pub(crate) fn refresh(
        &mut self,
        market: &Market,
        source: &mut Markets,
        clocks: &view::market::MarketClocks,
        changed: &BTreeSet<usize>,
    ) -> Result<(), String> {
        self.advance(market, source, clocks, changed)?;
        let prices = Arc::get_mut(&mut self.prices).ok_or("prior pricing still in flight")?;
        self.menu = None;
        self.chain = None;
        if std::mem::take(&mut self.reset) {
            prices.clear();
        }
        for (name, value) in std::mem::take(&mut self.pending) {
            if let Some(value) = value {
                prices.insert(name, value);
            } else {
                prices.remove(&name);
            }
        }
        Ok(())
    }

    pub(crate) fn advance(
        &mut self,
        market: &Market,
        source: &mut Markets,
        clocks: &view::market::MarketClocks,
        changed: &BTreeSet<usize>,
    ) -> Result<(), String> {
        if self.run != source.run() {
            return Err("valuation and reaction use different writers".into());
        }
        if clocks.revision == 1 {
            self.reset = true;
            self.pending.clear();
            for cell in market.cells() {
                self.book(market, source, &cell.origin, &cell.listing);
            }
        } else {
            for &slot in changed {
                let cell = market
                    .cell(slot)
                    .ok_or("changed book outside the frozen market")?;
                self.book(market, source, &cell.origin, &cell.listing);
            }
        }
        for (party, quantity) in clocks.changed_series() {
            let guard = GuardSource::Stream {
                party: Party::of(Name::of(&party.0, &party.1)),
                quantity: Quantity::of(Name::of(&quantity.0, &quantity.1)),
            };
            let key = Source::Series(party.clone(), quantity.clone());
            self.pending.insert(key, Some(revision(market, source, &guard)));
        }
        Ok(())
    }

    fn book(&mut self, market: &Market, source: &mut Markets, origin: &str, listing: &Agreement) {
        let name = Source::Book(origin.to_owned(), scoped_key(listing.id()));
        if market.book(origin, listing).is_none() {
            self.pending.insert(name, None);
            return;
        }
        let guard = GuardSource::Book {
            origin: origin.to_owned(),
            listing: listing.clone(),
        };
        self.pending.insert(name, Some(revision(market, source, &guard)));
    }

    pub(crate) fn freeze(
        &mut self,
        scoped: &Scoped,
        menu: [u8; 32],
        clocks: Arc<view::market::MarketClocks>,
    ) -> Result<(), String> {
        if clocks.cut != scoped.cut {
            return Err("market clock and menu cite different custody cuts".into());
        }
        self.clocks = clocks;
        self.chain = Some(scoped.chain);
        self.menu = Some((scoped.cut, menu));
        Ok(())
    }

    pub(crate) fn priced(
        &self,
        source: &GuardSource,
        generation: u64,
        menu: [u8; 32],
        max_age_ns: u64,
    ) -> Result<Dependency, &'static str> {
        let price = self
            .prices
            .get(&Source::of(source))
            .ok_or("order depends on a source outside the priced menu")?
            .as_ref()
            .map_err(|e| *e)?;
        if self.menu != Some((generation, menu)) {
            return Err("order references a different priced menu");
        }
        Ok(Dependency {
            source: source.clone(),
            publication: Publication {
                run: self.run,
                generation,
                version: menu,
                slot: price.slot,
                stream_id: price.stream_id,
                cut: price.cut,
                stamp: price.stamp,
            },
            sequence: price.sequence,
            input: price.input.clone(),
            max_age_ns,
        })
    }
}

/// Labels for one publisher and quantity are contiguous. A guard names
/// neither label when there are two, so it must resolve uniquely.
pub(crate) fn measurement<'a>(
    market: &'a Market,
    party: &Party,
    quantity: &Quantity,
) -> Result<&'a view::StreamTickState, &'static str> {
    unique_tick(market, &scoped_key(party.id()), &scoped_key(quantity.id()))
}

fn unique_tick<'a>(
    market: &'a Market,
    party: &Key,
    quantity: &Key,
) -> Result<&'a view::StreamTickState, &'static str> {
    let mut ticks = market
        .stream_ticks()
        .range((party.clone(), quantity.clone(), String::new())..)
        .take_while(|((p, q, _), _)| p == party && q == quantity)
        .map(|(_, tick)| tick);
    let tick = ticks.next().ok_or("missing priced measurement")?;
    if ticks.next().is_some() {
        return Err("ambiguous measurement label");
    }
    Ok(tick)
}

/// The overlay retains the exact seqlock read that materialized the view.
/// Reading the live ladder here would throw away every price that moved.
fn revision(
    market: &Market,
    source: &mut Markets,
    guard: &GuardSource,
) -> Result<Priced, &'static str> {
    let (slot, receipt, stamp, input) = match guard {
        GuardSource::Book { origin, listing } => {
            let priced = market.book(origin, listing).ok_or("missing priced depth")?;
            let slot = source
                .cells()
                .slot(origin, listing.id().registry(), listing.id().code())
                .ok_or("no market slot for priced book")?;
            if source.revision(slot).map(|(_, made)| made.stream_id) != Some(priced.stream_id) {
                return Err("priced depth has a different stream");
            }
            (
                slot,
                priced.cut,
                priced.updated_at,
                Input::Book {
                    epoch: priced.epoch,
                },
            )
        }
        GuardSource::Stream { party, quantity } => {
            let priced = measurement(market, party, quantity)?;
            let cells = source.cells();
            let slot = cells
                .series(
                    (party.id().registry(), party.id().code()),
                    (quantity.id().registry(), quantity.id().code()),
                    priced.stream_label.as_bytes(),
                )
                .ok_or("no slot for priced measurement")?;
            let mut unit = Vec::new();
            priced.unit.encode(&mut unit);
            if cells.series_unit(slot) != Some(unit.as_slice()) {
                return Err("measurement unit changed since valuation");
            }
            let input = Input::series(priced.stream_label.clone(), priced.valid_at.as_ref())?;
            (slot, priced.cut, priced.stamp, input)
        }
    };
    let (sequence, made) = source.revision(slot).ok_or("missing priced revision")?;
    if made.receipt != receipt
        || made.wall_ns != stamp.wall_ns
        || made.monotonic_ns != stamp.monotonic_ns
    {
        return Err("revision does not name the publication used for pricing");
    }
    Ok(Priced {
        slot,
        stream_id: (made.stream_id != 0).then_some(made.stream_id),
        cut: receipt.checked_add(1).ok_or("market receipt overflow")?,
        stamp,
        sequence,
        input,
    })
}
