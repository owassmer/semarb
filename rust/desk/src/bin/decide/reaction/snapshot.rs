//! Maintain the revisions and freshness clocks behind execution grants. The
//! market may advance while the portfolio worker solves. That changes the
//! exercise of a grant, never the publications used to price it.
use desk::{
    hot_path::market::{Dependency, Input, Publication, Source},
    outcome::menu::{book_observed_ns, Scoped},
};
use exact::name::{Agreement, Party, Quantity, Scoped as Name};
use intake::markets::Markets;
use std::{
    collections::{BTreeMap, BTreeSet},
    hash::{DefaultHasher, Hash, Hasher},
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
    pub(crate) clocks: Arc<Clocks>,
    stamps: BTreeMap<(String, u64), BTreeMap<u64, usize>>,
    menu: Option<(u64, [u8; 32])>,
    prices: BTreeMap<Source, Result<Priced, &'static str>>,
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
            prices: BTreeMap::new(),
            clocks: Arc::default(),
            stamps: BTreeMap::new(),
            menu: None,
        })
    }

    pub(crate) fn register(&self, orders: &[view::OrderRequest], record: &serde_json::Value) {
        self.tracker.register(orders, record);
    }

    pub(crate) fn refresh(
        &mut self,
        market: &Market,
        source: &mut Markets,
        dirty: &mut Dirty,
        changed: &BTreeSet<usize>,
    ) -> Result<(), String> {
        self.menu = None;
        self.chain = None;
        if self.run != source.run() {
            return Err("valuation and reaction use different writers".into());
        }
        if dirty.reset {
            self.clocks = Arc::default();
            self.stamps.clear();
            self.prices.clear();
            for cell in market.cells() {
                self.book(market, source, &cell.origin, &cell.listing);
            }
            for (party, quantity, _) in market.stream_ticks().keys() {
                dirty.series.insert((party.clone(), quantity.clone()));
            }
            dirty.reset = false;
        } else {
            for &slot in changed {
                let cell = market
                    .cell(slot)
                    .ok_or("changed book outside the frozen market")?;
                self.book(market, source, &cell.origin, &cell.listing);
            }
        }
        for (party, quantity) in std::mem::take(&mut dirty.series) {
            let guard = GuardSource::Stream {
                party: Party::of(Name::of(&party.0, &party.1)),
                quantity: Quantity::of(Name::of(&quantity.0, &quantity.1)),
            };
            let key = Source::Series(party.clone(), quantity.clone());
            let tick = unique_tick(market, &party, &quantity);
            let clocks = Arc::make_mut(&mut self.clocks);
            match tick {
                Ok(tick) => {
                    clocks
                        .streams
                        .insert((party, quantity), tick.stamp.monotonic_ns);
                }
                Err(_) => {
                    clocks.streams.remove(&(party, quantity));
                }
            }
            self.prices.insert(key, revision(market, source, &guard));
        }
        Ok(())
    }

    fn book(&mut self, market: &Market, source: &mut Markets, origin: &str, listing: &Agreement) {
        let key = (origin.to_owned(), scoped_key(listing.id()));
        let clocks = Arc::make_mut(&mut self.clocks);
        if let Some((stream, ns)) = clocks.books.remove(&key) {
            if stream != 0 {
                let socket = (origin.to_owned(), stream);
                let stamps = self.stamps.get_mut(&socket).expect("indexed stream");
                let count = stamps.get_mut(&ns).expect("indexed book");
                *count -= 1;
                if *count == 0 {
                    stamps.remove(&ns);
                }
                if let Some((&last, _)) = stamps.last_key_value() {
                    clocks.liveness.insert(socket, last);
                } else {
                    clocks.liveness.remove(&socket);
                    self.stamps.remove(&socket);
                }
            }
        }
        let name = Source::Book(key.0.clone(), key.1.clone());
        let Some((stream, ns)) = market.cell_of(origin, listing).and_then(book_stamp) else {
            self.prices.remove(&name);
            return;
        };
        if stream != 0 {
            let counts = self.stamps.entry((origin.to_owned(), stream)).or_default();
            *counts.entry(ns).or_default() += 1;
        }
        clocks.insert(key, stream, ns);
        let guard = GuardSource::Book {
            origin: origin.to_owned(),
            listing: listing.clone(),
        };
        self.prices.insert(name, revision(market, source, &guard));
    }

    pub(crate) fn freeze(&mut self, scoped: &Scoped, menu: [u8; 32]) {
        self.chain = Some(scoped.chain);
        self.menu = Some((scoped.cut, menu));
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

type BookKey = (String, Key);

#[derive(Default)]
pub(crate) struct Dirty {
    pub(crate) reset: bool,
    pub(crate) series: BTreeSet<(Key, Key)>,
}

impl Dirty {
    pub(crate) fn step(&mut self, step: &intake::FoldOutcome) {
        for event in &step.events {
            if let view::Event::StreamTick {
                party, quantity, ..
            } = event
            {
                self.series
                    .insert((scoped_key(party.id()), scoped_key(quantity.id())));
            }
        }
    }
}

fn book_stamp(cell: &view::market::Cell) -> Option<(u64, u64)> {
    cell.book
        .as_ref()
        .map(|b| (b.stream_id, b.updated_at.monotonic_ns))
        .or_else(|| {
            cell.top
                .as_ref()
                .map(|t| (t.stream_id, t.updated_at.monotonic_ns))
        })
}

// A pricing worker can outlive its publication. Copy only pages it still
// holds when the next cut arrives. The hash partitions storage only. Every
// lookup and update still compares the complete origin and listing.
type Page = BTreeMap<BookKey, (u64, u64)>;

#[derive(Clone, Default, Debug, PartialEq, Eq)]
struct Books(BTreeMap<u8, Arc<Page>>);

impl Books {
    fn address(key: &BookKey) -> u8 {
        let mut hash = DefaultHasher::new();
        key.hash(&mut hash);
        hash.finish().to_le_bytes()[0]
    }

    fn page(&self, key: &BookKey) -> Option<&Page> {
        self.0.get(&Self::address(key)).map(Arc::as_ref)
    }

    fn remove(&mut self, key: &BookKey) -> Option<(u64, u64)> {
        let address = Self::address(key);
        let page = Arc::make_mut(self.0.get_mut(&address)?);
        let old = page.remove(key);
        if page.is_empty() {
            self.0.remove(&address);
        }
        old
    }

    fn page_mut(&mut self, key: &BookKey) -> &mut Page {
        Arc::make_mut(self.0.entry(Self::address(key)).or_default())
    }
}

#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub(crate) struct Clocks {
    books: Books,
    pub(crate) liveness: BTreeMap<(String, u64), u64>,
    pub(crate) streams: BTreeMap<(Key, Key), u64>,
}

impl Clocks {
    fn insert(&mut self, key: BookKey, stream: u64, ns: u64) {
        if stream != 0 {
            let last = self.liveness.entry((key.0.clone(), stream)).or_default();
            *last = (*last).max(ns);
        }
        self.books.page_mut(&key).insert(key, (stream, ns));
    }

    pub(crate) fn at(market: &Market) -> Self {
        let mut clocks = Self::default();
        for cell in market.cells() {
            if let Some((stream, ns)) = book_stamp(cell) {
                clocks.insert(
                    (cell.origin.clone(), scoped_key(cell.listing.id())),
                    stream,
                    ns,
                );
            }
        }
        for (party, quantity, _) in market.stream_ticks().keys() {
            if let Ok(tick) = unique_tick(market, party, quantity) {
                clocks
                    .streams
                    .insert((party.clone(), quantity.clone()), tick.stamp.monotonic_ns);
            }
        }
        clocks
    }

    pub(crate) fn observed(&self, key: &BookKey) -> Option<u64> {
        let &(stream, ns) = self.books.page(key)?.get(key)?;
        Some(book_observed_ns(&self.liveness, &key.0, stream, ns))
    }
}
