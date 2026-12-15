//! Freeze just the priced revisions a funded alternative can consume. The
//! market may advance while the portfolio worker solves. That changes the
//! exercise of a grant, never the publications used to price it.
use desk::{
    hot_path::market::{Dependency, Input, Publication},
    outcome::{
        menu::{book_liveness_map, Scoped},
        observation::Fixings,
    },
};
use exact::name::{Agreement, Party, Quantity, Scoped as Name};
use intake::markets::Markets;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    sync::mpsc::Sender,
};
use tape::shm::cells::CellsReader;
use view::{encoding::Encoded, scoped_key, GuardSource, Key, Market, QuoteGuard};

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Source {
    Book(String, Key),
    Series(Key, Key),
}

impl Source {
    fn of(source: &GuardSource) -> Self {
        match source {
            GuardSource::Book { origin, listing } => {
                Self::Book(origin.clone(), scoped_key(listing.id()))
            }
            GuardSource::Stream { party, quantity } => {
                Self::Series(scoped_key(party.id()), scoped_key(quantity.id()))
            }
        }
    }
}

struct Priced {
    publication: Publication,
    sequence: u64,
    input: Input,
}

pub(crate) struct Snapshot {
    pub(super) tracker: super::wire::Tracker,
    pub(super) run: u64,
    pub(super) chain: Option<[u8; 32]>,
    pub(super) feed: PathBuf,
    pub(super) prepare: Sender<super::Registration>,
    pub(crate) liveness: BTreeMap<(String, u64), u64>,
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
            liveness: BTreeMap::new(),
        })
    }

    pub(crate) fn register(&self, orders: &[view::OrderRequest], record: &serde_json::Value) {
        self.tracker.register(orders, record);
    }

    pub(crate) fn freeze<'a>(
        &mut self,
        market: &Market,
        source: &mut Markets,
        scoped: &Scoped,
        fixings: &Fixings,
        guards: impl Iterator<Item = &'a QuoteGuard>,
        menu: [u8; 32],
    ) -> Result<(), String> {
        self.prices.clear();
        self.chain = None;
        if self.run != source.run() {
            return Err("valuation and reaction use different writers".into());
        }
        self.liveness = book_liveness_map(market);
        let mut capture = |guard: &GuardSource| {
            self.prices
                .entry(Source::of(guard))
                .or_insert_with(|| revision(market, source, guard, scoped.cut, menu));
        };
        // A ladder can support many price, size and portfolio alternatives.
        // Intern its borrowed name before constructing owned dependencies.
        let mut books = BTreeSet::new();
        for group in &scoped.menus {
            for alternative in &group.alternatives {
                for leg in &alternative.legs {
                    books.insert((&leg.origin, &leg.listing));
                }
            }
        }
        for (origin, listing) in books {
            capture(&GuardSource::Book {
                origin: origin.clone(),
                listing: Agreement::of(Name::of(&listing.0, &listing.1)),
            });
        }
        for guard in guards {
            capture(&guard.source);
        }
        for branch in fixings.values().flatten() {
            capture(&branch.guard.source);
        }
        self.chain = Some(scoped.chain);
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
        if price.publication.generation != generation || price.publication.version != menu {
            return Err("order references a different priced menu");
        }
        Ok(Dependency {
            source: source.clone(),
            publication: price.publication,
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
    let first = (
        scoped_key(party.id()),
        scoped_key(quantity.id()),
        String::new(),
    );
    let mut ticks = market
        .stream_ticks()
        .range(first..)
        .map(|(_, tick)| tick)
        .take_while(|tick| tick.party == *party && tick.quantity == *quantity);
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
    generation: u64,
    version: [u8; 32],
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
        publication: Publication {
            run: source.run(),
            slot,
            stream_id: (made.stream_id != 0).then_some(made.stream_id),
            generation,
            version,
            cut: receipt.checked_add(1).ok_or("market receipt overflow")?,
            stamp,
        },
        sequence,
        input,
    })
}
