//! One consumer of ordered market changes, shared with the decision tally.
//! Every published value contributes to its own fixing, even if the latest
//! cell has already advanced by the time this process reads the batch.
use super::{drivers::Anchors, Head};
use exact::{
    instant::{Precision, UtcInstant},
    name::{Clock, Party, Quantity, Scoped},
    num::{Int, Mag, PosMag, PosQ, Sign},
    unit::UnitSpec,
};
use intake::markets::{Markets, Observed, Overlaid, SeriesTick};
use std::sync::Arc;
use tape::shm::{
    cells::{SeriesValue, NO_VALID_TIME},
    changes::Made,
};
use view::{Event, Market, Stamp, StreamTickState};

fn stated_time(t: &SeriesTick) -> Option<UtcInstant> {
    t.valid_ns.map(|ns| {
        UtcInstant::on(
            Clock::of(Scoped::of(b"published", &t.name.party.1)),
            Int::of(Sign::Pos, Mag::from_u64(ns)),
            Precision::of(PosMag::one()),
        )
    })
}

fn publication(tick: SeriesTick) -> Result<(Event, u64, Stamp), String> {
    if *tick.unit.scale() != PosQ::one() {
        return Err("a published quantity has a second wire multiplier".into());
    }
    let valid_at = stated_time(&tick);
    let name = Arc::unwrap_or_clone(tick.name);
    let stream_label = String::from_utf8(name.label).map_err(|_| "invalid stream label")?;
    let event = Event::StreamTick {
        party: Party::of(Scoped::of(&name.party.0, &name.party.1)),
        quantity: Quantity::of(Scoped::of(&name.quantity.0, &name.quantity.1)),
        stream_label,
        valid_at,
        unit: Arc::unwrap_or_clone(tick.unit),
        value: tick.value,
    };
    Ok((
        event,
        tick.made.receipt,
        Stamp {
            wall_ns: tick.made.wall_ns,
            monotonic_ns: tick.made.monotonic_ns,
        },
    ))
}

impl Head {
    /// A replacement mapping has no continuous quote history with the old
    /// ring. Keep actual fixing samples, corrections and spent risk.
    pub fn interrupt_market(&mut self) {
        self.anchors = Anchors::new(None);
        self.public.reset_basis();
    }


    /// `source` is advanced once. The same receipt order is visible to
    /// the market, the observation head and the other tally consumers.
    pub fn overlay(
        &mut self,
        market: &mut Market,
        source: &mut Markets,
        mut each: impl FnMut(Observed),
    ) -> Result<Overlaid, String> {
        // Keep the preceding publication across calls. The depth snapshot in
        // Market may already include a later write from another socket.
        // An ordered attachment sees every publication from zero. A
        // series cell can already contain the next record before the run
        // that publishes it is visible. Only a snapshot with a prior
        // prefix needs to initialize its observation basis from cells.
        let start = source.position();
        let mut anchors = std::mem::take(&mut self.anchors);
        let mut batch = Vec::new();
        let overlaid = source
            .overlay(market, |change| {
                match &change {
                    Observed::Book {
                        origin,
                        listing,
                        top,
                        depth,
                        ..
                    } => {
                        // A close can select an earlier live socket. Its quote
                        // retains the original observation time and receipt.
                        let selected = Made {
                            receipt: depth.receipt, stream_id: depth.stream_id,
                            wall_ns: depth.wall_ns, monotonic_ns: depth.monotonic_ns,
                        };
                        anchors.book(origin, listing, *top, selected);
                        self.public.index_book(origin, &view::scoped_key(listing.id()));
                    }
                    Observed::Series(tick) => batch.push(self.consume(tick.clone(), &anchors)),
                    Observed::Discontinuity { .. } => {
                        // An overwrite invalidates the old book basis. The observations
                        // already established on tape are retained. Never fill a missing
                        // second with a neighboring tick.
                        anchors = Anchors::new(None);
                        self.public.reset_basis();
                    }
                    Observed::Origin { origin, .. } => {
                        self.public.retire(&mut anchors, origin, None)
                    }
                    Observed::Ended {
                        origin, listing, ..
                    }
                    | Observed::Lifecycle {
                        origin, listing, ..
                    } => self.public.retire(&mut anchors, origin, Some(listing)),
                    Observed::Print { .. } => {}
                }
                each(change)
            })
            .map_err(|e| format!("market overlay: {e}"));
        self.anchors = anchors;
        let mut overlaid = overlaid?;
        // The producer holds the mutable market until the batch ends. Only
        // materializing the latest tick is deferred, never its basis at issue.
        for tick in batch {
            Self::apply(market, tick?)?;
        }
        if overlaid.reread && start != 0 {
            self.refresh(market, source, &mut overlaid.reads)?;
        }
        Ok(overlaid)
    }

    fn consume(
        &mut self,
        tick: SeriesTick,
        anchors: &Anchors,
    ) -> Result<(Event, u64, Stamp), String> {
        let (event, cut, stamp) = publication(tick)?;
        self.observe(&event)?;
        self.public
            .publication(anchors, &event, cut, stamp, &self.paths, &self.units)?;
        Ok((event, cut, stamp))
    }

    fn apply(market: &mut Market, (event, cut, stamp): (Event, u64, Stamp)) -> Result<(), String> {
        let Event::StreamTick {
            party,
            quantity,
            stream_label,
            value,
            unit,
            valid_at,
        } = event
        else {
            return Err("a series publication lost its tick".into());
        };
        let key = (
            view::scoped_key(party.id()),
            view::scoped_key(quantity.id()),
            stream_label.clone(),
        );
        market.tick(
            key,
            StreamTickState {
                party,
                quantity,
                stream_label,
                value,
                unit,
                valid_at,
                stamp,
                cut,
            },
        );
        Ok(())
    }

    fn refresh(&mut self, market: &mut Market, source: &mut Markets, reads: &mut Vec<intake::markets::CellWitness>) -> Result<(), String> {
        let mut current = Vec::new();
        let mut state = SeriesValue::default();
        for slot in 0..source.cells().named() {
            let Some(name) = source.cells().series_name(slot) else {
                continue;
            };
            let Some(witness) = source.read_series(slot, &mut state)? else {
                continue;
            };
            reads.push(witness);
            let label = std::str::from_utf8(&name.label).map_err(|_| "invalid cell label")?;
            let key = (name.party.clone(), name.quantity.clone(), label.to_owned());
            if market
                .stream_ticks()
                .get(&key)
                .is_some_and(|tick| tick.cut >= state.receipt)
            {
                continue;
            }
            let value = intake::book_cells::series_quantity(state.value, state.scale, state.flags)
                .ok_or_else(|| format!("series slot {slot} requires the tape at receipt {}", state.receipt))?;
            let bytes = source.cells().series_unit(slot).ok_or("series lacks its unit")?;
            let unit: UnitSpec =
                view::encoding::decode_all(bytes).map_err(|_| "invalid series unit")?;
            let made = Made {
                receipt: state.receipt,
                stream_id: state.stream_id,
                wall_ns: state.wall_ns,
                monotonic_ns: state.monotonic_ns,
            };
            current.push(SeriesTick {
                name: Arc::new(name),
                unit: Arc::new(unit),
                made,
                value,
                valid_ns: (state.flags & NO_VALID_TIME == 0).then_some(state.valid_ns),
            });
        }
        current.sort_by_key(|tick| tick.made.receipt);
        let anchors = Anchors::new(Some(market));
        anchors.index(&mut self.public);
        for tick in current {
            Self::apply(market, self.consume(tick, &anchors)?)?
        }
        self.anchors = anchors;
        Ok(())
    }
}
