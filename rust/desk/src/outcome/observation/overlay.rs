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
use std::sync::{atomic::AtomicBool, Arc};
use tape::shm::{
    cells::{SeriesValue, NO_VALID_TIME},
    changes::{Made, Top},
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

/// The forecast fold consumes no ladder levels. Its top must carry
/// the selected socket's stamps, which can predate the closing socket.
enum ForecastChange {
    Book(Arc<str>, Arc<exact::name::Agreement>, Top, Made),
    Tick(SeriesTick),
    Retire(String, Option<exact::name::Agreement>),
    Reset,
}

impl ForecastChange {
    fn project(change: &Observed<'_>) -> Option<Self> {
        Some(match change {
            Observed::Book { origin, listing, top, depth, .. } => Self::Book(
                origin.clone(),
                listing.clone(),
                *top,
                Made {
                    receipt: depth.receipt,
                    stream_id: depth.stream_id,
                    wall_ns: depth.wall_ns,
                    monotonic_ns: depth.monotonic_ns,
                },
            ),
            Observed::Series(tick) => Self::Tick(tick.clone()),
            Observed::Origin { origin, .. } => Self::Retire(origin.clone(), None),
            Observed::Ended { origin, listing, .. }
            | Observed::Lifecycle { origin, listing, .. } => {
                Self::Retire(origin.clone(), Some(listing.clone()))
            }
            Observed::Discontinuity { .. } => Self::Reset,
            Observed::Print { .. } => return None,
        })
    }
}

type Publication = Result<(Event, u64, Stamp), String>;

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
        each: impl FnMut(Observed),
    ) -> Result<Overlaid, String> {
        self.overlay_bounded(market, source, usize::MAX, std::time::Duration::MAX, None, each)
    }

    /// Bounded variant of [`Self::overlay`] for the background empirical accumulator thread:
    /// processes at most `max_entries` entries or `max_duration` wall time (yielding early at a
    /// whole-receipt boundary if `yield_flag` is raised by the hot decision loop).
    pub fn overlay_bounded(
        &mut self,
        market: &mut Market,
        source: &mut Markets,
        max_entries: usize,
        max_duration: std::time::Duration,
        yield_flag: Option<&AtomicBool>,
        mut each: impl FnMut(Observed),
    ) -> Result<Overlaid, String> {
        // Keep the preceding publication across calls. The depth snapshot in
        // Market may already include a later write from another socket.
        // An ordered attachment sees every publication from zero. A
        // series cell can already contain the next record before the run
        // that publishes it is visible. Only a snapshot with a prior
        // prefix needs to initialize its observation basis from cells.
        let start = source.position();
        // Keep small drains inline. On a burst, hand the owned fold to a single persistent
        // `"desk-overlay"` worker thread (avoiding ephemeral OS thread spawns & mimalloc arena
        // abandonment on every 10 ms empirical slice) while intake verifies immutable depth and
        // the other consumers observe prints on this thread. At most QUEUED full chunks wait.
        // classified(measured_machine): amortize the worker handoff over a compact batch.
        const CHUNK: usize = 256;
        // On the 083936 burst this kept both siblings busy.
        // classified(measured_machine): at most 8,192 queued observations, 32 chunks of 256.
        const QUEUED: usize = 32;
        type OverlayReply = (Head, Vec<Publication>);
        type OverlayWorkerHandle = (
            std::sync::mpsc::SyncSender<Vec<ForecastChange>>,
            std::sync::mpsc::Receiver<OverlayReply>,
        );
        type OverlayJob = (
            Head,
            std::sync::mpsc::Receiver<Vec<ForecastChange>>,
            std::sync::mpsc::SyncSender<OverlayReply>,
        );
        fn overlay_worker() -> &'static std::sync::Mutex<std::sync::mpsc::Sender<OverlayJob>> {
            static WORKER: std::sync::OnceLock<
                std::sync::Mutex<std::sync::mpsc::Sender<OverlayJob>>,
            > = std::sync::OnceLock::new();
            WORKER.get_or_init(|| {
                let (job_tx, job_rx) = std::sync::mpsc::channel::<OverlayJob>();
                std::thread::Builder::new()
                    .name("desk-overlay".into())
                    .spawn(move || {
                        while let Ok((mut head, rx, reply_tx)) = job_rx.recv() {
                            let batch = head.forecasts(rx.into_iter().flatten());
                            let _ = reply_tx.send((head, batch));
                        }
                    })
                    .expect("desk overlay worker thread");
                std::sync::Mutex::new(job_tx)
            })
        }
        let mut delegated = false;
        let mut worker: Option<OverlayWorkerHandle> = None;
        let mut pending = Vec::new();
        let overlaid = source.overlay_bounded_with_yield(
            market,
            max_entries,
            max_duration,
            yield_flag,
            |change| {
                if let Some(input) = ForecastChange::project(&change) {
                    pending.push(input);
                    if pending.len() == CHUNK {
                        let (tx, _) = worker.get_or_insert_with(|| {
                            let head = std::mem::replace(
                                self,
                                Head::new(&exact::num::Q::zero()),
                            );
                            delegated = true;
                            let (tx, rx) =
                                std::sync::mpsc::sync_channel::<Vec<ForecastChange>>(QUEUED);
                            let (reply_tx, reply_rx) =
                                std::sync::mpsc::sync_channel::<(Head, Vec<Publication>)>(1);
                            overlay_worker()
                                .lock()
                                .expect("desk overlay worker lock")
                                .send((head, rx, reply_tx))
                                .expect("desk overlay worker alive");
                            (tx, reply_rx)
                        });
                        let full = std::mem::replace(&mut pending, Vec::with_capacity(CHUNK));
                        tx.send(full)
                            .expect("forecast reader alive until sender closes");
                    }
                }
                each(change);
            },
        );
        let batch = if let Some((tx, reply_rx)) = worker {
            if !pending.is_empty() {
                tx.send(pending)
                    .expect("forecast reader alive until sender closes");
            }
            drop(tx);
            let (returned, batch) = reply_rx.recv().expect("ordered forecast fold");
            *self = returned;
            batch
        } else {
            debug_assert!(!delegated);
            self.forecasts(pending)
        };
        let mut overlaid = overlaid.map_err(|e| format!("market overlay: {e}"))?;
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

    fn forecasts(&mut self, changes: impl IntoIterator<Item = ForecastChange>) -> Vec<Publication> {
        let mut anchors = std::mem::take(&mut self.anchors);
        let mut batch = Vec::new();
        for change in changes {
            match change {
                ForecastChange::Book(origin, listing, top, selected) => {
                    let book = anchors.book(&origin, &listing, top, selected);
                    self.public.index(book);
                }
                ForecastChange::Tick(tick) => batch.push(self.consume(tick, &anchors)),
                ForecastChange::Retire(origin, listing) => {
                    self.public.retire(&mut anchors, &origin, listing.as_ref());
                }
                ForecastChange::Reset => {
                    anchors = Anchors::new(None);
                    self.public.reset_basis();
                }
            }
        }
        self.anchors = anchors;
        batch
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
