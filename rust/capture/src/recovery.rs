//! Restart one market writer without making the recording sockets wait
//! for either exact reader. The old prefix establishes initial facts. Only
//! deliveries made in this run can appear in this writer's change history.
mod socket;
mod spool;
#[cfg(test)]
mod tests;
pub(crate) use socket::Socket;

use crate::StopSignal;
use intake::book_cells::SocketCells;
use intake::guards::GuardBook;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread::{self, JoinHandle};
use tape::live::Tap;
use tape::record::Envelope;
use tape::shm::cells::Cells;
use tape::shm::changes::{Change, Made};
use tape::store::TapeWriter;
use view::{Event, Op, Transition, View};

type Key = (String, u64, String);
type Sockets = HashMap<Key, Box<SocketCells>>;
type Origins = BTreeMap<String, view::market::OriginState>;

pub(crate) struct Recovery {
    ready: AtomicBool,
    state: Mutex<State>,
    cells: Arc<Cells>,
    guards: Arc<GuardBook>,
    codecs: OnceLock<Arc<codec::Codecs>>,
    dir: PathBuf,
    writer: Arc<TapeWriter>,
    stop: StopSignal,
    window: usize,
    #[cfg(test)]
    during_drain: Mutex<Option<Box<dyn FnOnce() + Send>>>,
}

struct State {
    origins: Option<Origins>,
    catalog: bool,
    tap: Option<Tap>,
    queue: spool::Queue,
    handoff: Sockets,
    worker: Option<JoinHandle<()>>,
}

enum Delivery {
    Frame(Arc<Envelope>),
    Control(Control),
}

#[derive(Serialize, Deserialize)]
enum Control {
    Open(Key, String),
    Unsubscribe(Key, BTreeSet<String>),
    Close(Key),
    Marks {
        cut: u64,
        wall_ns: u64,
        monotonic_ns: u64,
        items: Vec<Mark>,
    },
}

#[derive(Serialize, Deserialize)]
enum Mark {
    Origin(String, u64, bool),
    End(view::Key),
}

impl Control {
    fn weight(&self) -> usize {
        let names = |key: &Key| key.0.capacity() + key.2.capacity();
        match self {
            Self::Open(key, account) => names(key) + account.capacity(),
            Self::Close(key) => names(key),
            Self::Unsubscribe(key, symbols) => {
                names(key)
                    + symbols
                        .iter()
                        .map(|s| s.capacity() + std::mem::size_of::<String>())
                        .sum::<usize>()
            }
            Self::Marks { items, .. } => {
                items.capacity() * std::mem::size_of::<Mark>()
                    + items
                        .iter()
                        .map(|item| match item {
                            Mark::Origin(name, ..) => name.capacity(),
                            Mark::End((registry, listing)) => {
                                registry.capacity() + listing.capacity()
                            }
                        })
                        .sum::<usize>()
            }
        }
    }
}

impl Recovery {
    pub(crate) fn new(
        writer: &Arc<TapeWriter>,
        cells: Arc<Cells>,
        guards: Arc<GuardBook>,
        stop: &StopSignal,
    ) -> Result<Arc<Self>, String> {
        // This tap supplies the archive fence only. An envelope is already
        // sequenced before the socket offers it for publication.
        let tap = writer
            .tap(0)
            .map_err(|err| format!("tap market recovery: {err}"))?;
        Ok(Arc::new(Self {
            ready: AtomicBool::new(false),
            state: Mutex::new(State {
                origins: None,
                catalog: false,
                tap: Some(tap),
                queue: spool::Queue::default(),
                handoff: HashMap::new(),
                worker: None,
            }),
            cells,
            guards,
            codecs: OnceLock::new(),
            dir: writer.dir(),
            writer: Arc::clone(writer),
            stop: stop.clone(),
            window: spool::WINDOW,
            #[cfg(test)]
            during_drain: Mutex::default(),
        }))
    }

    pub(crate) fn ready(&self) -> bool {
        self.ready.load(Ordering::Acquire)
    }

    pub(crate) fn catalog(self: &Arc<Self>, view: &View) -> Result<(), String> {
        self.cells
            .seed_ended(view.ended_listings())
            .map_err(|e| format!("seed catalog endings: {e}"))?;
        self.seed(None)
    }

    pub(crate) fn custody(self: &Arc<Self>, view: &View) -> Result<(), String> {
        self.seed(Some(view.origin_states()))
    }

    fn seed(self: &Arc<Self>, origins: Option<Origins>) -> Result<(), String> {
        let mut state = self.state.lock().expect("market recovery");
        match origins {
            Some(ordered) => state.origins = Some(ordered),
            None => state.catalog = true,
        }
        if !state.catalog {
            return Ok(());
        }
        let Some(ordered) = state.origins.take() else {
            return Ok(());
        };
        let Some(tap) = state.tap.take() else {
            return Ok(());
        }; // Already shutting down.
        let run = Arc::clone(self);
        state.worker = Some(
            thread::Builder::new()
                .name("market-restart".into())
                .spawn(move || {
                    if let Err(reason) = run.drain(ordered, tap) {
                        run.fail(reason);
                    }
                })
                .map_err(|e| format!("start market recovery: {e}"))?,
        );
        Ok(())
    }

    pub(crate) fn finish(&self) -> Result<(), String> {
        let worker = {
            let mut state = self.state.lock().expect("market recovery");
            // A stop before either seed leaves the raw receipts on tape, as
            // it does for a reader still restoring its historical prefix.
            state.tap.take();
            state.worker.take()
        };
        if let Some(thread) = worker {
            thread
                .join()
                .map_err(|_| "market recovery panicked".to_owned())?;
        }
        Ok(())
    }

    fn fail(&self, reason: io::Error) {
        let why = format!("market recovery: {reason}");
        self.cells.changes().discontinue(why.clone());
        self.stop.trigger(&why);
    }

    /// False means that ownership passed before this delivery. It must
    /// then be applied by the caller exactly once, on the advanced socket.
    fn stage(&self, item: Delivery) -> bool {
        let result = {
            let mut state = self.state.lock().expect("market recovery");
            if self.ready() {
                return false;
            }
            state.queue.push(item, &self.dir, self.window)
        };
        if let Err(error) = result {
            self.fail(error);
        }
        true
    }

    /// Snapshot only this step's applied changes, at the same publication
    /// point as the lane. The custody view's epoch may move before drain.
    pub(crate) fn defer_marks(&self, step: &Transition, custody: Option<&View>) -> bool {
        if self.ready() {
            return false;
        }
        let mut items = Vec::new();
        for op in &step.ops {
            let Op::Apply { event, .. } = op else {
                continue;
            };
            if let Some(view) = custody {
                if let Event::Maintenance { origin, active } = event {
                    items.push(Mark::Origin(
                        origin.clone(),
                        view.origin_state(origin).epoch,
                        *active,
                    ));
                }
            } else if let Some(listing) = event.ends() {
                items.push(Mark::End(view::scoped_key(listing.id())));
            }
        }
        items.is_empty()
            || self.stage(Delivery::Control(Control::Marks {
                cut: step.cut,
                wall_ns: step.stamp.wall_ns,
                monotonic_ns: step.stamp.monotonic_ns,
                items,
            }))
    }

    fn drain(&self, origins: Origins, tap: Tap) -> io::Result<()> {
        for (name, state) in origins {
            self.cells
                .origin(&name, state.epoch, state.in_maintenance)?;
        }
        let mut sockets = HashMap::new();
        loop {
            let batch = {
                let mut state = self.state.lock().expect("market recovery");
                if state.queue.is_empty() {
                    // The same lock orders an enqueue against publication of
                    // the handoff. No later delivery can overtake this batch.
                    state.handoff = sockets;
                    self.ready.store(true, Ordering::Release);
                    return Ok(());
                }
                std::mem::take(&mut state.queue)
            };
            #[cfg(test)]
            if let Some(hook) = self.during_drain.lock().unwrap().take() {
                hook();
            }
            batch.drain(&self.dir, &tap, |item| self.apply(&mut sockets, item))?;
        }
    }

    fn apply(&self, sockets: &mut Sockets, item: Delivery) -> io::Result<()> {
        match item {
            Delivery::Frame(env) => self.frame(sockets, &env)?,
            Delivery::Control(Control::Open(key, account)) => {
                let codecs = self
                    .codecs
                    .get()
                    .ok_or_else(|| io::Error::other("missing socket bindings"))?;
                let socket = SocketCells::of(
                    Arc::clone(&self.cells),
                    Arc::clone(codecs),
                    Arc::clone(&self.guards),
                    &key.0,
                    &key.2,
                    &account,
                    key.1,
                )
                .ok_or_else(|| io::Error::other("failed to open staged socket"))?;
                if sockets.insert(key, Box::new(socket)).is_some() {
                    return Err(io::Error::other("duplicate live market socket"));
                }
            }
            Delivery::Control(Control::Unsubscribe(key, symbols)) => {
                sockets
                    .get_mut(&key)
                    .ok_or_else(|| io::Error::other("market unsubscribe without socket"))?
                    .unsubscribed(&symbols);
            }
            Delivery::Control(Control::Close(key)) => {
                drop(
                    sockets
                        .remove(&key)
                        .ok_or_else(|| io::Error::other("market close without socket"))?,
                );
            }
            Delivery::Control(Control::Marks {
                cut,
                wall_ns,
                monotonic_ns,
                items,
            }) => {
                let mut changes = Vec::new();
                for mark in items {
                    match mark {
                        Mark::Origin(name, epoch, halted) => {
                            let (slot, cell_seq) = self.cells.origin(&name, epoch, halted)?;
                            changes.push(Change::Origin {
                                slot,
                                cell_seq,
                                halted,
                            });
                        }
                        Mark::End((registry, code)) => {
                            changes.extend(
                                self.cells
                                    .end_listing(&registry, &code)
                                    .into_iter()
                                    .map(|slot| Change::Ended { slot }),
                            );
                        }
                    }
                }
                if !changes.is_empty() {
                    self.cells.changes().publish(
                        Made {
                            receipt: cut,
                            stream_id: 0,
                            wall_ns,
                            monotonic_ns,
                        },
                        &changes,
                    )?;
                }
            }
        }
        Ok(())
    }
}
