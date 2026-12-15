//! Slow catalog reads and pin persistence never run on the cancel thread. Orders
//! waiting for the same listing share one lookup, not an admission: each goes
//! through the ordinary deadline, liquidity, funding and reservation checks anew.
use super::{CatalogClient, Ledger, PendingSubmission, StopSignal, TapeWriter, WakeHandle};
use exact::name::Agreement;
use std::collections::{BTreeMap, VecDeque};
use std::path::PathBuf;
use std::sync::{mpsc, Arc};
use std::time::Duration;
use tape::record::Seq;

type Key = (String, view::Key);
type Targets = Arc<[Key]>;
type Scan = (u64, Targets, Vec<(String, Agreement)>);
struct Lookup {
    origin: String,
    listing: Agreement,
    through: u64,
}

struct Answer {
    key: Key,
    through: u64,
    result: Result<(), String>,
}

pub(super) struct Lane {
    send: mpsc::SyncSender<(Lookup, Option<u64>)>,
    done: mpsc::Receiver<Answer>,
    waiting: BTreeMap<Key, Vec<(u64, PendingSubmission)>>,
    watched: BTreeMap<Key, u64>,
    scan: Option<mpsc::Receiver<Scan>>,
    last_scan: Option<(u64, Targets)>,
    path: PathBuf,
}

fn fetch(
    client: &mut CatalogClient,
    request: &Lookup,
    writer: &TapeWriter,
    stop: &StopSignal,
    ledger: &Ledger,
    key: &Key,
) -> Result<(), String> {
    let minimum = request.through;
    let pin = client.pin(&request.origin, &request.listing, minimum)?;
    if pin.catalog_cut < minimum || pin.catalog_cut > writer.next_seq().0 {
        return Err(format!("catalog_cut_mismatch:{}:{minimum}", pin.catalog_cut));
    }
    if stop.is_stopped() {
        return Err("stopping".into());
    }
    let env = writer.append_durable(intake::pin::encode_record(&pin)).map_err(|err| {
        stop.trigger("pin_listing_wal_failed");
        format!("pin_listing_wal_failed:{err}")
    })?;
    // Wait on this lane alone. Once custody has consumed the pin, its
    // view also includes any halt or determination between snapshot and
    // adoption. Admission can use that very cut without cloning the fold.
    let target = key.clone();
    let applied = ledger.view_at(Seq(env.seq.0 + 1), move |view| {
        view.held_pin(&target.1).is_some_and(|held| {
            held.origin == target.0 && held.catalog_cut >= pin.catalog_cut
        })
    }).map_err(|_| "custody_ledger_ended")?;
    if !applied {
        return Err("custody_pin_not_adopted".into());
    }
    Ok(())
}

impl Lane {
    pub(super) fn open(
        path: PathBuf,
        writer: Arc<TapeWriter>,
        ledger: Ledger,
        stop: StopSignal,
        wake: WakeHandle,
        capacity: usize,
    ) -> std::io::Result<Self> {
        // Sequence every watch independently of the catalog's progress.
        // While it catches up to one watch, the next listings already have
        // a fixed lower bound and custody is taking their lifecycle changes.
        let (send, work) = mpsc::sync_channel::<(Lookup, Option<u64>)>(capacity);
        let (watched, requests) = mpsc::sync_channel(capacity);
        let tape = Arc::clone(&writer);
        let stopping = stop.clone();
        std::thread::Builder::new().name("custody-watch".into()).spawn(move || {
            for (mut request, previous) in work {
                if stopping.is_stopped() {
                    break;
                }
                let through = match previous {
                    Some(cut) => cut,
                    None => match tape.append_durable(intake::pin::watch(&request.listing)) {
                        Ok(env) => env.seq.0 + 1,
                        Err(err) => {
                            eprintln!("capture: cannot persist custody watch: {err}");
                            stopping.trigger("custody_watch_wal_failed");
                            break;
                        }
                    },
                };
                request.through = request.through.max(through);
                if watched.send(request).is_err() {
                    break;
                }
            }
        })?;
        let (reply, done) = mpsc::sync_channel(capacity);
        let mut client = CatalogClient::new(path.clone(), stop.clone());
        std::thread::Builder::new().name("custody-pins".into()).spawn(move || {
            for request in requests {
                if stop.is_stopped() {
                    break;
                }
                let key = (request.origin.clone(), view::scoped_key(request.listing.id()));
                let result = fetch(&mut client, &request, &writer, &stop, &ledger, &key);
                if reply.send(Answer { key, through: request.through, result }).is_err() {
                    break;
                }
                if wake.wake().is_err() && !stop.is_stopped() {
                    stop.trigger("catalog_wake_failed");
                    break;
                }
            }
        })?;
        Ok(Self {
            send, done, waiting: BTreeMap::new(), watched: BTreeMap::new(),
            scan: None, last_scan: None, path,
        })
    }

    fn available(&self) -> bool {
        self.path.exists()
    }

    pub(super) fn pending(&self) -> impl Iterator<Item = &PendingSubmission> {
        self.waiting.values().flatten().map(|(_, order)| order)
    }

    /// A listing watch belongs to custody. Each order waiting on it has
    /// its own deadline, even when the catalog has yet to reach the watch.
    pub(super) fn expire(&mut self, now: u64, mut idle: Duration) -> Duration {
        for orders in self.waiting.values_mut() {
            for (_, order) in orders.extract_if(.., |(until, _)| *until <= now) {
                let _ = order.reply(false, "deadline_expired");
            }
            for (until, _) in orders {
                idle = idle.min(Duration::from_nanos(*until - now));
            }
        }
        idle
    }

    pub(super) fn request(
        &mut self,
        origin: &str,
        listing: &Agreement,
        through: u64,
        pending: Option<(u64, PendingSubmission)>,
    ) -> bool {
        let key = (origin.to_owned(), view::scoped_key(listing.id()));
        let queue = match self.waiting.entry(key) {
            std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
            std::collections::btree_map::Entry::Vacant(entry) => {
                let job = Lookup { origin: origin.into(), listing: listing.clone(), through };
                let previous = self.watched.get(entry.key()).copied();
                if self.send.try_send((job, previous)).is_err() {
                    if let Some((_, order)) = pending {
                        let _ = order.reply(false, "catalog_lookup_unavailable");
                    }
                    return false;
                }
                entry.insert(Vec::new())
            }
        };
        if let Some(pending) = pending {
            queue.push(pending);
        }
        true
    }

    pub(super) fn collect(
        &mut self,
        ready: &mut VecDeque<PendingSubmission>,
    ) -> Result<(), &'static str> {
        loop {
            let Answer { key, through, result } = match self.done.try_recv() {
                Ok(completion) => completion,
                Err(mpsc::TryRecvError::Empty) => return Ok(()),
                Err(mpsc::TryRecvError::Disconnected) => return Err("catalog_worker_lost"),
            };
            let queue = self.waiting.remove(&key).ok_or("catalog_unknown_completion")?;
            match result {
                Ok(()) => {
                    self.watched.remove(&key);
                    ready.extend(queue.into_iter().map(|(_, order)| order));
                }
                Err(reason) => {
                    self.watched.insert(key, through);
                    if queue.is_empty() {
                        eprintln!("capture: adopted listing pin refused: {reason}");
                    }
                    for (_, waiter) in queue {
                        let _ = waiter.reply(false, &reason);
                    }
                }
            }
        }
    }

    /// At most one adoption scan is in flight. A frozen fold cannot block a
    /// guard even when a catalog socket is present.
    pub(super) fn adopt(&mut self, ledger: &Ledger, grants: &crate::decisions::grants::Shared) -> Result<(), &'static str> {
        if !self.available() {
            return Ok(());
        }
        if let Some(scan) = &self.scan {
            let (cut, targets, missing) = match scan.try_recv() {
                Ok(answer) => answer,
                Err(mpsc::TryRecvError::Empty) => return Ok(()),
                Err(mpsc::TryRecvError::Disconnected) => return Err("custody_scan_lost"),
            };
            self.scan = None;
            if !self.last_scan.as_ref().is_some_and(|(previous, pins)| {
                *previous == cut && Arc::ptr_eq(pins, &targets)
            }) {
                self.last_scan = Some((cut, targets));
                for (origin, listing) in missing {
                    if !self.request(&origin, &listing, cut, None) {
                        self.last_scan = None;
                        break;
                    }
                }
            }
        }
        let targets = match grants.try_lock() {
            Ok(book) => Arc::clone(&book.targets),
            Err(std::sync::TryLockError::WouldBlock) => return Ok(()),
            Err(std::sync::TryLockError::Poisoned(_)) => return Err("decision_publication_lost"),
        };
        let previous = self.last_scan.clone();
        let (tx, rx) = mpsc::channel();
        ledger.ask_view(Seq(0), move |v| {
            let cut = v.cut_u64();
            let mut missing = Vec::new();
            if !previous.is_some_and(|(at, pins)| at == cut && Arc::ptr_eq(&pins, &targets)) {
                // Prepare potential exercises ahead of the trigger. Each
                // exercise is still re-read against the live custody ledger.
                for (origin, key) in targets.iter() {
                    if v.held_pin(key).is_none_or(|pin| pin.origin != *origin) {
                        let listing = Agreement::of(exact::name::Scoped::of(&key.0, &key.1));
                        missing.push((origin.clone(), listing));
                    }
                }
                missing.extend(v.unpinned_account_listings());
            }
            let _ = tx.send((cut, targets, missing));
        }).map_err(|_| "custody_scan_lost")?;
        self.scan = Some(rx);
        Ok(())
    }
}
