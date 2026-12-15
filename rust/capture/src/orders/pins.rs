//! Background acquisition for held exposures. No order can queue on a pin.
use super::{CatalogClient, Ledger, StopSignal, TapeWriter, WakeHandle};
use exact::name::Agreement;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::sync::{mpsc, Arc};
use tape::record::Seq;

type Key = (String, view::Key);
type Scan = (u64, Vec<(String, Agreement)>);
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
    waiting: BTreeSet<Key>,
    watched: BTreeMap<Key, u64>,
    scan: Option<mpsc::Receiver<Scan>>,
    last_scan: Option<u64>,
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

/// Establish all watches before the first catalog round trip.
pub(super) fn preload(
    keys: std::collections::BTreeSet<Key>,
    client: &mut CatalogClient,
    writer: &TapeWriter,
    ledger: &Ledger,
    stop: &StopSignal,
) -> Result<BTreeMap<Key, String>, String> {
    let mut jobs = Vec::new();
    for (origin, key) in keys {
        let listing = Agreement::of(exact::name::Scoped::of(&key.0, &key.1));
        let watch = writer.append_durable(intake::pin::watch(&listing))
            .map_err(|err| format!("custody_watch_wal_failed:{err}"))?;
        jobs.push(Lookup { origin, listing, through: watch.seq.0 + 1 });
    }
    let mut failures = BTreeMap::new();
    for job in jobs {
        let key = (job.origin.clone(), view::scoped_key(job.listing.id()));
        if let Err(reason) = fetch(client, &job, writer, stop, ledger, &key) {
            failures.insert(key, reason);
        }
    }
    Ok(failures)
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
            send, done, waiting: BTreeSet::new(), watched: BTreeMap::new(),
            scan: None, last_scan: None, path,
        })
    }

    fn available(&self) -> bool {
        self.path.exists()
    }

    pub(super) fn request(&mut self, origin: &str, listing: &Agreement, through: u64) -> bool {
        let key = (origin.to_owned(), view::scoped_key(listing.id()));
        if self.waiting.contains(&key) {
            return true;
        }
        let job = Lookup { origin: origin.into(), listing: listing.clone(), through };
        if self.send.try_send((job, self.watched.get(&key).copied())).is_err() {
            return false;
        }
        self.waiting.insert(key);
        true
    }

    pub(super) fn collect(&mut self) -> Result<(), &'static str> {
        loop {
            let Answer { key, through, result } = match self.done.try_recv() {
                Ok(completion) => completion,
                Err(mpsc::TryRecvError::Empty) => return Ok(()),
                Err(mpsc::TryRecvError::Disconnected) => return Err("catalog_worker_lost"),
            };
            if !self.waiting.remove(&key) {
                return Err("catalog_unknown_completion");
            }
            if let Err(reason) = result {
                self.watched.insert(key, through);
                eprintln!("capture: adopted listing pin refused: {reason}");
            } else {
                self.watched.remove(&key);
            }
        }
    }

    /// At most one adoption scan is in flight. A frozen fold cannot block a
    /// guard even when a catalog socket is present.
    pub(super) fn adopt(&mut self, ledger: &Ledger) -> Result<(), &'static str> {
        if !self.available() {
            return Ok(());
        }
        if let Some(scan) = &self.scan {
            let (cut, missing) = match scan.try_recv() {
                Ok(answer) => answer,
                Err(mpsc::TryRecvError::Empty) => return Ok(()),
                Err(mpsc::TryRecvError::Disconnected) => return Err("custody_scan_lost"),
            };
            self.scan = None;
            if self.last_scan != Some(cut) {
                self.last_scan = Some(cut);
                for (origin, listing) in missing {
                    if !self.request(&origin, &listing, cut) {
                        self.last_scan = None;
                        break;
                    }
                }
            }
        }
        let previous = self.last_scan;
        let (tx, rx) = mpsc::channel();
        ledger.ask_view(Seq(0), move |v| {
            let cut = v.cut_u64();
            let mut missing = Vec::new();
            if previous != Some(cut) {
                missing.extend(v.unpinned_account_listings());
            }
            let _ = tx.send((cut, missing));
        }).map_err(|_| "custody_scan_lost")?;
        self.scan = Some(rx);
        Ok(())
    }
}
