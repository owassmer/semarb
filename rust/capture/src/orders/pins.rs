//! Background acquisition for held exposures and local in-process pin pre-binding.
//! Live capture extracts pins directly from its own Plane 1 catalog fold (`PinSource::Local`),
//! with zero Plane 3 `semarb-catalog` RPC dependency.
use super::{CatalogClient, Ledger, StopSignal, TapeWriter, WakeHandle};
use exact::name::Agreement;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::sync::{mpsc, Arc};
use tape::record::Seq;

/// Source of validated, chain-linked [`view::custody::PinListing`] snapshots.
pub enum PinSource {
    /// Direct in-process Plane 1 catalog fold (live capture: sub-millisecond, zero external RPC).
    Local(Ledger),
    /// External catalog Unix socket (standalone custody drills with a loopback catalog).
    Remote(CatalogClient),
}

impl PinSource {
    pub(crate) fn fork(&self) -> Self {
        match self {
            Self::Local(catalog) => Self::Local(catalog.clone()),
            Self::Remote(client) => Self::Remote(client.fork()),
        }
    }

    pub(crate) fn pin(&mut self, origin: &str, listing: &Agreement, at_least: u64) -> Result<view::custody::PinListing, String> {
        match self {
            Self::Local(catalog) => catalog.extract_pin(origin, listing, Seq(at_least)),
            Self::Remote(client) => client.pin(origin, listing, at_least),
        }
    }
}

pub(super) enum LaneSource {
    Local(Ledger),
    Remote(PathBuf),
}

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
    decl_epoch: u64,
    result: Result<(), String>,
}

pub(super) struct Lane {
    send: mpsc::SyncSender<(Lookup, Option<u64>)>,
    done: mpsc::Receiver<Answer>,
    waiting: BTreeSet<Key>,
    watched: BTreeMap<Key, u64>,
    refused: BTreeMap<Key, (u64, String)>,
    local_catalog: Option<Ledger>,
    scan: Option<mpsc::Receiver<Scan>>,
    last_scan: Option<(u64, u64)>,
    remote_path: Option<PathBuf>,
}

/// Strip volatile `@<cut>` suffix from `catalog_unknown@<cut>:<detail>` so repeated checks of
/// an undeclared listing log once per distinct failure class rather than flooding `capture.err`.
fn refusal_signature(reason: &str) -> String {
    if let Some((head, rest)) = reason.split_once('@') {
        if head == "catalog_unknown" {
            if let Some((_, detail)) = rest.split_once(':') {
                return format!("catalog_unknown:{detail}");
            }
            return "catalog_unknown".to_owned();
        }
    }
    reason.to_owned()
}

fn fetch(
    source: &mut PinSource,
    request: &Lookup,
    writer: &TapeWriter,
    stop: &StopSignal,
    ledger: &Ledger,
    key: &Key,
) -> Result<(), String> {
    let minimum = request.through;
    let pin = source.pin(&request.origin, &request.listing, minimum)?;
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

/// Establish all watches before extracting pins. With `PinSource::Local` (live capture),
/// extracts all missing pins in one in-process catalog pass and verifies custody adoption
/// once, eliminating Plane 3 RPC latency and per-order round trips.
pub(super) fn preload(
    keys: std::collections::BTreeSet<Key>,
    source: &mut PinSource,
    writer: &TapeWriter,
    ledger: &Ledger,
    stop: &StopSignal,
) -> Result<BTreeMap<Key, String>, String> {
    if keys.is_empty() {
        return Ok(BTreeMap::new());
    }
    let mut jobs = Vec::with_capacity(keys.len());
    let mut max_through = 0u64;
    for (origin, key) in keys {
        let listing = Agreement::of(exact::name::Scoped::of(&key.0, &key.1));
        let watch = writer.append_durable(intake::pin::watch(&listing))
            .map_err(|err| format!("custody_watch_wal_failed:{err}"))?;
        let through = watch.seq.0 + 1;
        max_through = max_through.max(through);
        jobs.push(Lookup { origin, listing, through });
    }
    let mut failures = BTreeMap::new();
    match source {
        PinSource::Local(catalog) => {
            let requests: Vec<(String, Agreement)> = jobs
                .iter()
                .map(|job| (job.origin.clone(), job.listing.clone()))
                .collect();
            let extracted = match catalog.extract_pins(requests, Seq(max_through)) {
                Ok(pins) => pins,
                Err(reason) => {
                    for job in jobs {
                        let key = (job.origin, view::scoped_key(job.listing.id()));
                        failures.insert(key, reason.clone());
                    }
                    return Ok(failures);
                }
            };
            let mut appended: Vec<(Key, u64)> = Vec::with_capacity(jobs.len());
            let mut last_seq = None;
            for (job, pin_res) in jobs.into_iter().zip(extracted) {
                let key = (job.origin.clone(), view::scoped_key(job.listing.id()));
                let pin = match pin_res {
                    Ok(pin) => pin,
                    Err(reason) => {
                        failures.insert(key, reason);
                        continue;
                    }
                };
                if pin.catalog_cut < job.through || pin.catalog_cut > writer.next_seq().0 {
                    failures.insert(
                        key,
                        format!("catalog_cut_mismatch:{}:{}", pin.catalog_cut, job.through),
                    );
                    continue;
                }
                if stop.is_stopped() {
                    failures.insert(key, "stopping".into());
                    continue;
                }
                match writer.append_durable(intake::pin::encode_record(&pin)) {
                    Ok(env) => {
                        last_seq = Some(env.seq.0);
                        appended.push((key, pin.catalog_cut));
                    }
                    Err(err) => {
                        stop.trigger("pin_listing_wal_failed");
                        failures.insert(key, format!("pin_listing_wal_failed:{err}"));
                    }
                }
            }
            if let Some(seq) = last_seq {
                let expected = appended.clone();
                let missing_adopted = ledger
                    .view_at(Seq(seq + 1), move |view| {
                        expected
                            .into_iter()
                            .filter(|(target, cut)| {
                                !view.held_pin(&target.1).is_some_and(|held| {
                                    held.origin == target.0 && held.catalog_cut >= *cut
                                })
                            })
                            .map(|(target, _)| target)
                            .collect::<Vec<_>>()
                    })
                    .map_err(|_| "custody_ledger_ended")?;
                for key in missing_adopted {
                    failures.insert(key, "custody_pin_not_adopted".into());
                }
            }
        }
        PinSource::Remote(_) => {
            for job in jobs {
                let key = (job.origin.clone(), view::scoped_key(job.listing.id()));
                if let Err(reason) = fetch(source, &job, writer, stop, ledger, &key) {
                    failures.insert(key, reason);
                }
            }
        }
    }
    Ok(failures)
}

impl Lane {
    pub(super) fn open(
        source_cfg: LaneSource,
        writer: Arc<TapeWriter>,
        ledger: Ledger,
        stop: StopSignal,
        wake: WakeHandle,
        capacity: usize,
    ) -> std::io::Result<Self> {
        let remote_path = match &source_cfg {
            LaneSource::Local(_) => None,
            LaneSource::Remote(path) => Some(path.clone()),
        };
        let local_catalog = match &source_cfg {
            LaneSource::Local(catalog) => Some(catalog.clone()),
            LaneSource::Remote(_) => None,
        };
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
        let mut source = match source_cfg {
            LaneSource::Local(catalog_ledger) => PinSource::Local(catalog_ledger),
            LaneSource::Remote(path) => PinSource::Remote(CatalogClient::new(path, stop.clone())),
        };
        std::thread::Builder::new().name("custody-pins".into()).spawn(move || {
            for request in requests {
                if stop.is_stopped() {
                    break;
                }
                let key = (request.origin.clone(), view::scoped_key(request.listing.id()));
                let decl_epoch = match &source {
                    PinSource::Local(catalog) => catalog.declaration_epoch(),
                    PinSource::Remote(_) => 0,
                };
                let result = fetch(&mut source, &request, &writer, &stop, &ledger, &key);
                if reply
                    .send(Answer { key, through: request.through, decl_epoch, result })
                    .is_err()
                {
                    break;
                }
                if wake.wake().is_err() && !stop.is_stopped() {
                    stop.trigger("catalog_wake_failed");
                    break;
                }
            }
        })?;
        Ok(Self {
            send,
            done,
            waiting: BTreeSet::new(),
            watched: BTreeMap::new(),
            refused: BTreeMap::new(),
            local_catalog,
            scan: None,
            last_scan: None,
            remote_path,
        })
    }

    fn available(&self) -> bool {
        match &self.remote_path {
            None => true,
            Some(path) => path.exists(),
        }
    }

    pub(super) fn request(&mut self, origin: &str, listing: &Agreement, through: u64) -> bool {
        let key = (origin.to_owned(), view::scoped_key(listing.id()));
        if self.waiting.contains(&key) {
            return true;
        }
        // For local in-process catalog extraction, re-query a previously refused listing only
        // after a new catalog declaration arrives (zero microsecond tight-loop / log flood).
        if let (Some(catalog), Some((refused_epoch, _))) =
            (&self.local_catalog, self.refused.get(&key))
        {
            if catalog.declaration_epoch() == *refused_epoch {
                return true;
            }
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
            let Answer { key, through, decl_epoch, result } = match self.done.try_recv() {
                Ok(completion) => completion,
                Err(mpsc::TryRecvError::Empty) => return Ok(()),
                Err(mpsc::TryRecvError::Disconnected) => return Err("catalog_worker_lost"),
            };
            if !self.waiting.remove(&key) {
                return Err("catalog_unknown_completion");
            }
            if let Err(reason) = result {
                self.watched.insert(key.clone(), through);
                let signature = refusal_signature(&reason);
                let changed = self
                    .refused
                    .get(&key)
                    .is_none_or(|(_, prev)| *prev != signature);
                self.refused.insert(key, (decl_epoch, signature));
                if changed {
                    eprintln!("capture: adopted listing pin refused: {reason}");
                }
            } else {
                self.watched.remove(&key);
                self.refused.remove(&key);
            }
        }
    }

    /// At most one adoption scan is in flight. A frozen fold cannot block a
    /// guard even when a catalog socket is present.
    pub(super) fn adopt(&mut self, ledger: &Ledger) -> Result<(), &'static str> {
        if !self.available() {
            return Ok(());
        }
        let decl_epoch = match &self.local_catalog {
            Some(catalog) => catalog.declaration_epoch(),
            None => 0,
        };
        if let Some(scan) = &self.scan {
            let (cut, missing) = match scan.try_recv() {
                Ok(answer) => answer,
                Err(mpsc::TryRecvError::Empty) => return Ok(()),
                Err(mpsc::TryRecvError::Disconnected) => return Err("custody_scan_lost"),
            };
            self.scan = None;
            let mark = (cut, decl_epoch);
            if self.last_scan != Some(mark) {
                self.last_scan = Some(mark);
                for (origin, listing) in missing {
                    if !self.request(&origin, &listing, cut) {
                        self.last_scan = None;
                        break;
                    }
                }
            }
        }
        let previous_cut = self.last_scan.map(|(cut, _)| cut);
        let decl_changed = self.last_scan.is_some_and(|(_, prev_decl)| prev_decl != decl_epoch);
        let (tx, rx) = mpsc::channel();
        ledger.ask_view(Seq(0), move |v| {
            let cut = v.cut_u64();
            let mut missing = Vec::new();
            if previous_cut != Some(cut) || decl_changed {
                missing.extend(v.unpinned_account_listings());
            }
            let _ = tx.send((cut, missing));
        }).map_err(|_| "custody_scan_lost")?;
        self.scan = Some(rx);
        Ok(())
    }
}
