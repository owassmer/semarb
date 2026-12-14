//! Single ordered ingress. The fold's tap and the archive share the same immutable envelopes.
//! Only the archive can acknowledge a durability or visibility fence.
//!
//! The sequencer never refuses a receipt because the disk is slow. What the disk has not yet
//! taken stays in memory, in order, and how far behind it is ([`ArchiveLag`]) is a quantity
//! anyone can read, in receipts and in time. The machine's memory is the only bound.
//!
//! Another process reads what was sequenced as the fold's steps on the bus
//! (`intake::bus`), never as a second copy of the receipts.
use crate::{
    clock::Stamp,
    record::{Envelope, Record, Seq},
    retention::StorageClass,
    store::TapeWriter,
};
use std::{
    collections::VecDeque,
    fs, io,
    os::unix::fs::PermissionsExt,
    path::Path,
    sync::{
        atomic::{AtomicBool, AtomicU64, Ordering},
        mpsc::{self, Receiver, Sender, SyncSender},
        Arc, Condvar, Mutex, MutexGuard,
    },
    thread,
};

fn broken() -> io::Error {
    io::Error::new(io::ErrorKind::BrokenPipe, "live prefix revoked")
}

type Receipt = Arc<Envelope>;

struct TapQueue {
    receipts: VecDeque<Receipt>,
    nudged: bool,
    /// The sequencer is gone, or revoked its prefix: no further receipt will be queued.
    ended: bool,
    /// The holder is gone: nothing queued here will be taken.
    dropped: bool,
}
struct TapShared {
    queue: Mutex<TapQueue>,
    ready: Condvar,
}
impl TapShared {
    fn lock(&self) -> MutexGuard<'_, TapQueue> {
        self.queue.lock().expect("tap")
    }
}

/// Every receipt the sequencer publishes from `first` on, in order, inside the process that
/// sequences them. Nothing is dropped and the sequencer never waits: a receipt the holder has
/// not taken yet stays in memory, so how far behind it is ([`Tap::behind`]) is a measured
/// quantity and the machine's memory is its only bound.
pub struct Tap {
    first: Seq,
    shared: Arc<TapShared>,
}

/// What a tap's holder found when it looked.
pub enum Taken {
    /// The next receipt.
    Receipt(Arc<Envelope>),
    /// Someone asked for the holder's attention ([`Nudge::nudge`]). Any number of nudges since
    /// the holder last looked are one.
    Nudged,
    /// Every receipt has been taken and the sequencer will publish no more.
    Ended,
}

/// A way to wake a tap's holder from another thread without a receipt.
#[derive(Clone)]
pub struct Nudge {
    shared: Arc<TapShared>,
}
impl Nudge {
    pub fn nudge(&self) {
        self.shared.lock().nudged = true;
        self.shared.ready.notify_one();
    }
}

impl Tap {
    /// The sequence number of the first receipt this tap delivers. Everything before it was
    /// on the tape when the tap was made.
    pub fn first(&self) -> Seq {
        self.first
    }
    pub fn nudger(&self) -> Nudge {
        Nudge {
            shared: Arc::clone(&self.shared),
        }
    }
    fn look(queue: &mut TapQueue) -> Option<Taken> {
        if queue.nudged {
            queue.nudged = false;
            return Some(Taken::Nudged);
        }
        match queue.receipts.pop_front() {
            Some(receipt) => Some(Taken::Receipt(receipt)),
            None => queue.ended.then_some(Taken::Ended),
        }
    }
    /// What is next, waiting for it. A nudge is reported before a waiting receipt.
    pub fn take(&mut self) -> Taken {
        let mut queue = self.shared.lock();
        loop {
            if let Some(taken) = Self::look(&mut queue) {
                return taken;
            }
            queue = self.shared.ready.wait(queue).expect("tap");
        }
    }
    /// What is next if anything is: `None` when the tap is level with the sequencer and nobody
    /// has nudged.
    pub fn try_take(&mut self) -> Option<Taken> {
        Self::look(&mut self.shared.lock())
    }
    /// How many published receipts this tap has not taken yet.
    pub fn behind(&self) -> usize {
        self.shared.lock().receipts.len()
    }
}
impl Drop for Tap {
    fn drop(&mut self) {
        let mut queue = self.shared.lock();
        queue.dropped = true;
        queue.receipts.clear();
    }
}
enum Job {
    Data(Receipt, StorageClass),
    /// A record this process appends durably, in its place in the sequence: the disk's thread
    /// writes it as a durable append, with the pins its caller named, once it has written
    /// everything before it.
    Durable {
        env: Receipt,
        class: StorageClass,
        evidence: Vec<Seq>,
        prefix: Option<Seq>,
    },
    Fence(SyncSender<Seq>),
}

/// How far the disk is behind the sequencer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArchiveLag {
    /// Receipts sequenced and not yet written.
    pub frames: u64,
    /// From the stamp of the last receipt written (the first sequenced, before any is) to the
    /// stamp of the last receipt sequenced, on the stamps' own monotonic clock.
    pub ns: u64,
}

#[derive(Default)]
struct Progress {
    sequenced: AtomicU64,
    sequenced_ns: AtomicU64,
    archived: AtomicU64,
    archived_ns: AtomicU64,
    /// One past the last record this process appended durably itself: zero before any.
    committed: AtomicU64,
}
impl Progress {
    fn sequenced(&self, stamp: Stamp) {
        if self.sequenced.fetch_add(1, Ordering::AcqRel) == 0 {
            self.archived_ns.store(stamp.monotonic_ns, Ordering::Release);
        }
        self.sequenced_ns.store(stamp.monotonic_ns, Ordering::Release);
    }
    fn archived(&self, frames: usize, last: Stamp) {
        self.archived_ns.store(last.monotonic_ns, Ordering::Release);
        self.archived
            .fetch_add(u64::try_from(frames).expect("a count"), Ordering::AcqRel);
    }
    fn lag(&self) -> ArchiveLag {
        // Written first: a receipt written between the two reads is counted as behind, never
        // as ahead of what was sequenced. A receipt is counted as sequenced before it is handed
        // to the disk's thread, so what this reads as written never exceeds what it then reads
        // as sequenced.
        let archived = self.archived.load(Ordering::Acquire);
        let archived_ns = self.archived_ns.load(Ordering::Acquire);
        let sequenced = self.sequenced.load(Ordering::Acquire);
        let sequenced_ns = self.sequenced_ns.load(Ordering::Acquire);
        ArchiveLag {
            frames: sequenced - archived,
            // Readers stamp before the sequencer orders, so the newest stamp sequenced can sit
            // a little before the newest written; the disk is then level in time.
            ns: sequenced_ns.max(archived_ns) - archived_ns,
        }
    }
}
pub(crate) struct Front {
    next: Seq,
    archive: Sender<Job>,
    progress: Arc<Progress>,
    taps: Vec<Arc<TapShared>>,
    failed: Arc<AtomicBool>,
    closed: bool,
}
impl Front {
    fn check(&self) -> io::Result<()> {
        if self.closed || self.failed.load(Ordering::Acquire) {
            Err(broken())
        } else {
            Ok(())
        }
    }
    fn fanout(&mut self, env: Receipt) {
        // A tap whose holder is gone is forgotten; one that is merely behind keeps everything.
        self.taps.retain(|tap| {
            let mut queue = tap.lock();
            if queue.dropped {
                return false;
            }
            queue.receipts.push_back(Arc::clone(&env));
            drop(queue);
            tap.ready.notify_one();
            true
        });
        self.next = env.seq.next();
    }
    fn tap(&mut self) -> io::Result<Tap> {
        self.check()?;
        let shared = Arc::new(TapShared {
            queue: Mutex::new(TapQueue {
                receipts: VecDeque::new(),
                nudged: false,
                ended: false,
                dropped: false,
            }),
            ready: Condvar::new(),
        });
        self.taps.push(Arc::clone(&shared));
        Ok(Tap {
            first: self.next,
            shared,
        })
    }
    /// No further receipt will be queued on any tap: each holder takes what it has and then
    /// sees the end.
    fn end_taps(&mut self) {
        for tap in self.taps.drain(..) {
            tap.lock().ended = true;
            tap.ready.notify_one();
        }
    }
    fn barrier(&self) -> io::Result<Receiver<Seq>> {
        self.check()?;
        let (tx, rx) = mpsc::sync_channel(1);
        self.archive
            .send(Job::Fence(tx))
            .map_err(|_| broken())?;
        Ok(rx)
    }
    pub(crate) fn drain(&self) -> io::Result<()> {
        if self.barrier()?.recv().map_err(|_| broken())? != self.next {
            return Err(broken());
        }
        Ok(())
    }
    pub(crate) fn committed(&mut self, env: &Envelope) -> io::Result<()> {
        if env.seq != self.next {
            self.revoke();
            return Err(broken());
        }
        self.fanout(Arc::new(env.clone()));
        Ok(())
    }
    pub(crate) fn revoke(&mut self) {
        self.failed.store(true, Ordering::Release);
        // A revoked prefix ends every tap: its holder sees the end, not a hole.
        self.end_taps();
    }
    pub(crate) fn finish(&mut self) {
        self.closed = true;
        self.end_taps();
    }
}

pub(crate) struct Hub {
    front: Arc<Mutex<Front>>,
    progress: Arc<Progress>,
}
impl Hub {
    pub(crate) fn failed(&self) -> bool {
        self.lock().failed.load(Ordering::Acquire)
    }
    pub(crate) fn start(dir: &Path, disk: TapeWriter) -> io::Result<Self> {
        fs::set_permissions(dir, fs::Permissions::from_mode(0o700))?;
        let (archive, rx) = mpsc::channel();
        let progress = Arc::new(Progress::default());
        let failed = Arc::new(AtomicBool::new(false));
        let front = Arc::new(Mutex::new(Front {
            next: disk.next_seq(),
            archive,
            progress: Arc::clone(&progress),
            taps: vec![],
            failed: Arc::clone(&failed),
            closed: false,
        }));
        let state = Arc::downgrade(&front);
        let written = Arc::clone(&progress);
        thread::Builder::new()
            .name("live-archive".into())
            .spawn(move || {
                if let Err(e) = archive_loop(&disk, rx, &written) {
                    failed.store(true, Ordering::Release);
                    eprintln!("live archive failed: {e}");
                    if let Some(s) = state.upgrade() {
                        s.lock().expect("sequencer").revoke();
                    }
                }
            })?;
        Ok(Self { front, progress })
    }
    /// One past the last record this process appended durably itself, without taking any lock.
    pub(crate) fn committed_next(&self) -> Seq {
        Seq(self.progress.committed.load(Ordering::Acquire))
    }
    /// A durable append of this process's own reached the tape at the record before `next`.
    pub(crate) fn note_committed(&self, next: Seq) {
        self.progress.committed.fetch_max(next.0, Ordering::AcqRel);
    }
    /// How far the disk is behind the sequencer, without taking the sequencer's lock.
    pub(crate) fn archive_lag(&self) -> ArchiveLag {
        self.progress.lag()
    }
    pub(crate) fn lock(&self) -> MutexGuard<'_, Front> {
        self.front.lock().expect("sequencer")
    }
    pub(crate) fn next_seq(&self) -> Seq {
        self.lock().next
    }
    pub(crate) fn ingest(
        &self,
        stamp: Stamp,
        record: Record,
        class: StorageClass,
    ) -> io::Result<Arc<Envelope>> {
        if !matches!(record, Record::Frame { .. }) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "only feed frames may enter live ingress",
            ));
        }
        let mut f = self.lock();
        f.check()?;
        let env = Arc::new(Envelope {
            seq: f.next,
            stamp,
            record,
        });
        // Counted as sequenced before the disk's thread can see it, so a written count can never
        // run ahead of the sequenced count a reader of the lag compares it with.
        f.progress.sequenced(stamp);
        // The disk's thread being gone is a failure. Its being behind is not: the receipt waits
        // in memory, in order, and the lag is there to be read.
        if f.archive
            .send(Job::Data(Arc::clone(&env), class))
            .is_err()
        {
            f.revoke();
            return Err(broken());
        }
        f.fanout(Arc::clone(&env));
        Ok(env)
    }
    /// Give one of this process's own durable records its place in the sequence, now, behind
    /// whatever is already sequenced, and hand it to the disk's thread and every tap. Nothing
    /// here waits for the disk: the caller makes the record durable in the custody file.
    pub(crate) fn sequence_durable(
        &self,
        record: Record,
        class: StorageClass,
        evidence: Vec<Seq>,
        prefix: Option<Seq>,
    ) -> io::Result<Arc<Envelope>> {
        let mut f = self.lock();
        f.check()?;
        let stamp = crate::clock::now();
        let env = Arc::new(Envelope {
            seq: f.next,
            stamp,
            record,
        });
        f.progress.sequenced(stamp);
        let job = Job::Durable {
            env: Arc::clone(&env),
            class,
            evidence,
            prefix,
        };
        if f.archive.send(job).is_err() {
            f.revoke();
            return Err(broken());
        }
        f.fanout(Arc::clone(&env));
        Ok(env)
    }
    /// An in-process tap on everything sequenced from now on.
    pub(crate) fn tap(&self) -> io::Result<Tap> {
        self.lock().tap()
    }
    pub(crate) fn visible(&self) -> io::Result<Seq> {
        let reply = self.lock().barrier()?;
        reply.recv().map_err(|_| broken())
    }
}
impl Drop for Hub {
    fn drop(&mut self) {
        // Nothing sequences through a dropped hub: a tap's holder is told, not left waiting.
        self.lock().end_taps();
    }
}

fn archive_loop(disk: &TapeWriter, rx: Receiver<Job>, progress: &Progress) -> io::Result<()> {
    while let Ok(first) = rx.recv() {
        let mut expected = disk.next_seq();
        let mut batch = Vec::new();
        let mut fence = None;
        let mut durable = None;
        // One write takes everything that is waiting, up to the next fence: a disk that is
        // behind writes more at once, which is what lets it catch up.
        for job in std::iter::once(first).chain(rx.try_iter()) {
            match job {
                Job::Data(env, class) => {
                    if env.seq != expected {
                        return Err(broken());
                    }
                    expected = expected.next();
                    let row = Arc::unwrap_or_clone(env);
                    batch.push((row.stamp, row.record, class));
                }
                Job::Durable {
                    env,
                    class,
                    evidence,
                    prefix,
                } => {
                    if env.seq != expected {
                        return Err(broken());
                    }
                    expected = expected.next();
                    durable = Some((env, class, evidence, prefix));
                    break;
                }
                Job::Fence(tx) => {
                    fence = Some(tx);
                    break;
                }
            }
        }
        if let Some((last, _, _)) = batch.last() {
            let (frames, last) = (batch.len(), *last);
            disk.append_batch_stamped(batch)?;
            progress.archived(frames, last);
        }
        if let Some((env, class, evidence, prefix)) = durable {
            let stamp = env.stamp;
            disk.append_sequenced_durable(Arc::unwrap_or_clone(env), class, &evidence, prefix)?;
            progress.archived(1, stamp);
        }
        if let Some(tx) = fence {
            let cut = disk.published_cut()?;
            if cut != expected {
                return Err(broken());
            }
            let _ = tx.send(cut);
        }
    }
    Ok(())
}
