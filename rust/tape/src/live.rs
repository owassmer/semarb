//! Single ordered ingress. The fold's tap and the archive share the same immutable envelopes.
//! Only the archive can acknowledge a durability or visibility fence.
//!
//! The sequencer never refuses a receipt because the disk is slow. What the disk has not yet
//! taken stays in memory, in order, and how far behind it is ([`ArchiveLag`]) is a quantity
//! anyone can read, in receipts and in time.
//!
//! A tap's holder that falls behind is not held in memory: a tap holds at most its window of
//! receipts ([`Tap::behind_bytes`]), and past it holds none and says from where its holder reads
//! the tape instead ([`Taken::Spilled`]), until the holder rejoins it ([`Tap::rejoin`]). The tape
//! holds every receipt, so a holder that falls behind costs time, never memory.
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

/// What a receipt held in a tap counts against the tap's window: the envelope and what its
/// record carries on the heap, its payload and its frame's names. A record that carries no
/// payload counts its envelope alone.
fn weight(env: &Envelope) -> usize {
    let carried = match &env.record {
        Record::Frame {
            origin,
            channel,
            account,
            payload,
            ..
        } => origin.len() + channel.len() + account.len() + payload.len(),
        Record::OrderIntent { payload, .. } | Record::EconomicDecision { payload, .. } => payload.len(),
        Record::Began { .. }
        | Record::OrderOutcome { .. }
        | Record::Forecast { .. }
        | Record::Word { .. }
        | Record::Stopped { .. } => 0,
    };
    std::mem::size_of::<Envelope>() + carried
}

struct TapQueue {
    receipts: VecDeque<Receipt>,
    /// What the receipts held here weigh ([`weight`]).
    held: usize,
    /// The most the receipts held here may weigh: a receipt that would take them past it is not
    /// held, and nor is any after it until the holder rejoins.
    window: usize,
    /// The first receipt this tap did not hold since its holder fell its window behind: the
    /// holder reads it, and everything after it, from the tape until it rejoins.
    spilled: Option<Seq>,
    /// The next receipt the sequencer publishes, held here or not.
    next: Seq,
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
/// sequences them. A holder that falls behind its byte window reads the missing interval
/// from the archive and rejoins the sequencer without making other holders wait.
pub struct Tap {
    first: Seq,
    archive: Arc<Progress>,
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
    /// The holder fell the tap's window behind, and the tap holds nothing from this receipt on:
    /// the holder reads it and those after it from the tape, then rejoins ([`Tap::rejoin`]).
    /// Reported once the holder has taken every receipt held before it.
    Spilled(Seq),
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
    /// Wait only for a receipt this tap has already been offered. The disk
    /// writer publishes after flushing both stores. This neither queues a
    /// barrier behind the live tail nor asserts durability or retention.
    pub fn wait_archived(&self, at: Seq) -> io::Result<()> {
        if at < self.first || at >= self.shared.lock().next {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "receipt outside tap prefix"));
        }
        self.archive.wait_archived(at)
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
        if let Some(receipt) = queue.receipts.pop_front() {
            queue.held -= weight(&receipt);
            return Some(Taken::Receipt(receipt));
        }
        if let Some(from) = queue.spilled {
            return Some(Taken::Spilled(from));
        }
        queue.ended.then_some(Taken::Ended)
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
    /// How many published receipts this tap holds that its holder has not taken yet.
    pub fn behind(&self) -> usize {
        self.shared.lock().receipts.len()
    }
    /// What the receipts this tap holds weigh, against its window.
    pub fn behind_bytes(&self) -> usize {
        self.shared.lock().held
    }
    /// After [`Taken::Spilled`]: hold receipts again from the sequencer's next on, and say which
    /// receipt that is. The holder reads every receipt before it from the tape.
    pub fn rejoin(&mut self) -> Seq {
        let mut queue = self.shared.lock();
        queue.spilled = None;
        queue.next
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
struct Publication {
    next: u64,
    revoked: bool,
    failed: Vec<Box<dyn FnOnce() + Send>>,
}

#[derive(Default)]
struct Progress {
    publication: Mutex<Publication>,
    advanced: Condvar,
    sequenced: AtomicU64,
    sequenced_ns: AtomicU64,
    archived: AtomicU64,
    archived_ns: AtomicU64,
    /// One past the last record this process appended durably itself: zero before any.
    committed: AtomicU64,
}
impl Progress {
    fn wait_archived(&self, at: Seq) -> io::Result<()> {
        let mut prefix = self.publication.lock().expect("archive prefix");
        while !prefix.revoked && prefix.next <= at.0 {
            prefix = self.advanced.wait(prefix).expect("archive prefix");
        }
        if prefix.revoked {
            return Err(broken());
        }
        Ok(())
    }

    fn publish(&self, next: Seq) {
        self.publication.lock().expect("archive prefix").next = next.0;
        self.advanced.notify_all();
    }

    fn revoke(&self) {
        let listeners = {
            let mut prefix = self.publication.lock().expect("archive prefix");
            prefix.revoked = true;
            std::mem::take(&mut prefix.failed)
        };
        self.advanced.notify_all();
        for wake in listeners {
            wake();
        }
    }

    fn on_failure(&self, wake: impl FnOnce() + Send + 'static) {
        let mut prefix = self.publication.lock().expect("archive prefix");
        if prefix.revoked {
            drop(prefix);
            wake();
        } else {
            prefix.failed.push(Box::new(wake));
        }
    }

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
        // A tap whose holder is gone is forgotten. One that is behind holds up to its window;
        // past it, it holds nothing until its holder, reading the tape, rejoins.
        self.taps.retain(|tap| {
            let mut queue = tap.lock();
            if queue.dropped {
                return false;
            }
            queue.next = env.seq.next();
            if queue.spilled.is_none() {
                let weight = weight(&env);
                if !queue.receipts.is_empty() && queue.held + weight > queue.window {
                    queue.spilled = Some(env.seq);
                } else {
                    queue.held += weight;
                    queue.receipts.push_back(Arc::clone(&env));
                }
            }
            drop(queue);
            tap.ready.notify_one();
            true
        });
        self.next = env.seq.next();
    }
    fn tap(&mut self, window: usize) -> io::Result<Tap> {
        self.check()?;
        let shared = Arc::new(TapShared {
            queue: Mutex::new(TapQueue {
                receipts: VecDeque::new(),
                held: 0,
                window,
                spilled: None,
                next: self.next,
                nudged: false,
                ended: false,
                dropped: false,
            }),
            ready: Condvar::new(),
        });
        self.taps.push(Arc::clone(&shared));
        Ok(Tap {
            first: self.next,
            archive: Arc::clone(&self.progress),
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
        self.progress.publish(env.seq.next());
        self.fanout(Arc::new(env.clone()));
        Ok(())
    }
    pub(crate) fn revoke(&mut self) {
        self.failed.store(true, Ordering::Release);
        self.progress.revoke();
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
    pub(crate) fn on_failure(&self, wake: impl FnOnce() + Send + 'static) {
        self.progress.on_failure(wake);
    }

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
                // Dropping the receiver disconnects pending barriers. Wake
                // spill readers as well, including on a disk-thread panic.
                let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    archive_loop(&disk, rx, &written)
                }));
                if !matches!(result, Ok(Ok(()))) {
                    failed.store(true, Ordering::Release);
                    written.revoke();
                    if let Some(s) = state.upgrade() {
                        s.lock().expect("sequencer").revoke();
                    }
                }
                match result {
                    Ok(Ok(())) => {}
                    Ok(Err(e)) => eprintln!("live archive failed: {e}"),
                    Err(panic) => std::panic::resume_unwind(panic),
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
    /// An in-process tap on everything sequenced from now on, holding at most `window` of
    /// receipt weight its holder has not taken ([`Taken::Spilled`]).
    pub(crate) fn tap(&self, window: usize) -> io::Result<Tap> {
        self.lock().tap(window)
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
        // Batch what is waiting now. Continuous ingress cannot keep this
        // publication open by continually extending the end of the batch.
        // A fence is not counted as a receipt and always ends its batch.
        let outstanding = progress.sequenced.load(Ordering::Acquire)
            - progress.archived.load(Ordering::Acquire);
        let limit = usize::try_from(outstanding).expect("queued jobs fit memory").max(1);
        for job in std::iter::once(first).chain(rx.try_iter()).take(limit) {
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
            // The final durable job has a sequence but has not been
            // written yet. It cannot be part of this publication.
            progress.publish(match &durable {
                Some((env, ..)) => env.seq,
                None => expected,
            });
        }
        if let Some((env, class, evidence, prefix)) = durable {
            let stamp = env.stamp;
            disk.append_sequenced_durable(Arc::unwrap_or_clone(env), class, &evidence, prefix)?;
            progress.archived(1, stamp);
            progress.publish(expected);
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
