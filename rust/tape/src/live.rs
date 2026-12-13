//! Single ordered ingress. Subscribers and the archive share the same immutable
//! envelopes. Only the archive can acknowledge a durability or visibility fence.
//!
//! The sequencer never refuses a receipt because the disk is slow. What the disk has not yet
//! taken stays in memory, in order, and how far behind it is ([`ArchiveLag`]) is a quantity
//! anyone can read, in receipts and in time. The machine's memory is the only bound.
use crate::{
    clock::Stamp,
    record::{decode_body, encode_envelope, Envelope, Record, Seq, MAX_ENVELOPE_BYTES},
    retention::StorageClass,
    store::TapeWriter,
};
use std::{
    collections::VecDeque,
    fs,
    io::{self, Read, Write as _},
    os::unix::{
        fs::PermissionsExt,
        net::{UnixListener, UnixStream},
    },
    path::{Path, PathBuf},
    sync::{
        atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering},
        mpsc::{self, Receiver, Sender, SyncSender},
        Arc, Condvar, Mutex, MutexGuard, Weak,
    },
    thread,
    time::Duration,
};

const MAGIC: &[u8; 8] = b"SEMLIVE1";
fn broken() -> io::Error {
    io::Error::new(
        io::ErrorKind::BrokenPipe,
        "live prefix revoked; reconnect and rebuild",
    )
}

/// A local read-only consumer. The bootstrap cut is exclusive. All later
/// deliveries must be contiguous, even those irrelevant to a given policy.
pub struct Client {
    stream: io::BufReader<UnixStream>,
    nonblocking: bool,
    next: u64,
    bytes: Vec<u8>,
    used: usize,
    last_len: usize,
    failed: bool,
}
impl Client {
    pub fn connect(tape: &Path) -> io::Result<Self> {
        let mut stream = UnixStream::connect(tape.join("live"))?;
        let mut header = [0; 16];
        stream.read_exact(&mut header)?;
        if &header[..8] != MAGIC {
            return Err(broken());
        }
        let next = u64::from_le_bytes(header[8..].try_into().expect("cut"));
        Ok(Self {
            stream: io::BufReader::with_capacity(64 * 1024, stream),
            nonblocking: false,
            next,
            bytes: vec![0; 4],
            used: 0,
            last_len: 0,
            failed: false,
        })
    }
    pub fn cut(&self) -> u64 {
        self.next
    }
    pub fn recv(&mut self) -> io::Result<Envelope> {
        self.read(false)?.ok_or_else(broken)
    }
    pub fn try_recv(&mut self) -> io::Result<Option<Envelope>> {
        self.read(true)
    }
    fn read(&mut self, nonblocking: bool) -> io::Result<Option<Envelope>> {
        if self.failed {
            return Err(broken());
        }
        self.failed = true;
        if self.nonblocking != nonblocking {
            self.stream.get_ref().set_nonblocking(nonblocking)?;
            self.nonblocking = nonblocking;
        }
        loop {
            match self.stream.read(&mut self.bytes[self.used..]) {
                Ok(0) => return Err(broken()),
                Ok(n) => self.used += n,
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                Err(e) if nonblocking && e.kind() == io::ErrorKind::WouldBlock => {
                    self.failed = false;
                    return Ok(None);
                }
                Err(e) => return Err(e),
            }
            if self.used != self.bytes.len() {
                continue;
            }
            if self.used == 4 {
                let len = usize::try_from(u32::from_le_bytes(
                    self.bytes[..4].try_into().expect("record length"),
                ))
                .map_err(|_| broken())?;
                if len == 0 || len > MAX_ENVELOPE_BYTES {
                    return Err(broken());
                }
                self.bytes.resize(4 + len, 0);
                continue;
            }
            let env = decode_body(&self.bytes[4..])?;
            if env.seq.0 != self.next {
                return Err(broken());
            }
            self.next = self.next.checked_add(1).ok_or_else(broken)?;
            self.last_len = self.bytes.len();
            self.bytes.truncate(4);
            self.used = 0;
            self.failed = false;
            return Ok(Some(env));
        }
    }
}

/// Drain the sequenced transport independently of model replay, selection and
/// output. A disconnected or overflowing reader cannot attest a current cut.
pub struct Intake {
    rx: Receiver<(Envelope, usize)>,
    socket: UnixStream,
    queued: Arc<AtomicUsize>,
    received: Arc<AtomicU64>,
    failed: Arc<AtomicBool>,
}
impl Intake {
    pub fn start(mut client: Client) -> io::Result<Self> {
        let socket = client.stream.get_ref().try_clone()?;
        let (tx, rx) = mpsc::channel();
        let queued = Arc::new(AtomicUsize::new(0));
        let failed = Arc::new(AtomicBool::new(false));
        let bytes = Arc::clone(&queued);
        let received = Arc::new(AtomicU64::new(client.cut()));
        let published = Arc::clone(&received);
        let revoked = Arc::clone(&failed);
        thread::Builder::new().name("journal-receive".into()).spawn(move || {
            while let Ok(env) = client.recv() {
                // Charge each complete frame plus its slot, even for empty controls.
                let size = client.last_len + std::mem::size_of::<Envelope>();
                if bytes.fetch_add(size, Ordering::AcqRel) + size > 2 * MAX_ENVELOPE_BYTES
                    || tx.send((env, size)).is_err() {
                    break;
                }
                published.store(client.cut(), Ordering::Release);
            }
            revoked.store(true, Ordering::Release);
        })?;
        Ok(Self { rx, socket, queued, received, failed })
    }
    /// Exclusive end of a contiguous prefix already delivered to the queue.
    /// A consumer may dequeue the last item before its publication here.
    pub fn received_cut(&self) -> io::Result<u64> {
        let cut = self.received.load(Ordering::Acquire);
        if self.failed.load(Ordering::Acquire) {
            return Err(broken());
        }
        Ok(cut)
    }
    pub fn receive(&self, wait: bool) -> io::Result<Option<Envelope>> {
        let (env,size) = if wait {
            self.rx.recv().map_err(|_| broken())?
        } else {
            match self.rx.try_recv() {
                Ok(item) => item,
                Err(mpsc::TryRecvError::Empty) => return Ok(None),
                Err(mpsc::TryRecvError::Disconnected) => return Err(broken()),
            }
        };
        self.queued.fetch_sub(size, Ordering::AcqRel);
        Ok(Some(env))
    }
}
impl Drop for Intake {
    fn drop(&mut self) {
        let _ = self.socket.shutdown(std::net::Shutdown::Both);
    }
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
        // as ahead of what was sequenced.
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
enum Write {
    Complete(Receipt),
    Tail(Arc<Vec<u8>>, usize),
}
struct Subscriber {
    tx: SyncSender<Write>,
    cancel: UnixStream,
    // Includes the bootstrap handshake. Only this sequencer increments;
    // only the single socket writer releases a slot after its full write.
    outstanding: Arc<AtomicUsize>,
}
impl Subscriber {
    fn publish(&self, env: &Receipt, bytes: &mut Option<Arc<Vec<u8>>>) -> bool {
        use rustix::net::{send, SendFlags};
        // Avoid a second thread wakeup on the common small, empty-queue path.
        // Never block a reactor on a subscriber; the first partial write
        // transfers ownership until *all* queued messages are complete.
        let work = if self.outstanding.load(Ordering::Acquire) == 0
            && matches!(&env.record,Record::Frame{payload,..} if payload.len()<=4096)
        {
            if bytes.is_none() {
                let Ok(wire) = encode_envelope(env) else {
                    return false;
                };
                *bytes = Some(Arc::new(wire));
            }
            let wire = bytes.as_ref().expect("encoded receipt");
            let flags = SendFlags::DONTWAIT;
            #[cfg(target_os = "linux")]
            let flags = flags | SendFlags::NOSIGNAL;
            match send(&self.cancel, wire, flags) {
                Ok(n) if n == wire.len() => return true,
                Ok(n) => Write::Tail(Arc::clone(wire), n),
                Err(rustix::io::Errno::AGAIN | rustix::io::Errno::INTR) => {
                    Write::Tail(Arc::clone(wire), 0)
                }
                Err(_) => return false,
            }
        } else {
            Write::Complete(Arc::clone(env))
        };
        self.outstanding.fetch_add(1, Ordering::AcqRel);
        self.tx.try_send(work).is_ok()
    }
}
pub(crate) struct Front {
    next: Seq,
    archive: Sender<Job>,
    progress: Arc<Progress>,
    subscribers: Vec<Subscriber>,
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
        let mut encoded = None;
        self.subscribers.retain(|s| {
            if s.publish(&env, &mut encoded) {
                true
            } else {
                // Never wait on an individual desk and never let it resume past a hole.
                let _ = s.cancel.shutdown(std::net::Shutdown::Both);
                false
            }
        });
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
        for s in self.subscribers.drain(..) {
            let _ = s.cancel.shutdown(std::net::Shutdown::Both);
        }
        // A revoked prefix ends every tap: its holder sees the end, not a hole.
        self.end_taps();
    }
    pub(crate) fn finish(&mut self, dir: &Path) {
        let _ = fs::remove_file(dir.join("live"));
        self.closed = true;
        self.subscribers.clear();
        self.end_taps();
    }
}

pub(crate) struct Hub {
    front: Arc<Mutex<Front>>,
    progress: Arc<Progress>,
    path: PathBuf,
}
impl Hub {
    pub(crate) fn failed(&self) -> bool {
        self.lock().failed.load(Ordering::Acquire)
    }
    pub(crate) fn start(dir: &Path, disk: TapeWriter) -> io::Result<Self> {
        fs::set_permissions(dir, fs::Permissions::from_mode(0o700))?;
        let path = dir.join("live");
        let staging = dir.join(".lv");
        if staging.exists() {
            fs::remove_file(&staging)?;
        }
        let listener = UnixListener::bind(&staging)?;
        fs::set_permissions(&staging, fs::Permissions::from_mode(0o600))?;
        listener.set_nonblocking(true)?;
        let (archive, rx) = mpsc::channel();
        let progress = Arc::new(Progress::default());
        let failed = Arc::new(AtomicBool::new(false));
        let front = Arc::new(Mutex::new(Front {
            next: disk.next_seq(),
            archive,
            progress: Arc::clone(&progress),
            subscribers: vec![],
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
        let state = Arc::downgrade(&front);
        thread::Builder::new()
            .name("live-attach".into())
            .spawn(move || accept(listener, state))?;
        fs::rename(staging, &path)?;
        Ok(Self {
            front,
            progress,
            path,
        })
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
        // The disk's thread being gone is a failure. Its being behind is not: the receipt waits
        // in memory, in order, and the lag is there to be read.
        if f.archive
            .send(Job::Data(Arc::clone(&env), class))
            .is_err()
        {
            f.revoke();
            return Err(broken());
        }
        f.progress.sequenced(stamp);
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
        // A closed writer may still be referenced after the successor has
        // acquired the tape. Never unlink the successor's endpoint.
        let mut front = self.lock();
        if !front.closed {
            let _ = fs::remove_file(&self.path);
        }
        // Nothing sequences through a dropped hub: a tap's holder is told, not left waiting.
        front.end_taps();
    }
}

fn archive_loop(disk: &TapeWriter, rx: Receiver<Job>, progress: &Progress) -> io::Result<()> {
    while let Ok(first) = rx.recv() {
        let mut expected = disk.next_seq();
        let mut batch = Vec::new();
        let mut fence = None;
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

// All descriptors for a connection share O_NONBLOCK. Only the writer
// thread can await readiness; never switch the underlying socket back to
// blocking, even temporarily (MSG_DONTWAIT alone can block on Darwin).
fn finish_bytes(stream: &mut UnixStream, mut bytes: &[u8]) -> io::Result<()> {
    use rustix::event::{poll, PollFd, PollFlags, Timespec};
    let until = std::time::Instant::now() + Duration::from_secs(5);
    while !bytes.is_empty() {
        match stream.write(bytes) {
            Ok(0) => return Err(broken()),
            Ok(n) => bytes = &bytes[n..],
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                let rem = until
                    .checked_duration_since(std::time::Instant::now())
                    .ok_or_else(broken)?;
                let timeout = Timespec {
                    tv_sec: i64::try_from(rem.as_secs()).expect("5 seconds"),
                    tv_nsec: i64::from(rem.subsec_nanos()),
                };
                let mut fds = [PollFd::new(stream, PollFlags::OUT)];
                match poll(&mut fds, Some(&timeout)) {
                    Ok(0) => return Err(broken()),
                    Ok(_) | Err(rustix::io::Errno::INTR) => (),
                    Err(err) => return Err(err.into()),
                }
            }
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

fn accept(listener: UnixListener, state: Weak<Mutex<Front>>) {
    while let Some(front) = state.upgrade() {
        match listener.accept() {
            Ok((mut stream, _)) => {
                let Ok(cancel) = stream.try_clone() else {
                    continue;
                };
                let (tx, rx) = mpsc::sync_channel(131072);
                let outstanding = Arc::new(AtomicUsize::new(1));
                let (cut, reply) = {
                    let mut f = front.lock().expect("sequencer");
                    let Ok(reply) = f.barrier() else { return };
                    f.subscribers.push(Subscriber {
                        tx,
                        cancel,
                        outstanding: Arc::clone(&outstanding),
                    });
                    (f.next, reply)
                };
                if let Err(e) =
                    thread::Builder::new()
                        .name("live-publish".into())
                        .spawn(move || {
                            let publish = move || -> io::Result<()> {
                                stream.set_nonblocking(true)?;
                                if reply.recv().map_err(|_| broken())? != cut {
                                    return Err(broken());
                                }
                                finish_bytes(&mut stream, MAGIC)?;
                                finish_bytes(&mut stream, &cut.0.to_le_bytes())?;
                                outstanding.fetch_sub(1, Ordering::Release);
                                for job in rx {
                                    match job {
                                        Write::Complete(env) => {
                                            finish_bytes(&mut stream, &encode_envelope(&env)?)?
                                        }
                                        Write::Tail(bytes, n) => {
                                            finish_bytes(&mut stream, &bytes[n..])?
                                        }
                                    }
                                    outstanding.fetch_sub(1, Ordering::Release);
                                }
                                Ok(())
                            };
                            if let Err(e) = publish() {
                                eprintln!("live subscriber disconnected: {e}");
                            }
                        })
                {
                    eprintln!("cannot start live publisher: {e}");
                }
            }
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                drop(front);
                thread::sleep(Duration::from_millis(1));
            }
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(_) => return,
        }
    }
}
