//! Single ordered ingress. Subscribers and the archive share the same immutable
//! envelopes. Only the archive can acknowledge a durability or visibility fence.
use crate::{
    clock::Stamp,
    record::{decode_body, encode_envelope, Envelope, Record, Seq, MAX_ENVELOPE_BYTES},
    retention::StorageClass,
    store::TapeWriter,
};
use std::{
    fs,
    io::{self, Read, Write as _},
    os::unix::{
        fs::PermissionsExt,
        net::{UnixListener, UnixStream},
    },
    path::{Path, PathBuf},
    sync::{
        atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering},
        mpsc::{self, Receiver, SyncSender},
        Arc, Mutex, MutexGuard, Weak,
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
enum Job {
    Data(Receipt, StorageClass),
    Fence(SyncSender<Seq>),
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
    archive: SyncSender<Job>,
    subscribers: Vec<Subscriber>,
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
        self.next = env.seq.next();
    }
    fn barrier(&self) -> io::Result<Receiver<Seq>> {
        self.check()?;
        let (tx, rx) = mpsc::sync_channel(1);
        self.archive
            .try_send(Job::Fence(tx))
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
    }
    pub(crate) fn finish(&mut self, dir: &Path) {
        let _ = fs::remove_file(dir.join("live"));
        self.closed = true;
        self.subscribers.clear();
    }
}

pub(crate) struct Hub {
    front: Arc<Mutex<Front>>,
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
        let (archive, rx) = mpsc::sync_channel(262144);
        let failed = Arc::new(AtomicBool::new(false));
        let front = Arc::new(Mutex::new(Front {
            next: disk.next_seq(),
            archive,
            subscribers: vec![],
            failed: Arc::clone(&failed),
            closed: false,
        }));
        let state = Arc::downgrade(&front);
        thread::Builder::new()
            .name("live-archive".into())
            .spawn(move || {
                if let Err(e) = archive_loop(&disk, rx) {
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
        Ok(Self { front, path })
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
        if f.archive
            .try_send(Job::Data(Arc::clone(&env), class))
            .is_err()
        {
            f.revoke();
            return Err(broken());
        }
        f.fanout(Arc::clone(&env));
        Ok(env)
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
        if !self.lock().closed {
            let _ = fs::remove_file(&self.path);
        }
    }
}

fn archive_loop(disk: &TapeWriter, rx: Receiver<Job>) -> io::Result<()> {
    while let Ok(first) = rx.recv() {
        let mut expected = disk.next_seq();
        let mut batch = Vec::new();
        let mut fence = None;
        for job in std::iter::once(first).chain(rx.try_iter()).take(2048) {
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
        if !batch.is_empty() {
            disk.append_batch_stamped(batch)?;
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
