//! A derived record is a claim, not permission. Only the pinned replay process
//! on a private, inherited channel can corroborate it. The custody thread also
//! checks the immutable receipt, the current facts and the consumed WAL prefix.
use super::View;
use intake::{
    admission,
    execution::{DecisionKey, Link, Manifest, Verifier, VERIFIER_CHANNEL},
};
use serde::Deserialize;
use serde_json::Value;
use std::io::{BufRead, BufReader, Write};
use std::os::fd::OwnedFd;
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::mpsc::{self, Receiver, SyncSender, TryRecvError};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};
use tape::blob::{sha256_bytes, BlobStore};
use tape::clock;
use tape::record::{
    encode_envelope, EconomicBlobRef, Envelope, Record, ECONOMIC_BLOB_SCHEMA,
    ECONOMIC_INLINE_SCHEMA, MAX_ENVELOPE_BYTES,
};
use wire::poll::WakeHandle;

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Config {
    path: PathBuf,
    sha256: [u8; 32],
    replay_timeout_ns: std::num::NonZeroU64,
    execution_plans: Option<Vec<[u8; 32]>>,
    custody_tape: Option<[u8; 32]>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Hello {
    ready: String,
    binary_sha256: [u8; 32],
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Reply {
    decision: DecisionKey,
    execution: Option<Manifest>,
    certificate: Option<Value>,
    refused: Option<bool>,
}

#[derive(Deserialize)]
struct Selection {
    id: String,
    origin: String,
    account: String,
}

#[derive(Deserialize)]
struct Decision {
    cut: u64,
    admitted: bool,
    failure: Value,
    admission_reasons: Vec<Value>,
    selected_declarations: Vec<Value>,
    selected_orders: Vec<Selection>,
    execution: Manifest,
    certificate: Value,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Scope {
    run_seq: u64,
    run_id: u64,
    word_seq: u64,
}

struct Request {
    key: DecisionKey,
    scope: Scope,
    record: Record,
}
struct Capability {
    key: DecisionKey,
    roster: Manifest,
    certificate: Value,
    basket: [u8; 32],
}

impl Request {
    fn check(self, reply: Reply, store: &BlobStore) -> Result<Option<Capability>, String> {
        if self.key != reply.decision {
            return Err("foreign verifier reply".into());
        }
        let (roster, cert) = match (reply.execution, reply.certificate, reply.refused) {
            (None, None, Some(true)) => return Ok(None),
            (Some(m), Some(c), None) => (m, c),
            _ => return Err("malformed verifier verdict".into()),
        };
        let Record::EconomicDecision {
            schema, payload, ..
        } = self.record
        else {
            return Err("expected economic receipt".into());
        };
        let d: Decision = match schema {
            ECONOMIC_INLINE_SCHEMA => {
                serde_json::from_slice(&payload).map_err(|e| e.to_string())?
            }
            ECONOMIC_BLOB_SCHEMA => {
                let r = EconomicBlobRef::decode(&payload).map_err(|e| e.to_string())?;
                let mut raw = store.reader(r.sha256, r.bytes).map_err(|e| e.to_string())?;
                let d =
                    serde_json::from_reader(BufReader::new(&mut raw)).map_err(|e| e.to_string())?;
                raw.finish().map_err(|e| e.to_string())?;
                d
            }
            _ => return Err("unknown decision format".into()),
        };
        if d.cut != self.key.cut
            || !d.admitted
            || !d.failure.is_null()
            || !d.admission_reasons.is_empty()
            || !d.selected_declarations.is_empty()
            || d.execution != roster
            || d.certificate != cert
            || d.selected_orders.len() != roster.legs.len()
            || d.selected_orders
                .iter()
                .zip(&roster.legs)
                .any(|(o, l)| o.id != l.id || o.origin != l.origin || o.account != l.account)
            || cert["run_seq"].as_u64() != Some(self.scope.run_seq)
            || cert["run_id"].as_u64() != Some(self.scope.run_id)
            || cert["word_seq"].as_u64() != Some(self.scope.word_seq)
        {
            return Err("verifier, run and economic payload disagree".into());
        }
        let basket = roster.basket_id(&self.key)?;
        Ok(Some(Capability {
            key: self.key,
            roster,
            certificate: cert,
            basket,
        }))
    }
}

const HANDSHAKE_TIMEOUT: Duration = Duration::from_secs(10);
fn read_line<T: serde::de::DeserializeOwned>(
    reader: &mut BufReader<UnixStream>,
    timeout: Duration,
) -> Result<T, String> {
    let mut buf = Vec::new();
    let start = Instant::now();
    loop {
        let rem = timeout
            .checked_sub(start.elapsed())
            .filter(|d| !d.is_zero())
            .ok_or("verifier timeout")?;
        reader
            .get_ref()
            .set_read_timeout(Some(rem))
            .map_err(|e| e.to_string())?;
        let chunk = reader.fill_buf().map_err(|e| e.to_string())?;
        if chunk.is_empty() {
            return Err("verifier closed".into());
        }
        let end = chunk.iter().position(|&c| c == b'\n');
        let used = match end {
            Some(n) => n + 1,
            None => chunk.len(),
        };
        if used > MAX_ENVELOPE_BYTES - buf.len() {
            return Err("oversized verifier reply".into());
        }
        buf.extend_from_slice(&chunk[..used]);
        reader.consume(used);
        if end.is_some() {
            return serde_json::from_slice(&buf).map_err(|e| e.to_string());
        }
    }
}

/// The process is killed and reaped even if the startup handshake fails.
struct Process(Child);
impl Drop for Process {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

enum Service {
    Replay(Process, BufReader<UnixStream>, Duration),
    #[cfg(test)]
    Loopback,
}

pub(crate) struct Pinned {
    service: Service,
    pub(crate) identity: Verifier,
}

impl Pinned {
    pub(super) fn launch(
        cfg: &Config,
        tape: &Path,
        store: &BlobStore,
        archive: Option<&Path>,
        run_id: u64,
    ) -> Result<Self, String> {
        if let Some(expected) = cfg.custody_tape {
            let first = tape::store::TapeReader::open(tape)
                .and_then(|mut reader| reader.read_next())
                .map_err(|err| err.to_string())?
                .ok_or("missing custody tape origin")?;
            if first.seq.0 != 0 || !matches!(first.record, Record::Began { .. })
                || sha256_bytes(&encode_envelope(&first).map_err(|err| err.to_string())?) != expected
            {
                return Err("standing mandate belongs to another custody history".into());
            }
        }
        if !cfg.path.is_absolute()
            || cfg.sha256 == [0; 32]
            || tape::sha256::hash_file(&cfg.path)
                .map_err(|e| e.to_string())?
                .0
                != cfg.sha256
        {
            return Err("unverified economic replay executable".into());
        }
        let (parent, peer) = UnixStream::pair().map_err(|e| e.to_string())?;
        parent
            .set_write_timeout(Some(HANDSHAKE_TIMEOUT))
            .map_err(|e| e.to_string())?;
        let input = OwnedFd::from(peer.try_clone().map_err(|e| e.to_string())?);
        let mut cmd = Command::new(&cfg.path);
        cmd.env_clear()
            .arg("verify-admission")
            .arg(tape)
            .arg("--blob-dir")
            .arg(store.root());
        if let Some(path) = archive {
            cmd.arg("--archive").arg(path);
        }
        let mut child = Process(
            cmd.stdin(Stdio::from(input))
                .stdout(Stdio::from(OwnedFd::from(peer)))
                .stderr(Stdio::null())
                .spawn()
                .map_err(|e| e.to_string())?,
        );
        drop(cmd);
        let mut io = BufReader::new(parent);
        let hello: Hello = read_line(&mut io, HANDSHAKE_TIMEOUT)?;
        if hello.ready != admission::PROTOCOL
            || hello.binary_sha256 != cfg.sha256
            || child.0.try_wait().map_err(|e| e.to_string())?.is_some()
        {
            return Err("invalid replay verifier handshake".into());
        }
        Ok(Self {
            service: Service::Replay(child, io, Duration::from_nanos(cfg.replay_timeout_ns.get())),
            identity: Verifier {
                protocol: hello.ready,
                binary_sha256: hello.binary_sha256,
                execution_plans: cfg.execution_plans.clone(),
                run_id,
            },
        })
    }

    #[cfg(test)]
    pub(super) fn fixture(run_id: u64) -> Self {
        Self {
            service: Service::Loopback,
            identity: Verifier {
                protocol: admission::PROTOCOL.into(),
                binary_sha256: [7; 32],
                execution_plans: None,
                run_id,
            },
        }
    }
}

enum Work {
    Advance(u64),
    Verify(Box<Request>),
}
struct Worker {
    advancing: std::sync::Arc<std::sync::atomic::AtomicBool>,
    process: Option<Process>,
    send: Option<SyncSender<Work>>,
    results: Receiver<(DecisionKey, Option<Capability>)>,
    thread: Option<JoinHandle<()>>,
    busy: Option<Instant>,
    timeout: Duration,
    interrupt: UnixStream,
}

impl Worker {
    fn new(
        child: Process,
        mut io: BufReader<UnixStream>,
        timeout: Duration,
        store: BlobStore,
        wake: WakeHandle,
    ) -> Result<Self, String> {
        let interrupt = io.get_ref().try_clone().map_err(|e| e.to_string())?;
        // At most one progress watermark and one authorization request.
        let (send, rx) = mpsc::sync_channel::<Work>(2);
        let advancing = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let progress = advancing.clone();
        let (tx, results) = mpsc::sync_channel(1);
        let thread = thread::Builder::new()
            .name("decision-verification".into())
            .spawn(move || {
                let exchange = |io: &mut BufReader<UnixStream>,
                                req: Request|
                 -> Result<Option<Capability>, String> {
                    let mut key = serde_json::to_vec(&req.key).map_err(|e| e.to_string())?;
                    key.push(b'\n');
                    io.get_mut().write_all(&key).map_err(|e| e.to_string())?;
                    req.check(read_line(io, timeout)?, &store)
                };
                for work in rx {
                    let req = match work {
                        Work::Verify(req) => *req,
                        Work::Advance(cut) => {
                            if writeln!(io.get_mut(), "{cut}").is_err()
                                || !matches!(read_line::<u64>(&mut io,timeout),Ok(ack) if ack==cut)
                            {
                                break;
                            }
                            progress.store(false, std::sync::atomic::Ordering::Release);
                            if wake.wake().is_err() {
                                break;
                            }
                            continue;
                        }
                    };
                    let key = req.key.clone();
                    match exchange(&mut io, req) {
                        Ok(c) => {
                            if tx.try_send((key, c)).is_err() {
                                break;
                            }
                        }
                        Err(e) => {
                            eprintln!("capture: verifier revoked: {e}");
                            break;
                        }
                    }
                    if wake.wake().is_err() {
                        break;
                    }
                }
                let _ = wake.wake();
            })
            .map_err(|e| e.to_string())?;
        Ok(Self {
            advancing,
            process: Some(child),
            send: Some(send),
            results,
            thread: Some(thread),
            timeout,
            interrupt,
            busy: None,
        })
    }
    fn healthy(&mut self) -> bool {
        self.process
            .as_mut()
            .is_some_and(|p| matches!(p.0.try_wait(), Ok(None)))
            && self.thread.as_ref().is_some_and(|h| !h.is_finished())
            && self.busy.is_none_or(|t| t.elapsed() < self.timeout)
    }
}
impl Drop for Worker {
    fn drop(&mut self) {
        let _ = self.interrupt.shutdown(std::net::Shutdown::Both);
        drop(self.send.take());
        drop(self.process.take());
        if let Some(h) = self.thread.take() {
            let _ = h.join();
        }
    }
}

/// Track receipt order from the physical stream, never by wall-time proximity.
/// Only the current decision can activate. Supersession revokes even while
/// the worker is still computing an older certificate.
#[derive(Default)]
pub(super) struct Authority {
    tape: Option<[u8; 32]>,
    run: Option<(u64, u64)>,
    word: Option<u64>,
    verifier: Option<Verifier>,
    expected: Option<Verifier>,
    worker: Option<Worker>,
    current: Option<DecisionKey>,
    next: usize,
    issued: Option<Request>,
    advance_to: Option<u64>,
    authorized: Option<Capability>,
    checking: Option<DecisionKey>,
    sessions: std::collections::BTreeMap<(String, String), String>,
    #[cfg(test)]
    loopback: bool,
}

impl Authority {
    pub fn new(p: Option<Pinned>, store: BlobStore, wake: WakeHandle) -> Result<Self, String> {
        let mut owner = Self::default();
        if let Some(p) = p {
            owner.expected = Some(p.identity);
            match p.service {
                Service::Replay(child, io, timeout) => {
                    owner.worker = Some(Worker::new(child, io, timeout, store, wake)?)
                }
                #[cfg(test)]
                Service::Loopback => owner.loopback = true,
            }
        }
        Ok(owner)
    }
    fn reset(&mut self) {
        self.current = None;
        self.next = 0;
        self.issued = None;
        self.advance_to = None;
        self.authorized = None;
    }
    pub fn observe(&mut self, env: &Envelope) -> Result<(), String> {
        if env.seq.0 == 0 {
            self.tape = Some(sha256_bytes(
                &encode_envelope(env).map_err(|e| e.to_string())?,
            ));
        }
        match &env.record {
            Record::Began { run_id, .. } => {
                self.reset();
                self.run = Some((env.seq.0, *run_id));
                self.sessions.clear();
                self.word = None;
                self.verifier = None;
            }
            Record::Stopped { .. } => {
                self.reset();
                self.run = None;
                self.word = None;
                self.verifier = None;
            }
            Record::Word { .. } => {
                self.reset();
                self.word = Some(env.seq.0);
                self.verifier = None;
            }
            Record::Frame {
                origin,
                channel,
                payload,
                account,
                direction: tape::record::Direction::In,
                kind: 1,
                ..
            } if origin == "capture" && channel == "session/environment" => {
                let v: Value = serde_json::from_slice(payload).map_err(|e| e.to_string())?;
                let o = v["origin"].as_str().ok_or("missing session origin")?;
                if v["account"] != *account {
                    return Err("session account mismatch".into());
                }
                let key = (o.to_owned(), account.clone());
                if v["authenticated"] == true && v["tls_verified"] == true {
                    self.sessions.insert(
                        key,
                        v["host"].as_str().ok_or("missing session host")?.into(),
                    );
                } else {
                    self.sessions.remove(&key);
                }
            }
            Record::Frame {
                origin, channel, ..
            } if origin == "capture" && channel == VERIFIER_CHANNEL => {
                let identity = Verifier::decode(env)?;
                if self.verifier.is_some()
                    || self.run.is_none_or(|(_, id)| id != identity.run_id)
                    || self.word.is_none()
                {
                    return Err("misplaced verifier metadata".into());
                }
                self.verifier = Some(identity);
                self.advance_to = env.seq.0.checked_add(1);
            }
            Record::EconomicDecision {
                cut,
                schema,
                payload,
            } => {
                self.reset();
                let (Some((run_seq, run_id)), Some(word_seq)) = (self.run, self.word) else {
                    return Ok(());
                };
                if cut.0 <= word_seq || cut.0 > env.seq.0 {
                    return Ok(());
                }
                let digest = match *schema {
                    ECONOMIC_INLINE_SCHEMA => sha256_bytes(payload),
                    ECONOMIC_BLOB_SCHEMA => {
                        EconomicBlobRef::decode(payload)
                            .map_err(|e| e.to_string())?
                            .sha256
                    }
                    _ => return Err("unknown economic schema".into()),
                };
                let key = DecisionKey {
                    tape: self.tape.ok_or("missing tape genesis")?,
                    seq: env.seq.0,
                    cut: cut.0,
                    sha256: digest,
                };
                self.current = Some(key.clone());
                #[cfg(test)]
                if self.loopback && self.verifier == self.expected {
                    let d: Decision = serde_json::from_slice(payload).map_err(|e| e.to_string())?;
                    let reply = Reply {
                        decision: key.clone(),
                        execution: Some(d.execution),
                        certificate: Some(d.certificate),
                        refused: None,
                    };
                    self.authorized = Request {
                        key: key.clone(),
                        scope: Scope {
                            run_seq,
                            run_id,
                            word_seq,
                        },
                        record: env.record.clone(),
                    }
                    .check(reply, &BlobStore::new(PathBuf::new()))?;
                }
                if self.worker.is_some() && self.verifier == self.expected {
                    self.issued = Some(Request {
                        key,
                        scope: Scope {
                            run_seq,
                            run_id,
                            word_seq,
                        },
                        record: env.record.clone(),
                    });
                }
            }
            Record::OrderIntent { payload, .. } if !payload.is_empty() => {
                let meta: Value = serde_json::from_slice(payload).map_err(|e| e.to_string())?;
                if let Some(raw) = meta.get("economic_decision") {
                    let link: Link =
                        serde_json::from_value(raw.clone()).map_err(|e| e.to_string())?;
                    if self.current.as_ref() != Some(&link.decision)
                        || self.next != link.leg
                        || link.schema != 1
                    {
                        return Err("stale or repeated decision WAL".into());
                    }
                    self.next = self.next.checked_add(1).ok_or("leg overflow")?;
                }
            }
            Record::Forecast { .. } => self.advance_to = env.seq.0.checked_add(1),
            Record::OrderIntent { .. } | Record::OrderOutcome { .. } | Record::Frame { .. } => {}
        }
        Ok(())
    }
    pub fn poll(&mut self) {
        let Some(w) = &mut self.worker else { return };
        let ok = (|| {
            if !w.healthy() {
                return false;
            }
            match w.results.try_recv() {
                Ok((key, c)) => {
                    if self.checking.take() != Some(key.clone()) {
                        return false;
                    }
                    w.busy = None;
                    if self.current.as_ref() == Some(&key) {
                        self.authorized = c;
                    }
                }
                Err(TryRecvError::Empty) => {}
                Err(TryRecvError::Disconnected) => return false,
            }
            if self.checking.is_none() {
                if let Some(req) = self.issued.take() {
                    self.checking = Some(req.key.clone());
                    w.busy = Some(Instant::now());
                    if w.send
                        .as_ref()
                        .is_none_or(|tx| tx.try_send(Work::Verify(Box::new(req))).is_err())
                    {
                        return false;
                    }
                } else if self.verifier == self.expected
                    && !w.advancing.load(std::sync::atomic::Ordering::Acquire)
                {
                    if let Some(cut) = self.advance_to.take() {
                        w.advancing
                            .store(true, std::sync::atomic::Ordering::Release);
                        if w.send
                            .as_ref()
                            .is_none_or(|tx| tx.try_send(Work::Advance(cut)).is_err())
                        {
                            return false;
                        }
                    }
                }
            }
            true
        })();
        if !ok {
            self.authorized = None;
            self.issued = None;
            self.checking = None;
            self.expected = None;
            self.worker = None;
            eprintln!("capture: replay verifier lost; new risk disabled");
        }
    }

    pub fn endpoint(
        &self,
        view: &View,
        origin: &str,
        account: &str,
        host: &str,
        port: u16,
    ) -> bool {
        #[cfg(test)]
        if self.loopback {
            return account == "drill-key" && host == "localhost";
        }
        if self
            .sessions
            .get(&(origin.into(), account.into()))
            .is_none_or(|h| h != host)
        {
            return false;
        }
        let scope = exact::name::Agreement::of(exact::name::Scoped::of(
            b"capital_environment",
            account.as_bytes(),
        ));
        let Some(params) = view.account_term_params(origin, account, &scope) else {
            return false;
        };
        let field = |name: &[u8]| {
            params.iter().find_map(|p| {
                if p.quantity.id().code() != name {
                    return None;
                }
                if let exact::schema::ParamValue::Quantity { quantity } = &p.value {
                    Some(quantity.id().code())
                } else {
                    None
                }
            })
        };
        let Some((_, law)) = view
            .current_utc()
            .and_then(|at| view.capital_environment_term(origin, &at))
        else {
            return false;
        };
        port == 443
            && law.hosts.get(host).is_some_and(|v| v == "production")
            && field(b"authenticated_host") == Some(host.as_bytes())
            && field(b"capital_environment") == Some(b"production".as_slice())
            && field(b"clearing_identity") == Some(law.domain.as_bytes())
    }

    pub fn can_write(&mut self, view: &View) -> bool {
        #[cfg(test)]
        if self.loopback {
            return true;
        }
        self.lease(view).is_ok()
    }

    pub fn checking(&self) -> bool {
        self.checking.is_some() || self.issued.is_some()
    }

    pub fn verify(
        &mut self,
        view: &View,
        request: &Value,
        account: &str,
        wal: Option<u64>,
    ) -> Result<(), String> {
        self.poll();
        let raw = request
            .get("economic_decision")
            .ok_or("missing_economic_decision")?;
        let link: Link =
            serde_json::from_value(raw.clone()).map_err(|_| "invalid_decision_link")?;
        if self.current.as_ref() != Some(&link.decision)
            || self.verifier != self.expected
            || self.expected.is_none()
        {
            return Err("stale_decision_or_no_verifier".into());
        }
        if self.checking.as_ref() == Some(&link.decision) || self.issued.is_some() {
            return Err("verification_in_progress".into());
        }
        let cap = self.authorized.as_ref().ok_or("decision_not_verified")?;
        cap.bind(&link, request, account, self.next, wal.is_some())?;
        #[cfg(test)]
        if self.loopback && account == "drill-key" && cap.certificate["control"] == true {
            return Ok(());
        }
        match wal {
            None => admission::verify(view, &cap.key, &cap.roster, &cap.certificate, link.leg),
            Some(seq) => admission::verify_after(
                view,
                &cap.key,
                &cap.roster,
                &cap.certificate,
                link.leg,
                seq,
            ),
        }?;
        // Verification can be much slower than the lease. Recheck against
        // actual wall/continuous clocks and process health, not the last tape
        // stamp or the time at which the verifier began work.
        self.lease(view)
    }

    fn lease(&mut self, view: &View) -> Result<(), String> {
        let cap = self.authorized.as_ref().ok_or("decision_not_verified")?;
        if self.worker.as_mut().is_none_or(|w| !w.healthy()) {
            return Err("order_verifier_unavailable".into());
        }
        let now = clock::now();
        let wall = cap.certificate["valid_before_wall_ns"]
            .as_u64()
            .ok_or("missing_lease")?;
        if now.monotonic_ns >= cap.roster.deadline_monotonic_ns
            || now
                .wall_ns
                .checked_add(view.clock_uncertainty_ns().ok_or("missing_clock_bound")?)
                .is_none_or(|t| t >= wall)
        {
            return Err("expired_economic_lease".into());
        }
        Ok(())
    }
}

impl Capability {
    fn bind(
        &self,
        link: &Link,
        request: &Value,
        account: &str,
        next: usize,
        spent: bool,
    ) -> Result<(), String> {
        let leg = self.roster.legs.get(link.leg).ok_or("unexpected_leg")?;
        if link.schema != 1
            || link.decision != self.key
            || link.prefix != self.roster.prefix
            || link.basket != self.basket
            || link.leg.checked_add(usize::from(spent)) != Some(next)
            || request["client_order_id"] != format!("{}-{}", link.prefix, link.leg)
            || request["origin"] != leg.origin
            || account != leg.account
            || request["deadline_monotonic_ns"].as_u64() != Some(self.roster.deadline_monotonic_ns)
            || request["evidence_seqs"] != serde_json::json!([self.key.seq])
        {
            return Err("execution_link_mismatch".into());
        }
        let mut bare = request.clone();
        let fields = bare.as_object_mut().ok_or("invalid request")?;
        fields.remove("economic_decision");
        fields.remove("evidence_seqs");
        if sha256_bytes(&serde_json::to_vec(&bare).map_err(|e| e.to_string())?) != leg.wire_sha256 {
            return Err("wire_digest_mismatch".into());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use intake::execution::Leg;
    use serde_json::json;
    use tape::record::Seq;

    fn claimed() -> (Request, Reply, Value, Link) {
        let mut wire = json!({"client_order_id":"pair-0","origin":"venue","asset":"USD","deadline_monotonic_ns":900,"method":"POST","target":"/order","body":{"quantity":"2","price":"0.51"}});
        let roster = Manifest {
            schema: 1,
            prefix: "pair".into(),
            deadline_monotonic_ns: 900,
            legs: vec![Leg {
                id: "native".into(),
                origin: "venue".into(),
                account: "ledger".into(),
                wire_sha256: sha256_bytes(&serde_json::to_vec(&wire).unwrap()),
            }],
        };
        let certificate = json!({"run_id":8,"run_seq":1,"word_seq":2});
        let payload=serde_json::to_vec(&json!({"cut":5,"admitted":true,"failure":null,"admission_reasons":[],"selected_declarations":[],"selected_orders":roster.legs,"execution":roster,"certificate":certificate})).unwrap();
        let key = DecisionKey {
            tape: [1; 32],
            seq: 7,
            cut: 5,
            sha256: sha256_bytes(&payload),
        };
        let link = Link {
            schema: 1,
            decision: key.clone(),
            prefix: "pair".into(),
            leg: 0,
            basket: roster.basket_id(&key).unwrap(),
        };
        wire["evidence_seqs"] = json!([7]);
        wire["economic_decision"] = json!(link);
        let req = Request {
            key: key.clone(),
            scope: Scope {
                run_id: 8,
                run_seq: 1,
                word_seq: 2,
            },
            record: Record::EconomicDecision {
                schema: ECONOMIC_INLINE_SCHEMA,
                cut: Seq(5),
                payload,
            },
        };
        (
            req,
            Reply {
                decision: key,
                execution: Some(roster),
                certificate: Some(certificate),
                refused: None,
            },
            wire,
            link,
        )
    }

    #[test]
    fn matching_receipts_are_not_authority_and_never_cover_a_changed_order() {
        let store = BlobStore::new(PathBuf::new());
        let (req, reply, wire, link) = claimed();
        let cap = req.check(reply, &store).unwrap().unwrap();
        cap.bind(&link, &wire, "ledger", 0, false).unwrap();
        cap.bind(&link, &wire, "ledger", 1, true).unwrap();
        assert!(cap.bind(&link, &wire, "ledger", 1, false).is_err());
        assert!(cap.bind(&link, &wire, "ledger", 0, true).is_err());
        assert!(cap.bind(&link, &wire, "other", 0, false).is_err());
        for field in [
            "origin",
            "target",
            "client_order_id",
            "deadline_monotonic_ns",
            "evidence_seqs",
            "body",
        ] {
            let mut changed = wire.clone();
            changed[field] = Value::Null;
            assert!(
                cap.bind(&link, &changed, "ledger", 0, false).is_err(),
                "{field}"
            );
        }
        let mut other = link.clone();
        other.decision.tape[0] ^= 1;
        assert!(cap.bind(&other, &wire, "ledger", 0, false).is_err());
        let mut owner = Authority {
            current: Some(link.decision),
            authorized: Some(cap),
            ..Authority::default()
        };
        assert!(owner.verify(&View::new(), &wire, "ledger", None).is_err());
        let (req, mut reply, _, _) = claimed();
        reply.decision.sha256[1] ^= 1;
        assert!(req.check(reply, &store).is_err());
        for field in ["word_seq", "run_seq", "run_id"] {
            let (req, mut reply, _, _) = claimed();
            reply.certificate.as_mut().unwrap()[field] = json!(99);
            assert!(req.check(reply, &store).is_err());
        }
        let (req, mut reply, _, _) = claimed();
        reply.refused = Some(true);
        assert!(req.check(reply, &store).is_err());
    }

    #[test]
    fn archived_decision_requires_matching_digest_and_length() {
        let dir = std::env::temp_dir().join(format!(
            "decision-blob-{}-{}",
            std::process::id(),
            clock::now().monotonic_ns
        ));
        let store = BlobStore::new(dir.clone());
        for n in [0, 1] {
            let (mut req, reply, _, _) = claimed();
            let Record::EconomicDecision {
                schema, payload, ..
            } = &mut req.record
            else {
                unreachable!()
            };
            *schema = ECONOMIC_BLOB_SCHEMA;
            let hash = store.put(payload).unwrap();
            *payload = EconomicBlobRef {
                sha256: hash,
                bytes: u64::try_from(payload.len()).unwrap() + n,
            }
            .encode();
            assert_eq!(req.check(reply, &store).is_ok(), n == 0);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn stalled_or_disconnected_private_worker_revokes_without_an_approval() {
        for stalled in [false, true] {
            let child = Command::new("/bin/sleep")
                .arg("30")
                .env_clear()
                .spawn()
                .unwrap();
            let (io, peer) = UnixStream::pair().unwrap();
            let (_poll, wake) = wire::poll::WakeablePoll::new().unwrap();
            let pin = Verifier {
                protocol: admission::PROTOCOL.into(),
                run_id: 8,
                binary_sha256: [1; 32],
                execution_plans: None,
            };
            let mut owner = Authority::new(
                Some(Pinned {
                    service: Service::Replay(
                        Process(child),
                        BufReader::new(io),
                        Duration::from_millis(100),
                    ),
                    identity: pin,
                }),
                BlobStore::new(PathBuf::new()),
                wake,
            )
            .unwrap();
            let (req, _, _, _) = claimed();
            owner.current = Some(req.key.clone());
            owner.issued = Some(req);
            owner.poll();
            assert!(owner.checking());
            if !stalled {
                peer.shutdown(std::net::Shutdown::Both).unwrap();
            }
            let until = Instant::now() + Duration::from_secs(2);
            while owner.worker.is_some() && Instant::now() < until {
                owner.poll();
                thread::sleep(Duration::from_millis(2));
            }
            assert!(
                owner.worker.is_none() && owner.expected.is_none() && owner.authorized.is_none()
            );
        }
    }

    #[test]
    fn verifier_reply_must_be_framed_and_unambiguous() {
        for frame in [
            b"{}".as_slice(),
            b"{}\n",
            b"{\"ready\":\"a\",\"ready\":\"b\"}\n",
        ] {
            let (io, mut peer) = UnixStream::pair().unwrap();
            peer.write_all(frame).unwrap();
            peer.shutdown(std::net::Shutdown::Write).unwrap();
            assert!(
                read_line::<Hello>(&mut BufReader::new(io), Duration::from_millis(50)).is_err()
            );
        }
    }
}
