//! Each transport against a reference peer on loopback, read back from a real tape.
//!
//! Every frame is checked in the kinds and forms `codec::transport` states: each unit's parts
//! joined at its end, an act's parts stamped with the reading its gate permitted it at and its
//! end with the reading after the write, each head read again by `codec::http1`, the reader
//! `codec::framing` reads it with, no credential anywhere on the tape, and each fault at the
//! extent the transport observed.

use std::io::{BufRead as _, BufReader, Read as _, Write as _};
use std::net::{TcpListener, TcpStream, UdpSocket};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{mpsc, Arc};
use std::thread;
use std::time::{Duration, Instant};

use codec::http1::{head_end, request_head, response_head};
use codec::transport::{
    self, BacklogInterval, BodyEnd, Endpoints, PartialUnit, PeerOutcome, PeerVerification,
    TransferEnd, PART_BYTES,
};
use rcgen::{BasicConstraints, CertificateParams, DnType, IsCa, Issuer, KeyPair};
use rustls::crypto::aws_lc_rs;
use rustls::{ServerConfig, ServerConnection, StreamOwned};
use rustls_pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use tape::directory::{Next, Reader};
use tape::gate::Gate;
use tape::receipt::{self, Clock, Settings, Tape};
use tape::record::{Digest, Record, Run, Stamp, StreamId, What, Why};
use wire::auth::{Header, RedactedCredential};
use wire::gate::{Attempted, NotEntered, Sent, Write};
use wire::poll::WakeablePoll;
use wire::tls::{Peer, TrustStore};
use wire::{ftp, http1, ntp, tws, ws, Opening};

// --- the tape ------------------------------------------------------------------------------------

struct TestTape {
    dir: PathBuf,
    tape: Option<Tape>,
    clock: Clock,
}

impl TestTape {
    fn new(name: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(1);
        let id = COUNTER.fetch_add(1, Ordering::SeqCst);
        let dir = std::env::temp_dir().join(format!(
            "semarb-wire-test-{name}-{}-{id}",
            std::process::id()
        ));
        if dir.exists() {
            std::fs::remove_dir_all(&dir).unwrap();
        }
        std::fs::create_dir_all(&dir).unwrap();
        // A clock that moves a millisecond at each reading, so every two readings differ.
        let tick = Arc::new(AtomicU64::new(1_796_620_000_000_000_000));
        let clock: Clock = Arc::new(move || {
            let wall_ns = tick.fetch_add(1_000_000, Ordering::SeqCst);
            Stamp {
                wall_ns,
                monotonic_ns: wall_ns - 1_796_600_000_000_000_000,
            }
        });
        let settings = Settings {
            level: 3,
            segment_bytes: 16 * 1024 * 1024,
            mark_every: Duration::from_millis(50),
            hold_bytes: 8 * 1024 * 1024,
            feeds: 0,
        };
        let run = Run {
            process: u64::from(std::process::id()),
            monotonic_clock: "TEST_MONOTONIC".to_owned(),
            host: "test-host".to_owned(),
            boot: "test-boot".to_owned(),
            binary: Digest::of(b"wire-test"),
        };
        let (tape, _feeds) = receipt::open(&dir, &settings, run, clock.clone()).unwrap();
        Self {
            dir,
            tape: Some(tape),
            clock,
        }
    }

    fn receipt(&self) -> receipt::Receipt {
        self.tape.as_ref().unwrap().receipt()
    }

    fn clock(&self) -> Clock {
        self.clock.clone()
    }

    fn close_and_read_all(mut self) -> Vec<Record> {
        self.tape.take().unwrap().close().unwrap();
        let mut reader = Reader::open(&self.dir);
        let mut records = Vec::new();
        loop {
            match reader.next_item().unwrap() {
                Next::Record(record) => records.push(record),
                Next::Marked { .. } => {}
                Next::End(_) => break,
            }
        }
        std::fs::remove_dir_all(&self.dir).unwrap();
        records
    }
}

impl Drop for TestTape {
    fn drop(&mut self) {
        if let Some(tape) = self.tape.take() {
            drop(tape.close());
        }
        drop(std::fs::remove_dir_all(&self.dir));
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Dir {
    In,
    Out,
}

/// One frame of a stream as the tape holds it.
#[derive(Debug, Clone)]
struct Taped {
    dir: Dir,
    kind: u8,
    bytes: Vec<u8>,
    at: Stamp,
}

/// Every frame of a stream, in the tape's order.
fn frames(records: &[Record], stream: StreamId) -> Vec<Taped> {
    records
        .iter()
        .filter_map(|record| match &record.what {
            What::Received { stream: on, frame } if *on == stream => Some(Taped {
                dir: Dir::In,
                kind: frame.kind,
                bytes: frame.bytes.clone(),
                at: record.at,
            }),
            What::Sent { stream: on, frame } if *on == stream => Some(Taped {
                dir: Dir::Out,
                kind: frame.kind,
                bytes: frame.bytes.clone(),
                at: record.at,
            }),
            What::Began(_)
            | What::Stopped { .. }
            | What::Opened(_)
            | What::Received { .. }
            | What::Sent { .. }
            | What::Ended { .. }
            | What::Stated { .. } => None,
        })
        .collect()
}

/// Why a stream ended.
fn end_of(records: &[Record], stream: StreamId) -> Why {
    let ends: Vec<Why> = records
        .iter()
        .filter_map(|record| match &record.what {
            What::Ended { stream: on, why } if *on == stream => Some(why.clone()),
            What::Began(_)
            | What::Stopped { .. }
            | What::Opened(_)
            | What::Received { .. }
            | What::Sent { .. }
            | What::Ended { .. }
            | What::Stated { .. } => None,
        })
        .collect();
    assert_eq!(ends.len(), 1, "a stream ends once");
    ends[0].clone()
}

/// The frames of one kind in one direction.
fn of_kind(frames: &[Taped], dir: Dir, kind: u8) -> Vec<Taped> {
    frames
        .iter()
        .filter(|frame| frame.dir == dir && frame.kind == kind)
        .cloned()
        .collect()
}

/// Each unit in one direction: its parts joined, and its end frame.
fn units(frames: &[Taped], dir: Dir, part: u8, end: u8) -> Vec<(Vec<u8>, Taped)> {
    let mut units = Vec::new();
    let mut joined = Vec::new();
    for frame in frames.iter().filter(|frame| frame.dir == dir) {
        if frame.kind == part {
            joined.extend_from_slice(&frame.bytes);
        } else if frame.kind == end {
            units.push((std::mem::take(&mut joined), frame.clone()));
        }
    }
    units
}

/// That no record of the tape holds `secret`.
fn absent(records: &[Record], secret: &[u8]) {
    for record in records {
        let bytes: &[u8] = match &record.what {
            What::Received { frame, .. } | What::Sent { frame, .. } => &frame.bytes,
            What::Stated { bytes, .. } => bytes,
            What::Began(_) | What::Stopped { .. } | What::Opened(_) | What::Ended { .. } => &[],
        };
        assert!(
            !bytes.windows(secret.len()).any(|window| window == secret),
            "a credential is on the tape at record {}",
            record.seq.0
        );
    }
}

// --- the gate ------------------------------------------------------------------------------------

/// A right that permits or withholds as the test states, giving back its reading.
struct Right {
    permits: bool,
}

impl Gate for Right {
    type Permit = Stamp;
    type Withheld = &'static str;

    fn permit(self, reading: Stamp) -> Result<Stamp, &'static str> {
        if self.permits {
            Ok(reading)
        } else {
            Err("refused at its reading")
        }
    }

    fn withhold(self) -> &'static str {
        "withheld by the transport"
    }
}

fn permitted() -> Right {
    Right { permits: true }
}

fn refused() -> Right {
    Right { permits: false }
}

/// An act whose write was entered and returned: its permit's reading, `r1`, and `r2`.
fn whole(sent: Sent<Stamp, &'static str>) -> (Stamp, Stamp) {
    match sent {
        Ok(Attempted {
            permit,
            r1,
            write: Write::Whole { r2 },
            recorded,
        }) => {
            assert_eq!(permit, r1, "the permit was given at r1");
            recorded.unwrap();
            assert!(r1.monotonic_ns < r2.monotonic_ns, "r2 is read after r1");
            (r1, r2)
        }
        Ok(Attempted {
            write: Write::Failed { reason },
            ..
        }) => panic!("the write failed: {reason}"),
        Err(NotEntered::Refused { withheld, .. } | NotEntered::Unready { withheld, .. }) => {
            panic!("the write was not entered: {withheld}")
        }
    }
}

/// That an act's parts are stamped `r1` and its end `r2`.
fn stamped(unit: &(Vec<u8>, Taped), frames: &[Taped], part: u8, readings: (Stamp, Stamp)) {
    let (r1, r2) = readings;
    let end = &unit.1;
    assert_eq!(end.at, r2, "the unit's end is stamped r2");
    let parts: Vec<&Taped> = frames
        .iter()
        .filter(|frame| frame.dir == Dir::Out && frame.kind == part && frame.at == r1)
        .collect();
    assert!(!parts.is_empty(), "the unit's parts are stamped r1");
    let joined: Vec<u8> = parts.iter().flat_map(|frame| frame.bytes.clone()).collect();
    assert_eq!(joined, unit.0);
}

// --- reference peers -----------------------------------------------------------------------------

fn secs(count: u64) -> Duration {
    Duration::from_secs(count)
}

fn opening(channel: &'static str) -> Opening<'static> {
    Opening {
        origin: "test-origin",
        channel,
        endpoint: "loopback",
    }
}

struct TestCerts {
    trust: TrustStore,
    server: Arc<ServerConfig>,
    leaf: Vec<u8>,
}

fn test_certs(dns_name: &str) -> TestCerts {
    let ca_key = KeyPair::generate().unwrap();
    let mut ca_params = CertificateParams::default();
    ca_params.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
    ca_params
        .distinguished_name
        .push(DnType::CommonName, "SemArb Test CA");
    let ca_der = ca_params.self_signed(&ca_key).unwrap().der().to_vec();
    let leaf_key = KeyPair::generate().unwrap();
    let issuer = Issuer::from_params(&ca_params, &ca_key);
    let leaf = CertificateParams::new(vec![dns_name.to_owned()])
        .unwrap()
        .signed_by(&leaf_key, &issuer)
        .unwrap()
        .der()
        .to_vec();
    let chain = vec![
        CertificateDer::from(leaf.clone()),
        CertificateDer::from(ca_der.clone()),
    ];
    let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(leaf_key.serialize_der()));
    let mut server = ServerConfig::builder_with_provider(Arc::new(aws_lc_rs::default_provider()))
        .with_safe_default_protocol_versions()
        .unwrap()
        .with_no_client_auth()
        .with_single_cert(chain, key)
        .unwrap();
    server.alpn_protocols = vec![b"http/1.1".to_vec()];
    TestCerts {
        trust: TrustStore::from_der_roots("test-ca", &[ca_der]).unwrap(),
        server: Arc::new(server),
        leaf,
    }
}

fn accept_tls(
    listener: &TcpListener,
    config: &Arc<ServerConfig>,
) -> StreamOwned<ServerConnection, TcpStream> {
    let (tcp, _) = listener.accept().unwrap();
    StreamOwned::new(ServerConnection::new(config.clone()).unwrap(), tcp)
}

/// Read a head through its empty line, keeping what follows it in `carry`.
fn read_head_from(reader: &mut impl std::io::Read, carry: &mut Vec<u8>) -> Vec<u8> {
    loop {
        if let Some(end) = head_end(carry) {
            let rest = carry.split_off(end);
            return std::mem::replace(carry, rest);
        }
        let mut chunk = [0u8; 4096];
        let count = reader.read(&mut chunk).unwrap();
        assert!(count > 0, "the peer closed before the head ended");
        carry.extend_from_slice(&chunk[..count]);
    }
}

/// A request head's field, by its whole name without regard to case.
fn field(head: &[u8], name: &str) -> Option<String> {
    request_head(head)
        .unwrap()
        .headers
        .into_iter()
        .find(|(field, _)| field.eq_ignore_ascii_case(name))
        .map(|(_, value)| value)
}

fn server_frame(fin: bool, opcode: u8, payload: &[u8]) -> Vec<u8> {
    let mut frame = vec![if fin { 0x80 | opcode } else { opcode }];
    match (u8::try_from(payload.len()), u16::try_from(payload.len())) {
        (Ok(short), _) if short < 126 => frame.push(short),
        (_, Ok(medium)) => {
            frame.push(126);
            frame.extend_from_slice(&medium.to_be_bytes());
        }
        (_, Err(_)) => {
            frame.push(127);
            frame.extend_from_slice(&u64::try_from(payload.len()).unwrap().to_be_bytes());
        }
    }
    frame.extend_from_slice(payload);
    frame
}

fn read_client_frame(reader: &mut impl std::io::Read) -> (u8, Vec<u8>) {
    let mut head = [0u8; 2];
    reader.read_exact(&mut head).unwrap();
    assert_ne!(head[1] & 0x80, 0, "a client's frame is masked");
    let length = match head[1] & 0x7f {
        126 => {
            let mut octets = [0u8; 2];
            reader.read_exact(&mut octets).unwrap();
            usize::from(u16::from_be_bytes(octets))
        }
        127 => {
            let mut octets = [0u8; 8];
            reader.read_exact(&mut octets).unwrap();
            usize::try_from(u64::from_be_bytes(octets)).unwrap()
        }
        short => usize::from(short),
    };
    let mut mask = [0u8; 4];
    reader.read_exact(&mut mask).unwrap();
    let mut payload = vec![0u8; length];
    reader.read_exact(&mut payload).unwrap();
    for (byte, key) in payload.iter_mut().zip(mask.iter().cycle()) {
        *byte ^= key;
    }
    (head[0] & 0x0f, payload)
}

fn upgrade_response(request: &[u8], fields: &str) -> Vec<u8> {
    let key = field(request, "sec-websocket-key").unwrap();
    format!(
        "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n\
         Sec-WebSocket-Accept: {}\r\n{fields}\r\n",
        ws::accept_key(&key)
    )
    .into_bytes()
}

// --- HTTP/1.1 ------------------------------------------------------------------------------------

#[test]
fn an_http_exchange_is_on_the_tape_as_it_arrived() {
    let certs = test_certs("localhost");
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let config = certs.server.clone();
    let server = thread::spawn(move || {
        let mut tls = accept_tls(&listener, &config);
        let mut carry = Vec::new();
        let first = read_head_from(&mut tls, &mut carry);
        // The credential reaches the socket, and the transport states the codings it reads.
        assert_eq!(field(&first, "x-api-key").unwrap(), "REAL_API_SECRET_123");
        assert_eq!(field(&first, "accept-encoding").unwrap(), "gzip, deflate");
        assert_eq!(field(&first, "content-length"), None);
        tls.write_all(
            b"HTTP/1.1 103 Early Hints\r\nLink: </style.css>\r\n\r\n\
              HTTP/1.1 200 OK\r\nContent-Length: 5\r\nSet-Cookie: sid=COOKIE_SECRET\r\n\r\nhello",
        )
        .unwrap();
        tls.flush().unwrap();
        read_head_from(&mut tls, &mut carry);
        tls.write_all(
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n\
              5;ext=1\r\nhello\r\n6\r\n world\r\n0\r\nX-Check: yes\r\n\r\n",
        )
        .unwrap();
        tls.flush().unwrap();
        read_head_from(&mut tls, &mut carry);
        tls.write_all(b"HTTP/1.1 200 OK\r\n\r\nclose-body").unwrap();
        tls.conn.send_close_notify();
        tls.flush().unwrap();
    });

    let tape = TestTape::new("http1_exchange");
    let peer = Peer {
        connect_addr: &addr,
        server_name: "localhost",
        trust: &certs.trust,
        connect_timeout: secs(5),
    };
    let mut connection = http1::Connection::connect(
        &tape.receipt(),
        &opening("http/api"),
        &peer,
        "localhost",
        Some(secs(5)),
        tape.clock(),
    )
    .unwrap();
    let stream = connection.stream().unwrap();
    let request = |target: &str, headers: Vec<Header>| http1::Request {
        method: "GET".to_owned(),
        target: target.to_owned(),
        headers,
        body: Vec::new(),
    };
    let secret = Header::secret(
        "X-API-Key",
        RedactedCredential::secret("API-KEY", "v1", true, "REAL_API_SECRET_123"),
    );
    let prepared = connection
        .prepare(&request("/v1/a?b=c", vec![secret]))
        .unwrap();
    let readings = whole(connection.send(permitted(), prepared));
    let answer = connection.receive().unwrap();
    assert_eq!(answer.status, 200);
    assert_eq!(answer.end, BodyEnd::StatedLength(5));
    assert!(answer.reusable);

    let prepared = connection.prepare(&request("/v1/b", Vec::new())).unwrap();
    whole(connection.send(permitted(), prepared));
    let answer = connection.receive().unwrap();
    assert_eq!(
        answer.end,
        BodyEnd::FinalChunk {
            total_bytes: 11,
            trailers: b"X-Check: yes\r\n".to_vec(),
        }
    );

    let prepared = connection
        .prepare(&request("/v1/close", Vec::new()))
        .unwrap();
    whole(connection.send(permitted(), prepared));
    let answer = connection.receive().unwrap();
    assert_eq!(answer.end, BodyEnd::ConnectionClose { total_bytes: 10 });
    assert!(!answer.reusable);
    assert!(!connection.is_reusable());
    server.join().unwrap();

    let records = tape.close_and_read_all();
    absent(&records, b"REAL_API_SECRET_123");
    absent(&records, b"COOKIE_SECRET");
    let frames = frames(&records, stream);
    use transport::http1::*;
    assert_eq!((frames[0].dir, frames[0].kind), (Dir::In, ADDRESSES));
    Endpoints::decode(&frames[0].bytes).unwrap();
    assert_eq!(
        (frames[1].dir, frames[1].kind),
        (Dir::In, PEER_VERIFICATION)
    );
    let verification = PeerVerification::decode(&frames[1].bytes).unwrap();
    assert_eq!(verification.presented_chain_der[0], certs.leaf);
    assert!(matches!(verification.outcome, PeerOutcome::Verified { .. }));

    // The requests: each the act's bytes, each credential as its marker.
    let requests = units(&frames, Dir::Out, REQUEST_PART, REQUEST_END);
    assert_eq!(requests.len(), 3);
    stamped(&requests[0], &frames, REQUEST_PART, readings);
    let first = &requests[0].0;
    let head = request_head(&first[..head_end(first).unwrap()]).unwrap();
    assert_eq!(
        (head.method.as_str(), head.target.as_str()),
        ("GET", "/v1/a?b=c")
    );
    assert_eq!(
        head.headers,
        vec![
            ("Host".to_owned(), "localhost".to_owned()),
            (
                "X-API-Key".to_owned(),
                "<redacted scheme=API-KEY version=v1 reusable=true wire_len=19>".to_owned()
            ),
            ("Accept-Encoding".to_owned(), "gzip, deflate".to_owned()),
        ]
    );
    assert!(requests.iter().all(|(_, end)| end.bytes.is_empty()));

    // The heads: the interim one, then each final one, every credential as its marker.
    let heads = units(&frames, Dir::In, RESPONSE_HEAD_PART, RESPONSE_HEAD_END);
    let statuses: Vec<u16> = heads
        .iter()
        .map(|(head, _)| response_head(head).unwrap().status)
        .collect();
    assert_eq!(statuses, vec![103, 200, 200, 200]);
    assert_eq!(
        response_head(&heads[1].0).unwrap().headers,
        vec![
            ("Content-Length".to_owned(), "5".to_owned()),
            (
                "Set-Cookie".to_owned(),
                "<redacted-response-credential wire_len=17>".to_owned()
            ),
        ]
    );

    // The bodies, as they arrived, and how each ended.
    let bodies: Vec<(Vec<u8>, BodyEnd)> = units(&frames, Dir::In, BODY_PART, BODY_END)
        .into_iter()
        .map(|(body, end)| (body, BodyEnd::decode(&end.bytes).unwrap()))
        .collect();
    assert_eq!(
        bodies,
        vec![
            (b"hello".to_vec(), BodyEnd::StatedLength(5)),
            (
                b"hello world".to_vec(),
                BodyEnd::FinalChunk {
                    total_bytes: 11,
                    trailers: b"X-Check: yes\r\n".to_vec(),
                }
            ),
            (
                b"close-body".to_vec(),
                BodyEnd::ConnectionClose { total_bytes: 10 }
            ),
        ]
    );
    assert_eq!(end_of(&records, stream), Why::Origin);
}

#[test]
fn an_http_request_leaves_only_under_its_gate() {
    let certs = test_certs("localhost");
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let config = certs.server.clone();
    let (closed, closed_seen) = mpsc::channel();
    let server = thread::spawn(move || {
        // The first connection: only the permitted request reaches it, and then it closes.
        {
            let mut tls = accept_tls(&listener, &config);
            let mut carry = Vec::new();
            let head = read_head_from(&mut tls, &mut carry);
            assert_eq!(request_head(&head).unwrap().target, "/v1/permitted");
            tls.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok")
                .unwrap();
            tls.conn.send_close_notify();
            tls.flush().unwrap();
        }
        closed.send(()).unwrap();
        // The second: a body that ends before its stated length.
        let mut tls = accept_tls(&listener, &config);
        let mut carry = Vec::new();
        read_head_from(&mut tls, &mut carry);
        tls.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 100\r\n\r\nshort")
            .unwrap();
        tls.conn.send_close_notify();
        tls.flush().unwrap();
    });

    let tape = TestTape::new("http1_gate");
    let peer = Peer {
        connect_addr: &addr,
        server_name: "localhost",
        trust: &certs.trust,
        connect_timeout: secs(5),
    };
    let connect = || {
        http1::Connection::connect(
            &tape.receipt(),
            &opening("http/orders"),
            &peer,
            "localhost",
            Some(secs(5)),
            tape.clock(),
        )
        .unwrap()
    };
    let request = |target: &str| http1::Request {
        method: "POST".to_owned(),
        target: target.to_owned(),
        headers: Vec::new(),
        body: b"{\"qty\":1}".to_vec(),
    };
    let mut connection = connect();
    let first = connection.stream().unwrap();

    // A request that states a field the transport states is refused before it is prepared.
    let mut hosted = request("/v1/x");
    hosted.headers.push(Header::plain("Host", "elsewhere"));
    assert!(matches!(
        connection.prepare(&hosted),
        Err(http1::Error::Request(_))
    ));

    // Refused at its reading: no byte leaves, and nothing is on the tape.
    let prepared = connection.prepare(&request("/v1/refused")).unwrap();
    match connection.send(refused(), prepared) {
        Err(NotEntered::Refused { withheld, .. }) => assert_eq!(withheld, "refused at its reading"),
        Ok(_) | Err(NotEntered::Unready { .. }) => panic!("the gate refused it"),
    }
    let prepared = connection.prepare(&request("/v1/permitted")).unwrap();
    whole(connection.send(permitted(), prepared));
    // While a response is awaited, the connection cannot carry another request: the transport
    // withholds the right.
    let prepared = connection.prepare(&request("/v1/early")).unwrap();
    match connection.send(permitted(), prepared) {
        Err(NotEntered::Unready { withheld, .. }) => {
            assert_eq!(withheld, "withheld by the transport")
        }
        Ok(_) | Err(NotEntered::Refused { .. }) => panic!("the transport withheld it"),
    }
    assert_eq!(connection.receive().unwrap().status, 200);

    // Kept between exchanges, the connection is probed when it is taken again: the origin closed
    // it, so its stream ends by the origin and no connection is given.
    let pool = http1::Pool::default();
    let key = http1::PoolKey {
        connect_addr: addr.clone(),
        server_name: "localhost".to_owned(),
        origin: "test-origin".to_owned(),
        channel: "http/orders".to_owned(),
    };
    pool.checkin(key.clone(), connection).unwrap();
    assert_eq!(pool.idle_count(&key), 1);
    closed_seen.recv().unwrap();
    thread::sleep(Duration::from_millis(50));
    assert!(pool.checkout(&key).unwrap().is_none());
    assert_eq!(pool.idle_count(&key), 0);

    // A body that ends before its stated length is a fault, at the extent observed.
    let mut connection = connect();
    let second = connection.stream().unwrap();
    let prepared = connection.prepare(&request("/v1/short")).unwrap();
    whole(connection.send(permitted(), prepared));
    assert!(matches!(connection.receive(), Err(http1::Error::Fault(_))));
    server.join().unwrap();

    let records = tape.close_and_read_all();
    let frames_first = frames(&records, first);
    let requests = units(
        &frames_first,
        Dir::Out,
        transport::http1::REQUEST_PART,
        transport::http1::REQUEST_END,
    );
    assert_eq!(requests.len(), 1);
    let head = request_head(&requests[0].0[..head_end(&requests[0].0).unwrap()]).unwrap();
    assert_eq!(head.target, "/v1/permitted");
    assert_eq!(
        head.headers,
        vec![
            ("Host".to_owned(), "localhost".to_owned()),
            ("Accept-Encoding".to_owned(), "gzip, deflate".to_owned()),
            ("Content-Length".to_owned(), "9".to_owned()),
        ]
    );
    assert_eq!(end_of(&records, first), Why::Origin);

    let frames_second = frames(&records, second);
    let faults = of_kind(
        &frames_second,
        Dir::In,
        transport::http1::PARTIAL_OR_MALFORMED,
    );
    assert_eq!(faults.len(), 1);
    let fault = PartialUnit::decode(&faults[0].bytes).unwrap();
    assert_eq!(fault.reason, "the connection closed within the body");
    assert_eq!(
        units(
            &frames_second,
            Dir::In,
            transport::http1::BODY_PART,
            transport::http1::BODY_END
        )
        .len(),
        0
    );
    assert_eq!(
        of_kind(&frames_second, Dir::In, transport::http1::BODY_PART)
            .iter()
            .flat_map(|frame| frame.bytes.clone())
            .collect::<Vec<u8>>(),
        b"short".to_vec()
    );
    assert_eq!(end_of(&records, second), Why::Failed(fault.reason));
}

#[test]
fn a_failed_peer_verification_is_on_the_tape() {
    let certs = test_certs("localhost");
    let wrong = test_certs("other.local").trust;
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let config = certs.server.clone();
    let server = thread::spawn(move || {
        let mut tls = accept_tls(&listener, &config);
        let mut byte = [0u8; 1];
        drop(tls.read(&mut byte));
    });
    let tape = TestTape::new("tls_refused");
    let peer = Peer {
        connect_addr: &addr,
        server_name: "localhost",
        trust: &wrong,
        connect_timeout: secs(5),
    };
    let made = http1::Connection::connect(
        &tape.receipt(),
        &opening("http/refused"),
        &peer,
        "localhost",
        Some(secs(5)),
        tape.clock(),
    );
    assert!(matches!(made, Err(http1::Error::Connect(_))));
    server.join().unwrap();
    let records = tape.close_and_read_all();
    let stream = records
        .iter()
        .find_map(|record| match &record.what {
            What::Opened(_) => Some(StreamId(record.seq)),
            What::Began(_)
            | What::Stopped { .. }
            | What::Received { .. }
            | What::Sent { .. }
            | What::Ended { .. }
            | What::Stated { .. } => None,
        })
        .unwrap();
    let frames = frames(&records, stream);
    let verifications = of_kind(&frames, Dir::In, transport::http1::PEER_VERIFICATION);
    let verification = PeerVerification::decode(&verifications[0].bytes).unwrap();
    assert_eq!(verification.server_name, "localhost");
    assert_eq!(verification.presented_chain_der[0], certs.leaf);
    assert!(matches!(verification.outcome, PeerOutcome::Failed(_)));
    assert!(matches!(end_of(&records, stream), Why::Failed(_)));
}

// --- WebSocket -----------------------------------------------------------------------------------

#[test]
fn the_accept_key_is_rfc_6455_s() {
    assert_eq!(
        ws::accept_key("dGhlIHNhbXBsZSBub25jZQ=="),
        "s3pPLMBiTxaQ9kYGzzhZRbK+xOo="
    );
}

/// The events other than parts: where the reads fell decides how many parts a message has, and
/// whether its last bytes come with its end, so a test holds the rest.
fn without_parts(events: &[ws::Event]) -> Vec<ws::Event> {
    events
        .iter()
        .filter(|event| **event != ws::Event::Part)
        .copied()
        .collect()
}

#[test]
fn a_websocket_message_is_on_the_tape_in_parts_and_its_end() {
    let certs = test_certs("localhost");
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let config = certs.server.clone();
    let big: Vec<u8> = (0..200_000u32)
        .map(|index| u8::try_from(index % 251).unwrap())
        .collect();
    let big_server = big.clone();
    let server = thread::spawn(move || {
        let mut tls = accept_tls(&listener, &config);
        let mut carry = Vec::new();
        let request = read_head_from(&mut tls, &mut carry);
        assert_eq!(
            field(&request, "authorization").unwrap(),
            "Bearer TOP_SECRET_JWT"
        );
        assert_eq!(field(&request, "sec-websocket-extensions"), None);
        tls.write_all(&upgrade_response(
            &request,
            "Set-Cookie: s=SECRET_COOKIE\r\n",
        ))
        .unwrap();
        let mut burst = Vec::new();
        burst.extend(server_frame(true, 0x1, b"hello"));
        burst.extend(server_frame(true, 0x2, &[0xde, 0xad]));
        burst.extend(server_frame(false, 0x1, b"part1-"));
        burst.extend(server_frame(true, 0x9, b"keepalive"));
        burst.extend(server_frame(false, 0x0, b"part2"));
        burst.extend(server_frame(true, 0xa, b"echo"));
        burst.extend(server_frame(true, 0x0, b"-part3"));
        tls.write_all(&burst).unwrap();
        tls.flush().unwrap();
        assert_eq!(read_client_frame(&mut tls), (0xa, b"keepalive".to_vec()));
        assert_eq!(read_client_frame(&mut tls), (0x1, b"ack".to_vec()));
        // A message larger than a part; a code point cut between two frames; then bytes that
        // are not UTF-8.
        tls.write_all(&server_frame(true, 0x2, &big_server))
            .unwrap();
        tls.write_all(&server_frame(false, 0x1, b"caf\xc3"))
            .unwrap();
        tls.write_all(&server_frame(true, 0x0, b"\xa9")).unwrap();
        tls.write_all(&server_frame(true, 0x1, &[0xff, 0xfe]))
            .unwrap();
        tls.flush().unwrap();
        assert_eq!(
            read_client_frame(&mut tls),
            (0x8, 1007u16.to_be_bytes().to_vec())
        );
    });

    let tape = TestTape::new("ws_messages");
    let peer = Peer {
        connect_addr: &addr,
        server_name: "localhost",
        trust: &certs.trust,
        connect_timeout: secs(5),
    };
    let headers = [Header::secret(
        "Authorization",
        RedactedCredential::secret("Bearer", "cb-v1", true, "Bearer TOP_SECRET_JWT"),
    )];
    let mut connection = ws::Connection::connect(
        &tape.receipt(),
        &opening("ws/test"),
        &peer,
        &ws::Upgrade {
            host: "localhost",
            target: "/ws",
            headers: &headers,
            subprotocols: &[],
        },
        tape.clock(),
    )
    .unwrap();
    let stream = connection.stream().unwrap();
    let mut events = Vec::new();
    while events
        .iter()
        .filter(|event| matches!(event, ws::Event::Message(_)))
        .count()
        < 3
    {
        events.push(connection.recv().unwrap());
    }
    use ws::Event::{Message, Part, Ping, Pong};
    use ws::Opcode::{Binary, Text};
    assert_eq!(
        without_parts(&events),
        vec![Message(Text), Message(Binary), Ping, Pong, Message(Text)]
    );
    // A message in several frames is not whole at its first: that read brought a part.
    assert!(events.contains(&Part));

    // The wake handle wakes the thread waiting on its idle stream.
    let (poll, wake) = WakeablePoll::new().unwrap();
    let waker = thread::spawn(move || {
        thread::sleep(Duration::from_millis(15));
        wake.wake().unwrap();
    });
    let started = Instant::now();
    assert!(connection.wait(&poll, Some(secs(5))).unwrap().woken);
    assert!(started.elapsed() < secs(1));
    waker.join().unwrap();

    let prepared = connection.prepare(ws::Message::text("ack")).unwrap();
    let readings = whole(connection.send(permitted(), prepared));
    let mut after = Vec::new();
    let failure = loop {
        match connection.recv() {
            Ok(event) => after.push(event),
            Err(error) => break error,
        }
    };
    assert_eq!(without_parts(&after), vec![Message(Binary), Message(Text)]);
    assert!(after.contains(&Part));
    assert!(matches!(failure, ws::Error::Fault(_)));
    server.join().unwrap();

    let records = tape.close_and_read_all();
    absent(&records, b"TOP_SECRET_JWT");
    absent(&records, b"SECRET_COOKIE");
    let frames = frames(&records, stream);
    use transport::ws::*;
    let upgrade = of_kind(&frames, Dir::Out, UPGRADE_REQUEST);
    assert_eq!(
        field(&upgrade[0].bytes, "authorization").unwrap(),
        "<redacted scheme=Bearer version=cb-v1 reusable=true wire_len=21>"
    );
    let heads = units(
        &frames,
        Dir::In,
        UPGRADE_RESPONSE_PART,
        UPGRADE_RESPONSE_END,
    );
    let head = response_head(&heads[0].0).unwrap();
    assert_eq!(head.status, 101);
    assert!(head.headers.contains(&(
        "Set-Cookie".to_owned(),
        "<redacted-response-credential wire_len=15>".to_owned()
    )));

    let received = units(&frames, Dir::In, MESSAGE_PART, MESSAGE_END);
    let messages: Vec<(Vec<u8>, Vec<u8>)> = received
        .iter()
        .map(|(payload, end)| (payload.clone(), end.bytes.clone()))
        .collect();
    assert_eq!(
        messages,
        vec![
            (b"hello".to_vec(), vec![OPCODE_TEXT]),
            (vec![0xde, 0xad], vec![OPCODE_BINARY]),
            (b"part1-part2-part3".to_vec(), vec![OPCODE_TEXT]),
            (big.clone(), vec![OPCODE_BINARY]),
            ("café".as_bytes().to_vec(), vec![OPCODE_TEXT]),
        ]
    );
    assert!(of_kind(&frames, Dir::In, MESSAGE_PART)
        .iter()
        .all(|part| part.bytes.len() <= PART_BYTES));
    assert_eq!(of_kind(&frames, Dir::In, PING)[0].bytes, b"keepalive");
    assert_eq!(of_kind(&frames, Dir::Out, PONG)[0].bytes, b"keepalive");
    assert_eq!(of_kind(&frames, Dir::In, PONG)[0].bytes, b"echo");

    let sent = units(&frames, Dir::Out, MESSAGE_PART, MESSAGE_END);
    assert_eq!(sent.len(), 1);
    assert_eq!(
        (sent[0].0.as_slice(), sent[0].1.bytes.as_slice()),
        (b"ack".as_slice(), [OPCODE_TEXT].as_slice())
    );
    stamped(&sent[0], &frames, MESSAGE_PART, readings);

    let backlogs = of_kind(&frames, Dir::In, BACKLOG);
    assert!(
        !backlogs.is_empty(),
        "the burst was read with bytes waiting"
    );
    for backlog in &backlogs {
        BacklogInterval::decode(&backlog.bytes).unwrap();
    }

    let faults = of_kind(&frames, Dir::In, PARTIAL_OR_MALFORMED);
    let fault = PartialUnit::decode(&faults[0].bytes).unwrap();
    assert_eq!(
        fault.reason,
        "a text message is not UTF-8 (RFC 6455 section 8.1)"
    );
    assert_eq!(fault.observed, vec![0xff, 0xfe]);
    assert_eq!(
        of_kind(&frames, Dir::Out, CLOSE)[0].bytes,
        1007u16.to_be_bytes().to_vec()
    );
    assert_eq!(end_of(&records, stream), Why::Failed(fault.reason));
}

#[test]
fn a_websocket_upgrade_is_held_to_rfc_6455() {
    let certs = test_certs("localhost");
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let config = certs.server.clone();
    let server = thread::spawn(move || {
        for fields in [
            "Sec-WebSocket-Extensions: permessage-deflate\r\n",
            "Sec-WebSocket-Protocol: kalshi.predictions.sbe.v1\r\n",
            "Sec-WebSocket-Protocol: bogus.v99\r\n",
        ] {
            let mut tls = accept_tls(&listener, &config);
            let mut carry = Vec::new();
            let request = read_head_from(&mut tls, &mut carry);
            tls.write_all(&upgrade_response(&request, fields)).unwrap();
            tls.flush().unwrap();
        }
    });
    let tape = TestTape::new("ws_upgrade");
    let peer = Peer {
        connect_addr: &addr,
        server_name: "localhost",
        trust: &certs.trust,
        connect_timeout: secs(5),
    };
    let connect = |subprotocols: &[&str]| {
        ws::Connection::connect(
            &tape.receipt(),
            &opening("ws/upgrade"),
            &peer,
            &ws::Upgrade {
                host: "localhost",
                target: "/trade-api/ws/v2",
                headers: &[],
                subprotocols,
            },
            tape.clock(),
        )
    };
    match connect(&[]) {
        Err(ws::Error::Upgrade(reason)) => assert_eq!(
            reason,
            "the origin chose an extension none was offered: \"permessage-deflate\""
        ),
        Ok(_) | Err(_) => panic!("an extension that was not offered fails the upgrade"),
    }
    let connection = connect(&["kalshi.predictions.sbe.v1"]).unwrap();
    assert_eq!(connection.protocol(), Some("kalshi.predictions.sbe.v1"));
    connection.end().unwrap();
    match connect(&["kalshi.predictions.sbe.v1"]) {
        Err(ws::Error::Upgrade(reason)) => assert_eq!(
            reason,
            "the origin chose the subprotocol \"bogus.v99\", which was not offered"
        ),
        Ok(_) | Err(_) => panic!("a subprotocol that was not offered fails the upgrade"),
    }
    server.join().unwrap();
    let records = tape.close_and_read_all();
    let ends: Vec<Why> = records
        .iter()
        .filter_map(|record| match &record.what {
            What::Ended { why, .. } => Some(why.clone()),
            What::Began(_)
            | What::Stopped { .. }
            | What::Opened(_)
            | What::Received { .. }
            | What::Sent { .. }
            | What::Stated { .. } => None,
        })
        .collect();
    assert_eq!(
        ends,
        vec![
            Why::Failed(
                "the origin chose an extension none was offered: \"permessage-deflate\"".to_owned()
            ),
            Why::Desk,
            Why::Failed(
                "the origin chose the subprotocol \"bogus.v99\", which was not offered".to_owned()
            ),
        ]
    );
}

#[test]
fn a_close_handshake_ends_the_stream_by_the_origin() {
    let certs = test_certs("localhost");
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let config = certs.server.clone();
    let server = thread::spawn(move || {
        let mut tls = accept_tls(&listener, &config);
        let mut carry = Vec::new();
        let request = read_head_from(&mut tls, &mut carry);
        tls.write_all(&upgrade_response(&request, "")).unwrap();
        let mut close = 1000u16.to_be_bytes().to_vec();
        close.extend_from_slice(b"bye");
        tls.write_all(&server_frame(true, 0x8, &close)).unwrap();
        tls.flush().unwrap();
        assert_eq!(
            read_client_frame(&mut tls),
            (0x8, 1000u16.to_be_bytes().to_vec())
        );
        tls.conn.send_close_notify();
        tls.flush().unwrap();
    });
    let tape = TestTape::new("ws_close");
    let peer = Peer {
        connect_addr: &addr,
        server_name: "localhost",
        trust: &certs.trust,
        connect_timeout: secs(5),
    };
    let mut connection = ws::Connection::connect(
        &tape.receipt(),
        &opening("ws/close"),
        &peer,
        &ws::Upgrade {
            host: "localhost",
            target: "/",
            headers: &[],
            subprotocols: &[],
        },
        tape.clock(),
    )
    .unwrap();
    let stream = connection.stream().unwrap();
    assert_eq!(connection.recv().unwrap(), ws::Event::Close);
    let prepared = connection.prepare(ws::Message::text("late")).unwrap();
    assert!(matches!(
        connection.send(permitted(), prepared),
        Err(NotEntered::Unready { .. })
    ));
    assert!(matches!(connection.recv(), Err(ws::Error::Closed)));
    server.join().unwrap();
    let records = tape.close_and_read_all();
    let frames = frames(&records, stream);
    let mut close = 1000u16.to_be_bytes().to_vec();
    close.extend_from_slice(b"bye");
    assert_eq!(
        of_kind(&frames, Dir::In, transport::ws::CLOSE)[0].bytes,
        close
    );
    assert_eq!(
        of_kind(&frames, Dir::Out, transport::ws::CLOSE)[0].bytes,
        1000u16.to_be_bytes().to_vec()
    );
    assert_eq!(end_of(&records, stream), Why::Origin);
}

// --- the TWS API socket --------------------------------------------------------------------------

fn tws_unit(payload: &[u8]) -> Vec<u8> {
    let mut unit = u32::try_from(payload.len()).unwrap().to_be_bytes().to_vec();
    unit.extend_from_slice(payload);
    unit
}

fn read_tws_unit(sock: &mut TcpStream) -> Vec<u8> {
    let mut length = [0u8; 4];
    sock.read_exact(&mut length).unwrap();
    let mut unit = vec![0u8; usize::try_from(u32::from_be_bytes(length)).unwrap()];
    sock.read_exact(&mut unit).unwrap();
    unit
}

#[test]
fn a_tws_session_opens_and_its_units_are_on_the_tape_in_parts() {
    const REPLY: &[u8] = b"187\x0020261206 22:03:11 EST\x00";
    const START_API: &[u8] = b"71\x002\x0097\x00\x00";
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let big: Vec<u8> = (0..100_000u32)
        .map(|index| u8::try_from(index % 97).unwrap())
        .collect();
    let big_server = big.clone();
    let server = thread::spawn(move || {
        let (mut sock, _) = listener.accept().unwrap();
        let mut opening = [0u8; 8];
        sock.read_exact(&mut opening).unwrap();
        assert_eq!(&opening[..4], b"API\0");
        let mut versions = vec![
            0u8;
            usize::try_from(u32::from_be_bytes([
                opening[4], opening[5], opening[6], opening[7]
            ]))
            .unwrap()
        ];
        sock.read_exact(&mut versions).unwrap();
        assert_eq!(versions, b"v100..187 +PACEAPI");
        sock.write_all(&tws_unit(REPLY)).unwrap();
        assert_eq!(read_tws_unit(&mut sock), START_API);
        sock.write_all(&tws_unit(b"15\x001\x00DUR416015\x00"))
            .unwrap();
        sock.write_all(&tws_unit(&big_server)).unwrap();
        assert_eq!(read_tws_unit(&mut sock), b"49\x001\x00");
        // Half of a unit's length, and the session closes.
        sock.write_all(&[0, 0]).unwrap();
    });
    let tape = TestTape::new("tws");
    let mut session = tws::Connection::connect(
        &tape.receipt(),
        &opening("ibkr/tws-api"),
        &addr,
        secs(5),
        tws::Start {
            versions: "v100..187 +PACEAPI",
            start_api: |reply: &[u8]| {
                if reply == REPLY {
                    Ok(START_API.to_vec())
                } else {
                    Err(format!("a reply that is not the server's: {reply:?}"))
                }
            },
        },
        tape.clock(),
    )
    .unwrap();
    let stream = session.stream().unwrap();
    let mut whole_units = 0;
    while whole_units < 2 {
        if session.recv().unwrap() == tws::Event::Unit {
            whole_units += 1;
        }
    }
    let prepared = session.prepare(b"49\x001\x00".to_vec()).unwrap();
    let readings = whole(session.send(permitted(), prepared));
    assert!(matches!(session.recv(), Err(tws::Error::Fault(_))));
    server.join().unwrap();

    let records = tape.close_and_read_all();
    let frames = frames(&records, stream);
    use transport::tws::*;
    let mut opening_bytes = b"API\0".to_vec();
    opening_bytes.extend_from_slice(&18u32.to_be_bytes());
    opening_bytes.extend_from_slice(b"v100..187 +PACEAPI");
    assert_eq!(
        of_kind(&frames, Dir::Out, CLIENT_OPENING)[0].bytes,
        opening_bytes
    );
    assert_eq!(of_kind(&frames, Dir::Out, SESSION_UNIT)[0].bytes, START_API);
    let received: Vec<Vec<u8>> = units(&frames, Dir::In, UNIT_PART, UNIT_END)
        .into_iter()
        .map(|(unit, _)| unit)
        .collect();
    assert_eq!(
        received,
        vec![REPLY.to_vec(), b"15\x001\x00DUR416015\x00".to_vec(), big]
    );
    assert!(of_kind(&frames, Dir::In, UNIT_PART)
        .iter()
        .all(|part| part.bytes.len() <= PART_BYTES));
    let sent = units(&frames, Dir::Out, UNIT_PART, UNIT_END);
    assert_eq!(sent.len(), 1);
    stamped(&sent[0], &frames, UNIT_PART, readings);
    let fault =
        PartialUnit::decode(&of_kind(&frames, Dir::In, PARTIAL_OR_MALFORMED)[0].bytes).unwrap();
    assert_eq!(fault.reason, "the session closed within a unit's length");
    assert_eq!(fault.observed, vec![0, 0]);
    assert_eq!(end_of(&records, stream), Why::Failed(fault.reason));
}

// --- FTP -----------------------------------------------------------------------------------------

#[test]
fn an_ftp_transfer_is_on_the_tape_with_its_command() {
    let control = TcpListener::bind("127.0.0.1:0").unwrap();
    let control_addr = control.local_addr().unwrap().to_string();
    let first_data = TcpListener::bind("127.0.0.1:0").unwrap();
    let first_port = first_data.local_addr().unwrap().port();
    let second_data = TcpListener::bind("127.0.0.1:0").unwrap();
    let second_port = second_data.local_addr().unwrap().port();
    let (written, written_seen) = mpsc::channel();
    let server = thread::spawn(move || {
        let (sock, _) = control.accept().unwrap();
        let mut lines = BufReader::new(sock.try_clone().unwrap());
        let mut sock = sock;
        let mut sent_bytes = Vec::new();
        let mut say = |sock: &mut TcpStream, text: &[u8]| {
            sock.write_all(text).unwrap();
            sent_bytes.extend_from_slice(text);
        };
        let mut line = || {
            let mut text = String::new();
            lines.read_line(&mut text).unwrap();
            text
        };
        say(
            &mut sock,
            b"220-Welcome to the test server\r\n220 Ready.\r\n",
        );
        assert_eq!(line(), "USER tester\r\n");
        say(&mut sock, b"331 Password required.\r\n");
        assert_eq!(line(), "PASS SUPER_SECRET_FTP_PASS\r\n");
        say(&mut sock, b"230 Logged in.\r\n");
        assert_eq!(line(), "TYPE I\r\n");
        say(&mut sock, b"200 Binary.\r\n");
        assert_eq!(line(), "EPSV\r\n");
        say(
            &mut sock,
            format!("229 Entering Extended Passive Mode (|||{first_port}|)\r\n").as_bytes(),
        );
        let (mut data, _) = first_data.accept().unwrap();
        assert_eq!(line(), "RETR /fprf/csv/test.csv\r\n");
        say(&mut sock, b"150 Opening BINARY data connection.\r\n");
        data.write_all(b"Exch,PFCode\nCME,ECNFP\n").unwrap();
        drop(data);
        say(&mut sock, b"226 Transfer complete.\r\n");
        assert_eq!(line(), "EPSV\r\n");
        say(
            &mut sock,
            format!("229 Entering Extended Passive Mode (|||{second_port}|)\r\n").as_bytes(),
        );
        let (data, _) = second_data.accept().unwrap();
        assert_eq!(line(), "NLST /fprf/missing\r\n");
        say(&mut sock, b"550 No such directory.\r\n");
        drop(data);
        assert_eq!(line(), "QUIT\r\n");
        say(&mut sock, b"221 Goodbye.\r\n");
        written.send(sent_bytes).unwrap();
    });
    let tape = TestTape::new("ftp");
    let mut session = ftp::Session::connect(
        &tape.receipt(),
        &opening("cmegroup/fprf-ftp"),
        &control_addr,
        &ftp::Login {
            user: "tester".to_owned(),
            password: ftp::Password::Secret(RedactedCredential::secret(
                "FTP-PASS",
                "v1",
                true,
                "SUPER_SECRET_FTP_PASS",
            )),
        },
        ftp::Timeouts {
            connect: secs(5),
            io: Some(secs(5)),
        },
        tape.clock(),
    )
    .unwrap();
    let stream = session.stream().unwrap();
    let prepared = session.prepare("RETR /fprf/csv/test.csv").unwrap();
    let readings = whole(session.send(permitted(), prepared));
    assert_eq!(
        session.receive().unwrap(),
        TransferEnd::Completed {
            total_bytes: 22,
            reply_code: 226
        }
    );
    let prepared = session.prepare("NLST /fprf/missing").unwrap();
    whole(session.send(permitted(), prepared));
    assert_eq!(
        session.receive().unwrap(),
        TransferEnd::NotCompleted {
            total_bytes: 0,
            reply_code: 550
        }
    );
    session.quit().unwrap();
    let control_bytes = written_seen.recv().unwrap();
    server.join().unwrap();

    let records = tape.close_and_read_all();
    absent(&records, b"SUPER_SECRET_FTP_PASS");
    let frames = frames(&records, stream);
    use transport::ftp::*;
    let own: Vec<Vec<u8>> = of_kind(&frames, Dir::Out, CONTROL_SENT)
        .into_iter()
        .map(|frame| frame.bytes)
        .collect();
    assert_eq!(
        own,
        vec![
            b"USER tester\r\n".to_vec(),
            b"PASS <redacted scheme=FTP-PASS version=v1 reusable=true wire_len=21>\r\n".to_vec(),
            b"TYPE I\r\n".to_vec(),
            b"EPSV\r\n".to_vec(),
            b"EPSV\r\n".to_vec(),
            b"QUIT\r\n".to_vec(),
        ]
    );
    // Every byte of the control connection is on the tape, as it arrived.
    let received: Vec<u8> = of_kind(&frames, Dir::In, CONTROL_RECEIVED_PART)
        .into_iter()
        .flat_map(|frame| frame.bytes)
        .collect();
    assert_eq!(received, control_bytes);
    let commands = units(
        &frames,
        Dir::Out,
        TRANSFER_COMMAND_PART,
        TRANSFER_COMMAND_END,
    );
    let lines: Vec<&[u8]> = commands.iter().map(|(line, _)| line.as_slice()).collect();
    assert_eq!(
        lines,
        vec![
            b"RETR /fprf/csv/test.csv\r\n".as_slice(),
            b"NLST /fprf/missing\r\n"
        ]
    );
    stamped(&commands[0], &frames, TRANSFER_COMMAND_PART, readings);
    assert_eq!(of_kind(&frames, Dir::In, DATA_ADDRESSES).len(), 2);
    let transfers: Vec<(Vec<u8>, TransferEnd)> = units(&frames, Dir::In, DATA_PART, DATA_END)
        .into_iter()
        .map(|(data, end)| (data, TransferEnd::decode(&end.bytes).unwrap()))
        .collect();
    assert_eq!(
        transfers,
        vec![
            (
                b"Exch,PFCode\nCME,ECNFP\n".to_vec(),
                TransferEnd::Completed {
                    total_bytes: 22,
                    reply_code: 226
                }
            ),
            (
                Vec::new(),
                TransferEnd::NotCompleted {
                    total_bytes: 0,
                    reply_code: 550
                }
            ),
        ]
    );
    assert_eq!(end_of(&records, stream), Why::Desk);
}

// --- NTP -----------------------------------------------------------------------------------------

#[test]
fn an_ntp_datagram_is_on_the_tape_whole() {
    let server_sock = UdpSocket::bind("127.0.0.1:0").unwrap();
    let server_addr = server_sock.local_addr().unwrap().to_string();
    let mut reply = [0u8; 48];
    reply[0] = 0x24;
    reply[1] = 1;
    let server = thread::spawn(move || {
        let mut request = [0u8; 64];
        let (count, peer) = server_sock.recv_from(&mut request).unwrap();
        assert_eq!((count, request[0]), (48, 0x23));
        server_sock.send_to(&reply, peer).unwrap();
    });
    let tape = TestTape::new("ntp");
    let mut exchange = ntp::Exchange::open(
        &tape.receipt(),
        &opening("ntp/v4"),
        &server_addr,
        secs(5),
        tape.clock(),
    )
    .unwrap();
    let stream = exchange.stream().unwrap();
    let mut datagram = [0u8; 48];
    datagram[0] = 0x23;
    assert!(matches!(
        exchange.send(refused(), &datagram),
        Err(NotEntered::Refused { .. })
    ));
    let readings = whole(exchange.send(permitted(), &datagram));
    exchange.receive().unwrap();
    exchange.end().unwrap();
    server.join().unwrap();

    let records = tape.close_and_read_all();
    let frames = frames(&records, stream);
    use transport::ntp::*;
    let sent = units(&frames, Dir::Out, CLIENT_DATAGRAM, CLIENT_DATAGRAM_END);
    assert_eq!(sent.len(), 1);
    assert_eq!(sent[0].0, datagram.to_vec());
    stamped(&sent[0], &frames, CLIENT_DATAGRAM, readings);
    assert_eq!(
        of_kind(&frames, Dir::In, SERVER_DATAGRAM)[0].bytes,
        reply.to_vec()
    );
    assert_eq!(end_of(&records, stream), Why::Desk);
}
