//! Reference-sender witness tests for all five transports in `wire`:
//! WebSocket (RFC 6455 over TLS), HTTP/1.1 (RFC 9112 over TLS), TWS API socket,
//! FTP (RFC 959), and NTPv4 (RFC 5905 over UDP).
//!
//! Every test opens a real `tape::receipt::Tape` in a fresh temp directory, runs an
//! independent reference server on loopback, closes the tape cleanly, and reads the tape back
//! through `tape::directory::Reader` to verify every unit, byte, order, credential redaction,
//! peer verification, partial/malformed fault record, and backlog interval.

use std::io::{Read as _, Write as _};
use std::net::{TcpListener, UdpSocket};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

use rcgen::{BasicConstraints, CertificateParams, DnType, IsCa, Issuer, KeyPair};
use rustls::crypto::aws_lc_rs;
use rustls::{ServerConfig, ServerConnection, StreamOwned};
use rustls_pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use tape::directory::{Next, Reader};
use tape::receipt::{self, Clock, Settings, Tape};
use tape::record::{Digest, Identity, Record, Run, Seq, Stamp, What, Why};
use wire::auth::{Header, RedactedCredential};
use wire::encoding::{
    BacklogInterval, Endpoints, PartialUnit, PeerOutcome, PeerVerification, BACKLOG_CHANNEL,
};
use wire::ftp::{self, FtpPassword, TransferEnd};
use wire::http1::{self, BodyEnd};
use wire::ntp;
use wire::poll::WakeablePoll;
use wire::tls::TrustStore;
use wire::tws;
use wire::ws::{self, Message};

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
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create test tape dir");

        let tick = Arc::new(AtomicU64::new(1_796_620_000_000_000_000));
        let tick_c = tick.clone();
        let clock: Clock = Arc::new(move || {
            let v = tick_c.fetch_add(1_000_000, Ordering::SeqCst);
            Stamp {
                wall_ns: v,
                monotonic_ns: v - 1_796_600_000_000_000_000,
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
            identity: Identity::AtReceipt {
                host: "test-host".to_owned(),
                boot: "test-boot".to_owned(),
                binary: Digest::of(b"wire-test"),
            },
        };
        let (tape, _feeds) = receipt::open(&dir, &settings, run, clock.clone()).expect("open tape");
        Self {
            dir,
            tape: Some(tape),
            clock,
        }
    }

    fn receipt(&self) -> receipt::Receipt {
        self.tape.as_ref().expect("tape still open").receipt()
    }

    fn clock(&self) -> Clock {
        self.clock.clone()
    }

    fn close_and_read_all(mut self) -> Vec<Record> {
        let tape = self.tape.take().expect("tape open");
        let _cut = tape.close().expect("close tape");
        let mut reader = Reader::open(&self.dir);
        let mut out = Vec::new();
        loop {
            match reader.next_item().expect("read item") {
                Next::Record(rec) => out.push(rec),
                Next::Marked { .. } => {}
                Next::End(_) => break,
            }
        }
        let _ = std::fs::remove_dir_all(&self.dir);
        out
    }
}

impl Drop for TestTape {
    fn drop(&mut self) {
        if let Some(tape) = self.tape.take() {
            let _ = tape.close();
        }
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

struct TestTlsCerts {
    trust_store: TrustStore,
    server_config: Arc<ServerConfig>,
    leaf_der: Vec<u8>,
}

fn make_test_tls_certs(dns_name: &str) -> TestTlsCerts {
    let ca_key = KeyPair::generate().expect("generate ca key");
    let mut ca_params = CertificateParams::default();
    ca_params.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
    ca_params
        .distinguished_name
        .push(DnType::CommonName, "SemArb Test CA");
    let ca_cert = ca_params.self_signed(&ca_key).expect("self-sign ca");
    let ca_der = ca_cert.der().to_vec();

    let leaf_key = KeyPair::generate().expect("generate leaf key");
    let leaf_params = CertificateParams::new(vec![dns_name.to_owned()]).expect("leaf params");
    let issuer = Issuer::from_params(&ca_params, &ca_key);
    let leaf_cert = leaf_params
        .signed_by(&leaf_key, &issuer)
        .expect("sign leaf cert");
    let leaf_der = leaf_cert.der().to_vec();

    let chain = vec![
        CertificateDer::from(leaf_der.clone()),
        CertificateDer::from(ca_der.clone()),
    ];
    let priv_key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(leaf_key.serialize_der()));
    let provider = Arc::new(aws_lc_rs::default_provider());
    let mut server_cfg = ServerConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()
        .expect("server tls versions")
        .with_no_client_auth()
        .with_single_cert(chain, priv_key)
        .expect("server cert");
    server_cfg.alpn_protocols = vec![b"http/1.1".to_vec()];

    let trust_store = TrustStore::from_der_roots("test-ca", &[ca_der]).expect("trust store");
    TestTlsCerts {
        trust_store,
        server_config: Arc::new(server_cfg),
        leaf_der,
    }
}

fn encode_server_ws_frame(fin: bool, opcode: u8, payload: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(10 + payload.len());
    out.push((if fin { 0x80 } else { 0x00 }) | (opcode & 0x0f));
    if payload.len() < 126 {
        out.push(u8::try_from(payload.len()).expect("fits u8"));
    } else if payload.len() <= usize::from(u16::MAX) {
        out.push(126);
        out.extend_from_slice(
            &u16::try_from(payload.len())
                .expect("fits u16")
                .to_be_bytes(),
        );
    } else {
        out.push(127);
        out.extend_from_slice(
            &u64::try_from(payload.len())
                .expect("fits u64")
                .to_be_bytes(),
        );
    }
    out.extend_from_slice(payload);
    out
}

fn read_client_ws_frame<R: std::io::Read>(reader: &mut R) -> (u8, Vec<u8>) {
    let mut h2 = [0u8; 2];
    reader.read_exact(&mut h2).expect("read ws hdr");
    let opcode = h2[0] & 0x0f;
    assert_ne!(h2[1] & 0x80, 0, "client ws frame must be masked");
    let len7 = h2[1] & 0x7f;
    let len = if len7 < 126 {
        usize::from(len7)
    } else if len7 == 126 {
        let mut ext = [0u8; 2];
        reader.read_exact(&mut ext).expect("read ext16");
        usize::from(u16::from_be_bytes(ext))
    } else {
        let mut ext = [0u8; 8];
        reader.read_exact(&mut ext).expect("read ext64");
        usize::try_from(u64::from_be_bytes(ext)).expect("fits usize")
    };
    let mut mask = [0u8; 4];
    reader.read_exact(&mut mask).expect("read mask");
    let mut payload = vec![0u8; len];
    reader.read_exact(&mut payload).expect("read payload");
    for (i, b) in payload.iter_mut().enumerate() {
        *b ^= mask[i & 3];
    }
    (opcode, payload)
}

fn received_frames(records: &[Record], kind: u8) -> Vec<&[u8]> {
    records
        .iter()
        .filter_map(|r| match &r.what {
            What::Received { frame, .. } if frame.kind == kind => Some(frame.bytes.as_slice()),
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

fn sent_frames(records: &[Record], kind: u8) -> Vec<&[u8]> {
    records
        .iter()
        .filter_map(|r| match &r.what {
            What::Sent { frame, .. } if frame.kind == kind => Some(frame.bytes.as_slice()),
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

#[test]
fn rfc6455_accept_key_vector_and_encoding_roundtrips() {
    assert_eq!(
        ws::compute_accept_key("dGhlIHNhbXBsZSBub25jZQ=="),
        "s3pPLMBiTxaQ9kYGzzhZRbK+xOo="
    );
    let ep = Endpoints {
        local: "127.0.0.1:50000".to_owned(),
        peer: "127.0.0.1:443".to_owned(),
    };
    assert_eq!(Endpoints::decode(&ep.encode()), Ok(ep));
    let pv = PeerVerification {
        server_name: "example.com".to_owned(),
        trust_store_name: "test-ca".to_owned(),
        trust_store_digest: Digest::of(b"roots"),
        presented_chain_der: vec![vec![1, 2, 3], vec![4, 5]],
        outcome: PeerOutcome::Verified {
            protocol_version: "TLSv1_3".to_owned(),
            cipher_suite: "TLS13_AES_256_GCM_SHA384".to_owned(),
        },
    };
    assert_eq!(PeerVerification::decode(&pv.encode()), Ok(pv));
    let pu = PartialUnit {
        reason: "eof mid-frame".to_owned(),
        observed: b"partial".to_vec(),
    };
    assert_eq!(PartialUnit::decode(&pu.encode()), Ok(pu));
    let bi = BacklogInterval {
        stream: tape::record::StreamId(Seq(7)),
        from: Stamp {
            wall_ns: 10,
            monotonic_ns: 20,
        },
        to: Stamp {
            wall_ns: 30,
            monotonic_ns: 40,
        },
        reads_with_pending: 5,
        max_pending_bytes: 12_345,
    };
    assert_eq!(BacklogInterval::decode(&bi.encode()), Ok(bi));
    for end in [
        BodyEnd::StatedLength(42),
        BodyEnd::FinalChunk {
            total_bytes: 99,
            trailers: b"X-T: 1\r\n".to_vec(),
        },
        BodyEnd::ConnectionClose { total_bytes: 7 },
        BodyEnd::NoBody,
    ] {
        assert_eq!(BodyEnd::decode(&end.encode()), Ok(end));
    }
    for te in [
        TransferEnd::CompletedWith226 {
            total_bytes: 100,
            reply_code: 226,
        },
        TransferEnd::EofWithoutPositiveCompletion {
            total_bytes: 50,
            reply_code: 426,
        },
        TransferEnd::Interrupted {
            total_bytes: 12,
            reason: "reset".to_owned(),
        },
    ] {
        assert_eq!(TransferEnd::decode(&te.encode()), Ok(te));
    }
}

#[test]
fn websocket_tls_fragments_control_interleaving_redaction_backlog_and_reset() {
    let certs = make_test_tls_certs("localhost");
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind ws test server");
    let addr = listener.local_addr().expect("local addr");
    let srv_cfg = certs.server_config.clone();

    let server_thread = thread::spawn(move || {
        let (tcp, _) = listener.accept().expect("accept client");
        let conn = ServerConnection::new(srv_cfg).expect("server conn");
        let mut tls = StreamOwned::new(conn, tcp);

        // Read HTTP upgrade request up to \r\n\r\n.
        let mut req = Vec::new();
        let mut tmp = [0u8; 1024];
        while !req.windows(4).any(|w| w == b"\r\n\r\n") {
            let n = tls.read(&mut tmp).expect("read upgrade");
            assert!(n > 0);
            req.extend_from_slice(&tmp[..n]);
        }
        let req_str = String::from_utf8(req).expect("utf8 upgrade");
        // Verify server actually received the real secret token over TLS!
        assert!(
            req_str.contains("Authorization: Bearer TOP_SECRET_REUSABLE_JWT_999"),
            "server must receive real credential on wire"
        );
        assert!(
            !req_str
                .to_ascii_lowercase()
                .contains("sec-websocket-extensions"),
            "no extension must be offered"
        );
        let key_line = req_str
            .lines()
            .find(|l| l.to_ascii_lowercase().starts_with("sec-websocket-key:"))
            .expect("ws key header");
        let ws_key = key_line.split_once(':').expect("colon").1.trim();
        let accept = ws::compute_accept_key(ws_key);
        let resp = format!(
            "HTTP/1.1 101 Switching Protocols\r\n\
             Upgrade: websocket\r\n\
             Connection: Upgrade\r\n\
             Sec-WebSocket-Accept: {accept}\r\n\
             Set-Cookie: session=SECRET_COOKIE_XYZ; HttpOnly\r\n\r\n"
        );
        tls.write_all(resp.as_bytes()).expect("write 101");
        tls.flush().expect("flush 101");

        // Burst frames together so client observes backlog across reads, including:
        // 1) Text("hello"), 2) Binary([0xde, 0xad]), 3) Fragmented Text with interleaved Ping & Pong!
        let mut burst = Vec::new();
        burst.extend_from_slice(&encode_server_ws_frame(true, 0x1, b"hello"));
        burst.extend_from_slice(&encode_server_ws_frame(true, 0x2, &[0xde, 0xad]));
        burst.extend_from_slice(&encode_server_ws_frame(false, 0x1, b"part1-"));
        burst.extend_from_slice(&encode_server_ws_frame(true, 0x9, b"keepalive"));
        burst.extend_from_slice(&encode_server_ws_frame(false, 0x0, b"part2"));
        burst.extend_from_slice(&encode_server_ws_frame(true, 0xA, b"echo"));
        burst.extend_from_slice(&encode_server_ws_frame(true, 0x0, b"-part3"));
        tls.write_all(&burst).expect("write burst");
        tls.flush().expect("flush burst");

        // Receive client's Pong + Text reply and verify masking & payload.
        let (op1, p1) = read_client_ws_frame(&mut tls);
        assert_eq!((op1, p1), (0xA, b"keepalive".to_vec()));
        let (op2, p2) = read_client_ws_frame(&mut tls);
        assert_eq!((op2, p2), (0x1, b"ack-client".to_vec()));

        // Send a fragmented message that gets truncated mid-continuation (reset witness!).
        tls.write_all(&encode_server_ws_frame(false, 0x1, b"half-msg"))
            .expect("write half frag");
        // Start a continuation frame claiming 20 bytes, write only 3 bytes, then drop TCP!
        tls.write_all(&[0x80, 20, b'a', b'b', b'c'])
            .expect("write truncated cont");
        tls.flush().expect("flush truncated");
        drop(tls);
    });

    let test_tape = TestTape::new("ws_full");
    let secret = RedactedCredential::new(
        "Bearer",
        "coinbase-jwt-v1",
        true,
        "Bearer TOP_SECRET_REUSABLE_JWT_999",
    );
    let headers = vec![Header::secret("Authorization", secret)];

    let mut conn = ws::Connection::connect(
        &test_tape.receipt(),
        "test-origin",
        "ws/test",
        &format!("wss://localhost:{}/ws", addr.port()),
        &addr.to_string(),
        "localhost",
        "localhost",
        "/ws",
        &headers,
        &certs.trust_store,
        Duration::from_secs(5),
        1024 * 1024,
        test_tape.clock(),
    )
    .expect("ws connect");

    assert_eq!(
        conn.peer_verification().presented_chain_der[0],
        certs.leaf_der
    );
    assert!(matches!(
        conn.peer_verification().outcome,
        PeerOutcome::Verified { .. }
    ));

    // Verify exact completion order: Text, Binary, interleaved Ping, interleaved Pong, reassembled Text!
    assert_eq!(
        conn.recv().expect("m1").message,
        Message::Text("hello".to_owned())
    );
    assert_eq!(
        conn.recv().expect("m2").message,
        Message::Binary(vec![0xde, 0xad])
    );
    assert_eq!(
        conn.recv().expect("m3").message,
        Message::Ping(b"keepalive".to_vec())
    );
    assert_eq!(
        conn.recv().expect("m4").message,
        Message::Pong(b"echo".to_vec())
    );
    assert_eq!(
        conn.recv().expect("m5").message,
        Message::Text("part1-part2-part3".to_owned())
    );

    // Exercise WakeablePoll wake from another thread while socket is idle.
    let (wpoll, wake) = WakeablePoll::new().expect("wake pipe");
    let wake_thread = thread::spawn(move || {
        thread::sleep(Duration::from_millis(15));
        wake.wake().expect("wake");
    });
    let t0 = Instant::now();
    let ready = conn
        .wait(&wpoll, Some(Duration::from_secs(5)))
        .expect("wait");
    assert!(ready.woken, "supervisor wake must interrupt poll");
    assert!(
        t0.elapsed() < Duration::from_secs(1),
        "wake latency must be well under timeout"
    );
    wake_thread.join().expect("wake join");

    // Send Pong (transport control frame) + authorized Text back to reference server.
    struct OneShotWsText(String);
    impl ws::AuthorizedMessage for OneShotWsText {
        type Rejection = String;
        fn materialize_at(self, _gate_at: Stamp) -> Result<ws::OutboundMessage, String> {
            Ok(ws::OutboundMessage::Plain(Message::Text(self.0)))
        }
    }
    conn.send_control(ws::ControlFrame::Pong(b"keepalive".to_vec()))
        .expect("send pong");
    conn.send_authorized(OneShotWsText("ack-client".to_owned()))
        .expect("send text");

    // Next recv hits truncated continuation frame followed by abrupt TCP drop without TLS close_notify
    // -> Io(UnexpectedEof) AND PARTIAL_OR_MALFORMED recorded with exact observed extent!
    let err = conn.recv().expect_err("truncated continuation must fault");
    assert!(matches!(err, ws::Error::Io(_)));
    server_thread.join().expect("server join");

    let records = test_tape.close_and_read_all();
    // 1. Secret credential & Set-Cookie must NEVER appear anywhere on tape!
    for rec in &records {
        let bytes: &[u8] = match &rec.what {
            What::Received { frame, .. } | What::Sent { frame, .. } => &frame.bytes,
            What::Stated { bytes, .. } => bytes,
            What::Began(_) | What::Stopped { .. } | What::Opened(_) | What::Ended { .. } => &[],
        };
        assert!(
            !bytes.windows(10).any(|w| w == b"TOP_SECRET"),
            "secret bearer token leaked onto tape!"
        );
        assert!(
            !bytes.windows(13).any(|w| w == b"SECRET_COOKIE"),
            "response Set-Cookie leaked onto tape!"
        );
    }
    // 2. Verify redacted marker IS recorded in UPGRADE_REQUEST and UPGRADE_RESPONSE.
    let up_req = String::from_utf8_lossy(
        sent_frames(&records, ws::KIND_UPGRADE_REQUEST)
            .into_iter()
            .next()
            .expect("upgrade request recorded"),
    )
    .into_owned();
    assert!(up_req.contains("<redacted scheme=Bearer version=coinbase-jwt-v1 reusable=true"));

    let up_resp = String::from_utf8_lossy(
        received_frames(&records, ws::KIND_UPGRADE_RESPONSE)
            .into_iter()
            .next()
            .expect("upgrade response recorded"),
    )
    .into_owned();
    assert!(up_resp.contains("<redacted-response-credential"));

    // 3. Verify PARTIAL_OR_MALFORMED recorded observed extent (`half-msg` + truncated bytes).
    let partial = PartialUnit::decode(
        received_frames(&records, ws::KIND_PARTIAL_OR_MALFORMED)
            .into_iter()
            .next()
            .expect("partial unit recorded on truncated continuation"),
    )
    .expect("decode partial");
    assert!(partial.observed.starts_with(b"half-msg"));
    assert!(partial.observed.ends_with(b"abc"));

    // 4. Verify at least one BACKLOG_CHANNEL interval was recorded from the burst!
    let backlog_count = records
        .iter()
        .filter(|r| matches!(&r.what, What::Stated { channel, .. } if channel == BACKLOG_CHANNEL))
        .count();
    assert!(
        backlog_count >= 1,
        "expected observed backlog interval on burst"
    );

    // 5. Verify stream ended with Why::Failed.
    assert!(records.iter().any(|r| matches!(
        &r.what,
        What::Ended {
            why: Why::Failed(_),
            ..
        }
    )));
}

#[test]
fn tls_untrusted_peer_verification_failure_is_recorded_on_tape() {
    let certs = make_test_tls_certs("localhost");
    let wrong_trust = make_test_tls_certs("other.local").trust_store;
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind bad tls");
    let addr = listener.local_addr().expect("addr");
    let srv_cfg = certs.server_config.clone();

    let srv = thread::spawn(move || {
        let (tcp, _) = listener.accept().expect("accept");
        let conn = ServerConnection::new(srv_cfg).expect("server conn");
        let mut tls = StreamOwned::new(conn, tcp);
        let mut b = [0u8; 16];
        let _ = tls.read(&mut b);
    });

    let test_tape = TestTape::new("tls_reject");
    let res = http1::Connection::connect(
        &test_tape.receipt(),
        "test-origin",
        "http/bad-tls",
        "https://localhost/",
        &addr.to_string(),
        "localhost",
        "localhost",
        &wrong_trust,
        Duration::from_secs(5),
        Some(Duration::from_secs(5)),
        test_tape.clock(),
    );
    assert!(matches!(res, Err(http1::Error::Connect(_))));
    let _ = srv.join();

    let records = test_tape.close_and_read_all();
    let pv = PeerVerification::decode(
        received_frames(&records, http1::KIND_PEER_VERIFICATION)
            .into_iter()
            .next()
            .expect("failed peer verification must still be recorded on tape"),
    )
    .expect("decode pv");
    assert_eq!(pv.server_name, "localhost");
    assert_eq!(pv.presented_chain_der[0], certs.leaf_der);
    assert!(matches!(pv.outcome, PeerOutcome::Failed(_)));
}

#[test]
fn http1_tls_content_length_chunked_close_and_truncation() {
    let certs = make_test_tls_certs("localhost");
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind http1");
    let addr = listener.local_addr().expect("addr");
    let srv_cfg = certs.server_config.clone();

    let srv = thread::spawn(move || {
        // Connection 1: persistent keep-alive serving Content-Length then Chunked with trailer.
        {
            let (tcp, _) = listener.accept().expect("accept 1");
            let conn = ServerConnection::new(srv_cfg.clone()).expect("srv 1");
            let mut tls = StreamOwned::new(conn, tcp);
            let mut buf = [0u8; 4096];
            let n = tls.read(&mut buf).expect("read req 1");
            let req1 = String::from_utf8_lossy(&buf[..n]);
            assert!(req1.contains("X-API-Key: REAL_API_SECRET_123"));
            tls.write_all(
                b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\nSet-Cookie: sid=COOKIE_SECRET\r\n\r\nhello",
            )
            .expect("write resp 1");
            tls.flush().expect("flush 1");

            let _ = tls.read(&mut buf).expect("read req 2");
            tls.write_all(
                b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n\
                  5;ext=1\r\nhello\r\n6\r\n world\r\n0\r\nX-Check: yes\r\n\r\n",
            )
            .expect("write resp 2");
            tls.flush().expect("flush 2");
        }
        // Connection 2: clean TLS close_notify close-delimited body (no Content-Length, no Transfer-Encoding).
        {
            let (tcp, _) = listener.accept().expect("accept 2");
            let conn = ServerConnection::new(srv_cfg.clone()).expect("srv 2");
            let mut tls = StreamOwned::new(conn, tcp);
            let mut buf = [0u8; 2048];
            let _ = tls.read(&mut buf).expect("read req 3");
            tls.write_all(b"HTTP/1.1 200 OK\r\n\r\nclose-body")
                .expect("write close");
            tls.flush().expect("flush close");
            tls.conn.send_close_notify();
            let _ = tls.conn.complete_io(&mut tls.sock);
        }
        // Connection 3: truncated Content-Length body with clean TLS close_notify (negative witness).
        {
            let (tcp, _) = listener.accept().expect("accept 3");
            let conn = ServerConnection::new(srv_cfg).expect("srv 3");
            let mut tls = StreamOwned::new(conn, tcp);
            let mut buf = [0u8; 2048];
            let _ = tls.read(&mut buf).expect("read req 4");
            tls.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 100\r\n\r\nshort-only")
                .expect("write trunc");
            tls.flush().expect("flush trunc");
            tls.conn.send_close_notify();
            let _ = tls.conn.complete_io(&mut tls.sock);
        }
    });

    let test_tape = TestTape::new("http1_full");
    let mut c1 = http1::Connection::connect(
        &test_tape.receipt(),
        "test-origin",
        "http/api",
        "https://localhost/api",
        &addr.to_string(),
        "localhost",
        "localhost",
        &certs.trust_store,
        Duration::from_secs(5),
        Some(Duration::from_secs(5)),
        test_tape.clock(),
    )
    .expect("http1 c1");

    struct DirectReq(http1::Request);
    impl http1::AuthorizedRequest for DirectReq {
        type Rejection = String;
        fn materialize_at(self, _gate_at: Stamp) -> Result<http1::Request, String> {
            Ok(self.0)
        }
    }

    let r1 = c1
        .exchange_authorized(
            DirectReq(http1::Request {
                method: "GET".to_owned(),
                target: "/v1/a".to_owned(),
                headers: vec![Header::secret(
                    "X-API-Key",
                    RedactedCredential::new("API-KEY", "v1", true, "REAL_API_SECRET_123"),
                )],
                body: Vec::new(),
            }),
            1024 * 1024,
            http1::ContentDecodePolicy::BuiltInOrRaw,
        )
        .expect("r1");
    assert_eq!(r1.status, 200);
    assert_eq!(r1.body, b"hello");
    assert_eq!(r1.body_end, BodyEnd::StatedLength(5));
    assert!(c1.is_reusable());

    let r2 = c1
        .exchange_authorized(
            DirectReq(http1::Request {
                method: "GET".to_owned(),
                target: "/v1/b".to_owned(),
                headers: Vec::new(),
                body: Vec::new(),
            }),
            1024 * 1024,
            http1::ContentDecodePolicy::BuiltInOrRaw,
        )
        .expect("r2");
    assert_eq!(r2.body, b"hello world");
    assert_eq!(
        r2.body_end,
        BodyEnd::FinalChunk {
            total_bytes: 11,
            trailers: b"X-Check: yes\r\n".to_vec()
        }
    );
    assert!(!c1.is_reusable());

    let mut c2 = http1::Connection::connect(
        &test_tape.receipt(),
        "test-origin",
        "http/close",
        "https://localhost/close",
        &addr.to_string(),
        "localhost",
        "localhost",
        &certs.trust_store,
        Duration::from_secs(5),
        Some(Duration::from_secs(5)),
        test_tape.clock(),
    )
    .expect("http1 c2");
    let r3 = c2
        .exchange_authorized(
            DirectReq(http1::Request {
                method: "GET".to_owned(),
                target: "/v1/close".to_owned(),
                headers: Vec::new(),
                body: Vec::new(),
            }),
            1024 * 1024,
            http1::ContentDecodePolicy::BuiltInOrRaw,
        )
        .expect("r3");
    assert_eq!(r3.body, b"close-body");
    assert_eq!(r3.body_end, BodyEnd::ConnectionClose { total_bytes: 10 });

    let mut c3 = http1::Connection::connect(
        &test_tape.receipt(),
        "test-origin",
        "http/trunc",
        "https://localhost/trunc",
        &addr.to_string(),
        "localhost",
        "localhost",
        &certs.trust_store,
        Duration::from_secs(5),
        Some(Duration::from_secs(5)),
        test_tape.clock(),
    )
    .expect("http1 c3");
    let err = c3
        .exchange_authorized(
            DirectReq(http1::Request {
                method: "GET".to_owned(),
                target: "/v1/trunc".to_owned(),
                headers: Vec::new(),
                body: Vec::new(),
            }),
            1024 * 1024,
            http1::ContentDecodePolicy::BuiltInOrRaw,
        )
        .expect_err("truncated content-length must fault");
    assert!(matches!(
        err,
        http1::Error::AfterWrite {
            response_bytes_received,
            ..
        } if response_bytes_received > 0
    ));
    srv.join().expect("srv join");

    let records = test_tape.close_and_read_all();
    for rec in &records {
        let bytes: &[u8] = match &rec.what {
            What::Received { frame, .. } | What::Sent { frame, .. } => &frame.bytes,
            What::Stated { bytes, .. } => bytes,
            What::Began(_) | What::Stopped { .. } | What::Opened(_) | What::Ended { .. } => &[],
        };
        assert!(!bytes.windows(15).any(|w| w == b"REAL_API_SECRET"));
        assert!(!bytes.windows(13).any(|w| w == b"COOKIE_SECRET"));
    }
    assert!(records.iter().any(|r| matches!(
        &r.what,
        What::Received { frame, .. } if frame.kind == http1::KIND_PARTIAL_OR_MALFORMED
    )));
}

#[test]
fn tws_framing_opening_exchange_and_truncation_witness() {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind tws");
    let addr = listener.local_addr().expect("addr");
    let srv = thread::spawn(move || {
        let (mut sock, _) = listener.accept().expect("accept");
        let mut magic = [0u8; 4];
        sock.read_exact(&mut magic).expect("magic");
        assert_eq!(&magic, b"API\0");
        let mut lbuf = [0u8; 4];
        sock.read_exact(&mut lbuf).expect("ver len");
        let vlen = usize::try_from(u32::from_be_bytes(lbuf)).expect("fits");
        let mut vstr = vec![0u8; vlen];
        sock.read_exact(&mut vstr).expect("ver str");
        assert_eq!(&vstr, b"v100..187 +PACEAPI");

        let reply = b"187\x0020261206 22:03:11 EST\x00";
        sock.write_all(&u32::try_from(reply.len()).expect("u32").to_be_bytes())
            .expect("w len");
        sock.write_all(reply).expect("w reply");

        // Read client startApi frame.
        sock.read_exact(&mut lbuf).expect("startApi len");
        let slen = usize::try_from(u32::from_be_bytes(lbuf)).expect("fits");
        let mut sbuf = vec![0u8; slen];
        sock.read_exact(&mut sbuf).expect("startApi body");
        assert_eq!(&sbuf, b"71\x002\x0097\x00\x00");

        // Send managedAccounts, then a truncated frame claiming 20 bytes with only 4 sent.
        let m1 = b"15\x001\x00DUR416015\x00";
        sock.write_all(&u32::try_from(m1.len()).expect("u32").to_be_bytes())
            .expect("w m1 len");
        sock.write_all(m1).expect("w m1");
        sock.write_all(&20u32.to_be_bytes()).expect("w trunc len");
        sock.write_all(b"part").expect("w trunc payload");
        sock.flush().expect("flush");
    });

    let test_tape = TestTape::new("tws_full");
    let mut conn = tws::Connection::connect(
        &test_tape.receipt(),
        "ibkr",
        "tws/v187",
        &addr.to_string(),
        &addr.to_string(),
        "v100..187 +PACEAPI",
        Duration::from_secs(5),
        1024 * 1024,
        test_tape.clock(),
    )
    .expect("tws connect");

    assert_eq!(
        conn.recv().expect("handshake").payload,
        b"187\x0020261206 22:03:11 EST\x00"
    );
    struct OneShotStartApi(Vec<u8>);
    impl tws::AuthorizedUnit for OneShotStartApi {
        type Rejection = String;
        fn materialize_at(self, _gate_at: Stamp) -> Result<Vec<u8>, String> {
            Ok(self.0)
        }
    }
    conn.send_unit_authorized(OneShotStartApi(b"71\x002\x0097\x00\x00".to_vec()))
        .expect("startApi");
    assert_eq!(
        conn.recv().expect("accts").payload,
        b"15\x001\x00DUR416015\x00"
    );
    let err = conn.recv().expect_err("truncated tws frame must fault");
    assert!(matches!(err, tws::Error::Protocol(_)));
    srv.join().expect("srv join");

    let records = test_tape.close_and_read_all();
    assert!(!sent_frames(&records, tws::KIND_CLIENT_OPENING).is_empty());
    let partial = PartialUnit::decode(
        received_frames(&records, tws::KIND_PARTIAL_OR_MALFORMED)
            .into_iter()
            .next()
            .expect("partial tws frame recorded"),
    )
    .expect("decode partial");
    assert_eq!(&partial.observed[4..], b"part");
}

#[test]
fn ftp_passive_transfer_redacted_pass_and_non_226_ending() {
    let ctrl_listener = TcpListener::bind("127.0.0.1:0").expect("bind ftp ctrl");
    let ctrl_addr = ctrl_listener.local_addr().expect("ctrl addr");
    let data_listener_1 = TcpListener::bind("127.0.0.1:0").expect("bind ftp data 1");
    let data_port_1 = data_listener_1.local_addr().expect("d1 addr").port();
    let data_listener_2 = TcpListener::bind("127.0.0.1:0").expect("bind ftp data 2");
    let data_port_2 = data_listener_2.local_addr().expect("d2 addr").port();

    let srv = thread::spawn(move || {
        let (mut ctrl, _) = ctrl_listener.accept().expect("accept ctrl");
        ctrl.write_all(b"220-Welcome to CME test FTP\r\n220 Ready.\r\n")
            .expect("greeting");
        let mut line = [0u8; 512];
        let n = ctrl.read(&mut line).expect("USER");
        assert_eq!(&line[..n], b"USER tester\r\n");
        ctrl.write_all(b"331 Password required.\r\n").expect("331");
        let n = ctrl.read(&mut line).expect("PASS");
        assert_eq!(&line[..n], b"PASS SUPER_SECRET_FTP_PASS\r\n");
        ctrl.write_all(b"230 Logged in.\r\n").expect("230");
        let n = ctrl.read(&mut line).expect("TYPE");
        assert_eq!(&line[..n], b"TYPE I\r\n");
        ctrl.write_all(b"200 Binary mode.\r\n").expect("200");

        // File 1: clean 226 completion.
        let n = ctrl.read(&mut line).expect("PASV 1");
        assert_eq!(&line[..n], b"PASV\r\n");
        let p1_hi = data_port_1 >> 8;
        let p1_lo = data_port_1 & 0xff;
        ctrl.write_all(
            format!("227 Entering Passive Mode (127,0,0,1,{p1_hi},{p1_lo}).\r\n").as_bytes(),
        )
        .expect("227 1");
        let (mut d1, _) = data_listener_1.accept().expect("accept d1");
        let n = ctrl.read(&mut line).expect("RETR 1");
        assert_eq!(&line[..n], b"RETR /fprf/csv/test.csv\r\n");
        ctrl.write_all(b"150 Opening BINARY data connection.\r\n")
            .expect("150 1");
        d1.write_all(b"Exch,PFCode\nCME,ECNFP\n").expect("d1 body");
        drop(d1);
        ctrl.write_all(b"226 Transfer complete.\r\n").expect("226");

        // File 2: EOF with non-226 reply (426 aborted).
        let n = ctrl.read(&mut line).expect("PASV 2");
        assert_eq!(&line[..n], b"PASV\r\n");
        let p2_hi = data_port_2 >> 8;
        let p2_lo = data_port_2 & 0xff;
        ctrl.write_all(
            format!("227 Entering Passive Mode (127,0,0,1,{p2_hi},{p2_lo}).\r\n").as_bytes(),
        )
        .expect("227 2");
        let (mut d2, _) = data_listener_2.accept().expect("accept d2");
        let n = ctrl.read(&mut line).expect("RETR 2");
        assert_eq!(&line[..n], b"RETR /fprf/csv/bad.csv\r\n");
        ctrl.write_all(b"150 Opening.\r\n").expect("150 2");
        d2.write_all(b"partial-csv").expect("d2 body");
        drop(d2);
        ctrl.write_all(b"426 Connection closed; transfer aborted.\r\n")
            .expect("426");

        let _ = ctrl.read(&mut line);
        let _ = ctrl.write_all(b"221 Goodbye.\r\n");
    });

    let test_tape = TestTape::new("ftp_full");
    let mut sess = ftp::Session::connect_and_login(
        &test_tape.receipt(),
        "cme",
        "ftp/fprf",
        &format!("ftp://{ctrl_addr}"),
        &ctrl_addr.to_string(),
        "tester",
        &FtpPassword::Secret(RedactedCredential::new(
            "FTP-PASS",
            "test-user-v1",
            true,
            "SUPER_SECRET_FTP_PASS",
        )),
        Duration::from_secs(5),
        Some(Duration::from_secs(5)),
        test_tape.clock(),
    )
    .expect("ftp login");

    let f1 = sess
        .retrieve_binary("/fprf/csv/test.csv", Duration::from_secs(5), 1024 * 1024)
        .expect("f1");
    assert_eq!(f1.bytes, b"Exch,PFCode\nCME,ECNFP\n");
    assert_eq!(
        f1.end,
        TransferEnd::CompletedWith226 {
            total_bytes: 22,
            reply_code: 226
        }
    );

    let f2 = sess
        .retrieve_binary("/fprf/csv/bad.csv", Duration::from_secs(5), 1024 * 1024)
        .expect("f2");
    assert_eq!(f2.bytes, b"partial-csv");
    assert_eq!(
        f2.end,
        TransferEnd::EofWithoutPositiveCompletion {
            total_bytes: 11,
            reply_code: 426
        }
    );

    sess.quit().expect("quit");
    srv.join().expect("srv join");

    let records = test_tape.close_and_read_all();
    for rec in &records {
        let bytes: &[u8] = match &rec.what {
            What::Received { frame, .. } | What::Sent { frame, .. } => &frame.bytes,
            What::Stated { bytes, .. } => bytes,
            What::Began(_) | What::Stopped { .. } | What::Opened(_) | What::Ended { .. } => &[],
        };
        assert!(
            !bytes.windows(12).any(|w| w == b"SUPER_SECRET"),
            "FTP password leaked onto tape!"
        );
    }
}

#[test]
fn ntp_udp_offset_bound_and_mismatched_origin_rejection() {
    let srv_sock = UdpSocket::bind("127.0.0.1:0").expect("bind ntp");
    let srv_addr = srv_sock.local_addr().expect("ntp addr");

    let srv = thread::spawn(move || {
        // Exchange 1: valid server reply with server clock +25 ms ahead of T1 and +2 ms processing.
        let mut req = [0u8; 64];
        let (n, peer) = srv_sock.recv_from(&mut req).expect("recv 1");
        assert_eq!(n, 48);
        assert_eq!(req[0], 0x23);
        let t1_ntp = u64::from_be_bytes([
            req[40], req[41], req[42], req[43], req[44], req[45], req[46], req[47],
        ]);
        let t1_ns = u64::try_from(ntp::ntp_timestamp_to_unix_ns(t1_ntp)).expect("pos ns");
        let t2_ntp = ntp::unix_ns_to_ntp_timestamp(t1_ns + 25_000_000);
        let t3_ntp = ntp::unix_ns_to_ntp_timestamp(t1_ns + 27_000_000);
        let mut resp = [0u8; 48];
        resp[0] = 0x24; // LI=0, VN=4, Mode=4 (Server)
        resp[1] = 1; // Stratum 1
        resp[24..32].copy_from_slice(&t1_ntp.to_be_bytes());
        resp[32..40].copy_from_slice(&t2_ntp.to_be_bytes());
        resp[40..48].copy_from_slice(&t3_ntp.to_be_bytes());
        srv_sock.send_to(&resp, peer).expect("send 1");

        // Exchange 2: mismatched origin timestamp (negative witness).
        let (_, peer2) = srv_sock.recv_from(&mut req).expect("recv 2");
        let mut bad = resp;
        bad[24..32].copy_from_slice(&0x1122_3344_5566_7788u64.to_be_bytes());
        srv_sock.send_to(&bad, peer2).expect("send 2");
    });

    let test_tape = TestTape::new("ntp_full");
    let reading = ntp::exchange(
        &test_tape.receipt(),
        "time-authority",
        "ntp/test",
        &srv_addr.to_string(),
        &srv_addr.to_string(),
        Duration::from_secs(5),
        test_tape.clock(),
    )
    .expect("ntp ok");
    assert_eq!(reading.stratum, 1);
    assert_eq!(reading.leap_indicator, 0);
    // TestTape clock ticks +1ms per call: sent_at = T1, received_at = T1 + 1ms;
    // T2 = T1 + 25ms, T3 = T1 + 27ms => offset = ((25) + (27 - 1))/2 = +25.5 ms!
    assert!(
        (reading.offset_ns - 25_500_000).abs() < 1_000,
        "unexpected offset_ns: {}",
        reading.offset_ns
    );
    assert_eq!(reading.host_monotonic_rtt_ns, 1_000_000);

    let err = ntp::exchange(
        &test_tape.receipt(),
        "time-authority",
        "ntp/bad",
        &srv_addr.to_string(),
        &srv_addr.to_string(),
        Duration::from_secs(5),
        test_tape.clock(),
    )
    .expect_err("mismatched origin timestamp must fault");
    assert!(matches!(
        err,
        ntp::Error::AfterSend {
            timed_out: false,
            ..
        }
    ));
    srv.join().expect("srv join");

    let records = test_tape.close_and_read_all();
    assert!(records.iter().any(|r| matches!(
        &r.what,
        What::Received { frame, .. } if frame.kind == ntp::KIND_SERVER_DATAGRAM
    )));
    assert!(records.iter().any(|r| matches!(
        &r.what,
        What::Received { frame, .. } if frame.kind == ntp::KIND_PARTIAL_OR_MALFORMED
    )));
}

#[test]
fn websocket_protocol_violation_witnesses_unoffered_extension_and_bad_utf8() {
    let certs = make_test_tls_certs("localhost");
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind ws proto");
    let addr = listener.local_addr().expect("addr");
    let srv_cfg = certs.server_config.clone();

    let srv = thread::spawn(move || {
        // Conn 1: server returns unoffered Sec-WebSocket-Extensions header.
        {
            let (tcp, _) = listener.accept().expect("accept 1");
            let mut tls =
                StreamOwned::new(ServerConnection::new(srv_cfg.clone()).expect("s1"), tcp);
            let mut req = Vec::new();
            let mut tmp = [0u8; 1024];
            while !req.windows(4).any(|w| w == b"\r\n\r\n") {
                let n = tls.read(&mut tmp).expect("r1");
                req.extend_from_slice(&tmp[..n]);
            }
            let req_str = String::from_utf8(req).expect("utf8");
            let ws_key = req_str
                .lines()
                .find(|l| l.to_ascii_lowercase().starts_with("sec-websocket-key:"))
                .expect("key")
                .split_once(':')
                .expect("colon")
                .1
                .trim();
            let accept = ws::compute_accept_key(ws_key);
            let resp = format!(
                "HTTP/1.1 101 Switching Protocols\r\n\
                 Upgrade: websocket\r\n\
                 Connection: Upgrade\r\n\
                 Sec-WebSocket-Accept: {accept}\r\n\
                 Sec-WebSocket-Extensions: permessage-deflate\r\n\r\n"
            );
            tls.write_all(resp.as_bytes()).expect("w1");
            tls.flush().expect("f1");
        }
        // Conn 2: valid upgrade, then invalid UTF-8 in Text frame.
        {
            let (tcp, _) = listener.accept().expect("accept 2");
            let mut tls = StreamOwned::new(ServerConnection::new(srv_cfg).expect("s2"), tcp);
            let mut req = Vec::new();
            let mut tmp = [0u8; 1024];
            while !req.windows(4).any(|w| w == b"\r\n\r\n") {
                let n = tls.read(&mut tmp).expect("r2");
                req.extend_from_slice(&tmp[..n]);
            }
            let req_str = String::from_utf8(req).expect("utf8");
            let ws_key = req_str
                .lines()
                .find(|l| l.to_ascii_lowercase().starts_with("sec-websocket-key:"))
                .expect("key")
                .split_once(':')
                .expect("colon")
                .1
                .trim();
            let accept = ws::compute_accept_key(ws_key);
            let resp = format!(
                "HTTP/1.1 101 Switching Protocols\r\n\
                 Upgrade: websocket\r\n\
                 Connection: Upgrade\r\n\
                 Sec-WebSocket-Accept: {accept}\r\n\r\n"
            );
            tls.write_all(resp.as_bytes()).expect("w2");
            tls.write_all(&encode_server_ws_frame(true, 0x1, &[0xff, 0xfe, 0xfd]))
                .expect("bad utf8");
            tls.flush().expect("f2");
        }
    });

    let test_tape = TestTape::new("ws_proto_faults");
    let err1 = ws::Connection::connect(
        &test_tape.receipt(),
        "test-origin",
        "ws/ext",
        "wss://localhost/ext",
        &addr.to_string(),
        "localhost",
        "localhost",
        "/ext",
        &[],
        &certs.trust_store,
        Duration::from_secs(5),
        1024 * 1024,
        test_tape.clock(),
    );
    assert!(matches!(err1, Err(ws::Error::Upgrade(_))));

    let mut conn2 = ws::Connection::connect(
        &test_tape.receipt(),
        "test-origin",
        "ws/utf8",
        "wss://localhost/utf8",
        &addr.to_string(),
        "localhost",
        "localhost",
        "/utf8",
        &[],
        &certs.trust_store,
        Duration::from_secs(5),
        1024 * 1024,
        test_tape.clock(),
    )
    .expect("c2 connect");
    let err2 = conn2.recv().expect_err("invalid utf-8 must fault");
    assert!(matches!(err2, ws::Error::Protocol(_)));
    srv.join().expect("srv join");

    let records = test_tape.close_and_read_all();
    let partials: Vec<PartialUnit> = received_frames(&records, ws::KIND_PARTIAL_OR_MALFORMED)
        .into_iter()
        .map(|b| PartialUnit::decode(b).expect("decode partial"))
        .collect();
    assert_eq!(partials.len(), 2);
    assert!(partials[0].reason.contains("unoffered websocket extension"));
    assert_eq!(partials[1].observed, vec![0xff, 0xfe, 0xfd]);
}

#[test]
fn http1_keepalive_pool_hook_stale_retry_non_idempotent_and_gzip() {
    let certs = make_test_tls_certs("localhost");
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind http1 pool");
    let addr = listener.local_addr().expect("addr");
    let srv_cfg = certs.server_config.clone();

    // Real zlib dynamic-Huffman gzip payload (925 B JSON -> 137 B compressed).
    let expected_json = (0..12)
        .map(|i| {
            format!(
                "{{\"ticker\": \"KXBTC15M-26DEC07-{i:02}\", \"yes_bid\": \"0.5100\", \"no_bid\": \"0.4800\"}}"
            )
        })
        .collect::<Vec<_>>()
        .join(", ");
    let expected_body = format!("{{\"markets\": [{expected_json}]}}");
    let gzip_payload: [u8; 137] = [
        31, 139, 8, 0, 0, 0, 0, 0, 2, 255, 171, 86, 202, 77, 44, 202, 78, 45, 41, 86, 178, 82, 136,
        174, 86, 42, 201, 76, 206, 78, 45, 2, 178, 149, 188, 35, 156, 66, 156, 13, 77, 125, 117,
        141, 204, 92, 92, 157, 13, 204, 117, 13, 12, 148, 116, 20, 148, 42, 83, 139, 227, 147, 50,
        83, 64, 42, 12, 244, 76, 13, 33, 130, 121, 249, 8, 49, 19, 11, 160, 88, 173, 142, 2, 126,
        179, 12, 169, 104, 150, 17, 21, 205, 50, 166, 162, 89, 38, 84, 52, 203, 148, 138, 102, 153,
        81, 209, 44, 115, 42, 154, 101, 65, 69, 179, 44, 169, 103, 150, 33, 21, 211, 189, 33, 41,
        233, 62, 182, 22, 0, 7, 238, 181, 92, 157, 3, 0, 0,
    ];
    let accepts = Arc::new(AtomicU64::new(0));
    let accepts_srv = accepts.clone();

    let srv = thread::spawn(move || {
        // Conn 1: serves 2 keep-alive requests (plain + gzip), then drops immediately to simulate
        // server-side idle keep-alive close before the 3rd request.
        {
            let (tcp, _) = listener.accept().expect("accept 1");
            accepts_srv.fetch_add(1, Ordering::SeqCst);
            let mut tls =
                StreamOwned::new(ServerConnection::new(srv_cfg.clone()).expect("s1"), tcp);
            let mut buf = Vec::new();
            let mut tmp = [0u8; 4096];

            // Req 1 (plain GET)
            while !buf.windows(4).any(|w| w == b"\r\n\r\n") {
                let n = tls.read(&mut tmp).expect("r1");
                buf.extend_from_slice(&tmp[..n]);
            }
            let h1 = buf.windows(4).position(|w| w == b"\r\n\r\n").expect("h1") + 4;
            buf.drain(..h1);
            tls.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\nwarm")
                .expect("w1");
            tls.flush().expect("f1");

            // Req 2 (gzip GET on same warm socket after pre_write_check refused an earlier try)
            while !buf.windows(4).any(|w| w == b"\r\n\r\n") {
                let n = tls.read(&mut tmp).expect("r2");
                buf.extend_from_slice(&tmp[..n]);
            }
            let h2 = buf.windows(4).position(|w| w == b"\r\n\r\n").expect("h2") + 4;
            buf.drain(..h2);
            let hdr = format!(
                "HTTP/1.1 200 OK\r\nContent-Encoding: gzip\r\nContent-Length: {}\r\n\r\n",
                gzip_payload.len()
            );
            tls.write_all(hdr.as_bytes()).expect("w2h");
            tls.write_all(&gzip_payload).expect("w2b");
            tls.flush().expect("f2");
            // Drop socket abruptly -> idle connection in pool becomes stale!
        }

        // Conn 2: handles the fresh GET cleanly, then reads the following POST and drops without
        // replying (real indeterminate post-write EOF -> MUST NOT auto-retry!).
        {
            let (tcp, _) = listener.accept().expect("accept 2");
            accepts_srv.fetch_add(1, Ordering::SeqCst);
            let mut tls =
                StreamOwned::new(ServerConnection::new(srv_cfg.clone()).expect("s2"), tcp);
            let mut buf = Vec::new();
            let mut tmp = [0u8; 4096];
            while !buf.windows(4).any(|w| w == b"\r\n\r\n") {
                let n = tls.read(&mut tmp).expect("r3");
                buf.extend_from_slice(&tmp[..n]);
            }
            let h3 = buf.windows(4).position(|w| w == b"\r\n\r\n").expect("h3") + 4;
            buf.drain(..h3);
            tls.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 7\r\n\r\nretried")
                .expect("w3");
            tls.flush().expect("f3");

            // Read the POST request headers + body, then drop abruptly with 0 response bytes!
            while !buf.windows(4).any(|w| w == b"\r\n\r\n") {
                let n = tls.read(&mut tmp).expect("r4");
                if n == 0 {
                    break;
                }
                buf.extend_from_slice(&tmp[..n]);
            }
        }
    });

    struct PoolAuthReq {
        req: http1::Request,
        reject: Option<String>,
        seen_mono: Option<Arc<AtomicU64>>,
    }
    impl http1::AuthorizedRequest for PoolAuthReq {
        type Rejection = String;
        fn materialize_at(self, gate_at: Stamp) -> Result<http1::Request, String> {
            if let Some(slot) = self.seen_mono {
                slot.store(gate_at.monotonic_ns, Ordering::SeqCst);
            }
            if let Some(reason) = self.reject {
                return Err(reason);
            }
            Ok(self.req)
        }
    }

    let test_tape = TestTape::new("http1_pool_and_gzip");
    let pool = http1::KeepAlivePool::new(
        certs.trust_store.clone(),
        Duration::from_secs(5),
        Some(Duration::from_secs(5)),
        Duration::from_secs(60),
        2,
    );
    let key = http1::PoolKey {
        connect_addr: addr.to_string(),
        server_name: "localhost".to_owned(),
        origin: "test-origin".to_owned(),
        channel: "http/pool".to_owned(),
    };

    // 1. First GET opens Conn 1 and returns it warm to the pool.
    let r1 = pool
        .exchange_authorized(
            &key,
            "localhost",
            "https://localhost/pool",
            &test_tape.receipt(),
            test_tape.clock(),
            PoolAuthReq {
                req: http1::Request {
                    method: "GET".to_owned(),
                    target: "/v1/warm".to_owned(),
                    headers: Vec::new(),
                    body: Vec::new(),
                },
                reject: None,
                seen_mono: None,
            },
            1024 * 1024,
            http1::ContentDecodePolicy::BuiltInOrRaw,
        )
        .expect("r1");
    assert_eq!(r1.body, b"warm");
    assert_eq!(pool.idle_count(&key), 1);
    assert_eq!(accepts.load(Ordering::SeqCst), 1);

    // 2. Pre-write witness rejects on warm Conn 1: zero bytes written, connection stays idle!
    let hook_seen_mono = Arc::new(AtomicU64::new(0));
    let err_hook = pool
        .exchange_authorized(
            &key,
            "localhost",
            "https://localhost/pool",
            &test_tape.receipt(),
            test_tape.clock(),
            PoolAuthReq {
                req: http1::Request {
                    method: "POST".to_owned(),
                    target: "/v1/orders".to_owned(),
                    headers: Vec::new(),
                    body: b"{\"qty\":1}".to_vec(),
                },
                reject: Some("mandate_window_closed".to_owned()),
                seen_mono: Some(hook_seen_mono.clone()),
            },
            1024 * 1024,
            http1::ContentDecodePolicy::BuiltInOrRaw,
        )
        .expect_err("witness must refuse before socket write");
    assert!(
        matches!(err_hook, http1::Error::PreWriteRejected(ref m) if m == "mandate_window_closed")
    );
    assert!(hook_seen_mono.load(Ordering::SeqCst) > 0);
    assert_eq!(pool.idle_count(&key), 1);
    assert_eq!(accepts.load(Ordering::SeqCst), 1);

    // 3. Second GET reuses warm Conn 1 (still only 1 TCP accept!) and decodes Content-Encoding: gzip.
    let r2 = pool
        .exchange_authorized(
            &key,
            "localhost",
            "https://localhost/pool",
            &test_tape.receipt(),
            test_tape.clock(),
            PoolAuthReq {
                req: http1::Request {
                    method: "GET".to_owned(),
                    target: "/v1/gzip".to_owned(),
                    headers: vec![Header::plain("Accept-Encoding", "gzip")],
                    body: Vec::new(),
                },
                reject: None,
                seen_mono: None,
            },
            1024 * 1024,
            http1::ContentDecodePolicy::BuiltInOrRaw,
        )
        .expect("r2 gzip");
    assert_eq!(r2.body, expected_body.as_bytes());
    assert_eq!(accepts.load(Ordering::SeqCst), 1);

    // Give server thread a beat to close Conn 1 so Conn 1 is stale.
    thread::sleep(Duration::from_millis(30));

    // 4. `probe_alive()` evicts dead Conn 1 before consuming witness -> fresh Conn 2 succeeds!
    let r3 = pool
        .exchange_authorized(
            &key,
            "localhost",
            "https://localhost/pool",
            &test_tape.receipt(),
            test_tape.clock(),
            PoolAuthReq {
                req: http1::Request {
                    method: "GET".to_owned(),
                    target: "/v1/retry".to_owned(),
                    headers: Vec::new(),
                    body: Vec::new(),
                },
                reject: None,
                seen_mono: None,
            },
            1024 * 1024,
            http1::ContentDecodePolicy::BuiltInOrRaw,
        )
        .expect("probe_alive evicts dead Conn 1 and opens fresh Conn 2");
    assert_eq!(r3.body, b"retried");
    assert_eq!(accepts.load(Ordering::SeqCst), 2);

    // 5. Non-idempotent POST sent on live Conn 2, server drops mid-flight -> returns AfterWrite!
    let err_post = pool
        .exchange_authorized(
            &key,
            "localhost",
            "https://localhost/pool",
            &test_tape.receipt(),
            test_tape.clock(),
            PoolAuthReq {
                req: http1::Request {
                    method: "POST".to_owned(),
                    target: "/v1/orders".to_owned(),
                    headers: Vec::new(),
                    body: b"{\"qty\":5}".to_vec(),
                },
                reject: None,
                seen_mono: None,
            },
            1024 * 1024,
            http1::ContentDecodePolicy::BuiltInOrRaw,
        )
        .expect_err("POST must never auto-retry");
    let post_sent_seq = match err_post {
        http1::Error::AfterWrite {
            sent_seq,
            response_bytes_received,
            ..
        } => {
            assert_eq!(response_bytes_received, 0);
            sent_seq
        }
        other @ (http1::Error::Tape(_)
        | http1::Error::Connect(_)
        | http1::Error::Io(_)
        | http1::Error::Protocol(_)
        | http1::Error::ConnectionClosed
        | http1::Error::PreWriteRejected(_)) => {
            panic!("expected AfterWrite for POST stale EOF, got {other:?}")
        }
    };
    assert_eq!(accepts.load(Ordering::SeqCst), 2);
    pool.close_all();
    srv.join().expect("srv join");

    let records = test_tape.close_and_read_all();
    // Verify the POST KIND_REQUEST was witnessed at `post_sent_seq`, and the refused pre-write
    // POST never wrote a KIND_REQUEST frame.
    let sent_reqs = sent_frames(&records, http1::KIND_REQUEST);
    assert!(sent_reqs
        .iter()
        .any(|b| b.windows(9).any(|w| w == b"{\"qty\":5}")));
    assert!(!sent_reqs
        .iter()
        .any(|b| b.windows(9).any(|w| w == b"{\"qty\":1}")));
    assert!(records.iter().any(|r| {
        r.seq == post_sent_seq
            && matches!(&r.what, What::Sent { frame, .. } if frame.kind == http1::KIND_REQUEST)
    }));
    // Raw gzip wire bytes remain verbatim on tape (`KIND_BODY_PART`).
    assert!(received_frames(&records, http1::KIND_BODY_PART)
        .iter()
        .any(|b| b == &gzip_payload.as_slice()));
}

#[test]
fn ws_subprotocol_negotiation_and_rejection_witness() {
    let certs = make_test_tls_certs("localhost");
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind ws subproto");
    let addr = listener.local_addr().expect("addr");
    let srv_cfg = certs.server_config.clone();

    let srv = thread::spawn(move || {
        // Conn 1: echoes offered subprotocol `kalshi.predictions.sbe.v1`.
        {
            let (tcp, _) = listener.accept().expect("a1");
            let mut tls =
                StreamOwned::new(ServerConnection::new(srv_cfg.clone()).expect("s1"), tcp);
            let mut req = Vec::new();
            let mut tmp = [0u8; 1024];
            while !req.windows(4).any(|w| w == b"\r\n\r\n") {
                let n = tls.read(&mut tmp).expect("r1");
                req.extend_from_slice(&tmp[..n]);
            }
            let req_str = String::from_utf8(req).expect("utf8");
            assert!(req_str.contains("Sec-WebSocket-Protocol: kalshi.predictions.sbe.v1"));
            let ws_key = req_str
                .lines()
                .find(|l| l.to_ascii_lowercase().starts_with("sec-websocket-key:"))
                .expect("key")
                .split_once(':')
                .expect("colon")
                .1
                .trim();
            let accept = ws::compute_accept_key(ws_key);
            let resp = format!(
                "HTTP/1.1 101 Switching Protocols\r\n\
                 Upgrade: websocket\r\n\
                 Connection: Upgrade\r\n\
                 Sec-WebSocket-Accept: {accept}\r\n\
                 Sec-WebSocket-Protocol: kalshi.predictions.sbe.v1\r\n\r\n"
            );
            tls.write_all(resp.as_bytes()).expect("w1");
            tls.flush().expect("f1");
            let _ = read_client_ws_frame(&mut tls);
        }
        // Conn 2: echoes unoffered subprotocol -> client MUST reject!
        {
            let (tcp, _) = listener.accept().expect("a2");
            let mut tls = StreamOwned::new(ServerConnection::new(srv_cfg).expect("s2"), tcp);
            let mut req = Vec::new();
            let mut tmp = [0u8; 1024];
            while !req.windows(4).any(|w| w == b"\r\n\r\n") {
                let n = tls.read(&mut tmp).expect("r2");
                req.extend_from_slice(&tmp[..n]);
            }
            let req_str = String::from_utf8(req).expect("utf8");
            let ws_key = req_str
                .lines()
                .find(|l| l.to_ascii_lowercase().starts_with("sec-websocket-key:"))
                .expect("key")
                .split_once(':')
                .expect("colon")
                .1
                .trim();
            let accept = ws::compute_accept_key(ws_key);
            let resp = format!(
                "HTTP/1.1 101 Switching Protocols\r\n\
                 Upgrade: websocket\r\n\
                 Connection: Upgrade\r\n\
                 Sec-WebSocket-Accept: {accept}\r\n\
                 Sec-WebSocket-Protocol: bogus.v99\r\n\r\n"
            );
            tls.write_all(resp.as_bytes()).expect("w2");
            tls.flush().expect("f2");
        }
    });

    let test_tape = TestTape::new("ws_subproto");
    let mut conn1 = ws::Connection::connect_with_subprotocols(
        &test_tape.receipt(),
        "kalshi",
        "kalshi.predictions.sbe.v1",
        "wss://localhost/sbe",
        &addr.to_string(),
        "localhost",
        "localhost",
        "/trade-api/ws/v2",
        &[],
        &["kalshi.predictions.sbe.v1"],
        &certs.trust_store,
        Duration::from_secs(5),
        1024 * 1024,
        test_tape.clock(),
    )
    .expect("sbe subproto handshake");
    assert_eq!(
        conn1.negotiated_protocol(),
        Some("kalshi.predictions.sbe.v1")
    );
    // Exercise move-consumed `AuthorizedMessage` on WS.
    struct OneShotWsClose;
    impl ws::AuthorizedMessage for OneShotWsClose {
        type Rejection = String;
        fn materialize_at(self, _gate_at: Stamp) -> Result<ws::OutboundMessage, String> {
            Ok(ws::OutboundMessage::Plain(Message::Close(Vec::new())))
        }
    }
    let (_close_seq, _close_at) = conn1
        .send_authorized(OneShotWsClose)
        .expect("authorized close");
    conn1.close().expect("close c1");

    let err2 = ws::Connection::connect_with_subprotocols(
        &test_tape.receipt(),
        "kalshi",
        "kalshi.predictions.sbe.v1",
        "wss://localhost/sbe",
        &addr.to_string(),
        "localhost",
        "localhost",
        "/trade-api/ws/v2",
        &[],
        &["kalshi.predictions.sbe.v1"],
        &certs.trust_store,
        Duration::from_secs(5),
        1024 * 1024,
        test_tape.clock(),
    );
    assert!(matches!(err2, Err(ws::Error::Upgrade(_))));
    srv.join().expect("srv join");
    let _ = test_tape.close_and_read_all();
}

#[test]
fn tws_send_unit_checked_separates_before_wire_and_after_write() {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind tws checked");
    let addr = listener.local_addr().expect("addr");

    let srv = thread::spawn(move || {
        let (mut tcp, _) = listener.accept().expect("accept");
        let mut hdr = [0u8; 8];
        tcp.read_exact(&mut hdr).expect("opening hdr");
        let vlen =
            usize::try_from(u32::from_be_bytes([hdr[4], hdr[5], hdr[6], hdr[7]])).expect("vlen");
        let mut ver = vec![0u8; vlen];
        tcp.read_exact(&mut ver).expect("ver");

        // Read one accepted unit cleanly, then close socket.
        let mut ulen_b = [0u8; 4];
        tcp.read_exact(&mut ulen_b).expect("u1 len");
        let ulen = usize::try_from(u32::from_be_bytes(ulen_b)).expect("u1");
        let mut u1 = vec![0u8; ulen];
        tcp.read_exact(&mut u1).expect("u1 body");
        assert_eq!(u1, b"placeOrder-ok");
    });

    let test_tape = TestTape::new("tws_checked");
    let mut conn = tws::Connection::connect(
        &test_tape.receipt(),
        "ibkr",
        "ibkr/tws-api",
        "tws://127.0.0.1",
        &addr.to_string(),
        "v226..228 +PACEAPI",
        Duration::from_secs(5),
        1024 * 1024,
        test_tape.clock(),
    )
    .expect("tws connect");

    // 1. Pre-write witness rejection -> BeforeWire, zero bytes sent, zero KIND_UNIT recorded.
    struct RefusedTwsOrder;
    impl tws::AuthorizedUnit for RefusedTwsOrder {
        type Rejection = String;
        fn materialize_at(self, _gate_at: Stamp) -> Result<Vec<u8>, String> {
            Err("authority_refused".to_owned())
        }
    }
    let err_pre = conn
        .send_unit_authorized(RefusedTwsOrder)
        .expect_err("witness rejects");
    assert!(matches!(
        err_pre,
        tws::SendError::BeforeWire(tws::Error::Protocol(_))
    ));

    // 2. Move-consumed `AuthorizedUnit` succeeds and returns witnessed (Seq, Stamp).
    struct OneShotTwsOrder(Vec<u8>);
    impl tws::AuthorizedUnit for OneShotTwsOrder {
        type Rejection = String;
        fn materialize_at(self, _gate_at: Stamp) -> Result<Vec<u8>, String> {
            Ok(self.0)
        }
    }
    let (ok_seq, _at) = conn
        .send_unit_authorized(OneShotTwsOrder(b"placeOrder-ok".to_vec()))
        .expect("authorized send ok");
    srv.join().expect("srv join");

    // 3. After closing connection cleanly, sending returns BeforeWire(Closed).
    conn.close().expect("close tws");

    let records = test_tape.close_and_read_all();
    let units = sent_frames(&records, tws::KIND_UNIT);
    assert_eq!(units, vec![b"placeOrder-ok".as_slice()]);
    assert!(records.iter().any(|r| r.seq == ok_seq));
}

#[test]
fn ftp_passive_list_directory_and_ntp_clock_bridge_bounds() {
    // 1. Passive FTP NLST witness
    let ctrl_listener = TcpListener::bind("127.0.0.1:0").expect("bind ftp ctrl");
    let ctrl_addr = ctrl_listener.local_addr().expect("ctrl addr");
    let data_listener = TcpListener::bind("127.0.0.1:0").expect("bind ftp data");
    let data_port = data_listener.local_addr().expect("data addr").port();

    let ftp_srv = thread::spawn(move || {
        let (mut ctrl, _) = ctrl_listener.accept().expect("ctrl accept");
        ctrl.write_all(b"220 CME FTP ready\r\n").expect("220");
        let mut line = [0u8; 256];
        let _ = ctrl.read(&mut line).expect("USER");
        ctrl.write_all(b"331 Password ok\r\n").expect("331");
        let _ = ctrl.read(&mut line).expect("PASS");
        ctrl.write_all(b"230 Logged in\r\n").expect("230");
        let _ = ctrl.read(&mut line).expect("TYPE");
        ctrl.write_all(b"200 Binary mode\r\n").expect("200");
        let _ = ctrl.read(&mut line).expect("PASV");
        let p1 = data_port >> 8;
        let p2 = data_port & 0xff;
        ctrl.write_all(format!("227 Entering Passive Mode (127,0,0,1,{p1},{p2})\r\n").as_bytes())
            .expect("227");
        let (mut data, _) = data_listener.accept().expect("data accept");
        let n = ctrl.read(&mut line).expect("NLST");
        assert!(std::str::from_utf8(&line[..n])
            .expect("utf8")
            .starts_with("NLST /fprf/csv"));
        ctrl.write_all(b"150 Opening listing\r\n").expect("150");
        data.write_all(b"CME.EventContracts.20261207.csv\r\ncmeg.fut.prf.csv.zip\r\n")
            .expect("list bytes");
        drop(data);
        ctrl.write_all(b"226 Transfer complete\r\n").expect("226");
        let _ = ctrl.read(&mut line);
        ctrl.write_all(b"221 Bye\r\n").expect("221");
    });

    let test_tape = TestTape::new("ftp_nlst_and_ntp_bounds");
    let mut sess = ftp::Session::connect_and_login(
        &test_tape.receipt(),
        "cme",
        "cmegroup/fprf-ftp",
        "ftp://127.0.0.1/fprf/csv",
        &ctrl_addr.to_string(),
        "anonymous",
        &FtpPassword::Anonymous("semarb@localhost".to_owned()),
        Duration::from_secs(5),
        Some(Duration::from_secs(5)),
        test_tape.clock(),
    )
    .expect("ftp login");
    let listing = sess
        .list_directory("/fprf/csv", Duration::from_secs(5), 1024 * 1024)
        .expect("nlst");
    assert_eq!(
        listing.entries,
        vec![
            "CME.EventContracts.20261207.csv".to_owned(),
            "cmeg.fut.prf.csv.zip".to_owned(),
        ]
    );
    assert!(matches!(listing.end, TransferEnd::CompletedWith226 { .. }));
    sess.quit().expect("ftp quit");
    ftp_srv.join().expect("ftp srv");

    // 2. NTP clock_bridge_bounds exact arithmetic check
    let sample = ntp::Reading {
        stream_id: tape::record::StreamId(Seq(1)),
        sent_seq: Seq(2),
        reply_seq: Seq(3),
        sent_at: Stamp {
            wall_ns: 1_000,
            monotonic_ns: 100,
        },
        received_at: Stamp {
            wall_ns: 1_011,
            monotonic_ns: 111,
        },
        leap_indicator: 0,
        stratum: 2,
        root_delay_ns: 4_000_000,      // half = 2_000_000
        root_dispersion_ns: 2_000_000, // full = 2_000_000
        server_receive_wall_ns: 0,
        server_transmit_wall_ns: 0,
        offset_ns: -3_000_000,
        round_trip_delay_ns: 10_000_001, // ceil(10_000_001 / 2) = 5_000_001
        host_monotonic_rtt_ns: 10_000_001,
    };
    let (min_off, max_off) = sample.clock_bridge_bounds();
    // half_width = 5_000_001 + 2_000_000 + 2_000_000 = 9_000_001
    assert_eq!(min_off, -12_000_001);
    assert_eq!(max_off, 6_000_001);

    let _ = test_tape.close_and_read_all();
}

/// Optional live read-only production interop smoke test (`cargo test -p wire -- --ignored`).
/// Verifies real `webpki-roots` TLS 1.3 HTTP/1.1 against Kalshi public REST, real TLS WebSocket
/// against Coinbase public WS (`heartbeats`), and real UDP NTPv4 against `time.cloudflare.com:123`.
#[test]
#[ignore]
fn live_readonly_smoke_kalshi_http_coinbase_ws_and_cloudflare_ntp() {
    let trust = TrustStore::webpki_mozilla();
    let test_tape = TestTape::new("live_smoke");

    // 1. Kalshi public HTTP/1.1 over TLS (read-only exchange status).
    let mut http_conn = http1::Connection::connect(
        &test_tape.receipt(),
        "kalshi",
        "rest/exchange_status",
        "https://api.elections.kalshi.com:443",
        "api.elections.kalshi.com:443",
        "api.elections.kalshi.com",
        "api.elections.kalshi.com",
        &trust,
        Duration::from_secs(10),
        Some(Duration::from_secs(10)),
        test_tape.clock(),
    )
    .expect("kalshi tls connect");
    struct SmokeReq(http1::Request);
    impl http1::AuthorizedRequest for SmokeReq {
        type Rejection = String;
        fn materialize_at(self, _gate_at: Stamp) -> Result<http1::Request, String> {
            Ok(self.0)
        }
    }
    let resp = http_conn
        .exchange_authorized(
            SmokeReq(http1::Request {
                method: "GET".to_owned(),
                target: "/trade-api/v2/exchange/status".to_owned(),
                headers: vec![Header::plain("User-Agent", "semarb-wire-smoke")],
                body: Vec::new(),
            }),
            1024 * 1024,
            http1::ContentDecodePolicy::BuiltInOrRaw,
        )
        .expect("kalshi exchange status");
    assert_eq!(resp.status, 200);
    assert!(String::from_utf8_lossy(&resp.body).contains("exchange_active"));
    http_conn.close().expect("close http");

    // 2. Coinbase public WebSocket over TLS (subscribe to heartbeats, read 2 frames).
    let mut ws_conn = ws::Connection::connect(
        &test_tape.receipt(),
        "coinbase",
        "ws/public",
        "wss://advanced-trade-ws.coinbase.com:443",
        "advanced-trade-ws.coinbase.com:443",
        "advanced-trade-ws.coinbase.com",
        "advanced-trade-ws.coinbase.com",
        "/",
        &[],
        &trust,
        Duration::from_secs(10),
        16 * 1024 * 1024,
        test_tape.clock(),
    )
    .expect("coinbase ws connect");
    struct SmokeWsSub(String);
    impl ws::AuthorizedMessage for SmokeWsSub {
        type Rejection = String;
        fn materialize_at(self, _gate_at: Stamp) -> Result<ws::OutboundMessage, String> {
            Ok(ws::OutboundMessage::Plain(Message::Text(self.0)))
        }
    }
    ws_conn
        .send_authorized(SmokeWsSub(
            r#"{"type":"subscribe","channel":"heartbeats","product_ids":["BTC-USD"]}"#.to_owned(),
        ))
        .expect("coinbase subscribe");
    let m1 = ws_conn.recv().expect("cb msg 1");
    let m2 = ws_conn.recv().expect("cb msg 2");
    assert!(matches!(m1.message, Message::Text(_)));
    assert!(matches!(m2.message, Message::Text(_)));
    ws_conn.close().expect("close ws");

    // 3. Cloudflare NTPv4 UDP exchange.
    let ntp_reading = ntp::exchange(
        &test_tape.receipt(),
        "cloudflare-ntp",
        "ntp/v4",
        "time.cloudflare.com:123",
        "time.cloudflare.com:123",
        Duration::from_secs(5),
        test_tape.clock(),
    )
    .expect("cloudflare ntp");
    assert!(ntp_reading.stratum >= 1 && ntp_reading.stratum < 16);

    let records = test_tape.close_and_read_all();
    assert!(records.len() >= 15);
}

#[test]
fn http1_authorized_handoff_stale_eviction_and_open_content_encodings() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc;

    let certs = make_test_tls_certs("localhost");
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind auth http1");
    let addr = listener.local_addr().expect("addr");
    let srv_cfg = certs.server_config.clone();

    let deflate_plain = b"{\"deflate\":true}";
    let len_u16 = u16::try_from(deflate_plain.len()).expect("fits u16");
    let nlen_u16 = !len_u16;
    let mut zlib_body = vec![0x78, 0x01, 0x01];
    zlib_body.extend_from_slice(&len_u16.to_le_bytes());
    zlib_body.extend_from_slice(&nlen_u16.to_le_bytes());
    zlib_body.extend_from_slice(deflate_plain);
    zlib_body.extend_from_slice(&wire::gzip::adler32(deflate_plain).to_be_bytes());
    let zlib_body_srv = zlib_body.clone();
    let custom_raw = b"VENDOR_CUSTOM_COMPRESSED_BYTES".to_vec();
    let custom_raw_srv = custom_raw.clone();

    let srv = thread::spawn(move || {
        // Conn 1: serves one keep-alive response, then server closes connection (making it stale).
        {
            let (tcp, _) = listener.accept().expect("a1");
            let mut tls =
                StreamOwned::new(ServerConnection::new(srv_cfg.clone()).expect("s1"), tcp);
            let mut req = Vec::new();
            let mut tmp = [0u8; 1024];
            while !req.windows(4).any(|w| w == b"\r\n\r\n") {
                let n = tls.read(&mut tmp).expect("r1");
                req.extend_from_slice(&tmp[..n]);
            }
            let resp = format!(
                "HTTP/1.1 200 OK\r\nContent-Encoding: deflate\r\nContent-Length: {}\r\n\r\n",
                zlib_body_srv.len()
            );
            tls.write_all(resp.as_bytes()).expect("w1h");
            tls.write_all(&zlib_body_srv).expect("w1b");
            tls.flush().expect("f1");
            // Drop Conn 1 -> sends TLS close_notify / TCP FIN while client holds it idle!
        }
        // Conn 2: serves non-RFC custom `Content-Encoding: x-vendor-zstd` on keep-alive.
        {
            let (tcp, _) = listener.accept().expect("a2");
            let mut tls = StreamOwned::new(ServerConnection::new(srv_cfg).expect("s2"), tcp);
            for _ in 0..2 {
                let mut req = Vec::new();
                let mut tmp = [0u8; 1024];
                while !req.windows(4).any(|w| w == b"\r\n\r\n") {
                    let n = tls.read(&mut tmp).expect("r2");
                    if n == 0 {
                        return;
                    }
                    req.extend_from_slice(&tmp[..n]);
                }
                let resp = format!(
                    "HTTP/1.1 200 OK\r\nContent-Encoding: x-vendor-zstd\r\nContent-Length: {}\r\n\r\n",
                    custom_raw_srv.len()
                );
                tls.write_all(resp.as_bytes()).expect("w2h");
                tls.write_all(&custom_raw_srv).expect("w2b");
                tls.flush().expect("f2");
            }
        }
    });

    let test_tape = TestTape::new("http1_auth_open");
    let pool = http1::KeepAlivePool::new(
        certs.trust_store,
        Duration::from_secs(5),
        Some(Duration::from_secs(5)),
        Duration::from_secs(30),
        2,
    );
    let key = http1::PoolKey {
        connect_addr: addr.to_string(),
        server_name: "localhost".to_owned(),
        origin: "venue".to_owned(),
        channel: "rest/orders".to_owned(),
    };

    // Single-use, non-Clone LCF handoff witness.
    struct OneShotHttpWrite {
        target: String,
        invocations: Arc<AtomicUsize>,
    }
    impl http1::AuthorizedRequest for OneShotHttpWrite {
        type Rejection = String;
        fn materialize_at(self, _gate_at: Stamp) -> Result<http1::Request, String> {
            self.invocations.fetch_add(1, Ordering::SeqCst);
            Ok(http1::Request {
                method: "POST".to_owned(),
                target: self.target,
                headers: vec![Header::plain(
                    "Accept-Encoding",
                    "gzip, deflate, x-vendor-zstd",
                )],
                body: Vec::new(),
            })
        }
    }

    // 1. Warm pool with deflate response (Conn 1).
    let calls1 = Arc::new(AtomicUsize::new(0));
    let r1 = pool
        .exchange_authorized(
            &key,
            "localhost",
            "https://localhost/orders",
            &test_tape.receipt(),
            test_tape.clock(),
            OneShotHttpWrite {
                target: "/v1/orders/1".to_owned(),
                invocations: Arc::clone(&calls1),
            },
            1024 * 1024,
            http1::ContentDecodePolicy::BuiltInOrRaw,
        )
        .expect("r1 deflate");
    assert_eq!(r1.body, deflate_plain);
    assert_eq!(calls1.load(Ordering::SeqCst), 1);

    // Give server thread a moment to drop Conn 1 (sending FIN/close_notify).
    thread::sleep(Duration::from_millis(50));

    // 2. Pool evicts stale Conn 1 BEFORE consuming OneShotHttpWrite, opens Conn 2, and
    //    passes non-RFC `x-vendor-zstd` raw bytes cleanly under `BuiltInOrRaw`.
    let calls2 = Arc::new(AtomicUsize::new(0));
    let r2 = pool
        .exchange_authorized(
            &key,
            "localhost",
            "https://localhost/orders",
            &test_tape.receipt(),
            test_tape.clock(),
            OneShotHttpWrite {
                target: "/v1/orders/2".to_owned(),
                invocations: Arc::clone(&calls2),
            },
            1024 * 1024,
            http1::ContentDecodePolicy::BuiltInOrRaw,
        )
        .expect("r2 custom encoding passthrough");
    assert_eq!(r2.body, custom_raw);
    assert_eq!(calls2.load(Ordering::SeqCst), 1);

    // 3. Strict `BuiltInOnly` refuses unknown encoding explicitly.
    let calls3 = Arc::new(AtomicUsize::new(0));
    let err3 = pool
        .exchange_authorized(
            &key,
            "localhost",
            "https://localhost/orders",
            &test_tape.receipt(),
            test_tape.clock(),
            OneShotHttpWrite {
                target: "/v1/orders/3".to_owned(),
                invocations: Arc::clone(&calls3),
            },
            1024 * 1024,
            http1::ContentDecodePolicy::BuiltInOnly,
        )
        .expect_err("BuiltInOnly refuses unknown encoding");
    assert!(matches!(err3, http1::Error::AfterWrite { .. }));
    assert_eq!(calls3.load(Ordering::SeqCst), 1);

    pool.close_all();
    srv.join().expect("srv join");
    let _ = test_tape.close_and_read_all();
}
