//! A run carrying out its acts: each act the fold admits tied, the right made of the tie's witness
//! and the run's own fold, spent on the connection its act goes on, and its use stated; and the
//! run's stop, which begins at its request, withholds every right still held, gives every tie its
//! use before the run says it stopped, never waits on its fold or on a peer, and abandons the tape
//! where it cannot attest that.

use std::fs;
use std::io::{Read as _, Write as _};
use std::net::{TcpListener, UdpSocket};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{mpsc, Arc, Condvar, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use capture::{Carrying, Custodian, Endpoint, Served, Stopped};
use codec::transport::ntp::SERVER_DATAGRAM;
use exact::description::Code;
use exact::evidence::BootClock;
use exact::instruct::{
    instruction_to, Bound, Claim, Connection, Deadline, Holding, Instruction, Intent, Standing,
    Word,
};
use exact::num::{Mag, PosMag, PosQ};
use exact::opt::Opt;
use exact::text::Text;
use exact::tree::Node;
use exact::view::{Gave, Judged, Used, Verdict};
use intake::door::INSTRUCTS_ON;
use intake::fold::{Fold, Took};
use intake::recording::{self, Opens};
use intake::statement;
use rcgen::{BasicConstraints, CertificateParams, DnType, IsCa, Issuer, KeyPair};
use rustls::crypto::aws_lc_rs;
use rustls::{ServerConfig, ServerConnection, StreamOwned};
use rustls_pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use tape::directory::{Delivery, Reader};
use tape::receipt::{Clock, Settings, STOPPING};
use tape::record::{Digest, Record, Run, Stamp, What};
use tape::source::{Source, SOURCE};
use tape::submission::Submitter;
use wire::ring::Ring;
use wire::tls::TrustStore;

/// A directory of this test's own, empty.
fn scratch(name: &str) -> PathBuf {
    let directory = std::env::temp_dir().join(format!("semarb-acts-{}-{name}", std::process::id()));
    if directory.try_exists().unwrap() {
        fs::remove_dir_all(&directory).unwrap();
    }
    directory
}

/// The reading of a test's clock at a tick: a microsecond a tick, on both of its readings.
fn at_tick(tick: u64) -> Stamp {
    Stamp {
        wall_ns: 1_800_000_000_000_000_000 + tick * 1_000,
        monotonic_ns: 5_000_000 + tick * 1_000,
    }
}

/// A clock that moves on by a microsecond each time it is read, on both of its readings.
fn clock() -> Clock {
    let ticks = Arc::new(AtomicU64::new(0));
    Arc::new(move || at_tick(ticks.fetch_add(1, Ordering::SeqCst)))
}

/// A run of this test, on the clock it names.
fn run() -> Run {
    Run {
        process: u64::from(std::process::id()),
        monotonic_clock: "a test's clock".to_owned(),
        host: "host".to_owned(),
        boot: "boot".to_owned(),
        binary: Digest::of(b"a test"),
    }
}

/// What a run of this test states of itself.
fn source() -> Source {
    Source {
        program: "a test".to_owned(),
        process: u64::from(std::process::id()),
        commit: "0".repeat(40),
        clean: true,
        sources: Digest::of(b"a test's sources"),
        binary: Digest::of(b"a test"),
        inputs: Vec::new(),
    }
}

fn settings(hold_bytes: u64) -> Settings {
    Settings {
        level: 3,
        segment_bytes: 256 << 10,
        mark_every: Duration::from_millis(20),
        hold_bytes,
        feeds: 0,
    }
}

/// The catalog the desk and the custodian read, as committed.
fn catalog() -> Vec<u8> {
    fs::read(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../rows/compiled/full.json"
    ))
    .unwrap()
}

const NTP: &str = "cloudflare_ntp";
const NTP_CHANNEL: &str = "ntp/v4";

/// The name of the thread that owns the run's first connection to a time server at this address.
fn ntp_owner(peer: &str) -> String {
    format!("custodian: {NTP} {NTP_CHANNEL} {peer} #0")
}

/// A deadline on this test's clock.
fn deadline(last: u64) -> Deadline {
    let text = |written: &str| Text::from_bytes(written.as_bytes());
    Deadline {
        clock: BootClock {
            host: text("host"),
            boot: text("boot"),
            clock: text("a test's clock"),
        },
        last: Mag::from_u64(last),
    }
}

/// The desk's instruction of an act under no key, on the run's first connection to the server at
/// this address, resting on the law that a step which only informs, and which the origin's terms
/// charge nothing for, may be taken; to be committed by reading `last` of this test's clock.
fn an_instruction(origin: &str, channel: &str, server: &str, frame: Node, last: u64) -> Vec<u8> {
    let text = |written: &str| Text::from_bytes(written.as_bytes());
    let instruction = Instruction {
        follows: Opt::None,
        act: Intent {
            origin: text(origin),
            channel: text(channel),
            credential: Opt::None,
            connection: Connection {
                server: text(server),
                ordinal: Mag::zero(),
            },
            frame,
        },
        claim: Claim::Informs,
        deadline: deadline(last),
    };
    statement::bytes_of(&instruction_to(&instruction))
}

/// The desk's instruction to ask the time server at this address for the time: the client's
/// datagram (RFC 4330 section 5: every field zero but LI 0, VN 4 and Mode 3), as codec reads it,
/// without its transmit timestamp, the place the custodian writes as the datagram departs.
/// Distinct deadlines make distinct instructions.
fn an_ntp_read(peer: &str, last: u64) -> Vec<u8> {
    let mut datagram = [0u8; 48];
    datagram[0] = 0x23;
    let read = codec::project_grammar_node(
        &codec::Grammar::named(codec::primary_sources::GRAMMAR_NTP_V4),
        &datagram,
    )
    .unwrap();
    let Node::Object { members } = read else {
        panic!("a datagram reads as an object");
    };
    let frame = Node::Object {
        members: members
            .into_iter()
            .filter(|member| member.key.bytes() != b"transmitTs")
            .collect(),
    };
    an_instruction(NTP, NTP_CHANNEL, peer, frame, last)
}

/// What a run carries in these tests: the time server's origin under no key, and its first
/// connection to the test's peer.
fn carrying(peer: &str, io_timeout: Duration) -> Carrying {
    Carrying {
        public: vec![NTP.to_owned()],
        ring: Ring::new(),
        connections: vec![Served {
            origin: NTP.to_owned(),
            channel: NTP_CHANNEL.to_owned(),
            server: peer.to_owned(),
            ordinal: 0,
            endpoint: Endpoint::Ntp {
                connect: peer.to_owned(),
            },
        }],
        trust: TrustStore::webpki_mozilla(),
        connect_timeout: Duration::from_secs(5),
        io_timeout,
        tws: None,
        word: None,
        places: intake::recording::Carrying::of(&catalog()).unwrap(),
    }
}

/// What a record of the custodian's came to, as a reader of its tape folds it.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Came {
    Admitted,
    Holding,
    Opening,
    Word,
    TiedEligible,
    Attempted { permitted: bool },
    Withheld { permitted: bool },
    Other,
}

fn came(took: &Took) -> Came {
    match took {
        Took::Gave { gave, .. } => match gave {
            Gave::Instructed {
                judged: Judged::Admitted,
                ..
            } => Came::Admitted,
            Gave::Holding { .. } => Came::Holding,
            Gave::Opening { .. } => Came::Opening,
            Gave::Word { .. } => Came::Word,
            Gave::Tied {
                verdict: Verdict::Eligible { .. },
                ..
            } => Came::TiedEligible,
            Gave::Attempted { used, .. } => Came::Attempted {
                permitted: matches!(used, Used::Permitted),
            },
            Gave::Withheld { used, .. } => Came::Withheld {
                permitted: matches!(used, Used::Permitted),
            },
            Gave::World { .. }
            | Gave::Instructed { .. }
            | Gave::Tied { .. }
            | Gave::Owed { .. } => Came::Other,
        },
        Took::Carried { .. } | Took::Custody { .. } | Took::NotAfter => Came::Other,
    }
}

/// Every record a reader of the tape is given now, each with what it came to, and the fold after
/// them all.
fn read_whole(directory: &Path, catalog: &[u8]) -> (Vec<(Record, Came)>, Fold) {
    let mut fold = Fold::of_catalog(catalog, capture::view).unwrap();
    let mut reader = Reader::open(directory);
    let mut records = Vec::new();
    loop {
        match reader.next_delivered().unwrap() {
            Delivery::Record(delivered) => {
                let took = fold.take(&delivered).unwrap();
                records.push((delivered.record, came(&took)));
            }
            Delivery::Marked { .. } => {}
            Delivery::End(_) => return (records, fold),
        }
    }
}

/// Wait until a reader of the tape is given `count` records that came to `sought`, within ten
/// seconds.
fn wait_for(directory: &Path, catalog: &[u8], sought: &Came, count: usize) {
    let began = Instant::now();
    loop {
        let (records, _) = read_whole(directory, catalog);
        if records.iter().filter(|(_, came)| came == sought).count() >= count {
            return;
        }
        assert!(
            began.elapsed() < Duration::from_secs(10),
            "the tape never held {count} records that came to {sought:?}"
        );
        thread::sleep(Duration::from_millis(20));
    }
}

/// Where the first record that is what is sought stands among the records.
fn first(records: &[(Record, Came)], sought: impl Fn(&Record, &Came) -> bool) -> usize {
    records
        .iter()
        .position(|(record, came)| sought(record, came))
        .expect("the tape holds the record sought")
}

/// How many records came to what is sought.
fn count(records: &[(Record, Came)], sought: &Came) -> usize {
    records.iter().filter(|(_, came)| came == sought).count()
}

/// The run says it stopped as its last record, after the use of every right it made.
fn stopped_after_every_use(records: &[(Record, Came)]) {
    let stopped = first(records, |record, _| {
        matches!(record.what, What::Stopped { .. })
    });
    assert_eq!(stopped, records.len() - 1);
    if let Some(last_use) = records
        .iter()
        .rposition(|(_, came)| matches!(came, Came::Attempted { .. } | Came::Withheld { .. }))
    {
        assert!(last_use < stopped);
    }
}

/// A read the catalog describes goes through its sent unit and its reply: the run states the
/// scope it carries and the connection it opens, ties the act the desk instructs, makes the right of the tie's witness and its
/// own fold, sends the client's datagram to an independent peer under it, and states the attempt,
/// which the fold judges as the use the right permits, so the act is settled; the server's
/// datagram arrives on the same stream. Each comes in that order, and all before the run's stop.
#[test]
fn a_read_the_catalog_describes_goes_through_its_sent_unit_and_its_reply() {
    let directory = scratch("read");
    let catalog = catalog();
    let peer = UdpSocket::bind("127.0.0.1:0").unwrap();
    let peer_addr = peer.local_addr().unwrap().to_string();
    let (answered, answers) = mpsc::channel();
    let server = thread::spawn(move || {
        let mut request = [0u8; 64];
        let (count, from) = peer.recv_from(&mut request).unwrap();
        let mut reply = [0u8; 48];
        reply[0] = 0x24;
        reply[1] = 1;
        peer.send_to(&reply, from).unwrap();
        answered.send((count, request[0])).unwrap();
    });
    let custodian = Custodian::open(
        &directory,
        &settings(64 << 20),
        run(),
        clock(),
        &catalog,
        &source(),
    )
    .unwrap();
    let stop = custodian.stop();
    let carried = {
        let carrying = carrying(&peer_addr, Duration::from_secs(5));
        thread::spawn(move || custodian.carry(carrying))
    };
    let instruction = an_ntp_read(&peer_addr, 1_000_000_000_000);
    Submitter::connect(&directory)
        .unwrap()
        .submit(INSTRUCTS_ON, &instruction)
        .unwrap();
    assert_eq!(
        answers.recv_timeout(Duration::from_secs(10)).unwrap(),
        (48, 0x23)
    );
    server.join().unwrap();
    wait_for(
        &directory,
        &catalog,
        &Came::Attempted { permitted: true },
        1,
    );
    stop.request("the test asks it to stop");
    carried.join().unwrap().unwrap();

    let (records, fold) = read_whole(&directory, &catalog);
    assert_eq!(count(&records, &Came::Holding), 1);
    assert_eq!(count(&records, &Came::Opening), 1);
    assert_eq!(count(&records, &Came::TiedEligible), 1);
    assert_eq!(count(&records, &Came::Attempted { permitted: true }), 1);
    assert_eq!(count(&records, &Came::Withheld { permitted: true }), 0);
    let act = fold
        .view()
        .act(&statement::identity(&instruction))
        .expect("the view keeps the act");
    assert!(act.standing() == Standing::Settled);
    let holding = first(&records, |_, came| *came == Came::Holding);
    let opening = first(&records, |_, came| *came == Came::Opening);
    let admitted = first(&records, |_, came| *came == Came::Admitted);
    let tied = first(&records, |_, came| *came == Came::TiedEligible);
    let sent = first(&records, |record, _| {
        matches!(record.what, What::Sent { .. })
    });
    let What::Sent { stream, .. } = records[sent].0.what else {
        unreachable!("the record sought is a sent frame");
    };
    let used = first(&records, |_, came| {
        *came == Came::Attempted { permitted: true }
    });
    let reply = first(
        &records,
        |record, _| matches!(&record.what, What::Received { stream: on, frame } if *on == stream && frame.kind == SERVER_DATAGRAM),
    );
    let stopped = first(&records, |record, _| {
        matches!(record.what, What::Stopped { .. })
    });
    assert!(holding < opening && opening < tied && admitted < tied && tied < sent && sent < used);
    assert!(sent < reply && used < stopped && reply < stopped);
    fs::remove_dir_all(&directory).unwrap();
}

/// A run started on a word states it once, after its holdings and before any connection it opens
/// and any tie, and the view gives it back; a read, which only informs, goes as it goes under no
/// word.
#[test]
fn a_run_started_on_a_word_states_it_beside_its_holdings() {
    let directory = scratch("word");
    let catalog = catalog();
    let peer = UdpSocket::bind("127.0.0.1:0").unwrap();
    let peer_addr = peer.local_addr().unwrap().to_string();
    let server = thread::spawn(move || {
        let mut request = [0u8; 64];
        let (_, from) = peer.recv_from(&mut request).unwrap();
        let mut reply = [0u8; 48];
        reply[0] = 0x24;
        reply[1] = 1;
        peer.send_to(&reply, from).unwrap();
    });
    let text = |written: &str| Text::from_bytes(written.as_bytes());
    let word = Word {
        said: text("$50 cap, go when ready"),
        at: text("2026-12-09T07:01Z"),
        given_in: text("the conversation in which the principal gave it"),
        bound: Bound {
            asset: Code {
                registry: text("asset"),
                code: text("USD"),
            },
            loss: PosQ::whole(PosMag::after(&Mag::from_u64(49))),
        },
        acting: vec![Holding {
            origin: text(NTP),
            credential: Opt::None,
        }],
    };
    let custodian = Custodian::open(
        &directory,
        &settings(64 << 20),
        run(),
        clock(),
        &catalog,
        &source(),
    )
    .unwrap();
    let stop = custodian.stop();
    let carried = {
        let mut carrying = carrying(&peer_addr, Duration::from_secs(5));
        carrying.word = Some(word.clone());
        thread::spawn(move || custodian.carry(carrying))
    };
    let instruction = an_ntp_read(&peer_addr, 1_000_000_000_000);
    Submitter::connect(&directory)
        .unwrap()
        .submit(INSTRUCTS_ON, &instruction)
        .unwrap();
    server.join().unwrap();
    wait_for(
        &directory,
        &catalog,
        &Came::Attempted { permitted: true },
        1,
    );
    stop.request("the test asks it to stop");
    carried.join().unwrap().unwrap();

    let (records, fold) = read_whole(&directory, &catalog);
    assert_eq!(count(&records, &Came::Word), 1);
    assert_eq!(count(&records, &Came::Attempted { permitted: true }), 1);
    let holding = first(&records, |_, came| *came == Came::Holding);
    let stated = first(&records, |_, came| *came == Came::Word);
    let opening = first(&records, |_, came| *came == Came::Opening);
    let tied = first(&records, |_, came| *came == Came::TiedEligible);
    assert!(holding < stated && stated < opening && opening < tied);
    assert!(fold.view().word() == Opt::Some { value: word });
    fs::remove_dir_all(&directory).unwrap();
}

/// A stop withholds every right the run's connections still hold and returns on its own, with the
/// fold behind by the hold: the peer holds the time server's owner in its first exchange, answering
/// only once the stop is asked for, while the desk's further reads are tied and their rights queue
/// behind it. The fold takes no record from the stop on, and the hold is far smaller than the
/// withholds still to be stated, so the stop returns only because the hold counts the appender
/// alone once the stop has begun. Every right has its use on the tape before the run's stop: the
/// one attempt, and each queued right withheld unsent, and no datagram reaches the peer after the
/// first, whatever the scheduler does, since the owner leaves its first exchange only after the
/// stop has begun.
#[test]
fn a_stop_withholds_every_right_still_held_and_returns_with_its_fold_behind_by_the_hold() {
    let directory = scratch("stop");
    let catalog = catalog();
    let peer = UdpSocket::bind("127.0.0.1:0").unwrap();
    let peer_addr = peer.local_addr().unwrap().to_string();
    let (first_came, first_datagram) = mpsc::channel();
    let (answer_now, answer) = mpsc::channel::<()>();
    let (finish_now, finish) = mpsc::channel::<()>();
    let server = thread::spawn(move || {
        let mut request = [0u8; 64];
        peer.set_read_timeout(Some(Duration::from_secs(10)))
            .unwrap();
        let (_, from) = peer
            .recv_from(&mut request)
            .expect("the first datagram came");
        first_came.send(()).unwrap();
        answer.recv().unwrap();
        let mut reply = [0u8; 48];
        reply[0] = 0x24;
        reply[1] = 1;
        peer.send_to(&reply, from).unwrap();
        // Every datagram that comes after the first, until the test is done.
        peer.set_read_timeout(Some(Duration::from_millis(50)))
            .unwrap();
        let mut after = 0;
        loop {
            if peer.recv_from(&mut request).is_ok() {
                after += 1;
            }
            if finish.try_recv().is_ok() {
                return after;
            }
        }
    });
    let custodian = Custodian::open(
        &directory,
        &settings(512),
        run(),
        clock(),
        &catalog,
        &source(),
    )
    .unwrap();
    let stop = custodian.stop();
    // The owner waits on its first exchange far longer than the test takes to ask for the stop.
    let carried = {
        let carrying = carrying(&peer_addr, Duration::from_secs(60));
        thread::spawn(move || custodian.carry(carrying))
    };
    let mut desk = Submitter::connect(&directory).unwrap();
    desk.submit(INSTRUCTS_ON, &an_ntp_read(&peer_addr, 1_000_000_000_000))
        .unwrap();
    first_datagram
        .recv_timeout(Duration::from_secs(10))
        .expect("no datagram came");
    let queued: usize = 6;
    for read in 1..=u64::try_from(queued).unwrap() {
        desk.submit(
            INSTRUCTS_ON,
            &an_ntp_read(&peer_addr, 1_000_000_000_000 + read),
        )
        .unwrap();
    }
    wait_for(&directory, &catalog, &Came::TiedEligible, 1 + queued);
    stop.request("the test asks it to stop");
    answer_now.send(()).unwrap();
    let asked = Instant::now();
    let (stopped, stops) = mpsc::channel();
    let joining = thread::spawn(move || stopped.send(carried.join().unwrap()).unwrap());
    stops
        .recv_timeout(Duration::from_secs(20))
        .expect("the stop waited on its own fold")
        .unwrap();
    joining.join().unwrap();
    assert!(asked.elapsed() < Duration::from_secs(20));
    finish_now.send(()).unwrap();
    assert_eq!(
        server.join().unwrap(),
        0,
        "a queued right was sent after the stop began"
    );

    let (records, _) = read_whole(&directory, &catalog);
    assert_eq!(count(&records, &Came::Attempted { permitted: true }), 1);
    assert_eq!(count(&records, &Came::Withheld { permitted: true }), queued);
    stopped_after_every_use(&records);
    fs::remove_dir_all(&directory).unwrap();
}

/// A run states its source right after its beginning, before anything else of its own: the program,
/// the source it was built from and what it reads by, so a read made of its tape can be recomputed
/// under the code that made it.
#[test]
fn a_run_states_its_source_right_after_it_begins() {
    let directory = scratch("source");
    let catalog = catalog();
    let custodian = Custodian::open(
        &directory,
        &settings(64 << 20),
        run(),
        clock(),
        &catalog,
        &source(),
    )
    .unwrap();
    custodian.close().unwrap();
    let (records, _) = read_whole(&directory, &catalog);
    assert!(matches!(records[0].0.what, What::Began(_)));
    assert!(matches!(
        &records[1].0.what,
        What::Stated { channel, bytes, .. } if channel == SOURCE && Source::of(bytes) == Ok(source())
    ));
    fs::remove_dir_all(&directory).unwrap();
}

/// A stop begins at its request, whatever the run's own thread is doing: here no thread carries the
/// run at all, and still, once the request returns, no write is entered on the run's streams.
/// Control: a request that only marks the run stopping and wakes its thread lets the write in.
#[test]
fn a_stop_begins_at_its_request_whatever_the_fold_s_thread_is_doing() {
    let directory = scratch("request");
    let catalog = catalog();
    let custodian = Custodian::open(
        &directory,
        &settings(64 << 20),
        run(),
        clock(),
        &catalog,
        &source(),
    )
    .unwrap();
    let stop = custodian.stop();
    let receipt = custodian.receipt();
    let at = (receipt.clock())();
    let stream = receipt
        .open(
            NTP,
            NTP_CHANNEL,
            codec::transport::ntp::TRANSPORT,
            "loopback",
            at,
        )
        .unwrap();
    drop(stream.enter().expect("a write is entered before the stop"));
    stop.request("the test asks it to stop");
    assert!(
        stream.enter().is_err(),
        "a write was entered after the stop was requested"
    );
    drop(stream);
    custodian.close().unwrap();
    // The stop's cause is on the tape, before the run says it stopped.
    let (records, _) = read_whole(&directory, &catalog);
    let said = first(&records, |record, _| {
        matches!(
            &record.what,
            What::Stated { channel, bytes, .. }
                if channel == STOPPING && bytes.as_slice() == b"the test asks it to stop"
        )
    });
    let stopped = first(&records, |record, _| {
        matches!(record.what, What::Stopped { .. })
    });
    assert!(said < stopped);
    fs::remove_dir_all(&directory).unwrap();
}

/// A clock that fails, as a defect would, when read on the thread of this name, saying so first.
fn failing_on(thread: String, failed: Arc<AtomicBool>) -> Clock {
    let ticks = Arc::new(AtomicU64::new(0));
    Arc::new(move || {
        if thread::current().name() == Some(thread.as_str()) {
            failed.store(true, Ordering::SeqCst);
            panic!("the clock fails on {thread}, as a defect would");
        }
        at_tick(ticks.fetch_add(1, Ordering::SeqCst))
    })
}

/// A run whose connection's owner fails holding a right does not say it stopped: saying so would
/// attest that every right it made has its use on the tape, and this one has none. The run abandons
/// its tape instead, which keeps the tie and leaves the act as a crash leaves it. Control: a stop
/// that ignores the owner's failure says the run stopped.
#[test]
fn a_run_whose_connection_s_owner_fails_does_not_say_it_stopped() {
    let directory = scratch("owner-fails");
    let catalog = catalog();
    let peer = UdpSocket::bind("127.0.0.1:0").unwrap();
    let peer_addr = peer.local_addr().unwrap().to_string();
    let failed = Arc::new(AtomicBool::new(false));
    let custodian = Custodian::open(
        &directory,
        &settings(64 << 20),
        run(),
        failing_on(ntp_owner(&peer_addr), failed.clone()),
        &catalog,
        &source(),
    )
    .unwrap();
    let stop = custodian.stop();
    let carried = {
        let carrying = carrying(&peer_addr, Duration::from_secs(5));
        thread::spawn(move || custodian.carry(carrying))
    };
    Submitter::connect(&directory)
        .unwrap()
        .submit(INSTRUCTS_ON, &an_ntp_read(&peer_addr, 1_000_000_000_000))
        .unwrap();
    let began = Instant::now();
    while !failed.load(Ordering::SeqCst) {
        assert!(
            began.elapsed() < Duration::from_secs(10),
            "the owner never took its right"
        );
        thread::sleep(Duration::from_millis(10));
    }
    stop.request("the test asks it to stop");
    let ended = carried.join().unwrap();
    assert!(
        matches!(ended, Err(Stopped::Abandoned { .. })),
        "the run said it stopped though an owner failed: {ended:?}"
    );
    let (records, _) = read_whole(&directory, &catalog);
    assert!(!records
        .iter()
        .any(|(record, _)| matches!(record.what, What::Stopped { .. })));
    assert_eq!(count(&records, &Came::TiedEligible), 1);
    assert_eq!(count(&records, &Came::Attempted { permitted: true }), 0);
    assert_eq!(count(&records, &Came::Withheld { permitted: true }), 0);
    fs::remove_dir_all(&directory).unwrap();
}

/// Where a clock holds the tape's writer, once the run's custody thread has stamped a tie.
#[derive(Default)]
struct Gate {
    state: Mutex<Gated>,
    changed: Condvar,
}

#[derive(Default)]
struct Gated {
    armed: bool,
    custody_stamped: bool,
    writer_held: bool,
    released: bool,
}

impl Gate {
    fn state(&self) -> std::sync::MutexGuard<'_, Gated> {
        self.state.lock().unwrap()
    }

    fn arm(&self) {
        self.state().armed = true;
    }

    fn release(&self) {
        self.state().released = true;
        self.changed.notify_all();
    }

    /// Wait until the writer is held, within ten seconds.
    fn until_writer_held(&self) {
        let began = Instant::now();
        let mut state = self.state();
        while !state.writer_held {
            assert!(
                began.elapsed() < Duration::from_secs(10),
                "the writer was never held"
            );
            state = self
                .changed
                .wait_timeout(state, Duration::from_millis(50))
                .unwrap()
                .0;
        }
    }
}

/// A clock that, once the gate is armed and the custody thread has read it to stamp a tie, holds
/// the tape's writer at its next reading (the mark the tie's sync waits for) until the gate is
/// released: so the tie is handed over, and made durable only after the test has asked for the
/// stop. The threads are known by the names the custodian and the tape give them.
fn gated(gate: Arc<Gate>) -> Clock {
    let ticks = Arc::new(AtomicU64::new(0));
    Arc::new(move || {
        let name = thread::current().name().map(str::to_owned);
        let mut state = gate.state();
        if state.armed && name.as_deref() == Some("custodian: custody") {
            state.custody_stamped = true;
        }
        if state.armed
            && state.custody_stamped
            && !state.released
            && name.as_deref() == Some("tape writer")
        {
            state.writer_held = true;
            gate.changed.notify_all();
            while !state.released {
                state = gate.changed.wait(state).unwrap();
            }
        }
        drop(state);
        at_tick(ticks.fetch_add(1, Ordering::SeqCst))
    })
}

/// A tie made durable while the run stops has its use before the run says it stopped: the tie is
/// handed over before the stop is asked for and made durable only after the fold's thread has
/// begun the stop, so its witness comes back to a fold that takes no more records in its loop. The
/// stop takes the records handed over, makes the tie's right, and withholds it. Control: a stop
/// that leaves such a witness unused says the run stopped with an eligible tie and no use.
#[test]
fn a_tie_made_durable_while_the_run_stops_has_its_use_before_the_stop() {
    let directory = scratch("durable-as-it-stops");
    let catalog = catalog();
    let peer = UdpSocket::bind("127.0.0.1:0").unwrap();
    let peer_addr = peer.local_addr().unwrap().to_string();
    let gate = Arc::new(Gate::default());
    let custodian = Custodian::open(
        &directory,
        &settings(64 << 20),
        run(),
        gated(gate.clone()),
        &catalog,
        &source(),
    )
    .unwrap();
    let stop = custodian.stop();
    let carried = {
        let carrying = carrying(&peer_addr, Duration::from_secs(5));
        thread::spawn(move || custodian.carry(carrying))
    };
    // The run's last statement before any tie is its connection's.
    wait_for(&directory, &catalog, &Came::Opening, 1);
    gate.arm();
    Submitter::connect(&directory)
        .unwrap()
        .submit(INSTRUCTS_ON, &an_ntp_read(&peer_addr, 1_000_000_000_000))
        .unwrap();
    gate.until_writer_held();
    stop.request("the test asks it to stop");
    // The fold's thread ends its loop and comes to wait on the custody thread, which waits on the
    // drive for the tie.
    thread::sleep(Duration::from_millis(200));
    gate.release();
    carried.join().unwrap().unwrap();
    let (records, _) = read_whole(&directory, &catalog);
    assert_eq!(count(&records, &Came::TiedEligible), 1);
    assert_eq!(
        count(&records, &Came::Withheld { permitted: true }),
        1,
        "a tie made durable while the run stopped has no use"
    );
    assert_eq!(count(&records, &Came::Attempted { permitted: true }), 0);
    stopped_after_every_use(&records);
    fs::remove_dir_all(&directory).unwrap();
}

/// A test's TLS peer: the roots that verify it, and its server's configuration.
struct TestCerts {
    trust: TrustStore,
    server: Arc<ServerConfig>,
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
        CertificateDer::from(leaf),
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
    }
}

/// A stop never waits on a peer that keeps sending: the run's HTTP owner has sent a read Kalshi's
/// catalog describes and stated its attempt, and reads an answer whose chunks a TLS peer trickles,
/// one every 50 ms, forever, each well within the connection's read timeout, so no timeout ever
/// ends the read. The stop shuts the connection's socket at its request, so the read returns, the
/// owner gives its stream up, and the run stops at once with the attempt and what arrived of the
/// answer on the tape. Control: a stop that does not shut sockets waits on the peer.
#[test]
fn a_stop_shuts_a_connection_whose_peer_keeps_sending() {
    let directory = scratch("trickle");
    let catalog = catalog();
    let read = recording::of(&catalog, "kalshi", false)
        .unwrap()
        .acts
        .into_iter()
        .find(|act| act.opens == Opens::Exchange)
        .expect("Kalshi's catalog describes a public read");
    let certs = test_certs("localhost");
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let address = listener.local_addr().unwrap().to_string();
    let server = {
        let config = certs.server.clone();
        thread::spawn(move || {
            let (tcp, _) = listener.accept().unwrap();
            let mut tls = StreamOwned::new(ServerConnection::new(config).unwrap(), tcp);
            let mut head = Vec::new();
            let mut chunk = [0u8; 4096];
            while codec::http1::head_end(&head).is_none() {
                let read = tls.read(&mut chunk).unwrap();
                if read == 0 {
                    return 0;
                }
                head.extend_from_slice(&chunk[..read]);
            }
            let answer = b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nTransfer-Encoding: chunked\r\n\r\n";
            if tls.write_all(answer).is_err() {
                return 0;
            }
            // A chunk every 50 ms until the socket fails, and for thirty seconds at most, so a
            // stop that waits on the peer fails the test rather than holding it forever.
            let mut chunks = 0;
            while chunks < 600 {
                if tls.write_all(b"1\r\n \r\n").is_err() || tls.flush().is_err() {
                    return chunks;
                }
                chunks += 1;
                thread::sleep(Duration::from_millis(50));
            }
            chunks
        })
    };
    let custodian = Custodian::open(
        &directory,
        &settings(64 << 20),
        run(),
        clock(),
        &catalog,
        &source(),
    )
    .unwrap();
    let stop = custodian.stop();
    let carried = {
        let channel = read.channel.clone();
        let carrying = Carrying {
            public: vec!["kalshi".to_owned()],
            ring: Ring::new(),
            connections: vec![Served {
                origin: "kalshi".to_owned(),
                channel,
                server: address.clone(),
                ordinal: 0,
                endpoint: Endpoint::Http {
                    connect: address.clone(),
                    server_name: "localhost".to_owned(),
                    host: "api.elections.kalshi.com".to_owned(),
                },
            }],
            trust: certs.trust.clone(),
            connect_timeout: Duration::from_secs(5),
            io_timeout: Duration::from_millis(300),
            tws: None,
            word: None,
            places: intake::recording::Carrying::of(&catalog).unwrap(),
        };
        thread::spawn(move || custodian.carry(carrying))
    };
    Submitter::connect(&directory)
        .unwrap()
        .submit(
            INSTRUCTS_ON,
            &an_instruction(
                "kalshi",
                &read.channel,
                &address,
                read.frame.clone(),
                1_000_000_000_000,
            ),
        )
        .unwrap();
    wait_for(
        &directory,
        &catalog,
        &Came::Attempted { permitted: true },
        1,
    );
    // The peer goes on sending past the read timeout several times over.
    thread::sleep(Duration::from_millis(1_000));
    stop.request("the test asks it to stop");
    let asked = Instant::now();
    let (stopped, stops) = mpsc::channel();
    let joining = thread::spawn(move || stopped.send(carried.join().unwrap()).unwrap());
    stops
        .recv_timeout(Duration::from_secs(10))
        .expect("the stop waited on a peer that keeps sending")
        .unwrap();
    joining.join().unwrap();
    assert!(asked.elapsed() < Duration::from_secs(2));
    let chunks = server.join().unwrap();
    assert!(
        chunks > 15,
        "the peer sent {chunks} chunks before its socket was shut"
    );

    let (records, _) = read_whole(&directory, &catalog);
    assert_eq!(count(&records, &Came::Attempted { permitted: true }), 1);
    let sent = first(&records, |record, _| {
        matches!(record.what, What::Sent { .. })
    });
    let What::Sent { stream, .. } = records[sent].0.what else {
        unreachable!("the record sought is a sent frame");
    };
    assert!(records.iter().any(
        |(record, _)| matches!(&record.what, What::Received { stream: on, .. } if *on == stream)
    ));
    stopped_after_every_use(&records);
    fs::remove_dir_all(&directory).unwrap();
}
