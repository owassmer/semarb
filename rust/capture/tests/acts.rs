//! A run carrying out its acts: each act the fold admits tied, the right made of the tie's witness
//! and the run's own fold, spent on the connection its act goes on, and its use stated; and the
//! run's stop, which withholds every right still held and states its use before the run says it
//! stopped, and never waits on the fold, which takes no record while the run stops.

use std::fs;
use std::net::UdpSocket;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{mpsc, Arc};
use std::thread;
use std::time::{Duration, Instant};

use capture::{Carrying, Custodian, Endpoint};
use codec::transport::ntp::SERVER_DATAGRAM;
use exact::evidence::BootClock;
use exact::instruct::{instruction_to, Claim, Deadline, Instruction, Intent, Standing};
use exact::num::Mag;
use exact::opt::Opt;
use exact::text::Text;
use exact::view::{Gave, Judged, Used, Verdict};
use intake::door::INSTRUCTS_ON;
use intake::fold::{Fold, Took};
use intake::statement;
use tape::directory::{Delivery, Reader};
use tape::receipt::{Clock, Settings};
use tape::record::{Digest, Record, Run, Stamp, What};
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

/// A clock that moves on by a microsecond each time it is read, on both of its readings.
fn clock() -> Clock {
    let ticks = Arc::new(AtomicU64::new(0));
    Arc::new(move || {
        let tick = ticks.fetch_add(1, Ordering::SeqCst);
        Stamp {
            wall_ns: 1_800_000_000_000_000_000 + tick * 1_000,
            monotonic_ns: 5_000_000 + tick * 1_000,
        }
    })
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

/// The desk's instruction to ask the time server for the time (the client's datagram, RFC 5905, as
/// codec reads it, under no key), resting on the law that a step which only informs, and which the
/// origin's terms charge nothing for, may be taken; to be committed by reading `last` of this test's
/// clock. Distinct deadlines make distinct instructions.
fn an_ntp_read(last: u64) -> Vec<u8> {
    let text = |written: &str| Text::from_bytes(written.as_bytes());
    let mut datagram = [0u8; 48];
    datagram[0] = 0x23;
    let frame =
        codec::project_grammar_node(codec::primary_sources::GRAMMAR_NTP_V4, &datagram).unwrap();
    let instruction = Instruction {
        follows: Opt::None,
        act: Intent {
            origin: text(NTP),
            channel: text(NTP_CHANNEL),
            credential: Opt::None,
            frame,
        },
        claim: Claim::Informs,
        deadline: Deadline {
            clock: BootClock {
                host: text("host"),
                boot: text("boot"),
                clock: text("a test's clock"),
            },
            last: Mag::from_u64(last),
        },
    };
    statement::bytes_of(&instruction_to(&instruction))
}

/// What a run carries in these tests: the time server's origin under no key, and its channel's
/// connection to the test's peer.
fn carrying(peer: String, io_timeout: Duration) -> Carrying {
    Carrying {
        public: vec![NTP.to_owned()],
        ring: Ring::new(),
        endpoint: Box::new(move |origin, channel| {
            (origin == NTP && channel == NTP_CHANNEL).then(|| Endpoint::Ntp {
                connect: peer.clone(),
            })
        }),
        trust: TrustStore::webpki_mozilla(),
        connect_timeout: Duration::from_secs(5),
        io_timeout,
        tws: None,
    }
}

/// What a record of the custodian's came to, as a reader of its tape folds it.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Came {
    Admitted,
    Holding,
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

/// A read the catalog describes goes through its sent unit and its reply: the run states the
/// scope it carries, ties the act the desk instructs, makes the right of the tie's witness and its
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
    let custodian =
        Custodian::open(&directory, &settings(64 << 20), run(), clock(), &catalog).unwrap();
    let stop = custodian.stop();
    let carried = {
        let carrying = carrying(peer_addr, Duration::from_secs(5));
        thread::spawn(move || custodian.carry(carrying))
    };
    let instruction = an_ntp_read(1_000_000_000_000);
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
    stop.request();
    carried.join().unwrap().unwrap();

    let (records, fold) = read_whole(&directory, &catalog);
    let count = |sought: &Came| records.iter().filter(|(_, came)| came == sought).count();
    assert_eq!(count(&Came::Holding), 1);
    assert_eq!(count(&Came::TiedEligible), 1);
    assert_eq!(count(&Came::Attempted { permitted: true }), 1);
    assert_eq!(count(&Came::Withheld { permitted: true }), 0);
    let act = fold
        .view()
        .act(&statement::identity(&instruction))
        .expect("the view keeps the act");
    assert!(act.standing() == Standing::Settled);
    let holding = first(&records, |_, came| *came == Came::Holding);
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
    assert!(holding < tied && admitted < tied && tied < sent && sent < used);
    assert!(sent < reply && used < stopped && reply < stopped);
    fs::remove_dir_all(&directory).unwrap();
}

/// A stop withholds every right the run's connections still hold and returns on its own, with the
/// fold behind by the hold: the peer never answers, so the time server's owner waits in its first
/// exchange while the desk's further reads are tied and their rights queue behind it; then the run
/// is asked to stop. Its fold takes no record from then, and the hold is far smaller than the
/// withholds still to be stated, so the stop returns only because the hold counts the appender
/// alone once the stop has begun. Every right has its use on the tape before the run's stop: the
/// one attempt, and each queued right withheld unsent.
#[test]
fn a_stop_withholds_every_right_still_held_and_returns_with_its_fold_behind_by_the_hold() {
    let directory = scratch("stop");
    let catalog = catalog();
    let peer = UdpSocket::bind("127.0.0.1:0").unwrap();
    peer.set_read_timeout(Some(Duration::from_millis(100)))
        .unwrap();
    let peer_addr = peer.local_addr().unwrap().to_string();
    let custodian = Custodian::open(&directory, &settings(512), run(), clock(), &catalog).unwrap();
    let stop = custodian.stop();
    let carried = {
        let carrying = carrying(peer_addr, Duration::from_secs(3));
        thread::spawn(move || custodian.carry(carrying))
    };
    let mut desk = Submitter::connect(&directory).unwrap();
    desk.submit(INSTRUCTS_ON, &an_ntp_read(1_000_000_000_000))
        .unwrap();
    // The first datagram reaches the peer, which never answers: the owner waits out its exchange.
    let mut request = [0u8; 64];
    let began = Instant::now();
    while peer.recv_from(&mut request).is_err() {
        assert!(
            began.elapsed() < Duration::from_secs(10),
            "no datagram came"
        );
    }
    let queued: usize = 6;
    for read in 1..=u64::try_from(queued).unwrap() {
        desk.submit(INSTRUCTS_ON, &an_ntp_read(1_000_000_000_000 + read))
            .unwrap();
    }
    wait_for(&directory, &catalog, &Came::TiedEligible, 1 + queued);
    stop.request();
    let asked = Instant::now();
    let (stopped, stops) = mpsc::channel();
    let joining = thread::spawn(move || stopped.send(carried.join().unwrap()).unwrap());
    stops
        .recv_timeout(Duration::from_secs(20))
        .expect("the stop waited on its own fold")
        .unwrap();
    joining.join().unwrap();
    assert!(asked.elapsed() < Duration::from_secs(20));
    assert!(
        peer.recv_from(&mut request).is_err(),
        "a queued right was sent after the stop began"
    );

    let (records, _) = read_whole(&directory, &catalog);
    let count = |sought: &Came| records.iter().filter(|(_, came)| came == sought).count();
    assert_eq!(count(&Came::Attempted { permitted: true }), 1);
    assert_eq!(count(&Came::Withheld { permitted: true }), queued);
    let stopped = first(&records, |record, _| {
        matches!(record.what, What::Stopped { .. })
    });
    let last_use = records
        .iter()
        .rposition(|(_, came)| matches!(came, Came::Attempted { .. } | Came::Withheld { .. }))
        .unwrap();
    assert!(last_use < stopped);
    assert_eq!(stopped, records.len() - 1);
    fs::remove_dir_all(&directory).unwrap();
}
