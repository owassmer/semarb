#[path = "tests/order_evidence.rs"]
pub(super) mod order_evidence;
#[path = "tests/revisions.rs"]
mod revisions;
use super::{follow, replay, Options, SampleOptions};
use intake::{bus::Publisher, Fold as Intake};
use view::encoding::Encoded as _;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    fs,
    path::{Path, PathBuf},
};
use tape::{
    clock::Stamp,
    record::{Direction, Record},
    retention::StorageClass,
    store::{TapeConfig, TapeReader, TapeWriter},
};

// Consecutive publisher listings with cited venue terms and governing documents,
// each with the subsequent independent settlement notice. No synthesized payout,
// market price, price path or synthetic clock ordering.
#[cfg(test)]
fn recording(path: &Path, with_terms: bool) -> Result<u64, Box<dyn std::error::Error>> {
    let w = TapeWriter::open(path, TapeConfig::unbounded())?;
    let rows: Vec<Value> = serde_json::from_str(include_str!("btc_pair.json"))?;
    let first_wall = rows[0]["receipt"]["recorded"].as_u64().unwrap();
    let mut offset = 0u64;
    if with_terms {
        intake::declarations::declare(&w, &["kalshi", "governing-document"]);
        offset += 2;
        let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join("rows/sources");
        let bundle = intake::provenance::load_scoped_bundle(&dir, |origin| origin == "kalshi")
            .map_err(|e| format!("load kalshi terms: {e}"))?;
        let batch: Vec<_> = bundle
            .frames
            .into_iter()
            .enumerate()
            .map(|(i, f)| {
                let t = first_wall - 1000 + u64::try_from(i).unwrap();
                (
                    Stamp {
                        wall_ns: t,
                        monotonic_ns: t,
                    },
                    Record::Frame {
                        stream_id: 1,
                        origin: f.origin,
                        channel: f.channel,
                        account: String::new(),
                        direction: Direction::In,
                        kind: 200,
                        payload: f.payload,
                    },
                    StorageClass::Permanent,
                )
            })
            .collect();
        offset += u64::try_from(batch.len()).unwrap();
        w.append_batch_stamped(batch)?;
    } else {
        intake::declarations::declare(&w, &["kalshi"]);
        offset += 1;
    }
    for row in rows {
        let receipt = &row["receipt"];
        let wall_ns = receipt["recorded"].as_u64().unwrap();
        let payload = row["body"].as_str().unwrap().as_bytes().to_vec();
        assert_eq!(
            format!("{:x}", Sha256::digest(&payload)),
            receipt["sha256"].as_str().unwrap()
        );
        w.append_batch_stamped(vec![(
            Stamp {
                wall_ns,
                monotonic_ns: wall_ns,
            },
            Record::Frame {
                stream_id: 1,
                origin: "kalshi".into(),
                channel: "rest/markets".into(),
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload,
            },
            StorageClass::Rolling,
        )])?;
    }
    w.close("completed")?;
    stored(path)?;
    Ok(offset)
}

/// The tape's ops store, written as capture or ops_archive writes one: every record folded once,
/// and each step published and stored. The label pass reads the tape's steps from it.
#[cfg(test)]
fn stored(tape: &Path) -> Result<(), Box<dyn std::error::Error>> {
    let mut reader = TapeReader::open(tape)?;
    let mut publisher = Publisher::new(Intake::with_blob_store(reader.blob_store()));
    let mut store = intake::ops::Store::open(tape, &[0x5a; 32])?;
    while let Some(env) = reader.read_next()? {
        let published = publisher.take(&env)?.ok_or("a whole fold steps on every receipt")?;
        store.append(
            &published,
            intake::ops::Counted::of(publisher.fold().count(), &published.step.receipt),
        )?;
    }
    store.flush()?;
    Ok(())
}

#[cfg(test)]
fn options(root: &Path, reader: &Path, run: &str, offset: u64) -> Options {
    Options {
        inspect: false,
        audit_recall: false,
        // Recall has its own controls (latent's memory tests, and the audit on the real tape); with
        // no recalled neighbours, these few steps code only what their rows' declared links state.
        architecture: latent::world::Architecture {
            neighbors: 0,
            ..latent::world::Architecture::default()
        },
        horizons: vec![1_000_000_000],
        tape: root.join("tape"),
        reader: reader.into(),
        prior: None,
        checkpoint: root.join("world.pack"),
        report: root.join(format!("{run}.json")),
        reads: Some(root.join(format!("{run}.reads"))),
        device: "flex".into(),
        through: (run == "train").then_some(offset + 1),
        end: Some(offset + 3),
        batch: 2,
        rates: latent::world::Rates::flat(0.00001),
        resume: None,
        rows: None,
        sample: None,
        readings: None,
        system_one: true,
        reader_dtype: latent::world::FloatDType::F32,
        source: super::stream::SourceMode::Auto,
        blobs: None,
        from_cut: None,
        start_wall_ns: None,
    }
}

/// The recorded Coinbase product, fee tier and opening BTC-USD depth, followed by controlled
/// changes one second apart. At the original spread the same immediate buy is issued three
/// times. First the bid ticks down, then the offer ticks up, then only bid size changes.
/// These are counterfactual depth labels, never venue reports of execution.
fn repeated_buy(path: &Path) -> Result<u64, Box<dyn std::error::Error>> {
    let first = repeated_buy_raw(path, 1_796_961_327_842_983_467, false)?;
    stored(path)?;
    Ok(first)
}

fn repeated_buy_raw(
    path: &Path,
    wall_base_ns: u64,
    with_began: bool,
) -> Result<u64, Box<dyn std::error::Error>> {
    let w = TapeWriter::open(path, TapeConfig::unbounded())?;
    let mut seq_offset: u64 = 0;
    if with_began {
        let began_ns = wall_base_ns
            .checked_sub(10_000_000_000)
            .ok_or("began timestamp underflow")?;
        w.append_batch_stamped(vec![(
            Stamp {
                wall_ns: began_ns,
                monotonic_ns: began_ns,
            },
            Record::Began {
                run_id: wall_base_ns,
                monotonic_clock: "step2-test".into(),
                binary_sha256: [0u8; 32],
            },
            StorageClass::Permanent,
        )])?;
        seq_offset = 1;
    }
    intake::declarations::declare(&w, &["coinbase"]);
    let rows = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows");
    let bundle =
        intake::provenance::load_scoped_bundle(&rows.join("sources"), |o| o == "coinbase")?;
    let mut frames: Vec<_> = bundle
        .frames
        .into_iter()
        .map(|f| (f.origin, f.channel, String::new(), f.payload))
        .collect();
    let base = rows.join("evidence/fixtures/coinbase");
    for (channel, account, file) in [
        ("rest/product", "", "rest_product_spot.json"),
        (
            "rest/transaction_summary",
            "account",
            "account/rest_transaction_summary.json",
        ),
    ] {
        let frame: Value = serde_json::from_slice(&fs::read(base.join(file))?)?;
        frames.push((
            "coinbase".into(),
            channel.into(),
            account.into(),
            serde_json::to_vec(&frame["payload"])?,
        ));
    }
    let first = seq_offset + 1 + u64::try_from(frames.len())?;
    let snapshot = fs::read(base.join("ws_l2_snapshot_spot.json"))?;
    let open: Value = serde_json::from_slice(&snapshot)?;
    let levels = &open["events"][0]["updates"];
    let bid = levels[0]["new_quantity"]
        .as_str()
        .ok_or("opening bid size")?;
    let ask = levels[1]["new_quantity"]
        .as_str()
        .ok_or("opening offer size")?;
    let mut sequence = open["sequence_num"].as_u64().ok_or("opening sequence")?;
    let mut books = vec![snapshot];
    for (side, old, new, qty) in [
        ("bid", "46517.36", "46517.35", bid),
        ("bid", "46517.35", "46517.36", bid),
        ("offer", "46517.37", "46517.38", ask),
        ("offer", "46517.38", "46517.37", ask),
        ("bid", "46517.36", "46517.36", "0.00446768"),
    ] {
        sequence += 1;
        let mut changes = Vec::new();
        if old != new {
            changes.push(serde_json::json!({"side":side,"price_level":old,"new_quantity":"0"}));
        }
        changes.push(serde_json::json!({"side":side,"price_level":new,"new_quantity":qty}));
        books.push(serde_json::to_vec(&serde_json::json!({
            "channel":"l2_data","sequence_num":sequence,
            "events":[{"type":"update","product_id":"BTC-USD","updates":changes}]
        }))?);
    }
    frames.extend(
        books
            .into_iter()
            .map(|body| ("coinbase".into(), "ws/advanced".into(), String::new(), body)),
    );
    for (i, (origin, channel, account, payload)) in frames.into_iter().enumerate() {
        let seq = seq_offset + u64::try_from(i)? + 1;
        let book = seq >= first;
        let wall_ns = wall_base_ns + seq * 1_000_000_000 - first * 1_000_000_000;
        w.append_batch_stamped(vec![(
            Stamp {
                wall_ns,
                monotonic_ns: wall_ns,
            },
            Record::Frame {
                stream_id: 1,
                origin,
                channel,
                account,
                direction: Direction::In,
                kind: if book { 1 } else { 200 },
                payload,
            },
            if book {
                StorageClass::Rolling
            } else {
                StorageClass::Permanent
            },
        )])?;
    }
    w.close("completed")?;
    Ok(first)
}

#[test]
fn conditional_benchmarks_use_only_marks_known_at_issue() -> Result<(), Box<dyn std::error::Error>>
{
    use exact::schema::Side;
    use latent::world::{
        dataset::{Reader, Reference},
        Basis, Measure, Target,
    };
    let reader = PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
    let root = std::env::temp_dir().join(format!("markout-{}", tape::clock::now().monotonic_ns));
    fs::create_dir(&root)?;
    let first = repeated_buy(&root.join("tape"))?;
    let mut write = options(&root, &reader, "rows", first);
    write.system_one = false;
    write.end = Some(first + 5);
    write.reads = None;
    write.rows = Some((root.join("set"), 1));
    replay::run(write)?;
    let report: Value = serde_json::from_slice(&fs::read(root.join("rows.json"))?)?;
    assert_eq!(report["decode_errors"], 0);
    // The two one-tick changes per side survive even if the absolute
    // prices round to the same model input.
    let census = super::census_report(&root.join("set"))?;
    for side in ["bid", "ask"] {
        let counts = &census["kinds"][format!("coinbase:{side}:1000000000")];
        assert_eq!(counts["quoted"], 5);
        assert_eq!(counts["at_quote"], 3);
    }
    let set = Reader::open(&root.join("set"))?;
    assert_eq!(set.boundary(0)?.through, first + 1);
    let (mut fills, mut bids, mut asks) = (Vec::new(), Vec::new(), Vec::new());
    for segment in 0..set.extent().segments {
        for row in set.segment(segment)? {
            let query = match &row.example.target {
                Target::Scalar { query, .. } | Target::Fill { query, .. } => query,
                Target::Native { .. } | Target::Reading(_) | Target::Decision(_) => continue,
            };
            if !query
                .action
                .as_ref()
                .is_some_and(|a| a.side == Side::Buy && a.basis == Basis::Displayed)
                || ![first, first + 2, first + 4].contains(&query.observation.cut)
            {
                continue;
            }
            assert_eq!(row.example.usable, query.observation.cut + 1);
            match query.measure {
                Measure::Fill => fills.push(row.table),
                Measure::BidGiven { fraction } => bids.push((fraction, row.table)),
                Measure::AskGiven { fraction } => asks.push((fraction, row.table)),
                Measure::Bid
                | Measure::Ask
                | Measure::Entry
                | Measure::Exit
                | Measure::Print
                | Measure::Settlement => return Err("unexpected counterfactual read".into()),
            }
        }
    }
    assert_eq!(
        fills,
        [
            None,
            Some(Reference::Fill {
                fraction: 1.,
                labels: 1,
                filled: 1,
                whole: 1
            }),
            Some(Reference::Fill {
                fraction: 0.5,
                labels: 2,
                filled: 1,
                whole: 1
            }),
        ]
    );
    for (side, steps) in [(bids, -1.), (asks, 0.)] {
        // The second buy misses, so its mark neither uses nor changes the full-fill forecast.
        assert_eq!(
            side,
            [
                (1., None),
                (0., None),
                (1., Some(Reference::Price { steps, labels: 1 }))
            ]
        );
    }
    // Select the first segment through the same interface as a fit on a saved set.
    let args = [
        "--rows".into(), root.join("set").display().to_string(),
        "--reader".into(), reader.display().to_string(),
        "--checkpoint".into(), root.join("fit.pack").display().to_string(),
        "--report".into(), root.join("fit.json").display().to_string(),
        "--train-segments".into(), "1".into(),
        "--neighbors".into(), "0".into(),
        "--batch".into(), "32".into(),
        "--head-rate".into(), "0.00001".into(),
        "--warmup".into(), "0".into(),
    ];
    super::fit::run(super::fit::FitOptions::parse(args.into_iter())?)?;
    let fitted: Value = serde_json::from_slice(&fs::read(root.join("fit.json"))?)?;
    // Independently warm the table from the beginning and resume the fitted
    // weights at their own cut. Replaying must recover the same denominators
    // and reference errors, including the first mark inside the training prefix.
    let mut resumed = options(&root, &reader, "resumed", first);
    resumed.end = Some(first + 5);
    resumed.checkpoint = root.join("fit.pack");
    resumed.system_one = false;
    replay::run(resumed)?;
    let replayed: Value = serde_json::from_slice(&fs::read(root.join("resumed.json"))?)?;
    for scores in [&fitted["test"], &replayed["test"]] {
        let fills = &scores["coinbase:fill:1000000000:Displayed:Buy"]["fill"];
        // The table calls the miss certain to fill, then puts half on the subsequent fill.
        // The other held-out buy had a different limit and no comparable prior order.
        for measure in ["any", "whole", "fraction"] {
            let paired = &fills[measure]["paired"];
            assert_eq!(paired["n"], 2, "{measure}");
            assert_eq!(paired["reference_sse"], 1.25, "{measure}");
        }
        // The last buy sees both sides unchanged. Its full-fill table predicted (-1, 0).
        for (kind, pairs, sse) in [
            ("bid_given_empty", 0, 0.),
            ("bid_given_full", 1, 1.),
            ("ask_given_empty", 0, 0.),
            ("ask_given_full", 1, 0.),
        ] {
            let score = &scores[format!("coinbase:{kind}:1000000000:Displayed:Buy")];
            assert_eq!(score["price"]["table"]["n"], pairs, "{kind}");
            assert_eq!(score["price"]["table"]["reference_sse"], sse, "{kind}");
        }
    }
    fs::remove_dir_all(root)?;
    Ok(())
}

/// A run without System One writes the panel's labels exactly as a run with it does: System One
/// states the joint labels and the lessons, and nothing else of the run reads it. The run without
/// it teaches no lesson and states no System One census.
#[test]
fn a_run_without_system_one_writes_the_panels_labels_alike() -> Result<(), Box<dyn std::error::Error>> {
    use latent::world::{dataset, Target};
    let reader = PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
    let root = std::env::temp_dir().join(format!("system-one-{}", tape::clock::now().monotonic_ns));
    fs::create_dir(&root)?;
    let offset = recording(&root.join("tape"), true)?;
    type Labelled = (Vec<String>, u64, Value);
    let labelled = |system_one: bool| -> Result<Labelled, Box<dyn std::error::Error>> {
        let name = if system_one { "with" } else { "without" };
        let mut run = options(&root, &reader, name, offset);
        run.reads = None;
        run.checkpoint = PathBuf::new();
        run.rows = Some((root.join(name), 1));
        run.system_one = system_one;
        replay::run(run)?;
        let report: Value = serde_json::from_slice(&fs::read(root.join(format!("{name}.json")))?)?;
        let set = dataset::Reader::open(&root.join(name))?;
        let (mut labels, mut taught) = (Vec::new(), 0);
        for segment in 0..set.extent().segments {
            for row in set.segment(segment)? {
                let usable = row.example.usable;
                match &row.example.target {
                    Target::Scalar { query, value, .. } => labels.push(format!(
                        "{} at {} usable {usable}: {}",
                        super::score::label(query),
                        query.observation.cut,
                        value.to_bits()
                    )),
                    Target::Fill { query, outcome } => {
                        let summary = match outcome {
                            latent::world::FillObservation::Observed { filled } => format!(
                                "filled {}",
                                filled.compare(&exact::num::Q::zero()) == exact::num::Cmp::Greater
                            ),
                            latent::world::FillObservation::RightCensoredEmpty { elapsed_ns } => {
                                format!("rc_empty {elapsed_ns}")
                            }
                            latent::world::FillObservation::RightCensoredPartial {
                                elapsed_ns,
                                ..
                            } => format!("rc_partial {elapsed_ns}"),
                            latent::world::FillObservation::Interval {
                                lo_ns,
                                hi_ns,
                                whole,
                            } => format!("interval {lo_ns}..{hi_ns} {whole}"),
                        };
                        labels.push(format!(
                            "{} at {} usable {usable}: {summary}",
                            super::score::label(query),
                            query.observation.cut,
                        ));
                    }
                    Target::Reading(_) | Target::Native { .. } => taught += 1,
                    Target::Decision(_) => return Err("a decision this recording does not hold".into()),
                }
            }
        }
        Ok((labels, taught, report))
    };
    let (with, _, _) = labelled(true)?;
    let (without, taught, report) = labelled(false)?;
    assert!(!with.is_empty(), "the panel labels this recording");
    assert_eq!(with, without, "the panel's labels, alike");
    assert_eq!(taught, 0, "no lesson and no joint label without System One");
    assert_eq!(report["system_one"], serde_json::json!({}));
    fs::remove_dir_all(&root)?;
    Ok(())
}
/// The readings a sweep keeps are the readings a pass looks for. On a recording whose texts are
/// all passages its declarations state inline (no governing documents), a pass with recall, which
/// codes every subject it tracks, reads and keeps every text it codes; a sweep of the recording's
/// declarations into another store keeps each of those readings, under the same coder's digest;
/// and a pass after the sweep reads none and finds every one.
#[test]
fn a_pass_after_a_sweep_reads_none_of_the_declarations_texts() -> Result<(), Box<dyn std::error::Error>> {
    use std::collections::BTreeSet;
    let reader = PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
    let root = std::env::temp_dir().join(format!("sweep-{}", tape::clock::now().monotonic_ns));
    fs::create_dir(&root)?;
    let offset = recording(&root.join("tape"), false)?;
    // Every reading a store holds, by its coder's digest and its tokens' digest.
    let kept = |store: &Path| -> Result<BTreeSet<(String, String)>, Box<dyn std::error::Error>> {
        let name = |p: &Path| p.file_name().map(|n| n.to_string_lossy().into_owned());
        let mut held = BTreeSet::new();
        for coder in fs::read_dir(store)? {
            let coder = coder?.path();
            for shard in fs::read_dir(&coder)? {
                let shard = shard?.path();
                for file in fs::read_dir(&shard)? {
                    if let (Some(c), Some(d), Some(f)) = (name(&coder), name(&shard), name(&file?.path())) {
                        held.insert((c, format!("{d}{f}")));
                    }
                }
            }
        }
        Ok(held)
    };
    let pass = |name: &str, readings: &Path| -> Result<Value, Box<dyn std::error::Error>> {
        let mut run = options(&root, &reader, name, offset);
        run.architecture = latent::world::Architecture::default();
        run.reads = None;
        run.checkpoint = PathBuf::new();
        run.rows = Some((root.join(name), 1));
        run.end = None;
        run.readings = Some(readings.to_path_buf());
        replay::run(run)?;
        Ok(serde_json::from_slice(&fs::read(root.join(format!("{name}.json")))?)?)
    };
    let alone = pass("alone", &root.join("readings-alone"))?;
    let read_alone = kept(&root.join("readings-alone"))?;
    assert!(!read_alone.is_empty(), "the pass codes texts");
    assert_eq!(alone["recall"]["readings_found"], serde_json::json!(0));
    super::texts::run(super::texts::TextsOptions {
        tapes: vec![root.join("tape")],
        through: None,
        reader: reader.clone(),
        readings: root.join("readings-swept"),
        report: root.join("texts.json"),
        device: "flex".into(),
        reader_dtype: latent::world::FloatDType::F32,
        source: super::stream::SourceMode::Auto,
        blobs: None,
        architecture: latent::world::Architecture::default(),
    })?;
    let swept = kept(&root.join("readings-swept"))?;
    assert!(read_alone.is_subset(&swept), "the sweep keeps every reading a pass makes");
    let after = pass("after", &root.join("readings-swept"))?;
    assert_eq!(after["recall"]["readings_read"], serde_json::json!(0), "a pass after the sweep reads nothing");
    assert_eq!(after["recall"]["readings_found"], alone["recall"]["readings_read"]);
    assert_eq!(kept(&root.join("readings-swept"))?, swept, "and keeps nothing new");
    fs::remove_dir_all(&root)?;
    Ok(())
}
/// A declaration this build cannot read stops the run at its cut, with its reason, and does not
/// run on with no venue terms for its origin. The declaration is IBKR's as release 64fc5d55
/// recorded it (codec's fixture), stated as written in a declaration grammar later than this
/// build's: this build reads a declaration through the changes its grammar does not carry, and
/// refuses one naming a change it does not state (`codec::superseded`).
#[test]
fn a_declaration_this_build_cannot_read_stops_the_run() -> Result<(), Box<dyn std::error::Error>> {
    let reader = PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
    let root = std::env::temp_dir().join(format!("unreadable-{}", tape::clock::now().monotonic_ns));
    fs::create_dir(&root)?;
    let w = TapeWriter::open(&root.join("tape"), TapeConfig::unbounded())?;
    let mut recorded: Value = serde_json::from_slice(include_bytes!(
        "../../../../codec/tests/fixtures/declarations/ibkr_64fc5d55.json"
    ))?;
    recorded[intake::superseded::STATEMENT] = serde_json::json!(["a-later-change"]);
    let recorded = serde_json::to_vec(&recorded)?;
    w.append_batch_stamped(vec![(
        Stamp {
            wall_ns: 1,
            monotonic_ns: 1,
        },
        Record::Frame {
            stream_id: 1,
            origin: "ibkr".into(),
            channel: intake::DECLARATIONS.into(),
            account: String::new(),
            direction: Direction::In,
            kind: 200,
            payload: recorded,
        },
        StorageClass::Permanent,
    )])?;
    w.close("completed")?;
    stored(&root.join("tape"))?;
    let mut write = options(&root, &reader, "rows", 0);
    write.reads = None;
    write.checkpoint = PathBuf::new();
    write.rows = Some((root.join("set"), 1));
    write.end = Some(0);
    let Err(refused) = replay::run(write) else {
        return Err("a run past a declaration it cannot read".into());
    };
    let stated: Vec<&str> = refused.splitn(4, ": ").take(3).collect();
    assert_eq!(
        stated,
        ["cut 0", "a declaration this build cannot read", "ibkr/venue/terms"],
        "{refused}"
    );
    fs::remove_dir_all(&root)?;
    Ok(())
}
#[test]
fn chronology_and_launcher() {
    let args = |through: &str, end: &str| {
        Options::parse(
            [
                "train",
                "--tape",
                "p",
                "--reader",
                "r",
                "--report",
                "x",
                "--checkpoint",
                "s",
                "--train-through",
                through,
                "--score-through",
                end,
            ]
            .map(String::from)
            .into_iter(),
        )
    };
    assert!(args("2", "2").is_err());
    assert!(args("2", "1").is_err());
    assert!(args("2", "3").is_ok());
    // Only a set of examples reads to the tape's end: a run that trains states its cuts.
    assert!(args("2", "end").is_err());
    let examples = |extra: &[&str]| {
        let mut words: Vec<String> = [
            "examples", "--tape", "p", "--reader", "r", "--report", "x", "--rows", "set",
            "--score-through", "end",
        ]
        .map(String::from)
        .to_vec();
        words.extend(extra.iter().map(|w| String::from(*w)));
        Options::parse(words.into_iter())
    };
    let parsed = examples(&["--readings", "kept"]).expect("examples to the tape's end, keeping readings");
    assert_eq!(parsed.end, None);
    assert_eq!(parsed.readings, Some(PathBuf::from("kept")));
    // A run that trains changes its coder every step, so it keeps no readings.
    let mut training: Vec<String> = [
        "train", "--tape", "p", "--reader", "r", "--report", "x", "--checkpoint", "s",
        "--train-through", "2", "--score-through", "3", "--readings", "kept",
    ]
    .map(String::from)
    .to_vec();
    assert!(Options::parse(training.drain(..)).is_err());
}
#[test]
fn preflight_real_notices_never_updates_or_publishes() -> Result<(), Box<dyn std::error::Error>> {
    let reader = PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
    let root = std::env::temp_dir().join(format!("audit-{}", tape::clock::now().monotonic_ns));
    fs::create_dir(&root)?;
    let offset = recording(&root.join("tape"), true)?;
    let mut audit = options(&root, &reader, "audit", offset);
    audit.inspect = true;
    audit.through = audit.end;
    audit.reads = None;
    replay::run(audit)?;
    let report: Value = serde_json::from_slice(&fs::read(root.join("audit.json"))?)?;
    for field in [
        "steps",
        "training_examples",
        "issued_to_file",
        "decode_errors",
        "economic_decisions",
    ] {
        assert_eq!(report[field], 0, "{field}");
    }
    assert_eq!(report["differentiated"], 2);
    assert_eq!(report["backward_passes"], 1);
    assert_eq!(report["reader_gradient_batches"], 1);
    assert!(report["grad_norm_last"].as_f64().unwrap() > 0.0);
    assert_eq!(
        report["learned_timescales_s"].as_array().unwrap().len(),
        latent::world::Architecture::default().scales
    );
    assert_eq!(
        report["learned_tail_df"].as_array().unwrap().len(),
        latent::world::MEASURES
    );
    assert!(report["checkpoint_sha256"].is_null());
    assert!(!root.join("world.pack").exists());
    assert!(!root.join("audit.reads").exists());
    // Adversarial control: missing venue terms must surface as a compiler refusal, never
    // silently invent a scale from a parameter name or constant 1.0.
    let uncompiled = root.join("uncompiled");
    fs::create_dir(&uncompiled)?;
    let missing_offset = recording(&uncompiled.join("tape"), false)?;
    let mut missing = options(&uncompiled, &reader, "missing", missing_offset);
    missing.inspect = true;
    missing.through = missing.end;
    missing.reads = None;
    replay::run(missing)?;
    let missing_report: Value =
        serde_json::from_slice(&fs::read(uncompiled.join("missing.json"))?)?;
    assert_eq!(missing_report["differentiated"], 0);
    assert!(!missing_report["support_errors"]
        .as_object()
        .unwrap()
        .is_empty());
    fs::remove_dir_all(root)?;
    Ok(())
}
/// Training steps on the observed events of the prefix with no comparison against holding in it
/// (ACCEPTANCE E1): the same recording the preflight differentiates is learned from, the reader
/// with it, and the step is checkpointed.
#[test]
fn training_steps_on_observed_events_without_a_decision_comparison(
) -> Result<(), Box<dyn std::error::Error>> {
    let reader = PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
    let root = std::env::temp_dir().join(format!("learn-{}", tape::clock::now().monotonic_ns));
    fs::create_dir(&root)?;
    let offset = recording(&root.join("tape"), true)?;
    let mut learn = options(&root, &reader, "learn", offset);
    learn.through = learn.end;
    learn.reads = None;
    replay::run(learn)?;
    let report: Value = serde_json::from_slice(&fs::read(root.join("learn.json"))?)?;
    assert_eq!(report["economic_decisions"], 0);
    assert_eq!(report["steps"], 1);
    assert_eq!(report["training_examples"], 2);
    assert_eq!(report["reader_gradient_batches"], 1);
    assert!(report["grad_norm_last"].as_f64().is_some_and(|g| g > 0.0));
    assert!(report["checkpoint_sha256"]
        .as_array()
        .is_some_and(|digest| !digest.is_empty()));
    assert!(root.join("world.pack").exists());
    fs::remove_dir_all(root)?;
    Ok(())
}
/// `examples` writes every label the recording matures as a row, and trains on none: the set
/// holds exactly the labels a preflight of the same recording counts and differentiates, it
/// says it is complete through the cut read, and a step takes its rows as it takes the fold's.
#[test]
fn examples_writes_every_matured_label_as_a_row_a_step_takes(
) -> Result<(), Box<dyn std::error::Error>> {
    use latent::world::{dataset, Target, Trainer};
    let reader = PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
    let root = std::env::temp_dir().join(format!("rows-{}", tape::clock::now().monotonic_ns));
    fs::create_dir(&root)?;
    let offset = recording(&root.join("tape"), true)?;
    let mut audit = options(&root, &reader, "audit", offset);
    audit.inspect = true;
    audit.through = audit.end;
    audit.reads = None;
    let end = audit.end.ok_or("an end cut")?;
    replay::run(audit)?;
    let audited: Value = serde_json::from_slice(&fs::read(root.join("audit.json"))?)?;

    let mut write = options(&root, &reader, "rows", offset);
    write.reads = None;
    write.checkpoint = PathBuf::new();
    write.rows = Some((root.join("set"), 1));
    let architecture = write.architecture;
    replay::run(write)?;
    let report: Value = serde_json::from_slice(&fs::read(root.join("rows.json"))?)?;
    for field in ["steps", "training_examples", "predictions", "issued_to_file"] {
        assert_eq!(report[field], 0, "{field}");
    }
    assert!(report["checkpoint_sha256"].is_null());
    assert_eq!(report["targets"], audited["targets"]);
    assert_eq!(report["lessons"], audited["lessons"]);
    let segments = report["rows"][0].as_u64().unwrap();
    assert_eq!(report["rows"][1], 2);

    let set = dataset::Reader::open(&root.join("set"))?;
    assert_eq!(
        set.extent(),
        &dataset::Extent {
            segments,
            rows: 2,
            complete: Some(end)
        }
    );
    // Its last segment ends where the recording was read through.
    assert_eq!(set.boundary(segments - 1)?.through, end);
    assert_eq!(set.origin().checkpoint, None);
    assert_eq!(set.origin().through, None);
    let mut examples = Vec::new();
    let mut kinds = std::collections::BTreeMap::<String, u64>::new();
    for segment in 0..segments {
        for row in set.segment(segment)? {
            let kind = match &row.example.target {
                Target::Scalar { query, .. } | Target::Fill { query, .. } => {
                    super::score::label(query)
                }
                Target::Reading(lesson) => lesson.choice.task.clone(),
                Target::Native { .. } | Target::Decision(_) => {
                    panic!("a target this recording does not teach")
                }
            };
            *kinds.entry(kind).or_default() += 1;
            assert!(row.example.usable <= end);
            examples.push(row.example);
        }
    }
    let mut counted = std::collections::BTreeMap::<String, u64>::new();
    for field in ["targets", "lessons"] {
        for (kind, n) in audited[field].as_object().unwrap() {
            *counted.entry(kind.clone()).or_default() += n.as_u64().unwrap();
        }
    }
    assert_eq!(kinds, counted);
    assert_eq!(audited["differentiated"], 2);
    // The rows, read back from disk, are examples the step takes: the same two the preflight
    // differentiated in the fold's own loop.
    let trainer = Trainer::new(&reader, latent::world::device("flex")?, architecture)?;
    let stats = trainer.inspect(end, &examples)?;
    assert_eq!(stats.examples, 2);
    assert!(stats.loss.is_finite());
    assert!(stats.grad_norm > 0.0);
    assert!(stats.reader_updated);
    // And `set` reads it whole.
    super::census(&root.join("set"))?;
    // `fit` on the whole set takes the step a training replay of the recording takes, and its
    // checkpoint is bound to the recording as that replay's is: the same cut, the same digest
    // of the recording through it.
    let mut learn = options(&root, &reader, "learn", offset);
    learn.through = learn.end;
    learn.reads = None;
    replay::run(learn)?;
    let learned: Value = serde_json::from_slice(&fs::read(root.join("learn.json"))?)?;
    super::fit::run(super::fit::FitOptions {
        rows: vec![root.join("set")],
        reader: reader.clone(),
        checkpoint: root.join("fit.pack"),
        report: root.join("fit.json"),
        device: "flex".into(),
        reader_dtype: latent::world::FloatDType::F32,
        train: super::fit::Split::Segments(segments),
        readings: None,
        epochs: 1,
        batch: 2,
        rates: latent::world::Rates::flat(0.00001),
        resume: None,
        architecture,
    })?;
    let fitted: Value = serde_json::from_slice(&fs::read(root.join("fit.json"))?)?;
    for field in [
        "steps",
        "training_examples",
        "reader_gradient_batches",
        "trained_through",
        "prefix_sha256",
        "parameters",
    ] {
        assert_eq!(fitted[field], learned[field], "{field}");
    }
    assert_eq!(fitted["steps"], 1);
    assert_eq!(fitted["trained_through"], end);
    assert_eq!(fitted["predictions"], 0);
    assert!(root.join("fit.pack").exists());
    assert_eq!(fitted["fit"]["reader"], "taught");
    // At a reader rate of zero the reader and its pooling are fixed: the step teaches neither and
    // takes each text's reading from one coder of their weights, kept under `readings`, so the next
    // fixed fit of the same weights reads no text and finds every reading the first read.
    let readings = root.join("readings");
    let fit_fixed = |name: &str| -> Result<Value, Box<dyn std::error::Error>> {
        super::fit::run(super::fit::FitOptions {
            rows: vec![root.join("set")],
            reader: reader.clone(),
            checkpoint: root.join(format!("{name}.pack")),
            report: root.join(format!("{name}.json")),
            device: "flex".into(),
            reader_dtype: latent::world::FloatDType::F32,
            train: super::fit::Split::Segments(segments),
            readings: Some(readings.clone()),
            epochs: 1,
            batch: 2,
            rates: latent::world::Rates {
                reader: 0.,
                heads: 0.0003,
                warmup: 0,
                clip: Some(1.),
                weight_decay: 0.0,
                min_heads: 0.0003,
                total_steps: None,
            },
            resume: None,
            architecture,
        })?;
        Ok(serde_json::from_slice(&fs::read(root.join(format!("{name}.json")))?)?)
    };
    let first = fit_fixed("fixed")?;
    assert_eq!(first["steps"], 1);
    assert_eq!(first["trained_through"], end);
    assert_eq!(first["reader_gradient_batches"], 0, "a fixed reader takes no gradient");
    assert_eq!(first["fit"]["reader"], "fixed");
    let read = first["fit"]["readings_read"].as_u64().ok_or("the readings read")?;
    assert!(read > 0, "the first fixed fit reads each of its texts once");
    assert_eq!(first["fit"]["readings_found"], 0);
    let second = fit_fixed("fixed-again")?;
    assert_eq!(second["fit"]["readings_read"], 0, "the next reads none");
    assert_eq!(second["fit"]["readings_found"], read, "and finds every reading the first read");
    assert_eq!(second["readings"], first["readings"], "under the same coder");
    // Training on more segments than the set holds is refused.
    assert!(super::fit::run(super::fit::FitOptions {
        rows: vec![root.join("set")],
        reader: reader.clone(),
        checkpoint: root.join("past.pack"),
        report: root.join("past.json"),
        device: "flex".into(),
        reader_dtype: latent::world::FloatDType::F32,
        train: super::fit::Split::Segments(segments + 1),
        readings: None,
        epochs: 1,
        batch: 2,
        rates: latent::world::Rates::flat(0.00001),
        resume: None,
        architecture,
    })
    .is_err());
    // A set is written once: a second run on its directory is refused before it reads a frame.
    let mut again = options(&root, &reader, "again", offset);
    again.reads = None;
    again.checkpoint = PathBuf::new();
    again.rows = Some((root.join("set"), 1));
    assert!(replay::run(again).is_err());
    fs::remove_dir_all(root)?;
    Ok(())
}
#[test]
#[ignore = "requires a previously fitted checkpoint from the recorded pair; never trains"]
fn replay_held_out_notice() -> Result<(), Box<dyn std::error::Error>> {
    let reader = PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
    let root = std::env::temp_dir().join(format!("state-{}", tape::clock::now().monotonic_ns));
    fs::create_dir(&root)?;
    let offset = recording(&root.join("tape"), true)?;
    let checkpoint = std::env::var("SEMARB_TEST_MODEL")?;
    fs::copy(checkpoint, root.join("world.pack"))?;
    replay::run(options(&root, &reader, "first", offset))?;
    let report: Value = serde_json::from_slice(&fs::read(root.join("first.json"))?)?;
    assert_eq!(report["steps"], 1);
    assert_eq!(report["training_examples"], 0);
    assert_eq!(report["decode_errors"], 0);
    assert_eq!(report["test"]["kalshi:listing_fix:0"]["observed"], 1);
    let original = fs::read(root.join("first.reads"))?;
    assert!(!original.is_empty());
    let read: Value = serde_json::from_slice(&original[8..])?;
    assert_eq!(read["trained_through"], offset + 1);
    assert_eq!(read["evidence"], offset + 2);
    assert!(!read["lineage"].as_array().unwrap().is_empty());
    replay::run(options(&root, &reader, "serve", offset))?;
    assert_eq!(original, fs::read(root.join("serve.reads"))?);
    let wrong = options(&root, &reader, "corrupt", offset);
    fs::OpenOptions::new()
        .write(true)
        .open(&wrong.checkpoint)?
        .set_len(30)?;
    assert!(replay::run(wrong).is_err());
    fs::remove_dir_all(root)?;
    Ok(())
}
/// Capacity for the complete, independently encoded publication streams.
fn ring_holding(tape_dir: &Path) -> Result<u64, Box<dyn std::error::Error>> {
    let mut reader = TapeReader::open(tape_dir)?;
    let mut publishers = intake::bus::join::Publishers::new(reader.blob_store());
    let mut buf = Vec::new();
    let mut total = 0u64;
    while let Some(env) = reader.read_next()? {
        if let Some(rows) = publishers.take(&env)? {
            for row in rows.catalog.iter().chain(rows.custody.iter()) {
                buf.clear();
                row.step.encode(&mut buf);
                // classified(wire_fact): chain digest and ring record framing.
                let record = u64::try_from(buf.len())? + 32;
                total += 16 + record.div_ceil(8) * 8;
            }
        }
    }
    // classified(wire_fact): minimum ring allocation.
    Ok(total.max(4096))
}
#[test]
fn follow_options_and_bus_gap_resync_parity() -> Result<(), Box<dyn std::error::Error>> {
    // CLI validation for `zstar-state follow`.
    let parsed = follow::FollowOptions::parse(
        [
            "--ring",
            "bus.ring",
            "--tape",
            "tape",
            "--reader",
            "reader",
            "--checkpoint",
            "world.pack",
            "--reads",
            "out.reads",
            "--report",
            "out.json",
            "--until",
            "42",
            "--readings",
            "readings_dir",
            "--blobs",
            "blobs_dir",
            "--scalars",
            "false",
            "--live-only",
            "true",
            "--budget",
            "256",
            "--windows",
            "4",
            "--declared-one-in",
            "32",
        ]
        .map(String::from)
        .into_iter(),
    )?;
    assert_eq!(parsed.until, Some(42));
    assert_eq!(parsed.device, "flex");
    assert_eq!(parsed.readings, Some(PathBuf::from("readings_dir")));
    assert_eq!(parsed.blobs, Some(PathBuf::from("blobs_dir")));
    assert!(!parsed.scalars);
    assert!(parsed.live_only);
    assert_eq!(
        parsed.sample,
        Some(SampleOptions {
            budget: 256,
            windows: 4,
            declared_one_in: 32,
        })
    );
    assert!(follow::FollowOptions::parse(
        ["--ring", "bus.ring", "--prior", "p"]
            .map(String::from)
            .into_iter()
    )
    .is_err());

    use intake::bus::join::{Publishers, Replica};

    let root = std::env::temp_dir().join(format!("follow-{}", tape::clock::now().monotonic_ns));
    fs::create_dir(&root)?;
    let reader = PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
    let learned = latent::world::Trainer::new(
        &reader,
        latent::world::device("flex")?,
        latent::world::Architecture::default(),
    )?.learned()?;
    let tape_dir = root.join("tape");
    let first = repeated_buy(&tape_dir)?;
    // No combined archive exists during any live or repaired read.
    fs::remove_dir_all(tape_dir.join(intake::ops::DIR))?;
    let capacity = ring_holding(&tape_dir)?;
    let full = root.join("full.ring");
    let late = root.join("late.ring");
    let mut tr = TapeReader::open(&tape_dir)?;
    let mut cold = Intake::with_blob_store(tr.blob_store());
    let mut feed = Publishers::new(tr.blob_store());
    let mut rotated = Publishers::new(tr.blob_store());
    let through = first + 2;
    feed.ring(&full, capacity, 1, 0)?;
    let mut live = follow::BusTracker::attach(tape_dir.clone(), &full, learned.clone(), None)?;
    let mut expected = Vec::new();
    let mut exact = Replica::new(tr.blob_store());
    // The same fixture supplies exact, sparse, and shared channel steps.
    let mut sparse = 0;
    let mut retained = None;
    while let Some(env) = tr.read_next()? {
        let cut = env.seq.0;
        let out = cold.take(&env);
        if cut == through {
            rotated.ring(&late, capacity, 2, through)?;
        }
        if rotated.take(&env)?.is_some() && cut >= through {
            retained.get_or_insert(cut);
        }
        let rows = feed.take(&env)?;
        let empty = view::Transition { cut, stamp: out.stamp, ops: Vec::new() };
        if let Some(rows) = &rows {
            exact.apply(rows)?;
            let mut wrong = empty.clone();
            wrong.stamp.wall_ns ^= 1;
            assert!(exact.apply_market(&wrong, cut + 1).is_err());
        } else {
            sparse += 1;
        }
        assert!(exact.apply_market(&empty, cut).is_err());
        let mut foreign = empty.clone();
        foreign.cut += 1;
        assert!(exact.apply_market(&foreign, cut + 2).is_err());
        foreign.cut = cut;
        foreign.ops.push(view::Op::RetireSessionBooks);
        assert!(exact.apply_market(&foreign, cut + 1).is_err());
        exact.apply_market(&empty, cut + 1)?;
        assert!(exact.apply_market(&empty, cut + 1).is_err());
        assert_eq!(exact.heads(), feed.heads());

        let applied = live.next_step(false)?.ok_or("missing live observation")?;
        assert_eq!(applied.outcome.cut, cut);
        assert_eq!(applied.chain, feed.chain());
        assert_eq!(live.history_next(), cut + 1);
        assert_eq!(live.view().cut_u64(), cut + 1);
        assert!(live.next_step(false)?.is_none(), "unpublished tape receipt leaked");
        let mut market = Vec::new();
        cold.folded().market.encode(&mut market);
        let mut observed = Vec::new();
        live.folded().market.encode(&mut observed);
        assert!(observed == market, "market differs at {cut}");
        expected.push((applied.chain, live.market_chain, observed));
    }
    assert!(sparse > 0);
    assert_eq!((live.gaps, live.resyncs), (0, 0));

    // Both stores, then a pruned custody suffix. Retained tape bridges
    // only that plane. The ring starts inside the market-only interval.
    for custody_end in [through, first / 2] {
        if tape_dir.join(intake::ops::DIR).exists() {
            fs::remove_dir_all(tape_dir.join(intake::ops::DIR))?;
        }
        split_stores(&tape_dir, through, custody_end)?;
        let mut recovered = follow::BusTracker::attach(tape_dir.clone(), &late, learned.clone(), None)?;
        for (chain, market_chain, market) in &expected {
            let step = recovered.next_step(false)?.ok_or("missing recovered receipt")?;
            let mut observed = Vec::new();
            recovered.folded().market.encode(&mut observed);
            assert_eq!(step.chain, *chain);
            assert_eq!(recovered.market_chain, *market_chain);
            assert!(observed == *market);
        }
        assert!(recovered.next_step(false)?.is_none());
        assert_eq!(recovered.history_next(), live.history_next());
        assert_eq!(recovered.resyncs, 1);
        assert_eq!(Some(recovered.restarts[0].through), retained);
    }

    // An open PMUS market restates its lifecycle on the market feed.
    // It enters event history once, without changing the exact heads.
    let pmus = root.join("mixed");
    let writer = TapeWriter::open(&pmus, TapeConfig::unbounded())?;
    intake::declarations::declare(&writer, &["polymarket-us"]);
    let fixture: Value = serde_json::from_slice(include_bytes!(
        "../../../../../rows/evidence/fixtures/polymarket-us/catalog/rest_market_book.json"
    ))?;
    let mut payload = fixture["payload"].clone();
    for state in ["MARKET_STATE_OPEN", "MARKET_STATE_SUSPENDED"] {
        payload["marketData"]["state"] = Value::String(state.into());
        writer.append(Record::Frame {
            origin: "polymarket-us".into(), channel: "ws/markets".into(), stream_id: 5,
            direction: Direction::In, kind: 1, account: String::new(),
            payload: serde_json::to_vec(&payload)?,
        })?;
    }
    writer.flush()?;
    let ring = root.join("both.ring");
    let mut pubs = Publishers::new(writer.blob_store());
    pubs.ring(&ring, capacity, 4, 0)?;
    let mut dual = follow::BusTracker::attach(pmus.clone(), &ring, learned.clone(), None)?;
    let mut ordered = TapeReader::open(&pmus)?;
    let mut raw = Intake::with_blob_store(writer.blob_store());
    let mut paired = Vec::new();
    while let Some(env) = ordered.read_next()? {
        let catalog = pubs.catalog.take(&env)?;
        assert!(dual.next_step(false)?.is_none(), "custody has not covered this receipt");
        let custody = pubs.custody.take(&env)?;
        let step = dual.next_step(false)?.ok_or("missing covered receipt")?;
        let source = raw.take(&env);
        assert!(step.outcome.transition.events().eq(source.transition.events()));
        if env.seq.0 > 0 {
            assert!(source.transition.events().any(|e| matches!(e, view::Event::LifecycleSignal { .. })));
            paired.push(catalog.is_some() || custody.is_some());
        }
    }
    assert_eq!(paired, [false, true]);

    // A single ring, or two publishers from different writers, cannot
    // vouch for even an empty market suffix.
    let wrong = root.join("wrong.ring");
    let mut bad = Publishers::new(tr.blob_store());
    bad.catalog.ring(&intake::ops::plane_ring(&wrong, intake::Plane::Catalog), capacity, 2, 0)?;
    assert!(follow::BusTracker::attach(tape_dir.clone(), &wrong, learned.clone(), None).is_err());
    bad.custody.ring(&intake::ops::plane_ring(&wrong, intake::Plane::Custody), capacity, 3, 0)?;
    assert!(follow::BusTracker::attach(tape_dir, &wrong, learned, None).is_err());
    fs::remove_dir_all(root)?;
    Ok(())
}

fn split_stores(tape: &Path, catalog_end: u64, custody_end: u64) -> Result<(), Box<dyn std::error::Error>> {
    use intake::{ops, Plane};
    for (plane, end) in [(Plane::Catalog, catalog_end), (Plane::Custody, custody_end)] {
        let dir = ops::plane_dir(tape, &ops::identity(), plane);
        let mut store = ops::Store::open_dir(&dir, 0)?;
        let mut reader = TapeReader::open(tape)?;
        let mut publishers = intake::bus::join::Publishers::new(reader.blob_store());
        let publisher = if plane == Plane::Catalog { &mut publishers.catalog } else { &mut publishers.custody };
        while publisher.taken() < end {
            let env = reader.read_next()?.ok_or("store receipt")?;
            if let Some(row) = publisher.take(&env)? {
                store.append(&row, ops::Counted::of(publisher.fold().count(), &row.step.receipt))?;
            }
        }
        store.flush()?;
    }
    Ok(())
}
#[test]
fn follow_live_bus_matches_offline_serve() -> Result<(), Box<dyn std::error::Error>> {
    let reader = PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
    let root = std::env::temp_dir().join(format!("follow-live-{}", tape::clock::now().monotonic_ns));
    fs::create_dir(&root)?;
    let tape_dir = root.join("tape");
    let offset = recording(&tape_dir, true)?;
    let capacity = ring_holding(&tape_dir)?;
    // Fit the first recorded pair, reserving the subsequent pair for
    // comparison. No external checkpoint or private data is involved.
    let mut fit = options(&root, &reader, "train", offset);
    fit.reads = None;
    replay::run(fit)?;

    // Offline serve baseline.
    replay::run(options(&root, &reader, "serve", offset))?;
    let serve_bytes = fs::read(root.join("serve.reads"))?;
    assert!(!serve_bytes.is_empty());
    let serve_read: Value = serde_json::from_slice(&serve_bytes[8..])?;

    // Live bus follow over the exact same recording.
    fs::remove_dir_all(tape_dir.join(intake::ops::DIR))?;
    split_stores(&tape_dir, offset + 2, offset + 2)?;
    let ring = root.join("live.ring");
    let mut tr = TapeReader::open(&tape_dir)?;
    let mut publisher = intake::bus::join::Publishers::new(tr.blob_store());
    publisher.ring(&ring, capacity, 1, 0)?;
    let mut expected_chain = None;
    let late = root.join("late.ring");
    let mut rotated = intake::bus::join::Publishers::new(tr.blob_store());
    while let Some(env) = tr.read_next()? {
        publisher.take(&env)?;
        if env.seq.0 == offset + 3 {
            rotated.ring(&late, capacity, 1, env.seq.0)?;
        }
        rotated.take(&env)?;
        if env.seq.0 == offset + 2 {
            expected_chain = Some(publisher.chain());
        }
    }
    for (ring, name) in [(ring, "follow"), (late, "repaired")] {
        follow::run(follow::FollowOptions {
            ring,
            tape: tape_dir.clone(),
            reader: reader.clone(),
            checkpoint: root.join("world.pack"),
            reads: root.join(format!("{name}.reads")),
            report: root.join(format!("{name}.json")),
            device: "flex".into(),
            prior: None,
            until: Some(offset + 3),
            horizons: vec![1_000_000_000],
            readings: None,
            blobs: None,
            scalars: true,
            live_only: false,
            sample: None,
        })?;
    }
    let follow_bytes = fs::read(root.join("follow.reads"))?;
    assert!(!follow_bytes.is_empty());
    assert!(follow_bytes == fs::read(root.join("repaired.reads"))?);
    let follow_read: Value = serde_json::from_slice(&follow_bytes[8..])?;
    assert_eq!(follow_read["scope"], serve_read["scope"]);
    assert_eq!(follow_read["kind"], serve_read["kind"]);
    assert_eq!(follow_read["evidence"], serve_read["evidence"]);
    assert_eq!(follow_read["trained_through"], serve_read["trained_through"]);
    assert_eq!(follow_read["lineage"], serve_read["lineage"]);
    for name in ["mean", "deviation", "df", "fill", "market", "horizon_ns"] {
        assert_eq!(follow_read["body"][name], serve_read["body"][name]);
    }
    assert_eq!(follow_read["chain"], serde_json::json!(expected_chain.unwrap()));
    // Verify bounded live production mode (`Fold::on_request().fills_alone()` + `Sampler` +
    // `--scalars false --live-only true`) runs cleanly without issuing per-book scalar churn.
    follow::run(follow::FollowOptions {
        ring: root.join("live.ring"),
        tape: tape_dir.clone(),
        reader: reader.clone(),
        checkpoint: root.join("world.pack"),
        reads: root.join("sampled.reads"),
        report: root.join("sampled.json"),
        device: "flex".into(),
        prior: None,
        until: Some(offset + 3),
        horizons: vec![1_000_000_000],
        readings: None,
        blobs: None,
        scalars: false,
        live_only: true,
        sample: Some(SampleOptions {
            budget: 256,
            windows: 4,
            declared_one_in: 1,
        }),
    })?;
    let sampled_report: Value = serde_json::from_slice(&fs::read(root.join("sampled.json"))?)?;
    assert_eq!(sampled_report["steps"], offset + 4);
    fs::remove_dir_all(root)?;
    Ok(())
}

type TermFrame = (String, String, Vec<u8>);
fn lesson_terms(venue: &str) -> Result<Vec<TermFrame>, String> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join("rows/sources");
    let bundle = intake::provenance::load_scoped_bundle(&dir, |origin| origin == venue)
        .map_err(|e| format!("the declarations: {e}"))?;
    Ok(bundle
        .frames
        .into_iter()
        .map(|f| (f.origin, f.channel, f.payload))
        .collect())
}

/// A lesson set holds the lessons the fold teaches as the fold taught them: one settled KXHIGHNY
/// event's six markets as Kalshi served them, folded as replay folds them, every lesson written
/// to a set (format 5: its programs once, by place) and read back with its choice rendered again,
/// edge for edge the fold's, with the same programs, pages, slots and texts.
#[test]
fn a_set_reads_back_the_lessons_the_fold_teaches_edge_for_edge(
) -> Result<(), Box<dyn std::error::Error>> {
    use latent::world::{dataset, lesson_usable, Example, Target};
    use reading::semantic::live::SystemOne;
    use std::sync::Arc;

    let root = std::env::temp_dir().join(format!("zstar-set-lessons-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(&root)?;
    let w = TapeWriter::open(&root.join("tape"), TapeConfig::unbounded())?;
    let wall = 1_797_134_400_000_000_000u64;
    let mut frames = lesson_terms("kalshi")?;
    frames.push(("kalshi".into(), "rest/markets".into(), include_bytes!("kxhighny_one_event.json").to_vec()));
    for (i, (origin, channel, payload)) in frames.into_iter().enumerate() {
        let t = wall + u64::try_from(i)?;
        w.append_batch_stamped(vec![(
            Stamp { wall_ns: t, monotonic_ns: t },
            Record::Frame { stream_id: 1, origin, channel, account: String::new(), direction: Direction::In, kind: 200, payload },
            StorageClass::Permanent,
        )])?;
    }
    w.close("completed")?;
    let mut tape = TapeReader::open(&root.join("tape"))?;
    let mut fold = Intake::with_blob_store(tape.blob_store());
    let mut one = SystemOne::new("zstar-state test")?;
    one.keep_lessons();
    while let Some(env) = tape.read_next()? {
        let out = fold.take(&env);
        one.apply_transition(fold.view(), out.transition.events())?;
    }
    let lessons = one.take_lessons();
    assert!(!lessons.is_empty(), "the settlements taught nothing");
    let origin = dataset::Origin { initial: [1; 32], tokenizer: [2; 32], config: [3; 32], checkpoint: None, steps: 0, through: None };
    let mut set = dataset::Writer::create(&root.join("set"), origin, 1_000)?;
    let mut through = 0;
    for lesson in &lessons {
        let usable = lesson_usable(lesson)?;
        through = through.max(usable);
        set.write(&Example { usable, target: Target::Reading(Arc::new(lesson.clone())) }, None)?;
    }
    set.finish(through, [0; 32])?;
    let read = dataset::Reader::open(&root.join("set"))?;
    let mut back = Vec::new();
    for segment in 0..read.extent().segments {
        back.extend(read.segment(segment)?);
    }
    let _ = fs::remove_dir_all(&root);
    assert_eq!(back.len(), lessons.len());
    for (row, lesson) in back.iter().zip(&lessons) {
        let Target::Reading(again) = &row.example.target else {
            return Err("a lesson read back as another kind of row".into());
        };
        assert_eq!(again.choice, lesson.choice, "{}", lesson.choice.id);
        assert_eq!(again.programs, lesson.programs, "{}", lesson.choice.id);
        assert_eq!((&again.layers, &again.slots), (&lesson.layers, &lesson.slots), "{}", lesson.choice.id);
        assert_eq!((&again.bodies, &again.construction), (&lesson.bodies, &lesson.construction), "{}", lesson.choice.id);
    }
    Ok(())
}

/// The lessons System One draws from real settled Kalshi markets train the reader in Z*'s one
/// step. Each is a target of the step under its causal cut; the step scores it through the
/// world's own reader and compositional heads, and the reader's backbone takes its gradient; the
/// step lowers the lessons' own loss; a lesson offered at its own evidence cut is refused. Z*'s
/// reader then weighs a listing's readings as one distribution over them.
#[test]
fn settlement_lessons_train_the_reader_in_the_one_step() -> Result<(), Box<dyn std::error::Error>> {
    use latent::world::{
        device, lesson_usable, record_seq, Architecture, Example, Target, Trainer,
    };
    use reading::semantic::live::{SystemOne, Weigh};
    use std::sync::Arc;

    let reader = PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
    // A tape as capture writes it: the venue's declarations, then one settled KXHIGHNY event's
    // six markets as Kalshi served them (KXHIGHNY-26DEC01, the first six records of reading's
    // recorded reply, each byte for byte), which teach both tasks the step takes. Folded the way
    // replay folds: intake, then System One per event.
    let root = std::env::temp_dir().join(format!("zstar-lessons-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(&root)?;
    let w = TapeWriter::open(&root.join("tape"), TapeConfig::unbounded())?;
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join("rows/sources");
    let bundle = intake::provenance::load_scoped_bundle(&dir, |origin| origin == "kalshi")
        .map_err(|e| format!("the declarations: {e}"))?;
    let wall = 1_797_134_400_000_000_000u64;
    let mut frames: Vec<(String, String, Vec<u8>)> = bundle
        .frames
        .into_iter()
        .map(|f| (f.origin, f.channel, f.payload))
        .collect();
    frames.push((
        "kalshi".into(),
        "rest/markets".into(),
        include_bytes!("kxhighny_one_event.json").to_vec(),
    ));
    for (i, (origin, channel, payload)) in frames.into_iter().enumerate() {
        let t = wall + u64::try_from(i)?;
        w.append_batch_stamped(vec![(
            Stamp {
                wall_ns: t,
                monotonic_ns: t,
            },
            Record::Frame {
                stream_id: 1,
                origin,
                channel,
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload,
            },
            StorageClass::Permanent,
        )])?;
    }
    w.close("completed")?;
    let mut tape = TapeReader::open(&root.join("tape"))?;
    let mut fold = Intake::with_blob_store(tape.blob_store());
    let mut one = SystemOne::new("zstar-state test")?;
    one.keep_lessons();
    while let Some(env) = tape.read_next()? {
        let out = fold.take(&env);
        one.apply_transition(fold.view(), out.transition.events())?;
    }
    let _ = fs::remove_dir_all(&root);
    let lessons = one.take_lessons();
    let mut chosen = Vec::new();
    for task in ["determination", "determination reading"] {
        if let Some(lesson) = lessons.iter().find(|l| l.choice.task == task) {
            chosen.push(Arc::new(lesson.clone()));
        }
    }
    assert!(!chosen.is_empty(), "the settlements taught nothing");
    let mut examples = Vec::new();
    for lesson in &chosen {
        examples.push(Example {
            usable: lesson_usable(lesson)?,
            target: Target::Reading(Arc::clone(lesson)),
        });
    }
    let through = examples.iter().map(|e| e.usable).max().ok_or("a lesson")?;
    let mut trainer = Trainer::new(&reader, device("flex")?, Architecture::default())?;
    // What the reader makes of the lessons, read without dropout: the negative log of the mass
    // its own weights put on the readings each settlement found compatible.
    let held = |trainer: &Trainer| -> Result<f32, String> {
        let mut total = 0.;
        for lesson in &chosen {
            let p = trainer.weigh(&lesson.bodies, &lesson.choice.alternatives)?;
            let mass: f32 = p
                .iter()
                .zip(&lesson.choice.compatible)
                .filter(|(_, ok)| **ok)
                .map(|(p, _)| *p)
                .sum();
            total -= mass.ln();
        }
        Ok(total)
    };
    let before = held(&trainer)?;
    let first = trainer.fit_joint(through, &examples, &latent::world::Rates::flat(1e-4), None)?;
    assert_eq!(first.lessons, examples.len());
    assert!(first.reader_updated, "the reader's backbone takes the lessons' gradient");
    assert!(first.loss.is_finite() && first.loss > 0., "{}", first.loss);
    // One step is the claim: the lessons' own loss falls when they train the reader.
    let after = held(&trainer)?;
    eprintln!("lessons' loss {before} -> {after} over {} lessons, one step", examples.len());
    assert!(after < before, "{before} -> {after}");
    // A lesson is never a target at the cut its own texts were stated at.
    let early = Example {
        usable: record_seq(&chosen[0].evidence)?,
        target: Target::Reading(Arc::clone(&chosen[0])),
    };
    assert!(trainer.fit_joint(through, &[early], &latent::world::Rates::flat(1e-4), None).is_err());
    // Z*'s own reader weighs readings: one probability per alternative, summing to one.
    let choice = &chosen[0].choice;
    let probabilities = trainer.weigh(&chosen[0].bodies, &choice.alternatives)?;
    assert_eq!(probabilities.len(), choice.alternatives.len());
    let total: f32 = probabilities.iter().sum();
    assert!((total - 1.).abs() < 1e-4, "{total}");
    assert!(!trainer.version().is_empty());
    Ok(())
}

/// A held-out window chooses the most training segments whose cut leaves it, by the segments'
/// maturity stamps, and leaves at least one segment out; a set too short for it is refused, and so
/// are stamps that fall. `fit` states exactly one of the two splits, and keeps readings only for a
/// run whose reader is fixed.
#[test]
fn a_fit_holds_out_tape_by_time_and_keeps_readings_only_with_its_reader_fixed() -> Result<(), String> {
    use super::fit::{split_at, FitOptions, Split};
    let stamps = [10, 20, 30, 100];
    assert_eq!(split_at(&stamps, 70)?, Some(3), "30 to 100 leaves 70");
    assert_eq!(split_at(&stamps, 71)?, Some(2), "20 to 100 leaves 80");
    assert_eq!(split_at(&stamps, 90)?, Some(1));
    assert_eq!(split_at(&stamps, 91)?, None, "no cut leaves 91");
    assert_eq!(split_at(&[5], 1)?, None, "one segment leaves none out");
    assert!(split_at(&[10, 5], 1).is_err(), "stamps that fall");
    assert!(split_at(&[], 1).is_err());
    let parse = |extra: &[&str]| {
        let mut args: Vec<String> = ["--rows", "set", "--reader", "r", "--checkpoint", "c", "--report", "j"]
            .iter()
            .map(|s| (*s).to_owned())
            .collect();
        args.extend(extra.iter().map(|s| (*s).to_owned()));
        FitOptions::parse(args.into_iter())
    };
    assert!(parse(&[]).is_err(), "neither split");
    assert!(parse(&["--train-segments", "2", "--held-out-ns", "60"]).is_err(), "both splits");
    assert!(parse(&["--held-out-ns", "0"]).is_err());
    assert!(parse(&["--held-out-ns", "60", "--readings", "kept"]).is_err(), "readings for a taught reader");
    assert!(parse(&["--held-out-ns", "60", "--rate", "-1"]).is_err());
    let fixed = parse(&["--held-out-ns", "60", "--rate", "0", "--readings", "kept"])?;
    assert!(matches!(fixed.train, Split::HeldOut(60)));
    assert_eq!(fixed.readings, Some(PathBuf::from("kept")));
    assert!(fixed.rates.reader <= 0.);
    let taught = parse(&["--train-segments", "2"])?;
    assert!(matches!(taught.train, Split::Segments(2)));
    assert!(taught.readings.is_none());
    let all = parse(&["--train-all", "true", "--rate", "0", "--reader-dtype", "f16"])?;
    assert!(matches!(all.train, Split::All));
    assert_eq!(all.reader_dtype, latent::world::FloatDType::F16);
    assert!(
        parse(&["--train-all", "true", "--rate", "0.0001", "--reader-dtype", "f16"]).is_err(),
        "f16 reader must be refused when training reader weights"
    );
    Ok(())
}

/// Step 2.0 end-to-end pipeline control:
/// 1. Direct predecoded `TapeReader` streaming (`--source auto`, zero `ops` store on disk!) works
///    for both `zstar-state texts` (ledger-only) and `zstar-state examples` (full tape).
/// 2. `zstar-state whiten` computes unlabeled domain moments and saves a step-0 whitened Format-6
///    checkpoint (`steps == 0, through == None`) that `examples --resume` and `fit --resume`
///    accept cleanly.
/// 3. Multi-tape chronological `fit` advances across two strictly ordered tapes via `begin_tape`
///    and refuses overlapping tapes.
/// 4. `zstar-state evaluate` produces graduation telemetry (`survival`, `joint_by_stratum`,
///    `epistemic`) with zero causality refusals on a strictly future tape.
#[test]
fn step2_direct_streaming_whiten_multitape_fit_and_evaluate() -> Result<(), Box<dyn std::error::Error>> {
    let reader = PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
    let root = std::env::temp_dir().join(format!(
        "zstar-step2-e2e-{}",
        tape::clock::now().monotonic_ns
    ));
    fs::create_dir(&root)?;
    let arch = latent::world::Architecture {
        width: 32,
        heads: 4,
        blocks: 1,
        scales: 2,
        neighbors: 0,
        probes: 1,
        recall: 8,
    };

    // Build Tape 1 (NO ops store — forces direct predecoded TapeReader streaming! Distinct Began
    // genesis frame mirrors live `capture` tapes so `source_epoch` uniquely identifies each tape).
    let base_wall_ns = 1_796_961_327_842_983_467u64;
    let tape1 = root.join("tape1");
    let offset1 = repeated_buy_raw(&tape1, base_wall_ns, true)?;

    // 1. Direct ledger-only `texts` sweep (zero ops store!) + `whiten`.
    let readings = root.join("readings");
    super::texts::run(super::texts::TextsOptions {
        tapes: vec![tape1.clone()],
        through: None,
        reader: reader.clone(),
        readings: readings.clone(),
        report: root.join("texts.json"),
        device: "flex".into(),
        reader_dtype: latent::world::FloatDType::F32,
        source: super::stream::SourceMode::Auto,
        blobs: None,
        architecture: arch,
    })?;
    let whiten_ckpt = root.join("step0_whitened.ckpt");
    super::whiten::run(super::whiten::WhitenOptions {
        reader: reader.clone(),
        readings: readings.clone(),
        checkpoint: whiten_ckpt.clone(),
        report: root.join("whiten.json"),
        device: "flex".into(),
        reader_dtype: latent::world::FloatDType::F32,
        architecture: arch,
    })?;
    let whiten_rep: Value = serde_json::from_slice(&fs::read(root.join("whiten.json"))?)?;
    assert_eq!(whiten_rep["steps"], 0);
    assert!(whiten_rep["readings"].as_u64().ok_or("missing readings count")? > 0);

    // 2. Direct predecoded `examples` streaming resuming the step-0 whitened checkpoint.
    let set1 = root.join("set1");
    let mut ex1 = options(&root, &reader, "ex1", offset1);
    ex1.architecture = arch;
    ex1.tape = tape1.clone();
    ex1.through = None;
    ex1.reads = None;
    ex1.checkpoint = PathBuf::new();
    ex1.resume = Some(whiten_ckpt.clone());
    ex1.readings = Some(readings.clone());
    ex1.rows = Some((set1.clone(), 4));
    ex1.source = super::stream::SourceMode::Auto;
    replay::run(ex1)?;

    // 3. Build a strictly later Tape 2 (+1 hour wall clock, zero ops store, real Coinbase fixture).
    let tape2 = root.join("tape2");
    let offset2 = repeated_buy_raw(&tape2, base_wall_ns + 3_600_000_000_000, true)?;
    let set2 = root.join("set2");
    let mut ex2 = options(&root, &reader, "ex2", offset2);
    ex2.architecture = arch;
    ex2.tape = tape2.clone();
    ex2.through = None;
    ex2.reads = None;
    ex2.checkpoint = PathBuf::new();
    ex2.resume = Some(whiten_ckpt.clone());
    ex2.readings = Some(readings.clone());
    ex2.rows = Some((set2.clone(), 4));
    ex2.source = super::stream::SourceMode::Auto;
    replay::run(ex2)?;

    // 4. Train on Tape 1 resuming step-0 whitened checkpoint (fixed reader + AdamW + cosine).
    let ckpt1 = root.join("fit1.ckpt");
    super::fit::run(super::fit::FitOptions {
        rows: vec![set1.clone()],
        reader: reader.clone(),
        checkpoint: ckpt1.clone(),
        report: root.join("fit1.json"),
        device: "flex".into(),
        reader_dtype: latent::world::FloatDType::F32,
        train: super::fit::Split::All,
        readings: Some(readings.clone()),
        epochs: 1,
        batch: 8,
        rates: latent::world::Rates {
            reader: 0.0,
            heads: 0.0003,
            warmup: 1,
            clip: Some(1.0),
            weight_decay: 0.0001,
            min_heads: 0.0001,
            total_steps: None,
        },
        resume: Some(whiten_ckpt.clone()),
        architecture: arch,
    })?;

    // 5. Evaluate Tape 1 checkpoint strictly prospectively on Tape 2 (`zstar-state evaluate`).
    super::evaluate::run(super::evaluate::EvaluateOptions {
        checkpoint: ckpt1.clone(),
        rows: set2.clone(),
        reader: reader.clone(),
        report: root.join("eval2.json"),
        device: "flex".into(),
        reader_dtype: latent::world::FloatDType::F32,
        batch: 8,
        readings: Some(readings.clone()),
        diagnostic: false,
    })?;
    let eval_rep: Value = serde_json::from_slice(&fs::read(root.join("eval2.json"))?)?;
    assert_eq!(eval_rep["refused_causal_rows"], 0);
    assert_eq!(eval_rep["survival"]["monotonicity_violations"], 0);
    assert!(eval_rep["epistemic"]["count"].as_u64().ok_or("missing epistemic count")? > 0);

    // 6. Multi-tape chronological `fit` across `[set1, set2]` succeeds; reversed `[set2, set1]`
    //    is strictly refused by wall-clock causality (`begin_tape`).
    super::fit::run(super::fit::FitOptions {
        rows: vec![set1.clone(), set2.clone()],
        reader: reader.clone(),
        checkpoint: root.join("fit_multi.ckpt"),
        report: root.join("fit_multi.json"),
        device: "flex".into(),
        reader_dtype: latent::world::FloatDType::F32,
        train: super::fit::Split::All,
        readings: Some(readings.clone()),
        epochs: 1,
        batch: 8,
        rates: latent::world::Rates {
            reader: 0.0,
            heads: 0.0003,
            warmup: 1,
            clip: Some(1.0),
            weight_decay: 0.0001,
            min_heads: 0.0001,
            total_steps: None,
        },
        resume: Some(whiten_ckpt),
        architecture: arch,
    })?;
    let multi_rep: Value = serde_json::from_slice(&fs::read(root.join("fit_multi.json"))?)?;
    assert_eq!(multi_rep["fit"]["tapes_trained"], 2);
    assert!(
        super::fit::run(super::fit::FitOptions {
            rows: vec![set2, set1],
            reader,
            checkpoint: root.join("fit_bad_order.ckpt"),
            report: root.join("fit_bad_order.json"),
            device: "flex".into(),
            reader_dtype: latent::world::FloatDType::F32,
            train: super::fit::Split::All,
            readings: Some(readings),
            epochs: 1,
            batch: 8,
            rates: latent::world::Rates::flat(0.0003),
            resume: None,
            architecture: arch,
        })
        .is_err(),
        "out-of-order multi-tape fit must be refused by begin_tape"
    );

    fs::remove_dir_all(&root)?;
    Ok(())
}
