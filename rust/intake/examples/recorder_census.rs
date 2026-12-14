//! What each recorder binary wrote on a tape, checked against the checked-in declarations, and
//! the table that states it (`rows/recorders.json`).
//!
//! A run recorded before declarations bound readers is read by what its recorder binary is
//! recorded to have written (`codec::Codecs::recorded`). This program produces that record from
//! the tapes themselves, so every row is a count of frames and never a recollection.
//!
//! `recorder_census file LEDGER_FILE` reads one file of a tape's permanent ledger with the
//! declarations this build checks in, and prints in tape order: each run the file holds
//! (`began`); for the frames of each run, how many each declared channel grammar bound (`bound`)
//! and how many no declaration binds (`unbound`); and, for each source declaration a run
//! recorded, the channels its feed manifest says the run fetches (`way` = `manifest`), bound the
//! same way. The manifest speaks for the channels whose frames are kept only in rolling market
//! segments, which this census does not read.
//!
//! `recorder_census declarations LEDGER_FILE` reads every source declaration the file records:
//! `began` for each run with its recorder binary, then for each declaration its sequence number and
//! origin, and twice how it reads: in this build's grammar as recorded (`today`), which says which
//! change to the grammar a declaration predates, and as the fold reads it (`as_of`), from the
//! grammar the row of its recorder binary states (`codec::Codecs::declarations_as_of`). Each says
//! whether its terms are `read` (with how many) or `refused` (with why), and whether its readers are
//! `bound` or `refused`.
//!
//! `recorder_census table OUT [--spellings FILE] TAPE_ID=DIR...` reads those listings, one per ledger
//! file and named so that they sort in tape order, attributes every line to the recorder binary
//! whose run it falls in, and writes OUT. It writes nothing while any frame or manifest channel is
//! unbound. A recorder that named its channels otherwise than today's declarations do (a tape of an
//! older format names each by its URL) is stated by FILE: for each origin, each such channel family
//! either bound to the reader today's declarations give that endpoint, with the channels that
//! declare it, or unread, with why. The row's witness says how many frames each way covers, and
//! its `unread` lists the families no declaration reads.
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use codec::{Codecs, DECLARATIONS};
use serde_json::{json, Value};
use tape::record::{Direction, Record};
use tape::segment::SegmentReader;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// `(origin, way, grammar or channel family, reader or refusal)` to a count and one channel.
type Counts = BTreeMap<(String, &'static str, String, String), (u64, String)>;

fn count(into: &mut Counts, key: (String, &'static str, String, String), n: u64, channel: &str) {
    let entry = into.entry(key).or_insert_with(|| (0, channel.to_owned()));
    entry.0 += n;
}

/// The part of a channel before its first `:`: what an unbound channel is listed under, so that
/// a family recorded once per key is one line.
fn family(channel: &str) -> &str {
    match channel.split_once(':') {
        Some((family, _)) => family,
        None => channel,
    }
}

fn observe(
    codecs: &Codecs,
    origin: &str,
    way: &'static str,
    channel: &str,
    frames: u64,
    bound: &mut Counts,
    unbound: &mut Counts,
) {
    match codecs.binding(origin, channel) {
        Ok((grammar, reader)) => count(
            bound,
            (origin.to_owned(), way, grammar.to_owned(), reader.name()),
            frames,
            channel,
        ),
        Err(refusal) => count(
            unbound,
            (origin.to_owned(), way, family(channel).to_owned(), refusal.detail),
            frames,
            channel,
        ),
    }
}

/// The channels a recorded declaration's feed manifests say their run fetches.
fn manifest_channels(declaration: &[u8]) -> Result<Vec<String>> {
    let doc: Value = serde_json::from_slice(declaration)?;
    let mut channels = Vec::new();
    for term in doc.get("terms").and_then(Value::as_array).into_iter().flatten() {
        let Some(rule) = term.get("rule") else {
            continue;
        };
        for key in ["rest_endpoints", "ws_streams", "ntp_servers"] {
            for spec in rule.get(key).and_then(Value::as_array).into_iter().flatten() {
                channels.extend(spec.get("channel").and_then(Value::as_str).map(str::to_owned));
            }
        }
        channels.extend(
            rule.get("brokerage_session")
                .and_then(|session| session.get("channel"))
                .and_then(Value::as_str)
                .map(str::to_owned),
        );
        let roots = rule.get("governing_roots").and_then(Value::as_array);
        if roots.is_some_and(|roots| !roots.is_empty()) {
            channels.push(codec::sources::GOVERNING_ROOT_CHANNEL.to_owned());
        }
    }
    Ok(channels)
}

fn flush(bound: &mut Counts, unbound: &mut Counts) {
    for ((origin, way, grammar, reader), (n, channel)) in std::mem::take(bound) {
        println!("bound\t{origin}\t{way}\t{grammar}\t{reader}\t{n}\t{channel}");
    }
    for ((origin, way, family, why), (n, channel)) in std::mem::take(unbound) {
        println!("unbound\t{origin}\t{way}\t{family}\t{why}\t{n}\t{channel}");
    }
}

fn file(path: &Path) -> Result<()> {
    let codecs = codec::declared()?;
    let mut reader = SegmentReader::open(path)?;
    let (mut bound, mut unbound) = (Counts::new(), Counts::new());
    let (mut records, mut last) = (0u64, None);
    while let Some(env) = reader.next_envelope()? {
        records += 1;
        last = Some(env.seq.0);
        match &env.record {
            Record::Began { binary_sha256, .. } => {
                flush(&mut bound, &mut unbound);
                println!("began\t{}\t{}", env.seq.0, hex(binary_sha256));
            }
            Record::Frame {
                origin,
                channel,
                direction,
                payload,
                ..
            } => {
                if channel == DECLARATIONS {
                    for fetched in manifest_channels(payload)? {
                        // A manifest names a channel family; where the recorder writes one
                        // channel per key, the recorded channel is the family, `:` and the key.
                        let keyed = format!("{fetched}:key");
                        let channel = if codecs.binding(origin, &fetched).is_err()
                            && codecs.binding(origin, &keyed).is_ok()
                        {
                            &keyed
                        } else {
                            &fetched
                        };
                        observe(&codecs, origin, "manifest", channel, 0, &mut bound, &mut unbound);
                    }
                    continue;
                }
                let way = match direction {
                    Direction::In => "in",
                    Direction::Out => "out",
                };
                observe(&codecs, origin, way, channel, 1, &mut bound, &mut unbound);
            }
            Record::OrderIntent { .. }
            | Record::OrderOutcome { .. }
            | Record::Forecast { .. }
            | Record::EconomicDecision { .. }
            | Record::Word { .. }
            | Record::Stopped { .. } => {}
        }
    }
    flush(&mut bound, &mut unbound);
    match last {
        Some(seq) => println!("end\t{records}\t{seq}"),
        None => println!("end\t0\t-"),
    }
    Ok(())
}

/// How one declaration reads: its terms, and its readers.
fn reads(declaration: &[u8]) -> String {
    let terms = match codec::terms::decode_venue_terms(declaration) {
        Ok(events) => format!("read {}", events.len()),
        Err(refusal) => format!("refused {}", refusal.detail),
    };
    let readers = match Codecs::default().declare(declaration) {
        Ok(()) => "bound".to_owned(),
        Err(refusal) => format!("refused {}", refusal.detail),
    };
    format!("{terms}\t{readers}")
}

fn declarations(path: &Path) -> Result<()> {
    let mut reader = SegmentReader::open(path)?;
    let mut before: Option<usize> = None;
    while let Some(env) = reader.next_envelope()? {
        match &env.record {
            Record::Began { binary_sha256, .. } => {
                before = Codecs::declarations_as_of(binary_sha256)?;
                println!("began\t{}\t{}", env.seq.0, hex(binary_sha256));
            }
            Record::Frame {
                origin,
                channel,
                payload,
                ..
            } => {
                if channel != DECLARATIONS {
                    continue;
                }
                let today = reads(payload);
                let as_of = if let Some(first) = before {
                    match codec::superseded::read_now(payload, first) {
                        Ok(declaration) => reads(&declaration),
                        Err(refusal) => format!("refused {}\t-", refusal.detail),
                    }
                } else {
                    today.clone()
                };
                println!("declared\t{}\t{origin}\ttoday\t{today}\tas_of\t{as_of}", env.seq.0);
            }
            Record::OrderIntent { .. }
            | Record::OrderOutcome { .. }
            | Record::Forecast { .. }
            | Record::EconomicDecision { .. }
            | Record::Word { .. }
            | Record::Stopped { .. } => {}
        }
    }
    Ok(())
}

#[derive(Default)]
struct Recorder {
    runs: BTreeMap<String, Vec<u64>>,
    readers: BTreeMap<String, BTreeMap<String, String>>,
    frames: u64,
    /// Frames bound through the spellings file.
    spelled: u64,
    /// Frames of families the spellings file states unread, by origin and family.
    unread: BTreeMap<String, BTreeMap<String, u64>>,
}

/// What the spellings file states of a channel family a recorder named otherwise than today.
enum Spelling {
    Reader(String),
    Unread,
}

fn spellings(path: &Path) -> Result<BTreeMap<(String, String), Spelling>> {
    let doc: Value = serde_json::from_slice(&std::fs::read(path)?)?;
    let mut out = BTreeMap::new();
    for (origin, families) in doc.as_object().ok_or("spellings: a table of origins")? {
        for (family, stated) in families.as_object().ok_or("spellings: a table of families per origin")? {
            let spelling = match (stated.get("reader").and_then(Value::as_str), stated.get("unread").and_then(Value::as_str)) {
                (Some(reader), None) => Spelling::Reader(reader.to_owned()),
                (None, Some(why)) if !why.is_empty() => Spelling::Unread,
                (Some(_), Some(_)) | (None, Some(_)) | (None, None) => {
                    return Err(format!("spellings: {origin} {family} states neither one reader nor why it is unread").into())
                }
            };
            out.insert((origin.clone(), family.clone()), spelling);
        }
    }
    Ok(out)
}

fn table(out: &Path, tapes: &[String], spelled: &BTreeMap<(String, String), Spelling>) -> Result<()> {
    let mut recorders: BTreeMap<String, Recorder> = BTreeMap::new();
    let mut unbound: BTreeMap<String, u64> = BTreeMap::new();
    for spec in tapes {
        let (tape, dir) = spec.split_once('=').ok_or("TAPE_ID=DIR")?;
        let mut listings: Vec<PathBuf> = std::fs::read_dir(dir)?
            .map(|entry| entry.map(|entry| entry.path()))
            .collect::<std::io::Result<_>>()?;
        listings.sort();
        let mut binary: Option<String> = None;
        for listing in listings {
            let text = std::fs::read_to_string(&listing)?;
            let mut ended = false;
            for line in text.lines() {
                let fields: Vec<&str> = line.split('\t').collect();
                match fields.as_slice() {
                    ["began", seq, digest] => {
                        let recorder = recorders.entry((*digest).to_owned()).or_default();
                        recorder.runs.entry(tape.to_owned()).or_default().push(seq.parse()?);
                        binary = Some((*digest).to_owned());
                    }
                    ["bound", origin, _way, grammar, reader, n, _channel] => {
                        let digest = binary
                            .as_ref()
                            .ok_or_else(|| format!("{}: frames before any run", listing.display()))?;
                        let recorder = recorders.entry(digest.clone()).or_default();
                        recorder.frames += n.parse::<u64>()?;
                        recorder
                            .readers
                            .entry((*origin).to_owned())
                            .or_default()
                            .insert((*grammar).to_owned(), (*reader).to_owned());
                    }
                    ["unbound", origin, _way, family, _why, n, _channel]
                        if spelled.contains_key(&((*origin).to_owned(), (*family).to_owned())) =>
                    {
                        let digest = binary
                            .as_ref()
                            .ok_or_else(|| format!("{}: frames before any run", listing.display()))?;
                        let recorder = recorders.entry(digest.clone()).or_default();
                        let n: u64 = n.parse()?;
                        match spelled.get(&((*origin).to_owned(), (*family).to_owned())) {
                            Some(Spelling::Reader(reader)) => {
                                recorder.frames += n;
                                recorder.spelled += n;
                                recorder
                                    .readers
                                    .entry((*origin).to_owned())
                                    .or_default()
                                    .insert((*family).to_owned(), reader.clone());
                            }
                            Some(Spelling::Unread) | None => {
                                *recorder.unread.entry((*origin).to_owned()).or_default().entry((*family).to_owned()).or_default() += n;
                            }
                        }
                    }
                    ["unbound", origin, way, family, why, n, channel] => {
                        let digest = match &binary {
                            Some(digest) => digest.as_str(),
                            None => "no run",
                        };
                        let short: String = digest.chars().take(12).collect();
                        *unbound
                            .entry(format!("{tape} {short} {origin} {way} {family} ({why}), e.g. {channel}"))
                            .or_default() += n.parse::<u64>()?;
                    }
                    ["end", ..] => ended = true,
                    _ => return Err(format!("{}: unread line {line:?}", listing.display()).into()),
                }
            }
            if !ended {
                return Err(format!("{}: listing is incomplete", listing.display()).into());
            }
        }
    }
    if !unbound.is_empty() {
        for (what, frames) in &unbound {
            eprintln!("unbound\t{frames}\t{what}");
        }
        return Err(format!("{} channel families have no declared reader", unbound.len()).into());
    }
    let rows: Vec<Value> = recorders
        .iter()
        .map(|(digest, recorder)| {
            let runs: Vec<String> = recorder
                .runs
                .iter()
                .map(|(tape, seqs)| {
                    let seqs: Vec<String> = seqs.iter().map(u64::to_string).collect();
                    format!("{tape} runs began at seq {}", seqs.join(", "))
                })
                .collect();
            let unread: u64 = recorder.unread.values().flat_map(BTreeMap::values).sum();
            let families: usize = recorder.unread.values().map(BTreeMap::len).sum();
            let mut witness = format!(
                "recorder census of the permanent ledger (rust/intake/examples/recorder_census.rs): {}. \
                 {} frames, each bound by a grammar below; the channels of each run's recorded feed \
                 manifests are bound by them too.",
                runs.join("; "),
                recorder.frames
            );
            if recorder.spelled > 0 {
                witness.push_str(&format!(
                    " {} of them name their channel by its URL, each bound to the reader today's declarations give that endpoint.",
                    recorder.spelled
                ));
            }
            if unread > 0 {
                witness.push_str(&format!(" {unread} frames in {families} channel families no declaration reads are listed under unread."));
            }
            let mut row = json!({
                "binary_sha256": digest,
                "witness": witness,
                "readers": recorder.readers,
            });
            if unread > 0 {
                row["unread"] = json!(recorder.unread);
            }
            row
        })
        .collect();
    let mut text = serde_json::to_string_pretty(&json!({"schema_version": 1, "recorders": rows}))?;
    text.push('\n');
    std::fs::write(out, text)?;
    println!("{} recorders written to {}", recorders.len(), out.display());
    Ok(())
}

fn main() -> Result<()> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [mode, path] if mode == "file" => file(Path::new(path)),
        [mode, path] if mode == "declarations" => declarations(Path::new(path)),
        [mode, out, flag, file, tapes @ ..] if mode == "table" && flag == "--spellings" && !tapes.is_empty() => {
            table(Path::new(out), tapes, &spellings(Path::new(file))?)
        }
        [mode, out, tapes @ ..] if mode == "table" && !tapes.is_empty() => table(Path::new(out), tapes, &BTreeMap::new()),
        _ => Err("usage: recorder_census file LEDGER_FILE | declarations LEDGER_FILE | table OUT [--spellings FILE] TAPE_ID=DIR...".into()),
    }
}
