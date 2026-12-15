//! The snapshot control, on a recorded tape: a publisher resumed from its snapshot at a cut
//! publishes what the publisher that wrote the snapshot would have published, at every later
//! step.
//!
//! `snapshot_control TAPE_DIR WORK_DIR [blobs=DIR] [records=N] [cuts=A,B,...] [forget_decoder=CUT]`
//!
//! First pass: one publisher folds the tape from its first record and keeps the chain's digest
//! at every step ([`intake::bus::Published::chain`]). After the receipt at each cut it writes
//! its snapshot ([`intake::bus::Publisher::snapshot`]) to `WORK_DIR`. At the end it takes the
//! digest of its whole state, encoded the same way.
//!
//! Then, for each cut: the snapshot is read back ([`intake::bus::Publisher::resume`]) and encoded
//! again, which must give the same bytes. The resumed publisher folds every later record, and
//! its chain must equal the first pass's at every step to the tape's end. `horizon` records after
//! the cut (100,000 unless stated; the last record, if nearer) its whole state must encode to the
//! bytes the first pass's did there. Bytes are compared by SHA-256, so no snapshot is held twice.
//!
//! `forget_decoder=CUT` (or `=first`, the earliest cut inside a run) adds an adversary: the
//! snapshot at CUT with the codec's session state replaced by a new decoder (what a snapshot of
//! the world state alone would give). It must diverge, and the step where it does is printed. If it
//! never does, the control fails: this tape does not exercise that state after CUT, so the
//! resumed passes could not have failed on it. A CUT whose next record begins a run is refused
//! before anything is folded, since a run's start resets the decoder and the adversary could not
//! fail there; so is the tape's last record, and a CUT that is no record's.
//!
//! Without `cuts=`, the cuts are chosen from the tape: the 30,000th record after the first run
//! began (inside its catalog burst), the millionth after it, the record before the second run
//! began (a restart), and the record 1,000 before the end (or the halfway record, on a tape too
//! short for these). Each line of output is one JSON object.
use std::collections::BTreeSet;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::time::Instant;

use intake::bus::Publisher;
use intake::Fold;
use tape::record::Record;
use tape::store::TapeReader;
use view::encoding::{Encoded, Input};

fn reader(dir: &Path, blobs: &Option<PathBuf>) -> Result<TapeReader, Box<dyn std::error::Error>> {
    let mut reader = TapeReader::open_with_rolling_limit(dir, 0)?;
    if let Some(blobs) = blobs {
        reader.set_blob_dir(blobs.clone());
    }
    Ok(reader)
}

fn sha256(bytes: &[u8]) -> [u8; 32] {
    let mut hasher = tape::sha256::Sha256::new();
    hasher.update(bytes);
    hasher.finalize()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn line(text: String) {
    println!("{text}");
    let _ = std::io::stdout().flush();
}

/// The tape's records by their sequence numbers, in the order read (up to `limit`), and the
/// positions among them where a run began.
fn survey(dir: &Path, blobs: &Option<PathBuf>, limit: Option<u64>) -> Result<(Vec<u64>, Vec<usize>), Box<dyn std::error::Error>> {
    let mut reader = reader(dir, blobs)?;
    let (mut seqs, mut began) = (Vec::new(), Vec::new());
    while limit.is_none_or(|limit| seqs.len() < usize::try_from(limit).expect("a record count fits usize")) {
        let Some(env) = reader.read_next()? else { break };
        if matches!(env.record, Record::Began { .. }) {
            began.push(seqs.len());
        }
        seqs.push(env.seq.0);
    }
    Ok((seqs, began))
}

/// The snapshot `bytes` with the fold's session decoder replaced by a new one. The snapshot is
/// `taken, chain` and then the fold's state, whose first three parts are the ledger view and
/// market, the count and the decoder.
fn forget_decoder(bytes: &[u8]) -> Result<Vec<u8>, Box<dyn std::error::Error>> {
    let mut input = Input::new(bytes);
    let taken = u64::decode(&mut input)?;
    let chain = <[u8; 32]>::decode(&mut input)?;
    let folded = view::Folded::decode(&mut input)?;
    let count = intake::Count::decode(&mut input)?;
    let _decoder = codec::SessionDecoder::decode(&mut input)?;
    let rest = &bytes[bytes.len() - input.remaining()..];
    let mut out = Vec::new();
    taken.encode(&mut out);
    chain.encode(&mut out);
    folded.encode(&mut out);
    count.encode(&mut out);
    codec::SessionDecoder::new().encode(&mut out);
    out.extend_from_slice(rest);
    Ok(out)
}

/// `snapshot_control parts=FILE`: how many of a snapshot's bytes each part takes, in its order.
fn parts(file: &Path) -> Result<(), Box<dyn std::error::Error>> {
    let bytes = fs::read(file)?;
    let mut input = Input::new(&bytes);
    let mut sizes = Vec::new();
    let mut mark = input.remaining();
    fn step(name: &'static str, input: &Input<'_>, mark: &mut usize, sizes: &mut Vec<(&'static str, usize)>) {
        sizes.push((name, *mark - input.remaining()));
        *mark = input.remaining();
    }
    u64::decode(&mut input)?;
    <[u8; 32]>::decode(&mut input)?;
    step("taken_and_chain", &input, &mut mark, &mut sizes);
    // The fold's state is its ledger view, then its market.
    view::View::decode(&mut input)?;
    step("view", &input, &mut mark, &mut sizes);
    view::Market::decode(&mut input)?;
    step("market", &input, &mut mark, &mut sizes);
    intake::Count::decode(&mut input)?;
    step("count", &input, &mut mark, &mut sizes);
    codec::SessionDecoder::decode(&mut input)?;
    step("decoder", &input, &mut mark, &mut sizes);
    sizes.push(("session_rest_closed_streams_run_history_publications", input.remaining()));
    let rendered: Vec<String> = sizes.iter().map(|(name, n)| format!("\"{name}\":{n}")).collect();
    line(format!("{{\"file\":{:?},\"bytes\":{},{}}}", file.display().to_string(), bytes.len(), rendered.join(",")));
    Ok(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    if let Some(arg) = std::env::args().nth(1) {
        if let Some(("parts", file)) = arg.split_once('=') {
            return parts(Path::new(file));
        }
    }
    let mut args = std::env::args().skip(1);
    let usage = "usage: snapshot_control TAPE_DIR WORK_DIR [blobs=DIR] [records=N] [cuts=A,B] [horizon=N] [forget_decoder=CUT]";
    let dir = PathBuf::from(args.next().ok_or(usage)?);
    let work = PathBuf::from(args.next().ok_or(usage)?);
    let (mut blobs, mut limit, mut cuts, mut adversary) = (None, None, None, None);
    // Each resumed publisher's whole state is compared with the straight one's this many receipts
    // after its cut (or at the tape's last, if nearer): near the cut, where the state is the
    // cut's size and not the tape end's.
    let mut horizon = 100_000usize;
    for arg in args {
        match arg.split_once('=') {
            Some(("blobs", path)) => blobs = Some(PathBuf::from(path)),
            Some(("records", n)) => limit = Some(n.parse::<u64>()?),
            Some(("horizon", n)) => horizon = n.parse::<usize>()?,
            Some(("cuts", list)) => {
                cuts = Some(list.split(',').map(str::parse::<u64>).collect::<Result<BTreeSet<_>, _>>()?)
            }
            Some(("forget_decoder", "first")) => adversary = Some(None),
            Some(("forget_decoder", cut)) => adversary = Some(Some(cut.parse::<u64>()?)),
            _ => return Err(format!("unread argument {arg:?}").into()),
        }
    }
    fs::create_dir_all(&work)?;

    let (seqs, began) = survey(&dir, &blobs, limit)?;
    let records = seqs.len();
    if records < 2 {
        return Err("the tape has fewer than two records".into());
    }
    // Cuts are sequence numbers of records on the tape, chosen by position among them.
    let at = |position: usize| seqs[position.min(records - 2)];
    let mut cuts = match cuts {
        Some(cuts) => cuts,
        None => {
            // Positions count from the first run's start; a tape that records none, from its first record.
            let first = match began.first() {
                Some(&position) => position,
                None => 0,
            };
            let mut chosen: BTreeSet<u64> = BTreeSet::new();
            for position in [first + 30_000, first + 1_000_000] {
                if position + 1 < records {
                    chosen.insert(at(position));
                }
            }
            if let Some(&second) = began.get(1) {
                // A second run's start is after the first's, so it is not position 0.
                chosen.insert(at(second - 1));
            }
            if records > 2_000 {
                chosen.insert(at(records - 1_001));
            }
            chosen.insert(at(records / 2));
            chosen
        }
    };
    let position_of: std::collections::HashMap<u64, usize> = seqs.iter().enumerate().map(|(i, &seq)| (seq, i)).collect();
    // The adversary is placed where forgetting the decoder can change what is published: a record
    // whose next one is in the same run. A run's start makes every decoder new.
    let inside_a_run = |cut: u64| -> Result<(), String> {
        let Some(&position) = position_of.get(&cut) else {
            return Err(format!("{cut} is no record's sequence number on this tape"));
        };
        if position + 1 >= records {
            return Err(format!("{cut} is the tape's last record read, so nothing follows it"));
        }
        if began.contains(&(position + 1)) {
            return Err(format!("the record after {cut} begins a run, which resets the decoder"));
        }
        Ok(())
    };
    for &cut in &cuts {
        if !position_of.contains_key(&cut) {
            return Err(format!("cut {cut} is no record's sequence number on this tape").into());
        }
    }
    let adversary: Option<u64> = match adversary {
        Some(Some(cut)) => {
            inside_a_run(cut).map_err(|why| format!("forget_decoder={cut} is refused: {why}"))?;
            Some(cut)
        }
        Some(None) => Some(
            cuts.iter()
                .copied()
                .find(|&cut| inside_a_run(cut).is_ok())
                .ok_or("forget_decoder=first: no cut is followed by a record of the same run")?,
        ),
        None => None,
    };
    if let Some(cut) = adversary {
        cuts.insert(cut);
    }
    let began_seqs: Vec<u64> = began.iter().map(|&position| seqs[position]).collect();
    let cut_list: Vec<u64> = cuts.iter().copied().collect();
    line(format!(
        "{{\"tape\":{:?},\"records\":{records},\"first_seq\":{},\"last_seq\":{},\"runs_began_at\":{began_seqs:?},\"cuts\":{cut_list:?},\"adversary\":{}}}",
        dir.display().to_string(),
        seqs[0],
        seqs[records - 1],
        match adversary {
            Some(cut) => cut.to_string(),
            None => "null".to_owned(),
        },
    ));
    drop(seqs);

    // The positions where each resumed publisher's whole state is compared.
    let horizons: std::collections::BTreeMap<u64, usize> = cuts
        .iter()
        .map(|&cut| (cut, (position_of[&cut] + horizon).min(records - 1)))
        .collect();
    let horizon_positions: BTreeSet<usize> = horizons.values().copied().collect();

    // The first pass.
    let mut reader1 = reader(&dir, &blobs)?;
    let mut publisher = Publisher::new(Fold::with_blob_store(reader1.blob_store()));
    let mut chains: Vec<[u8; 32]> = Vec::with_capacity(records);
    let mut horizon_sha: std::collections::BTreeMap<usize, [u8; 32]> = std::collections::BTreeMap::new();
    let started = Instant::now();
    let mut taken = 0usize;
    while taken < records {
        let Some(env) = reader1.read_next()? else { break };
        let published = publisher.take(&env)?.ok_or("a whole fold steps on every receipt")?;
        chains.push(published.chain);
        let cut = env.seq.0;
        let position = taken;
        taken += 1;
        if cuts.contains(&cut) {
            let encode = Instant::now();
            let bytes = publisher.snapshot()?;
            let encode_ms = encode.elapsed().as_millis();
            fs::write(work.join(format!("snapshot_{cut}.bin")), &bytes)?;
            line(format!(
                "{{\"pass\":\"straight\",\"snapshot_at\":{cut},\"bytes\":{},\"sha256\":\"{}\",\"encode_ms\":{encode_ms},\"listings\":{}}}",
                bytes.len(),
                hex(&sha256(&bytes)),
                match publisher.view().census().iter().find(|(name, _)| *name == "listings") {
                    Some((_, held)) => held.to_string(),
                    None => "null".to_owned(),
                },
            ));
        }
        if horizon_positions.contains(&position) {
            horizon_sha.insert(position, sha256(&publisher.snapshot()?));
        }
    }
    let last = chains.len().checked_sub(1).ok_or("the tape has no records")?;
    line(format!(
        "{{\"pass\":\"straight\",\"records\":{},\"ms\":{},\"final_chain\":\"{}\"}}",
        chains.len(),
        started.elapsed().as_millis(),
        hex(&chains[last]),
    ));
    drop(publisher);

    // One resumed pass per cut, and the adversary. A snapshot's bytes and their re-encoding are
    // compared by digest, so the two are never held at once beside the state they encode.
    let mut failures = 0u32;
    let mut runs: Vec<(u64, bool)> = cuts.iter().map(|&cut| (cut, false)).collect();
    if let Some(cut) = adversary {
        runs.push((cut, true));
    }
    for (cut, forgetting) in runs {
        let file = work.join(format!("snapshot_{cut}.bin"));
        let bytes = fs::read(&file)?;
        let written = sha256(&bytes);
        let decode = Instant::now();
        let resumed = Publisher::resume(&bytes, Some(reader1.blob_store()))?;
        let decode_ms = decode.elapsed().as_millis();
        drop(bytes);
        let identical = sha256(&resumed.snapshot()?) == written;
        let mut resumed = if forgetting {
            drop(resumed);
            Publisher::resume(&forget_decoder(&fs::read(&file)?)?, Some(reader1.blob_store()))?
        } else {
            resumed
        };
        let horizon_at = horizons[&cut];
        let mut reader2 = reader(&dir, &blobs)?;
        let started = Instant::now();
        let mut first_divergence = None;
        let mut horizon_equal = None;
        let mut steps = 0u64;
        let cut_position = position_of[&cut];
        let mut position = 0usize;
        while let Some(env) = reader2.read_next()? {
            let seq = env.seq.0;
            position += 1;
            if position - 1 <= cut_position {
                continue;
            }
            let Some(expected) = chains.get(position - 1) else { break };
            let published = resumed.take(&env)?.ok_or("a whole fold steps on every receipt")?;
            steps += 1;
            if published.chain != *expected {
                first_divergence = Some(seq);
                break;
            }
            if position - 1 == horizon_at {
                horizon_equal = Some(sha256(&resumed.snapshot()?) == horizon_sha[&horizon_at]);
            }
        }
        let held = identical && first_divergence.is_none() && horizon_equal == Some(true);
        if !forgetting && !held {
            failures += 1;
        }
        // An adversary that publishes the straight chain to the end shows the control could not
        // fail on this tape after its cut.
        if forgetting && first_divergence.is_none() {
            failures += 1;
        }
        line(format!(
            "{{\"pass\":\"{}\",\"cut\":{cut},\"decode_ms\":{decode_ms},\"reencoding_identical\":{identical},\"steps_compared\":{steps},\"first_divergence\":{},\"state_equal_at\":{},\"state_equal\":{},\"ms\":{}}}",
            if forgetting { "adversary_forget_decoder" } else { "resumed" },
            match first_divergence {
                Some(seq) => seq.to_string(),
                None => "null".to_owned(),
            },
            horizon_at,
            match horizon_equal {
                Some(equal) => equal.to_string(),
                None => "null".to_owned(),
            },
            started.elapsed().as_millis(),
        ));
        drop(resumed);
    }
    for cut in &cuts {
        let _ = fs::remove_file(work.join(format!("snapshot_{cut}.bin")));
    }
    if failures > 0 {
        return Err(format!(
            "{failures} pass(es) failed: a resumed pass that did not publish the straight pass's chain, or an adversary that did"
        )
        .into());
    }
    Ok(())
}
