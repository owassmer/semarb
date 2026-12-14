//! The spool: a tape's public evidence, decoded once.
//!
//! `corpus spool` folds a tape, reading the governing bodies it cites from a content-addressed
//! blob store, and writes every public item (`harvest`) in tape order to `events.jsonl`, each body
//! a served source carried inline to `blobs/<sha256>`, and `manifest.json`: the tape, the blob
//! store, the first and the last receipt read (`from`, `through`), the decoder's identity (the corpus binary, which links the one codec), the harvest's accounting,
//! and the file's digest. Every channel reads the spool and none decodes the tape again; a new
//! decoder makes a new spool. A build reads its spools, one per tape, as one stream in receipt
//! order (`merged`). Each line of `events.jsonl` carries its item's repeat keys (`harvest::keys`), so a
//! reader decides repeats without deriving them again.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::harvest::{self, Item, Stretch, Summary};
use crate::record::Receipt;
use crate::{hex, Out, Sha};

// classified(wire_fact): the spool format this module writes, stated in SCHEMA.md
/// The spool format `write` and `write_items` write and every reader requires.
pub const FORMAT: u64 = 3;

/// A spool's manifest, held to the spool format this crate reads.
pub(crate) fn manifest(dir: &Path) -> Result<serde_json::Value, String> {
    let path = dir.join("manifest.json");
    let file = File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let manifest: serde_json::Value =
        serde_json::from_reader(BufReader::new(file)).map_err(|e| format!("{}: {e}", path.display()))?;
    if manifest.get("spool").and_then(serde_json::Value::as_u64) != Some(FORMAT) {
        return Err(format!("{}: not a spool of format {FORMAT}", path.display()));
    }
    Ok(manifest)
}

/// The digest and the line count of the prefix of `events.jsonl` a spool's manifest seals: what a
/// reader reads, whatever a follower has appended since.
pub(crate) fn sealed(dir: &Path, manifest: &serde_json::Value) -> Result<(String, u64), String> {
    let events = manifest.get("files").and_then(|f| f.get("events"));
    let digest = events.and_then(|e| e.get("sha256")).and_then(serde_json::Value::as_str);
    let lines = events.and_then(|e| e.get("lines")).and_then(serde_json::Value::as_u64);
    match (digest, lines) {
        (Some(digest), Some(lines)) => Ok((digest.to_owned(), lines)),
        (None, _) | (_, None) => Err(format!("{}: the manifest seals no prefix of its events", dir.display())),
    }
}

/// Whether `next` may follow `previous` on one tape: no earlier on the tape, no earlier on its cut
/// clock, and cut no earlier than it was stamped.
fn follows(previous: &Receipt, next: &Receipt) -> bool {
    next.tape == previous.tape && next.seq >= previous.seq && next.cut_ns >= previous.cut_ns && next.cut_ns >= next.wall_ns
}

/// One line of a spool: an item, with the keys that decide whether it repeats its subject.
#[derive(Serialize, Deserialize)]
struct Line {
    subject: String,
    content: String,
    item: Item,
}

/// A spool line's item and its repeat keys: the subject's and the content's.
pub fn parse_line(line: &str) -> Result<(Item, Sha, Sha), String> {
    let Line { subject, content, item } = serde_json::from_str(line).map_err(|e| e.to_string())?;
    Ok((item, crate::unhex(&subject)?, crate::unhex(&content)?))
}

/// A line of a run's part file: `<kind> <subject> <content> <cut_ns>\t<item>`, so a merge reads the
/// keys and the cut clock without parsing the item.
fn part_line(kind: &str, subject: &Sha, content: &Sha, cut_ns: u64, item: &[u8]) -> Vec<u8> {
    let mut line = format!("{kind} {} {} {cut_ns}\t", hex(subject), hex(content)).into_bytes();
    line.extend_from_slice(item);
    line.push(b'\n');
    line
}

/// A spool line from its keys and an item already serialized.
fn spool_line(subject: &str, content: &str, item: &[u8]) -> Vec<u8> {
    let mut line = format!("{{\"subject\":\"{subject}\",\"content\":\"{content}\",\"item\":").into_bytes();
    line.extend_from_slice(item);
    line.extend_from_slice(b"}\n");
    line
}

fn lock<T>(m: &Mutex<T>) -> Result<std::sync::MutexGuard<'_, T>, String> {
    match m.lock() {
        Ok(guard) => Ok(guard),
        Err(_) => Err("a worker panicked while holding the spool's queue".to_owned()),
    }
}

/// Fold one stretch into its part file, writing the bodies served sources carried inline.
fn write_part(
    tape_dir: &Path,
    blob_dir: &Path,
    tape_id: &str,
    stretch: &Stretch,
    part: &Path,
    blobs: &Path,
) -> Result<Summary, String> {
    let file = File::create_new(part).map_err(|e| format!("{}: {e}", part.display()))?;
    let mut writer = BufWriter::new(file);
    let summary = harvest::harvest_stretch(tape_dir, blob_dir, tape_id, stretch, |keyed| {
        if let (Some(bytes), Item::Served(served)) = (&keyed.harvested.body, &keyed.harvested.item) {
            if let Some(sha) = &served.inline_body {
                let path = blobs.join(sha);
                match File::create_new(&path) {
                    Ok(mut f) => f.write_all(bytes).map_err(|e| format!("{}: {e}", path.display()))?,
                    Err(e) => {
                        if e.kind() != std::io::ErrorKind::AlreadyExists {
                            return Err(format!("{}: {e}", path.display()));
                        }
                    }
                }
            }
        }
        let item = serde_json::to_vec(&keyed.harvested.item).map_err(|e| e.to_string())?;
        let kind = keyed.harvested.item.kind();
        let line = part_line(kind, &keyed.subject, &keyed.content, keyed.harvested.item.received().cut_ns, &item);
        writer.write_all(&line).map_err(|e| format!("{}: {e}", part.display()))
    })?;
    writer.flush().map_err(|e| format!("{}: {e}", part.display()))?;
    Ok(summary)
}

/// A receipt read in a run folded on its own, put on the whole tape's cut clock: no earlier than
/// the greatest stamp of the runs before it.
fn lift(receipt: &mut Receipt, base: u64) {
    receipt.cut_ns = receipt.cut_ns.max(base);
}

/// Fold one tape into one spool with `workers` threads. Each run of the tape is folded on its own
/// from its `Began` record, where its decoders start afresh; the runs are merged in tape order,
/// each run's receipts put on the whole tape's cut clock, and an item repeating its subject's last
/// content from an earlier run is a repeat, decided by the same keys one pass uses, so the spool is
/// the one pass's.
pub fn write(
    tape_dir: &Path,
    blob_dir: &Path,
    tape_id: &str,
    out: &Path,
    workers: usize,
) -> Result<serde_json::Value, String> {
    let blobs = out.join("blobs");
    let parts = out.join("runs");
    for dir in [&blobs, &parts] {
        std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    }
    let decoder = crate::generator("corpus")?;
    let began = harvest::runs(tape_dir)?;
    let mut stretches: Vec<Stretch> = Vec::new();
    if began.first() != Some(&0) {
        stretches.push(Stretch { began: None, until: began.first().copied() });
    }
    for (i, b) in began.iter().enumerate() {
        stretches.push(Stretch { began: Some(*b), until: began.get(i + 1).copied() });
    }
    let queue: Mutex<Vec<usize>> = Mutex::new((0..stretches.len()).rev().collect());
    let results: Mutex<Vec<Option<Result<Summary, String>>>> = Mutex::new((0..stretches.len()).map(|_| None).collect());
    std::thread::scope(|scope| -> Result<(), String> {
        let mut handles = Vec::new();
        for _ in 0..workers.min(stretches.len()) {
            handles.push(scope.spawn(|| -> Result<(), String> {
                loop {
                    let Some(i) = lock(&queue)?.pop() else { return Ok(()) };
                    let part = parts.join(format!("{i:06}.jsonl"));
                    let result = write_part(tape_dir, blob_dir, tape_id, &stretches[i], &part, &blobs);
                    lock(&results)?[i] = Some(result);
                }
            }));
        }
        for handle in handles {
            match handle.join() {
                Ok(done) => done?,
                Err(_) => return Err("a spool worker panicked".to_owned()),
            }
        }
        Ok(())
    })?;
    let results = match results.into_inner() {
        Ok(r) => r,
        Err(_) => return Err("a worker panicked while holding the spool's results".to_owned()),
    };
    let mut events = Out::create(out, "events")?;
    let mut summary = Summary::default();
    let mut last: HashMap<Sha, Sha> = HashMap::new();
    let mut base: u64 = 0;
    for (i, result) in results.into_iter().enumerate() {
        let Some(result) = result else { return Err(format!("run {i} was never folded")) };
        let mut run = result?;
        for receipt in [&mut run.from, &mut run.through].into_iter().flatten() {
            lift(receipt, base);
        }
        let next = base.max(run.clock);
        run.clock = next;
        summary.absorb(run);
        let part = parts.join(format!("{i:06}.jsonl"));
        let file = File::open(&part).map_err(|e| format!("{}: {e}", part.display()))?;
        for line in BufReader::new(file).lines() {
            let line = line.map_err(|e| format!("{}: {e}", part.display()))?;
            let (prefix, item) = line.split_once('\t').ok_or_else(|| format!("{}: a line without its keys", part.display()))?;
            let mut keys = prefix.split(' ');
            let (Some(kind), Some(subject), Some(content), Some(cut), None) =
                (keys.next(), keys.next(), keys.next(), keys.next(), keys.next())
            else {
                return Err(format!("{}: a line whose keys are not kind, subject, content and cut", part.display()));
            };
            let kind = harvest::ITEM_KINDS
                .iter()
                .copied()
                .find(|k| *k == kind)
                .ok_or_else(|| format!("{}: no item is a {kind}", part.display()))?;
            let cut: u64 = cut.parse().map_err(|e| format!("{}: {e}", part.display()))?;
            let (subject_key, content_key) = (crate::unhex(subject)?, crate::unhex(content)?);
            if last.get(&subject_key) == Some(&content_key) {
                let items = summary.items.entry(kind).or_default();
                *items = items.checked_sub(1).ok_or("a repeat across runs of an item never counted")?;
                *summary.repeats.entry(kind).or_default() += 1;
                continue;
            }
            last.insert(subject_key, content_key);
            if cut >= base {
                events.put_raw(&spool_line(subject, content, item.as_bytes()))?;
            } else {
                let mut parsed: Item = serde_json::from_str(item).map_err(|e| format!("{}: {e}", part.display()))?;
                lift(parsed.received_mut(), base);
                let lifted = serde_json::to_vec(&parsed).map_err(|e| e.to_string())?;
                events.put_raw(&spool_line(subject, content, &lifted))?;
            }
        }
        std::fs::remove_file(&part).map_err(|e| format!("{}: {e}", part.display()))?;
        base = next;
    }
    std::fs::remove_dir(&parts).map_err(|e| format!("{}: {e}", parts.display()))?;
    let manifest = serde_json::json!({
        "spool": FORMAT,
        "tape": tape_id,
        "blob_store": blob_dir.display().to_string(),
        "from": summary.from,
        "through": summary.through,
        "runs": began,
        "decoder": decoder,
        "harvest": summary.report(),
        "files": { "events": events.close()? },
    });
    let path = out.join("manifest.json");
    let bytes = serde_json::to_vec_pretty(&manifest).map_err(|e| e.to_string())?;
    File::create_new(&path)
        .and_then(|mut f| f.write_all(&bytes))
        .map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(manifest)
}

/// Write a spool from items another reader produced (an archive's importer, a fixture), in the
/// order given, which must be the order the items became known on that one tape.
pub fn write_items(items: &[Item], tape_id: &str, out: &Path) -> Result<serde_json::Value, String> {
    std::fs::create_dir_all(out).map_err(|e| format!("{}: {e}", out.display()))?;
    let decoder = crate::generator("corpus")?;
    let mut events = Out::create(out, "events")?;
    let mut previous: Option<&Receipt> = None;
    for item in items {
        let at = item.received();
        let in_order = match previous {
            Some(p) => follows(p, at),
            None => at.tape == tape_id && at.cut_ns >= at.wall_ns,
        };
        if !in_order {
            return Err(format!("an item at {}:{} out of order on tape {tape_id}", at.tape, at.seq));
        }
        previous = Some(at);
        let (subject, content) = harvest::keys(item)?;
        events.put_line(&Line { subject: hex(&subject), content: hex(&content), item: item.clone() })?;
    }
    let manifest = serde_json::json!({
        "spool": FORMAT,
        "tape": tape_id,
        "from": items.first().map(Item::received),
        "through": items.last().map(Item::received),
        "decoder": decoder,
        "files": { "events": events.close()? },
    });
    let path = out.join("manifest.json");
    let bytes = serde_json::to_vec_pretty(&manifest).map_err(|e| e.to_string())?;
    File::create_new(&path)
        .and_then(|mut f| f.write_all(&bytes))
        .map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(manifest)
}

/// One spool's events, read line by line, each held to follow the one before on the spool's tape,
/// and all of them to the digest the spool's manifest states.
struct Lane {
    path: PathBuf,
    tape: String,
    reader: BufReader<File>,
    hash: Sha256,
    stated: String,
    sealed_lines: u64,
    lines: u64,
    /// The next item, with its subject key and content key.
    head: Option<(Item, Sha, Sha)>,
    last: Option<Receipt>,
    done: bool,
}

impl Lane {
    fn open(dir: &Path) -> Result<(Lane, serde_json::Value), String> {
        let manifest = manifest(dir)?;
        let (stated, sealed_lines) = sealed(dir, &manifest)?;
        let tape = manifest
            .get("tape")
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| format!("{}: the manifest names no tape", dir.display()))?
            .to_owned();
        let path = dir.join("events.jsonl");
        let file = File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let lane = Lane {
            path,
            tape,
            reader: BufReader::new(file),
            hash: Sha256::new(),
            stated,
            sealed_lines,
            lines: 0,
            head: None,
            last: None,
            done: false,
        };
        Ok((lane, manifest))
    }

    /// Read the next item into `head`; at the end, hold the bytes read to the stated digest.
    fn advance(&mut self) -> Result<(), String> {
        self.head = None;
        if self.done {
            return Ok(());
        }
        if self.lines == self.sealed_lines {
            self.done = true;
            if hex(&std::mem::take(&mut self.hash).finalize()) != self.stated {
                return Err(format!("{}: its bytes differ from the digest its manifest states", self.path.display()));
            }
            return Ok(());
        }
        let mut line = String::new();
        if self.reader.read_line(&mut line).map_err(|e| format!("{}: {e}", self.path.display()))? == 0 {
            return Err(format!("{}: fewer lines than its manifest seals", self.path.display()));
        }
        self.lines += 1;
        self.hash.update(line.as_bytes());
        let Line { subject, content, item } =
            serde_json::from_str(&line).map_err(|e| format!("{}:{}: {e}", self.path.display(), self.lines))?;
        let at = item.received();
        let in_order = match &self.last {
            Some(previous) => follows(previous, at),
            None => at.tape == self.tape && at.cut_ns >= at.wall_ns,
        };
        if !in_order {
            return Err(format!("{}:{}: an item out of order on tape {}", self.path.display(), self.lines, self.tape));
        }
        self.last = Some(at.clone());
        self.head = Some((item, crate::unhex(&subject)?, crate::unhex(&content)?));
        Ok(())
    }
}

/// What a merged read left aside.
#[derive(Debug, Default, Serialize)]
pub struct Merge {
    /// Items repeating their subject's last content, read from another tape.
    pub repeats: BTreeMap<&'static str, u64>,
}

/// Read spools, one per tape, as one stream in receipt order (the cut clock, then the tape, then
/// `seq`), handing each item to `each` with the index of its spool. An item repeating its
/// subject's last content, on whichever tape, is a repeat, decided by the keys a harvest uses. The
/// spools' manifests, in the order given.
pub fn merged(
    dirs: &[PathBuf],
    mut each: impl FnMut(Item, usize) -> Result<(), String>,
) -> Result<(Vec<serde_json::Value>, Merge), String> {
    let mut lanes = Vec::with_capacity(dirs.len());
    let mut manifests = Vec::with_capacity(dirs.len());
    let mut tapes = HashSet::new();
    for dir in dirs {
        let (mut lane, manifest) = Lane::open(dir)?;
        if !tapes.insert(lane.tape.clone()) {
            return Err(format!("two spools of tape {}", lane.tape));
        }
        lane.advance()?;
        lanes.push(lane);
        manifests.push(manifest);
    }
    let mut last: HashMap<Sha, Sha> = HashMap::new();
    let mut merge = Merge::default();
    loop {
        let mut next: Option<usize> = None;
        for (i, lane) in lanes.iter().enumerate() {
            let Some((head, _, _)) = &lane.head else { continue };
            let earlier = match next.and_then(|j| lanes[j].head.as_ref()) {
                Some((best, _, _)) => head.received() < best.received(),
                None => true,
            };
            if earlier {
                next = Some(i);
            }
        }
        let Some(i) = next else { break };
        let Some((item, subject, content)) = lanes[i].head.take() else {
            return Err("a lane chosen with no item".to_owned());
        };
        lanes[i].advance()?;
        if last.get(&subject) == Some(&content) {
            *merge.repeats.entry(item.kind()).or_default() += 1;
            continue;
        }
        last.insert(subject, content);
        each(item, i)?;
    }
    Ok((manifests, merge))
}

/// Read one spool's items in tape order, and hold its events to the digest its manifest states;
/// the manifest.
pub fn read(dir: &Path, mut each: impl FnMut(Item) -> Result<(), String>) -> Result<serde_json::Value, String> {
    let (manifests, _) = merged(&[dir.to_path_buf()], |item, _| each(item))?;
    manifests.into_iter().next().ok_or_else(|| format!("{}: no manifest read", dir.display()))
}

/// Write a spool's manifest whole and in place of the last: to a new file, then renamed.
fn seal_manifest(out: &Path, manifest: &serde_json::Value) -> Result<(), String> {
    let path = out.join("manifest.json");
    let staged = out.join("manifest.json.staged");
    let bytes = serde_json::to_vec_pretty(manifest).map_err(|e| e.to_string())?;
    std::fs::write(&staged, bytes).map_err(|e| format!("{}: {e}", staged.display()))?;
    std::fs::rename(&staged, &path).map_err(|e| format!("{}: {e}", path.display()))
}

/// A follower's spool: the prefix it has sealed, and what it appends after.
struct Following {
    writer: BufWriter<File>,
    hash: Sha256,
    lines: u64,
    bytes: u64,
    /// The last receipt a spool sealed before this follower started: nothing through it is
    /// written again.
    resumed_through: Option<Receipt>,
}

fn open_append(path: &Path) -> Result<File, String> {
    std::fs::OpenOptions::new().create(true).append(true).open(path).map_err(|e| format!("{}: {e}", path.display()))
}

impl Following {
    /// Open a spool to follow: a new one, or one this decoder sealed before, cut back to its
    /// sealed prefix.
    fn open(out: &Path, tape_id: &str, decoder: &crate::record::Generator) -> Result<Following, String> {
        let events = out.join("events.jsonl");
        let mut follow = Following {
            writer: BufWriter::new(open_append(&events)?),
            hash: Sha256::new(),
            lines: 0,
            bytes: 0,
            resumed_through: None,
        };
        if !out.join("manifest.json").exists() {
            return Ok(follow);
        }
        let manifest = manifest(out)?;
        if manifest.get("tape").and_then(serde_json::Value::as_str) != Some(tape_id) {
            return Err(format!("{}: a spool of another tape", out.display()));
        }
        let sealed_by = manifest.get("decoder").and_then(|d| d.get("binary_sha256")).and_then(serde_json::Value::as_str);
        if sealed_by != Some(decoder.binary_sha256.as_str()) {
            return Err(format!("{}: a spool another decoder wrote; a new decoder makes a new spool", out.display()));
        }
        let (stated, lines) = sealed(out, &manifest)?;
        let bytes = manifest
            .get("files")
            .and_then(|f| f.get("events"))
            .and_then(|e| e.get("bytes"))
            .and_then(serde_json::Value::as_u64)
            .ok_or("a sealed prefix of no length")?;
        let file = std::fs::OpenOptions::new().write(true).open(&events).map_err(|e| format!("{}: {e}", events.display()))?;
        file.set_len(bytes).map_err(|e| format!("{}: {e}", events.display()))?;
        let mut prefix = BufReader::new(File::open(&events).map_err(|e| format!("{}: {e}", events.display()))?);
        std::io::copy(&mut prefix, &mut follow.hash).map_err(|e| format!("{}: {e}", events.display()))?;
        if hex(&follow.hash.clone().finalize()) != stated {
            return Err(format!("{}: its sealed prefix differs from its digest", events.display()));
        }
        follow.lines = lines;
        follow.bytes = bytes;
        follow.writer = BufWriter::new(open_append(&events)?);
        follow.resumed_through = manifest
            .get("through")
            .filter(|v| !v.is_null())
            .cloned()
            .map(serde_json::from_value::<Receipt>)
            .transpose()
            .map_err(|e| format!("{}: {e}", out.display()))?;
        Ok(follow)
    }

    fn put(&mut self, line: &[u8]) -> Result<(), String> {
        self.writer.write_all(line).map_err(|e| format!("events.jsonl: {e}"))?;
        self.hash.update(line);
        self.lines += 1;
        self.bytes += crate::count(line.len());
        Ok(())
    }
}

/// Follow a tape as it is written (`harvest::harvest_follow`): append each new public item to the
/// spool's `events.jsonl` as the tape is folded, and each time the tape has been read to its end,
/// seal the prefix written so far in `manifest.json` (its digest, lines and bytes, and the first
/// and last receipt read), then wait `wait` and read on, for `rounds` ends where it is given and
/// for as long as the tape is written where it is not. A reader of the spool reads its sealed
/// prefix alone. A follower started on a spool the same decoder sealed before folds the tape again
/// from its first record, writing nothing through the sealed receipt, and appends after it.
pub fn follow(
    tape_dir: &Path,
    blob_dir: &Path,
    tape_id: &str,
    out: &Path,
    wait: std::time::Duration,
    rounds: Option<u64>,
) -> Result<serde_json::Value, String> {
    let blobs = out.join("blobs");
    std::fs::create_dir_all(&blobs).map_err(|e| format!("{}: {e}", blobs.display()))?;
    let decoder = crate::generator("corpus")?;
    let spool = std::cell::RefCell::new(Following::open(out, tape_id, &decoder)?);
    let mut ends: u64 = 0;
    let mut last: Option<serde_json::Value> = None;
    harvest::harvest_follow(
        tape_dir,
        blob_dir,
        tape_id,
        |keyed| {
            let mut spool = spool.borrow_mut();
            let at = keyed.harvested.item.received();
            if spool.resumed_through.as_ref().is_some_and(|through| at.tape == through.tape && at.seq <= through.seq) {
                return Ok(());
            }
            if let (Some(bytes), Item::Served(served)) = (&keyed.harvested.body, &keyed.harvested.item) {
                if let Some(sha) = &served.inline_body {
                    let path = blobs.join(sha);
                    if !path.exists() {
                        std::fs::write(&path, bytes).map_err(|e| format!("{}: {e}", path.display()))?;
                    }
                }
            }
            let item = serde_json::to_vec(&keyed.harvested.item).map_err(|e| e.to_string())?;
            spool.put(&spool_line(&hex(&keyed.subject), &hex(&keyed.content), &item))
        },
        |summary| {
            let mut spool = spool.borrow_mut();
            spool.writer.flush().map_err(|e| format!("events.jsonl: {e}"))?;
            let manifest = serde_json::json!({
                "spool": FORMAT,
                "tape": tape_id,
                "blob_store": blob_dir.display().to_string(),
                "from": summary.from,
                "through": summary.through,
                "decoder": decoder,
                "harvest": summary.report(),
                "following": {"reads_on_after_seconds": wait.as_secs()},
                "files": { "events": {
                    "path": "events.jsonl",
                    "sha256": hex(&spool.hash.clone().finalize()),
                    "lines": spool.lines,
                    "bytes": spool.bytes,
                } },
            });
            seal_manifest(out, &manifest)?;
            last = Some(manifest);
            ends += 1;
            if rounds.is_some_and(|r| ends >= r) {
                return Ok(false);
            }
            std::thread::sleep(wait);
            Ok(true)
        },
    )?;
    last.ok_or_else(|| "a follower that never read to the tape's end".to_owned())
}

#[cfg(test)]
mod tests {
    use crate::harvest::{Finalized, Item};
    use crate::record::{Frame, Name, Receipt};

    fn item(tape: &str, seq: u64, cut_ns: u64, wall_ns: u64) -> Item {
        Item::Finalized(Finalized {
            listing: Name { registry: "kalshi market".to_owned(), code: "KXS-1".to_owned() },
            received: Receipt { cut_ns, tape: tape.to_owned(), seq, wall_ns },
            frame: Frame { origin: "kalshi".to_owned(), channel: "ws/v2".to_owned(), grammar: "ws/v2".to_owned() },
        })
    }

    #[test]
    fn a_spool_refuses_items_off_its_tape_or_its_cut_clock() {
        let root = std::env::temp_dir().join(format!("corpus-spool-order-{}", std::process::id()));
        if root.exists() {
            std::fs::remove_dir_all(&root).expect("clear");
        }
        assert!(super::write_items(&[item("t", 1, 10, 10), item("u", 2, 20, 20)], "t", &root.join("a")).is_err());
        assert!(super::write_items(&[item("t", 1, 10, 10), item("t", 2, 5, 5)], "t", &root.join("b")).is_err());
        assert!(super::write_items(&[item("t", 1, 10, 12)], "t", &root.join("c")).is_err());
        assert!(super::write_items(&[item("t", 1, 10, 10), item("t", 2, 20, 15)], "t", &root.join("d")).is_ok());
        std::fs::remove_dir_all(root).expect("clean");
    }

    fn began(run_id: u64) -> tape::record::Record {
        tape::record::Record::Began { run_id, monotonic_clock: "test".to_owned(), binary_sha256: [0; 32] }
    }

    #[test]
    fn a_follower_seals_what_it_read_and_resumes_from_its_seal_reading_on() {
        let root = std::env::temp_dir().join(format!("corpus-follow-{}", std::process::id()));
        if root.exists() {
            std::fs::remove_dir_all(&root).expect("clear");
        }
        let (tape_dir, blobs, out) = (root.join("tape"), root.join("blobs"), root.join("spool"));
        std::fs::create_dir_all(&blobs).expect("blobs");
        let writer = tape::store::TapeWriter::open(&tape_dir, tape::store::TapeConfig::unbounded()).expect("tape");
        writer.append(began(1)).expect("append");
        writer.close("first").expect("close");
        let first = super::follow(&tape_dir, &blobs, "t", &out, std::time::Duration::ZERO, Some(1)).expect("follow");
        let through = |m: &serde_json::Value| m["through"]["seq"].as_u64().expect("through");
        let sealed_through = through(&first);
        assert_eq!(first["files"]["events"]["lines"], 0);
        std::fs::write(out.join("events.jsonl"), "an unsealed tail\n").expect("tail");
        let writer = tape::store::TapeWriter::open(&tape_dir, tape::store::TapeConfig::unbounded()).expect("reopen");
        writer.append(began(2)).expect("append");
        writer.close("second").expect("close");
        let second = super::follow(&tape_dir, &blobs, "t", &out, std::time::Duration::ZERO, Some(1)).expect("resume");
        assert!(through(&second) > sealed_through, "the follower reads on past its seal");
        assert_eq!(second["files"]["events"]["bytes"], 0);
        assert_eq!(std::fs::metadata(out.join("events.jsonl")).expect("events").len(), 0, "the unsealed tail is cut back");
        let mut manifest = second;
        manifest["decoder"]["binary_sha256"] = serde_json::Value::from("0".repeat(64));
        std::fs::write(out.join("manifest.json"), serde_json::to_vec(&manifest).expect("json")).expect("manifest");
        let refused = super::follow(&tape_dir, &blobs, "t", &out, std::time::Duration::ZERO, Some(1)).expect_err("another decoder");
        assert!(refused.split("; ").any(|part| part == "a new decoder makes a new spool"), "{refused}");
        std::fs::remove_dir_all(root).expect("clean");
    }
}
