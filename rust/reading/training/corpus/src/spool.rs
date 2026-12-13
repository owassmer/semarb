//! The spool: a tape's public evidence, decoded once.
//!
//! `corpus spool` folds a tape and writes every public item (`harvest`) in tape order to
//! `events.jsonl`, each body a served source carried inline to `blobs/<sha256>`, and
//! `manifest.json`: the tape, the receipt it was read through, the decoder's identity (the corpus
//! binary, which links the one codec), the harvest's accounting, and the file's digest. Every
//! channel reads the spool and none decodes the tape again; a new decoder makes a new spool.

use std::collections::HashMap;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::Path;
use std::sync::Mutex;

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::harvest::{self, Item, Stretch, Summary};
use crate::{hex, Out};

fn manifest(dir: &Path) -> Result<serde_json::Value, String> {
    let path = dir.join("manifest.json");
    let file = File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    serde_json::from_reader(BufReader::new(file)).map_err(|e| format!("{}: {e}", path.display()))
}

/// One harvested item of one run, with the digests that decide repeats.
#[derive(Serialize, Deserialize)]
struct PartLine {
    subject: String,
    content: String,
    item: Item,
}

fn lock<T>(m: &Mutex<T>) -> Result<std::sync::MutexGuard<'_, T>, String> {
    match m.lock() {
        Ok(guard) => Ok(guard),
        Err(_) => Err("a worker panicked while holding the spool's queue".to_owned()),
    }
}

/// Fold one stretch into its part file, writing the bodies served sources carried inline.
fn write_part(tape_dir: &Path, tape_id: &str, stretch: &Stretch, part: &Path, blobs: &Path) -> Result<Summary, String> {
    let file = File::create_new(part).map_err(|e| format!("{}: {e}", part.display()))?;
    let mut writer = BufWriter::new(file);
    let summary = harvest::harvest_stretch(tape_dir, tape_id, stretch, |keyed| {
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
        let line = PartLine { subject: hex(&keyed.subject), content: hex(&keyed.content), item: keyed.harvested.item };
        serde_json::to_writer(&mut writer, &line).map_err(|e| e.to_string())?;
        writer.write_all(b"\n").map_err(|e| format!("{}: {e}", part.display()))
    })?;
    writer.flush().map_err(|e| format!("{}: {e}", part.display()))?;
    Ok(summary)
}

/// Fold one tape into one spool with `workers` threads. Each run of the tape is folded on its own
/// from its `Began` record, where its decoders start afresh; the runs are merged in tape order and
/// an item repeating its subject's last content from an earlier run is a repeat, decided by the
/// same keys one pass uses, so the spool is the one pass's.
pub fn write(tape_dir: &Path, tape_id: &str, out: &Path, workers: usize) -> Result<serde_json::Value, String> {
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
                    let result = write_part(tape_dir, tape_id, &stretches[i], &part, &blobs);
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
    let mut last: HashMap<String, String> = HashMap::new();
    for (i, result) in results.into_iter().enumerate() {
        let Some(result) = result else { return Err(format!("run {i} was never folded")) };
        summary.absorb(result?);
        let part = parts.join(format!("{i:06}.jsonl"));
        let file = File::open(&part).map_err(|e| format!("{}: {e}", part.display()))?;
        for line in BufReader::with_capacity(1 << 20, file).lines() {
            let line = line.map_err(|e| format!("{}: {e}", part.display()))?;
            let PartLine { subject, content, item } =
                serde_json::from_str(&line).map_err(|e| format!("{}: {e}", part.display()))?;
            if last.get(&subject) == Some(&content) {
                let kind = item.kind();
                let items = summary.items.entry(kind).or_default();
                *items = items.checked_sub(1).ok_or("a repeat across runs of an item never counted")?;
                *summary.repeats.entry(kind).or_default() += 1;
                continue;
            }
            last.insert(subject, content);
            events.put_line(&item)?;
        }
        std::fs::remove_file(&part).map_err(|e| format!("{}: {e}", part.display()))?;
    }
    std::fs::remove_dir(&parts).map_err(|e| format!("{}: {e}", parts.display()))?;
    let manifest = serde_json::json!({
        "spool": 1,
        "tape": tape_id,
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
/// order given, which must be the order the items became known.
pub fn write_items(items: &[Item], tape_id: &str, out: &Path) -> Result<serde_json::Value, String> {
    std::fs::create_dir_all(out).map_err(|e| format!("{}: {e}", out.display()))?;
    let decoder = crate::generator("corpus")?;
    let mut events = Out::create(out, "events")?;
    for item in items {
        events.put_line(item)?;
    }
    let manifest = serde_json::json!({
        "spool": 1,
        "tape": tape_id,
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

/// Read a spool's items in tape order, and hold its events to the digest its manifest states;
/// the manifest.
pub fn read(dir: &Path, mut each: impl FnMut(Item) -> Result<(), String>) -> Result<serde_json::Value, String> {
    let manifest = manifest(dir)?;
    let stated = manifest
        .get("files")
        .and_then(|f| f.get("events"))
        .and_then(|e| e.get("sha256"))
        .and_then(serde_json::Value::as_str)
        .ok_or("the spool's manifest states no digest of its events")?
        .to_owned();
    let path = dir.join("events.jsonl");
    let file = File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut reader = BufReader::with_capacity(1 << 20, file);
    let mut hash = Sha256::new();
    let mut line = String::new();
    let mut n: u64 = 0;
    loop {
        line.clear();
        let read = reader.read_line(&mut line).map_err(|e| format!("{}: {e}", path.display()))?;
        if read == 0 {
            break;
        }
        n += 1;
        hash.update(line.as_bytes());
        let item: Item = serde_json::from_str(&line).map_err(|e| format!("{}:{n}: {e}", path.display()))?;
        each(item)?;
    }
    if hex(&hash.finalize()) != stated {
        return Err(format!("{}: its bytes differ from the digest its manifest states", path.display()));
    }
    Ok(manifest)
}
