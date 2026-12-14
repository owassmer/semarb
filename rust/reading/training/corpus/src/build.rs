//! Building one shard from the spools of every tape it reads.
//!
//! What no part of a build may split is stated by the issuer: a listing's statements and
//! determinations belong together, and so does every sibling of each family a listing's texts join
//! (the listings declared under one parent). So the subjects are partitioned by the components of
//! the listing–parent graph: each statement joins its subject to every parent it names. A statement
//! that names no parent joins nothing; a served source version is a node of its own.
//!
//! 1. Graph: every spool is read once, each line keyed by its subject's node, and the graph's
//!    components found. A component is named by its least node, so the partition depends on the
//!    spools alone.
//! 2. Routing: every spool is read again and each line written to its component's bucket.
//! 3. Buckets: each bucket is read in receipt order across every tape and its records written
//!    (`ledger`), `workers` buckets at a time; what one holds is bounded by its components.
//! 4. Join: each kind's parts are joined in bucket order into one file, hashed and counted as it
//!    is written; a body two buckets hold is written once.
//!
//! The same spools make the same shard, byte for byte, whatever the number of workers.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use serde::Deserialize;
use sha2::{Digest, Sha256};

use crate::harvest::Item;
use crate::ledger::{self, Stats};
use crate::{count, digest, family, hex, spool, subject_key, Out, Sha, KINDS};

/// The node a spool line is about, and the edges its statement adds; no node for a measurement,
/// which no channel reads.
fn node(item: &Item) -> (Option<Sha>, Vec<Sha>) {
    match item {
        Item::Declared(d) => (Some(subject_key(&d.subject)), d.parents.iter().map(subject_key).collect()),
        Item::Determined(e) => (Some(subject_key(&e.listing)), Vec::new()),
        Item::Finalized(f) => (Some(subject_key(&f.listing)), Vec::new()),
        Item::Served(s) => (Some(digest(&["served", &s.source.registry, &s.source.code])), Vec::new()),
        Item::Measured(_) => (None, Vec::new()),
    }
}

// classified(measured_machine): edges per lock of the shared graph, so eight readers rarely wait on it
/// How many edges a reader joins per lock of the shared graph; any batch joins the same graph.
const JOIN_BATCH: usize = 1 << 16;

/// The listing–parent graph, by union and find.
#[derive(Default)]
struct Graph {
    index: HashMap<Sha, usize>,
    nodes: Vec<Sha>,
    parent: Vec<usize>,
}

impl Graph {
    fn at(&mut self, key: Sha) -> usize {
        if let Some(&i) = self.index.get(&key) {
            return i;
        }
        let i = self.nodes.len();
        self.nodes.push(key);
        self.parent.push(i);
        self.index.insert(key, i);
        i
    }

    fn find(&mut self, i: usize) -> usize {
        let mut root = i;
        while self.parent[root] != root {
            root = self.parent[root];
        }
        let mut at = i;
        while self.parent[at] != root {
            let next = self.parent[at];
            self.parent[at] = root;
            at = next;
        }
        root
    }

    fn join(&mut self, a: Sha, b: Sha) {
        let (x, y) = (self.at(a), self.at(b));
        let (rx, ry) = (self.find(x), self.find(y));
        if rx < ry {
            self.parent[ry] = rx;
        } else if ry < rx {
            self.parent[rx] = ry;
        }
    }

    /// Each node's component, named by its least node; and how many components there are.
    fn components(mut self) -> (HashMap<Sha, Sha>, u64) {
        let n = self.nodes.len();
        let mut least: HashMap<usize, Sha> = HashMap::new();
        for i in 0..n {
            let root = self.find(i);
            let key = self.nodes[i];
            let entry = least.entry(root).or_insert(key);
            if key < *entry {
                *entry = key;
            }
        }
        let mut out = HashMap::with_capacity(n);
        for i in 0..n {
            let root = self.find(i);
            if let Some(name) = least.get(&root) {
                out.insert(self.nodes[i], *name);
            }
        }
        (out, count(least.len()))
    }
}

/// The bucket of a node: its component's, or its own where no statement joined it to anything.
fn bucket_of(key: &Sha, components: &HashMap<Sha, Sha>, buckets: usize) -> usize {
    let name = match components.get(key) {
        Some(component) => component,
        None => key,
    };
    let mut word = [0u8; 8];
    word.copy_from_slice(&name[..8]);
    let buckets = u64::try_from(buckets).expect("a bucket count fits 64 bits");
    usize::try_from(u64::from_le_bytes(word) % buckets).expect("a bucket below the count fits a usize")
}

/// Run `job` on every index below `n`, `workers` at a time, collecting its results in order.
fn pool<T: Send>(n: usize, workers: usize, job: impl Fn(usize) -> Result<T, String> + Sync) -> Result<Vec<T>, String> {
    let queue: Mutex<Vec<usize>> = Mutex::new((0..n).rev().collect());
    let results: Mutex<Vec<Option<T>>> = Mutex::new((0..n).map(|_| None).collect());
    let lock_failed = || "a worker panicked holding the build's queue".to_owned();
    std::thread::scope(|scope| -> Result<(), String> {
        let mut handles = Vec::new();
        for _ in 0..workers.min(n) {
            handles.push(scope.spawn(|| -> Result<(), String> {
                loop {
                    let next = queue.lock().map_err(|_| lock_failed())?.pop();
                    let Some(i) = next else { return Ok(()) };
                    let result = job(i)?;
                    let mut slots = results.lock().map_err(|_| lock_failed())?;
                    let slot = slots.get_mut(i).ok_or("a job of no slot")?;
                    *slot = Some(result);
                }
            }));
        }
        for handle in handles {
            match handle.join() {
                Ok(done) => done?,
                Err(_) => return Err("a build worker panicked".to_owned()),
            }
        }
        Ok(())
    })?;
    let results = results.into_inner().map_err(|_| lock_failed())?;
    results.into_iter().enumerate().map(|(i, r)| r.ok_or_else(|| format!("job {i} never ran"))).collect()
}

/// A spool's events, line by line: the prefix its manifest seals, held to the digest it states.
fn lines(dir: &Path, manifest: &serde_json::Value, mut each: impl FnMut(&str) -> Result<(), String>) -> Result<u64, String> {
    let (stated, sealed_lines) = spool::sealed(dir, manifest)?;
    let path = dir.join("events.jsonl");
    let file = File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut reader = BufReader::new(file);
    let mut hash = Sha256::new();
    let mut line = String::new();
    let mut n = 0;
    while n < sealed_lines {
        line.clear();
        if reader.read_line(&mut line).map_err(|e| format!("{}: {e}", path.display()))? == 0 {
            return Err(format!("{}: fewer lines than its manifest seals", path.display()));
        }
        hash.update(line.as_bytes());
        n += 1;
        each(&line).map_err(|e| format!("{}:{n}: {e}", path.display()))?;
    }
    if hex(&hash.finalize()) != stated {
        return Err(format!("{}: its bytes differ from the digest its manifest states", path.display()));
    }
    Ok(n)
}

/// Stage 1 for one spool: write each line's node (a tag byte, 1 with the node's 32 bytes, 0 for a
/// measurement) to `keys`, and join the graph's edges.
fn key_spool(dir: &Path, manifest: &serde_json::Value, keys: &Path, graph: &Mutex<Graph>) -> Result<u64, String> {
    let file = File::create_new(keys).map_err(|e| format!("{}: {e}", keys.display()))?;
    let mut out = BufWriter::new(file);
    let mut edges: Vec<(Sha, Sha)> = Vec::new();
    let mut measured = 0;
    let join = |edges: &mut Vec<(Sha, Sha)>| -> Result<(), String> {
        let mut g = graph.lock().map_err(|_| "a worker panicked holding the graph".to_owned())?;
        for (a, b) in edges.drain(..) {
            g.join(a, b);
        }
        Ok(())
    };
    lines(dir, manifest, |line| {
        let (item, _, _) = spool::parse_line(line)?;
        let (key, parents) = node(&item);
        match key {
            Some(key) => {
                out.write_all(&[1]).and_then(|()| out.write_all(&key)).map_err(|e| format!("{}: {e}", keys.display()))?;
                for p in parents {
                    edges.push((key, p));
                }
            }
            None => {
                measured += 1;
                out.write_all(&[0]).map_err(|e| format!("{}: {e}", keys.display()))?;
            }
        }
        if edges.len() >= JOIN_BATCH {
            join(&mut edges)?;
        }
        Ok(())
    })?;
    join(&mut edges)?;
    out.flush().map_err(|e| format!("{}: {e}", keys.display()))?;
    Ok(measured)
}

/// Stage 2 for one spool: write each line to its bucket's routed file, `<route>/<bucket>.jsonl`.
fn route_spool(
    dir: &Path,
    manifest: &serde_json::Value,
    keys: &Path,
    route: &Path,
    components: &HashMap<Sha, Sha>,
    buckets: usize,
) -> Result<(), String> {
    std::fs::create_dir_all(route).map_err(|e| format!("{}: {e}", route.display()))?;
    let file = File::open(keys).map_err(|e| format!("{}: {e}", keys.display()))?;
    let mut keyed = BufReader::new(file);
    let mut writers: BTreeMap<usize, BufWriter<File>> = BTreeMap::new();
    lines(dir, manifest, |line| {
        let mut tag = [0u8; 1];
        keyed.read_exact(&mut tag).map_err(|e| format!("{}: {e}", keys.display()))?;
        if tag == [0] {
            return Ok(());
        }
        let mut key: Sha = [0; 32];
        keyed.read_exact(&mut key).map_err(|e| format!("{}: {e}", keys.display()))?;
        let bucket = bucket_of(&key, components, buckets);
        let writer = match writers.entry(bucket) {
            std::collections::btree_map::Entry::Occupied(at) => at.into_mut(),
            std::collections::btree_map::Entry::Vacant(at) => {
                let path = route.join(format!("{bucket:06}.jsonl"));
                let file = File::create_new(&path).map_err(|e| format!("{}: {e}", path.display()))?;
                at.insert(BufWriter::new(file))
            }
        };
        writer.write_all(line.as_bytes()).map_err(|e| format!("{}: {e}", route.display()))
    })?;
    for (_, mut writer) in writers {
        writer.flush().map_err(|e| format!("{}: {e}", route.display()))?;
    }
    std::fs::remove_file(keys).map_err(|e| format!("{}: {e}", keys.display()))
}

#[derive(Deserialize)]
struct BodyKey {
    sha256: String,
}

/// Stage 4: join each kind's parts in bucket order; a body is written once.
fn join_parts(out: &Path, parts: &Path, buckets: usize) -> Result<(serde_json::Value, u64), String> {
    let mut files = serde_json::Map::new();
    let mut shared_bodies = 0;
    for kind in KINDS {
        let mut file = Out::create(out, kind)?;
        let mut seen: HashSet<Sha> = HashSet::new();
        for bucket in 0..buckets {
            let path = ledger::part_path(parts, kind, bucket);
            let reader = BufReader::new(File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?);
            for line in reader.lines() {
                let mut line = line.map_err(|e| format!("{}: {e}", path.display()))?;
                if *kind == "bodies" {
                    let key: BodyKey = serde_json::from_str(&line).map_err(|e| format!("{}: {e}", path.display()))?;
                    if !seen.insert(crate::unhex(&key.sha256)?) {
                        shared_bodies += 1;
                        continue;
                    }
                }
                line.push('\n');
                file.put_raw(line.as_bytes())?;
            }
            std::fs::remove_file(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        }
        files.insert((*kind).to_owned(), file.close()?);
    }
    Ok((serde_json::Value::Object(files), shared_bodies))
}

/// Build one shard at `out` from spools, one per tape, reading the served versions' bytes from
/// their spool or from the content-addressed blob store at `blob_root`, on `workers` threads and
/// over `buckets` parts.
pub fn build(spools: &[PathBuf], blob_root: &Path, out: &Path, workers: usize, buckets: usize) -> Result<serde_json::Value, String> {
    if spools.is_empty() || workers == 0 || buckets == 0 {
        return Err("a build reads one spool or more, on one worker or more, over one bucket or more".to_owned());
    }
    let mut manifests = Vec::with_capacity(spools.len());
    let mut tapes = HashSet::new();
    for dir in spools {
        let manifest = spool::manifest(dir)?;
        let tape = manifest.get("tape").and_then(serde_json::Value::as_str).ok_or("a spool's manifest names no tape")?;
        if !tapes.insert(tape.to_owned()) {
            return Err(format!("two spools of tape {tape}"));
        }
        manifests.push(manifest);
    }
    std::fs::create_dir_all(out).map_err(|e| format!("{}: {e}", out.display()))?;
    let work = out.join(".build");
    let parts = work.join("parts");
    for dir in [work.join("keys"), work.join("route"), parts.clone()] {
        std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    }
    ledger::prepare(&parts)?;
    let generator = crate::generator("corpus")?;
    let keys = |s: usize| work.join("keys").join(format!("{s:06}.bin"));
    let route = |s: usize| work.join("route").join(format!("{s:06}"));
    let graph = Mutex::new(Graph::default());
    let measured = pool(spools.len(), workers, |s| key_spool(&spools[s], &manifests[s], &keys(s), &graph))?;
    let graph = graph.into_inner().map_err(|_| "a worker panicked holding the graph")?;
    let nodes = count(graph.nodes.len());
    let (components, component_count) = graph.components();
    pool(spools.len(), workers, |s| route_spool(&spools[s], &manifests[s], &keys(s), &route(s), &components, buckets))?;
    drop(components);
    let stats = pool(buckets, workers, |b| {
        let inputs: Vec<Option<PathBuf>> = (0..spools.len())
            .map(|s| {
                let path = route(s).join(format!("{b:06}.jsonl"));
                if path.exists() {
                    Some(path)
                } else {
                    None
                }
            })
            .collect();
        ledger::run(b, &inputs, spools, blob_root, &parts)
    })?;
    let mut total = Stats::default();
    for bucket in &stats {
        total.absorb(bucket);
    }
    let (files, shared_bodies) = join_parts(out, &parts, buckets)?;
    std::fs::remove_dir_all(&work).map_err(|e| format!("{}: {e}", work.display()))?;
    let mut spans = Vec::with_capacity(manifests.len());
    let mut sources = Vec::with_capacity(manifests.len());
    for (manifest, dir) in manifests.iter().zip(spools) {
        spans.push(crate::span(manifest)?);
        sources.push(serde_json::json!({
            "path": dir.display().to_string(),
            "tape": manifest.get("tape"),
            "decoder": manifest.get("decoder"),
            "events": manifest.get("files").and_then(|f| f.get("events")),
        }));
    }
    crate::seal(
        out,
        files,
        serde_json::json!({
            "tapes": spans,
            "spools": sources,
            "generator": generator,
            "blob_root": blob_root.display().to_string(),
            "partition": {
                "workers": workers,
                "buckets": buckets,
                "graph_nodes": nodes,
                "components": component_count,
            },
            "alignment_search": {"recent": family::RECENT, "alignment_cells": family::ALIGNMENT_CELLS},
            "measurements_left_aside": measured.iter().sum::<u64>(),
            "bodies_in_more_than_one_bucket": shared_bodies,
            "read": total,
        }),
    )
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};

    use serde_json::Value as Json;
    use sha2::{Digest, Sha256};

    use crate::harvest::{Declared, Determined, Finalized, Item, TextParam};
    use crate::record::{DeclaredField, Dimension, Frame, Name, Receipt, Unit, Value};

    fn name(registry: &str, code: &str) -> Name {
        Name { registry: registry.to_owned(), code: code.to_owned() }
    }

    fn on(tape: &str, seq: u64, cut_ns: u64) -> Receipt {
        Receipt { cut_ns, tape: tape.to_owned(), seq, wall_ns: cut_ns }
    }

    fn frame() -> Frame {
        Frame { origin: "kalshi".to_owned(), channel: "rest/events_settled".to_owned(), grammar: "rest/events_settled".to_owned() }
    }

    fn num(exact: &str) -> Value {
        Value::Number { exact: exact.to_owned() }
    }

    fn word(text: &str) -> Value {
        Value::Word { text: text.to_owned() }
    }

    fn declared(ticker: &str, series: &str, rules: &str, fields: &[(&str, Value)], at: Receipt) -> Item {
        Item::Declared(Declared {
            subject: name("kalshi market", ticker),
            constituting_source: Some(name("kalshi source", "kalshi_rulebook")),
            received: at,
            frame: frame(),
            texts: vec![TextParam {
                parameter: name("term", "primary rules"),
                source: name("kalshi market text", ticker),
                text: rules.to_owned(),
            }],
            fields: fields.iter().map(|(n, v)| DeclaredField { name: name("term", n), value: v.clone() }).collect(),
            parents: vec![name("kalshi series", series)],
            legs: Vec::new(),
        })
    }

    fn usd() -> Unit {
        Unit { numerator: Dimension::Asset { asset: name("asset", "USD") }, denominator: Some(Dimension::Count), scale: "1".to_owned() }
    }

    fn determined(ticker: &str, label: &str, payout: &str, preliminary: bool, at: Receipt) -> Item {
        Item::Determined(Determined {
            listing: name("kalshi market", ticker),
            label: label.to_owned(),
            payout: payout.to_owned(),
            unit: usd(),
            basis: None,
            preliminary,
            stated_underlying: None,
            received: at,
            frame: frame(),
        })
    }

    fn finalized(ticker: &str, at: Receipt) -> Item {
        Item::Finalized(Finalized { listing: name("kalshi market", ticker), received: at, frame: frame() })
    }

    fn fresh(tag: &str) -> PathBuf {
        let root = std::env::temp_dir().join(format!("corpus-build-{tag}-{}", std::process::id()));
        if root.exists() {
            std::fs::remove_dir_all(&root).expect("clear");
        }
        std::fs::create_dir_all(root.join("blobs")).expect("blobs");
        root
    }

    /// Spool each tape's items, build one shard over them, and check it.
    fn shard(root: &Path, out: &str, tapes: &[(&str, Vec<Item>)], workers: usize, buckets: usize) -> (PathBuf, Json) {
        let mut spools = Vec::new();
        for (tape, items) in tapes {
            let dir = root.join(format!("spool-{tape}"));
            if !dir.exists() {
                crate::spool::write_items(items, tape, &dir).expect("spool");
            }
            spools.push(dir);
        }
        let shard = root.join(out);
        let manifest = super::build(&spools, &root.join("blobs"), &shard, workers, buckets).expect("build");
        crate::check::check(&shard).expect("the shard holds what it claims");
        (shard, manifest)
    }

    fn lines(dir: &Path, kind: &str) -> Vec<Json> {
        std::fs::read_to_string(dir.join(format!("{kind}.jsonl")))
            .expect("read")
            .lines()
            .map(|l| serde_json::from_str(l).expect("json"))
            .collect()
    }

    #[test]
    fn a_determination_is_a_case_of_the_statement_in_force_and_finalizing_it_supersedes_it() {
        let root = fresh("cases");
        let items = vec![
            declared("KXA-1", "KXA", "If A is above 5, then Yes.", &[("floor strike", num("5"))], on("t", 1, 10)),
            determined("KXA-1", "yes", "1", true, on("t", 2, 20)),
            finalized("KXA-1", on("t", 3, 30)),
        ];
        let (out, manifest) = shard(&root, "shard", &[("t", items)], 1, 1);
        let (cases, statements) = (lines(&out, "cases"), lines(&out, "statements"));
        assert_eq!(cases.len(), 2);
        assert_eq!(cases[0]["outcome"]["preliminary"], true);
        assert_eq!(cases[1]["outcome"]["preliminary"], false);
        assert_eq!(cases[1]["supersedes"], cases[0]["id"]);
        assert_eq!(cases[0]["statement"], statements[0]["id"]);
        assert_eq!(cases[0]["texts"][0], statements[0]["texts"][0]["id"]);
        assert_eq!(manifest["read"]["outcomes"]["finalized_cases"], 1);
        assert_eq!(manifest["read"]["outcomes"]["with_text"], 2);
        std::fs::remove_dir_all(root).expect("clean");
    }

    #[test]
    fn an_amendment_is_a_revision_and_a_determination_with_no_statement_is_no_case() {
        let root = fresh("revisions");
        let items = vec![
            declared("KXB-1", "KXB", "If B is above 5, then Yes.", &[("floor strike", num("5"))], on("t", 1, 10)),
            declared("KXB-1", "KXB", "If B is above 6, then Yes.", &[("floor strike", num("6"))], on("t", 2, 20)),
            determined("KXZ-9", "no", "0", false, on("t", 3, 30)),
        ];
        let (out, manifest) = shard(&root, "shard", &[("t", items)], 1, 1);
        let (revisions, statements) = (lines(&out, "revisions"), lines(&out, "statements"));
        assert_eq!(revisions.len(), 1);
        assert_eq!(revisions[0]["before_statement"], statements[0]["id"]);
        assert_eq!(revisions[0]["after_statement"], statements[1]["id"]);
        assert_eq!(statements[1]["previous"], statements[0]["id"]);
        assert_eq!(revisions[0]["fields"][0]["name"]["code"], "floor strike");
        assert_eq!(revisions[0]["texts"].as_array().map(Vec::len), Some(1));
        assert!(lines(&out, "cases").is_empty());
        assert_eq!(manifest["read"]["outcomes"]["undeclared"], 1);
        std::fs::remove_dir_all(root).expect("clean");
    }

    #[test]
    fn a_listing_declared_on_one_tape_and_determined_on_the_next_is_one_case() {
        let root = fresh("tapes");
        let first = vec![declared("KXC-1", "KXC", "If C is above 5, then Yes.", &[], on("a", 1, 10))];
        let second = vec![determined("KXC-1", "no", "0", false, on("b", 1, 20))];
        let (out, manifest) = shard(&root, "shard", &[("a", first), ("b", second)], 2, 3);
        let cases = lines(&out, "cases");
        assert_eq!(cases.len(), 1);
        assert_eq!(cases[0]["declared"]["tape"], "a");
        assert_eq!(cases[0]["usable_from"]["tape"], "b");
        assert_eq!(manifest["tapes"].as_array().map(Vec::len), Some(2));
        std::fs::remove_dir_all(root).expect("clean");
    }

    /// Three markets of one series: two on one day at two strikes, one on another.
    fn series() -> Vec<Item> {
        let rules = |day: &str, strike: &str| {
            format!("If the high in New York on Dec {day}, 2026 is above {strike}\u{b0}, then the market resolves to Yes.")
        };
        let fields = |strike: &str, close: &str| {
            vec![("floor strike", num(strike)), ("close time", Value::Instant { utc_ns: close.to_owned() }), ("market type", word("binary"))]
        };
        vec![
            declared("KXHIGH-9-68", "KXHIGH", &rules("9", "68"), &fields("68", "9"), on("t", 1, 10)),
            declared("KXHIGH-10-70", "KXHIGH", &rules("10", "70"), &fields("70", "10"), on("t", 2, 20)),
            declared("KXHIGH-10-72", "KXHIGH", &rules("10", "72"), &fields("72", "10"), on("t", 3, 30)),
        ]
    }

    /// The latest choice of each slot: its compatible fields by code, none written as "none".
    fn compatible(choices: &[Json]) -> Vec<(u64, Vec<String>)> {
        let mut latest: std::collections::BTreeMap<u64, &Json> = std::collections::BTreeMap::new();
        for c in choices {
            latest.insert(c["slot"].as_u64().expect("slot"), c);
        }
        latest
            .into_iter()
            .map(|(slot, c)| {
                let ids: Vec<&Json> = c["compatible"].as_array().expect("compatible").iter().collect();
                let mut names: Vec<String> = c["candidates"]
                    .as_array()
                    .expect("candidates")
                    .iter()
                    .filter(|a| ids.contains(&&a["id"]))
                    .map(|a| match a["states"]["code"].as_str() {
                        Some(code) => code.to_owned(),
                        None => "none".to_owned(),
                    })
                    .collect();
                names.sort();
                (slot, names)
            })
            .collect()
    }

    #[test]
    fn siblings_found_a_template_and_their_slots_narrow_to_the_fields_that_covary() {
        let root = fresh("siblings");
        let (out, manifest) = shard(&root, "shard", &[("t", series())], 1, 1);
        let (templates, sites, choices) = (lines(&out, "templates"), lines(&out, "sites"), lines(&out, "choices"));
        assert_eq!(templates.len(), 1);
        assert_eq!(templates[0]["slots"], 2);
        assert_eq!(templates[0]["usable_from"]["seq"], 2);
        assert_eq!(sites.len(), 3);
        assert_eq!(sites[0]["usable_from"]["seq"], 2, "the first text is placed from the template's receipt, not its own");
        let bodies = lines(&out, "bodies");
        let last = &sites[2];
        let body = bodies.iter().find(|b| b["sha256"] == last["layer"]).expect("body")["text"].as_str().expect("text").to_owned();
        let fill = |k: usize| {
            let f = &last["fills"][k];
            let (s, e) = (f["start"].as_u64().expect("start"), f["end"].as_u64().expect("end"));
            body[usize::try_from(s).expect("s")..usize::try_from(e).expect("e")].to_owned()
        };
        assert_eq!((fill(0), fill(1)), ("10".to_owned(), "72".to_owned()));
        assert_eq!(
            compatible(&choices),
            vec![(0, vec!["close time".to_owned(), "none".to_owned()]), (1, vec!["floor strike".to_owned(), "none".to_owned()])]
        );
        assert_eq!(manifest["read"]["alignment"]["unplaced"], 0);
        std::fs::remove_dir_all(root).expect("clean");
    }

    #[test]
    fn a_name_fills_a_slot_with_no_grammar_of_names() {
        let root = fresh("names");
        let title = |player: &str, yards: &str| format!("Will {player} pass for {yards} yards?");
        let fields = |player: &str, yards: &str| vec![("player", word(player)), ("yards", num(yards))];
        let items = vec![
            declared("KXPASS-1", "KXPASS", &title("Caleb Williams", "250"), &fields("Caleb Williams", "250"), on("t", 1, 10)),
            declared("KXPASS-2", "KXPASS", &title("Bo Nix", "300"), &fields("Bo Nix", "300"), on("t", 2, 20)),
            declared("KXPASS-3", "KXPASS", &title("Geno Smith", "200"), &fields("Geno Smith", "200"), on("t", 3, 30)),
        ];
        let (out, _) = shard(&root, "shard", &[("t", items)], 1, 1);
        let templates = lines(&out, "templates");
        assert_eq!(templates.len(), 1);
        assert_eq!(templates[0]["skeleton"], "Will {0} pass for {1} yards ?");
        assert_eq!(lines(&out, "sites").len(), 3);
        std::fs::remove_dir_all(root).expect("clean");
    }

    #[test]
    fn a_text_differing_where_a_template_is_literal_generalizes_it() {
        let root = fresh("general");
        let items = vec![
            declared("KXG-1", "KXG", "If G is above 5 on Monday, then Yes.", &[], on("t", 1, 10)),
            declared("KXG-2", "KXG", "If G is above 6 on Monday, then Yes.", &[], on("t", 2, 20)),
            declared("KXG-3", "KXG", "If G is below 4 on Monday, then Yes.", &[], on("t", 3, 30)),
        ];
        let (out, manifest) = shard(&root, "shard", &[("t", items)], 1, 1);
        let templates = lines(&out, "templates");
        assert_eq!(templates.len(), 2);
        assert_eq!(templates[1]["generalizes"], templates[0]["id"]);
        assert_eq!(templates[1]["lineage"], templates[0]["id"]);
        assert_eq!(templates[1]["skeleton"], "If G is {0} on Monday , then Yes .");
        assert_eq!(manifest["read"]["alignment"]["generalized"], 1);
        std::fs::remove_dir_all(root).expect("clean");
    }

    /// A statement of a listing as another source makes it: under no parent.
    fn unparented(ticker: &str, series: &str, rules: &str, at: Receipt) -> Item {
        let mut item = declared(ticker, series, rules, &[], at);
        if let Item::Declared(d) = &mut item {
            d.parents.clear();
            d.frame = Frame { origin: "kalshi".to_owned(), channel: "ws/v2".to_owned(), grammar: "ws/v2".to_owned() };
        }
        item
    }

    #[test]
    fn a_statement_naming_no_parent_joins_no_component_and_no_family() {
        let root = fresh("parentless");
        let items = vec![
            declared("KXA-1", "KXA", "If A is above 5, then Yes.", &[], on("t", 1, 10)),
            declared("KXB-1", "KXB", "If B is above 5, then Yes.", &[], on("t", 2, 20)),
            unparented("KXA-1", "KXA", "Market A", on("t", 3, 30)),
            unparented("KXB-1", "KXB", "Market B", on("t", 4, 40)),
        ];
        let (out, manifest) = shard(&root, "shard", &[("t", items)], 2, 7);
        assert_eq!(manifest["partition"]["components"], 2, "the two series stay apart");
        assert_eq!(lines(&out, "statements").len(), 4);
        assert_eq!(manifest["read"]["alignment"]["members"], 2, "only the parented texts join a family");
        std::fs::remove_dir_all(root).expect("clean");
    }

    #[test]
    fn the_same_spools_make_the_same_shard_whatever_the_workers() {
        let root = fresh("determinism");
        let mut items = series();
        items.push(determined("KXHIGH-10-70", "no", "0", false, on("t", 4, 40)));
        let (_, one) = shard(&root, "one", &[("t", items.clone())], 1, 5);
        let (_, four) = shard(&root, "four", &[("t", items)], 4, 5);
        for kind in crate::KINDS {
            assert_eq!(one["files"][kind]["sha256"], four["files"][kind]["sha256"], "{kind}");
        }
        std::fs::remove_dir_all(root).expect("clean");
    }

    #[test]
    fn check_refuses_a_tampered_body_and_a_site_off_its_page() {
        let root = fresh("tamper");
        let (out, _) = shard(&root, "shard", &[("t", series())], 1, 1);
        let bodies = out.join("bodies.jsonl");
        let original = std::fs::read_to_string(&bodies).expect("bodies");
        std::fs::write(&bodies, original.replacen("New York", "New Jork", 1)).expect("tamper");
        let refused = crate::check::check(&out).expect_err("a tampered body is refused");
        assert!(refused.split('"').any(|piece| piece == "file digest"), "{refused}");
        std::fs::write(&bodies, original).expect("restore");
        let sites = out.join("sites.jsonl");
        let mut lines: Vec<Json> = std::fs::read_to_string(&sites).expect("sites").lines().map(|l| serde_json::from_str(l).expect("json")).collect();
        lines[0]["fills"][1]["end"] = Json::from(100_000);
        let written: String = lines.iter().map(|l| format!("{l}\n")).collect();
        std::fs::write(&sites, &written).expect("tamper");
        let manifest_path = out.join("manifest.json");
        let mut manifest: Json = serde_json::from_str(&std::fs::read_to_string(&manifest_path).expect("manifest")).expect("json");
        manifest["files"]["sites"]["sha256"] = Json::from(crate::hex(&Sha256::digest(written.as_bytes())));
        manifest["files"]["sites"]["bytes"] = Json::from(written.len());
        std::fs::write(&manifest_path, serde_json::to_vec_pretty(&manifest).expect("json")).expect("manifest");
        let refused = crate::check::check(&out).expect_err("a site off its page is refused");
        assert!(refused.split('"').any(|piece| piece == "site ranges"), "{refused}");
        std::fs::remove_dir_all(root).expect("clean");
    }
}
