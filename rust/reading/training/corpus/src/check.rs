//! A shard read back whole and held to what it claims: each file's digest, line and byte count;
//! each body's digest; every reference; every id derived from what it names; each text's page and
//! each site's ranges on its body (within it, in order, on character boundaries, one per slot of
//! its template); every choice's candidates, compatible subset, version order and gradient, and
//! its supports agreeing with the criterion; every case's statement in force and every revision's
//! two statements one source's; no record usable before what it rests on; and every receipt on a
//! tape the manifest names, within its span, cut no earlier than it was stamped, with the cut
//! clock never decreasing along the tape.
//!
//! What it compares it holds compactly: ids as their 32 bytes, tapes by index, and a body by its
//! place in `bodies.jsonl`, read back when a site's ranges are held to it. What it holds grows
//! with the shard's ids, not with its text.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader, Seek, SeekFrom};
use std::path::{Path, PathBuf};

use serde_json::{json, Value};
use sha2::{Digest, Sha256};

use crate::ledger::INLINE;
use crate::{count, digest, hex, id};

/// A SHA-256, the shape of every id, digest and layer in a shard.
// classified(wire_fact): a SHA-256 digest is 32 bytes (FIPS 180-4)
type Id = [u8; 32];

/// Each kind of failure, how many times it happened, and the first.
#[derive(Default)]
struct Failures {
    kinds: BTreeMap<&'static str, (u64, String)>,
    count: u64,
}

impl Failures {
    fn add(&mut self, kind: &'static str, what: String) {
        self.count += 1;
        self.kinds.entry(kind).or_insert((0, what)).0 += 1;
    }
}

fn field<'a>(v: &'a Value, key: &str) -> Result<&'a Value, String> {
    v.get(key).ok_or_else(|| format!("a record without {key}"))
}

fn text<'a>(v: &'a Value, key: &str) -> Result<&'a str, String> {
    field(v, key)?.as_str().ok_or_else(|| format!("{key} is not text"))
}

fn number(v: &Value, key: &str) -> Result<u64, String> {
    field(v, key)?.as_u64().ok_or_else(|| format!("{key} is not a count"))
}

fn seq(v: &Value, key: &str) -> Result<u64, String> {
    number(field(v, key)?, "seq")
}

fn id_at(v: &Value, key: &str) -> Result<Id, String> {
    crate::unhex(text(v, key)?)
}

/// A receipt's place in receipt order: the cut clock, the tape (by its index in name order), and
/// the seq.
type At = (u64, u32, u64);

/// Every receipt the records carry, held to the tapes the manifest names.
struct Clocks {
    /// Each tape by name: its index in name order, and its first and last seq read.
    spans: HashMap<String, (u32, u64, u64)>,
    /// The cut clock at each receipt seen, by tape index and seq.
    seen: BTreeMap<(u32, u64), u64>,
}

impl Clocks {
    fn new(manifest: &Value, fails: &mut Failures) -> Result<Clocks, String> {
        let mut named: Vec<(String, u64, u64)> = Vec::new();
        for t in field(manifest, "tapes")?.as_array().ok_or("the manifest's tapes are not a list")? {
            let (from, through) = (seq(t, "from")?, seq(t, "through")?);
            if through < from {
                fails.add("tape span", format!("tape {}: its span is out of order", text(t, "tape")?));
            }
            named.push((text(t, "tape")?.to_owned(), from, through));
        }
        named.sort();
        let mut spans = HashMap::new();
        for (index, (tape, from, through)) in named.into_iter().enumerate() {
            let index = u32::try_from(index).map_err(|_| "more tapes than 32 bits count")?;
            if spans.insert(tape.clone(), (index, from, through)).is_some() {
                fails.add("tape span", format!("tape {tape}: named twice"));
            }
        }
        Ok(Clocks { spans, seen: BTreeMap::new() })
    }

    /// The receipt under `key`, held to its tape's span, to being cut no earlier than it was
    /// stamped, and to one cut clock per receipt; its place in receipt order.
    fn hold(&mut self, v: &Value, key: &str, fails: &mut Failures) -> Result<At, String> {
        let r = field(v, key)?;
        let (cut, tape, at, wall) = (number(r, "cut_ns")?, text(r, "tape")?, number(r, "seq")?, number(r, "wall_ns")?);
        let Some((index, from, through)) = self.spans.get(tape).copied() else {
            fails.add("receipt tape", format!("a receipt on tape {tape}, which the manifest does not name"));
            return Ok((cut, u32::MAX, at));
        };
        if at < from || at > through {
            fails.add("receipt span", format!("a receipt at {tape}:{at} outside the tape's span"));
        }
        if cut < wall {
            fails.add("receipt clock", format!("a receipt at {tape}:{at} cut before it was stamped"));
        }
        if self.seen.insert((index, at), cut).is_some_and(|other| other != cut) {
            fails.add("receipt clock", format!("two cut clocks at {tape}:{at}"));
        }
        Ok((cut, index, at))
    }

    /// Hold the cut clock to never decrease along each tape.
    fn finish(&self, fails: &mut Failures) {
        let mut previous: Option<(u32, u64)> = None;
        for ((tape, at), cut) in &self.seen {
            if let Some((before, before_cut)) = previous {
                if before == *tape && *cut < before_cut {
                    fails.add("receipt clock", format!("the cut clock decreases at tape {tape}, seq {at}"));
                }
            }
            previous = Some((*tape, *cut));
        }
    }
}

/// The bodies, by where each line of `bodies.jsonl` starts and how long its text is, and the last
/// body read back.
struct Bodies {
    file: File,
    at: HashMap<Id, (u64, u64)>,
    last: Option<(Id, String)>,
}

impl Bodies {
    /// The text of a body, read back from its line.
    fn read(&mut self, sha: &Id) -> Result<Option<&str>, String> {
        let Some((offset, _)) = self.at.get(sha).copied() else { return Ok(None) };
        if self.last.as_ref().is_none_or(|(held, _)| held != sha) {
            self.file.seek(SeekFrom::Start(offset)).map_err(|e| format!("bodies.jsonl: {e}"))?;
            let mut line = String::new();
            BufReader::new(&mut self.file).read_line(&mut line).map_err(|e| format!("bodies.jsonl: {e}"))?;
            let v: Value = serde_json::from_str(&line).map_err(|e| format!("bodies.jsonl at {offset}: {e}"))?;
            self.last = Some((*sha, text(&v, "text")?.to_owned()));
        }
        Ok(self.last.as_ref().map(|(_, body)| body.as_str()))
    }
}

/// A file's SHA-256, lines and bytes, read as a stream.
fn stream(path: &Path) -> Result<(String, u64, u64), String> {
    let mut file = BufReader::new(File::open(path).map_err(|e| format!("{}: {e}", path.display()))?);
    let mut hash = Sha256::new();
    let mut lines: u64 = 0;
    let mut bytes: u64 = 0;
    loop {
        let chunk = file.fill_buf().map_err(|e| format!("{}: {e}", path.display()))?;
        if chunk.is_empty() {
            break;
        }
        hash.update(chunk);
        lines += count(chunk.iter().filter(|b| **b == b'\n').count());
        let n = chunk.len();
        bytes += count(n);
        file.consume(n);
    }
    Ok((hex(&hash.finalize()), lines, bytes))
}

/// A text or field that is a string or null.
fn optional<'a>(v: &'a Value, key: &str) -> Result<Option<&'a str>, String> {
    match field(v, key)? {
        Value::Null => Ok(None),
        Value::String(s) => Ok(Some(s)),
        Value::Bool(_) | Value::Number(_) | Value::Array(_) | Value::Object(_) => Err(format!("{key} is neither text nor null")),
    }
}

fn list<'a>(v: &'a Value, key: &str) -> Result<&'a Vec<Value>, String> {
    field(v, key)?.as_array().ok_or_else(|| format!("{key} is not a list"))
}

/// A named thing's registry and code.
fn named<'a>(v: &'a Value, key: &str) -> Result<(&'a str, &'a str), String> {
    let n = field(v, key)?;
    Ok((text(n, "registry")?, text(n, "code")?))
}

/// A receipt's four fields, as text, in the order a digest takes them.
fn receipt_parts(v: &Value, key: &str) -> Result<[String; 4], String> {
    let r = field(v, key)?;
    Ok([number(r, "cut_ns")?.to_string(), text(r, "tape")?.to_owned(), number(r, "seq")?.to_string(), number(r, "wall_ns")?.to_string()])
}

/// A statement as later records name it.
struct HeldStatement {
    /// The subject and the source stating it.
    lineage: Id,
    /// What a case in force agrees with: the subject, the source, the receipt and the texts.
    agrees: Id,
    at: At,
}

struct HeldText {
    layer: Id,
    bytes: u64,
}

struct HeldTemplate {
    slots: u64,
    at: At,
    lineage: Id,
}

/// The digest a statement and every case in force of it agree on.
fn agreement(subject: (&str, &str), by: (&str, &str), receipt: &[String; 4], texts: &[&str]) -> Id {
    let mut parts: Vec<&str> = vec!["agrees", subject.0, subject.1, by.0, by.1];
    parts.extend(receipt.iter().map(String::as_str));
    parts.extend(texts.iter().copied());
    digest(&parts)
}

fn lineage(subject: (&str, &str), by: (&str, &str)) -> Id {
    digest(&["lineage", subject.0, subject.1, by.0, by.1])
}

/// What the check holds while it reads a shard's files in order, each against the ones before.
struct Checker {
    dir: PathBuf,
    fails: Failures,
    clocks: Clocks,
    bodies: Bodies,
    texts: HashMap<Id, HeldText>,
    statements: HashMap<Id, HeldStatement>,
    templates: HashMap<Id, HeldTemplate>,
    documents: HashSet<Id>,
    sites: HashSet<Id>,
    choices: HashMap<Id, u64>,
    cases: HashMap<Id, Id>,
    revisions: HashSet<Id>,
    counts: BTreeMap<&'static str, u64>,
}

impl Checker {
    fn open(dir: &Path, manifest: &Value) -> Result<Checker, String> {
        let mut fails = Failures::default();
        let files = field(manifest, "files")?.as_object().ok_or("the manifest's files are not a table")?;
        for kind in crate::KINDS {
            let entry = files.get(*kind).ok_or_else(|| format!("the manifest names no {kind} file"))?;
            let (sha, lines, bytes) = stream(&dir.join(text(entry, "path")?))?;
            if sha != text(entry, "sha256")? || lines != number(entry, "lines")? || bytes != number(entry, "bytes")? {
                fails.add("file digest", format!("{kind}: digest, lines or bytes differ from the manifest"));
            }
        }
        if number(manifest, "schema")? != u64::from(crate::record::SCHEMA) {
            fails.add("schema", format!("the manifest's schema is not {}", crate::record::SCHEMA));
        }
        let doc = field(manifest, "schema_doc")?;
        let (doc_sha, _, _) = stream(&dir.join(text(doc, "path")?))?;
        if doc_sha != text(doc, "sha256")? {
            fails.add("schema doc", "SCHEMA.md differs from the manifest".to_owned());
        }
        let clocks = Clocks::new(manifest, &mut fails)?;
        let bodies_path = dir.join("bodies.jsonl");
        let file = File::open(&bodies_path).map_err(|e| format!("{}: {e}", bodies_path.display()))?;
        Ok(Checker {
            dir: dir.to_path_buf(),
            fails,
            clocks,
            bodies: Bodies { file, at: HashMap::new(), last: None },
            texts: HashMap::new(),
            statements: HashMap::new(),
            templates: HashMap::new(),
            documents: HashSet::new(),
            sites: HashSet::new(),
            choices: HashMap::new(),
            cases: HashMap::new(),
            revisions: HashSet::new(),
            counts: BTreeMap::new(),
        })
    }

    fn bodies(&mut self) -> Result<(), String> {
        let path = self.dir.join("bodies.jsonl");
        let mut reader = BufReader::new(File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?);
        let mut offset: u64 = 0;
        let mut line = String::new();
        let mut n = 0;
        loop {
            line.clear();
            let read = reader.read_line(&mut line).map_err(|e| format!("{}: {e}", path.display()))?;
            if read == 0 {
                self.counts.insert("bodies", n);
                return Ok(());
            }
            n += 1;
            let v: Value = serde_json::from_str(&line).map_err(|e| format!("{} at {offset}: {e}", path.display()))?;
            let sha = text(&v, "sha256")?;
            let body = text(&v, "text")?;
            if hex(&Sha256::digest(body.as_bytes())) != sha {
                self.fails.add("body digest", format!("body {sha}: its bytes hash to another digest"));
            }
            if number(&v, "bytes")? != count(body.len()) {
                self.fails.add("body bytes", format!("body {sha}: its length is not its bytes"));
            }
            if self.bodies.at.insert(crate::unhex(sha)?, (offset, count(body.len()))).is_some() {
                self.fails.add("body twice", format!("body {sha} is written twice"));
            }
            offset += count(read);
        }
    }

    /// Read one file, record by record, with `record`.
    fn file(&mut self, kind: &'static str, record: fn(&mut Checker, &Value) -> Result<(), String>) -> Result<(), String> {
        let path = self.dir.join(format!("{kind}.jsonl"));
        let reader = BufReader::new(File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?);
        let mut n: u64 = 0;
        for line in reader.lines() {
            let line = line.map_err(|e| format!("{}: {e}", path.display()))?;
            n += 1;
            let v: Value = serde_json::from_str(&line).map_err(|e| format!("{}:{n}: {e}", path.display()))?;
            record(self, &v).map_err(|e| format!("{}:{n}: {e}", path.display()))?;
        }
        self.counts.insert(kind, n);
        Ok(())
    }

    /// A page held to its body: the layer is a body of that many bytes.
    fn page(&mut self, page: &Value, what: &str) -> Result<(Id, u64), String> {
        let layer = crate::unhex(text(page, "layer")?)?;
        let bytes = number(page, "bytes")?;
        match self.bodies.at.get(&layer) {
            Some((_, held)) if *held == bytes => {}
            Some(_) => self.fails.add("page bytes", format!("{what}: a page whose length is not its body's")),
            None => self.fails.add("page body", format!("{what}: a page of no body")),
        }
        Ok((layer, bytes))
    }

    fn document(&mut self, v: &Value) -> Result<(), String> {
        let doc = text(v, "id")?.to_owned();
        if !self.documents.insert(crate::unhex(&doc)?) {
            self.fails.add("document twice", format!("document {doc} is written twice"));
        }
        let version = field(v, "version")?;
        let (registry, code) = named(version, "source")?;
        if id(&["document", registry, code, text(version, "sha256")?]) != doc {
            self.fails.add("document id", format!("document {doc}: its id is not its source version's"));
        }
        for (k, page) in list(v, "pages")?.iter().enumerate() {
            if number(page, "number")? != count(k + 1) {
                self.fails.add("document pages", format!("document {doc}: its pages are not numbered from 1 in order"));
            }
            self.page(page, &doc)?;
        }
        let received = self.clocks.hold(v, "received", &mut self.fails)?;
        if self.clocks.hold(v, "usable_from", &mut self.fails)? != received {
            self.fails.add("document usable", format!("document {doc}: usable from other than its receipt"));
        }
        Ok(())
    }

    fn statement(&mut self, v: &Value) -> Result<(), String> {
        let sid = text(v, "id")?.to_owned();
        let subject = named(v, "subject")?;
        let by = field(v, "stated_by")?;
        let by = (text(by, "origin")?, text(by, "grammar")?);
        let at = self.clocks.hold(v, "received", &mut self.fails)?;
        if self.clocks.hold(v, "usable_from", &mut self.fails)? != at {
            self.fails.add("statement usable", format!("statement {sid}: usable from other than its receipt"));
        }
        let receipt = receipt_parts(v, "received")?;
        if id(&["statement", subject.0, subject.1, by.0, by.1, &receipt[1], &receipt[2]]) != sid {
            self.fails.add("statement id", format!("statement {sid}: its id is not its subject's, source's and receipt's"));
        }
        let mut text_ids: Vec<&str> = Vec::new();
        for t in list(v, "texts")? {
            let tid = text(t, "id")?;
            let parameter = named(t, "parameter")?;
            let version = field(t, "version")?;
            let source = named(version, "source")?;
            let page = field(t, "page")?;
            let layer_hex = text(page, "layer")?;
            if number(page, "number")? != 1 || text(t, "extraction")? != INLINE || text(version, "sha256")? != layer_hex {
                self.fails.add("text page", format!("text {tid}: not one inline page of its own version"));
            }
            let derived = id(&["text", subject.0, subject.1, by.0, by.1, parameter.0, parameter.1, source.0, source.1, layer_hex]);
            if derived != tid {
                self.fails.add("text id", format!("text {tid}: its id is not what it names"));
            }
            let (layer, bytes) = self.page(page, tid)?;
            let key = crate::unhex(tid)?;
            match self.texts.get(&key) {
                Some(held) if held.layer == layer && held.bytes == bytes => {}
                Some(_) => self.fails.add("text twice", format!("text {tid}: two pages under one id")),
                None => {
                    self.texts.insert(key, HeldText { layer, bytes });
                }
            }
            text_ids.push(tid);
        }
        let own = lineage(subject, by);
        if let Some(previous) = optional(v, "previous")? {
            let earlier = self.statements.get(&crate::unhex(previous)?);
            if !earlier.is_some_and(|p| p.lineage == own && p.at < at) {
                self.fails.add("statement previous", format!("statement {sid}: its previous statement is not an earlier one by its source"));
            }
        }
        let agrees = agreement(subject, by, &receipt, &text_ids);
        if self.statements.insert(crate::unhex(&sid)?, HeldStatement { lineage: own, agrees, at }).is_some() {
            self.fails.add("statement twice", format!("statement {sid} is written twice"));
        }
        Ok(())
    }

    fn template(&mut self, v: &Value) -> Result<(), String> {
        let tid = text(v, "id")?.to_owned();
        let family = field(v, "family")?;
        let by = field(family, "stated_by")?;
        let parameter = named(family, "parameter")?;
        let parent = match field(family, "parent")? {
            Value::Null => String::new(),
            p @ Value::Object(_) => format!("{}\u{1f}{}", text(p, "registry")?, text(p, "code")?),
            Value::Bool(_) | Value::Number(_) | Value::String(_) | Value::Array(_) => return Err("a family's parent is neither a name nor null".to_owned()),
        };
        let family_id = id(&["family", text(by, "origin")?, text(by, "grammar")?, parameter.0, parameter.1, &parent]);
        let skeleton = text(v, "skeleton")?;
        if id(&["template", &family_id, skeleton]) != tid {
            self.fails.add("template id", format!("template {tid}: its id is not its family's and skeleton's"));
        }
        let slots = number(v, "slots")?;
        let mut marked: u64 = 0;
        for piece in skeleton.split(' ') {
            if piece == format!("{{{marked}}}") {
                marked += 1;
            }
        }
        if marked != slots {
            self.fails.add("template slots", format!("template {tid}: its skeleton marks {marked} slots, not {slots}"));
        }
        let at = self.clocks.hold(v, "usable_from", &mut self.fails)?;
        let line = id_at(v, "lineage")?;
        let line_ok = match optional(v, "generalizes")? {
            None => line == crate::unhex(&tid)?,
            Some(general) => self.templates.get(&crate::unhex(general)?).is_some_and(|g| g.lineage == line && g.at <= at),
        };
        if !line_ok {
            self.fails.add("template lineage", format!("template {tid}: its lineage is not its own or what it generalizes"));
        }
        if optional(field(v, "families")?, "construction")? != Some(text(v, "lineage")?) {
            self.fails.add("template construction", format!("template {tid}: its construction is not its lineage"));
        }
        for founder in list(v, "founders")? {
            let founder = founder.as_str().ok_or("a founder is not an id")?;
            if !self.texts.contains_key(&crate::unhex(founder)?) {
                self.fails.add("template founder", format!("template {tid}: a founder that is no text"));
            }
        }
        if self.templates.insert(crate::unhex(&tid)?, HeldTemplate { slots, at, lineage: line }).is_some() {
            self.fails.add("template twice", format!("template {tid} is written twice"));
        }
        Ok(())
    }

    fn site(&mut self, v: &Value) -> Result<(), String> {
        let sid = text(v, "id")?.to_owned();
        let (text_id, template_id) = (text(v, "text")?, text(v, "template")?);
        if id(&["site", text_id, template_id]) != sid || !self.sites.insert(crate::unhex(&sid)?) {
            self.fails.add("site id", format!("site {sid}: not its text's and template's, or written twice"));
        }
        let at = self.clocks.hold(v, "usable_from", &mut self.fails)?;
        let Some(held) = self.texts.get(&crate::unhex(text_id)?).map(|t| (t.layer, t.bytes)) else {
            self.fails.add("site text", format!("site {sid}: of no text"));
            return Ok(());
        };
        let Some((slots, template_at)) = self.templates.get(&crate::unhex(template_id)?).map(|t| (t.slots, t.at)) else {
            self.fails.add("site template", format!("site {sid}: of no template"));
            return Ok(());
        };
        let statement_at = self.statements.get(&id_at(v, "statement")?).map(|s| s.at);
        if !statement_at.is_some_and(|s| s <= at) || at < template_at {
            self.fails.add("site usable", format!("site {sid}: of no statement, or usable before its statement or template"));
        }
        if id_at(v, "layer")? != held.0 {
            self.fails.add("site layer", format!("site {sid}: on another layer than its text's"));
        }
        let fills = list(v, "fills")?;
        if count(fills.len()) != slots {
            self.fails.add("site fills", format!("site {sid}: {} fills of {slots} slots", fills.len()));
        }
        let mut ranges = Vec::with_capacity(fills.len());
        let mut end_before: u64 = 0;
        for (k, fill) in fills.iter().enumerate() {
            let (start, end) = (number(fill, "start")?, number(fill, "end")?);
            if number(fill, "slot")? != count(k) || start >= end || end > held.1 || (k > 0 && start < end_before) {
                self.fails.add("site ranges", format!("site {sid}: fill {k} out of order or off its page"));
            }
            end_before = end;
            ranges.push((start, end));
        }
        if let Some(body) = self.bodies.read(&held.0)? {
            for (start, end) in ranges {
                let (Ok(start), Ok(end)) = (usize::try_from(start), usize::try_from(end)) else {
                    return Err("a range past the address space".to_owned());
                };
                if !body.is_char_boundary(start) || !body.is_char_boundary(end) {
                    self.fails.add("site boundaries", format!("site {sid}: a range off its body's characters"));
                }
            }
        }
        Ok(())
    }

    fn choice(&mut self, v: &Value) -> Result<(), String> {
        let cid = text(v, "id")?.to_owned();
        let template = text(v, "template")?;
        let slot = number(v, "slot")?;
        let at = self.clocks.hold(v, "usable_from", &mut self.fails)?;
        let held = self.templates.get(&crate::unhex(template)?).map(|t| (t.slots, t.at));
        if !held.is_some_and(|(slots, template_at)| slot < slots && template_at <= at) {
            self.fails.add("choice template", format!("choice {cid}: of no slot of its template, or usable before it"));
        }
        if id(&["choice", template, &slot.to_string()]) != cid {
            self.fails.add("choice id", format!("choice {cid}: its id is not its template's and slot's"));
        }
        let version = number(v, "version")?;
        let last = self.choices.entry(crate::unhex(&cid)?).or_insert(0);
        if version != *last + 1 {
            self.fails.add("choice version", format!("choice {cid}: version {version} after {last}"));
        }
        *last = version;
        let compatible: HashSet<&str> =
            list(v, "compatible")?.iter().map(|c| c.as_str().ok_or("a compatible id is not text")).collect::<Result<_, _>>()?;
        let candidates = list(v, "candidates")?;
        let mut ids = HashSet::new();
        let mut nones = 0;
        for c in candidates {
            let alternative = text(c, "id")?;
            ids.insert(alternative);
            let consistent = match field(c, "states")? {
                Value::Null => {
                    nones += 1;
                    alternative == id(&["alternative", &cid]) && compatible.contains(alternative)
                }
                states @ Value::Object(_) => {
                    let support = field(c, "support")?;
                    let conflicts = number(support, "written_conflicts")? + number(support, "value_conflicts")?;
                    alternative == id(&["alternative", &cid, text(states, "registry")?, text(states, "code")?])
                        && compatible.contains(alternative) == (conflicts == 0)
                }
                Value::Bool(_) | Value::Number(_) | Value::String(_) | Value::Array(_) => false,
            };
            if !consistent {
                self.fails.add("choice candidate", format!("choice {cid}: candidate {alternative} not as its id and its support state"));
            }
        }
        if nones != 1 || !compatible.iter().all(|c| ids.contains(c)) || compatible.len() >= candidates.len() {
            self.fails.add("choice gradient", format!("choice {cid}: not one none, or a compatible subset that is not strictly fewer"));
        }
        Ok(())
    }

    fn case(&mut self, v: &Value) -> Result<(), String> {
        let case_id = text(v, "id")?.to_owned();
        let determination = text(v, "determination")?;
        let listing = named(v, "listing")?;
        let by = field(v, "stated_by")?;
        let by = (text(by, "origin")?, text(by, "grammar")?);
        if determination.is_empty() || id(&["case", determination, by.0, by.1]) != case_id {
            self.fails.add("case id", format!("case {case_id}: its id is not its determination's and source's"));
        }
        let declared = self.clocks.hold(v, "declared", &mut self.fails)?;
        let usable = self.clocks.hold(v, "usable_from", &mut self.fails)?;
        if usable < declared || field(field(v, "outcome")?, "received")? != field(v, "usable_from")? {
            self.fails.add("case usable", format!("case {case_id}: usable before its statement, or other than its determination's receipt"));
        }
        let texts: Vec<&str> = list(v, "texts")?.iter().map(|t| t.as_str().ok_or("a case's text is not an id")).collect::<Result<_, _>>()?;
        let agrees = agreement(listing, by, &receipt_parts(v, "declared")?, &texts);
        let held = self.statements.get(&id_at(v, "statement")?);
        if !held.is_some_and(|s| s.agrees == agrees && s.at == declared) {
            self.fails.add("case statement", format!("case {case_id}: not the listing's statement in force by its source"));
        }
        let listing_key = digest(&["listing", listing.0, listing.1]);
        if let Some(earlier) = optional(v, "supersedes")? {
            if self.cases.get(&crate::unhex(earlier)?) != Some(&listing_key) {
                self.fails.add("case supersedes", format!("case {case_id}: supersedes no earlier case of its listing"));
            }
        }
        if self.cases.insert(crate::unhex(&case_id)?, listing_key).is_some() {
            self.fails.add("case twice", format!("case {case_id} is written twice"));
        }
        Ok(())
    }

    fn revision(&mut self, v: &Value) -> Result<(), String> {
        let rid = text(v, "id")?.to_owned();
        let (before_id, after_id) = (text(v, "before_statement")?, text(v, "after_statement")?);
        if id(&["revision", before_id, after_id]) != rid || !self.revisions.insert(crate::unhex(&rid)?) {
            self.fails.add("revision id", format!("revision {rid}: not its statements', or written twice"));
        }
        let by = field(v, "stated_by")?;
        let own = lineage(named(v, "subject")?, (text(by, "origin")?, text(by, "grammar")?));
        let before = self.clocks.hold(v, "before", &mut self.fails)?;
        let after = self.clocks.hold(v, "after", &mut self.fails)?;
        let usable = self.clocks.hold(v, "usable_from", &mut self.fails)?;
        let held_before = self.statements.get(&crate::unhex(before_id)?).map(|s| (s.lineage, s.at));
        let held_after = self.statements.get(&crate::unhex(after_id)?).map(|s| (s.lineage, s.at));
        if held_before != Some((own, before)) || held_after != Some((own, after)) || before >= after || usable != after {
            self.fails.add("revision statements", format!("revision {rid}: not two statements of one source in order, usable from the second"));
        }
        if list(v, "texts")?.is_empty() && list(v, "fields")?.is_empty() {
            self.fails.add("revision empty", format!("revision {rid}: changes nothing"));
        }
        Ok(())
    }
}

/// Read the shard at `dir` back whole and hold it to what it claims; what it read, by kind.
pub fn check(dir: &Path) -> Result<Value, String> {
    let path = dir.join("manifest.json");
    let file = File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let manifest: Value = serde_json::from_reader(BufReader::new(file)).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut c = Checker::open(dir, &manifest)?;
    c.bodies()?;
    c.file("documents", Checker::document)?;
    c.file("statements", Checker::statement)?;
    c.file("templates", Checker::template)?;
    c.file("sites", Checker::site)?;
    c.file("choices", Checker::choice)?;
    c.file("cases", Checker::case)?;
    c.file("revisions", Checker::revision)?;
    c.clocks.finish(&mut c.fails);
    let failures: BTreeMap<&str, Value> =
        c.fails.kinds.iter().map(|(kind, (n, first))| (*kind, json!({"count": n, "first": first}))).collect();
    let report = json!({"checked": c.counts, "receipts": c.clocks.seen.len(), "failures": failures});
    if c.fails.count > 0 {
        return Err(format!("{} failures: {report}", c.fails.count));
    }
    Ok(report)
}
