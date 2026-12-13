//! A shard read back whole and held to what it claims: each file's digest, line and byte count;
//! each body's digest; each occurrence's address and quote; every reference; every
//! `rendered_value_equals` re-read from its own quote; every choice's compatible subset, version
//! order and gradient; no record usable before what it rests on; every statement-derived record's
//! texts its own source's; and every receipt on a tape the manifest names, within its span, cut no
//! earlier than it was stamped, with the cut clock never decreasing along the tape.
//!
//! What it compares it holds compactly: ids as their 32 bytes, tapes and sources by index, and a
//! body by its place in `bodies.jsonl`, read back when an occurrence's quote is compared. What it
//! holds grows with the shard's ids, not with its text.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader, Seek, SeekFrom};
use std::path::Path;

use serde_json::{json, Value};
use sha2::{Digest, Sha256};

use crate::{align, civil, count, hex, tokens, values};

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

fn nibble(digit: u8) -> Option<u8> {
    match digit {
        b'0'..=b'9' => digit.checked_sub(b'0'),
        // classified(wire_fact): lower-case hexadecimal digits a-f are 10-15
        b'a'..=b'f' => digit.checked_sub(b'a').and_then(|d| d.checked_add(10)),
        _ => None,
    }
}

/// A SHA-256 written as 64 lower-case hexadecimal digits.
fn id32(digits: &str) -> Result<Id, String> {
    // classified(wire_fact): a SHA-256 digest is 32 bytes (FIPS 180-4)
    let mut out: Id = [0; 32];
    let bytes = digits.as_bytes();
    // classified(wire_fact): two hexadecimal digits per byte
    if bytes.len() != out.len() * 2 {
        return Err(format!("{digits} is not a SHA-256"));
    }
    for (i, byte) in out.iter_mut().enumerate() {
        // classified(wire_fact): two hexadecimal digits per byte, the high one first
        let (high, low) = (bytes.get(2 * i).copied().and_then(nibble), bytes.get(2 * i + 1).copied().and_then(nibble));
        match (high, low) {
            // classified(wire_fact): a hexadecimal digit is four bits
            (Some(h), Some(l)) => *byte = (h << 4) | l,
            (None, _) | (_, None) => return Err(format!("{digits} is not a SHA-256")),
        }
    }
    Ok(out)
}

fn id_at(v: &Value, key: &str) -> Result<Id, String> {
    id32(text(v, key)?)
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

/// The sources statement-derived records name, by index.
#[derive(Default)]
struct Sources {
    index: HashMap<(String, String), u32>,
}

impl Sources {
    fn of(&mut self, v: &Value) -> Result<u32, String> {
        let by = field(v, "stated_by")?;
        let key = (text(by, "origin")?.to_owned(), text(by, "grammar")?.to_owned());
        let next = u32::try_from(self.index.len()).map_err(|_| "more sources than 32 bits count")?;
        Ok(*self.index.entry(key).or_insert(next))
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

fn each(path: &Path, mut f: impl FnMut(&Value) -> Result<(), String>) -> Result<u64, String> {
    let file = File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut n: u64 = 0;
    for line in BufReader::new(file).lines() {
        let line = line.map_err(|e| format!("{}: {e}", path.display()))?;
        n += 1;
        let v: Value = serde_json::from_str(&line).map_err(|e| format!("{}:{n}: {e}", path.display()))?;
        f(&v)?;
    }
    Ok(n)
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

/// Read a quote alone and hold it to the value and the relation a proposition states.
fn reread(quote: &str, rendering: &Value, value: &Value) -> Result<(), String> {
    let toks = tokens::tokens(quote);
    let runs = values::runs(quote, &toks);
    let [run] = runs.as_slice() else {
        return Err(format!("{quote:?} reads as {} values", runs.len()));
    };
    if run.start != 0 || run.end != quote.len() {
        return Err(format!("{quote:?} is not one whole value"));
    }
    let form = text(rendering, "form")?;
    if run.form.name() != form {
        return Err(format!("{quote:?} is a {}, not a {form}", run.form.name()));
    }
    let relation = text(rendering, "relation")?;
    match text(value, "kind")? {
        "number" => {
            let exact = text(value, "exact")?;
            if relation == "equals" && run.written.key() == exact {
                Ok(())
            } else {
                Err(format!("{quote:?} is not {exact} under {relation}"))
            }
        }
        "instant" => {
            let written = text(value, "utc_ns")?;
            let declared = crate::record::Value::Instant { utc_ns: written.to_owned() };
            let (_, zone_name) = relation.split_once(':').ok_or_else(|| format!("{relation} names no zone"))?;
            let zone = civil::zone(zone_name).ok_or_else(|| format!("{relation} names no known zone"))?;
            if align::relations(&run.written, &declared, &[zone]).iter().any(|r| r == relation) {
                Ok(())
            } else {
                Err(format!("{quote:?} does not render {written} under {relation}"))
            }
        }
        other => Err(format!("no rendering of a {other} value")),
    }
}

struct HeldText {
    layer: Id,
    version: Id,
    usable: At,
    stated_by: u32,
}

/// What the check holds while it reads a shard's files in order, each against the ones before.
struct Checker {
    dir: std::path::PathBuf,
    fails: Failures,
    clocks: Clocks,
    sources: Sources,
    bodies: Bodies,
    texts: HashMap<Id, HeldText>,
    documents: u64,
    templates: HashMap<Id, (u64, At)>,
    occurrences: HashMap<Id, (Box<str>, At)>,
    claims: BTreeMap<String, u64>,
    versions: HashMap<Id, (u64, At)>,
    choice_versions: u64,
    cases: HashMap<Id, (Id, At)>,
    revisions: u64,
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
            sources: Sources::default(),
            bodies: Bodies { file, at: HashMap::new(), last: None },
            texts: HashMap::new(),
            documents: 0,
            templates: HashMap::new(),
            occurrences: HashMap::new(),
            claims: BTreeMap::new(),
            versions: HashMap::new(),
            choice_versions: 0,
            cases: HashMap::new(),
            revisions: 0,
        })
    }

    fn bodies(&mut self) -> Result<(), String> {
        let path = self.dir.join("bodies.jsonl");
        let mut reader = BufReader::new(File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?);
        let mut offset: u64 = 0;
        let mut line = String::new();
        loop {
            line.clear();
            let n = reader.read_line(&mut line).map_err(|e| format!("{}: {e}", path.display()))?;
            if n == 0 {
                return Ok(());
            }
            let v: Value = serde_json::from_str(&line).map_err(|e| format!("{} at {offset}: {e}", path.display()))?;
            let sha = text(&v, "sha256")?;
            let body = text(&v, "text")?;
            if hex(&Sha256::digest(body.as_bytes())) != sha {
                self.fails.add("body digest", format!("body {sha}: its bytes hash to another digest"));
            }
            if number(&v, "bytes")? != count(body.len()) {
                self.fails.add("body length", format!("body {sha}: its length is not its bytes"));
            }
            if self.bodies.at.insert(id32(sha)?, (offset, count(body.len()))).is_some() {
                self.fails.add("body twice", format!("body {sha} twice"));
            }
            offset += count(n);
        }
    }

    /// The length of a page's body, where the shard holds it.
    fn page(&mut self, owner: &str, page: &Value) -> Result<Id, String> {
        let layer = id_at(page, "layer")?;
        match self.bodies.at.get(&layer) {
            Some((_, length)) => {
                if *length != number(page, "bytes")? {
                    self.fails.add("page length", format!("{owner}: a page's length is not its body's"));
                }
            }
            None => self.fails.add("page body", format!("{owner}: no body for a page's layer")),
        }
        Ok(layer)
    }

    fn text(&mut self, v: &Value) -> Result<(), String> {
        let id = text(v, "id")?;
        let owner = format!("text {id}");
        let pages = field(v, "pages")?.as_array().ok_or("pages are not a list")?;
        let [page] = pages.as_slice() else {
            self.fails.add("text pages", format!("{owner}: {} pages for one inline layer", pages.len()));
            return Ok(());
        };
        if number(page, "number")? != 1 {
            self.fails.add("text pages", format!("{owner}: its page is not page 1"));
        }
        let layer = self.page(&owner, page)?;
        let version = id_at(field(v, "version")?, "sha256")?;
        if text(v, "extraction")? == align::INLINE && version != layer {
            self.fails.add("text version", format!("{owner}: an inline version that is not its layer"));
        }
        let received = self.clocks.hold(v, "received", &mut self.fails)?;
        let usable = self.clocks.hold(v, "usable_from", &mut self.fails)?;
        if usable < received {
            self.fails.add("text order", format!("{owner}: usable before it was received"));
        }
        let stated_by = self.sources.of(v)?;
        if self.texts.insert(id32(id)?, HeldText { layer, version, usable, stated_by }).is_some() {
            self.fails.add("text twice", format!("{owner} twice"));
        }
        Ok(())
    }

    fn document(&mut self, v: &Value) -> Result<(), String> {
        let owner = format!("document {}", text(v, "id")?);
        let version = id_at(field(v, "version")?, "sha256")?;
        let verbatim = text(v, "extraction")? == crate::documents::VERBATIM;
        let pages = field(v, "pages")?.as_array().ok_or("a document's pages are not a list")?;
        if pages.is_empty() {
            self.fails.add("document pages", format!("{owner}: no pages"));
        }
        for (n, page) in pages.iter().enumerate() {
            if number(page, "number")? != count(n + 1) {
                self.fails.add("document pages", format!("{owner}: its pages are out of order"));
            }
            let layer = self.page(&owner, page)?;
            if verbatim && layer != version {
                self.fails.add("document version", format!("{owner}: a verbatim layer that is not its version"));
            }
        }
        let received = self.clocks.hold(v, "received", &mut self.fails)?;
        if self.clocks.hold(v, "usable_from", &mut self.fails)? < received {
            self.fails.add("document order", format!("{owner}: usable before it was received"));
        }
        self.documents += 1;
        Ok(())
    }

    fn template(&mut self, v: &Value) -> Result<(), String> {
        let id = text(v, "id")?;
        let slots = count(field(v, "slots")?.as_array().ok_or("slots are not a list")?.len());
        let first = self.clocks.hold(v, "first_received", &mut self.fails)?;
        let usable = self.clocks.hold(v, "usable_from", &mut self.fails)?;
        let through = self.clocks.hold(v, "counted_through", &mut self.fails)?;
        if usable < first || through < usable {
            self.fails.add("template order", format!("template {id}: its receipts are out of order"));
        }
        // classified(objective_output): a template is a skeleton seen in two or more distinct observations (SCHEMA.md)
        if number(v, "observations")? < 2 {
            self.fails.add("template observations", format!("template {id}: fewer than two observations"));
        }
        self.templates.insert(id32(id)?, (slots, usable));
        Ok(())
    }

    fn occurrence(&mut self, v: &Value) -> Result<(), String> {
        let id = text(v, "id")?;
        let quote = text(v, "quote")?;
        let usable = self.clocks.hold(v, "usable_from", &mut self.fails)?;
        let Some(held) = self.texts.get(&id_at(v, "text")?) else {
            self.fails.add("occurrence text", format!("occurrence {id}: its text is not in the shard"));
            return Ok(());
        };
        let (layer, held_usable) = (held.layer, held.usable);
        if id_at(v, "layer")? != layer || id_at(field(v, "version")?, "sha256")? != held.version || number(v, "page")? != 1 {
            self.fails.add("occurrence address", format!("occurrence {id}: its address is not its text's"));
        }
        if usable < held_usable {
            self.fails.add("occurrence order", format!("occurrence {id}: usable before its text"));
        }
        let start = usize::try_from(number(v, "start")?).map_err(|_| "a start past usize")?;
        let end = usize::try_from(number(v, "end")?).map_err(|_| "an end past usize")?;
        let matches = self.bodies.read(&layer)?.and_then(|body| body.get(start..end)).map(|slice| slice == quote);
        match matches {
            Some(true) => {}
            Some(false) => self.fails.add("occurrence quote", format!("occurrence {id}: its quote is not its bytes")),
            None => self.fails.add(
                "occurrence range",
                format!("occurrence {id}: its range is outside its body or off a character boundary"),
            ),
        }
        if self.occurrences.insert(id32(id)?, (quote.into(), usable)).is_some() {
            self.fails.add("occurrence twice", format!("occurrence {id} twice"));
        }
        Ok(())
    }

    fn proposition(&mut self, v: &Value) -> Result<(), String> {
        let id = text(v, "id")?;
        let claim = text(v, "claim")?;
        *self.claims.entry(claim.to_owned()).or_default() += 1;
        let usable = self.clocks.hold(v, "usable_from", &mut self.fails)?;
        self.sources.of(v)?;
        for evidence in field(v, "evidence")?.as_array().ok_or("evidence is not a list")? {
            if evidence.get("received").is_some() {
                self.clocks.hold(evidence, "received", &mut self.fails)?;
            }
        }
        let Some((quote, occurrence_usable)) = self.occurrences.get(&id_at(v, "occurrence")?) else {
            self.fails.add("proposition occurrence", format!("proposition {id}: its occurrence is not in the shard"));
            return Ok(());
        };
        if usable < *occurrence_usable {
            self.fails.add("proposition order", format!("proposition {id}: usable before its occurrence"));
        }
        match claim {
            "fills_slot" => match self.templates.get(&id_at(v, "template")?) {
                Some((slots, template_usable)) => {
                    if number(v, "slot")? >= *slots || usable < *template_usable {
                        self.fails.add(
                            "proposition slot",
                            format!("proposition {id}: a slot its template lacks, or usable before its template"),
                        );
                    }
                }
                None => {
                    self.fails.add("proposition template", format!("proposition {id}: its template is not in the shard"));
                }
            },
            "rendered_value_equals" => {
                if let Err(why) = reread(quote, field(v, "rendering")?, field(v, "value")?) {
                    self.fails.add("proposition reread", format!("proposition {id}: {why}"));
                }
            }
            other => self.fails.add("proposition claim", format!("proposition {id}: no claim is called {other}")),
        }
        Ok(())
    }

    fn choice(&mut self, v: &Value) -> Result<(), String> {
        let id = text(v, "id")?;
        let version = number(v, "version")?;
        let usable = self.clocks.hold(v, "usable_from", &mut self.fails)?;
        match self.templates.get(&id_at(v, "template")?) {
            Some((slots, template_usable)) => {
                if number(v, "slot")? >= *slots || usable < *template_usable {
                    self.fails.add("choice slot", format!("choice {id}: a slot its template lacks, or usable before its template"));
                }
            }
            None => self.fails.add("choice template", format!("choice {id}: its template is not in the shard")),
        }
        let candidates: HashSet<&str> = field(v, "candidates")?
            .as_array()
            .ok_or("candidates are not a list")?
            .iter()
            .filter_map(|c| c.get("id").and_then(Value::as_str))
            .collect();
        let compatible = field(v, "compatible")?.as_array().ok_or("compatible is not a list")?;
        if compatible.iter().any(|c| c.as_str().is_none_or(|c| !candidates.contains(c))) {
            self.fails.add("choice compatible", format!("choice {id} v{version}: a compatible alternative that is no candidate"));
        }
        if compatible.len() >= candidates.len() {
            self.fails.add("choice gradient", format!("choice {id} v{version}: no gradient"));
        }
        let key = id32(id)?;
        let in_order = match self.versions.get(&key) {
            Some((before, before_usable)) => version == before + 1 && usable >= *before_usable,
            None => version == 1,
        };
        if !in_order {
            self.fails.add("choice order", format!("choice {id} v{version}: out of order"));
        }
        self.versions.insert(key, (version, usable));
        self.choice_versions += 1;
        Ok(())
    }

    fn case(&mut self, v: &Value) -> Result<(), String> {
        let id = text(v, "id")?;
        let listing = field(v, "listing")?;
        let listing = crate::digest(&[text(listing, "registry")?, text(listing, "code")?]);
        let usable = self.clocks.hold(v, "usable_from", &mut self.fails)?;
        if usable < self.clocks.hold(v, "declared", &mut self.fails)? {
            self.fails.add("case order", format!("case {id}: usable before its declaration"));
        }
        if self.clocks.hold(field(v, "outcome")?, "received", &mut self.fails)? != usable {
            self.fails.add("case receipt", format!("case {id}: usable from another receipt than its outcome's"));
        }
        let by = self.sources.of(v)?;
        id_at(v, "determination")?;
        for t in field(v, "texts")?.as_array().ok_or("a case's texts are not a list")? {
            let t = t.as_str().ok_or("a case's text is not an id")?;
            match self.texts.get(&id32(t)?) {
                Some(held) => {
                    let (late, other) = (held.usable > usable, held.stated_by != by);
                    if late {
                        self.fails.add("case text order", format!("case {id}: a text usable after the case"));
                    }
                    if other {
                        self.fails.add("case text source", format!("case {id}: a text another source stated"));
                    }
                }
                None => self.fails.add("case text", format!("case {id}: its text {t} is not in the shard")),
            }
        }
        let supersedes = field(v, "supersedes")?;
        if !supersedes.is_null() {
            let prior = supersedes.as_str().ok_or("supersedes is neither null nor an id")?;
            match self.cases.get(&id32(prior)?) {
                Some((prior_listing, prior_usable)) => {
                    if *prior_listing != listing || *prior_usable > usable {
                        self.fails.add("case supersedes", format!("case {id}: supersedes another listing's case, or a later one"));
                    }
                }
                None => self.fails.add("case supersedes", format!("case {id}: supersedes a case not before it")),
            }
        }
        if self.cases.insert(id32(id)?, (listing, usable)).is_some() {
            self.fails.add("case twice", format!("case {id} twice"));
        }
        Ok(())
    }

    fn revision(&mut self, v: &Value) -> Result<(), String> {
        let id = text(v, "id")?;
        let before = self.clocks.hold(v, "before", &mut self.fails)?;
        let after = self.clocks.hold(v, "after", &mut self.fails)?;
        let usable = self.clocks.hold(v, "usable_from", &mut self.fails)?;
        if after < before || usable != after {
            self.fails.add("revision order", format!("revision {id}: its receipts are out of order"));
        }
        let by = self.sources.of(v)?;
        for change in field(v, "texts")?.as_array().ok_or("a revision's texts are not a list")? {
            for side in ["before", "after"] {
                if let Some(t) = change.get(side).and_then(Value::as_str) {
                    let other = self.texts.get(&id32(t)?).map(|held| held.stated_by != by);
                    match other {
                        Some(false) => {}
                        Some(true) => self.fails.add("revision text source", format!("revision {id}: a text another source stated")),
                        None => self.fails.add("revision text", format!("revision {id}: its text {t} is not in the shard")),
                    }
                }
            }
        }
        self.revisions += 1;
        Ok(())
    }

    /// Read one of the shard's files through `one`, line by line.
    fn file(&mut self, kind: &str, one: fn(&mut Checker, &Value) -> Result<(), String>) -> Result<(), String> {
        let path = self.dir.join(format!("{kind}.jsonl"));
        each(&path, |v| one(self, v)).map(|_| ())
    }
}

/// Read the shard in `dir` back whole; what it holds, or the failures by kind.
pub fn check(dir: &Path) -> Result<Value, String> {
    let manifest: Value = {
        let path = dir.join("manifest.json");
        let file = File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        serde_json::from_reader(BufReader::new(file)).map_err(|e| format!("{}: {e}", path.display()))?
    };
    let mut c = Checker::open(dir, &manifest)?;
    c.bodies()?;
    c.file("texts", Checker::text)?;
    c.file("documents", Checker::document)?;
    c.file("templates", Checker::template)?;
    c.file("occurrences", Checker::occurrence)?;
    c.file("propositions", Checker::proposition)?;
    c.file("choices", Checker::choice)?;
    c.file("cases", Checker::case)?;
    c.file("revisions", Checker::revision)?;
    c.clocks.finish(&mut c.fails);
    if c.fails.count > 0 {
        let kinds: Vec<String> =
            c.fails.kinds.iter().map(|(kind, (n, first))| format!("{kind}: {n}, the first: {first}")).collect();
        return Err(format!("{} failures | {}", c.fails.count, kinds.join(" | ")));
    }
    Ok(json!({
        "bodies": c.bodies.at.len(),
        "texts": c.texts.len(),
        "documents": c.documents,
        "templates": c.templates.len(),
        "occurrences": c.occurrences.len(),
        "propositions": c.claims,
        "choices": c.versions.len(),
        "choice_versions": c.choice_versions,
        "cases": c.cases.len(),
        "revisions": c.revisions,
    }))
}
