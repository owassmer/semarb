//! A shard read back whole and held to what it claims: each file's digest, line and byte count;
//! each body's digest; each occurrence's address and quote; every reference; every
//! `rendered_value_equals` re-read from its own quote; every choice's compatible subset, version
//! order and gradient; no record usable before what it rests on; and every receipt on a tape the
//! manifest names, within its span, cut no earlier than it was stamped, with the cut clock never
//! decreasing along the tape.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader, Read};
use std::path::Path;

use serde_json::{json, Value};
use sha2::{Digest, Sha256};

use crate::{align, civil, count, hex, tokens, values};

#[derive(Default)]
struct Failures {
    first: Vec<String>,
    count: u64,
}

impl Failures {
    fn add(&mut self, what: String) {
        self.count += 1;
        if self.first.len() < 20 {
            self.first.push(what);
        }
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

/// The source a statement-derived record names: its origin and declared grammar.
fn stated_by(v: &Value) -> Result<(String, String), String> {
    let by = field(v, "stated_by")?;
    Ok((text(by, "origin")?.to_owned(), text(by, "grammar")?.to_owned()))
}

/// A receipt's place in receipt order: the cut clock, the tape, the seq.
type At = (u64, String, u64);

/// Every receipt the records carry, held to the tapes the manifest names.
struct Clocks {
    /// Each tape's first and last seq read.
    spans: HashMap<String, (u64, u64)>,
    /// The cut clock at each receipt seen, by tape and seq.
    seen: BTreeMap<(String, u64), u64>,
}

impl Clocks {
    /// The receipt under `key`, held to its tape's span, to being cut no earlier than it was
    /// stamped, and to one cut clock per receipt; its place in receipt order.
    fn hold(&mut self, v: &Value, key: &str, fails: &mut Failures) -> Result<At, String> {
        let r = field(v, key)?;
        let (cut, tape, at, wall) = (number(r, "cut_ns")?, text(r, "tape")?, number(r, "seq")?, number(r, "wall_ns")?);
        match self.spans.get(tape) {
            Some((from, through)) => {
                if at < *from || at > *through {
                    fails.add(format!("a receipt at {tape}:{at} outside the tape's span"));
                }
            }
            None => fails.add(format!("a receipt on tape {tape}, which the manifest does not name")),
        }
        if cut < wall {
            fails.add(format!("a receipt at {tape}:{at} cut before it was stamped"));
        }
        if self.seen.insert((tape.to_owned(), at), cut).is_some_and(|other| other != cut) {
            fails.add(format!("two cut clocks at {tape}:{at}"));
        }
        Ok((cut, tape.to_owned(), at))
    }

    /// Hold the cut clock to never decrease along each tape.
    fn finish(&self, fails: &mut Failures) {
        let mut previous: Option<(&str, u64)> = None;
        for ((tape, at), cut) in &self.seen {
            if let Some((before, before_cut)) = previous {
                if before == tape.as_str() && *cut < before_cut {
                    fails.add(format!("the cut clock decreases at {tape}:{at}"));
                }
            }
            previous = Some((tape.as_str(), *cut));
        }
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
    let mut file = File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut hash = Sha256::new();
    let mut buffer = vec![0_u8; 1 << 20];
    let mut lines: u64 = 0;
    let mut bytes: u64 = 0;
    loop {
        let n = file.read(&mut buffer).map_err(|e| format!("{}: {e}", path.display()))?;
        if n == 0 {
            break;
        }
        let chunk = &buffer[..n];
        hash.update(chunk);
        lines += count(chunk.iter().filter(|b| **b == b'\n').count());
        bytes += count(n);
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
    layer: String,
    version: String,
    usable: At,
    stated_by: (String, String),
}

/// Read the shard in `dir` back whole; what it holds, or the first failures.
#[allow(clippy::too_many_lines)]
pub fn check(dir: &Path) -> Result<Value, String> {
    let manifest: Value = {
        let path = dir.join("manifest.json");
        let file = File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        serde_json::from_reader(BufReader::new(file)).map_err(|e| format!("{}: {e}", path.display()))?
    };
    let mut fails = Failures::default();
    let files = field(&manifest, "files")?.as_object().ok_or("the manifest's files are not a table")?;
    for kind in crate::KINDS {
        let entry = files.get(kind).ok_or_else(|| format!("the manifest names no {kind} file"))?;
        let (sha, lines, bytes) = stream(&dir.join(text(entry, "path")?))?;
        if sha != text(entry, "sha256")? || lines != number(entry, "lines")? || bytes != number(entry, "bytes")? {
            fails.add(format!("{kind}: digest, lines or bytes differ from the manifest"));
        }
    }
    if number(&manifest, "schema")? != u64::from(crate::record::SCHEMA) {
        fails.add(format!("the manifest's schema is not {}", crate::record::SCHEMA));
    }
    let mut clocks = Clocks { spans: HashMap::new(), seen: BTreeMap::new() };
    for t in field(&manifest, "tapes")?.as_array().ok_or("the manifest's tapes are not a list")? {
        let tape = text(t, "tape")?;
        let (from, through) = (seq(t, "from")?, seq(t, "through")?);
        if through < from || clocks.spans.insert(tape.to_owned(), (from, through)).is_some() {
            fails.add(format!("tape {tape}: named twice, or its span out of order"));
        }
    }
    let doc = field(&manifest, "schema_doc")?;
    let (doc_sha, _, _) = stream(&dir.join(text(doc, "path")?))?;
    if doc_sha != text(doc, "sha256")? {
        fails.add("SCHEMA.md differs from the manifest".to_owned());
    }

    let mut bodies: HashMap<String, String> = HashMap::new();
    each(&dir.join("bodies.jsonl"), |v| {
        let sha = text(v, "sha256")?;
        let body = text(v, "text")?;
        if hex(&Sha256::digest(body.as_bytes())) != sha {
            fails.add(format!("body {sha}: its bytes hash to another digest"));
        }
        if number(v, "bytes")? != count(body.len()) {
            fails.add(format!("body {sha}: its length is not its bytes"));
        }
        if bodies.insert(sha.to_owned(), body.to_owned()).is_some() {
            fails.add(format!("body {sha} twice"));
        }
        Ok(())
    })?;

    let mut texts: HashMap<String, HeldText> = HashMap::new();
    each(&dir.join("texts.jsonl"), |v| {
        let id = text(v, "id")?;
        let pages = field(v, "pages")?.as_array().ok_or("pages are not a list")?;
        let [page] = pages.as_slice() else {
            fails.add(format!("text {id}: {} pages for one inline layer", pages.len()));
            return Ok(());
        };
        let layer = text(page, "layer")?;
        if number(page, "number")? != 1 {
            fails.add(format!("text {id}: its page is not page 1"));
        }
        match bodies.get(layer) {
            Some(body) => {
                if count(body.len()) != number(page, "bytes")? {
                    fails.add(format!("text {id}: its page's length is not its body's"));
                }
            }
            None => fails.add(format!("text {id}: no body for its layer")),
        }
        let version = text(field(v, "version")?, "sha256")?;
        if text(v, "extraction")? == align::INLINE && version != layer {
            fails.add(format!("text {id}: an inline version that is not its layer"));
        }
        let received = clocks.hold(v, "received", &mut fails)?;
        let usable = clocks.hold(v, "usable_from", &mut fails)?;
        if usable < received {
            fails.add(format!("text {id}: usable before it was received"));
        }
        let by = stated_by(v)?;
        if texts
            .insert(id.to_owned(), HeldText { layer: layer.to_owned(), version: version.to_owned(), usable, stated_by: by })
            .is_some()
        {
            fails.add(format!("text {id} twice"));
        }
        Ok(())
    })?;

    let mut documents: u64 = 0;
    each(&dir.join("documents.jsonl"), |v| {
        let id = text(v, "id")?;
        let version = text(field(v, "version")?, "sha256")?;
        let extraction = text(v, "extraction")?;
        let pages = field(v, "pages")?.as_array().ok_or("a document's pages are not a list")?;
        if pages.is_empty() {
            fails.add(format!("document {id}: no pages"));
        }
        for (n, page) in pages.iter().enumerate() {
            let layer = text(page, "layer")?;
            if number(page, "number")? != count(n + 1) {
                fails.add(format!("document {id}: its pages are out of order"));
            }
            match bodies.get(layer) {
                Some(body) => {
                    if count(body.len()) != number(page, "bytes")? {
                        fails.add(format!("document {id}: a page's length is not its body's"));
                    }
                }
                None => fails.add(format!("document {id}: no body for a page's layer")),
            }
            if extraction == crate::documents::VERBATIM && layer != version {
                fails.add(format!("document {id}: a verbatim layer that is not its version"));
            }
        }
        let received = clocks.hold(v, "received", &mut fails)?;
        if clocks.hold(v, "usable_from", &mut fails)? < received {
            fails.add(format!("document {id}: usable before it was received"));
        }
        documents += 1;
        Ok(())
    })?;

    let mut templates: HashMap<String, (u64, At)> = HashMap::new();
    each(&dir.join("templates.jsonl"), |v| {
        let id = text(v, "id")?;
        let slots = count(field(v, "slots")?.as_array().ok_or("slots are not a list")?.len());
        let first = clocks.hold(v, "first_received", &mut fails)?;
        let usable = clocks.hold(v, "usable_from", &mut fails)?;
        let through = clocks.hold(v, "counted_through", &mut fails)?;
        if usable < first || through < usable {
            fails.add(format!("template {id}: its receipts are out of order"));
        }
        if number(v, "observations")? < 2 {
            fails.add(format!("template {id}: fewer than two observations"));
        }
        templates.insert(id.to_owned(), (slots, usable));
        Ok(())
    })?;

    let mut occurrences: HashMap<String, (String, At)> = HashMap::new();
    each(&dir.join("occurrences.jsonl"), |v| {
        let id = text(v, "id")?;
        let quote = text(v, "quote")?;
        let usable = clocks.hold(v, "usable_from", &mut fails)?;
        let Some(held) = texts.get(text(v, "text")?) else {
            fails.add(format!("occurrence {id}: its text is not in the shard"));
            return Ok(());
        };
        if text(v, "layer")? != held.layer || text(field(v, "version")?, "sha256")? != held.version || number(v, "page")? != 1 {
            fails.add(format!("occurrence {id}: its address is not its text's"));
        }
        if usable < held.usable {
            fails.add(format!("occurrence {id}: usable before its text"));
        }
        let start = usize::try_from(number(v, "start")?).map_err(|_| "a start past usize")?;
        let end = usize::try_from(number(v, "end")?).map_err(|_| "an end past usize")?;
        match bodies.get(&held.layer).and_then(|body| body.get(start..end)) {
            Some(slice) => {
                if slice != quote {
                    fails.add(format!("occurrence {id}: its quote is not its bytes"));
                }
            }
            None => fails.add(format!("occurrence {id}: its range is outside its body or off a character boundary")),
        }
        if occurrences.insert(id.to_owned(), (quote.to_owned(), usable)).is_some() {
            fails.add(format!("occurrence {id} twice"));
        }
        Ok(())
    })?;

    let mut claims: BTreeMap<String, u64> = BTreeMap::new();
    each(&dir.join("propositions.jsonl"), |v| {
        let id = text(v, "id")?;
        let claim = text(v, "claim")?;
        *claims.entry(claim.to_owned()).or_default() += 1;
        let usable = clocks.hold(v, "usable_from", &mut fails)?;
        stated_by(v)?;
        for evidence in field(v, "evidence")?.as_array().ok_or("evidence is not a list")? {
            if evidence.get("received").is_some() {
                clocks.hold(evidence, "received", &mut fails)?;
            }
        }
        let Some((quote, occurrence_usable)) = occurrences.get(text(v, "occurrence")?) else {
            fails.add(format!("proposition {id}: its occurrence is not in the shard"));
            return Ok(());
        };
        if usable < *occurrence_usable {
            fails.add(format!("proposition {id}: usable before its occurrence"));
        }
        match claim {
            "fills_slot" => match templates.get(text(v, "template")?) {
                Some((slots, template_usable)) => {
                    if number(v, "slot")? >= *slots || usable < *template_usable {
                        fails.add(format!("proposition {id}: a slot its template lacks, or usable before its template"));
                    }
                }
                None => fails.add(format!("proposition {id}: its template is not in the shard")),
            },
            "rendered_value_equals" => {
                if let Err(why) = reread(quote, field(v, "rendering")?, field(v, "value")?) {
                    fails.add(format!("proposition {id}: {why}"));
                }
            }
            other => fails.add(format!("proposition {id}: no claim is called {other}")),
        }
        Ok(())
    })?;

    let mut versions: HashMap<String, (u64, At)> = HashMap::new();
    let mut choice_versions: u64 = 0;
    each(&dir.join("choices.jsonl"), |v| {
        let id = text(v, "id")?;
        let version = number(v, "version")?;
        let usable = clocks.hold(v, "usable_from", &mut fails)?;
        match templates.get(text(v, "template")?) {
            Some((slots, template_usable)) => {
                if number(v, "slot")? >= *slots || usable < *template_usable {
                    fails.add(format!("choice {id}: a slot its template lacks, or usable before its template"));
                }
            }
            None => fails.add(format!("choice {id}: its template is not in the shard")),
        }
        let candidates: HashSet<&str> = field(v, "candidates")?
            .as_array()
            .ok_or("candidates are not a list")?
            .iter()
            .filter_map(|c| c.get("id").and_then(Value::as_str))
            .collect();
        let compatible = field(v, "compatible")?.as_array().ok_or("compatible is not a list")?;
        if compatible.iter().any(|c| c.as_str().is_none_or(|c| !candidates.contains(c))) {
            fails.add(format!("choice {id} v{version}: a compatible alternative that is no candidate"));
        }
        if compatible.len() >= candidates.len() {
            fails.add(format!("choice {id} v{version}: no gradient"));
        }
        let in_order = match versions.get(id) {
            Some((before, before_usable)) => version == before + 1 && usable >= *before_usable,
            None => version == 1,
        };
        if !in_order {
            fails.add(format!("choice {id} v{version}: out of order"));
        }
        versions.insert(id.to_owned(), (version, usable));
        choice_versions += 1;
        Ok(())
    })?;

    let mut cases: HashMap<String, (String, At)> = HashMap::new();
    each(&dir.join("cases.jsonl"), |v| {
        let id = text(v, "id")?;
        let listing = field(v, "listing")?;
        let listing = format!("{}\u{1f}{}", text(listing, "registry")?, text(listing, "code")?);
        let usable = clocks.hold(v, "usable_from", &mut fails)?;
        if usable < clocks.hold(v, "declared", &mut fails)? {
            fails.add(format!("case {id}: usable before its declaration"));
        }
        if clocks.hold(field(v, "outcome")?, "received", &mut fails)? != usable {
            fails.add(format!("case {id}: usable from another receipt than its outcome's"));
        }
        let by = stated_by(v)?;
        text(v, "determination")?;
        for t in field(v, "texts")?.as_array().ok_or("a case's texts are not a list")? {
            let t = t.as_str().ok_or("a case's text is not an id")?;
            match texts.get(t) {
                Some(held) => {
                    if held.usable > usable {
                        fails.add(format!("case {id}: a text usable after the case"));
                    }
                    if held.stated_by != by {
                        fails.add(format!("case {id}: a text another source stated"));
                    }
                }
                None => fails.add(format!("case {id}: its text {t} is not in the shard")),
            }
        }
        let supersedes = field(v, "supersedes")?;
        if !supersedes.is_null() {
            let prior = supersedes.as_str().ok_or("supersedes is neither null nor an id")?;
            match cases.get(prior) {
                Some((prior_listing, prior_usable)) => {
                    if *prior_listing != listing || *prior_usable > usable {
                        fails.add(format!("case {id}: supersedes another listing's case, or a later one"));
                    }
                }
                None => fails.add(format!("case {id}: supersedes a case not before it")),
            }
        }
        if cases.insert(id.to_owned(), (listing, usable)).is_some() {
            fails.add(format!("case {id} twice"));
        }
        Ok(())
    })?;

    let mut revisions: u64 = 0;
    each(&dir.join("revisions.jsonl"), |v| {
        let id = text(v, "id")?;
        let before = clocks.hold(v, "before", &mut fails)?;
        let after = clocks.hold(v, "after", &mut fails)?;
        let usable = clocks.hold(v, "usable_from", &mut fails)?;
        if after < before || usable != after {
            fails.add(format!("revision {id}: its receipts are out of order"));
        }
        let by = stated_by(v)?;
        for change in field(v, "texts")?.as_array().ok_or("a revision's texts are not a list")? {
            for side in ["before", "after"] {
                if let Some(t) = change.get(side).and_then(Value::as_str) {
                    match texts.get(t) {
                        Some(held) => {
                            if held.stated_by != by {
                                fails.add(format!("revision {id}: a text another source stated"));
                            }
                        }
                        None => fails.add(format!("revision {id}: its text {t} is not in the shard")),
                    }
                }
            }
        }
        revisions += 1;
        Ok(())
    })?;

    clocks.finish(&mut fails);
    if fails.count > 0 {
        return Err(format!("{} failures; the first: {}", fails.count, fails.first.join(" | ")));
    }
    Ok(json!({
        "bodies": bodies.len(),
        "texts": texts.len(),
        "documents": documents,
        "templates": templates.len(),
        "occurrences": occurrences.len(),
        "propositions": claims,
        "choices": versions.len(),
        "choice_versions": choice_versions,
        "cases": cases.len(),
        "revisions": revisions,
    }))
}
