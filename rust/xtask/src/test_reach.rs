//! Each test's reach: a digest of every workspace function and datum its test function can reach,
//! read from the objects the workspace compiled, so a test whose reach a change leaves byte-for-byte
//! alone is known to run the same machine code it ran before.
//!
//! The workspace's crates are compiled incrementally; each crate's newest session directory holds
//! every codegen unit's object. In those objects every function and every datum is a section of its
//! own (`-ffunction-sections`, `-fdata-sections`), so a section is one item, and a relocation names
//! what an item refers to: a symbol by its mangled name, or an anonymous datum by its section.
//!
//! - A section's own digest is its bytes with every relocated field zeroed, its size and alignment
//!   class, and each relocation's offset, width, kind, addend and target. A target with a mangled
//!   name is keyed by that name, wherever it is defined, so an item that moves between codegen units
//!   keeps its digest; an anonymous datum, or one whose name is a codegen counter, is keyed by the
//!   digest of its bytes. A constant folded into the code, a string or a table read through a
//!   relocation is therefore part of the section that holds it.
//! - A test binary links some of the workspace's crates: those whose items it holds, read from the
//!   names only one crate's objects define. Its tests resolve every name among those crates alone,
//!   and only by a definition the linker could bind a reference to (a global one).
//! - A test's reach is the closure of its roots under relocations. A name no linked crate defines
//!   belongs to a dependency or the standard library: the lockfile and the toolchain pin those, and
//!   both are in the context every digest is taken under, so such a name is a leaf.
//! - The roots are the test function, the harness closure that calls it and the harness's descriptor
//!   of the test, and the items of the linked crates reached without a relocation from code:
//!   link-section registrations (`linkme`, constructors) and the global allocator's glue, which
//!   the allocator shim the linker writes calls by name.
//! - The reach digest is the context digest with the multiset sum of one digest per reached item
//!   (its identity and its own digest), and the count.
//!
//! A test with no root found in the binary's symbols is unkeyed: it always runs.

use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::thread;

use object::read::{Object, ObjectSection, ObjectSymbol};
use object::{RelocationTarget, SectionFlags, SectionKind, SymbolKind, SymbolSection};
use sha2::{Digest, Sha256};

type Hash = [u8; 32];

fn sha(parts: &[&[u8]]) -> Hash {
    let mut h = Sha256::new();
    for part in parts {
        h.update(part.len().to_le_bytes());
        h.update(part);
    }
    h.finalize().into()
}

/// What a relocation in one object points at.
enum Edge {
    /// A section of the same object.
    Local(usize),
    /// A symbol another object (or a dependency) defines.
    Named(String),
}

struct Section {
    /// How the section is known: its defining symbol's name, or its anonymous content.
    identity: String,
    own: Hash,
    edges: Vec<Edge>,
}

struct Parsed {
    sections: HashMap<usize, Section>,
    /// Every symbol the object defines, local or global, to the section that holds it.
    defined: Vec<(String, usize, bool)>,
    /// Sections every test of a binary linking the object reaches: link-section registrations and
    /// the allocator's glue.
    always: Vec<usize>,
}

/// The arrays of functions the loader calls before and after `main`: every item they hold runs.
fn startup(flags: SectionFlags) -> bool {
    matches!(
        flags,
        SectionFlags::Elf { sh_type: object::elf::SHT_INIT_ARRAY | object::elf::SHT_FINI_ARRAY | object::elf::SHT_PREINIT_ARRAY, .. }
    )
}

fn kept(kind: SectionKind, flags: SectionFlags) -> bool {
    startup(flags)
        || matches!(
            kind,
            SectionKind::Text
                | SectionKind::Data
                | SectionKind::ReadOnlyData
                | SectionKind::ReadOnlyDataWithRel
                | SectionKind::ReadOnlyString
                | SectionKind::UninitializedData
                | SectionKind::Tls
                | SectionKind::UninitializedTls
                | SectionKind::TlsVariables
        )
}

/// A section a program names itself (`#[link_section]`), whose name is a C identifier so the
/// linker can bound it with `__start_` and `__stop_`: the linker keeps every such section, which
/// code reaches through those bounds rather than any relocation to the section.
fn registration(name: &str) -> bool {
    !name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') && !name.chars().all(|c| c.is_ascii_digit())
}

/// A Rust path's symbol: its name is its identity in every codegen unit. Any other name a crate's
/// objects define (`anon.*`, `alloc_*`, `.L*`) is a codegen counter or a content hash.
fn mangled(name: &str) -> bool {
    rustc_demangle::try_demangle(name).is_ok()
}

/// A symbol's name without the suffix LLVM adds where it promotes a function to share it between
/// the codegen units of one crate (`<name>.llvm.<n>`, `<n>` a hash of the unit): the item is the
/// same item whatever the unit, so its key is the name the compiler gave it.
fn keyed(name: &str) -> &str {
    let mut parts = name.rsplitn(3, '.');
    if let (Some(unit), Some(llvm), Some(rest)) = (parts.next(), parts.next(), parts.next()) {
        if llvm == "llvm" && !unit.is_empty() && unit.bytes().all(|b| b.is_ascii_digit()) {
            return rest;
        }
    }
    name
}

/// The compiler's linkage glue (`__rustc::__rust_alloc` and the rest of the `__rustc` namespace):
/// the allocator shim the standard library calls by name, which no relocation of the workspace's
/// own reaches.
fn glue(name: &str) -> bool {
    match rustc_demangle::try_demangle(name) {
        Ok(path) => format!("{path:#}").split("::").next() == Some("__rustc"),
        Err(_) => false,
    }
}

fn parse(path: &Path) -> Result<Parsed, String> {
    let data = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let file = object::File::parse(&*data).map_err(|e| format!("{}: {e}", path.display()))?;
    // Each section's bytes with every relocated field zeroed, and its relocations.
    let mut raw: HashMap<usize, Raw> = HashMap::new();
    for section in file.sections() {
        if !kept(section.kind(), section.flags()) {
            continue;
        }
        let mut bytes = if matches!(section.kind(), SectionKind::UninitializedData | SectionKind::UninitializedTls) {
            Vec::new()
        } else {
            section.data().map_err(|e| format!("{}: {e}", path.display()))?.to_vec()
        };
        let mut relocs = Vec::new();
        for (offset, reloc) in section.relocations() {
            let width = usize::from(reloc.size() / 8);
            let start = usize::try_from(offset).map_err(|e| e.to_string())?;
            if let Some(field) = bytes.get_mut(start..start + width) {
                field.fill(0);
            }
            relocs.push((offset, reloc.size(), reloc.addend(), format!("{:?}/{:?}", reloc.kind(), reloc.encoding()), reloc.target()));
        }
        raw.insert(section.index().0, (section.kind(), section.size(), section.align(), bytes, relocs));
    }
    let bytes_digest: HashMap<usize, Hash> = raw
        .iter()
        .map(|(idx, (kind, size, align, bytes, _))| (*idx, sha(&[format!("{kind:?}").as_bytes(), &size.to_le_bytes(), &align.to_le_bytes(), bytes])))
        .collect();
    let mut defined = Vec::new();
    // The names a section defines at its start: a mangled one first, then a global one.
    let mut starts: HashMap<usize, (Option<String>, Option<String>)> = HashMap::new();
    let mut always = Vec::new();
    for symbol in file.symbols() {
        let SymbolSection::Section(index) = symbol.section() else { continue };
        if !raw.contains_key(&index.0) || symbol.kind() == SymbolKind::Section {
            continue;
        }
        let Ok(name) = symbol.name() else { continue };
        if name.is_empty() {
            continue;
        }
        defined.push((name.to_owned(), index.0, symbol.is_global()));
        if symbol.address() == 0 {
            let start = starts.entry(index.0).or_default();
            if mangled(name) && start.0.is_none() {
                start.0 = Some(keyed(name).to_owned());
            } else if symbol.is_global() && start.1.is_none() {
                start.1 = Some(keyed(name).to_owned());
            }
        }
        if glue(name) {
            always.push(index.0);
        }
    }
    for section in file.sections() {
        if raw.contains_key(&section.index().0) {
            let named = match section.name() {
                Ok(name) => registration(name),
                Err(_) => false,
            };
            if named || startup(section.flags()) {
                always.push(section.index().0);
            }
        }
    }
    let mut sections = HashMap::new();
    for (idx, (_, _, _, _, relocs)) in &raw {
        let mut h = Sha256::new();
        h.update(bytes_digest[idx]);
        let mut edges = Vec::new();
        for (offset, size, addend, kind, target) in relocs {
            h.update(offset.to_le_bytes());
            h.update([*size]);
            h.update(addend.to_le_bytes());
            h.update(kind.as_bytes());
            let section_target = match target {
                RelocationTarget::Symbol(si) => {
                    let symbol = file.symbol_by_index(*si).map_err(|e| format!("{}: {e}", path.display()))?;
                    let held = match symbol.section() {
                        SymbolSection::Section(sec) if raw.contains_key(&sec.0) => Some(sec.0),
                        SymbolSection::Section(_)
                        | SymbolSection::Unknown
                        | SymbolSection::None
                        | SymbolSection::Undefined
                        | SymbolSection::Absolute
                        | SymbolSection::Common => None,
                        _ => None,
                    };
                    let name = symbol.name().map_err(|e| e.to_string())?;
                    if symbol.kind() == SymbolKind::Section {
                        // A section symbol: the section itself, by its content.
                        Some((held, 0u64))
                    } else if mangled(name) || held.is_none() {
                        // A path's symbol, or one this object does not hold: by its name, wherever
                        // it is defined.
                        h.update(b"sym");
                        h.update(keyed(name).as_bytes());
                        match held {
                            Some(sec) => {
                                if symbol.address() != 0 {
                                    h.update(symbol.address().to_le_bytes());
                                }
                                edges.push(Edge::Local(sec));
                            }
                            None => {
                                if !name.is_empty() {
                                    edges.push(Edge::Named(name.to_owned()));
                                }
                            }
                        }
                        None
                    } else {
                        // A datum this object holds under a counter's name: by its content.
                        Some((held, symbol.address()))
                    }
                }
                RelocationTarget::Section(sec) => Some((raw.contains_key(&sec.0).then_some(sec.0), 0)),
                RelocationTarget::Absolute => {
                    h.update(b"abs");
                    None
                }
                other => {
                    h.update(format!("{other:?}").as_bytes());
                    None
                }
            };
            if let Some((held, at)) = section_target {
                h.update(b"anon");
                h.update(at.to_le_bytes());
                match held.and_then(|sec| bytes_digest.get(&sec).map(|d| (sec, d))) {
                    Some((sec, d)) => {
                        h.update(d);
                        edges.push(Edge::Local(sec));
                    }
                    // A section the reach does not follow (debug or unwind info).
                    None => h.update(b"unkept"),
                }
            }
        }
        let identity = match starts.remove(idx) {
            Some((Some(name), _)) | Some((None, Some(name))) => name,
            Some((None, None)) | None => format!("anon:{}", hex(&bytes_digest[idx])),
        };
        sections.insert(*idx, Section { identity, own: h.finalize().into(), edges });
    }
    Ok(Parsed { sections, defined, always })
}

/// One kept section as read: its kind, size, alignment, bytes with relocated fields zeroed, and
/// relocations (offset, width, addend, kind, target).
type Raw = (SectionKind, u64, u64, Vec<u8>, Vec<(u64, u8, i64, String, RelocationTarget)>);

/// The crates' session directory names, and each object with the crate it came from.
type Objects = (Vec<String>, Vec<(u32, PathBuf)>);

/// A `u32` index into a vector.
fn at(n: u32) -> usize {
    usize::try_from(n).expect("a u32 index fits a usize")
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Every object of every workspace crate's newest finalized incremental session, with the crate's
/// session directory it came from.
fn objects(target: &Path) -> Result<Objects, String> {
    let incremental = target.join("incremental");
    let mut crates = Vec::new();
    let mut out = Vec::new();
    let mut dirs: Vec<PathBuf> = Vec::new();
    for crate_dir in fs::read_dir(&incremental).map_err(|e| format!("{}: {e}", incremental.display()))? {
        let crate_dir = crate_dir.map_err(|e| e.to_string())?.path();
        if crate_dir.is_dir() {
            dirs.push(crate_dir);
        }
    }
    dirs.sort();
    for crate_dir in dirs {
        let mut sessions: Vec<(std::time::SystemTime, PathBuf)> = Vec::new();
        for session in fs::read_dir(&crate_dir).map_err(|e| e.to_string())? {
            let session = session.map_err(|e| e.to_string())?;
            let name = session.file_name().to_string_lossy().into_owned();
            // A finalized session is `s-<time>-<id>-<svh>`; one in progress is `s-<time>-<id>-working`.
            let fields: Vec<&str> = name.split('-').collect();
            if !session.path().is_dir() || fields.first() != Some(&"s") || fields.last() == Some(&"working") {
                continue;
            }
            let modified = session.metadata().and_then(|m| m.modified()).map_err(|e| e.to_string())?;
            sessions.push((modified, session.path()));
        }
        sessions.sort();
        let Some((_, newest)) = sessions.pop() else { continue };
        let index = u32::try_from(crates.len()).map_err(|e| e.to_string())?;
        crates.push(crate_dir.file_name().map(|n| n.to_string_lossy().into_owned()).ok_or("crate directory name")?);
        let mut paths = Vec::new();
        for entry in fs::read_dir(&newest).map_err(|e| e.to_string())? {
            let path = entry.map_err(|e| e.to_string())?.path();
            if path.extension().is_some_and(|e| e == "o") {
                paths.push(path);
            }
        }
        paths.sort();
        out.extend(paths.into_iter().map(|p| (index, p)));
    }
    Ok((crates, out))
}

/// Where an edge leads: an item of the same object, or a name a linked crate may define.
#[derive(Clone, Copy)]
enum Target {
    Node(u32),
    Name(u32),
}

/// The workspace's items as one graph: node ids, each node's entry digest, and its edges.
pub(crate) struct Graph {
    /// Each crate's session directory name.
    crates: Vec<String>,
    entry: Vec<Hash>,
    /// Each node's crate.
    krate: Vec<u32>,
    identity: Vec<String>,
    edges: Vec<Vec<Target>>,
    /// Every name the objects define or refer to, and its id.
    name_ids: HashMap<String, u32>,
    names: Vec<String>,
    /// Each name's global definitions: what a reference by that name can bind to.
    global: Vec<Vec<u32>>,
    /// Each name's definitions of any binding: what a test's own function can be.
    any: Vec<Vec<u32>>,
    /// The one crate that defines a mangled name, where only one does.
    owner: Vec<Option<u32>>,
    /// The entry digest of a name no linked crate defines: by its key, so a unit's suffix on a
    /// dependency's name changes nothing.
    leaf: Vec<Hash>,
    /// Whether a name is the standard library's `std::process`: a test that reaches it can run
    /// another program, which no relocation of its own reaches.
    process: Vec<bool>,
    always: Vec<u32>,
}

/// One test binary's view of the graph: the crates it links.
pub(crate) struct Binary {
    linked: Vec<bool>,
    /// Every symbol name the binary holds.
    symbols: Vec<String>,
}

impl Graph {
    pub(crate) fn build(target: &Path, workers: usize) -> Result<Graph, String> {
        let (crates, paths) = objects(target)?;
        let parsed: Mutex<Vec<(usize, Parsed)>> = Mutex::new(Vec::with_capacity(paths.len()));
        let next = Mutex::new(0usize);
        let failure: Mutex<Option<String>> = Mutex::new(None);
        thread::scope(|scope| {
            for _ in 0..workers.max(1) {
                scope.spawn(|| loop {
                    let i = {
                        let mut n = next.lock().expect("lock");
                        let i = *n;
                        *n += 1;
                        i
                    };
                    let Some((_, path)) = paths.get(i) else { break };
                    match parse(path) {
                        Ok(p) => parsed.lock().expect("lock").push((i, p)),
                        Err(e) => {
                            *failure.lock().expect("lock") = Some(e);
                            break;
                        }
                    }
                });
            }
        });
        if let Some(e) = failure.into_inner().expect("lock") {
            return Err(e);
        }
        let mut parsed = parsed.into_inner().expect("lock");
        parsed.sort_by_key(|(i, _)| *i);
        // Node ids: one per kept section of each object.
        let mut ids: Vec<HashMap<usize, u32>> = Vec::with_capacity(parsed.len());
        let mut entry = Vec::new();
        let mut krate = Vec::new();
        let mut identity = Vec::new();
        for (i, p) in &parsed {
            let mut map = HashMap::new();
            let mut keys: Vec<&usize> = p.sections.keys().collect();
            keys.sort();
            for idx in keys {
                let s = &p.sections[idx];
                map.insert(*idx, u32::try_from(entry.len()).map_err(|e| e.to_string())?);
                entry.push(sha(&[s.identity.as_bytes(), &s.own]));
                krate.push(paths[*i].0);
                identity.push(s.identity.clone());
            }
            ids.push(map);
        }
        let mut name_ids: HashMap<String, u32> = HashMap::new();
        let mut names: Vec<String> = Vec::new();
        let mut intern = |name: &str| -> Result<u32, String> {
            if let Some(id) = name_ids.get(name) {
                return Ok(*id);
            }
            let id = u32::try_from(names.len()).map_err(|e| e.to_string())?;
            names.push(name.to_owned());
            name_ids.insert(name.to_owned(), id);
            Ok(id)
        };
        let mut global: Vec<Vec<u32>> = Vec::new();
        let mut any: Vec<Vec<u32>> = Vec::new();
        for (o, (_, p)) in parsed.iter().enumerate() {
            for (name, sec, is_global) in &p.defined {
                let Some(node) = ids[o].get(sec) else { continue };
                let id = usize::try_from(intern(name)?).map_err(|e| e.to_string())?;
                if any.len() <= id {
                    any.resize(id + 1, Vec::new());
                    global.resize(id + 1, Vec::new());
                }
                any[id].push(*node);
                if *is_global {
                    global[id].push(*node);
                }
            }
        }
        let mut edges: Vec<Vec<Target>> = vec![Vec::new(); entry.len()];
        let mut always = Vec::new();
        for (o, (_, p)) in parsed.iter().enumerate() {
            for (idx, s) in &p.sections {
                let from = usize::try_from(ids[o][idx]).map_err(|e| e.to_string())?;
                let mut out = Vec::with_capacity(s.edges.len());
                for e in &s.edges {
                    match e {
                        Edge::Local(sec) => {
                            if let Some(id) = ids[o].get(sec) {
                                out.push(Target::Node(*id));
                            }
                        }
                        Edge::Named(name) => out.push(Target::Name(intern(name)?)),
                    }
                }
                edges[from] = out;
            }
            for sec in &p.always {
                if let Some(id) = ids[o].get(sec) {
                    always.push(*id);
                }
            }
        }
        always.sort_unstable();
        always.dedup();
        any.resize(names.len(), Vec::new());
        global.resize(names.len(), Vec::new());
        for defs in any.iter_mut().chain(global.iter_mut()) {
            defs.sort_unstable();
            defs.dedup();
        }
        let owner = names
            .iter()
            .zip(&any)
            .map(|(name, defs)| {
                let first = krate[at(*defs.first()?)];
                let one = defs.iter().all(|d| krate[at(*d)] == first);
                (one && mangled(name)).then_some(first)
            })
            .collect();
        let leaf = names.iter().map(|name| sha(&[b"leaf", keyed(name).as_bytes()])).collect();
        let process = names.iter().map(|name| in_process_module(name)).collect();
        Ok(Graph { crates, entry, krate, identity, edges, name_ids, names, global, any, owner, leaf, process, always })
    }

    pub(crate) fn nodes(&self) -> usize {
        self.entry.len()
    }

    /// The crates a linked binary holds: those whose own names, defined by no other crate, its
    /// symbol table holds.
    pub(crate) fn binary(&self, path: &Path) -> Result<Binary, String> {
        let data = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let file = object::File::parse(&*data).map_err(|e| format!("{}: {e}", path.display()))?;
        let mut linked = vec![false; self.crates.len()];
        let mut symbols = Vec::new();
        for symbol in file.symbols() {
            let Ok(name) = symbol.name() else { continue };
            if name.is_empty() {
                continue;
            }
            if let Some(Some(c)) = self.name_ids.get(name).map(|id| self.owner[at(*id)]) {
                linked[at(c)] = true;
            }
            symbols.push(name.to_owned());
        }
        Ok(Binary { linked, symbols })
    }

    fn linked(&self, binary: &Binary, node: u32) -> bool {
        binary.linked[at(self.krate[at(node)])]
    }

    /// The items of the linked crates a root name defines.
    fn root_nodes(&self, binary: &Binary, roots: &[&str]) -> Vec<u32> {
        let mut out = Vec::new();
        for root in roots {
            let Some(id) = self.name_ids.get(*root) else { continue };
            out.extend(self.any[at(*id)].iter().copied().filter(|n| self.linked(binary, *n)));
        }
        out
    }

    /// Every item `roots` reach in `binary`, calling `visit` with each item (`Ok(node)`) or each
    /// leaf name (`Err(name id)`) once.
    fn walk(&self, binary: &Binary, roots: &[&str], seen: &mut Seen, mut visit: impl FnMut(Result<u32, u32>)) -> bool {
        let mut stack = self.root_nodes(binary, roots);
        if stack.is_empty() {
            return false;
        }
        stack.extend(self.always.iter().copied().filter(|n| self.linked(binary, *n)));
        seen.next(self.entry.len(), self.names.len());
        while let Some(n) = stack.pop() {
            if !seen.node(n) {
                continue;
            }
            visit(Ok(n));
            for target in &self.edges[at(n)] {
                match *target {
                    Target::Node(m) => stack.push(m),
                    Target::Name(k) => {
                        let defs = &self.global[at(k)];
                        let before = stack.len();
                        stack.extend(defs.iter().copied().filter(|d| self.linked(binary, *d)));
                        if stack.len() == before && seen.name(k) {
                            visit(Err(k));
                        }
                    }
                }
            }
        }
        true
    }

    /// The reach of `roots` in `binary` under `context`; `None` where no root is a workspace item.
    pub(crate) fn reach(&self, binary: &Binary, roots: &[&str], context: &Hash, seen: &mut Seen) -> Option<Reach> {
        let mut sum = [0u64; 4];
        let mut items = 0usize;
        let mut spawns = false;
        let reached = self.walk(binary, roots, seen, |item| {
            items += 1;
            let digest = match item {
                Ok(n) => &self.entry[at(n)],
                Err(k) => {
                    spawns = spawns || self.process[at(k)];
                    &self.leaf[at(k)]
                }
            };
            add(&mut sum, digest);
        });
        if !reached {
            return None;
        }
        let mut words = Vec::with_capacity(32);
        for w in sum {
            words.extend_from_slice(&w.to_le_bytes());
        }
        Some(Reach { digest: hex(&sha(&[context, &words, &items.to_le_bytes()])), items, spawns })
    }

    /// Every item `roots` reach in `binary`, one line each: its crate, identity and entry digest,
    /// or a leaf's name.
    fn explain(&self, binary: &Binary, roots: &[&str]) -> Vec<String> {
        let mut seen = Seen::default();
        let mut lines = Vec::new();
        self.walk(binary, roots, &mut seen, |item| {
            let line = match item {
                Ok(n) => format!("{}\t{}\t{}", self.crates[at(self.krate[at(n)])], self.identity[at(n)], hex(&self.entry[at(n)])),
                Err(k) => format!("leaf\t{}", self.names[at(k)]),
            };
            lines.push(line);
        });
        lines.sort();
        lines
    }
}

/// One test's reach: the digest of every item it reaches, how many it reaches, and whether one of
/// them is the standard library's `std::process`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Reach {
    pub(crate) digest: String,
    pub(crate) items: usize,
    pub(crate) spawns: bool,
}

/// Whether `name` is an item of the standard library's `std::process::Command`, the one way a test
/// starts another program, read by its path (`std::process::id` and the rest of the module start
/// nothing).
fn in_process_module(name: &str) -> bool {
    match rustc_demangle::try_demangle(name) {
        Ok(path) => {
            let path = format!("{path:#}");
            let mut segments = path.split("::");
            segments.next() == Some("std") && segments.next() == Some("process") && segments.next() == Some("Command")
        }
        Err(_) => false,
    }
}

/// Which items and leaf names one walk has reached, cleared by epoch.
#[derive(Default)]
pub(crate) struct Seen {
    epoch: u32,
    nodes: Vec<u32>,
    names: Vec<u32>,
}

impl Seen {
    fn next(&mut self, nodes: usize, names: usize) {
        self.epoch += 1;
        if self.nodes.len() < nodes {
            self.nodes.resize(nodes, 0);
        }
        if self.names.len() < names {
            self.names.resize(names, 0);
        }
    }

    /// Whether `n` is reached for the first time in this walk.
    fn node(&mut self, n: u32) -> bool {
        let slot = &mut self.nodes[at(n)];
        let first = *slot != self.epoch;
        *slot = self.epoch;
        first
    }

    fn name(&mut self, k: u32) -> bool {
        let slot = &mut self.names[at(k)];
        let first = *slot != self.epoch;
        *slot = self.epoch;
        first
    }
}

/// The multiset sum: each item's digest added as a 256-bit number.
fn add(sum: &mut [u64; 4], digest: &Hash) {
    let mut carry = false;
    for (word, chunk) in sum.iter_mut().zip(digest.as_chunks::<8>().0) {
        let (partial, over) = word.overflowing_add(u64::from_le_bytes(*chunk));
        let (total, over_carry) = partial.overflowing_add(u64::from(carry));
        *word = total;
        carry = over || over_carry;
    }
}

/// The test functions of one linked test binary, by the names its symbol table gives them: for each
/// test, the mangled names of the function and the harness closure that calls it.
pub(crate) fn roots(binary: &Binary, krate: &str, tests: &[String]) -> BTreeMap<String, Vec<String>> {
    let wanted: HashMap<String, &String> = tests
        .iter()
        .flat_map(|t| {
            let path = format!("{krate}::{t}");
            [(path.clone(), t), (format!("{path}::{{closure#0}}"), t)]
        })
        .collect();
    let mut out: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for name in &binary.symbols {
        // The test function, or where it is inlined away, the harness's descriptor of the test,
        // which holds the closure that calls it.
        if !mangled(name) {
            continue;
        }
        let demangled = format!("{:#}", rustc_demangle::demangle(name));
        if let Some(test) = wanted.get(&demangled) {
            out.entry((*test).clone()).or_default().push(name.clone());
        }
    }
    out
}

/// One suite's crate and tests, as `cargo nextest list` states them.
fn suite_tests(suite: &serde_json::Value) -> Result<(&str, String, Vec<String>), String> {
    let path = suite["binary-path"].as_str().ok_or("binary-path")?;
    let name = suite["binary-name"].as_str().ok_or("binary-name")?;
    // A crate is named by its target, with `-` read as `_`.
    let krate = name.replace('-', "_");
    let tests: Vec<String> = match suite["testcases"].as_object() {
        Some(cases) => cases.keys().cloned().collect(),
        None => Vec::new(),
    };
    Ok((path, krate, tests))
}

/// Each listed binary's tests, each with its reach (`None` where unkeyed).
pub(crate) type Reaches = BTreeMap<String, BTreeMap<String, Option<Reach>>>;

/// One test binary's tests, each with its reach (or `None` where unkeyed).
fn reach_suite(graph: &Graph, context: &Hash, suite: &serde_json::Value, seen: &mut Seen) -> Result<BTreeMap<String, Option<Reach>>, String> {
    let (path, krate, tests) = suite_tests(suite)?;
    let binary = graph.binary(Path::new(path))?;
    let roots = roots(&binary, &krate, &tests);
    let mut per = BTreeMap::new();
    for test in tests {
        let names: Vec<&str> = match roots.get(&test) {
            Some(v) => v.iter().map(String::as_str).collect(),
            None => Vec::new(),
        };
        let reach = graph.reach(&binary, &names, context, seen);
        per.insert(test, reach);
    }
    Ok(per)
}

/// Every test `listed` (nextest's test list) names, with its reach in the objects of the profile
/// directory `profile_dir` (`<target>/<profile>`), under `context`: the graph is read once and
/// the binaries are walked on every core.
pub(crate) fn reach_all(profile_dir: &Path, listed: &serde_json::Value, context: &str) -> Result<(Reaches, usize), String> {
    let workers = thread::available_parallelism().map(|n| n.get()).map_err(|e| e.to_string())?;
    let graph = Graph::build(profile_dir, workers)?;
    let context = sha(&[context.as_bytes()]);
    let suites = listed["rust-suites"].as_object().ok_or("no rust-suites in the list")?;
    let work: Vec<(&String, &serde_json::Value)> = suites.iter().collect();
    let results: Mutex<Reaches> = Mutex::new(BTreeMap::new());
    let next = Mutex::new(0usize);
    let failure: Mutex<Option<String>> = Mutex::new(None);
    thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                let mut seen = Seen::default();
                loop {
                    let i = {
                        let mut n = next.lock().expect("lock");
                        let i = *n;
                        *n += 1;
                        i
                    };
                    let Some((binary_id, suite)) = work.get(i) else { break };
                    match reach_suite(&graph, &context, suite, &mut seen) {
                        Ok(per) => {
                            results.lock().expect("lock").insert((*binary_id).clone(), per);
                        }
                        Err(e) => {
                            *failure.lock().expect("lock") = Some(e);
                            break;
                        }
                    }
                }
            });
        }
    });
    if let Some(e) = failure.into_inner().expect("lock") {
        return Err(e);
    }
    Ok((results.into_inner().expect("lock"), graph.nodes()))
}

/// `xtask reach PROFILE_DIR NEXTEST_LIST_JSON CONTEXT`: every listed test's reach, as JSON.
/// `xtask reach PROFILE_DIR NEXTEST_LIST_JSON --explain BINARY_ID TEST`: the crates one test's
/// binary links, its roots, and every item it reaches, one line each.
pub(crate) fn cmd(args: &[String]) -> Result<(), String> {
    let read = |list: &String| -> Result<serde_json::Value, String> {
        serde_json::from_slice(&fs::read(list).map_err(|e| format!("{list}: {e}"))?).map_err(|e| format!("{list}: {e}"))
    };
    match args {
        [target, list, flag, binary_id, test] if flag == "--explain" => {
            let listed = read(list)?;
            let workers = thread::available_parallelism().map(|n| n.get()).map_err(|e| e.to_string())?;
            let graph = Graph::build(Path::new(target), workers)?;
            let suite = &listed["rust-suites"][binary_id.as_str()];
            let (path, krate, tests) = suite_tests(suite)?;
            let binary = graph.binary(Path::new(path))?;
            for (c, name) in graph.crates.iter().enumerate() {
                if binary.linked[c] {
                    println!("linked\t{name}");
                }
            }
            let roots = roots(&binary, &krate, &tests);
            let names: Vec<&str> = match roots.get(test.as_str()) {
                Some(v) => v.iter().map(String::as_str).collect(),
                None => Vec::new(),
            };
            for name in &names {
                println!("root\t{name}");
            }
            for line in graph.explain(&binary, &names) {
                println!("{line}");
            }
            Ok(())
        }
        [target, list, context] => {
            let started = std::time::Instant::now();
            let listed = read(list)?;
            let (reaches, nodes) = reach_all(Path::new(target), &listed, context)?;
            let (mut keyed, mut unkeyed) = (0usize, 0usize);
            let mut out = serde_json::Map::new();
            for (binary_id, per) in reaches {
                let mut tests = serde_json::Map::new();
                for (test, reach) in per {
                    let value = match reach {
                        Some(reach) => {
                            keyed += 1;
                            serde_json::json!({"digest": reach.digest, "items": reach.items, "spawns": reach.spawns})
                        }
                        None => {
                            unkeyed += 1;
                            serde_json::Value::Null
                        }
                    };
                    tests.insert(test, value);
                }
                out.insert(binary_id, serde_json::Value::Object(tests));
            }
            eprintln!("reach: {nodes} items, {:.1}s, {keyed} tests keyed, {unkeyed} unkeyed", started.elapsed().as_secs_f64());
            println!("{}", serde_json::Value::Object(out));
            Ok(())
        }
        _ => Err("usage: xtask reach PROFILE_DIR NEXTEST_LIST_JSON (CONTEXT | --explain BINARY_ID TEST)".into()),
    }
}
