//! Z* datasets from a tape, read through the one door (`tape` → `intake::Fold` → `view`), each row
//! carrying the receipt stamps of the record that produced it.
//!
//! ```text
//! zstar openings TAPE OUT.csv DURATION_SECONDS [--start-cut BEGAN_SEQ] [--only ORIGIN:CHANNEL ...]
//! zstar rfq TAPE OUT.csv DURATION_SECONDS [--selections OUT.jsonl]
//! zstar lag TAPE OUT.csv --under "REGISTRY=CODE" [--under "REGISTRY=CODE" ...] [--max-rss-mb N]
//!           [--only ORIGIN:CHANNEL ...] [--duration-s N] [--reference-fold]
//! ```
//!
//! The quote query plans its working set from canonical declarations on the complete tape.
//! Replay audits every ancestry edge against that plan, decodes at the original cuts, and retains
//! only the books and terms in the requested agreements' dependency closure. The CSV is published
//! only after the replay succeeds. `--reference-fold` applies all decoded events for an independent
//! equality check of the selected output.
//!
//! With `--only`, only frames of the named `(origin, channel)` pairs are folded (every record that is
//! not a frame still is); a frame of any other channel is left out of the view and counted, by
//! channel, with its bytes, and the skipped channels are reported at the end. The view the rows are
//! read from is then the view of the named channels: what an export depends on must be among them.
//!
//! With `--max-rss-mb N` the run stops, and says where, once the process's resident memory exceeds
//! N MiB (read from `/proc/self/statm` where the host has it, every 1,000 records, since one record
//! can be a list of megabytes), so an export never presses on a host that also records. At least
//! every 30 seconds it reports its progress on stderr, and at the end the fold's
//! per-`(origin, channel)` frames, bytes and events, largest first.
//!
//! `lag` writes what the lag of a market's quotes behind its upstream is measured from:
//! - `l2`: the top of a selected listing's full book (best bid and ask, each with its size), after
//!   every book event that changed it, as the view holds the book after folding the record;
//! - `top`: the same for a selected listing's top-of-book quote stream;
//! - `trade`: a public print on a selected listing;
//! - `tick`: every stream tick (index and benchmark values), of every stream;
//! - `fix`, `life`: determinations and lifecycle signals of selected listings;
//! - `decl`: the first selected declaration and each subsequent change to its scalar, instant,
//!   flag and agreement projection, including inherited revisions. The cut is the observed receipt,
//!   not the venue's effective time. `unselected` ends eligibility after a parent change.
//!
//! A listing is selected when it is one of the named agreements, or when its terms as the view
//! resolves them (its own and its parents': a Kalshi market's event and series) name one. Names are
//! compared whole. Prices and sizes are exact ratios (`p` or `p/q`); instants are nanoseconds from
//! the Unix epoch. A record the codec refused is counted by `(origin, channel)` and reported on
//! stderr at the end, with the records read and the rows written.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use exact::instant::UtcInstant;
use exact::name::{Agreement, Scoped};
use exact::num::{Int, Sign};
use exact::schema::{BookExtent, BookLevel, ParamValue, Side};
use intake::Fold;
use proposer::q_to_ratio_string;
use proposer::qmath::mag_to_decimal_string;
use tape::record::{Envelope, Record};
use tape::store::TapeReader;
use view::{Event, LifecycleKind, ObligationKind, Stamp, View};

#[path = "zstar/basis.rs"]
mod basis;
#[path = "zstar/executions.rs"]
mod executions;
#[path = "zstar/factors.rs"]
mod factors;
#[path = "zstar/forecast.rs"]
mod forecast;
#[cfg(test)]
#[path = "zstar/isolation.rs"]
mod isolation;
#[path = "zstar/observe.rs"]
mod observe;
#[path = "zstar/openings.rs"]
mod openings;
#[path = "zstar/paired.rs"]
mod paired;
#[path = "zstar/pretrain.rs"]
mod pretrain;
#[path = "zstar/quote_projection.rs"]
mod quote_projection;
#[path = "zstar/rfq.rs"]
mod rfq;
#[path = "zstar/scenarios.rs"]
mod scenarios;
#[path = "zstar/source.rs"]
mod source;

use quote_projection::{Ancestry, Projection};

const USAGE: &str =
    "usage: zstar scenarios STUDY.json NEW.jsonl [--profile | --public-segment FILE.zst PREFIX_CLOCKS REGISTRY START_NS END_NS STUDY_SHA256]\n       zstar intervention PANEL.json\n       zstar source TAPE PLAN.json CLOSE_EPOCH_S\n       zstar basis TAPE PLAN.json CLOSE_EPOCH_S PAIRS SEED\n       zstar paired TAPE PLAN.json EXCLUSIVE_TAIL NEW_DIRECTORY\n       zstar observe TAPE PLAN.json\n       zstar roll --protocol PLAN.json\n       zstar roll TAPE PLAN.json [--blob-dir DIR] [--follow | --inspect | --reconcile-only]\n       zstar executions ORDER_ARCHIVE.json\n       zstar factors TAPE PLAN.json NEW_OUTPUT_DIR\n       zstar condition TAPE MODEL DOMAIN.json PROFILE.json PANEL.json\n       zstar initialize SEED NEW_MODEL\n       zstar forecast TAPE MODEL DOMAIN.json [FAMILY.json]\n       zstar learn TAPE INITIAL_MODEL RATE\n       zstar score TAPE LOG_SERIES_TERMS\n       zstar openings TAPE OUT.csv DURATION_SECONDS [--start-cut BEGAN_SEQ] [--only ORIGIN:CHANNEL ...]\n       zstar rfq TAPE OUT.csv DURATION_SECONDS [--selections OUT.jsonl]\n       zstar lag TAPE OUT.csv --under \"REGISTRY=CODE\" [--under ...] [--max-rss-mb N] \
       [--only ORIGIN:CHANNEL ...] [--duration-s N] [--reference-fold]";

/// The process's resident memory in MiB, where the host states it in `/proc/self/statm` (pages of
/// 4 KiB), or None where it does not.
fn resident_mib() -> Option<u64> {
    // A host without the file (macOS) states no resident size this way; that is the answer None.
    let statm = match std::fs::read_to_string("/proc/self/statm") {
        Ok(text) => text,
        Err(_) => return None,
    };
    let pages: u64 = match statm.split(' ').nth(1)?.parse() {
        Ok(pages) => pages,
        Err(_) => return None,
    };
    Some(pages * 4 / 1024)
}

type NameKey = (Vec<u8>, Vec<u8>);

/// Which top a row reports: its kind (`l2` or `top`), its origin, and its listing.
type TopKey = (String, String, NameKey);

/// A top of book as written: best bid and its size, best ask and its size, each an exact ratio or
/// empty where the side is empty.
#[derive(PartialEq, Eq)]
struct Top {
    bid: String,
    bid_qty: String,
    ask: String,
    ask_qty: String,
}

fn key_of(agreement: &Agreement) -> NameKey {
    (
        agreement.id().registry().to_vec(),
        agreement.id().code().to_vec(),
    )
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

fn int_text(value: &Int) -> String {
    match value {
        Int::Zero => "0".to_owned(),
        Int::Of { sign, mag } => {
            let digits = mag_to_decimal_string(mag.as_mag());
            match sign {
                Sign::Pos => digits,
                Sign::Neg => format!("-{digits}"),
            }
        }
    }
}

fn instant_text(at: Option<&UtcInstant>) -> String {
    match at {
        Some(at) => int_text(at.ticks_ns()),
        None => String::new(),
    }
}

fn side_text(side: Option<&Side>) -> &'static str {
    match side {
        Some(Side::Buy) => "buy",
        Some(Side::Sell) => "sell",
        None => "",
    }
}

fn lifecycle_text(kind: LifecycleKind) -> &'static str {
    match kind {
        LifecycleKind::Created => "created",
        LifecycleKind::Activated => "activated",
        LifecycleKind::Halted => "halted",
        LifecycleKind::Resumed => "resumed",
        LifecycleKind::Closed => "closed",
        LifecycleKind::Finalized => "finalized",
        LifecycleKind::CorporateAction => "corporate_action",
    }
}

/// A CSV field: quoted, with its quotes doubled, where it holds a comma, a quote or a line break.
fn field(value: &str) -> String {
    if value
        .bytes()
        .any(|b| b == b',' || b == b'"' || b == b'\n' || b == b'\r')
    {
        format!("\"{}\"", value.replace('"', "\"\""))
    } else {
        value.to_owned()
    }
}

/// The best level of one side, as `(price, size)`, or two empty fields where the side is empty.
fn best(level: Option<&BookLevel>) -> (String, String) {
    match level {
        Some(level) => (
            q_to_ratio_string(&level.price),
            q_to_ratio_string(&level.qty),
        ),
        None => (String::new(), String::new()),
    }
}

struct Lag {
    under: Vec<Agreement>,
    /// Selection as of the last relevant declaration, never the plan's union over time.
    selected: BTreeMap<NameKey, bool>,
    /// Reverse edges observed so far. An obsolete edge can trigger an extra lookup but cannot
    /// select a listing: only the canonical view decides membership at this cut.
    children: BTreeMap<NameKey, BTreeSet<NameKey>>,
    /// The top last written for each `(kind, origin, listing)`, so only changes are written.
    last_top: BTreeMap<TopKey, Top>,
    /// Last exported projection per selected listing, for revision deduplication.
    declared: BTreeMap<NameKey, String>,
    rows: u64,
}

impl Lag {
    fn revisions(
        &mut self,
        out: &mut impl Write,
        view: &View,
        stamp: Stamp,
        cut: u64,
        events: &[Event],
        projection: Option<&Projection>,
    ) -> std::io::Result<()> {
        let mut changed = Vec::new();
        for event in events {
            let (Event::ListingDeclared {
                listing, params, ..
            }
            | Event::AgreementTerms {
                agreement: listing,
                params,
            }) = event
            else {
                continue;
            };
            if projection.is_some_and(|p| !p.keeps(event)) {
                continue;
            }
            let child = key_of(listing);
            for param in params {
                if let ParamValue::Agreement { agreement } = &param.value {
                    self.children
                        .entry(key_of(agreement))
                        .or_default()
                        .insert(child.clone());
                }
            }
            changed.push(child);
        }
        let mut affected = BTreeSet::new();
        while let Some(key) = changed.pop() {
            if let Some(children) = self.children.get(&key) {
                if !affected.contains(&key) {
                    changed.extend(children.iter().cloned());
                }
            }
            affected.insert(key);
        }
        for key in affected {
            let listing = Agreement::of(Scoped::of(&key.0, &key.1));
            if projection.is_some_and(|p| !p.keeps_book(&listing)) {
                continue;
            }
            self.selected.remove(&key);
            if self.is_selected(view, &listing) {
                self.declare(out, view, stamp, cut, &listing)?;
            } else if self.declared.remove(&key).is_some() {
                self.last_top.retain(|(_, _, name), _| name != &key);
                writeln!(
                    out,
                    "unselected,{},{},{cut},,{},{},,,,,,,",
                    stamp.wall_ns,
                    stamp.monotonic_ns,
                    field(&text(&key.0)),
                    field(&text(&key.1))
                )?;
                self.rows += 1;
            }
        }
        Ok(())
    }

    fn declare(
        &mut self,
        out: &mut impl Write,
        view: &View,
        stamp: Stamp,
        cut: u64,
        listing: &Agreement,
    ) -> std::io::Result<()> {
        let key = key_of(listing);
        let Some(resolved) = view.listing(listing) else {
            return Ok(());
        };
        let mut terms: Vec<String> = Vec::new();
        for param in &resolved.params {
            let name = text(param.quantity.id().code());
            let value = match &param.value {
                ParamValue::Scalar { value } => Some(q_to_ratio_string(value)),
                ParamValue::Instant { value } => Some(int_text(value.ticks_ns())),
                ParamValue::Flag { value } => Some(value.to_string()),
                ParamValue::Agreement { agreement } => Some(format!(
                    "{}:{}",
                    text(agreement.id().registry()),
                    text(agreement.id().code())
                )),
                ParamValue::Asset { .. }
                | ParamValue::Quantity { .. }
                | ParamValue::Legs { .. }
                | ParamValue::Source { .. }
                | ParamValue::Inline { .. } => None,
            };
            if let Some(value) = value {
                terms.push(format!("{name}={value}"));
            }
        }
        let detail = terms.join(";");
        if self.declared.get(&key) == Some(&detail) {
            return Ok(());
        }
        writeln!(
            out,
            "decl,{},{},{cut},,{},{},,,,,,{},",
            stamp.wall_ns,
            stamp.monotonic_ns,
            field(&text(listing.id().registry())),
            field(&text(listing.id().code())),
            field(&detail),
        )?;
        self.declared.insert(key, detail);
        self.rows += 1;
        Ok(())
    }

    fn is_selected(&mut self, view: &View, listing: &Agreement) -> bool {
        let key = key_of(listing);
        if let Some(known) = self.selected.get(&key) {
            return *known;
        }
        if self.under.iter().any(|named| named == listing) {
            self.selected.insert(key, true);
            return true;
        }
        let Some(resolved) = view.listing(listing) else {
            return false;
        };
        let named = resolved.params.iter().any(|param| match &param.value {
            ParamValue::Agreement { agreement } => self.under.iter().any(|n| n == agreement),
            ParamValue::Scalar { .. }
            | ParamValue::Instant { .. }
            | ParamValue::Asset { .. }
            | ParamValue::Quantity { .. }
            | ParamValue::Flag { .. }
            | ParamValue::Legs { .. }
            | ParamValue::Source { .. }
            | ParamValue::Inline { .. } => false,
        });
        let parents_in = !resolved
            .obligations
            .iter()
            .any(|o| matches!(o, ObligationKind::ParentAgreementMissing { .. }));
        if named || parents_in {
            self.selected.insert(key, named);
        }
        named
    }

    #[allow(clippy::too_many_arguments)]
    fn write_top(
        &mut self,
        out: &mut impl Write,
        kind: &str,
        stamp: Stamp,
        cut: u64,
        origin: &str,
        listing: &Agreement,
        bids: Option<&BookLevel>,
        asks: Option<&BookLevel>,
    ) -> std::io::Result<()> {
        let (bid, bid_qty) = best(bids);
        let (ask, ask_qty) = best(asks);
        let now = Top {
            bid,
            bid_qty,
            ask,
            ask_qty,
        };
        let at: TopKey = (kind.to_owned(), origin.to_owned(), key_of(listing));
        if self.last_top.get(&at) == Some(&now) {
            return Ok(());
        }
        writeln!(
            out,
            "{kind},{},{},{cut},{},{},{},{},{},{},{},,,",
            stamp.wall_ns,
            stamp.monotonic_ns,
            field(origin),
            field(&text(listing.id().registry())),
            field(&text(listing.id().code())),
            now.bid,
            now.bid_qty,
            now.ask,
            now.ask_qty,
        )?;
        self.last_top.insert(at, now);
        self.rows += 1;
        Ok(())
    }
}

fn parse_under(raw: &str) -> Result<Agreement, String> {
    let mut parts = raw.splitn(2, '=');
    match (parts.next(), parts.next()) {
        (Some(registry), Some(code)) if !registry.is_empty() && !code.is_empty() => Ok(
            Agreement::of(Scoped::of(registry.as_bytes(), code.as_bytes())),
        ),
        (Some(_), Some(_)) | (Some(_), None) | (None, Some(_)) | (None, None) => {
            Err(format!("--under takes REGISTRY=CODE, given {raw:?}"))
        }
    }
}

/// A `--only` pair: everything before the first `:` is the origin, the rest the channel.
fn parse_only(raw: &str) -> Result<(String, String), String> {
    let mut parts = raw.splitn(2, ':');
    match (parts.next(), parts.next()) {
        (Some(origin), Some(channel)) if !origin.is_empty() && !channel.is_empty() => {
            Ok((origin.to_owned(), channel.to_owned()))
        }
        (Some(_), Some(_)) | (Some(_), None) | (None, Some(_)) | (None, None) => {
            Err(format!("--only takes ORIGIN:CHANNEL, given {raw:?}"))
        }
    }
}

#[derive(Default)]
struct ReceiptWindow {
    start: Option<u64>,
    duration: Option<u64>,
    complete: bool,
    next_cut: u64,
    run: Option<u64>,
}

impl ReceiptWindow {
    fn new(duration: Option<u64>) -> Self {
        Self {
            duration,
            ..Self::default()
        }
    }

    fn contains(&mut self, env: &Envelope) -> Result<bool, String> {
        if env.seq.0 != self.next_cut {
            return Err(format!(
                "receipt gap: expected {}, got {}",
                self.next_cut, env.seq.0
            ));
        }
        self.next_cut += 1;
        let start = *self.start.get_or_insert(env.stamp.monotonic_ns);
        let elapsed = env
            .stamp
            .monotonic_ns
            .checked_sub(start)
            .ok_or_else(|| format!("receipt before tape start at sequence {}", env.seq.0))?;
        self.complete = self.duration.is_some_and(|duration| elapsed >= duration);
        if !self.complete {
            if let Record::Began { run_id, .. } = &env.record {
                if let Some(old) = self.run.replace(*run_id) {
                    return Err(format!("recorder restart {old} -> {run_id} at cut {}; cannot carry quotes across the gap", env.seq.0));
                }
            }
        }
        Ok(!self.complete)
    }

    fn finish(&self) -> Result<(), String> {
        if self.duration.is_some() && !self.complete {
            return Err("tape ended before the full lag receipt window".to_owned());
        }
        Ok(())
    }
}

fn plan_quotes(
    tape_dir: &Path,
    under: &[Agreement],
    only: &BTreeSet<(String, String)>,
    duration_ns: Option<u64>,
    max_rss_mib: Option<u64>,
) -> Result<Projection, String> {
    let mut ancestry = Ancestry::default();
    let mut window = ReceiptWindow::new(duration_ns);
    let mut reader =
        TapeReader::open(tape_dir).map_err(|e| format!("open {}: {e}", tape_dir.display()))?;
    let mut fold = Fold::with_blob_store(reader.blob_store());
    fold.load_default_venue_terms()
        .map_err(|e| format!("venue terms: {e}"))?;
    let mut records = 0_u64;
    let mut failed: BTreeMap<(String, String), u64> = BTreeMap::new();
    let mut peak_rss_mib = resident_mib();
    let mut last_report = std::time::Instant::now();
    while let Some(env) = reader.read_next().map_err(|e| format!("plan read: {e}"))? {
        if !window.contains(&env)? {
            break;
        }
        records += 1;
        if records % 10_000 == 0 {
            let rss = resident_mib();
            peak_rss_mib = peak_rss_mib.max(rss);
            if last_report.elapsed() >= std::time::Duration::from_secs(30) {
                eprintln!(
                    "quote plan: {records} records, through wall_ns {}, RSS {rss:?} MiB",
                    env.stamp.wall_ns
                );
                last_report = std::time::Instant::now();
            }
            if let (Some(max), Some(mib)) = (max_rss_mib, rss) {
                if mib > max {
                    return Err(format!(
                        "quote planning reached {mib} MiB at cut {}",
                        env.seq.0
                    ));
                }
            }
        }
        if let Record::Frame {
            origin,
            channel,
            payload,
            ..
        } = &env.record
        {
            if (!only.is_empty() && !only.contains(&(origin.clone(), channel.clone())))
                || (origin == "kalshi"
                    && channel == "ws/v2"
                    && rfq::communications_header(payload).is_some())
            {
                continue;
            }
        }
        let outcome = fold.take_projected(&env, |_| false);
        if let Some(err) = outcome.decode_error {
            *failed.entry((err.origin, err.channel)).or_default() += 1;
        }
        for event in &outcome.events {
            ancestry.observe(event);
        }
    }
    window.finish()?;
    if !failed.is_empty() {
        return Err(format!("quote plan refused frames by channel: {failed:?}"));
    }
    let projection = ancestry.close(under);
    let (names, books, declarations) = projection.counts();
    eprintln!("quote plan: {names} names, {books} book coordinates and {declarations} declaration coordinates after {records} tape records, peak sampled RSS {peak_rss_mib:?} MiB");
    Ok(projection)
}

fn lag(
    tape_dir: &Path,
    out_path: &Path,
    under: Vec<Agreement>,
    max_rss_mib: Option<u64>,
    only: BTreeSet<(String, String)>,
    duration_ns: Option<u64>,
    reference_fold: bool,
) -> Result<(), String> {
    let projection = if reference_fold {
        None
    } else {
        Some(plan_quotes(
            tape_dir,
            &under,
            &only,
            duration_ns,
            max_rss_mib,
        )?)
    };
    let mut reader =
        TapeReader::open(tape_dir).map_err(|e| format!("open {}: {e}", tape_dir.display()))?;
    let mut fold = Fold::with_blob_store(reader.blob_store());
    fold.load_default_venue_terms()
        .map_err(|e| format!("venue terms: {e}"))?;
    let mut temporary_name = out_path.as_os_str().to_os_string();
    temporary_name.push(".partial");
    let temporary_path = PathBuf::from(temporary_name);
    let file = File::create(&temporary_path)
        .map_err(|e| format!("create {}: {e}", temporary_path.display()))?;
    let mut out = BufWriter::new(file);
    writeln!(
        out,
        "kind,wall_ns,mono_ns,cut,origin,registry,code,bid,bid_qty,ask,ask_qty,value,detail,valid_at_ns"
    )
    .map_err(|e| e.to_string())?;
    let mut lag = Lag {
        under,
        selected: BTreeMap::new(),
        children: BTreeMap::new(),
        last_top: BTreeMap::new(),
        declared: BTreeMap::new(),
        rows: 0,
    };
    let mut records: u64 = 0;
    let mut refused: BTreeMap<(String, String), u64> = BTreeMap::new();
    let mut skipped: BTreeMap<(String, String), (u64, u64)> = BTreeMap::new();
    let io = |e: std::io::Error| e.to_string();
    let mut stopped_for_memory: Option<(u64, u64)> = None;
    let mut last_report = std::time::Instant::now();
    let mut window = ReceiptWindow::new(duration_ns);
    let mut excluded_rfqs = 0_u64;
    let mut peak_rss_mib = resident_mib();
    while let Some(env) = reader.read_next().map_err(|e| format!("read: {e}"))? {
        if !window.contains(&env)? {
            eprintln!("zstar lag: receipt cut reached at sequence {}", env.seq.0);
            break;
        }
        records += 1;
        if records % 1_000 == 0 {
            let rss = resident_mib();
            peak_rss_mib = peak_rss_mib.max(rss);
            if last_report.elapsed() >= std::time::Duration::from_secs(30) {
                last_report = std::time::Instant::now();
                eprintln!(
                    "zstar lag: {records} records, receipts through wall_ns {}, {} rows, resident {} MiB",
                    env.stamp.wall_ns,
                    lag.rows,
                    match rss {
                        Some(mib) => mib.to_string(),
                        None => "(not stated by this host)".to_owned(),
                    }
                );
            }
            if let (Some(limit), Some(rss)) = (max_rss_mib, rss) {
                if rss > limit {
                    stopped_for_memory = Some((rss, env.stamp.wall_ns));
                    break;
                }
            }
        }
        if !only.is_empty() {
            if let tape::record::Record::Frame {
                origin,
                channel,
                payload,
                ..
            } = &env.record
            {
                let key = (origin.clone(), channel.clone());
                if !only.contains(&key) {
                    let entry = skipped.entry(key).or_insert((0, 0));
                    entry.0 += 1;
                    entry.1 += u64::try_from(payload.len()).map_err(|e| e.to_string())?;
                    continue;
                }
            }
        }
        // The quote dataset does not read RFQs. Don't grow the view's RFQ book merely because
        // the venue multiplexes this stream onto the same channel label as market data.
        if let tape::record::Record::Frame {
            origin,
            channel,
            payload,
            ..
        } = &env.record
        {
            if origin == "kalshi"
                && channel == "ws/v2"
                && rfq::communications_header(payload).is_some()
            {
                excluded_rfqs += 1;
                continue;
            }
        }
        let outcome = match &projection {
            Some(p) => fold.take_projected(&env, |event| p.keeps(event)),
            None => fold.take(&env),
        };
        if let Some(err) = &outcome.decode_error {
            *refused
                .entry((err.origin.clone(), err.channel.clone()))
                .or_insert(0) += 1;
        }
        if let Some(p) = &projection {
            if outcome.events.iter().any(|e| !p.covers(e)) {
                return Err(format!(
                    "quote replay found a declaration edge absent from the plan at cut {}",
                    env.seq.0
                ));
            }
        }
        let stamp = outcome.stamp;
        let cut = outcome.cut;
        // The frame is atomic: resolve inherited revisions before quoting at its cut.
        lag.revisions(
            &mut out,
            fold.view(),
            stamp,
            cut,
            &outcome.events,
            projection.as_ref(),
        )
        .map_err(io)?;
        for event in &outcome.events {
            if projection.as_ref().is_some_and(|p| !p.keeps(event)) {
                continue;
            }
            let view = fold.view();
            match event {
                Event::BookSnapshot {
                    origin,
                    listing,
                    extent,
                    ..
                } => {
                    if !lag.is_selected(view, listing) {
                        continue;
                    }
                    match extent {
                        BookExtent::Full => {
                            if let Some(book) = view.book(origin, listing) {
                                lag.write_top(
                                    &mut out, "l2", stamp, cut, origin, listing, book.bids.first(),
                                    book.asks.first(),
                                )
                                .map_err(io)?;
                            }
                        }
                        BookExtent::Top => {
                            if let Some(top) = view.top_quote(origin, listing) {
                                lag.write_top(
                                    &mut out, "top", stamp, cut, origin, listing, top.bids.first(),
                                    top.asks.first(),
                                )
                                .map_err(io)?;
                            }
                        }
                    }
                }
                Event::BookUpdates {
                    origin, listing, ..
                } => {
                    if !lag.is_selected(view, listing) {
                        continue;
                    }
                    let (bids, asks) = match view.book(origin, listing) {
                        Some(book) => (book.bids.first(), book.asks.first()),
                        None => (None, None),
                    };
                    lag.write_top(&mut out, "l2", stamp, cut, origin, listing, bids, asks)
                        .map_err(io)?;
                }
                Event::TradePrint {
                    origin,
                    listing,
                    side,
                    price,
                    qty,
                    trade_id,
                    ..
                } => {
                    if !lag.is_selected(view, listing) {
                        continue;
                    }
                    writeln!(
                        out,
                        "trade,{},{},{cut},{},{},{},{},{},,,{},{},",
                        stamp.wall_ns,
                        stamp.monotonic_ns,
                        field(origin),
                        field(&text(listing.id().registry())),
                        field(&text(listing.id().code())),
                        q_to_ratio_string(price),
                        q_to_ratio_string(qty),
                        side_text(side.as_ref()),
                        field(trade_id),
                    )
                    .map_err(io)?;
                    lag.rows += 1;
                }
                Event::StreamTick {
                    party,
                    quantity,
                    stream_label,
                    value,
                    valid_at,
                    ..
                } => {
                    writeln!(
                        out,
                        "tick,{},{},{cut},{},{},{},,,,,{},{},{}",
                        stamp.wall_ns,
                        stamp.monotonic_ns,
                        field(&text(party.id().code())),
                        field(&text(quantity.id().registry())),
                        field(&text(quantity.id().code())),
                        q_to_ratio_string(value),
                        field(stream_label),
                        instant_text(valid_at.as_ref()),
                    )
                    .map_err(io)?;
                    lag.rows += 1;
                }
                Event::Determination {
                    listing,
                    value,
                    label,
                    preliminary,
                    ..
                } => {
                    if !lag.is_selected(view, listing) {
                        continue;
                    }
                    writeln!(
                        out,
                        "fix,{},{},{cut},,{},{},,,,,{},{},",
                        stamp.wall_ns,
                        stamp.monotonic_ns,
                        field(&text(listing.id().registry())),
                        field(&text(listing.id().code())),
                        q_to_ratio_string(value),
                        field(&format!("{label};preliminary={preliminary}")),
                    )
                    .map_err(io)?;
                    lag.rows += 1;
                }
                Event::LifecycleSignal {
                    origin,
                    target,
                    kind,
                    detail,
                    effective_at,
                } => {
                    if !lag.is_selected(view, target) {
                        continue;
                    }
                    writeln!(
                        out,
                        "life,{},{},{cut},{},{},{},,,,,{},{},{}",
                        stamp.wall_ns,
                        stamp.monotonic_ns,
                        field(origin),
                        field(&text(target.id().registry())),
                        field(&text(target.id().code())),
                        lifecycle_text(*kind),
                        field(detail),
                        instant_text(effective_at.as_ref()),
                    )
                    .map_err(io)?;
                    lag.rows += 1;
                }
                Event::ListingDeclared { .. }
                | Event::AgreementTerms { .. }
                | Event::VenueTermDeclared(_)
                | Event::RfqSignal { .. }
                | Event::SettlementFinalized { .. }
                | Event::OfficialRelease { .. }
                | Event::ClockReading { .. }
                | Event::AccountTerms { .. }
                | Event::AccountLifecycle { .. }
                | Event::AccountSourceServed { .. }
                | Event::AccountEvidence { .. }
                | Event::PositionEvidence { .. }
                | Event::BalanceAttested { .. }
                | Event::PositionAttested { .. }
                | Event::CashPosting { .. }
                | Event::HistoryWindow { .. }
                | Event::Fill { .. }
                | Event::OrderState { .. }
                | Event::SourceServed { .. }
                | Event::SourceUnavailable { .. }
                | Event::Maintenance { .. }
                | Event::WordStated { .. }
                | Event::OrderSubmitted { .. }
                | Event::OrderDispatched { .. }
                | Event::ForecastIssued { .. } => {}
            }
        }
    }
    out.flush().map_err(io)?;
    let selected = lag.selected.values().filter(|s| **s).count();
    eprintln!(
        "zstar lag: {records} records, {} rows, {selected} listings selected of {} seen",
        lag.rows,
        lag.selected.len()
    );
    eprintln!("  peak sampled replay RSS {peak_rss_mib:?} MiB");
    eprintln!(
        "  skipped {excluded_rfqs} Kalshi SBE communications frames (not used for quote lag)"
    );
    for ((origin, channel), n) in &refused {
        eprintln!("  refused by the codec: {n} on {origin}:{channel}");
    }
    let mut channels: Vec<_> = fold.count().channels.iter().collect();
    channels.sort_by_key(|entry| std::cmp::Reverse(entry.1.bytes));
    for ((origin, channel), stats) in channels {
        eprintln!(
            "  {origin}:{channel}: {} frames in, {} out, {} bytes, {} events, {} refused",
            stats.frames_in, stats.frames_out, stats.bytes, stats.events, stats.errors
        );
    }
    for ((origin, channel), (frames, bytes)) in &skipped {
        eprintln!("  skipped (not in --only): {origin}:{channel}: {frames} frames, {bytes} bytes");
    }
    if let Some((rss, wall_ns)) = stopped_for_memory {
        return Err(format!(
            "stopped at {rss} MiB resident, over --max-rss-mb, after the record received at \
             wall_ns {wall_ns}; rows through it are written"
        ));
    }
    window.finish()?;
    if !refused.is_empty() {
        return Err(format!(
            "quote replay refused frames by channel: {refused:?}"
        ));
    }
    drop(out);
    std::fs::rename(&temporary_path, out_path).map_err(io)
}

fn run() -> Result<(), String> {
    let mut args = env::args().skip(1);
    let cmd = args.next().ok_or_else(|| USAGE.to_owned())?;
    match cmd.as_str() {
        "pretrain" => pretrain::run(&args.collect::<Vec<_>>()),
        "scenarios" => scenarios::run(&args.collect::<Vec<_>>()),
        "source" => source::run(&args.collect::<Vec<_>>()),
        "intervention" => executions::intervention::run(&args.collect::<Vec<_>>()),
        "basis" => basis::run(&args.collect::<Vec<_>>()),
        "paired" => paired::run(&args.collect::<Vec<_>>()),
        "observe" => observe::run(&args.collect::<Vec<_>>()),
        "roll" => observe::roll(&args.collect::<Vec<_>>()),
        "factors" => factors::run(&args.collect::<Vec<_>>()),
        "executions" => executions::run(&args.collect::<Vec<_>>()),
        "forecast" | "score" | "learn" | "initialize" | "condition" => {
            forecast::run(&cmd, &args.collect::<Vec<_>>())
        }
        "openings" | "rfq" => {
            let tape = args.next().ok_or_else(|| USAGE.to_owned())?;
            let out = args.next().ok_or_else(|| USAGE.to_owned())?;
            let seconds = args
                .next()
                .ok_or_else(|| USAGE.to_owned())?
                .parse::<u64>()
                .map_err(|e| format!("{cmd} duration: {e}"))?;
            if cmd == "rfq" {
                let flags = args.collect::<Vec<_>>();
                let selections = match flags.as_slice() {
                    [] => None,
                    [flag, file] if flag == "--selections" => Some(Path::new(file)),
                    _ => return Err(USAGE.to_owned()),
                };
                return rfq::export(Path::new(&tape), Path::new(&out), seconds, selections);
            }
            let mut only = BTreeSet::new();
            let mut start_cut = 0;
            while let Some(flag) = args.next() {
                let value = args.next().ok_or_else(|| USAGE.to_owned())?;
                match flag.as_str() {
                    "--only" => {
                        only.insert(parse_only(&value)?);
                    }
                    "--start-cut" => {
                        start_cut = value.parse().map_err(|e| format!("--start-cut: {e}"))?;
                    }
                    _ => return Err(USAGE.to_owned()),
                }
            }
            let duration = seconds
                .checked_mul(1_000_000_000)
                .filter(|&n| n > 0)
                .ok_or("openings requires a positive duration in seconds")?;
            openings::export(
                Path::new(&tape),
                Path::new(&out),
                duration,
                start_cut,
                &only,
            )
        }
        "lag" => {
            let tape = args.next().ok_or_else(|| USAGE.to_owned())?;
            let out = args.next().ok_or_else(|| USAGE.to_owned())?;
            let mut under = Vec::new();
            let mut max_rss_mib = None;
            let mut duration_ns = None;
            let mut reference_fold = false;
            let mut only = BTreeSet::new();
            while let Some(flag) = args.next() {
                match flag.as_str() {
                    "--under" => {
                        let raw = args.next().ok_or_else(|| USAGE.to_owned())?;
                        under.push(parse_under(&raw)?);
                    }
                    "--max-rss-mb" => {
                        let raw = args.next().ok_or_else(|| USAGE.to_owned())?;
                        let mib: u64 = raw
                            .parse()
                            .map_err(|e| format!("--max-rss-mb {raw:?}: {e}"))?;
                        max_rss_mib = Some(mib);
                    }
                    "--only" => {
                        let raw = args.next().ok_or_else(|| USAGE.to_owned())?;
                        only.insert(parse_only(&raw)?);
                    }
                    "--reference-fold" => reference_fold = true,
                    "--duration-s" => {
                        let raw = args.next().ok_or_else(|| USAGE.to_owned())?;
                        let ns = raw
                            .parse::<u64>()
                            .map_err(|e| format!("--duration-s: {e}"))?
                            .checked_mul(1_000_000_000)
                            .filter(|&n| n > 0)
                            .ok_or_else(|| {
                                "--duration-s must be a positive receipt duration".to_owned()
                            })?;
                        duration_ns = Some(ns);
                    }
                    other => return Err(format!("unrecognized {other:?}; {USAGE}")),
                }
            }
            if under.is_empty() {
                return Err(format!("name at least one agreement with --under; {USAGE}"));
            }
            lag(
                Path::new(&tape),
                Path::new(&out),
                under,
                max_rss_mib,
                only,
                duration_ns,
                reference_fold,
            )
        }
        other => Err(format!("unrecognized command {other:?}; {USAGE}")),
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("zstar: {err}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod receipt_tests {
    use super::*;
    use tape::record::Seq;

    fn began(seq: u64, mono: u64, run_id: u64) -> Envelope {
        Envelope {
            seq: Seq(seq),
            stamp: tape::clock::Stamp {
                wall_ns: run_id,
                monotonic_ns: mono,
            },
            record: Record::Began {
                run_id,
                monotonic_clock: "CLOCK_BOOTTIME".into(),
                binary_sha256: [0; 32],
            },
        }
    }

    #[test]
    fn receipt_continuity_requires_more_than_contiguous_tape_cuts() {
        // The two Began epochs on ashburn_20261211T191212Z. Consecutive cuts do not
        // authorize carrying a quote or a subscription sequence across a restart.
        let a = began(0, 57_161_815_188_274, 1_797_016_334_178_987_376);
        let b = began(1, 59_478_951_610_182, 1_797_018_651_311_872_127);
        let mut all = ReceiptWindow::new(None);
        assert!(all.contains(&a).expect("start"));
        assert!(all.contains(&b).is_err());
        let mut short = ReceiptWindow::new(Some(1));
        assert!(short.contains(&a).expect("start"));
        assert!(!short.contains(&b).expect("past end"));
        assert!(short.finish().is_ok());
        assert!(ReceiptWindow::new(None).contains(&b).is_err());
    }
}
