//! Build a truly data-driven raw-reply reader edition witness (`semarb/system-one/witness/v2`)
//! directly from raw venue replies and recorded publisher ticks — zero hardcoded family lists,
//! zero hardcoded venues, zero hand-picked `pack.json`.
//!
//! Layout of `INPUTS/`:
//! - `sources.json`: JSON array of provenance strings (`Vec<String>`).
//! - `series/<origin>/*.json`: raw `rest/series` JSON replies per origin.
//! - `parents/<origin>/*.json`: optional raw parent-agreement replies (`rest/events_settled` with
//!   `with_nested_markets=false`) referenced by compact `markets/` replies.
//! - `events/<origin>/*.json`: raw `rest/events_settled` JSON replies per origin.
//! - `markets/<origin>/*.json`: optional compact raw `rest/markets` JSON replies per origin.
//! - `ticks/*.bin`: `Carried` binary slices (`view::encoding::Encoded`).
//! - `ticks/*.json`: JSON arrays of `[publisher, id, ms, decimal]` or `[id, ms, decimal]`
//!   (defaulting publisher to `"cf benchmarks"`).
//!
//! Modes:
//! - `witness_pack INPUTS EDITION --export-inline-texts OUT_DIR`
//!   Folds all inputs and exports every unique `sha256(read.text) -> read.text` for
//!   `document_reader --classify`.
//! - `witness_pack INPUTS EDITION`
//!   Folds all inputs with `EDITION/manifest.json` (including verified zero-decode Axis 1
//!   `observation sampling` partition shards), discovers every group where `group.identified == true`,
//!   selects minimal separating raw event frames (preserving >=2 non-degenerate trials whenever >=2
//!   exist and every empirically settled `HalfUp`/`HalfEven` tie rule), trims carried ticks to the
//!   selected windows, self-verifies the packed bytes through `native::open_with_witness`, writes
//!   `EDITION/<sha256>`, and prints the complete census + digest.

use exact::amount::NearestRule;
use exact::num::Q;
use reading::semantic::egraph::ClaimKey;
use reading::semantic::live::SystemOne;
use reading::semantic::observed::{Carried, IdentifiedGroup, Shape};
use reading::semantic::witness::{RawFrame, Witness};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use view::Event;

const USAGE: &str = "witness_pack INPUTS EDITION [--export-inline-texts OUT_DIR | --diagnose]";
// classified(wire_fact): milliseconds in one second
const MS_PER_S: i64 = 1000;
// classified(wire_fact): nanoseconds in one second
const NS_PER_S: i128 = 1_000_000_000;
// classified(wire_fact): seconds of tick margin kept before and after each selected trial window
const WINDOW_PAD_BEFORE_S: i64 = 120;
// classified(wire_fact): seconds of tick margin kept after each selected trial window
const WINDOW_PAD_AFTER_S: i64 = 10;
// classified(wire_fact): maximum seconds gap merged inside one dense Carried slice
const MAX_GAP_S: i64 = 120;
// classified(wire_fact): fallback wall timestamp when no event carries a stamp (2026-12-17T04:00:00Z)
const DEFAULT_FOLD_NS: u64 = 1_797_480_000_000_000_000;

struct CandidateFrame {
    origin: String,
    channel: String,
    payload: Vec<u8>,
    events: Vec<Event>,
    claims: Vec<ClaimKey>,
    defined_agreements: BTreeSet<(String, String)>,
    referenced_agreements: BTreeSet<(String, String)>,
    instants_s: Vec<i64>,
    max_wall_ns: u64,
}

fn read_bytes(path: &Path) -> Result<Vec<u8>, String> {
    std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))
}

fn hex_digest(bytes: &[u8]) -> String {
    reading::safetensors::hex(&Sha256::digest(bytes).into())
}

fn sorted_files(dir: &Path, ext: &str) -> Result<Vec<PathBuf>, String> {
    if !dir.exists() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for entry in std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let path = entry.map_err(|e| e.to_string())?.path();
        if path.is_file() && path.extension().and_then(OsStr::to_str) == Some(ext) {
            out.push(path);
        }
    }
    out.sort();
    Ok(out)
}

fn origin_subdirs(dir: &Path) -> Result<Vec<(String, PathBuf)>, String> {
    if !dir.exists() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for entry in std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let path = entry.map_err(|e| e.to_string())?.path();
        if path.is_dir() {
            if let Some(name) = path.file_name().and_then(OsStr::to_str) {
                out.push((name.to_owned(), path));
            }
        }
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(out)
}

type TickTable = BTreeMap<(String, String), BTreeMap<i64, Q>>;
type TickRanges = BTreeMap<(String, String), Vec<(i64, i64)>>;

fn load_all_ticks(ticks_dir: &Path) -> Result<TickTable, String> {
    let mut by: BTreeMap<(String, String), BTreeMap<i64, Q>> = BTreeMap::new();
    for path in sorted_files(ticks_dir, "bin")? {
        let raw = read_bytes(&path)?;
        let carried: Carried =
            view::encoding::decode_all(&raw).map_err(|e| format!("{}: {e}", path.display()))?;
        for (publisher, id, first, values) in carried {
            let entry = by.entry((publisher, id)).or_default();
            for (offset, val) in values.into_iter().enumerate() {
                if let Some(v) = val {
                    let sec = first + i64::try_from(offset).map_err(|_| "offset overflow")?;
                    entry.entry(sec).or_insert(v);
                }
            }
        }
    }
    for path in sorted_files(ticks_dir, "json")? {
        let raw = read_bytes(&path)?;
        let rows: Vec<serde_json::Value> =
            serde_json::from_slice(&raw).map_err(|e| format!("{}: {e}", path.display()))?;
        for row in rows {
            let arr = row
                .as_array()
                .ok_or_else(|| format!("{}: tick row must be JSON array", path.display()))?;
            let (publisher, id, ms, val_str) = match arr.as_slice() {
                [id, ms, val] => (
                    "cf benchmarks".to_owned(),
                    id.as_str().ok_or("tick id")?.to_owned(),
                    ms.as_i64().ok_or("tick ms")?,
                    val.as_str().ok_or("tick val")?,
                ),
                [pub_s, id, ms, val] => (
                    pub_s.as_str().ok_or("tick publisher")?.to_owned(),
                    id.as_str().ok_or("tick id")?.to_owned(),
                    ms.as_i64().ok_or("tick ms")?,
                    val.as_str().ok_or("tick val")?,
                ),
                other => {
                    return Err(format!(
                        "{}: unexpected tick tuple length {}",
                        path.display(),
                        other.len()
                    ));
                }
            };
            if ms.rem_euclid(MS_PER_S) != 0 {
                return Err(format!("{}: {id} at {ms} ms is not a whole second", path.display()));
            }
            let value = exact::decimal::read(val_str.as_bytes(), exact::decimal::Exponents::None)
                .ok_or_else(|| format!("{}: invalid decimal {val_str}", path.display()))?;
            by.entry((publisher, id))
                .or_default()
                .entry(ms.div_euclid(MS_PER_S))
                .or_insert(value);
        }
    }
    Ok(by)
}

fn pack_carried(by: &TickTable, ranges: Option<&TickRanges>) -> Carried {
    let mut carried = Carried::new();
    for ((publisher, id), seconds) in by {
        let allowed = match ranges {
            Some(map) => match map.get(&(publisher.clone(), id.clone())) {
                Some(r) => Some(r.as_slice()),
                None => continue,
            },
            None => None,
        };
        let mut run_start: Option<i64> = None;
        let mut run_last: i64 = 0;
        let mut run_vals: Vec<Option<Q>> = Vec::new();
        for (&sec, val) in seconds {
            if let Some(wins) = allowed {
                if !wins.iter().any(|&(lo, hi)| sec >= lo && sec <= hi) {
                    continue;
                }
            }
            match run_start {
                None => {
                    run_start = Some(sec);
                    run_last = sec;
                    run_vals.push(Some(val.clone()));
                }
                Some(first) => {
                    let gap = sec - run_last;
                    if gap > MAX_GAP_S {
                        carried.push((
                            publisher.clone(),
                            id.clone(),
                            first,
                            std::mem::take(&mut run_vals),
                        ));
                        run_start = Some(sec);
                        run_last = sec;
                        run_vals.push(Some(val.clone()));
                    } else {
                        for _ in 1..gap {
                            run_vals.push(None);
                        }
                        run_vals.push(Some(val.clone()));
                        run_last = sec;
                    }
                }
            }
        }
        if let Some(first) = run_start {
            carried.push((publisher.clone(), id.clone(), first, run_vals));
        }
    }
    carried
}

fn int_i128(i: &exact::num::Int) -> Option<i128> {
    match i {
        exact::num::Int::Zero => Some(0),
        exact::num::Int::Of { sign, mag } => {
            let m = mag.as_mag();
            // classified(wire_fact): an i128 holds two 64-bit limbs
            if m.limb_len() > 2 {
                return None;
            }
            // classified(wire_fact): a limb is 64 bits
            let v = u128::from(m.limb_at(0)) | (u128::from(m.limb_at(1)) << 64);
            let v = match i128::try_from(v) {
                Ok(v) => v,
                Err(_) => return None,
            };
            Some(match sign {
                exact::num::Sign::Pos => v,
                exact::num::Sign::Neg => -v,
            })
        }
    }
}

fn parse_candidate(origin: &str, channel: &str, path: &Path) -> Result<CandidateFrame, String> {
    let payload = read_bytes(path)?;
    let events = codec::declared_frame(origin, channel, "", 1, &payload)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    let mut claims = Vec::new();
    let mut defined_agreements = BTreeSet::new();
    let mut referenced_agreements = BTreeSet::new();
    let mut instants_s = Vec::new();
    let mut max_wall_ns = 0u64;
    for ev in &events {
        if let Event::ListingDeclared { listing, params, .. } = ev {
            if let (Ok(reg), Ok(code)) = (
                std::str::from_utf8(listing.id().registry()),
                std::str::from_utf8(listing.id().code()),
            ) {
                claims.push(ClaimKey {
                    registry: reg.to_owned(),
                    code: code.to_owned(),
                });
            }
            for param in params {
                match &param.value {
                    exact::schema::ParamValue::Agreement { agreement } => {
                        if let (Ok(reg), Ok(code)) = (
                            std::str::from_utf8(agreement.id().registry()),
                            std::str::from_utf8(agreement.id().code()),
                        ) {
                            referenced_agreements.insert((reg.to_owned(), code.to_owned()));
                        }
                    }
                    exact::schema::ParamValue::Instant { value } => {
                        if let Some(ns) = int_i128(value.ticks_ns()) {
                            let sec = i64::try_from(ns.div_euclid(NS_PER_S))
                                .map_err(|_| "instant seconds overflow")?;
                            instants_s.push(sec);
                            if let Ok(ns_u64) = u64::try_from(ns) {
                                max_wall_ns = max_wall_ns.max(ns_u64);
                            }
                        }
                    }
                    exact::schema::ParamValue::Scalar { .. }
                    | exact::schema::ParamValue::Flag { .. }
                    | exact::schema::ParamValue::Quantity { .. }
                    | exact::schema::ParamValue::Inline { .. }
                    | exact::schema::ParamValue::Source { .. }
                    | exact::schema::ParamValue::Asset { .. }
                    | exact::schema::ParamValue::Legs { .. } => {}
                }
            }
        } else if let Event::AgreementTerms { agreement, params } = ev {
            if let (Ok(reg), Ok(code)) = (
                std::str::from_utf8(agreement.id().registry()),
                std::str::from_utf8(agreement.id().code()),
            ) {
                defined_agreements.insert((reg.to_owned(), code.to_owned()));
            }
            for param in params {
                if let exact::schema::ParamValue::Agreement { agreement: parent } = &param.value {
                    if let (Ok(reg), Ok(code)) = (
                        std::str::from_utf8(parent.id().registry()),
                        std::str::from_utf8(parent.id().code()),
                    ) {
                        referenced_agreements.insert((reg.to_owned(), code.to_owned()));
                    }
                }
            }
        }
    }
    instants_s.sort_unstable();
    instants_s.dedup();
    Ok(CandidateFrame {
        origin: origin.to_owned(),
        channel: channel.to_owned(),
        payload,
        events,
        claims,
        defined_agreements,
        referenced_agreements,
        instants_s,
        max_wall_ns,
    })
}

fn collect_aux_closure(
    listing_indices: &[usize],
    listing_frames: &[CandidateFrame],
    aux_frames: &[CandidateFrame],
    aux_by_agreement: &BTreeMap<(String, String), Vec<usize>>,
) -> BTreeSet<usize> {
    let mut selected = BTreeSet::new();
    let mut queue: Vec<(String, String)> = Vec::new();
    let mut visited: BTreeSet<(String, String)> = BTreeSet::new();
    for &li in listing_indices {
        for ag in &listing_frames[li].referenced_agreements {
            if visited.insert(ag.clone()) {
                queue.push(ag.clone());
            }
        }
    }
    while let Some(ag) = queue.pop() {
        let Some(indices) = aux_by_agreement.get(&ag) else {
            continue;
        };
        for &ai in indices {
            if selected.insert(ai) {
                for parent in &aux_frames[ai].referenced_agreements {
                    if visited.insert(parent.clone()) {
                        queue.push(parent.clone());
                    }
                }
            }
        }
    }
    selected
}

/// Open a scratch `SystemOne` pre-loaded with `edition/manifest.json`'s verified inline partition
/// shards (skipping any previously pinned witness so we fold only our candidate inputs).
fn open_with_partitions_only(edition: &Path) -> Result<SystemOne, String> {
    let manifest_path = edition.join("manifest.json");
    if !manifest_path.exists() {
        return SystemOne::new("witness-pack");
    }
    let mut data: serde_json::Value =
        serde_json::from_slice(&read_bytes(&manifest_path)?).map_err(|e| e.to_string())?;
    if let Some(obj) = data.as_object_mut() {
        obj.remove("witness");
    }
    let tmp = edition.join(".witness-pack-manifest.tmp.json");
    std::fs::write(&tmp, serde_json::to_vec(&data).map_err(|e| e.to_string())?)
        .map_err(|e| e.to_string())?;
    let bodies: reading::corpus::Bodies = Arc::new(|_| Err("no inline archive".into()));
    let opened = reading::semantic::native::open("witness-pack", bodies, Some(&tmp));
    if tmp.exists() {
        std::fs::remove_file(&tmp).map_err(|e| e.to_string())?;
    }
    opened
}

fn fold_subset(
    edition: &Path,
    declarations: &[Event],
    carried: &Carried,
    series_frames: &[&CandidateFrame],
    event_frames: &[&CandidateFrame],
    fold_ns: u64,
) -> Result<SystemOne, String> {
    let mut one = open_with_partitions_only(edition)?;
    one.carry(carried)?;
    let mut view = view::Folded::default();
    let mut mono = 0u64;
    if !declarations.is_empty() {
        let cut = view.cut_u64();
        let stamp = view::Stamp {
            wall_ns: fold_ns,
            monotonic_ns: mono,
        };
        mono += 1;
        for ev in declarations {
            view.apply(cut, stamp, ev);
        }
        one.apply_transition(&view, declarations)?;
    }
    let mut all_events = Vec::new();
    for frame in series_frames.iter().chain(event_frames.iter()) {
        let cut = view.cut_u64();
        let stamp = view::Stamp {
            wall_ns: fold_ns,
            monotonic_ns: mono,
        };
        mono += 1;
        for ev in &frame.events {
            view.apply(cut, stamp, ev);
        }
        all_events.extend(frame.events.iter().cloned());
    }
    if !all_events.is_empty() {
        one.apply_transition(&view, &all_events)?;
    }
    Ok(one)
}

fn matches_target(actual: &IdentifiedGroup, target: &IdentifiedGroup) -> bool {
    actual.group == target.group
        && actual.series == target.series
        && actual.shape == target.shape
        && actual.rounding == target.rounding
        && actual.trials >= target.trials.min(2)
}

fn pack_all_series_windows(
    by: &BTreeMap<(String, String), BTreeMap<i64, Q>>,
    windows: &[(i64, i64)],
) -> Carried {
    let mut ranges = BTreeMap::new();
    for key in by.keys() {
        ranges.insert(key.clone(), windows.to_vec());
    }
    pack_carried(by, Some(&ranges))
}

fn needs_window_span(shape: &Shape, instants: &[i64]) -> Vec<(i64, i64)> {
    if instants.is_empty() {
        return Vec::new();
    }
    let pad_before = match i64::try_from(shape.seconds) {
        Ok(s) => s.max(WINDOW_PAD_BEFORE_S),
        Err(_) => WINDOW_PAD_BEFORE_S,
    };
    if shape.running.is_some() {
        let lo = instants[0] - pad_before;
        let hi = instants[instants.len() - 1] + WINDOW_PAD_AFTER_S;
        return vec![(lo, hi)];
    }
    instants
        .iter()
        .map(|&t| (t - pad_before, t + WINDOW_PAD_AFTER_S))
        .collect()
}

fn main() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let inputs = PathBuf::from(args.next().ok_or(USAGE)?);
    let edition = PathBuf::from(args.next().ok_or(USAGE)?);
    let (export_dir, diagnose_only) = match args.next() {
        Some(flag) if flag == "--export-inline-texts" => {
            (Some(PathBuf::from(args.next().ok_or(USAGE)?)), false)
        }
        Some(flag) if flag == "--diagnose" => (None, true),
        Some(_) => return Err(USAGE.into()),
        None => (None, false),
    };

    // 1. Discover every origin present under series/, parents/, events/, and markets/.
    let mut origins = BTreeSet::new();
    let mut aux_frames = Vec::new();
    for (origin, dir) in origin_subdirs(&inputs.join("series"))? {
        origins.insert(origin.clone());
        for path in sorted_files(&dir, "json")? {
            aux_frames.push(parse_candidate(&origin, "rest/series", &path)?);
        }
    }
    for (origin, dir) in origin_subdirs(&inputs.join("parents"))? {
        origins.insert(origin.clone());
        for path in sorted_files(&dir, "json")? {
            aux_frames.push(parse_candidate(&origin, "rest/events_settled", &path)?);
        }
    }
    let mut event_frames = Vec::new();
    for (origin, dir) in origin_subdirs(&inputs.join("events"))? {
        origins.insert(origin.clone());
        for path in sorted_files(&dir, "json")? {
            event_frames.push(parse_candidate(&origin, "rest/events_settled", &path)?);
        }
    }
    for (origin, dir) in origin_subdirs(&inputs.join("markets"))? {
        origins.insert(origin.clone());
        for path in sorted_files(&dir, "json")? {
            event_frames.push(parse_candidate(&origin, "rest/markets", &path)?);
        }
    }
    if event_frames.is_empty() {
        return Err(format!(
            "no raw listing replies found under {}/events or {}/markets",
            inputs.display(),
            inputs.display()
        ));
    }

    // 2. Load venue declarations for every discovered origin.
    let sources_dir = codec::terms::locate_sources_dir().ok_or("no rows/sources")?;
    let bundle = codec::provenance::load_scoped_bundle(&sources_dir, |o| origins.contains(o))
        .map_err(|e| e.to_string())?;
    let mut declarations = Vec::new();
    for (i, frame) in bundle.frames.iter().enumerate() {
        let seq = u64::try_from(i).map_err(|_| "decl overflow")? + 1;
        declarations.extend(
            codec::declared_frame(&frame.origin, &frame.channel, "", seq, &frame.payload)
                .map_err(|e| e.to_string())?,
        );
    }

    // 3. Export-only mode needs no ticks or observation search; fold declarations + raw replies only.
    let fold_ns = match event_frames.iter().map(|f| f.max_wall_ns).max() {
        Some(ns) if ns > 0 => ns,
        Some(_) | None => DEFAULT_FOLD_NS,
    };
    let all_s: Vec<&CandidateFrame> = aux_frames.iter().collect();
    let all_e: Vec<&CandidateFrame> = event_frames.iter().collect();
    if let Some(dir) = export_dir {
        let empty = Carried::new();
        let full = fold_subset(&edition, &declarations, &empty, &all_s, &all_e, fold_ns)?;
        std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        // Export every distinct verbatim inline rule text across all candidate listing frames.
        let texts = full.inline_texts_by_claim();
        let mut exported = BTreeMap::new();
        for frame in &event_frames {
            for claim in &frame.claims {
                if let Some((digest, body)) = texts.get(claim) {
                    exported.entry(*digest).or_insert_with(|| body.clone());
                }
            }
        }
        for (digest, body) in &exported {
            let name = reading::safetensors::hex(digest);
            std::fs::write(dir.join(format!("{name}.txt")), body.as_bytes())
                .map_err(|e| e.to_string())?;
        }
        println!(
            "exported {} unique inline rule texts (from {} listing frames) to {}",
            exported.len(),
            event_frames.len(),
            dir.display()
        );
        return Ok(());
    }

    // 4. Load all recorded publisher ticks and run full fold across all raw inputs.
    let all_ticks = load_all_ticks(&inputs.join("ticks"))?;
    let full_carried = pack_carried(&all_ticks, None);
    let full = fold_subset(&edition, &declarations, &full_carried, &all_s, &all_e, fold_ns)?;

    if diagnose_only {
        let diag = full.diagnose_observation_groups();
        let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
        for (_, status, _, _, _) in &diag {
            *counts.entry(status).or_default() += 1;
        }
        println!("DIAGNOSIS SUMMARY (total groups={}): {counts:?}", diag.len());
        for (key, status, det, unheld, survs) in &diag {
            let clean_key = key.replace('\0', " | ");
            println!("  [{status}] det={det} unheld={unheld} survs={} | {clean_key}", survs.len());
            for s in survs {
                println!("      -> {s}");
            }
        }
        return Ok(());
    }

    // 5. Map each uniquely identified group to the event frames belonging to it.
    let mut target_by_group: BTreeMap<String, IdentifiedGroup> = BTreeMap::new();
    for group in full.identified_fixings() {
        target_by_group.insert(group.group.clone(), group);
    }
    let mut frames_by_group: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (idx, frame) in event_frames.iter().enumerate() {
        let mut seen = BTreeSet::new();
        for claim in &frame.claims {
            if let Some(id) = full.claim_identified(claim) {
                if seen.insert(id.group.clone()) {
                    frames_by_group.entry(id.group).or_default().push(idx);
                }
            }
        }
    }

    // 6. Data-driven minimal separating frame selection per identified group:
    //    - Keeps >=2 distinct frames whenever >=2 exist in inputs,
    //    - Ensures `group.identified == true` with exact `(Series, Shape, FixingRounding)` match
    //      (preserving every empirically settled `HalfUp`/`HalfEven` tie rule!).
    let mut aux_by_agreement: BTreeMap<(String, String), Vec<usize>> = BTreeMap::new();
    for (idx, af) in aux_frames.iter().enumerate() {
        for ag in &af.defined_agreements {
            aux_by_agreement.entry(ag.clone()).or_default().push(idx);
        }
    }
    let mut selected_events: BTreeSet<usize> = BTreeSet::new();
    let mut selected_aux: BTreeSet<usize> = BTreeSet::new();
    let mut selected_series_by_pub: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut windows_by_pub: BTreeMap<String, Vec<(i64, i64)>> = BTreeMap::new();

    for (group_name, target) in &target_by_group {
        let Some(raw_indices) = frames_by_group.get(group_name) else {
            continue;
        };
        // Prefer smaller frames first so compact `markets/` replies beat huge nested ladders.
        let mut indices = raw_indices.clone();
        indices.sort_by_key(|&i| (event_frames[i].payload.len(), i));

        let pub_str = String::from_utf8_lossy(&target.series.publisher).into_owned();
        let want_min = if indices.len() >= 2 { 2 } else { 1 };
        enum Probe {
            Matched,
            Ambiguous(usize),
            RefutedOrMissing,
        }
        let probe_subset = |sub: &[usize]| -> Result<Probe, String> {
            let aux_ids = collect_aux_closure(sub, &event_frames, &aux_frames, &aux_by_agreement);
            let s_refs: Vec<&CandidateFrame> = aux_ids.iter().map(|&i| &aux_frames[i]).collect();
            let e_refs: Vec<&CandidateFrame> = sub.iter().map(|&i| &event_frames[i]).collect();
            let wins: Vec<(i64, i64)> = e_refs
                .iter()
                .flat_map(|f| needs_window_span(&target.shape, &f.instants_s))
                .collect();
            let probe_ticks = pack_all_series_windows(&all_ticks, &wins);
            let probe =
                fold_subset(&edition, &declarations, &probe_ticks, &s_refs, &e_refs, fold_ns)?;
            if probe
                .identified_fixings()
                .iter()
                .any(|g| matches_target(g, target))
            {
                return Ok(Probe::Matched);
            }
            for (name, _, _, _, survs) in probe.diagnose_observation_groups() {
                if name == *group_name {
                    return Ok(if survs.is_empty() {
                        Probe::RefutedOrMissing
                    } else {
                        Probe::Ambiguous(survs.len())
                    });
                }
            }
            Ok(Probe::RefutedOrMissing)
        };

        // Greedily pick minimal subset of `indices` achieving exact `target` with >= want_min frames.
        let mut chosen: Vec<usize> = Vec::new();
        if indices.len() <= want_min {
            chosen.extend_from_slice(&indices);
        } else {
            // 1. Try all pairs (capped at first 14 smallest frames to keep pair search bounded).
            let pair_cap = indices.len().min(14);
            let mut best_pair: Option<(usize, [usize; 2])> = None;
            'pair_search: for a in 0..pair_cap {
                for b in (a + 1)..pair_cap {
                    let pair = [indices[a], indices[b]];
                    match probe_subset(&pair)? {
                        Probe::Matched => {
                            chosen.extend_from_slice(&pair);
                            break 'pair_search;
                        }
                        Probe::Ambiguous(rem) => {
                            let better = match best_pair {
                                Some((best_rem, _)) => rem < best_rem,
                                None => true,
                            };
                            if better {
                                best_pair = Some((rem, pair));
                            }
                        }
                        Probe::RefutedOrMissing => {}
                    }
                }
            }
            // 2. If no pair alone suffices, greedily add frames from `indices` until exact target holds.
            if chosen.is_empty() {
                let mut cur: Vec<usize> = match best_pair {
                    Some((_, pair)) => pair.to_vec(),
                    None => vec![indices[0], indices[1]],
                };
                while cur.len() < indices.len() {
                    let mut best_next: Option<(usize, usize)> = None;
                    let mut solved = false;
                    for &cand in &indices {
                        if cur.contains(&cand) {
                            continue;
                        }
                        cur.push(cand);
                        let res = probe_subset(&cur)?;
                        cur.pop();
                        match res {
                            Probe::Matched => {
                                cur.push(cand);
                                solved = true;
                                break;
                            }
                            Probe::Ambiguous(r) => {
                                let better = match best_next {
                                    Some((br, _)) => r < br,
                                    None => true,
                                };
                                if better {
                                    best_next = Some((r, cand));
                                }
                            }
                            Probe::RefutedOrMissing => {}
                        }
                    }
                    if solved {
                        chosen = cur;
                        break;
                    }
                    match best_next {
                        Some((_, next_idx)) => cur.push(next_idx),
                        None => break,
                    }
                }
            }
            if chosen.is_empty() {
                chosen.extend_from_slice(&indices);
            }
        }

        let aux_ids = collect_aux_closure(&chosen, &event_frames, &aux_frames, &aux_by_agreement);
        for ai in aux_ids {
            selected_aux.insert(ai);
        }
        selected_series_by_pub
            .entry(pub_str.clone())
            .or_default()
            .insert(target.series.id.clone());
        for ei in chosen {
            selected_events.insert(ei);
            let spans = needs_window_span(&target.shape, &event_frames[ei].instants_s);
            windows_by_pub.entry(pub_str.clone()).or_default().extend(spans);
        }
    }
    let mut tick_ranges: BTreeMap<(String, String), Vec<(i64, i64)>> = BTreeMap::new();
    for (pub_str, series_ids) in &selected_series_by_pub {
        if let Some(spans) = windows_by_pub.get(pub_str) {
            for sid in series_ids {
                tick_ranges.insert((pub_str.clone(), sid.clone()), spans.clone());
            }
        }
    }

    // 7. Build raw-reply v2 Witness (series/parent frames first, then selected listing frames).
    let mut raw_frames = Vec::with_capacity(selected_aux.len() + selected_events.len());
    for &ai in &selected_aux {
        let f = &aux_frames[ai];
        let mono = u64::try_from(raw_frames.len()).map_err(|_| "frame overflow")?;
        raw_frames.push(RawFrame {
            origin: f.origin.clone(),
            channel: f.channel.clone(),
            stamp: view::Stamp {
                wall_ns: fold_ns,
                monotonic_ns: mono,
            },
            payload: f.payload.clone(),
        });
    }
    for &ei in &selected_events {
        let f = &event_frames[ei];
        let mono = u64::try_from(raw_frames.len()).map_err(|_| "frame overflow")?;
        raw_frames.push(RawFrame {
            origin: f.origin.clone(),
            channel: f.channel.clone(),
            stamp: view::Stamp {
                wall_ns: fold_ns,
                monotonic_ns: mono,
            },
            payload: f.payload.clone(),
        });
    }

    let sources: Vec<String> = {
        let p = inputs.join("sources.json");
        if p.exists() {
            serde_json::from_slice(&read_bytes(&p)?).map_err(|e| e.to_string())?
        } else {
            vec![format!(
                "data-driven raw venue replies ({} agreement/series, {} listing frames) + recorded publisher ticks",
                selected_aux.len(),
                selected_events.len()
            )]
        }
    };
    let carried = pack_carried(&all_ticks, Some(&tick_ranges));
    let witness = Witness {
        sources,
        frames: raw_frames,
        carried,
    };
    let bytes = witness.bytes();
    let decoded = Witness::read(&bytes)?;

    // 8. End-to-end self-verification through SystemOne::witness_with using the edition's partitions.
    let verify_t0 = std::time::Instant::now();
    let mut verify = open_with_partitions_only(&edition)?;
    verify.witness_with(
        &decoded,
        &declarations,
        &mut |origin, channel, seq, payload| {
            codec::declared_frame(origin, channel, "", seq, payload).map_err(|e| e.to_string())
        },
    )?;
    let verify_elapsed = verify_t0.elapsed();
    let verified_groups = verify.identified_fixings();
    let mut verified_by_name: BTreeMap<String, IdentifiedGroup> = BTreeMap::new();
    for g in &verified_groups {
        verified_by_name.insert(g.group.clone(), g.clone());
    }
    for (name, target) in &target_by_group {
        match verified_by_name.get(name) {
            Some(actual) if matches_target(actual, target) => {}
            other => {
                let diag: Vec<_> = verify
                    .diagnose_observation_groups()
                    .into_iter()
                    .filter(|(k, ..)| k == name)
                    .collect();
                return Err(format!(
                    "self-verification mismatch for {name}: expected {target:?}, got {other:?}, diag={diag:?}"
                ));
            }
        }
    }

    let name = hex_digest(&bytes);
    let out = edition.join(&name);
    std::fs::write(&out, &bytes).map_err(|e| format!("{}: {e}", out.display()))?;

    let mut by_pub: BTreeMap<String, usize> = BTreeMap::new();
    let mut half_up = 0usize;
    let mut ge2_trials = 0usize;
    for g in &verified_groups {
        let p = String::from_utf8_lossy(&g.series.publisher).into_owned();
        *by_pub.entry(p).or_default() += 1;
        if g.rounding.is_some_and(|r| r.mode == NearestRule::HalfUp) {
            half_up += 1;
        }
        if g.trials >= 2 {
            ge2_trials += 1;
        }
    }
    let tick_values: usize = witness
        .carried
        .iter()
        .map(|(_, _, _, v)| v.iter().filter(|x| x.is_some()).count())
        .sum();
    println!(
        "witness {name} ({} bytes): {} frames ({} aux, {} listings), {} ticks across {} slices",
        bytes.len(),
        witness.frames.len(),
        selected_aux.len(),
        selected_events.len(),
        tick_values,
        witness.carried.len()
    );
    println!(
        "verified identified groups: {} total ({by_pub:?}), >=2 trials: {ge2_trials}, HalfUp tie-settled: {half_up} (cold open_with_witness took {:.2}s)",
        verified_groups.len(),
        verify_elapsed.as_secs_f64()
    );
    for g in &verified_groups {
        let p = String::from_utf8_lossy(&g.series.publisher);
        println!(
            "  OK [{p}] {} -> {}s {:?} trim={} rounding={:?} trials={} | {}",
            g.series.id, g.shape.seconds, g.shape.closure, g.shape.trim, g.rounding, g.trials, g.group
        );
    }
    Ok(())
}
