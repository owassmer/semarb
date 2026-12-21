//! Single-process ONE-`View` SemArb runtime (`semarb live` and `semarb replay`).
//!
//! Pure top-level wiring over ONE canonical [`view::Folded`]:
//! - `capture::run_with_one_view` owns venue feeds, `TapeWriter`, ONE `intake::Fold`,
//!   `GuardBook`, `BranchReactor`, `ContingentBook`, and `capture::orders`.
//! - `reading::semantic::direct::DirectSystemOne` runs in-process on that same `View`
//!   (`withheld == 0` by construction) and pushes in-memory `SemGen` digests into `GuardBook`.
//! - `desk::engine::Engine` observes every step on `"one-view"` and prepares `Send`
//!   [`desk::engine::PreparedCut`] snapshots that solve OFF `"one-view"` on a dedicated worker
//!   thread + persistent `proposer::parallel` rayon pool (`ACCEPTANCE.md` B3: zero head-of-line
//!   blocking of guard cancels or order admission).
//! - Zero solvency, capital, payoff, or pricing logic lives in this crate.

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use capture::applier::{is_permanent_record, step_chain, OneViewContext, StepConsumer};
use capture::grants::ArmedBranch;
use capture::pinning::Plan;
use capture::{run_with_one_view, CaptureConfig, StopSignal, TwsConfig};
use desk::engine::{DecisionOutput, Engine, PreparedCut};
use desk::outcome::forecast::calibration::Design;
use desk::outcome::forecast::direct::{
    AsyncDirectZStar, DirectZStar, DirectZStarConfig, JointCandidate, JointLegCandidate,
    PUBLICATIONS_FILE,
};
use desk::outcome::forecast::reader::parse_designs;
use intake::guards::GuardBook;
use intake::{Fold, FoldOutcome};
use reading::semantic::direct::{DirectSystemOne, SemanticSnapshot};
use reading::semantic::egraph::JointFactor;
use reading::semantic::live::SystemOne;
use reading::semantic::native::live_reader::{AsyncLiveReader, LiveNativeReader};
use serde_json::json;
use tape::blob::BlobStore;
use tape::record::Envelope;
use tape::store::TapeReader;
use wire::credentials::Credentials;
use wire::tls::TrustStore;

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

const USAGE: &str = "usage:\n  \
  semarb live DIRECTORY [--public ORIGIN]... [--key ORIGIN=ID_VAR:KEY_VAR]... \
[--host ORIGIN=HOST]... [--server CHANNEL=HOST]... [--tws VERSIONS,MINIMUM,CLIENT_ID] \
[--tws-demand PATH] [--tws-exclude-publisher NAME] [--stop-file PATH] [--floor BYTES] \
[--blob-dir PATH] [--word PATH] [--thread-cpus ROLE=CPUS;...] [--search-budget-ms MS] \
[--system-one DIR] [--reader-dir PATH] [--zstar-checkpoint PATH --zstar-reader-dir PATH [--zstar-device DEV] \
[--zstar-readings-dir PATH] [--zstar-design PATH]...] [--evict-ended|--keep-ended]\n  \
  semarb replay DIRECTORY [--until CUT] [--decide-every N] [--search-budget-ms MS] \
[--system-one DIR] [--reader-dir PATH] [--zstar-checkpoint PATH --zstar-reader-dir PATH [--zstar-device DEV] \
[--zstar-readings-dir PATH] [--zstar-design PATH]...] [--evict-ended|--keep-ended]";

#[derive(Clone)]
struct ZStarArgs {
    checkpoint: PathBuf,
    reader_dir: PathBuf,
    device: String,
    readings_dir: Option<PathBuf>,
    design_paths: Vec<PathBuf>,
}

#[derive(Default)]
struct ZStarArgsBuilder {
    checkpoint: Option<PathBuf>,
    reader_dir: Option<PathBuf>,
    device: Option<String>,
    readings_dir: Option<PathBuf>,
    design_paths: Vec<PathBuf>,
}

impl ZStarArgsBuilder {
    fn build(self) -> Result<Option<ZStarArgs>, String> {
        let any_extra =
            self.device.is_some() || self.readings_dir.is_some() || !self.design_paths.is_empty();
        match (self.checkpoint, self.reader_dir) {
            (Some(checkpoint), Some(reader_dir)) => Ok(Some(ZStarArgs {
                checkpoint,
                reader_dir,
                device: match self.device {
                    Some(dev) => dev,
                    None => "flex".to_owned(),
                },
                readings_dir: self.readings_dir,
                design_paths: self.design_paths,
            })),
            (None, None) if !any_extra => Ok(None),
            _ => Err(
                "--zstar-checkpoint and --zstar-reader-dir must both be supplied to enable DirectZStar"
                    .to_owned(),
            ),
        }
    }
}

fn load_zstar_designs(paths: &[PathBuf]) -> Result<Vec<Design>, String> {
    let mut designs = Vec::new();
    for path in paths {
        let bytes = fs::read(path).map_err(|err| format!("{}: {err}", path.display()))?;
        let parsed = parse_designs(&bytes)
            .map_err(|err| format!("parse zstar design {}: {err}", path.display()))?;
        designs.extend(parsed);
    }
    Ok(designs)
}

/// Stage any missing assay evidence blobs referenced by `designs` from sibling files beside
/// each `--zstar-design` file using exact SHA-256 content addressing. If an evidence digest is
/// already verified in `blobs` nothing is written; if no sibling file matches the exact SHA-256,
/// downstream `Ledger::authorize_designs` fails closed.
fn seed_zstar_design_evidence(
    blobs: &BlobStore,
    designs: &[Design],
    design_paths: &[PathBuf],
) -> Result<(), String> {
    let mut missing: std::collections::BTreeSet<[u8; 32]> = std::collections::BTreeSet::new();
    for design in designs {
        let digest = design.evidence_sha256;
        if blobs.get_verified(&digest).is_err() {
            missing.insert(digest);
        }
    }
    if missing.is_empty() {
        return Ok(());
    }
    let mut dirs: std::collections::BTreeSet<PathBuf> = std::collections::BTreeSet::new();
    for path in design_paths {
        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                dirs.insert(parent.to_path_buf());
            }
        }
    }
    for dir in dirs {
        let Ok(entries) = fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries {
            let Ok(entry) = entry else {
                continue;
            };
            let Ok(ft) = entry.file_type() else {
                continue;
            };
            if !ft.is_file() {
                continue;
            }
            let path = entry.path();
            if path.extension().and_then(|e| e.to_str()) != Some("json") {
                continue;
            }
            let Ok((digest, _)) = tape::sha256::hash_file(&path) else {
                continue;
            };
            if missing.remove(&digest) {
                let bytes = fs::read(&path).map_err(|err| format!("{}: {err}", path.display()))?;
                let stored = blobs
                    .put(&bytes)
                    .map_err(|err| format!("stage design evidence {}: {err}", path.display()))?;
                if stored != digest {
                    return Err(format!(
                        "design evidence {} changed during staging",
                        path.display()
                    ));
                }
                if missing.is_empty() {
                    return Ok(());
                }
            }
        }
    }
    Ok(())
}

fn build_zstar_config(
    tape_dir: &Path,
    tape_id: [u8; 32],
    blobs: &BlobStore,
    args: &ZStarArgs,
) -> Result<DirectZStarConfig, String> {
    let designs = load_zstar_designs(&args.design_paths)?;
    seed_zstar_design_evidence(blobs, &designs, &args.design_paths)?;
    let mut cfg = DirectZStarConfig::default_live(
        tape_id,
        args.reader_dir.clone(),
        args.checkpoint.clone(),
    );
    cfg.device = args.device.clone();
    cfg.readings_dir = args.readings_dir.clone();
    cfg.designs = designs;
    cfg.journal_path = Some(tape_dir.join(PUBLICATIONS_FILE));
    Ok(cfg)
}

fn open_direct_zstar(
    tape_dir: &Path,
    tape_id: [u8; 32],
    blobs: BlobStore,
    args: &ZStarArgs,
) -> Result<DirectZStar, String> {
    let cfg = build_zstar_config(tape_dir, tape_id, &blobs, args)?;
    DirectZStar::open(cfg, blobs)
}

fn spawn_async_zstar(
    tape_dir: &Path,
    tape_id: [u8; 32],
    blobs: BlobStore,
    args: &ZStarArgs,
) -> Result<AsyncDirectZStar, String> {
    let cfg = build_zstar_config(tape_dir, tape_id, &blobs, args)?;
    AsyncDirectZStar::spawn(cfg, blobs)
}

fn envelope_tape_id(tape_dir: &Path, env: &Envelope) -> Result<[u8; 32], String> {
    if env.seq.0 == 0 {
        let bytes = tape::record::encode_envelope(env).map_err(|err| err.to_string())?;
        Ok(tape::blob::sha256_bytes(&bytes))
    } else {
        desk::source_epoch(tape_dir)
    }
}

// classified(measured_machine): 1 GiB minimum free disk floor before stopping capture cleanly
const DEFAULT_FLOOR: u64 = 1_000_000_000;
// classified(measured_machine): 100 ms solver wakeup poll while checking stop signal
const SOLVER_WAIT_MS: u64 = 100;
// classified(wire_fact): KiB per MiB binary conversion divisor
const KIB_PER_MIB: f64 = 1024.0;
// classified(measured_machine): default replay cadence deciding only at final cut when unset
const DEFAULT_DECIDE_EVERY: u64 = 0;
// classified(measured_machine): cap per-step coupled live candidates handed to DirectZStar::request_live_candidates
const MAX_COUPLED_CANDIDATES_PER_STEP: usize = 16;
// classified(measured_machine): periodic live status telemetry interval on stderr (seconds)
const LIVE_STATUS_INTERVAL_SECS: u64 = 15;
// classified(measured_machine): maximum wait before preparing a fresh cut for an idle solver during sustained WS bursts (ms)
const LIVE_BURST_PREPARE_MS: u64 = 500;

#[derive(Clone, Copy)]
struct LiveBookLeg<'a> {
    origin: &'a str,
    cell: &'a view::market::Cell,
    has_bid: bool,
    has_ask: bool,
}

/// Collect prioritized live single- and 2-leg cross-venue/coupled `JointCandidate`s from
/// System One's lowered `factors` and `credal_factors` for claims with active executable books
/// touched on this transition (or newly lowered when `sem_changed` is true).
fn live_coupled_candidates(
    folded: &view::Folded,
    sem_snap: &SemanticSnapshot,
    events: &[view::Event],
    sem_changed: bool,
) -> Vec<JointCandidate> {
    let mut touched_books: std::collections::HashSet<(&[u8], &[u8])> =
        std::collections::HashSet::new();
    for ev in events {
        if let view::Event::BookSnapshot { listing, .. }
        | view::Event::BookUpdates { listing, .. } = ev
        {
            let id = listing.id();
            touched_books.insert((id.registry(), id.code()));
        }
    }
    if touched_books.is_empty() && !sem_changed {
        return Vec::new();
    }
    if sem_snap.lowered.factors.is_empty() && sem_snap.lowered.credal_factors.is_empty() {
        return Vec::new();
    }

    // Filter factors against `touched_books` FIRST before touching `folded.market` so quiet book
    // ticks on uncoupled listings cost O(1) with zero HashMap allocations or 19k-cell scans.
    let mut cross_factors: Vec<&JointFactor> = Vec::new();
    let mut same_factors: Vec<&JointFactor> = Vec::new();
    let mut needed_claims: std::collections::HashSet<(&[u8], &[u8])> =
        std::collections::HashSet::new();
    for factor in sem_snap
        .lowered
        .factors
        .iter()
        .chain(&sem_snap.lowered.credal_factors)
    {
        // classified(wire_fact): coupled factor requires at least two claims
        if factor.claims.len() < 2 {
            continue;
        }
        if !sem_changed
            && !factor
                .claims
                .iter()
                .any(|c| touched_books.contains(&(c.registry.as_bytes(), c.code.as_bytes())))
        {
            continue;
        }
        for c in &factor.claims {
            needed_claims.insert((c.registry.as_bytes(), c.code.as_bytes()));
        }
        let is_cross = factor
            .claims
            .first()
            .is_some_and(|first| factor.claims.iter().any(|c| c.registry != first.registry));
        if is_cross {
            cross_factors.push(factor);
        } else {
            same_factors.push(factor);
        }
    }
    if needed_claims.is_empty() {
        return Vec::new();
    }

    // Populate live books strictly for the small set of claims belonging to matched factors.
    let mut live_books: std::collections::HashMap<(&[u8], &[u8]), LiveBookLeg<'_>> =
        std::collections::HashMap::with_capacity(needed_claims.len());
    for cell in folded.market.cells() {
        let id = cell.listing.id();
        if !needed_claims.contains(&(id.registry(), id.code())) {
            continue;
        }
        let Some(book) = cell.book.as_ref() else {
            continue;
        };
        let has_bid = !book.bids.is_empty();
        let has_ask = !book.asks.is_empty();
        if !has_bid && !has_ask {
            continue;
        }
        live_books.insert(
            (id.registry(), id.code()),
            LiveBookLeg {
                origin: cell.origin.as_str(),
                cell,
                has_bid,
                has_ask,
            },
        );
        if live_books.len() == needed_claims.len() {
            break;
        }
    }
    if live_books.is_empty() {
        return Vec::new();
    }

    let buy = view::OrderIntent::BuyLong.yes_side();
    let sell = view::OrderIntent::SellLong.yes_side();
    let mut out = Vec::new();
    for factor in cross_factors.into_iter().chain(same_factors) {
        if out.len() >= MAX_COUPLED_CANDIDATES_PER_STEP {
            break;
        }
        let mut live_legs: Vec<LiveBookLeg<'_>> = Vec::new();
        for claim in &factor.claims {
            if let Some(&entry) = live_books.get(&(claim.registry.as_bytes(), claim.code.as_bytes()))
            {
                live_legs.push(entry);
            }
        }
        // classified(wire_fact): coupled live pair requires at least two live books
        if live_legs.len() < 2 {
            continue;
        }
        // Emit explicit directional 2-leg pairs across the first two live legs (prioritizing
        // cross-origin pairs when present) so Buy/Sell arbitrage directions are priced without bias.
        let mut pair_idx = (0usize, 1usize);
        for (i, a) in live_legs.iter().enumerate() {
            if let Some(j) = live_legs
                .iter()
                .enumerate()
                .skip(i + 1)
                .find_map(|(j, b)| (b.origin != a.origin).then_some(j))
            {
                pair_idx = (i, j);
                break;
            }
        }
        let a = live_legs[pair_idx.0];
        let b = live_legs[pair_idx.1];
        let leg = |entry: LiveBookLeg<'_>, side| JointLegCandidate {
            origin: entry.origin.to_owned(),
            listing: entry.cell.listing.clone(),
            side,
            immediate: None,
            post_only: None,
        };
        if a.has_ask && b.has_bid && out.len() < MAX_COUPLED_CANDIDATES_PER_STEP {
            out.push(JointCandidate {
                legs: vec![leg(a, buy), leg(b, sell)],
                horizon_ns: None,
            });
        }
        if a.has_bid && b.has_ask && out.len() < MAX_COUPLED_CANDIDATES_PER_STEP {
            out.push(JointCandidate {
                legs: vec![leg(a, sell), leg(b, buy)],
                horizon_ns: None,
            });
        }
        if a.has_ask && b.has_ask && out.len() < MAX_COUPLED_CANDIDATES_PER_STEP {
            out.push(JointCandidate {
                legs: vec![leg(a, buy), leg(b, buy)],
                horizon_ns: None,
            });
        }
    }
    out
}

/// Locate checked-in `deploy/system-one` beside `rows/sources` (or under cwd) when present.
fn locate_default_system_one_dir() -> Option<PathBuf> {
    if let Some(sources) = codec::terms::locate_sources_dir() {
        if let Some(repo_root) = sources.parent().and_then(Path::parent) {
            let candidate = repo_root.join("deploy/system-one");
            if candidate.join("manifest.json").is_file() {
                return Some(candidate);
            }
        }
    }
    let local = PathBuf::from("deploy/system-one");
    if local.join("manifest.json").is_file() {
        Some(local)
    } else {
        None
    }
}

/// Pin a System One native edition (`manifest.json` + shard/witness files) into `<tape>/system-one`
/// before receipt 0 so the tape keeps its exact immutable reader edition across restarts/upgrades.
/// Fails closed if `<tape>/system-one` already exists with a different `manifest.json` digest.
fn pin_system_one_dir(tape_dir: &Path, source_dir: &Path) -> Result<PathBuf, String> {
    let source_manifest = source_dir.join("manifest.json");
    let (source_digest, _) = tape::sha256::hash_file(&source_manifest)
        .map_err(|err| format!("{}: {err}", source_manifest.display()))?;
    let target = tape_dir.join("system-one");
    let target_manifest = target.join("manifest.json");
    match fs::symlink_metadata(&target_manifest) {
        Ok(_) => {
            let (existing_digest, _) = tape::sha256::hash_file(&target_manifest)
                .map_err(|err| format!("{}: {err}", target_manifest.display()))?;
            if existing_digest != source_digest {
                return Err(format!(
                    "tape {} is already pinned to system-one edition {}, refusing to switch to {}",
                    tape_dir.display(),
                    reading::safetensors::hex(&existing_digest),
                    reading::safetensors::hex(&source_digest),
                ));
            }
            return Ok(target);
        }
        Err(err) if err.kind() == io::ErrorKind::NotFound => {}
        Err(err) => return Err(format!("{}: {err}", target_manifest.display())),
    }
    fs::create_dir_all(&target).map_err(|err| format!("{}: {err}", target.display()))?;
    for entry in fs::read_dir(source_dir).map_err(|err| format!("{}: {err}", source_dir.display()))? {
        let entry = entry.map_err(|err| format!("{}: {err}", source_dir.display()))?;
        let file_type = entry
            .file_type()
            .map_err(|err| format!("{}: {err}", entry.path().display()))?;
        if !file_type.is_file() {
            continue;
        }
        let src_path = entry.path();
        let dst_path = target.join(entry.file_name());
        fs::copy(&src_path, &dst_path)
            .map_err(|err| format!("copy {} -> {}: {err}", src_path.display(), dst_path.display()))?;
    }
    let (copied_digest, _) = tape::sha256::hash_file(&target_manifest)
        .map_err(|err| format!("{}: {err}", target_manifest.display()))?;
    if copied_digest != source_digest {
        return Err("system-one manifest changed while pinning into tape".to_owned());
    }
    Ok(target)
}

/// Resolve the live GLiNER2.5 reader directory from explicit `--reader-dir`, shared
/// `--zstar-reader-dir`, or `SEMARB_READER_DIR` env var.
fn resolve_reader_dir(
    explicit: Option<PathBuf>,
    zstar: Option<&ZStarArgs>,
) -> Option<PathBuf> {
    if let Some(dir) = explicit {
        return Some(dir);
    }
    if let Some(args) = zstar {
        return Some(args.reader_dir.clone());
    }
    match env::var("SEMARB_READER_DIR") {
        Ok(path) if !path.trim().is_empty() => Some(PathBuf::from(path)),
        Ok(_) | Err(_) => None,
    }
}

/// Open `SystemOne` with any manifest + raw-reply witness pinned under `<tape>/system-one/manifest.json`
/// (or explicitly supplied via `--system-one <DIR>`) BEFORE receipt 0 so venue fixing anchors
/// identify immediately. Fails closed if both manifest locations exist with mismatched digests.
fn open_system_one(
    tape_dir: &Path,
    override_dir: Option<&Path>,
    blobs: BlobStore,
) -> Result<SystemOne, String> {
    let tape_root = tape_dir.join("system-one");
    let tape_manifest = match fs::symlink_metadata(&tape_root) {
        Ok(_) => {
            let path = tape_root.join("manifest.json");
            let (digest, _) = tape::sha256::hash_file(&path)
                .map_err(|err| format!("{}: {err}", path.display()))?;
            Some((path, digest))
        }
        Err(err) if err.kind() == io::ErrorKind::NotFound => None,
        Err(err) => return Err(format!("{}: {err}", tape_root.display())),
    };
    let manifest = match (tape_manifest, override_dir) {
        (Some((pinned_path, pinned_digest)), Some(dir)) => {
            let override_path = dir.join("manifest.json");
            let (override_digest, _) = tape::sha256::hash_file(&override_path)
                .map_err(|err| format!("{}: {err}", override_path.display()))?;
            if pinned_digest != override_digest {
                return Err(format!(
                    "tape system-one edition {} conflicts with --system-one {} ({})",
                    reading::safetensors::hex(&pinned_digest),
                    dir.display(),
                    reading::safetensors::hex(&override_digest),
                ));
            }
            Some((pinned_path, pinned_digest))
        }
        (Some(pinned), None) => Some(pinned),
        (None, Some(dir)) => {
            let path = dir.join("manifest.json");
            let (digest, _) = tape::sha256::hash_file(&path)
                .map_err(|err| format!("{}: {err}", path.display()))?;
            Some((path, digest))
        }
        (None, None) => None,
    };
    let version = match &manifest {
        Some((_, id)) => format!("semarb/system-one/{}", reading::safetensors::hex(id)),
        None => "semarb".to_owned(),
    };
    let declarations = intake::terms::declared_terms().map_err(|err| err.to_string())?;
    let codecs = intake::declared_codecs().map_err(|err| err.to_string())?;
    let mut decode = |origin: &str, channel: &str, seq: u64, payload: &[u8]| {
        codecs
            .decode(origin, channel, "", seq, payload)
            .map_err(|err| err.to_string())
    };
    let bodies = desk::tape_bodies(blobs);
    let one = reading::semantic::native::open_with_witness(
        &version,
        bodies,
        manifest.as_ref().map(|(p, _)| p.as_path()),
        declarations,
        &mut decode,
    )?;
    if one.document_pin() != manifest.as_ref().map(|(_, d)| *d) {
        return Err("system-one document edition changed during open".to_owned());
    }
    Ok(one)
}

/// Safe, zero-`unsafe` current process RSS in MiB (macOS `ps` / Linux `/proc/self/status`).
fn current_rss_mib() -> Option<f64> {
    #[cfg(target_os = "linux")]
    {
        let Ok(status) = fs::read_to_string("/proc/self/status") else {
            return None;
        };
        for line in status.lines() {
            if let Some((key, rest)) = line.split_once(':') {
                if key == "VmHWM" || key == "VmRSS" {
                    let Some(token) = rest.split_whitespace().next() else {
                        continue;
                    };
                    let Ok(kib) = token.parse::<u32>() else {
                        continue;
                    };
                    return Some(f64::from(kib) / KIB_PER_MIB);
                }
            }
        }
        None
    }
    #[cfg(not(target_os = "linux"))]
    {
        let pid = std::process::id().to_string();
        let output = match Command::new("ps").args(["-o", "rss=", "-p", &pid]).output() {
            Ok(out) => out,
            Err(_) => return None,
        };
        if !output.status.success() {
            return None;
        }
        let text = match std::str::from_utf8(&output.stdout) {
            Ok(s) => s,
            Err(_) => return None,
        };
        let token = text.split_whitespace().next()?;
        let Ok(kib) = token.parse::<u32>() else {
            return None;
        };
        Some(f64::from(kib) / KIB_PER_MIB)
    }
}

/// Bounded single-slot latest-cut handoff between `"one-view"` (`Engine::prepare_cut`) and the
/// background `"one-view-solve"` worker (`PreparedCut::solve` + `OneViewContext::publish_decision`).
struct SolveQueue {
    slot: Mutex<Option<([u8; 32], PreparedCut)>>,
    ready: Condvar,
    occupied: AtomicBool,
}

impl SolveQueue {
    fn new() -> Arc<Self> {
        Arc::new(Self {
            slot: Mutex::new(None),
            ready: Condvar::new(),
            occupied: AtomicBool::new(false),
        })
    }

    fn has_pending(&self) -> bool {
        self.occupied.load(Ordering::Acquire)
    }

    fn push_latest(&self, chain: [u8; 32], cut: PreparedCut) -> Option<PreparedCut> {
        let mut guard = self.slot.lock().expect("solve queue poisoned");
        let evicted = guard.replace((chain, cut)).map(|(_, prev)| prev);
        self.occupied.store(true, Ordering::Release);
        self.ready.notify_one();
        evicted
    }

    fn take_or_wait(&self, stop: &StopSignal) -> Option<([u8; 32], PreparedCut)> {
        let mut guard = self.slot.lock().expect("solve queue poisoned");
        loop {
            if let Some(item) = guard.take() {
                self.occupied.store(false, Ordering::Release);
                return Some(item);
            }
            if stop.is_stopped() {
                return None;
            }
            let (next, _) = self
                .ready
                .wait_timeout(guard, Duration::from_millis(SOLVER_WAIT_MS))
                .expect("solve queue condvar poisoned");
            guard = next;
        }
    }

    fn wake(&self) {
        self.ready.notify_all();
    }
}

struct LiveConsumer {
    tape_dir: PathBuf,
    blobs: BlobStore,
    evict_ended: bool,
    live_reader: Option<Arc<LiveNativeReader>>,
    s1: Option<DirectSystemOne>,
    last_s1_rev: u64,
    zstar_args: Option<ZStarArgs>,
    zstar: Option<AsyncDirectZStar>,
    engine: Engine,
    guards: Arc<Mutex<Option<Arc<GuardBook>>>>,
    queue: Arc<SolveQueue>,
    decisions_emitted: Arc<AtomicU64>,
    steps: u64,
    last_status_at: Instant,
    last_prepare_at: Instant,
    last_cut: u64,
    last_books: usize,
    last_zstar_bounds: usize,
}

impl LiveConsumer {
    fn emit_status(&mut self, tag: &str) {
        let s1_json = self.s1.as_mut().map(|s1| {
            let snap = s1.snapshot();
            let cv = s1.cross_venue_stats();
            let lr = s1.live_reader_stats().map(|st| {
                json!({
                    "docs_queued": st.docs_queued,
                    "docs_completed": st.docs_completed,
                    "inlines_queued": st.inlines_queued,
                    "inlines_completed": st.inlines_completed,
                    "weighs_queued": st.weighs_queued,
                    "weighs_completed": st.weighs_completed,
                    "listings_embedded": st.listings_embedded,
                    "pairs_scored": st.pairs_scored,
                    "pairs_coupled": st.pairs_coupled,
                    "errors": st.errors,
                })
            });
            let cross_count = |factors: &[JointFactor]| -> usize {
                factors
                    .iter()
                    .filter(|f| {
                        let mut regs = f.claims.iter().map(|c| c.registry.as_str());
                        let Some(first) = regs.next() else {
                            return false;
                        };
                        regs.any(|r| r != first)
                    })
                    .count()
            };
            json!({
                "claims": snap.lowered.claims.len(),
                "factors": snap.lowered.factors.len(),
                "cross_registry_factors": cross_count(&snap.lowered.factors),
                "credal_factors": snap.lowered.credal_factors.len(),
                "cross_registry_credal_factors": cross_count(&snap.lowered.credal_factors),
                "walls": snap.lowered.walls.len(),
                "credal_walls": snap.lowered.credal_walls.len(),
                "live_reader": lr,
                "cross_venue": {
                    "indexed_listings": cv.indexed_listings,
                    "links": cv.links,
                    "resolved_pairs": cv.resolved_pairs,
                    "disagreements": cv.disagreements,
                    "oracle_bands": cv.oracle_bands,
                },
            })
        });
        let zstar_json = self.zstar.as_ref().map(|z| {
            let (active_tracks, track_slots) = z.history_tracks();
            json!({
                "active_bounds": self.last_zstar_bounds,
                "active_tracks": active_tracks,
                "track_slots": track_slots,
                "report": z.report(),
            })
        });
        let status = json!({
            "tag": tag,
            "cut": self.last_cut,
            "steps": self.steps,
            "market_books": self.last_books,
            "decisions_emitted": self.decisions_emitted.load(Ordering::Relaxed),
            "zstar_active_bounds": self.last_zstar_bounds,
            "zstar": zstar_json,
            "engine_census": self.engine.census(),
            "s1": s1_json,
        });
        eprintln!("semarb: status {status}");
        self.last_status_at = Instant::now();
    }
}

impl Drop for LiveConsumer {
    fn drop(&mut self) {
        if self.steps > 0 {
            self.emit_status("shutdown");
        }
    }
}

impl StepConsumer for LiveConsumer {
    fn on_step(
        &mut self,
        env: &Envelope,
        folded: &mut view::Folded,
        outcome: &FoldOutcome,
        chain: [u8; 32],
        live: bool,
        at_head: bool,
    ) -> Result<(), String> {
        let s1 = match self.s1.as_mut() {
            Some(existing) => existing,
            None => {
                let one = open_system_one(&self.tape_dir, None, self.blobs.clone())?;
                let mut direct = DirectSystemOne::open(one, &folded.view, self.evict_ended)?;
                if let Some(reader) = &self.live_reader {
                    direct = direct.with_live_reader(AsyncLiveReader::spawn(Arc::clone(reader))?);
                }
                self.s1.insert(direct)
            }
        };
        s1.apply_step(&folded.view, outcome.cut, &outcome.events)?;
        if let Some(guards) = self.guards.lock().expect("guards handle poisoned").as_ref() {
            if let Some(delta) = s1.take_semgen_delta() {
                guards.observe_semgen_delta(delta.cut, &delta.upserts, &delta.removals);
            }
        }
        if let Some(args) = &self.zstar_args {
            if self.zstar.is_none() {
                let tape_id = envelope_tape_id(&self.tape_dir, env)?;
                self.zstar = Some(spawn_async_zstar(
                    &self.tape_dir,
                    tape_id,
                    self.blobs.clone(),
                    args,
                )?);
            }
        }
        if let Some(zstar) = self.zstar.as_mut() {
            zstar.observe_step(env, folded, outcome, chain, live)?;
        }
        self.engine.observe_step(env, folded, outcome)?;
        self.steps += 1;
        self.last_cut = outcome.cut;
        self.last_books = folded.market.book_count();
        // classified(measured_machine): check burst-prepare timer every 256 steps to avoid per-tick clock syscalls
        const BURST_PREPARE_MASK: u64 = 255;
        let should_prepare = live
            && (at_head
                || ((self.steps & BURST_PREPARE_MASK) == 0
                    && !self.queue.has_pending()
                    && self.last_prepare_at.elapsed()
                        >= Duration::from_millis(LIVE_BURST_PREPARE_MS)));
        if should_prepare {
            self.last_prepare_at = Instant::now();
            let sem_snap = s1.snapshot();
            let sem_changed = sem_snap.delta.revision != self.last_s1_rev;
            self.last_s1_rev = sem_snap.delta.revision;
            if let Some(zstar) = self.zstar.as_mut() {
                let candidates =
                    live_coupled_candidates(folded, &sem_snap, &outcome.events, sem_changed);
                if !candidates.is_empty() {
                    let _ = zstar.request_live_candidates(
                        folded,
                        &candidates,
                        &outcome.transition,
                        chain,
                    )?;
                }
            }
            let issued = view::Stamp {
                wall_ns: env.stamp.wall_ns,
                monotonic_ns: env.stamp.monotonic_ns,
            };
            let zstar_bounds = match self.zstar.as_ref() {
                Some(zstar) => zstar.active_bounds(folded, env.stamp.monotonic_ns),
                None => Vec::new(),
            };
            self.last_zstar_bounds = zstar_bounds.len();
            if let Some(prepared) =
                self.engine
                    .prepare_cut(folded, chain, &sem_snap, &zstar_bounds, issued)?
            {
                if let Some(evicted) = self.queue.push_latest(chain, prepared) {
                    self.engine.requeue_unsolved(evicted);
                }
            }
        }
        // classified(measured_machine): check wall clock every 1024 steps to keep on_step overhead sub-nanosecond
        const STATUS_CHECK_MASK: u64 = 1023;
        if live
            && (self.steps & STATUS_CHECK_MASK) == 0
            && self.last_status_at.elapsed() >= Duration::from_secs(LIVE_STATUS_INTERVAL_SECS)
        {
            self.emit_status("live");
        }
        Ok(())
    }
}

fn convert_branches(branches: &[desk::engine::ArmedBranch]) -> Vec<ArmedBranch> {
    branches
        .iter()
        .map(|branch| ArmedBranch {
            valid_until_ns: branch.valid_until_ns,
            guards: branch.guards.clone(),
            requests: branch.requests.clone(),
        })
        .collect()
}

fn spawn_solver_worker(
    ctx: OneViewContext,
    queue: Arc<SolveQueue>,
    guards_slot: Arc<Mutex<Option<Arc<GuardBook>>>>,
    decisions_emitted: Arc<AtomicU64>,
) -> Result<Vec<JoinHandle<()>>, String> {
    *guards_slot.lock().expect("guards handle poisoned") = Some(Arc::clone(&ctx.guards));
    let handle = thread::Builder::new()
        .name("one-view-solve".to_owned())
        .spawn(move || {
            while let Some((chain, prepared)) = queue.take_or_wait(&ctx.stop) {
                let outputs = match prepared.solve() {
                    Ok(outputs) => outputs,
                    Err(err) => {
                        eprintln!("semarb: solver error: {err}");
                        continue;
                    }
                };
                for output in outputs {
                    let count = decisions_emitted.fetch_add(1, Ordering::Relaxed) + 1;
                    let summary = json!({
                        "n": count,
                        "cut": output.cut,
                        "scope_key": output.scope_key,
                        "scope_origins": output.scope_origins,
                        "shadow_valuation": output.record.get("shadow_valuation"),
                        "shadow_active_orders": output.record.get("shadow_active_orders"),
                        "shadow_armed_branches": output.record.get("shadow_armed_branches"),
                        "active_orders": output.active_requests.len(),
                        "armed_branches": output.conditional_branches.len(),
                        "modeled_discounted_net_lower_usd": output.record.get("modeled_discounted_net_lower_usd"),
                        "acts": output.record.get("acts"),
                        "refusals": output.record.get("refusals"),
                    });
                    eprintln!("semarb: decision {summary}");
                    let branches = convert_branches(&output.conditional_branches);
                    if let Err(err) = ctx.publish_decision(
                        output.cut,
                        chain,
                        &output.scope_key,
                        &output.scope_origins,
                        &output.record,
                        &output.active_requests,
                        &branches,
                    ) {
                        eprintln!(
                            "semarb: publish decision scope={} cut={}: {err}",
                            output.scope_key, output.cut
                        );
                    }
                }
            }
        })
        .map_err(|err| format!("spawn one-view-solve: {err}"))?;
    Ok(vec![handle])
}

fn run_live(args: Vec<String>) -> Result<(), String> {
    let mut it = args.into_iter();
    let directory = PathBuf::from(it.next().ok_or_else(|| USAGE.to_owned())?);

    let mut public_origins = Vec::new();
    let mut credentials = Credentials::new();
    let mut host_overrides: BTreeMap<String, String> = BTreeMap::new();
    let mut server_overrides: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut tws_addr: Option<String> = None;
    let mut demand = None;
    let mut excluded_publishers = std::collections::BTreeSet::new();
    let mut tws_params: Option<(String, u32, u32)> = None;
    let mut stop_file = None;
    let mut disk_floor_bytes = DEFAULT_FLOOR;
    let mut blob_dir = None;
    let mut word_path = None;
    let mut thread_cpus = Plan::default();
    let mut search_budget: Option<Duration> = None;
    let mut evict_ended = true;
    let mut system_one_dir: Option<PathBuf> = None;
    let mut reader_dir: Option<PathBuf> = None;
    let mut zstar_builder = ZStarArgsBuilder::default();

    while let Some(flag) = it.next() {
        match flag.as_str() {
            "--evict-ended" => {
                evict_ended = true;
                continue;
            }
            "--keep-ended" => {
                evict_ended = false;
                continue;
            }
            _ => {}
        }
        let val = it
            .next()
            .ok_or_else(|| format!("{flag} requires a value\n{USAGE}"))?;
        match flag.as_str() {
            "--public" => public_origins.push(val),
            "--key" => {
                let Some((origin, vars)) = val.split_once('=') else {
                    return Err(format!("--key {val} is not ORIGIN=ID_VAR:KEY_VAR"));
                };
                let Some((id_var, key_var)) = vars.split_once(':') else {
                    return Err(format!("--key {val} is not ORIGIN=ID_VAR:KEY_VAR"));
                };
                let key_id = env::var(id_var)
                    .map_err(|_| format!("env var {id_var} for {origin} is not set"))?;
                let key_raw = env::var(key_var)
                    .map_err(|_| format!("env var {key_var} for {origin} is not set"))?;
                credentials
                    .add_origin(origin, &key_id, &key_raw)
                    .map_err(|err| format!("credential for {origin}: {err}"))?;
            }
            "--host" => {
                let Some((origin, host)) = val.split_once('=') else {
                    return Err(format!("--host {val} is not ORIGIN=HOST"));
                };
                if origin.is_empty() || host.is_empty() {
                    return Err(format!("--host {val} requires non-empty ORIGIN and HOST"));
                }
                host_overrides.insert(origin.to_owned(), host.to_owned());
            }
            "--server" => {
                let Some((channel, host)) = val.rsplit_once('=') else {
                    return Err(format!("--server {val} is not CHANNEL=HOST"));
                };
                if channel.is_empty() || host.is_empty() {
                    return Err(format!(
                        "--server {val} requires non-empty CHANNEL and HOST"
                    ));
                }
                server_overrides
                    .entry(channel.to_owned())
                    .or_default()
                    .push(host.to_owned());
                if channel.split('/').next_back() == Some("tws-api") {
                    tws_addr = Some(host.to_owned());
                }
            }
            "--tws-demand" => demand = Some(PathBuf::from(val)),
            "--tws-exclude-publisher" => {
                if val.trim().is_empty() || val.trim() != val || !excluded_publishers.insert(val) {
                    return Err("invalid or duplicate publisher exclusion".to_owned());
                }
            }
            "--tws" => {
                let parts: Vec<&str> = val.split(',').collect();
                let [versions, minimum, client_id] = parts.as_slice() else {
                    return Err(format!("--tws {val} is not VERSIONS,MINIMUM,CLIENT_ID"));
                };
                let min_v: u32 = minimum
                    .parse()
                    .map_err(|_| format!("--tws minimum {minimum:?} invalid"))?;
                let cid: u32 = client_id
                    .parse()
                    .map_err(|_| format!("--tws client_id {client_id:?} invalid"))?;
                tws_params = Some(((*versions).to_owned(), min_v, cid));
            }
            "--stop-file" => stop_file = Some(PathBuf::from(val)),
            "--floor" => {
                disk_floor_bytes = val
                    .parse()
                    .map_err(|_| format!("--floor {val:?} is not a byte count"))?;
            }
            "--blob-dir" => blob_dir = Some(PathBuf::from(val)),
            "--word" => word_path = Some(PathBuf::from(val)),
            "--thread-cpus" => {
                thread_cpus = Plan::parse(&val).map_err(|why| format!("--thread-cpus: {why}"))?;
            }
            "--search-budget-ms" => {
                let ms: u64 = val
                    .parse()
                    .map_err(|_| format!("--search-budget-ms {val:?} invalid"))?;
                search_budget = Some(Duration::from_millis(ms));
            }
            "--system-one" => system_one_dir = Some(PathBuf::from(val)),
            "--reader-dir" => reader_dir = Some(PathBuf::from(val)),
            "--zstar-checkpoint" => zstar_builder.checkpoint = Some(PathBuf::from(val)),
            "--zstar-reader-dir" => zstar_builder.reader_dir = Some(PathBuf::from(val)),
            "--zstar-device" => zstar_builder.device = Some(val),
            "--zstar-readings-dir" => zstar_builder.readings_dir = Some(PathBuf::from(val)),
            "--zstar-design" => zstar_builder.design_paths.push(PathBuf::from(val)),
            other => return Err(format!("unknown flag {other:?}\n{USAGE}")),
        }
    }

    let tws = match (tws_addr, tws_params) {
        (Some(addr), Some((versions, minimum, client_id))) => Some(TwsConfig {
            addr,
            demand,
            excluded_publishers,
            versions,
            minimum,
            client_id,
        }),
        (Some(addr), None) => Some(TwsConfig {
            addr,
            demand,
            excluded_publishers,
            versions: "v228..228 +PACEAPI".to_owned(),
            // classified(venue_cited): IBKR TWS minimum protocol version 228 for protobuf API
            minimum: 228,
            // classified(venue_cited): default non-zero TWS client ID 11
            client_id: 11,
        }),
        (None, Some(_)) => {
            return Err("--tws requires --server <origin>/tws-api=HOST:PORT".to_owned());
        }
        (None, None) => None,
    };

    let zstar_args = zstar_builder.build()?;
    let live_reader = match resolve_reader_dir(reader_dir, zstar_args.as_ref()) {
        Some(dir) => Some(Arc::new(
            LiveNativeReader::load(&dir)
                .map_err(|err| format!("load System One live reader {}: {err}", dir.display()))?,
        )),
        None => None,
    };
    if let Some(source_dir) = system_one_dir {
        let _ = pin_system_one_dir(&directory, &source_dir)?;
    } else if !directory.join("system-one/manifest.json").exists() {
        if let Some(default_dir) = locate_default_system_one_dir() {
            let _ = pin_system_one_dir(&directory, &default_dir)?;
        }
    }
    let stop = StopSignal::new();
    capture::pinning::supervise(thread_cpus, stop.clone())
        .map_err(|err| format!("start thread placement: {err}"))?;
    let blobs = match &blob_dir {
        Some(path) => BlobStore::new(path.clone()),
        None => BlobStore::for_tape_dir(&directory),
    };
    let engine = Engine::new(blobs.clone())?
        .with_search_budget(search_budget)
        .with_shadow_valuation(word_path.is_none());
    let queue = SolveQueue::new();
    let guards_slot: Arc<Mutex<Option<Arc<GuardBook>>>> = Arc::new(Mutex::new(None));
    let decisions_emitted = Arc::new(AtomicU64::new(0));
    let consumer = LiveConsumer {
        tape_dir: directory.clone(),
        blobs,
        evict_ended,
        live_reader,
        s1: None,
        last_s1_rev: 0,
        zstar_args,
        zstar: None,
        engine,
        guards: Arc::clone(&guards_slot),
        queue: Arc::clone(&queue),
        decisions_emitted: Arc::clone(&decisions_emitted),
        steps: 0,
        last_status_at: Instant::now(),
        last_prepare_at: Instant::now(),
        last_cut: 0,
        last_books: 0,
        last_zstar_bounds: 0,
    };
    let config = CaptureConfig {
        directory,
        public_origins,
        credentials: Arc::new(credentials),
        host_overrides,
        server_overrides,
        tws,
        stop_file,
        disk_floor_bytes,
        blob_dir,
        sources_dir: None,
        word_path,
        trust: Arc::new(TrustStore::webpki_mozilla()),
        enable_feeds: true,
    };
    let worker_queue = Arc::clone(&queue);
    let reason = run_with_one_view(config, stop, consumer, move |ctx| {
        spawn_solver_worker(ctx, worker_queue, guards_slot, decisions_emitted)
    })?;
    queue.wake();
    eprintln!("semarb: stopped cleanly ({reason})");
    Ok(())
}

fn summarize_outputs(outputs: &[DecisionOutput]) -> (usize, usize, Vec<serde_json::Value>) {
    let mut active_orders = 0usize;
    let mut armed_branches = 0usize;
    let mut summaries = Vec::with_capacity(outputs.len());
    for out in outputs {
        active_orders += out.active_requests.len();
        armed_branches += out.conditional_branches.len();
        summaries.push(json!({
            "cut": out.cut,
            "scope_key": out.scope_key,
            "scope_origins": out.scope_origins,
            "active_orders": out.active_requests.len(),
            "armed_branches": out.conditional_branches.len(),
            "acts": out.record.get("acts"),
            "refusals": out.record.get("refusals"),
        }));
    }
    (active_orders, armed_branches, summaries)
}

struct ReplayOptions {
    tape_dir: PathBuf,
    until: Option<u64>,
    decide_every: u64,
    search_budget: Option<Duration>,
    evict_ended: bool,
    system_one: Option<PathBuf>,
    reader_dir: Option<PathBuf>,
    zstar: Option<ZStarArgs>,
}

fn replay_tape(opts: ReplayOptions) -> Result<serde_json::Value, String> {
    let t0 = Instant::now();
    let blobs = BlobStore::for_tape_dir(&opts.tape_dir);
    let codecs = codec::declared().map_err(|err| format!("declared codecs: {err}"))?;
    let mut fold = Fold::with_blob_store(blobs.clone());
    let live_reader = match resolve_reader_dir(opts.reader_dir.clone(), opts.zstar.as_ref()) {
        Some(dir) => Some(Arc::new(
            LiveNativeReader::load(&dir)
                .map_err(|err| format!("load System One live reader {}: {err}", dir.display()))?,
        )),
        None => None,
    };
    let one = open_system_one(&opts.tape_dir, opts.system_one.as_deref(), blobs.clone())?;
    let mut s1 = DirectSystemOne::open(one, fold.view(), opts.evict_ended)?;
    if let Some(reader) = live_reader {
        s1 = s1.with_live_reader(AsyncLiveReader::spawn(reader)?);
    }
    let mut zstar = match &opts.zstar {
        Some(args) => {
            let tape_id = desk::source_epoch(&opts.tape_dir)?;
            Some(open_direct_zstar(
                &opts.tape_dir,
                tape_id,
                blobs.clone(),
                args,
            )?)
        }
        None => None,
    };
    let mut engine = Engine::new(blobs)?
        .with_search_budget(opts.search_budget)
        .with_shadow_valuation(true);
    let mut reader = TapeReader::open(&opts.tape_dir)
        .map_err(|err| format!("open tape {}: {err}", opts.tape_dir.display()))?;

    let mut records: u64 = 0;
    let mut chain = [0u8; 32];
    let mut last_stamp = view::Stamp {
        wall_ns: 0,
        monotonic_ns: 0,
    };
    let mut total_decisions: usize = 0;
    let mut total_active_orders: usize = 0;
    let mut total_armed_branches: usize = 0;
    let mut last_islands: Vec<serde_json::Value> = Vec::new();
    let mut peak_market_books: usize = 0;
    let mut decided_before_stop = false;
    let mut last_s1_rev: u64 = 0;

    while let Some(env) = reader
        .read_next()
        .map_err(|err| format!("read tape record: {err}"))?
    {
        if opts.until.is_some_and(|limit| env.seq.0 >= limit) {
            break;
        }
        if matches!(env.record, tape::record::Record::Stopped { .. }) && records > 0 {
            peak_market_books = peak_market_books.max(fold.folded().market.book_count());
            let sem_snap = s1.snapshot();
            let bounds = match zstar.as_ref() {
                Some(z) => z.active_bounds(fold.folded(), last_stamp.monotonic_ns),
                None => Vec::new(),
            };
            let outputs =
                engine.decide(fold.folded_mut(), chain, &sem_snap, &bounds, last_stamp)?;
            let (orders, branches, summaries) = summarize_outputs(&outputs);
            total_decisions += outputs.len();
            total_active_orders += orders;
            total_armed_branches += branches;
            if !summaries.is_empty() {
                last_islands = summaries;
            }
            decided_before_stop = true;
        }
        let outcome = fold.take(&env);
        if is_permanent_record(&codecs, &env) {
            chain = step_chain(&chain, &env)?;
        }
        s1.apply_step(fold.view(), outcome.cut, &outcome.events)?;
        if let Some(z) = zstar.as_mut() {
            let _ = z.observe_step(&env, fold.folded(), &outcome, chain, true)?;
            let sem_snap = s1.snapshot();
            let sem_changed = sem_snap.delta.revision != last_s1_rev;
            last_s1_rev = sem_snap.delta.revision;
            let candidates =
                live_coupled_candidates(fold.folded(), &sem_snap, &outcome.events, sem_changed);
            if !candidates.is_empty() {
                let _ = z.request_live_candidates(
                    fold.folded(),
                    &candidates,
                    &outcome.transition,
                    chain,
                )?;
            }
        }
        engine.observe_step(&env, fold.folded(), &outcome)?;
        last_stamp = view::Stamp {
            wall_ns: env.stamp.wall_ns,
            monotonic_ns: env.stamp.monotonic_ns,
        };
        records += 1;
        if !matches!(env.record, tape::record::Record::Stopped { .. }) {
            decided_before_stop = false;
            peak_market_books = peak_market_books.max(fold.folded().market.book_count());
        }
        if opts.decide_every > 0 && records.is_multiple_of(opts.decide_every) {
            let sem_snap = s1.snapshot();
            let bounds = match zstar.as_ref() {
                Some(z) => z.active_bounds(fold.folded(), last_stamp.monotonic_ns),
                None => Vec::new(),
            };
            let outputs =
                engine.decide(fold.folded_mut(), chain, &sem_snap, &bounds, last_stamp)?;
            let (orders, branches, summaries) = summarize_outputs(&outputs);
            total_decisions += outputs.len();
            total_active_orders += orders;
            total_armed_branches += branches;
            if !summaries.is_empty() {
                last_islands = summaries;
            }
        }
    }

    let _ = s1.flush_live_reader(fold.view())?;
    let sem_snap = s1.snapshot();
    let live_reader_json = s1.live_reader_stats().map(|st| {
        json!({
            "docs_queued": st.docs_queued,
            "docs_completed": st.docs_completed,
            "inlines_queued": st.inlines_queued,
            "inlines_completed": st.inlines_completed,
            "weighs_queued": st.weighs_queued,
            "weighs_completed": st.weighs_completed,
            "listings_embedded": st.listings_embedded,
            "pairs_scored": st.pairs_scored,
            "pairs_coupled": st.pairs_coupled,
            "errors": st.errors,
        })
    });
    let cv_stats = s1.cross_venue_stats();
    if records > 0 && !decided_before_stop {
        let bounds = match zstar.as_ref() {
            Some(z) => z.active_bounds(fold.folded(), last_stamp.monotonic_ns),
            None => Vec::new(),
        };
        let outputs = engine.decide(fold.folded_mut(), chain, &sem_snap, &bounds, last_stamp)?;
        let (orders, branches, summaries) = summarize_outputs(&outputs);
        total_decisions += outputs.len();
        total_active_orders += orders;
        total_armed_branches += branches;
        if !summaries.is_empty() {
            last_islands = summaries;
        }
    }

    let cross_registry = |factors: &[reading::semantic::egraph::JointFactor]| -> usize {
        factors
            .iter()
            .filter(|f| {
                let mut regs = f.claims.iter().map(|c| c.registry.as_str());
                let Some(first) = regs.next() else {
                    return false;
                };
                regs.any(|r| r != first)
            })
            .count()
    };
    let mut unlowered_reasons: BTreeMap<String, usize> = BTreeMap::new();
    for (_, why) in &sem_snap.lowered.unlowered {
        *unlowered_reasons.entry(format!("{why:?}")).or_default() += 1;
    }

    let view = fold.view();
    let market = &fold.folded().market;
    let rss_mib = current_rss_mib();
    let elapsed_ms = u64::try_from(t0.elapsed().as_millis())
        .map_err(|_| "replay elapsed ms overflow".to_owned())?;
    let zstar_json = zstar.as_ref().map(|z| {
        let (active_tracks, track_slots) = z.history_tracks();
        json!({
            "report": z.report(),
            "active_tracks": active_tracks,
            "track_slots": track_slots,
        })
    });
    Ok(json!({
        "tape": opts.tape_dir.display().to_string(),
        "records": records,
        "cut": view.cut_u64(),
        "elapsed_ms": elapsed_ms,
        "rss_mib": rss_mib,
        "view_listings": view.listings().len(),
        "view_accounts": view.accounts().len(),
        "market_books": market.book_count(),
        "peak_market_books": peak_market_books,
        "s1": {
            "cut": sem_snap.cut,
            "withheld": 0,
            "claims": sem_snap.lowered.claims.len(),
            "factors": sem_snap.lowered.factors.len(),
            "cross_registry_factors": cross_registry(&sem_snap.lowered.factors),
            "credal_factors": sem_snap.lowered.credal_factors.len(),
            "cross_registry_credal_factors": cross_registry(&sem_snap.lowered.credal_factors),
            "walls": sem_snap.lowered.walls.len(),
            "credal_walls": sem_snap.lowered.credal_walls.len(),
            "unlowered": unlowered_reasons,
            "constructions": sem_snap.census.constructions,
            "explained_constructions": sem_snap.census.explained_constructions,
            "unexplained_constructions": sem_snap.census.unexplained_constructions,
            "refuted_kinds": sem_snap.census.refuted_kinds,
            "live_reader": live_reader_json,
            "cross_venue": {
                "indexed_listings": cv_stats.indexed_listings,
                "links": cv_stats.links,
                "resolved_pairs": cv_stats.resolved_pairs,
                "disagreements": cv_stats.disagreements,
                "oracle_bands": cv_stats.oracle_bands,
            },
        },
        "zstar": zstar_json,
        "engine_census": engine.census(),
        "decisions": total_decisions,
        "active_orders": total_active_orders,
        "armed_branches": total_armed_branches,
        "islands": last_islands,
    }))
}

fn run_replay(args: Vec<String>) -> Result<(), String> {
    let mut it = args.into_iter();
    let tape_dir = PathBuf::from(it.next().ok_or_else(|| USAGE.to_owned())?);
    let mut until: Option<u64> = None;
    let mut decide_every: u64 = DEFAULT_DECIDE_EVERY;
    let mut search_budget: Option<Duration> = None;
    let mut evict_ended = true;
    let mut system_one: Option<PathBuf> = None;
    let mut reader_dir: Option<PathBuf> = None;
    let mut zstar_builder = ZStarArgsBuilder::default();

    while let Some(flag) = it.next() {
        match flag.as_str() {
            "--evict-ended" => {
                evict_ended = true;
                continue;
            }
            "--keep-ended" => {
                evict_ended = false;
                continue;
            }
            _ => {}
        }
        let val = it
            .next()
            .ok_or_else(|| format!("{flag} requires a value\n{USAGE}"))?;
        match flag.as_str() {
            "--until" => {
                until = Some(
                    val.parse()
                        .map_err(|_| format!("--until {val:?} invalid cut"))?,
                );
            }
            "--decide-every" => {
                decide_every = val
                    .parse()
                    .map_err(|_| format!("--decide-every {val:?} invalid"))?;
            }
            "--search-budget-ms" => {
                let ms: u64 = val
                    .parse()
                    .map_err(|_| format!("--search-budget-ms {val:?} invalid"))?;
                search_budget = Some(Duration::from_millis(ms));
            }
            "--system-one" => system_one = Some(PathBuf::from(val)),
            "--reader-dir" => reader_dir = Some(PathBuf::from(val)),
            "--zstar-checkpoint" => zstar_builder.checkpoint = Some(PathBuf::from(val)),
            "--zstar-reader-dir" => zstar_builder.reader_dir = Some(PathBuf::from(val)),
            "--zstar-device" => zstar_builder.device = Some(val),
            "--zstar-readings-dir" => zstar_builder.readings_dir = Some(PathBuf::from(val)),
            "--zstar-design" => zstar_builder.design_paths.push(PathBuf::from(val)),
            other => return Err(format!("unknown replay flag {other:?}\n{USAGE}")),
        }
    }

    let zstar = zstar_builder.build()?;
    let report = replay_tape(ReplayOptions {
        tape_dir,
        until,
        decide_every,
        search_budget,
        evict_ended,
        system_one,
        reader_dir,
        zstar,
    })?;
    let encoded = serde_json::to_string_pretty(&report)
        .map_err(|err| format!("serialize replay report: {err}"))?;
    println!("{encoded}");
    Ok(())
}

fn main() -> ExitCode {
    let mut args = env::args().skip(1);
    let Some(cmd) = args.next() else {
        eprintln!("{USAGE}");
        return ExitCode::FAILURE;
    };
    let rest: Vec<String> = args.collect();
    let result = match cmd.as_str() {
        "live" => run_live(rest),
        "replay" => run_replay(rest),
        other => Err(format!("unknown subcommand {other:?}\n{USAGE}")),
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("semarb: {err}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tape::record::{Direction, Record};
    use tape::retention::StorageClass;
    use tape::store::{TapeConfig, TapeWriter};
    use view::transition::SemanticGuard;

    const KXHIGHNY_REPLY: &[u8] =
        include_bytes!("../../reading/tests/fixtures/kalshi_kxhighny_markets_reply.json");

    fn build_real_kalshi_tape(tag: &str) -> PathBuf {
        let dir = env::temp_dir().join(format!(
            "semarb-runtime-{tag}-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .expect("clock")
                .as_nanos()
        ));
        fs::create_dir_all(&dir).expect("create temp tape dir");
        let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("create tape");
        let _ = writer
            .append_with_class(
                Record::Began {
                    run_id: 1,
                    monotonic_clock: tape::clock::MONOTONIC_CLOCK.into(),
                    binary_sha256: [0; 32],
                },
                StorageClass::Custody,
            )
            .expect("append began");
        let _ = writer
            .append_with_class(
                intake::declarations::readers("kalshi"),
                StorageClass::Custody,
            )
            .expect("append kalshi reader declarations");
        let sources_dir = codec::terms::locate_sources_dir().expect("rows/sources");
        for frame in codec::provenance::load_scoped_bundle(&sources_dir, |_| false)
            .expect("load venue declarations")
            .frames
        {
            let _ = writer
                .append_with_class(
                    Record::Frame {
                        stream_id: 1,
                        origin: frame.origin,
                        channel: frame.channel,
                        account: String::new(),
                        direction: Direction::In,
                        kind: 200,
                        payload: frame.payload,
                    },
                    StorageClass::Custody,
                )
                .expect("append declaration");
        }
        let _ = writer
            .append_with_class(
                Record::Frame {
                    stream_id: 2,
                    origin: "kalshi".to_owned(),
                    channel: "rest/markets".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 200,
                    payload: KXHIGHNY_REPLY.to_vec(),
                },
                StorageClass::Permanent,
            )
            .expect("append kxhighny markets");
        writer.close("runtime-test").expect("close tape");
        dir
    }

    #[test]
    fn one_view_replay_lowers_real_kalshi_markets_deterministically_under_2gb_rss() {
        let dir = build_real_kalshi_tape("replay");
        let run1 = replay_tape(ReplayOptions {
            tape_dir: dir.clone(),
            until: None,
            decide_every: 0,
            search_budget: None,
            evict_ended: false,
            system_one: None,
            reader_dir: None,
            zstar: None,
        })
        .expect("replay run 1");
        let run2 = replay_tape(ReplayOptions {
            tape_dir: dir.clone(),
            until: None,
            decide_every: 0,
            search_budget: None,
            evict_ended: false,
            system_one: None,
            reader_dir: None,
            zstar: None,
        })
        .expect("replay run 2");

        let claims = run1["s1"]["claims"].as_u64().expect("claims");
        let credal_factors = run1["s1"]["credal_factors"]
            .as_u64()
            .expect("credal_factors");
        let withheld = run1["s1"]["withheld"].as_u64().expect("withheld");
        assert!(
            claims >= 120,
            "expected >= 120 lowered Kalshi claims, got {claims}; report={run1}"
        );
        assert!(credal_factors > 0, "expected real KXHIGHNY credal factors, got 0");
        assert_eq!(withheld, 0, "ONE-View DirectSystemOne must have withheld == 0");
        if let Some(rss) = run1["rss_mib"].as_f64() {
            assert!(rss < 2048.0, "ONE-View replay RSS {rss} MiB exceeded 2 GiB cap");
        }
        for field in [
            "records",
            "cut",
            "view_listings",
            "view_accounts",
            "market_books",
            "s1",
            "engine_census",
            "decisions",
            "active_orders",
            "armed_branches",
            "islands",
        ] {
            assert_eq!(
                run1[field], run2[field],
                "replay determinism mismatch on field {field}"
            );
        }
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn live_consumer_propagates_incremental_semgens_into_guardbook_and_fails_closed() {
        let dir = build_real_kalshi_tape("live-consumer");
        let blobs = BlobStore::for_tape_dir(&dir);
        let codecs = codec::declared().expect("codecs");
        let mut fold = Fold::with_blob_store(blobs.clone());
        let (guards, _breaches) = GuardBook::new();
        let queue = SolveQueue::new();
        let mut consumer = LiveConsumer {
            tape_dir: dir.clone(),
            blobs: blobs.clone(),
            evict_ended: false,
            live_reader: None,
            s1: None,
            last_s1_rev: 0,
            zstar_args: None,
            zstar: None,
            engine: Engine::new(blobs).expect("engine"),
            guards: Arc::new(Mutex::new(Some(Arc::clone(&guards)))),
            queue,
            decisions_emitted: Arc::new(AtomicU64::new(0)),
            steps: 0,
            last_status_at: Instant::now(),
            last_prepare_at: Instant::now(),
            last_cut: 0,
            last_books: 0,
            last_zstar_bounds: 0,
        };
        let mut reader = TapeReader::open(&dir).expect("open tape");
        let mut chain = [0u8; 32];
        let mut last_wall = 0u64;
        while let Some(env) = reader.read_next().expect("read") {
            let outcome = fold.take(&env);
            if is_permanent_record(&codecs, &env) {
                chain = step_chain(&chain, &env).expect("chain");
            }
            last_wall = env.stamp.wall_ns;
            consumer
                .on_step(&env, fold.folded_mut(), &outcome, chain, false, false)
                .expect("on_step");
        }
        let s1 = consumer.s1.as_ref().expect("DirectSystemOne initialized");
        let (&key_hash, &state_digest) = s1
            .semgens_table()
            .iter()
            .next()
            .expect("live SemGen table populated from real Kalshi markets");

        let matching = SemanticGuard {
            sem_gens: vec![(key_hash, state_digest)],
            ..SemanticGuard::default()
        };
        guards
            .check_semantic_pre_send(&matching, last_wall)
            .expect("matching live SemGen must pass pre-send guard");

        let mismatched = SemanticGuard {
            sem_gens: vec![(key_hash, state_digest.wrapping_add(1))],
            ..SemanticGuard::default()
        };
        let err = guards
            .check_semantic_pre_send(&mismatched, last_wall)
            .expect_err("mutated SemGen digest must fail closed");
        assert_eq!(err, "semantic_guard_semgen_changed");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn zstar_args_builder_rejects_partial_configuration() {
        let partial = ZStarArgsBuilder {
            checkpoint: Some(PathBuf::from("/tmp/world.ckpt")),
            ..ZStarArgsBuilder::default()
        };
        assert!(partial.build().is_err());
        assert!(ZStarArgsBuilder::default().build().expect("empty ok").is_none());
    }

    #[test]
    fn system_one_pinning_loads_deploy_witness_and_refuses_edition_mismatch() {
        let source = locate_default_system_one_dir().expect("checked-in deploy/system-one");
        let dir = env::temp_dir().join(format!(
            "semarb-s1-pin-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .expect("clock")
                .as_nanos()
        ));
        fs::create_dir_all(&dir).expect("mkdir");
        let pinned = pin_system_one_dir(&dir, &source).expect("pin deploy/system-one");
        assert!(pinned.join("manifest.json").is_file());
        // Re-pinning the identical edition is idempotent.
        let _ = pin_system_one_dir(&dir, &source).expect("idempotent re-pin");

        let one = open_system_one(&dir, Some(&source), BlobStore::for_tape_dir(&dir))
            .expect("open pinned deploy/system-one with witness");
        assert!(
            one.document_pin().is_some(),
            "pinned deploy/system-one must set document_pin"
        );

        // Adversarial: mismatching edition must fail closed.
        let other = dir.join("other-edition");
        fs::create_dir_all(&other).expect("mkdir other");
        fs::write(other.join("manifest.json"), b"{}").expect("write different manifest");
        let pin_err = pin_system_one_dir(&dir, &other).expect_err("refuse edition switch");
        assert!(
            pin_err.split_whitespace().any(|w| w == "pinned"),
            "unexpected pin error: {pin_err}"
        );
        let open_err = match open_system_one(&dir, Some(&other), BlobStore::for_tape_dir(&dir)) {
            Ok(_) => panic!("refuse conflicting --system-one override"),
            Err(err) => err,
        };
        assert!(
            open_err.split_whitespace().any(|w| w == "conflicts"),
            "unexpected open error: {open_err}"
        );

        let _ = fs::remove_dir_all(&dir);
    }
}
