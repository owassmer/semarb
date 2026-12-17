//! Custodian CLI (`capture`).
//!
//! ```text
//! capture DIRECTORY [--public ORIGIN]... [--key ORIGIN=ID_VAR:KEY_VAR]...
//!         [--host ORIGIN=HOST]... [--server CHANNEL=HOST]...
//!         [--tws VERSIONS,MINIMUM,CLIENT_ID] [--tws-demand PATH]
//!         [--stop-file PATH] [--floor BYTES] [--blob-dir PATH] [--word PATH]
//!         [--bus RING_PATH=BYTES] [--ops-carry RECEIPTS]
//! capture checkpoint TAPE_DIR --ops RECEIPTS [--plane custody|market|catalog]
//!         [--keep newest|every|N] [--keep-steps] [--blob-dir PATH]
//! capture verify TAPE_DIR [--plane custody] [--blob-dir PATH]
//! ```
//!
//! `--ops-carry RECEIPTS` keeps the ops store beside the tape ([`intake::ops`]): the fold restarts
//! from the store's newest full checkpoint, and a carried checkpoint is taken every RECEIPTS
//! receipts and at the run's end.
//!
//! `capture checkpoint` builds the store's next full checkpoints from the store alone, in a process
//! of its own ([`intake::ops::advance`]): at the newest carried checkpoint once it is RECEIPTS
//! past the newest full one, or with `--keep every` at each carried checkpoint RECEIPTS past the
//! one before, keeping them all. It goes on from the state it holds while another is due, and
//! exits once none is, printing each as it is written. With `--plane` it builds those of the store
//! one plane's fold keeps ([`intake::ops::plane_dir`]): the catalog service's, whose state is the
//! one too large to encode inside the process that folds it. It reads the store in this binary's
//! forms, the one the capture of its release writes. Run on a timer beside that process, it is
//! the one process that holds a second copy of the state, and only while it builds.

use std::collections::BTreeMap;
use std::env;
use std::num::NonZeroU64;
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::Arc;

use capture::pinning::Plan;
use capture::{run, CaptureConfig, StopSignal, TwsConfig};
use intake::ops::Keep;
use wire::credentials::Credentials;
use wire::tls::TrustStore;

/// The fold frees on one thread what another allocated (a frame the pool decoded is dropped by
/// the applier), and on the live capture glibc's malloc and free took about 35% of the applier
/// thread (perf on tape-20261214T0345Z, 04:16Z). mimalloc keeps a heap per thread and frees
/// across threads without a global lock.
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

const USAGE: &str = "capture DIRECTORY [--public ORIGIN]... [--key ORIGIN=ID_VAR:KEY_VAR]... \
                     [--host ORIGIN=HOST]... [--server CHANNEL=HOST]... \
                     [--tws VERSIONS,MINIMUM,CLIENT_ID] [--tws-demand PATH] [--tws-exclude-publisher NAME] [--stop-file PATH] \
                     [--floor BYTES] [--blob-dir PATH] [--word PATH]\n                     [--bus RING_PATH=BYTES] [--ops-carry RECEIPTS] [--thread-cpus ROLE=CPUS;...]\n\
                     capture checkpoint TAPE_DIR --ops RECEIPTS [--plane custody|market|catalog] [--keep newest|every|N] [--keep-steps] [--blob-dir PATH]\n\
                     capture verify TAPE_DIR [--plane custody] [--blob-dir PATH]";

const DEFAULT_FLOOR: u64 = 1_000_000_000;

fn parse_args() -> Result<(CaptureConfig, Plan), String> {
    let mut args = env::args().skip(1);
    let directory = PathBuf::from(args.next().ok_or_else(|| USAGE.to_owned())?);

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
    let mut bus = None;
    let mut carry_every = None;
    let mut thread_cpus = Plan::default();

    while let Some(flag) = args.next() {
        let val = args
            .next()
            .ok_or_else(|| format!("{flag} requires a value; {USAGE}"))?;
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
                let ch_b = channel.as_bytes();
                let tws_suf = b"/tws-api";
                if ch_b.len() >= tws_suf.len() && &ch_b[ch_b.len() - tws_suf.len()..] == tws_suf {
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
            "--ops-carry" => carry_every = Some(receipts("--ops-carry", &val)?),
            "--thread-cpus" => thread_cpus = Plan::parse(&val).map_err(|why| format!("--thread-cpus: {why}"))?,
            "--bus" => {
                let Some((ring, bytes)) = val.rsplit_once('=') else {
                    return Err(format!("--bus {val} is not RING_PATH=BYTES"));
                };
                let bytes = bytes
                    .parse::<u64>()
                    .map_err(|_| format!("--bus {val}: {bytes:?} is not a byte count"))?;
                bus = Some(capture::applier::Bus {
                    ring: PathBuf::from(ring),
                    bytes,
                });
            }
            other => return Err(format!("unknown flag {other:?}; {USAGE}")),
        }
    }

    if (demand.is_some() || !excluded_publishers.is_empty()) && tws_addr.is_none() {
        return Err("TWS demand and publisher exclusions require a TWS server".into());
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
            minimum: 228,
            client_id: 11,
        }),
        (None, Some(_)) => {
            return Err("--tws requires --server <origin>/tws-api=HOST:PORT".to_owned());
        }
        (None, None) => None,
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
        bus,
        ops: carry_every,
        trust: Arc::new(TrustStore::webpki_mozilla()),
        enable_feeds: true,
    };
    Ok((config, thread_cpus))
}

/// A count of receipts, one or more, given to `flag`.
fn receipts(flag: &str, val: &str) -> Result<NonZeroU64, String> {
    let count: u64 = val
        .parse()
        .map_err(|_| format!("{flag} {val} is not a count of receipts"))?;
    NonZeroU64::new(count).ok_or_else(|| format!("{flag} takes one or more receipts"))
}

/// `capture checkpoint TAPE_DIR --ops RECEIPTS [--plane custody|market|catalog] [--keep newest|every|N]
/// [--blob-dir PATH]`.
/// `capture verify`: whether a restart from the tape's store holds what this binary holds
/// folding the tape itself ([`capture::verify_store`]), said in one line either way.
fn verify(mut args: impl Iterator<Item = String>) -> Result<bool, String> {
    let tape = PathBuf::from(args.next().ok_or_else(|| USAGE.to_owned())?);
    let mut plane = None;
    let mut blob_dir = None;
    while let Some(flag) = args.next() {
        let val = args.next().ok_or_else(|| format!("{flag} needs a value"))?;
        match flag.as_str() {
            "--plane" => {
                plane = Some(
                    intake::ops::plane_named(&val)
                        .ok_or_else(|| format!("--plane {val:?} is none of custody, market and catalog"))?,
                )
            }
            "--blob-dir" => blob_dir = Some(PathBuf::from(val)),
            other => return Err(format!("unknown flag {other:?}; {USAGE}")),
        }
    }
    let started = std::time::Instant::now();
    let found = capture::verify_store(&tape, plane, blob_dir)?;
    let hex = |bytes: &[u8; 32]| bytes.iter().map(|b| format!("{b:02x}")).collect::<String>();
    if found.holds() {
        println!(
            "capture: the store of {} is this binary's fold of the tape through {}: chain {} ({} ms)",
            tape.display(),
            found.through,
            hex(&found.cold_chain),
            started.elapsed().as_millis()
        );
    } else {
        println!(
            "capture: the store of {} is not this binary's fold of the tape through {}: the tape folds to chain {}, the store holds {}, and their states are {} ({} ms)",
            tape.display(),
            found.through,
            hex(&found.cold_chain),
            hex(&found.stored_chain),
            if found.same_state { "the same" } else { "different" },
            started.elapsed().as_millis()
        );
    }
    Ok(found.holds())
}

fn checkpoint(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let tape = PathBuf::from(args.next().ok_or_else(|| USAGE.to_owned())?);
    let mut every = None;
    let mut plane = None;
    let mut keep = Keep::Newest;
    let mut keep_steps = false;
    let mut blob_dir = None;
    while let Some(flag) = args.next() {
        if flag == "--keep-steps" {
            keep_steps = true;
            continue;
        }
        let val = args.next().ok_or_else(|| format!("{flag} needs a value"))?;
        match flag.as_str() {
            "--ops" => every = Some(receipts("--ops", &val)?),
            "--plane" => {
                plane = Some(
                    intake::ops::plane_named(&val)
                        .ok_or_else(|| format!("--plane {val:?} is none of custody, market and catalog"))?,
                )
            }
            "--keep" => {
                keep = match val.as_str() {
                    "newest" => Keep::Newest,
                    "every" => Keep::Every,
                    count => match count.parse::<std::num::NonZeroU16>() {
                        Ok(n) => Keep::Last(n),
                        Err(_) => return Err(format!("--keep {count:?} is neither newest, every nor a count of checkpoints")),
                    },
                }
            }
            "--blob-dir" => blob_dir = Some(PathBuf::from(val)),
            other => return Err(format!("unknown flag {other:?}; {USAGE}")),
        }
    }
    if keep_steps {
        keep = match keep {
            Keep::Last(n) => Keep::SnapshotsAndAllSteps(n),
            Keep::Newest => Keep::SnapshotsAndAllSteps(std::num::NonZeroU16::MIN),
            Keep::Every | Keep::SnapshotsAndAllSteps(_) => keep,
        };
    }
    let every = every.ok_or_else(|| format!("capture checkpoint needs --ops RECEIPTS; {USAGE}"))?;
    let started = std::time::Instant::now();
    let written = capture::checkpoint(&tape, plane, blob_dir, every, keep, &mut |advanced| {
        println!(
            "capture: checkpoint at {} written from {} stored receipts ({} ms since the start)",
            advanced.cut,
            advanced.applied,
            started.elapsed().as_millis()
        );
    })?;
    if written.is_empty() {
        let store = match plane {
            Some(plane) => format!("the {} store of {}", intake::ops::plane_name(plane), tape.display()),
            None => format!("the store of {}", tape.display()),
        };
        println!("capture: no checkpoint is due in {store} ({} ms)", started.elapsed().as_millis());
    }
    Ok(())
}

fn main() -> ExitCode {
    let mut args = env::args().skip(1).peekable();
    if args.peek().is_some_and(|first| first == "verify") {
        args.next();
        return match verify(args) {
            Ok(true) => ExitCode::SUCCESS,
            Ok(false) => ExitCode::FAILURE,
            Err(err) => {
                eprintln!("capture verify: {err}");
                ExitCode::FAILURE
            }
        };
    }
    if args.peek().is_some_and(|first| first == "checkpoint") {
        args.next();
        return match checkpoint(args) {
            Ok(()) => ExitCode::SUCCESS,
            Err(err) => {
                eprintln!("capture checkpoint: {err}");
                ExitCode::FAILURE
            }
        };
    }
    let (config, thread_cpus) = match parse_args() {
        Ok(parsed) => parsed,
        Err(err) => {
            eprintln!("capture: {err}");
            return ExitCode::FAILURE;
        }
    };
    let stop = StopSignal::new();
    // Each thread on the CPUs its role is given, placed as it appears (capture::pinning).
    if let Err(err) = capture::pinning::supervise(thread_cpus, stop.clone()) {
        eprintln!("capture: start the thread placement: {err}");
        return ExitCode::FAILURE;
    }
    match run(config, stop) {
        Ok(reason) => {
            eprintln!("capture: closed cleanly ({reason})");
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("capture: {err}");
            ExitCode::FAILURE
        }
    }
}
