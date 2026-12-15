//! `order_audit TAPE [--releases DIR] [--archive DIR] [--blob-dir DIR] [--stop-file PATH] [--follow]`
//!
//! Derive every recorded order admission again from the recording
//! ([`capture::orders::audit`]) and print one JSON line for each intent. At the first intent
//! the recording contradicts, create `--stop-file` (the file a running capture stops on) and
//! exit 1. Without `--follow` it ends at the tape's present end. With it, it waits there until
//! the tape's directory changes (inotify) and reads on, so it is behind the tape by the disk's
//! own lag and by nothing it was told; on a host without inotify it says so and exits.

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

use capture::orders::audit::{Auditor, Verdict};
use serde_json::json;
use tape::blob::BlobStore;

/// The auditor folds the tape as capture does, so it takes capture's allocator (see capture's
/// main.rs).
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

const USAGE: &str =
    "order_audit TAPE [--releases DIR] [--archive DIR] [--blob-dir DIR] [--stop-file PATH] [--follow] [--custody]";

/// The tape directory's changes: a write to a file in it, or a file created in or moved into it.
#[cfg(target_os = "linux")]
struct Changes(std::os::fd::OwnedFd);

#[cfg(target_os = "linux")]
impl Changes {
    fn of(dir: &std::path::Path) -> Result<Self, String> {
        use rustix::fs::inotify::{add_watch, init, CreateFlags, WatchFlags};
        let watch = init(CreateFlags::CLOEXEC).map_err(|err| format!("inotify: {err}"))?;
        let events = WatchFlags::MODIFY
            | WatchFlags::CLOSE_WRITE
            | WatchFlags::CREATE
            | WatchFlags::MOVED_TO;
        add_watch(&watch, dir, events)
            .map_err(|err| format!("watch {}: {err}", dir.display()))?;
        Ok(Self(watch))
    }

    /// Block until the directory has changed since the last call. A change made before this
    /// call and after the watch began is already waiting, so none is missed between reading
    /// the tape to its end and waiting here.
    fn wait(&mut self) -> Result<(), String> {
        let mut space = [std::mem::MaybeUninit::<u8>::uninit(); 4096];
        rustix::fs::inotify::Reader::new(&self.0, &mut space)
            .next()
            .map(drop)
            .map_err(|err| format!("inotify read: {err}"))
    }
}

#[cfg(not(target_os = "linux"))]
struct Changes;

#[cfg(not(target_os = "linux"))]
impl Changes {
    fn of(_: &std::path::Path) -> Result<Self, String> {
        Err("--follow waits on the tape directory with inotify, which this host does not have"
            .to_owned())
    }

    fn wait(&mut self) -> Result<(), String> {
        Ok(())
    }
}

fn run() -> Result<ExitCode, String> {
    let mut args = env::args().skip(1);
    let tape = PathBuf::from(args.next().ok_or_else(|| USAGE.to_owned())?);
    let mut releases = None;
    let (mut archive, mut blobs, mut stop_file, mut follow, mut custody) =
        (None, None, None, false, false);
    while let Some(flag) = args.next() {
        if flag == "--follow" {
            follow = true;
            continue;
        }
        if flag == "--custody" {
            custody = true;
            continue;
        }
        let value = args.next().ok_or_else(|| format!("{flag} needs a value\n{USAGE}"))?;
        match flag.as_str() {
            "--releases" => releases = Some(PathBuf::from(value)),
            "--archive" => archive = Some(PathBuf::from(value)),
            "--blob-dir" => blobs = Some(PathBuf::from(value)),
            "--stop-file" => stop_file = Some(PathBuf::from(value)),
            _ => return Err(format!("unknown flag {flag}\n{USAGE}")),
        }
    }
    let blobs = match blobs {
        Some(dir) => BlobStore::new(dir),
        None => BlobStore::for_tape_dir(&tape),
    };
    // The watch begins before the first read, so nothing written after that read is missed.
    let mut changes = if follow { Some(Changes::of(&tape)?) } else { None };
    let mut auditor = if custody {
        Auditor::open_custody(&tape, archive.as_deref(), blobs)
    } else {
        Auditor::open(&tape, archive.as_deref(), blobs)
    }
    .map_err(|err| format!("open {}: {err}", tape.display()))?;
    auditor.bind_releases(releases, stop_file.is_some())?;
    loop {
        let Some(finding) = auditor.judge_next()? else {
            match &mut changes {
                Some(changes) => {
                    changes.wait()?;
                    continue;
                }
                None => return Ok(ExitCode::SUCCESS),
            }
        };
        let (verdict, reason) = match &finding.verdict {
            Verdict::Supported => ("supported", None),
            Verdict::CrashRecovered => ("crash_recovered", None),
            Verdict::Contradicted(reason) => ("contradicted", Some(reason.as_str())),
            Verdict::Unrecorded => ("unrecorded", None),
        };
        println!(
            "{}",
            json!({
                "intent": finding.intent.0,
                "origin": finding.origin,
                "account": finding.account,
                "client_order_id": finding.client_order_id,
                "verdict": verdict,
                "reason": reason,
            })
        );
        if matches!(finding.verdict, Verdict::Contradicted(_)) {
            if let Some(path) = &stop_file {
                fs::write(path, format!("order_audit: intent {}\n", finding.intent.0))
                    .map_err(|err| format!("write {}: {err}", path.display()))?;
            }
            return Ok(ExitCode::FAILURE);
        }
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(code) => code,
        Err(reason) => {
            eprintln!("order_audit: {reason}");
            ExitCode::from(2)
        }
    }
}
