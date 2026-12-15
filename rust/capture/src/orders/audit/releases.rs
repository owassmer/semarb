//! A bus digest belongs to the decoder that issued it. Began names that
//! capture by SHA-256. Resolve its sibling auditor only inside the
//! operator's release store, with both binaries bound to one manifest.
use super::{hex, Verdict};
use serde::Deserialize;
use std::{
    fs,
    io::{BufRead, BufReader},
    path::{Path, PathBuf},
    process::{Child, ChildStdout, Command, Stdio},
};
use tape::{record::{Envelope, Record}, sha256::hash_file};

const WORKER: &str = "SEMARB_AUDIT_ONLY_CAPTURE";

pub(super) enum Releases {
    Single,
    Worker([u8; 32]),
    Installed { root: PathBuf, current: PathBuf, active: Option<Active> },
}

pub(super) enum Review {
    Here,
    OtherBuild,
    Recorded(Verdict),
}

pub(super) struct Active {
    build: [u8; 32],
    worker: Option<Worker>,
}

struct Worker {
    child: Child,
    output: BufReader<ChildStdout>,
}

impl Drop for Worker {
    fn drop(&mut self) {
        // The reader may still be following a tape that has changed builds.
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl Releases {
    pub(super) fn open(root: Option<PathBuf>, controls_stop: bool) -> Result<Self, String> {
        let scoped = std::env::var_os(WORKER);
        if scoped.is_none() && root.is_none() {
            return Ok(Self::Single);
        }
        let current = std::env::current_exe().map_err(|e| e.to_string())?;
        if let Some(digest) = scoped {
            if controls_stop || root.is_some() {
                return Err("an audit worker cannot supervise the tape".into());
            }
            let dir = current.parent().ok_or("missing release directory")?;
            let (build, _) = hash_file(&dir.join("capture")).map_err(|e| e.to_string())?;
            if digest != std::ffi::OsStr::new(&hex(&build)) {
                return Err("worker does not belong to the requested capture".into());
            }
            return Ok(Self::Worker(build));
        }
        Ok(Self::Installed {
            root: root.ok_or("missing release store")?.canonicalize().map_err(|e| e.to_string())?,
            current,
            active: None,
        })
    }

    pub(super) fn review(
        &mut self,
        build: Option<[u8; 32]>,
        tape: &Path,
        archive: Option<&Path>,
        blobs: &Path,
        custody: bool,
        env: &Envelope,
    ) -> Result<Review, String> {
        if matches!(self, Self::Single) {
            return Ok(Review::Here);
        }
        let build = build.ok_or("order has no recorded capture build")?;
        if let Self::Worker(own) = self {
            return Ok(if build == *own { Review::Here } else { Review::OtherBuild });
        }
        let Self::Installed { root, current, active } = self else {
            return Err("missing release store".into());
        };
        if active.as_ref().is_none_or(|a| a.build != build) {
            let exe = auditor(root, &build)?;
            let worker = if exe == *current {
                None
            } else {
                let mut command = Command::new(exe);
                command.arg(tape).arg("--blob-dir").arg(blobs);
                if let Some(dir) = archive {
                    command.arg("--archive").arg(dir);
                }
                if custody {
                    command.arg("--custody");
                }
                // Earlier auditors accept the same tape arguments. They
                // read from inception, so check the exact intent below.
                command.env(WORKER, hex(&build));
                let mut child = command.stdout(Stdio::piped()).spawn().map_err(|e| e.to_string())?;
                let output = BufReader::new(child.stdout.take().ok_or("missing audit output")?);
                Some(Worker { child, output })
            };
            *active = Some(Active { build, worker });
        }
        match active.as_mut().and_then(|a| a.worker.as_mut()) {
            None => Ok(Review::Here),
            Some(worker) => worker.verdict(env).map(Review::Recorded),
        }
    }
}

fn auditor(root: &Path, build: &[u8; 32]) -> Result<PathBuf, String> {
    let capture = format!("{}  capture", hex(build));
    let mut found = None;
    for entry in fs::read_dir(root).map_err(|e| e.to_string())? {
        let entry = entry.map_err(|e| e.to_string())?;
        if !entry.file_type().map_err(|e| e.to_string())?.is_dir() {
            continue;
        }
        let dir = entry.path();
        let path = dir.join("binaries.sha256");
        if !path.is_file() {
            continue;
        }
        let manifest = fs::read_to_string(&path).map_err(|e| e.to_string())?;
        if !manifest.lines().any(|line| line == capture) {
            continue;
        }
        let exe = dir.join("order_audit");
        let (digest, _) = hash_file(&exe).map_err(|e| e.to_string())?;
        let auditor = format!("{}  order_audit", hex(&digest));
        if !manifest.lines().any(|line| line == auditor)
            || hash_file(&dir.join("capture")).map_err(|e| e.to_string())?.0 != *build
            || !fs::symlink_metadata(&exe).map_err(|e| e.to_string())?.is_file()
        {
            return Err(format!("invalid audit pair in {}", dir.display()));
        }
        if let Some((prior, _)) = &found {
            if *prior != digest {
                return Err(format!("ambiguous auditor for {capture}"));
            }
        }
        found = Some((digest, exe));
    }
    found.map(|(_, path)| path).ok_or_else(|| format!("no installed auditor for {capture}"))
}

#[derive(Deserialize)]
struct Report {
    intent: u64,
    origin: String,
    account: String,
    client_order_id: String,
    verdict: String,
    reason: Option<String>,
}

impl Worker {
    fn verdict(&mut self, env: &Envelope) -> Result<Verdict, String> {
        let Record::OrderIntent { origin, account, client_order_id, .. } = &env.record else {
            return Err("expected an order intent".into());
        };
        let mut line = String::new();
        loop {
            line.clear();
            if self.output.read_line(&mut line).map_err(|e| e.to_string())? == 0 {
                return Err(format!("release auditor ended before intent {}", env.seq.0));
            }
            let report: Report = serde_json::from_str(&line).map_err(|e| e.to_string())?;
            if report.intent < env.seq.0 {
                continue;
            }
            if report.intent != env.seq.0 || &report.origin != origin || &report.account != account
                || &report.client_order_id != client_order_id
            {
                return Err("release auditor reported another intent".into());
            }
            return match (report.verdict.as_str(), report.reason) {
                ("supported", None) => Ok(Verdict::Supported),
                ("crash_recovered", None) => Ok(Verdict::CrashRecovered),
                ("unrecorded", None) => Ok(Verdict::Unrecorded),
                ("contradicted", Some(reason)) => Ok(Verdict::Contradicted(reason)),
                _ => Err("invalid verdict from release auditor".into()),
            };
        }
    }
}
