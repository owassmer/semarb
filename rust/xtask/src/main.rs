//! Release proof gate (`cargo run --release -p xtask -- gate`) and Aeneas extractor (`extract`).
//!
//! Enforces Plan §4 and closes Findings 2b and 4b at their formal root:
//! - One fixed `--release` configuration (`overflow-checks = true`, `codegen-units = 1`);
//! - Strict workspace + `exact` Clippy;
//! - Charon `-- --release` + Aeneas `-abort-on-error -warnings-as-errors` extraction of `exact`,
//!   verified byte-identical against committed `lean/Exact/{Types,Funs}.lean`;
//! - Zero `*External_Template.lean`, zero `axiom`, and a **positive allowlist** of verified
//!   unsigned Aeneas standard-library symbols (blocking `I8..Isize`, `F32/F64`, `Wrapping`,
//!   `Saturating`, `String`/`Str`, `HashMap`/`BTreeMap`, `Cell`/`RefCell`, `dyn`, `async`);
//! - In-tree pass/fail and executable-vs-model semantic differential controls (`unmodeled_external`,
//!   `signed_rem_divergence` catching `i8::MIN % -1`, and `release_cfg_probe`);
//! - Release builds of `capture` and `desk` under the pinned release profile;
//! - Full Lean 4.36 build (`env -u CI lake build`) and zero-non-standard-axiom audit;
//! - Structured JSON manifest with every source, pin, model, and binary digest.

#![forbid(unsafe_code)]

mod ast_audit;
mod formal;
mod test_cache;
mod test_inputs;
mod test_reach;

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::thread;
use std::time::{Duration, Instant};

use serde_json::{json, Value};
use sha2::{Digest, Sha256};

use formal::{
    audit_extracted_lean, extract_crate_to, run_in_tree_controls, verify_exact_no_os_build,
    ExtractionAudit, NO_OS_TARGET,
};

/// The dependency edges among the workspace's own crates: for each crate, the crates of ours it
/// may depend on. This is the table of `2026-12-07-lcf-kernel-spec.md`, section 5, where what a
/// crate cannot do is a fact about what it depends on: `tape` cannot read a frame's meaning,
/// `codec` cannot append or send, `latent` (the learned state, stepped on what the kernel's view
/// gives of each record, reading governing text through `reading`'s encoder in the same weights)
/// cannot send, append, make a fact or read a record the view did not give, and the proposer (the table's `search`) sees exact numbers and
/// nothing of custody or the wire. `exact` depends on nothing at all and is held to that apart
/// from this list. A crate that is not a member today has no edge to check; its row is what it
/// is held to on the day it is one.
///
/// The desk is two processes (the lead's ruling of 8 December). `capture` is the custodian: the
/// tape's one appender and the one sender, holding the venue keys and sockets, which folds the
/// tape through `intake` with `exact` as its gate and sends only what that fold releases. So it
/// depends on `codec`, `exact`, `intake`, `tape` and `wire`, and on nothing that decides or
/// learns. `desk` is the decider: it folds the same tape read-only, runs the learned state and
/// the search, and submits its signed statements to the custodian, so it depends on no `wire`
/// and no `capture`, and holds no venue key or socket. The check is of the edges a crate
/// declares: what a crate reaches through another it reaches by that crate's own surface, which
/// is that crate's row to keep.
const ALLOWED_WORKSPACE_EDGES: &[(&str, &str)] = &[
    ("capture", "codec"),
    ("capture", "exact"),
    ("capture", "intake"),
    ("capture", "tape"),
    ("capture", "view"),
    ("capture", "wire"),
    ("codec", "exact"),
    ("codec", "view"),
    ("desk", "exact"),
    ("desk", "intake"),
    ("desk", "latent"),
    ("desk", "proposer"),
    ("desk", "reading"),
    ("desk", "tape"),
    ("desk", "view"),
    ("intake", "codec"),
    ("intake", "exact"),
    ("intake", "tape"),
    ("intake", "view"),
    ("latent", "exact"),
    ("latent", "reading"),
    ("latent", "view"),
    ("proposer", "exact"),
    ("reading", "exact"),
    ("reading", "view"),
    ("runtime", "capture"),
    ("runtime", "codec"),
    ("runtime", "desk"),
    ("runtime", "intake"),
    ("runtime", "reading"),
    ("runtime", "tape"),
    ("runtime", "view"),
    ("runtime", "wire"),
    ("view", "exact"),
];

/// A control workspace for the crate graph, and what the audit must refuse it for: exactly these
/// edges among its crates, and exactly these dependencies of its `exact`.
struct GraphControl {
    directory: &'static str,
    unauthorized: &'static [(&'static str, &'static str)],
    exact_depends_on: &'static [&'static str],
}

/// Every cannot-clause of the table, each with its control. They are in two workspaces because
/// some of their edges would close a cycle together (capture and latent, tape and codec), which
/// cargo refuses.
const GRAPH_CONTROLS: &[GraphControl] = &[
    GraphControl {
        // Custody reads no meaning; the custodian links nothing that decides; the decider holds
        // no socket; the door into the kernel holds no socket and decides nothing.
        directory: "forbidden_edge",
        unauthorized: &[
            ("tape", "codec"),
            ("capture", "latent"),
            ("capture", "proposer"),
            ("desk", "capture"),
            ("desk", "wire"),
            ("intake", "latent"),
            ("intake", "proposer"),
            ("intake", "wire"),
            ("view", "codec"),
            ("view", "tape"),
            ("view", "wire"),
            ("wire", "exact"),
        ],
        exact_depends_on: &[],
    },
    GraphControl {
        // The learned state reads no record outside the view, holds no socket, makes no fact and
        // links no search; the codec appends nothing and sends nothing; the kernel depends on
        // nothing.
        directory: "forbidden_edge_latent_codec_exact",
        unauthorized: &[
            ("latent", "capture"),
            ("latent", "codec"),
            ("latent", "intake"),
            ("latent", "proposer"),
            ("latent", "tape"),
            ("latent", "wire"),
            ("codec", "tape"),
            ("codec", "wire"),
            ("wire", "tape"),
        ],
        exact_depends_on: &["codec"],
    },
];

pub(crate) struct Paths {
    pub(crate) repo_root: PathBuf,
    pub(crate) rust_dir: PathBuf,
    pub(crate) lean_dir: PathBuf,
    pub(crate) aeneas_dir: PathBuf,
    pub(crate) cargo_bin: PathBuf,
    pub(crate) lake_bin: PathBuf,
    pub(crate) path_env: String,
}

impl Paths {
    fn discover() -> Result<Paths, String> {
        // A shared target directory can supply an executable built in another
        // checkout. Resolve the invocation's workspace each time it runs.
        let start = match env::var_os("CARGO_MANIFEST_DIR") {
            Some(path) => PathBuf::from(path),
            None => env::current_dir().map_err(|err| err.to_string())?,
        };
        let repo_root = start
            .ancestors()
            .find(|root| root.join("rust/xtask/Cargo.toml").is_file() && root.join("rust/Cargo.toml").is_file())
            .ok_or_else(|| format!("no SemArb workspace above {}", start.display()))?
            .to_path_buf();
        let rust_dir = repo_root.join("rust");
        let lean_dir = repo_root.join("lean");

        let home = env::var("HOME").map_err(|_| "HOME environment variable is unset".to_owned())?;
        let home_path = PathBuf::from(&home);

        let aeneas_dir = match env::var("SEMARB_AENEAS_DIR") {
            Ok(val) if !val.is_empty() => PathBuf::from(val),
            Ok(_) | Err(_) => home_path
                .join(".local")
                .join("share")
                .join("aeneas")
                .join("nightly-2026.12.06-7d2dc39"),
        };
        let cargo_bin = match env::var("CARGO") {
            Ok(val) if !val.is_empty() => PathBuf::from(val),
            Ok(_) | Err(_) => home_path.join(".cargo").join("bin").join("cargo"),
        };
        let lake_bin = match env::var("SEMARB_LAKE") {
            Ok(val) if !val.is_empty() => PathBuf::from(val),
            Ok(_) | Err(_) => home_path.join(".elan").join("bin").join("lake"),
        };

        let existing_path =
            env::var("PATH").map_err(|_| "PATH environment variable is unset".to_owned())?;
        let cargo_parent = home_path.join(".cargo").join("bin");
        let elan_parent = home_path.join(".elan").join("bin");
        let mut path_parts: Vec<String> = vec![
            cargo_parent.display().to_string(),
            elan_parent.display().to_string(),
            aeneas_dir.display().to_string(),
        ];
        for extra in ["/opt/homebrew/bin", "/usr/local/bin"] {
            if Path::new(extra).is_dir() {
                path_parts.push(extra.to_owned());
            }
        }
        path_parts.push(existing_path);
        let path_env = path_parts.join(":");

        Ok(Paths {
            repo_root,
            rust_dir,
            lean_dir,
            aeneas_dir,
            cargo_bin,
            lake_bin,
            path_env,
        })
    }

    pub(crate) fn charon_bin(&self) -> PathBuf {
        self.aeneas_dir.join("charon")
    }

    pub(crate) fn aeneas_bin(&self) -> PathBuf {
        self.aeneas_dir.join("aeneas")
    }
}

pub(crate) fn sha256_bytes(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    let digest = hasher.finalize();
    let mut out = String::with_capacity(64);
    for byte in digest {
        out.push_str(&format!("{byte:02x}"));
    }
    out
}

pub(crate) fn sha256_file(path: &Path) -> Result<String, String> {
    let bytes =
        fs::read(path).map_err(|err| format!("failed to read {}: {err}", path.display()))?;
    Ok(sha256_bytes(&bytes))
}

pub(crate) fn run_checked(cmd: &mut Command, label: &str) -> Result<String, String> {
    let output = cmd
        .output()
        .map_err(|err| format!("{label}: failed to spawn command: {err}"))?;
    if !output.status.success() {
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "{label} failed with status {}\n--- stdout ---\n{stdout}\n--- stderr ---\n{stderr}",
            output.status
        ));
    }
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

fn run_checked_combined(cmd: &mut Command, label: &str) -> Result<String, String> {
    let output = cmd
        .output()
        .map_err(|err| format!("{label}: failed to spawn command: {err}"))?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    if !output.status.success() {
        return Err(format!(
            "{label} failed with status {}\n--- stdout ---\n{stdout}\n--- stderr ---\n{stderr}",
            output.status
        ));
    }
    Ok(format!("{stdout}\n{stderr}"))
}

fn find_executable(path_env: &str, name: &str) -> Option<PathBuf> {
    for dir in env::split_paths(path_env) {
        let cand = dir.join(name);
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

/// How the gate's cargo builds run on the CI host: the linker (`mold`, else `ld.lld`, on Linux)
/// and no compiler wrapper. Never touches Charon/Aeneas extraction (`extract_crate_to` clears
/// `RUSTC_WRAPPER` and `RUSTFLAGS` itself). The same `RUSTFLAGS` go to `clippy`, `nextest` and
/// `build`, so Cargo never invalidates a fingerprint between them.
///
/// No `RUSTC_WRAPPER`, and in particular no sccache: sccache hands rustc's output back to cargo
/// only when the compile has finished, so cargo learns a library's metadata (`.rmeta`) at the end
/// of its codegen instead of at the end of its frontend, and every crate that depends on it waits
/// for the whole compile. In the gates of 255dad8b and 04136370 no unit had a metadata time and
/// `latent` started at exactly `reading`'s end (0.82 + 101.56 = 102.38 s), while sccache's hit
/// rate across a gate was 0: cargo's own fingerprints in one warm target already skip every unit
/// whose inputs did not change, and every unit whose inputs did change misses in any cache.
struct CiAccel {
    linux_linker: Option<&'static str>,
}

impl CiAccel {
    fn detect(paths: &Paths) -> Self {
        let no_lld = matches!(env::var("SEMARB_NO_LLD").as_deref(), Ok("1" | "true"));
        let existing_rf = match env::var("RUSTFLAGS") {
            Ok(v) if !v.is_empty() => Some(v),
            Ok(_) | Err(_) => None,
        };
        let has_custom_linker = existing_rf
            .as_deref()
            .is_some_and(|rf| bytes_contain(rf.as_bytes(), b"-fuse-ld="));
        let linux_linker = if cfg!(target_os = "linux") && !no_lld && !has_custom_linker {
            if find_executable(&paths.path_env, "mold").is_some() {
                Some("mold")
            } else if find_executable(&paths.path_env, "ld.lld").is_some() {
                Some("lld")
            } else {
                None
            }
        } else {
            None
        };
        Self { linux_linker }
    }

    fn apply(&self, cmd: &mut Command) {
        if let Some(linker) = self.linux_linker {
            let arg = format!("-C link-arg=-fuse-ld={linker}");
            let joined = match env::var("RUSTFLAGS") {
                Ok(v) if !v.trim().is_empty() => format!("{v} {arg}"),
                Ok(_) | Err(_) => arg,
            };
            cmd.env("RUSTFLAGS", joined);
        }
        cmd.env_remove("RUSTC_WRAPPER");
    }

    fn summary_json(&self) -> Value {
        json!({
            "rustc_wrapper": Value::Null,
            "nextest": true,
            "linux_linker": self.linux_linker,
            "linux_lld": self.linux_linker.is_some(),
            "exact_codegen_units": 1,
            "workspace_codegen_units": 16
        })
    }
}

/// Whether `output` shows the test named `test_name` passing, under cargo test (`test PATH ... ok`)
/// or nextest (`PASS [ t] (i/n) BINARY PATH`). A test's path is its name, or its name under the
/// module it sits in (`accounts::NAME` in a crate's one integration test binary): the path is cut
/// at `::` and its last segment compared whole.
pub(crate) fn test_output_passed_test(output: &str, test_name: &str) -> bool {
    let named = |path: &str| path.rsplit("::").next() == Some(test_name);
    output.lines().any(|line| {
        let toks: Vec<&str> = line.split_whitespace().collect();
        match toks.as_slice() {
            ["test", path, "...", "ok"] => named(path),
            ["PASS", .., path] => named(path),
            [] | [_, ..] => false,
        }
    })
}

/// Every test source file a crate keeps in `tests/it/` is a module its `tests/it/main.rs`
/// declares, so none is left uncompiled and so unrun: cargo builds `tests/*.rs` and
/// `tests/*/main.rs` as test binaries and compiles any other file only through a `mod` that
/// names it.
fn verify_test_modules_declared(paths: &Paths) -> Result<Value, String> {
    let mut checked = BTreeMap::new();
    let entries = fs::read_dir(&paths.rust_dir)
        .map_err(|err| format!("failed to read {}: {err}", paths.rust_dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|err| format!("dir entry error: {err}"))?;
        let it = entry.path().join("tests").join("it");
        let main = it.join("main.rs");
        if !main.is_file() {
            continue;
        }
        let text = fs::read_to_string(&main)
            .map_err(|err| format!("failed to read {}: {err}", main.display()))?;
        let file = syn::parse_file(&text)
            .map_err(|err| format!("failed to parse {}: {err}", main.display()))?;
        let mut declared: BTreeSet<String> = BTreeSet::new();
        for item in &file.items {
            if let syn::Item::Mod(m) = item {
                if m.content.is_none() {
                    declared.insert(m.ident.to_string());
                }
            }
        }
        let mut undeclared = Vec::new();
        let files = fs::read_dir(&it).map_err(|err| format!("failed to read {}: {err}", it.display()))?;
        for f in files {
            let f = f.map_err(|err| format!("dir entry error: {err}"))?.path();
            if f.extension().is_some_and(|e| e == "rs") && f != main {
                let declared_here = match f.file_stem() {
                    Some(stem) => declared.contains(stem.to_string_lossy().as_ref()),
                    None => false,
                };
                if !declared_here {
                    undeclared.push(f.display().to_string());
                }
            } else if f.is_dir() {
                undeclared.push(format!("{} (a directory: keep helpers beside tests/it, as tests/common is)", f.display()));
            }
        }
        if !undeclared.is_empty() {
            undeclared.sort();
            return Err(format!(
                "test files no test binary compiles (declare each as a `mod` in {}):\n  - {}",
                main.display(),
                undeclared.join("\n  - ")
            ));
        }
        let crate_name = entry.file_name().to_string_lossy().into_owned();
        checked.insert(crate_name, declared.len());
    }
    Ok(json!({ "modules_declared": checked }))
}
/// Persistent per-stage Cargo cache root inside the active target directory so Charon, no-OS,
/// and in-tree controls keep warm dependency artifacts without colliding with the main workspace
/// build lock or leaving artifacts in source directories.
pub(crate) fn xtask_cache_dir(paths: &Paths, bucket: &str) -> PathBuf {
    let target = resolve_target_dir(&paths.rust_dir, env::var_os("CARGO_TARGET_DIR").as_deref());
    target.join("xtask-cache").join(bucket)
}

/// An exclusive advisory lock (`flock`) on `path`, created if absent, held until the returned
/// file is dropped. Every process that shares a receipt or Lake build directory (a gate, and the
/// CI runner's pre-warm of a queued change) takes it around the work that fills that directory,
/// so a second process waits for the first's result instead of redoing or interleaving it.
fn hold_exclusive(path: &Path) -> Result<fs::File, String> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .map_err(|err| format!("failed to create {}: {err}", parent.display()))?;
    }
    let file = fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(path)
        .map_err(|err| format!("failed to open lock {}: {err}", path.display()))?;
    file.lock()
        .map_err(|err| format!("failed to lock {}: {err}", path.display()))?;
    Ok(file)
}

/// Write `text` to `path` whole or not at all: a reader in another process sees the previous
/// receipt or the new one, never a torn one.
fn write_atomic(path: &Path, text: &str) -> Result<(), String> {
    let tmp = PathBuf::from(format!("{}.tmp.{}", path.display(), std::process::id()));
    fs::write(&tmp, text).map_err(|err| format!("failed to write {}: {err}", tmp.display()))?;
    fs::rename(&tmp, path).map_err(|err| {
        format!(
            "failed to rename {} to {}: {err}",
            tmp.display(),
            path.display()
        )
    })
}

fn xtask_receipt_dir(paths: &Paths, bucket: &str) -> PathBuf {
    match env::var_os("SEMARB_XTASK_RECEIPT_DIR") {
        Some(raw) if !raw.is_empty() => PathBuf::from(raw).join(bucket),
        Some(_) | None => xtask_cache_dir(paths, "receipts").join(bucket),
    }
}

fn xtask_clippy_dir(paths: &Paths) -> PathBuf {
    match env::var_os("SEMARB_XTASK_CLIPPY_DIR") {
        Some(raw) if !raw.is_empty() => PathBuf::from(raw),
        Some(_) | None => xtask_cache_dir(paths, "clippy-target"),
    }
}

fn lean_num_threads() -> String {
    match env::var("SEMARB_LEAN_THREADS") {
        Ok(val) if !val.is_empty() => val,
        Ok(_) | Err(_) => {
            let cores = match thread::available_parallelism() {
                Ok(n) => n.get(),
                Err(_) => 2,
            };
            // Scale Lean elaboration with host parallelism while bounding memory on large hosts.
            let threads = if cores >= 16 {
                16
            } else if cores >= 2 {
                cores
            } else {
                1
            };
            threads.to_string()
        }
    }
}

fn collect_lean_disk_modules_in(
    dir: &Path,
    root: &Path,
    prefix: &str,
    out: &mut BTreeSet<String>,
) -> Result<(), String> {
    if !dir.is_dir() {
        return Ok(());
    }
    let entries = fs::read_dir(dir)
        .map_err(|err| format!("failed to read Lean directory {}: {err}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|err| format!("Lean dir entry error: {err}"))?;
        let path = entry.path();
        if path.is_dir() {
            collect_lean_disk_modules_in(&path, root, prefix, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("lean") {
            let rel = path
                .strip_prefix(root)
                .map_err(|err| format!("strip_prefix error: {err}"))?;
            let stem = rel.with_extension("");
            let mut parts = vec![prefix.to_owned()];
            for comp in stem.components() {
                parts.push(comp.as_os_str().to_string_lossy().into_owned());
            }
            out.insert(parts.join("."));
        }
    }
    Ok(())
}

/// Walk `lean/{SemArb,S1,PortChecks,Exact}` on disk (<1ms) to enumerate every local `.lean` module.
fn collect_lean_disk_modules(lean_dir: &Path) -> Result<BTreeSet<String>, String> {
    let mut mods = BTreeSet::new();
    for dir_name in ["SemArb", "S1", "PortChecks", "Exact"] {
        let root = lean_dir.join(dir_name);
        collect_lean_disk_modules_in(&root, &root, dir_name, &mut mods)?;
    }
    Ok(mods)
}

/// A unit of one of a workspace's own packages in the release build cargo resolves there, with
/// the two settings of its profile the proofs are of and a deterministic fingerprint of every
/// Cargo unit setting affecting compilation.
#[derive(Debug, Clone, PartialEq, Eq)]
struct ReleaseUnit {
    package: String,
    target: String,
    is_lib: bool,
    overflow_checks: Option<bool>,
    codegen_units: Option<u64>,
    unit_fingerprint: String,
}

impl ReleaseUnit {
    /// Every workspace unit enforces `overflow-checks = true`; `exact` (the extracted formal
    /// kernel) additionally enforces `codegen-units = 1` so Charon+Aeneas extraction matches the
    /// single-CGU shipping binary.
    fn is_pinned(&self) -> bool {
        if self.package == "exact" {
            self.overflow_checks == Some(true) && self.codegen_units == Some(1)
        } else {
            self.overflow_checks == Some(true)
        }
    }
}

fn json_field_str(val: Option<&Value>) -> String {
    match val {
        Some(v) => v.to_string(),
        None => "null".to_owned(),
    }
}

/// The units of a workspace's own packages in its release build, as cargo resolves it
/// (`cargo build --release --unit-graph`): the profile each unit is in fact built with, from the
/// manifest and from everything that can override it. Nothing is compiled.
fn release_units(paths: &Paths, dir: &Path, _scratch: &Path) -> Result<Vec<ReleaseUnit>, String> {
    let mut members: BTreeMap<String, String> = BTreeMap::new();
    for pkg in workspace_packages(paths, dir)? {
        let id = pkg.get("id").and_then(Value::as_str);
        let name = pkg.get("name").and_then(Value::as_str);
        match (id, name) {
            (Some(id), Some(name)) => {
                members.insert(id.to_owned(), name.to_owned());
            }
            (Some(_), None) | (None, Some(_)) | (None, None) => {
                return Err("cargo metadata: a package without an id or a name".to_owned());
            }
        }
    }
    let mut graph_cmd = Command::new(&paths.cargo_bin);
    graph_cmd
        .current_dir(dir)
        .env("PATH", &paths.path_env)
        .env("CARGO_TARGET_DIR", xtask_cache_dir(paths, "unit-graph"))
        .args([
            "build",
            "--workspace",
            "--release",
            "--locked",
            "--offline",
            "-Z",
            "unstable-options",
            "--unit-graph",
        ]);
    let raw = run_checked(&mut graph_cmd, "cargo build --release --unit-graph")?;
    let graph: Value = serde_json::from_str(&raw)
        .map_err(|err| format!("failed to parse cargo's unit graph: {err}"))?;
    let Some(units) = graph.get("units").and_then(Value::as_array) else {
        return Err("cargo's unit graph has no `units` array".to_owned());
    };
    let mut found = Vec::new();
    for unit in units {
        let Some(id) = unit.get("pkg_id").and_then(Value::as_str) else {
            return Err("cargo's unit graph has a unit with no `pkg_id`".to_owned());
        };
        let Some(package) = members.get(id) else {
            continue;
        };
        let Some(target) = unit.pointer("/target/name").and_then(Value::as_str) else {
            return Err(format!(
                "cargo's unit graph has a unit of `{package}` with no target"
            ));
        };
        if unit.get("mode").and_then(Value::as_str) == Some("run-custom-build") {
            continue;
        }
        let is_lib = match unit.pointer("/target/kind").and_then(Value::as_array) {
            Some(kinds) => kinds.iter().any(|k| k.as_str() == Some("lib")),
            None => false,
        };
        let dep_count = match unit.get("dependencies").and_then(Value::as_array) {
            Some(arr) => arr.len(),
            None => 0,
        };
        let unit_fingerprint = format!(
            "edition={}|features={}|deps={}|opt={}|debuginfo={}|split_debuginfo={}|strip={}|debug_assertions={}|overflow_checks={}|lto={}|panic={}|incremental={}|codegen_units={}|rpath={}",
            json_field_str(unit.pointer("/target/edition")),
            json_field_str(unit.get("features")),
            dep_count,
            json_field_str(unit.pointer("/profile/opt_level")),
            json_field_str(unit.pointer("/profile/debuginfo")),
            json_field_str(unit.pointer("/profile/split_debuginfo")),
            json_field_str(unit.pointer("/profile/strip")),
            json_field_str(unit.pointer("/profile/debug_assertions")),
            json_field_str(unit.pointer("/profile/overflow_checks")),
            json_field_str(unit.pointer("/profile/lto")),
            json_field_str(unit.pointer("/profile/panic")),
            json_field_str(unit.pointer("/profile/incremental")),
            json_field_str(unit.pointer("/profile/codegen_units")),
            json_field_str(unit.pointer("/profile/rpath")),
        );
        found.push(ReleaseUnit {
            package: package.clone(),
            target: target.to_owned(),
            is_lib,
            overflow_checks: unit
                .pointer("/profile/overflow_checks")
                .and_then(Value::as_bool),
            codegen_units: unit
                .pointer("/profile/codegen_units")
                .and_then(Value::as_u64),
            unit_fingerprint,
        });
    }
    Ok(found)
}

/// The release configuration the proofs are of (`overflow-checks = true`, `codegen-units = 1`)
/// is the one cargo resolves for every unit of the workspace's own packages, `exact` among them.
/// Returns both the structured JSON summary and `exact`'s deterministic resolved lib unit
/// fingerprint for content-addressed extraction/no-OS receipts.
fn release_profile_held(paths: &Paths, scratch: &Path) -> Result<(Value, String), String> {
    let units = release_units(paths, &paths.rust_dir, scratch)?;
    let Some(exact_lib) = units
        .iter()
        .find(|unit| unit.package == "exact" && unit.is_lib)
    else {
        return Err(
            "release profile: the graph read has no lib unit of `exact`, so nothing was held"
                .to_owned(),
        );
    };
    let unpinned: Vec<&ReleaseUnit> = units.iter().filter(|unit| !unit.is_pinned()).collect();
    if !unpinned.is_empty() {
        return Err(format!(
            "release profile: these units violate overflow-checks=true (and codegen-units=1 for exact): {unpinned:?}"
        ));
    }
    let ctrl_dir = paths
        .rust_dir
        .join("xtask")
        .join("controls")
        .join("forbidden_edge");
    let ctrl_units = release_units(paths, &ctrl_dir, scratch)?;
    let default_seen = ctrl_units
        .iter()
        .any(|unit| unit.package == "exact" && unit.overflow_checks == Some(false));
    if !default_seen {
        return Err(format!(
            "control failure: a workspace with cargo's default release profile was not read as \
             building `exact` without overflow checks: {ctrl_units:?}"
        ));
    }
    Ok((
        json!({
            "overflow_checks": true,
            "codegen_units": 1,
            "exact_codegen_units": 1,
            "workspace_codegen_units": 16,
            "units_held": units.len(),
            "default_profile_refused": true
        }),
        exact_lib.unit_fingerprint.clone(),
    ))
}

fn verify_release_profile_pin(paths: &Paths) -> Result<Value, String> {
    let scratch = env::temp_dir().join(format!("semarb-xtask-profile-{}", std::process::id()));
    if scratch.exists() {
        let _ = fs::remove_dir_all(&scratch);
    }
    fs::create_dir_all(&scratch).map_err(|err| format!("failed to create scratch dir: {err}"))?;
    let held = release_profile_held(paths, &scratch).map(|(val, _)| val);
    let _ = fs::remove_dir_all(&scratch);
    held
}

/// The packages of the workspace rooted at `dir`, as `cargo metadata --no-deps` lists them.
fn workspace_packages(paths: &Paths, dir: &Path) -> Result<Vec<Value>, String> {
    let mut meta_cmd = Command::new(&paths.cargo_bin);
    meta_cmd
        .current_dir(dir)
        .env("PATH", &paths.path_env)
        .args([
            "metadata",
            "--no-deps",
            "--offline",
            "--format-version",
            "1",
        ]);
    let raw = run_checked(&mut meta_cmd, "cargo metadata")?;
    let parsed: Value = serde_json::from_str(&raw)
        .map_err(|err| format!("failed to parse cargo metadata JSON: {err}"))?;
    match parsed.get("packages").and_then(Value::as_array) {
        Some(arr) => Ok(arr.clone()),
        None => Err("cargo metadata missing `packages` array".to_owned()),
    }
}

/// What the crate-graph audit refuses a workspace for.
#[derive(Debug, PartialEq, Eq)]
struct GraphRefusal {
    /// The edges among the workspace's own crates that are not the table's, each from and to.
    unauthorized: BTreeSet<(String, String)>,
    /// What `exact` depends on, which is to be nothing.
    exact_depends_on: BTreeSet<String>,
}

impl fmt::Display for GraphRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "crate-graph §6.6 audit failed:")?;
        for to in &self.exact_depends_on {
            write!(f, "\n  `exact` has forbidden normal dependency `{to}`")?;
        }
        for (from, to) in &self.unauthorized {
            write!(
                f,
                "\n  unauthorized workspace edge `{from} -> {to}` (not in §5 positive allowlist)"
            )?;
        }
        Ok(())
    }
}

/// External networking/TLS/async-socket crates strictly forbidden inside pure/decision crates.
const FORBIDDEN_NETWORK_CRATES: &[&str] = &[
    "reqwest",
    "tokio",
    "tungstenite",
    "hyper",
    "ureq",
    "surf",
    "async-std",
    "smol",
    "rustls",
];

/// Workspace crates that must remain strictly network/socket-free (only `wire` and `capture`
/// may touch sockets/TLS/HTTP).
const NON_NETWORK_CRATES: &[&str] = &[
    "exact", "proposer", "view", "desk", "latent", "reading", "codec", "intake", "tape",
];

/// Hold a workspace's packages to `ALLOWED_WORKSPACE_EDGES`: every normal or build dependency of
/// one of its crates on another is an edge of the table, `exact` has no normal/build dependency at
/// all, and non-network pure/decision crates have zero external network/socket crate dependencies.
fn audit_crate_graph(packages: &[Value]) -> Result<Value, GraphRefusal> {
    let mut workspace_crates: BTreeSet<String> = BTreeSet::new();
    for pkg in packages {
        if let Some(name) = pkg.get("name").and_then(Value::as_str) {
            workspace_crates.insert(name.to_owned());
        }
    }

    let allowed: BTreeSet<(&str, &str)> = ALLOWED_WORKSPACE_EDGES.iter().copied().collect();
    let mut observed_edges: BTreeSet<String> = BTreeSet::new();
    let mut refusal = GraphRefusal {
        unauthorized: BTreeSet::new(),
        exact_depends_on: BTreeSet::new(),
    };

    for pkg in packages {
        let from = match pkg.get("name").and_then(Value::as_str) {
            Some(name) => name,
            None => continue,
        };
        let deps = match pkg.get("dependencies").and_then(Value::as_array) {
            Some(arr) => arr,
            None => continue,
        };
        for dep in deps {
            let is_normal_or_build = match dep.get("kind") {
                None | Some(Value::Null) => true,
                Some(Value::String(k)) if k == "build" => true,
                Some(_) => false,
            };
            if !is_normal_or_build {
                continue;
            }
            let to = match dep.get("name").and_then(Value::as_str) {
                Some(name) => name,
                None => continue,
            };
            if from == "exact" {
                refusal.exact_depends_on.insert(to.to_owned());
                continue;
            }
            if NON_NETWORK_CRATES.contains(&from) && FORBIDDEN_NETWORK_CRATES.contains(&to) {
                refusal
                    .unauthorized
                    .insert((from.to_owned(), to.to_owned()));
                continue;
            }
            if workspace_crates.contains(to) {
                observed_edges.insert(format!("{from} -> {to}"));
                if !allowed.contains(&(from, to)) {
                    refusal
                        .unauthorized
                        .insert((from.to_owned(), to.to_owned()));
                }
            }
        }
    }

    if !refusal.unauthorized.is_empty() || !refusal.exact_depends_on.is_empty() {
        return Err(refusal);
    }

    Ok(json!({
        "workspace_crates": workspace_crates.into_iter().collect::<Vec<_>>(),
        "internal_edges": observed_edges.into_iter().collect::<Vec<_>>(),
        "exact_normal_dependencies": 0
    }))
}

/// Gate, section 6.6: the workspace's own graph is the table's, and each control's is not. A
/// control (`GRAPH_CONTROLS`) is a workspace whose crates break the table's cannot-clauses, and
/// the audit has to refuse it for exactly the edges it breaks them by.
fn verify_workspace_crate_graph(paths: &Paths) -> Result<Value, String> {
    let packages = workspace_packages(paths, &paths.rust_dir)?;
    let has_kernel = packages
        .iter()
        .any(|pkg| pkg.get("name").and_then(Value::as_str) == Some("exact"));
    if !has_kernel {
        return Err(
            "crate-graph audit: the workspace read has no `exact`, so nothing was held".to_owned(),
        );
    }
    let graph = audit_crate_graph(&packages).map_err(|refusal| refusal.to_string())?;
    let mut refused = 0usize;
    for control in GRAPH_CONTROLS {
        let ctrl_dir = paths
            .rust_dir
            .join("xtask")
            .join("controls")
            .join(control.directory);
        let refusal = match audit_crate_graph(&workspace_packages(paths, &ctrl_dir)?) {
            Ok(_) => {
                return Err(format!(
                    "control failure: `{}` passed the crate-graph audit",
                    control.directory
                ));
            }
            Err(refusal) => refusal,
        };
        let expected = GraphRefusal {
            unauthorized: control
                .unauthorized
                .iter()
                .map(|(from, to)| ((*from).to_owned(), (*to).to_owned()))
                .collect(),
            exact_depends_on: control
                .exact_depends_on
                .iter()
                .map(|to| (*to).to_owned())
                .collect(),
        };
        if refusal != expected {
            return Err(format!(
                "control failure: `{}` was not refused for exactly its forbidden edges:\n{refusal}",
                control.directory
            ));
        }
        refused += control.unauthorized.len() + control.exact_depends_on.len();
    }
    Ok(json!({
        "workspace": graph,
        "forbidden_edges_refused": refused
    }))
}

fn cmd_check_graph_noos(paths: &Paths) -> Result<(), String> {
    let release_profile = verify_release_profile_pin(paths)?;
    let scratch = env::temp_dir().join(format!("semarb-xtask-noos-{}", std::process::id()));
    if scratch.exists() {
        let _ = fs::remove_dir_all(&scratch);
    }
    fs::create_dir_all(&scratch).map_err(|err| format!("failed to create scratch dir: {err}"))?;
    let no_os_res = verify_exact_no_os_build(paths, &scratch);
    let _ = fs::remove_dir_all(&scratch);
    let no_os = no_os_res?;
    let graph = verify_workspace_crate_graph(paths)?;
    println!(
        "{}",
        serde_json::to_string_pretty(&json!({
            "action": "check-graph-noos",
            "release_profile": release_profile,
            "no_os_build": no_os,
            "crate_graph": graph,
        }))
        .map_err(|err| format!("json error: {err}"))?
    );
    Ok(())
}

fn resolve_target_dir(rust_dir: &Path, cargo_target_dir: Option<&std::ffi::OsStr>) -> PathBuf {
    match cargo_target_dir {
        Some(raw) if !raw.is_empty() => {
            let p = PathBuf::from(raw);
            if p.is_absolute() {
                p
            } else {
                rust_dir.join(p)
            }
        }
        Some(_) | None => rust_dir.join("target"),
    }
}

/// `cargo` run at a lower CPU priority than the gate's other lanes (`nice -n 10`): for a lane that
/// finishes well before the test lane, so that the test lane, the gate's critical path, gets the
/// CPUs it can use. Priority changes only when a lane runs, never what it builds or checks.
fn yielding_cargo(paths: &Paths) -> Command {
    let mut cmd = Command::new("nice");
    cmd.args(["-n", "10"]).arg(&paths.cargo_bin);
    cmd
}

/// The shipping binaries, built in the release target the test build has just filled. Every unit
/// of `cargo build --workspace --exclude xtask --bins --release` is a unit of the test build, with
/// the same features and profile (406 of its 547 at 04136370, by `--unit-graph`), so this build
/// compiles nothing new: the binaries it hashes are the ones the tests ran against. `xtask` is
/// left out: its `sha2 = "0.11"` turns on `typenum/const-generics` for the whole graph it is
/// resolved with, which forked every crate above `typenum` into a second build.
fn build_release_binaries(
    paths: &Paths,
    accel: &CiAccel,
    build_jobs: &str,
) -> Result<Value, String> {
    let mut cmd = Command::new(&paths.cargo_bin);
    cmd.current_dir(&paths.rust_dir)
        .env("PATH", &paths.path_env)
        .env("CARGO_INCREMENTAL", "0")
        .env("CARGO_BUILD_JOBS", build_jobs)
        .args([
            "build",
            "--workspace",
            "--exclude",
            "xtask",
            "--bins",
            "--locked",
            "--offline",
            "--release",
            "--timings",
        ]);
    accel.apply(&mut cmd);
    run_checked(&mut cmd, "release build capture and desk")?;
    let target_dir =
        resolve_target_dir(&paths.rust_dir, env::var_os("CARGO_TARGET_DIR").as_deref());
    let release_dir = target_dir.join("release");
    let metadata = run_checked(
        Command::new(&paths.cargo_bin)
            .current_dir(&paths.rust_dir)
            .args(["metadata", "--format-version", "1", "--no-deps", "--locked", "--offline"]),
        "release product metadata",
    )?;
    let packages: Value = serde_json::from_str(&metadata).map_err(|err| err.to_string())?;
    let mut executables = BTreeMap::new();
    for package in packages["packages"].as_array().ok_or("missing packages")? {
        if package["name"] == "xtask" {
            continue;
        }
        for target in package["targets"].as_array().ok_or("missing targets")? {
            if target["kind"] == json!(["bin"]) {
                let name = target["name"].as_str().ok_or("unnamed executable")?;
                executables.insert(name, sha256_file(&release_dir.join(name))?);
            }
        }
    }
    Ok(json!({
        "executables": executables,
        "capture_sha256": sha256_file(&release_dir.join("capture"))?,
        "desk_sha256": sha256_file(&release_dir.join("desk"))?,
        "semarb_sha256": sha256_file(&release_dir.join("semarb"))?,
        "supervisor_sha256": sha256_file(&paths.repo_root.join("deploy/start_capture.py"))?,
    }))
}

fn cmd_extract(paths: &Paths) -> Result<(), String> {
    let release_profile = verify_release_profile_pin(paths)?;
    let dest = paths.lean_dir.join("Exact");
    let scratch = env::temp_dir().join(format!("semarb-xtask-extract-{}", std::process::id()));
    extract_crate_to(
        paths,
        &paths.rust_dir,
        "exact",
        &["-p", "exact", "--lib", "--locked", "--offline"],
        &scratch,
        Some("charon-exact"),
    )?;
    let audit = audit_extracted_lean(&scratch).map_err(|refusal| refusal.to_string())?;
    fs::create_dir_all(&dest)
        .map_err(|err| format!("failed to create {}: {err}", dest.display()))?;
    fs::copy(scratch.join("Types.lean"), dest.join("Types.lean"))
        .map_err(|err| format!("failed to copy Types.lean: {err}"))?;
    fs::copy(scratch.join("Funs.lean"), dest.join("Funs.lean"))
        .map_err(|err| format!("failed to copy Funs.lean: {err}"))?;
    let _ = fs::remove_dir_all(&scratch);
    println!(
        "{}",
        serde_json::to_string_pretty(&json!({
            "action": "extract",
            "release_profile": release_profile,
            "dest": dest.display().to_string(),
            "types_sha256": audit.types_sha256,
            "funs_sha256": audit.funs_sha256,
            "approved_external_symbols": audit.external_symbols.len(),
        }))
        .map_err(|err| format!("json error: {err}"))?
    );
    Ok(())
}

fn cmd_gate(
    paths: &Paths,
    skip_lean: bool,
    skip_repro_build: bool,
    skip_controls: bool,
) -> Result<(), String> {
    let scratch = env::temp_dir().join(format!("semarb-xtask-gate-{}", std::process::id()));
    if scratch.exists() {
        let _ = fs::remove_dir_all(&scratch);
    }
    fs::create_dir_all(&scratch).map_err(|err| format!("failed to create scratch dir: {err}"))?;

    let result = cmd_gate_inner(paths, &scratch, skip_lean, skip_repro_build, skip_controls);
    let _ = fs::remove_dir_all(&scratch);
    result
}

const ROADMAP_LOCK_SHA256: &str =
    "42dafe9da855924eaa417d661ebfca5516e20e1a9070886c780ec4d5f8ca6e42";

const TRACK_ITEM_IDS: &[&str] = &[
    "B1", "B2", "B3", "C1", "C2", "C3", "D1", "D2", "D3", "D4", "E1", "E2", "E3", "F1", "F2",
];

fn line_matches_prefix(line: &str, prefix: &str) -> bool {
    let lb = line.as_bytes();
    let pb = prefix.as_bytes();
    lb.len() >= pb.len() && &lb[..pb.len()] == pb
}

struct ParsedRoadmapCheckbox {
    id: String,
    checked: bool,
}

fn parse_roadmap_checkboxes(roadmap_text: &str) -> Result<Vec<ParsedRoadmapCheckbox>, String> {
    let lines: Vec<&str> = roadmap_text.split_inclusive('\n').collect();
    let mut start = None;
    for (idx, line) in lines.iter().enumerate() {
        if line_matches_prefix(line, "## Track B") {
            start = Some(idx);
            break;
        }
    }
    let Some(mut i) = start else {
        return Err("missing `## Track B` section header in docs/ROADMAP.md".to_owned());
    };

    let mut out = Vec::new();
    while i < lines.len() {
        let line = lines[i];
        let unchecked = line_matches_prefix(line, "- [ ] **");
        let checked = line_matches_prefix(line, "- [x] **");
        if unchecked || checked {
            let rest = &line["- [ ] ".len()..];
            let mut dot_pos = None;
            for (pos, b) in rest.bytes().enumerate() {
                if b == b'.' {
                    dot_pos = Some(pos);
                    break;
                }
            }
            let Some(dot) = dot_pos else {
                return Err(format!("malformed roadmap item header: {line}"));
            };
            if dot < 2 || &rest.as_bytes()[..2] != b"**" {
                return Err(format!("malformed bold roadmap item header: {line}"));
            }
            out.push(ParsedRoadmapCheckbox {
                id: rest[2..dot].to_owned(),
                checked,
            });
        }
        i += 1;
    }
    Ok(out)
}

fn bytes_contain(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() {
        return true;
    }
    if haystack.len() < needle.len() {
        return false;
    }
    haystack.windows(needle.len()).any(|w| w == needle)
}

fn required_acceptance_tests(item_id: &str) -> &'static [(&'static str, &'static str)] {
    match item_id {
        "B1" => &[("codec", "acceptance_b1"), ("capture", "acceptance_b1")],
        "B2" => &[("intake", "acceptance_b2")],
        "B3" => &[("capture", "acceptance_b3")],
        "C1" => &[("exact", "acceptance_c1"), ("proposer", "acceptance_c1")],
        "C2" => &[("proposer", "acceptance_c2_soplex")],
        "C3" => &[("capture", "acceptance_c3_drill")],
        "D1" => &[("reading", "acceptance_d1")],
        "D2" => &[("reading", "acceptance_d2")],
        "D3" => &[("reading", "acceptance_d3")],
        "D4" => &[("reading", "acceptance_d4")],
        "E1" => &[("latent", "acceptance_e1")],
        "E2" => &[("latent", "acceptance_e2")],
        _ => &[],
    }
}

fn check_roadmap_item_gate(
    item_id: &str,
    paths: &Paths,
    execute_tests: bool,
) -> Result<(), Vec<String>> {
    let mut unmet = Vec::new();
    let root = &paths.repo_root;

    if item_id == "C2" {
        // Structural Cargo metadata check (zero substring proxies).
        let meta_out = Command::new(&paths.cargo_bin)
            .current_dir(&paths.rust_dir)
            .env("PATH", &paths.path_env)
            .args(["metadata", "--format-version=1", "--no-deps", "--locked", "--offline"])
            .output();
        match meta_out {
            Ok(out) if out.status.success() => {
                if let Ok(val) = serde_json::from_slice::<Value>(&out.stdout) {
                    let mut has_proposer = false;
                    let mut reading_default_features = false;
                    if let Some(pkgs) = val["packages"].as_array() {
                        for pkg in pkgs {
                            if pkg["name"].as_str() == Some("desk") {
                                if let Some(deps) = pkg["dependencies"].as_array() {
                                    for d in deps {
                                        if d["kind"].is_null() {
                                            match d["name"].as_str() {
                                                Some("proposer") => has_proposer = true,
                                                Some("reading") => {
                                                    reading_default_features =
                                                        d["uses_default_features"].as_bool()
                                                            == Some(true);
                                                }
                                                _ => {}
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if !has_proposer {
                        unmet.push("desk missing normal dependency on `proposer`".to_owned());
                    }
                    if !reading_default_features {
                        unmet.push(
                            "desk disables `reading` default features (GLiNER2.5 encoder off)"
                                .to_owned(),
                        );
                    }
                } else {
                    unmet.push("failed to parse `cargo metadata` JSON for C2 check".to_owned());
                }
            }
            _ => unmet.push("`cargo metadata` failed during C2 check".to_owned()),
        }
    }

    if item_id == "C3" && !root.join("data/live_launch_receipt.json").is_file() {
        unmet.push("missing live --word launch receipt (data/live_launch_receipt.json)".to_owned());
    }

    if item_id == "F1" {
        let lean_acc = root.join("lean/SemArb/Realization/AcceptanceF1.lean");
        if !lean_acc.is_file() {
            unmet.push("missing lean/SemArb/Realization/AcceptanceF1.lean".to_owned());
        } else if execute_tests {
            let mut cmd = Command::new(&paths.lake_bin);
            cmd.current_dir(&paths.lean_dir)
                .env("PATH", &paths.path_env)
                .env_remove("CI")
                .args(["env", "lean"])
                .arg(&lean_acc);
            if let Err(err) = run_checked(&mut cmd, "AcceptanceF1.lean") {
                unmet.push(err);
            }
        }
        return if unmet.is_empty() { Ok(()) } else { Err(unmet) };
    }

    let targets = required_acceptance_tests(item_id);
    if targets.is_empty() {
        unmet.push(format!("no executable acceptance target registered for `{item_id}`"));
        return Err(unmet);
    }

    for &(crate_name, test_name) in targets {
        let test_file = root
            .join("rust")
            .join(crate_name)
            .join("tests")
            .join(format!("{test_name}.rs"));
        if !test_file.is_file() {
            unmet.push(format!(
                "missing executable acceptance test `rust/{crate_name}/tests/{test_name}.rs`"
            ));
            continue;
        }
        if execute_tests {
            let mut cmd = Command::new(&paths.cargo_bin);
            cmd.current_dir(&paths.rust_dir)
                .env("PATH", &paths.path_env)
                .env("CARGO_INCREMENTAL", "0")
                .args([
                    "test",
                    "--release",
                    "--locked",
                    "--offline",
                    "-p",
                    crate_name,
                    "--test",
                    test_name,
                ]);
            match run_checked(&mut cmd, &format!("{crate_name}::{test_name}")) {
                Ok(stdout) => {
                    if bytes_contain(stdout.as_bytes(), b"0 passed; 0 failed;") {
                        unmet.push(format!(
                            "acceptance test `{crate_name}::{test_name}` executed 0 tests"
                        ));
                    }
                }
                Err(err) => unmet.push(err),
            }
        }
    }

    if unmet.is_empty() {
        Ok(())
    } else {
        Err(unmet)
    }
}

fn verify_roadmap_lock(paths: &Paths, execute_tests: bool) -> Result<Value, String> {
    let repo_root = &paths.repo_root;
    let lock_path = repo_root.join("docs/roadmap.lock.json");
    let acceptance_path = repo_root.join("docs/ACCEPTANCE.md");
    let roadmap_path = repo_root.join("docs/ROADMAP.md");

    let lock_bytes = fs::read(&lock_path)
        .map_err(|err| format!("failed to read {}: {err}", lock_path.display()))?;
    let lock_sha = sha256_bytes(&lock_bytes);
    if lock_sha != ROADMAP_LOCK_SHA256 {
        return Err(format!(
            "docs/roadmap.lock.json sha256 mismatch: expected {ROADMAP_LOCK_SHA256}, got {lock_sha}"
        ));
    }
    let lock_val: Value = serde_json::from_slice(&lock_bytes)
        .map_err(|err| format!("parse roadmap.lock.json: {err}"))?;
    let locked_doc = lock_val["locked_document"]
        .as_str()
        .ok_or_else(|| "roadmap.lock.json missing locked_document".to_owned())?;
    if locked_doc != "docs/ACCEPTANCE.md" {
        return Err(format!("roadmap.lock.json unexpected locked_document `{locked_doc}`"));
    }
    let expected_full_sha = lock_val["full_document_sha256"]
        .as_str()
        .ok_or_else(|| "roadmap.lock.json missing full_document_sha256".to_owned())?;
    let locked_sections = lock_val["locked_sections"]
        .as_array()
        .ok_or_else(|| "roadmap.lock.json missing locked_sections".to_owned())?;

    let acceptance_bytes = fs::read(&acceptance_path)
        .map_err(|err| format!("failed to read {}: {err}", acceptance_path.display()))?;
    let actual_full_sha = sha256_bytes(&acceptance_bytes);
    if actual_full_sha != expected_full_sha {
        return Err(format!(
            "docs/ACCEPTANCE.md sha256 mismatch: expected {expected_full_sha}, got {actual_full_sha}"
        ));
    }
    let acceptance_text = std::str::from_utf8(&acceptance_bytes)
        .map_err(|err| format!("docs/ACCEPTANCE.md invalid utf-8: {err}"))?;
    let acc_lines: Vec<&str> = acceptance_text.split_inclusive('\n').collect();

    let mut starts = Vec::with_capacity(locked_sections.len());
    let mut cursor = 0usize;
    for sec in locked_sections {
        let sec_id = sec["id"]
            .as_str()
            .ok_or_else(|| "roadmap.lock.json locked_section missing id".to_owned())?;
        let marker = sec["section_marker"]
            .as_str()
            .ok_or_else(|| format!("roadmap.lock.json section `{sec_id}` missing section_marker"))?;
        let mut found = None;
        for (idx, line) in acc_lines.iter().enumerate().skip(cursor) {
            if line_matches_prefix(line, marker) {
                found = Some(idx);
                break;
            }
        }
        let Some(pos) = found else {
            return Err(format!(
                "locked acceptance section `{sec_id}` marker `{marker}` missing or out of order"
            ));
        };
        starts.push(pos);
        cursor = pos + 1;
    }

    for (idx, sec) in locked_sections.iter().enumerate() {
        let sec_id = sec["id"]
            .as_str()
            .ok_or_else(|| "roadmap.lock.json locked_section missing id".to_owned())?;
        let exp_sha = sec["body_sha256"]
            .as_str()
            .ok_or_else(|| format!("roadmap.lock.json section `{sec_id}` missing body_sha256"))?;
        let start_idx = starts[idx];
        let end_idx = if idx + 1 < starts.len() {
            starts[idx + 1]
        } else {
            acc_lines.len()
        };
        let mut body = String::new();
        for line in &acc_lines[start_idx..end_idx] {
            body.push_str(line);
        }
        let act_sha = sha256_bytes(body.as_bytes());
        if act_sha != exp_sha {
            return Err(format!(
                "locked acceptance section modified for `{sec_id}`: expected sha256 {exp_sha}, got {act_sha}"
            ));
        }
    }

    let roadmap_text = fs::read_to_string(&roadmap_path)
        .map_err(|err| format!("failed to read {}: {err}", roadmap_path.display()))?;
    let roadmap_items = parse_roadmap_checkboxes(&roadmap_text)?;
    if roadmap_items.len() != TRACK_ITEM_IDS.len() {
        return Err(format!(
            "roadmap item count drifted: expected {}, got {}",
            TRACK_ITEM_IDS.len(),
            roadmap_items.len()
        ));
    }

    let mut checked_ids: Vec<String> = Vec::new();
    for (&exp_id, act) in TRACK_ITEM_IDS.iter().zip(roadmap_items.iter()) {
        if act.id != exp_id {
            return Err(format!(
                "roadmap item order drifted: expected `{exp_id}`, got `{}`",
                act.id
            ));
        }
        if act.checked {
            checked_ids.push(exp_id.to_owned());
            if let Err(reasons) = check_roadmap_item_gate(exp_id, paths, execute_tests) {
                return Err(format!(
                    "roadmap item `{exp_id}` marked [x] while acceptance unmet:\n  - {}",
                    reasons.join("\n  - ")
                ));
            }
        }
    }

    Ok(json!({
        "lock_sha256": lock_sha,
        "acceptance_sha256": actual_full_sha,
        "locked_sections": locked_sections.len(),
        "roadmap_items": roadmap_items.len(),
        "checked_items": checked_ids.len(),
        "checked_ids": checked_ids
    }))
}

/// Verify that Lean builds cleanly with bounded worker threads and that `Audit.lean` (compiled as
/// Lake default target `Audit`, trace-cached by Lake on unchanged `.lean` inputs) verified 100% of
/// disk modules with zero custom or non-standard axioms. If any `.lean` file on disk is missing
/// from `Audit`'s compiled module count or `.olean` outputs, falls back to direct `Audit.lean`
/// execution so no untracked `.lean` module can ever escape auditing.
fn run_lean_build_and_audit(paths: &Paths) -> Result<(String, u128, u128), String> {
    let audit_file = paths.lean_dir.join("Audit.lean");
    if !audit_file.exists() {
        return Err(format!(
            "missing required Lean axiom audit {}",
            audit_file.display()
        ));
    }
    // The build directory may be shared by digest (the CI runner links lean/.lake/build to one
    // directory per extracted model): one Lake build in it at a time, the audit included.
    let build_dir = paths.lean_dir.join(".lake").join("build");
    let lock_path = match fs::canonicalize(&build_dir) {
        Ok(real) => PathBuf::from(format!("{}.lock", real.display())),
        Err(_) => PathBuf::from(format!("{}.lock", build_dir.display())),
    };
    let _build_held = hold_exclusive(&lock_path)?;
    let threads = lean_num_threads();
    let t_build = Instant::now();
    let mut lake = Command::new(&paths.lake_bin);
    lake.current_dir(&paths.lean_dir)
        .env("PATH", &paths.path_env)
        .env("LEAN_NUM_THREADS", &threads)
        .env_remove("CI")
        .arg("build");
    let build_out = run_checked(&mut lake, "lake build (CI unset)")?;
    let lake_build_ms = t_build.elapsed().as_millis();

    let t_audit = Instant::now();
    let disk_mods = collect_lean_disk_modules(&paths.lean_dir)?;
    let olean_root = paths.lean_dir.join(".lake/build/lib/lean");
    let all_oleans_present = disk_mods.iter().all(|m| {
        let mut p = olean_root.clone();
        for part in m.split('.') {
            p.push(part);
        }
        p.set_extension("olean");
        p.is_file()
    });
    let expected_disk_marker = format!("(disk={}, missing=0)", disk_mods.len());
    let zero_axiom_marker = "Non-standard or custom axioms: 0 []";
    let trace_path = olean_root.join("Audit.trace");
    let audit_olean = olean_root.join("Audit.olean");
    let trace_has_markers = match fs::read_to_string(&trace_path) {
        Ok(trace_text) => {
            bytes_contain(trace_text.as_bytes(), expected_disk_marker.as_bytes())
                && bytes_contain(trace_text.as_bytes(), zero_axiom_marker.as_bytes())
        }
        Err(_) => false,
    };
    let out_has_markers = bytes_contain(build_out.as_bytes(), expected_disk_marker.as_bytes())
        && bytes_contain(build_out.as_bytes(), zero_axiom_marker.as_bytes());
    let trace_verified =
        audit_olean.is_file() && all_oleans_present && (out_has_markers || trace_has_markers);

    let status = if trace_verified {
        format!(
            "Audited modules: disk={} missing=0 | {zero_axiom_marker} (lake trace-verified)",
            disk_mods.len()
        )
    } else {
        let mut lean_audit = Command::new(&paths.lake_bin);
        lean_audit
            .current_dir(&paths.lean_dir)
            .env("PATH", &paths.path_env)
            .env("LEAN_NUM_THREADS", &threads)
            .env_remove("CI")
            .args(["env", "lean", "Audit.lean"]);
        run_checked(&mut lean_audit, "Audit.lean axiom audit")?
            .trim()
            .to_owned()
    };
    let lean_audit_ms = t_audit.elapsed().as_millis();
    Ok((status, lake_build_ms, lean_audit_ms))
}

fn verify_checked_acceptance_targets_ran(
    roadmap_lock_json: &Value,
    workspace_test_stdout: &str,
) -> Result<(), String> {
    let Some(ids) = roadmap_lock_json["checked_ids"].as_array() else {
        return Ok(());
    };
    for id_val in ids {
        let Some(item_id) = id_val.as_str() else {
            continue;
        };
        if item_id == "F1" {
            continue;
        }
        for &(crate_name, test_name) in required_acceptance_tests(item_id) {
            let cargo_marker = format!("Running tests/{test_name}.rs");
            let nextest_marker = format!("{crate_name}::{test_name}");
            if !bytes_contain(workspace_test_stdout.as_bytes(), cargo_marker.as_bytes())
                && !bytes_contain(workspace_test_stdout.as_bytes(), nextest_marker.as_bytes())
            {
                return Err(format!(
                    "checked roadmap item `{item_id}` required acceptance test `{crate_name}::{test_name}` did not execute in workspace test run"
                ));
            }
        }
    }
    Ok(())
}

fn hash_dir_files_into(dir: &Path, root: &Path, hasher: &mut Sha256) -> Result<(), String> {
    let mut paths: Vec<PathBuf> = Vec::new();
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
        let entries = fs::read_dir(dir)
            .map_err(|err| format!("failed to read {}: {err}", dir.display()))?;
        for entry in entries {
            let entry = entry.map_err(|err| format!("dir entry error: {err}"))?;
            let p = entry.path();
            if p.is_dir() {
                walk(&p, out)?;
            } else if p.is_file() {
                out.push(p);
            }
        }
        Ok(())
    }
    walk(dir, &mut paths)?;
    paths.sort();
    for p in paths {
        let rel = p
            .strip_prefix(root)
            .map_err(|err| format!("strip_prefix error: {err}"))?;
        let bytes = fs::read(&p).map_err(|err| format!("failed to read {}: {err}", p.display()))?;
        hasher.update(rel.to_string_lossy().as_bytes());
        hasher.update(b"\0");
        let len_u64 = u64::try_from(bytes.len())
            .map_err(|err| format!("file length overflow: {err}"))?;
        hasher.update(len_u64.to_le_bytes());
        hasher.update(&bytes);
    }
    Ok(())
}

fn hash_dir_sha256(dir: &Path, root: &Path) -> Result<String, String> {
    let mut hasher = Sha256::new();
    hash_dir_files_into(dir, root, &mut hasher)?;
    let digest = hasher.finalize();
    let mut hex = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(hex, "{b:02x}");
    }
    Ok(hex)
}

fn combine_named_digests(entries: &BTreeMap<String, String>) -> String {
    let mut hasher = Sha256::new();
    for (k, v) in entries {
        hasher.update(k.as_bytes());
        hasher.update(b"=");
        hasher.update(v.as_bytes());
        hasher.update(b"\n");
    }
    let digest = hasher.finalize();
    let mut hex = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(hex, "{b:02x}");
    }
    hex
}

fn named_input_digests(
    paths: &Paths,
    files: &[(&str, PathBuf)],
    dirs: &[(&str, PathBuf)],
    strings: &[(&str, &str)],
) -> Result<(String, BTreeMap<String, String>), String> {
    let mut map: BTreeMap<String, String> = BTreeMap::new();
    for (label, path) in files {
        map.insert((*label).to_owned(), sha256_file(path)?);
    }
    for (label, dir) in dirs {
        map.insert((*label).to_owned(), hash_dir_sha256(dir, &paths.repo_root)?);
    }
    for (label, value) in strings {
        map.insert((*label).to_owned(), sha256_bytes(value.as_bytes()));
    }
    let combined = combine_named_digests(&map);
    Ok((combined, map))
}

/// Cryptographic digest of every input that determines `exact`'s release Charon+Aeneas extraction:
/// `rust-toolchain.toml`, `exact/Cargo.toml`, `exact/src/**`, `exact`'s resolved Cargo release
/// unit (edition, features, deps, profile), `xtask/src/formal.rs` (allowlist & extraction harness),
/// `charon` binary, `aeneas` binary, and `rustc -vV`. Unrelated workspace members, `Cargo.lock`
/// entries of non-`exact` crates, and `ALLOWED_WORKSPACE_EDGES` edits in `main.rs` do not alter
/// `exact` (which has zero normal/build deps, enforced by `audit_crate_graph`) and never cause
/// spurious Charon+Aeneas re-extraction.
fn exact_extraction_input_digests(
    paths: &Paths,
    rustc_v: &str,
    exact_unit_fp: &str,
) -> Result<(String, BTreeMap<String, String>), String> {
    named_input_digests(
        paths,
        &[
            (
                "rust/rust-toolchain.toml",
                paths.rust_dir.join("rust-toolchain.toml"),
            ),
            (
                "rust/exact/Cargo.toml",
                paths.rust_dir.join("exact").join("Cargo.toml"),
            ),
            (
                "rust/xtask/src/formal.rs",
                paths.rust_dir.join("xtask").join("src").join("formal.rs"),
            ),
            ("bin/charon", paths.charon_bin()),
            ("bin/aeneas", paths.aeneas_bin()),
        ],
        &[("rust/exact/src", paths.rust_dir.join("exact").join("src"))],
        &[("rustc -vV", rustc_v), ("exact_release_unit", exact_unit_fp)],
    )
}

#[cfg(test)]
fn exact_extraction_input_sha256(
    paths: &Paths,
    rustc_v: &str,
    exact_unit_fp: &str,
) -> Result<String, String> {
    exact_extraction_input_digests(paths, rustc_v, exact_unit_fp).map(|(sha, _)| sha)
}

/// Cryptographic digest of every input that determines the `aarch64-unknown-none` no-OS check
/// (both `exact` positive build and `std_in_noos` negative control).
fn no_os_input_digests(
    paths: &Paths,
    rustc_v: &str,
    exact_unit_fp: &str,
) -> Result<(String, BTreeMap<String, String>), String> {
    named_input_digests(
        paths,
        &[
            (
                "rust/rust-toolchain.toml",
                paths.rust_dir.join("rust-toolchain.toml"),
            ),
            (
                "rust/exact/Cargo.toml",
                paths.rust_dir.join("exact").join("Cargo.toml"),
            ),
            (
                "rust/xtask/src/formal.rs",
                paths.rust_dir.join("xtask").join("src").join("formal.rs"),
            ),
        ],
        &[
            ("rust/exact/src", paths.rust_dir.join("exact").join("src")),
            (
                "rust/xtask/controls/std_in_noos",
                paths
                    .rust_dir
                    .join("xtask")
                    .join("controls")
                    .join("std_in_noos"),
            ),
        ],
        &[
            ("rustc -vV", rustc_v),
            ("target", NO_OS_TARGET),
            ("exact_release_unit", exact_unit_fp),
        ],
    )
}

/// Cryptographic digest of every input that determines the 3 in-tree Charon+Aeneas controls
/// (`unmodeled_external`, `signed_rem_divergence`, `release_cfg_probe`).
fn controls_input_digests(
    paths: &Paths,
    rustc_v: &str,
) -> Result<(String, BTreeMap<String, String>), String> {
    let ctrl = paths.rust_dir.join("xtask").join("controls");
    named_input_digests(
        paths,
        &[
            (
                "rust/rust-toolchain.toml",
                paths.rust_dir.join("rust-toolchain.toml"),
            ),
            (
                "rust/xtask/src/formal.rs",
                paths.rust_dir.join("xtask").join("src").join("formal.rs"),
            ),
            ("bin/charon", paths.charon_bin()),
            ("bin/aeneas", paths.aeneas_bin()),
        ],
        &[
            (
                "rust/xtask/controls/unmodeled_external",
                ctrl.join("unmodeled_external"),
            ),
            (
                "rust/xtask/controls/signed_rem_divergence",
                ctrl.join("signed_rem_divergence"),
            ),
            (
                "rust/xtask/controls/release_cfg_probe",
                ctrl.join("release_cfg_probe"),
            ),
        ],
        &[("rustc -vV", rustc_v)],
    )
}

fn verify_exact_no_os_or_cached(
    paths: &Paths,
    scratch: &Path,
    rustc_v: &str,
    exact_unit_fp: &str,
) -> Result<Value, String> {
    let force = matches!(
        env::var("SEMARB_FORCE_CONTROLS").as_deref(),
        Ok("1" | "true")
    );
    let (input_sha, input_digests) = no_os_input_digests(paths, rustc_v, exact_unit_fp)?;
    let receipt_path = xtask_receipt_dir(paths, "noos").join(format!("{input_sha}.json"));
    if !force {
        if let Ok(raw) = fs::read_to_string(&receipt_path) {
            if let Ok(val) = serde_json::from_str::<Value>(&raw) {
                if val["input_sha256"].as_str() == Some(input_sha.as_str())
                    && val["result"]["exact_built"].as_bool() == Some(true)
                    && val["result"]["std_in_noos_rejected"].as_bool() == Some(true)
                {
                    let mut out = val["result"].clone();
                    if let Some(obj) = out.as_object_mut() {
                        obj.insert("receipt_hit".to_owned(), json!(true));
                        obj.insert("input_sha256".to_owned(), json!(input_sha));
                        obj.insert("covered_digests".to_owned(), json!(input_digests));
                    }
                    return Ok(out);
                }
            }
        }
    }
    let mut res = verify_exact_no_os_build(paths, scratch)?;
    if let Some(parent) = receipt_path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let receipt = json!({
        "input_sha256": input_sha,
        "covered_digests": input_digests,
        "result": res
    });
    if let Ok(text) = serde_json::to_string_pretty(&receipt) {
        let _ = write_atomic(&receipt_path, &text);
    }
    if let Some(obj) = res.as_object_mut() {
        obj.insert("receipt_hit".to_owned(), json!(false));
        obj.insert("input_sha256".to_owned(), json!(input_sha));
        obj.insert("covered_digests".to_owned(), json!(input_digests));
    }
    Ok(res)
}

fn run_in_tree_controls_or_cached(
    paths: &Paths,
    scratch: &Path,
    rustc_v: &str,
) -> Result<Value, String> {
    let force = matches!(
        env::var("SEMARB_FORCE_CONTROLS").as_deref(),
        Ok("1" | "true")
    );
    let (input_sha, input_digests) = controls_input_digests(paths, rustc_v)?;
    let receipt_path = xtask_receipt_dir(paths, "controls").join(format!("{input_sha}.json"));
    if !force {
        if let Ok(raw) = fs::read_to_string(&receipt_path) {
            if let Ok(val) = serde_json::from_str::<Value>(&raw) {
                if val["input_sha256"].as_str() == Some(input_sha.as_str())
                    && val["result"]["signed_rem_release_panicked"].as_bool() == Some(true)
                    && val["result"]["release_cfg_probe_rust_and_lean_agree_on_1"].as_bool()
                        == Some(true)
                {
                    let mut out = val["result"].clone();
                    if let Some(obj) = out.as_object_mut() {
                        obj.insert("receipt_hit".to_owned(), json!(true));
                        obj.insert("input_sha256".to_owned(), json!(input_sha));
                        obj.insert("covered_digests".to_owned(), json!(input_digests));
                    }
                    return Ok(out);
                }
            }
        }
    }
    let mut res = run_in_tree_controls(paths, scratch)?;
    if let Some(parent) = receipt_path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let receipt = json!({
        "input_sha256": input_sha,
        "covered_digests": input_digests,
        "result": res
    });
    if let Ok(text) = serde_json::to_string_pretty(&receipt) {
        let _ = write_atomic(&receipt_path, &text);
    }
    if let Some(obj) = res.as_object_mut() {
        obj.insert("receipt_hit".to_owned(), json!(false));
        obj.insert("input_sha256".to_owned(), json!(input_sha));
        obj.insert("covered_digests".to_owned(), json!(input_digests));
    }
    Ok(res)
}

fn verify_exact_extraction_or_cached(
    paths: &Paths,
    scratch: &Path,
    rustc_v: &str,
    exact_unit_fp: &str,
) -> Result<(ExtractionAudit, bool, String, BTreeMap<String, String>), String> {
    let committed_dir = paths.lean_dir.join("Exact");
    let force_extract = matches!(env::var("SEMARB_FORCE_EXTRACT").as_deref(), Ok("1" | "true"));
    let (input_sha, input_digests) =
        exact_extraction_input_digests(paths, rustc_v, exact_unit_fp)?;
    let receipt_path =
        xtask_receipt_dir(paths, "exact-extract").join(format!("{input_sha}.json"));
    // One extraction of these inputs at a time: a process that finds another extracting them
    // waits, then takes its receipt.
    let _extract_held =
        hold_exclusive(&PathBuf::from(format!("{}.lock", receipt_path.display())))?;

    if !force_extract {
        if let Ok(raw) = fs::read_to_string(&receipt_path) {
            if let Ok(val) = serde_json::from_str::<Value>(&raw) {
                let rec_input = val["input_sha256"].as_str();
                let rec_types = val["types_sha256"].as_str();
                let rec_funs = val["funs_sha256"].as_str();
                if rec_input == Some(input_sha.as_str()) {
                    if let Ok(audit) = audit_extracted_lean(&committed_dir) {
                        if rec_types == Some(audit.types_sha256.as_str())
                            && rec_funs == Some(audit.funs_sha256.as_str())
                        {
                            return Ok((audit, true, input_sha, input_digests));
                        }
                    }
                    let generated = receipt_path.with_extension("lean");
                    if let Ok(audit) = audit_extracted_lean(&generated) {
                        if rec_types == Some(audit.types_sha256.as_str())
                            && rec_funs == Some(audit.funs_sha256.as_str())
                        {
                            return Err(format!(
                                "committed lean/Exact differs from the audited extraction at {}",
                                generated.display()
                            ));
                        }
                    }
                }
            }
        }
    }

    let exact_out = scratch.join("exact_lean");
    extract_crate_to(
        paths,
        &paths.rust_dir,
        "exact",
        &["-p", "exact", "--lib", "--locked", "--offline"],
        &exact_out,
        Some("charon-exact"),
    )?;
    let audit = audit_extracted_lean(&exact_out).map_err(|refusal| refusal.to_string())?;
    // The extractor's result depends on Rust and the pinned tools. The
    // checked-in model is a separate input to the downstream equality check.
    // Keep both generated files even when that check refuses this revision.
    let generated = receipt_path.with_extension("lean");
    fs::create_dir_all(&generated).map_err(|err| err.to_string())?;
    for file in formal::MODEL_FILES {
        let text = fs::read_to_string(exact_out.join(file)).map_err(|err| err.to_string())?;
        write_atomic(&generated.join(file), &text)?;
    }
    if let Some(parent) = receipt_path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let receipt = json!({
        "input_sha256": input_sha,
        "covered_digests": input_digests,
        "types_sha256": audit.types_sha256,
        "funs_sha256": audit.funs_sha256
    });
    if let Ok(text) = serde_json::to_string_pretty(&receipt) {
        write_atomic(&receipt_path, &text)?;
    }
    audit_extracted_lean(&committed_dir).map_err(|refusal| refusal.to_string())?;
    for file in formal::MODEL_FILES {
        let fresh = fs::read(exact_out.join(file))
            .map_err(|err| format!("failed to read fresh {file}: {err}"))?;
        let committed = fs::read(committed_dir.join(file)).map_err(|err| {
            format!(
                "missing committed {}: {err} (run `cargo run --release -p xtask -- extract`)",
                committed_dir.join(file).display()
            )
        })?;
        if fresh != committed {
            return Err(format!(
                "committed lean/Exact/{file} differs from fresh release Aeneas extraction"
            ));
        }
    }
    Ok((audit, false, input_sha, input_digests))
}

fn cmd_ci_checks(paths: &Paths) -> Result<(), String> {
    let scratch = env::temp_dir().join(format!("semarb-xtask-cichecks-{}", std::process::id()));
    if scratch.exists() {
        let _ = fs::remove_dir_all(&scratch);
    }
    fs::create_dir_all(&scratch).map_err(|err| format!("failed to create scratch dir: {err}"))?;
    let res = cmd_ci_checks_inner(paths, &scratch);
    let _ = fs::remove_dir_all(&scratch);
    res
}

struct ChecksLaneOut {
    release_profile: Value,
    roadmap_lock: Value,
    crate_graph: Value,
    ast_audit: Value,
    test_modules: Value,
    no_os: Value,
    controls: Value,
    elapsed_ms: u128,
}

struct ExtractLaneOut {
    audit: ExtractionAudit,
    cached: bool,
    profile_ms: u128,
    input_sha: String,
    covered_digests: BTreeMap<String, String>,
    extract_ms: u128,
    lean_status: String,
    lake_ms: u128,
    lean_audit_ms: u128,
}

fn cmd_ci_checks_inner(paths: &Paths, scratch: &Path) -> Result<(), String> {
    let t_total = Instant::now();
    let rustc_v = run_checked(
        Command::new("rustc")
            .env("PATH", &paths.path_env)
            .arg("-vV"),
        "rustc -vV",
    )?;
    let (release_profile, exact_unit_fp) = release_profile_held(paths, scratch)?;
    let (checks, formal) = thread::scope(|scope| {
        let h_checks = scope.spawn(|| -> Result<ChecksLaneOut, String> {
            let t0 = Instant::now();
            let roadmap_lock = verify_roadmap_lock(paths, false)?;
            let crate_graph = verify_workspace_crate_graph(paths)?;
            let ast_audit = ast_audit::run_audit(&paths.repo_root, ast_audit::AuditMode::Check)?;
            let test_modules = verify_test_modules_declared(paths)?;
            let no_os = verify_exact_no_os_or_cached(paths, scratch, &rustc_v, &exact_unit_fp)?;
            let controls = run_in_tree_controls_or_cached(paths, scratch, &rustc_v)?;
            Ok(ChecksLaneOut {
                release_profile: release_profile.clone(),
                roadmap_lock,
                crate_graph,
                ast_audit,
                test_modules,
                no_os,
                controls,
                elapsed_ms: t0.elapsed().as_millis(),
            })
        });
        let h_formal = scope.spawn(|| -> Result<ExtractLaneOut, String> {
            let t0 = Instant::now();
            let (audit, cached, input_sha, covered_digests) =
                verify_exact_extraction_or_cached(paths, scratch, &rustc_v, &exact_unit_fp)?;
            let extract_ms = t0.elapsed().as_millis();
            let (lean_status, lake_ms, lean_audit_ms) = run_lean_build_and_audit(paths)?;
            Ok(ExtractLaneOut {
                audit,
                cached,
                profile_ms: 0,
                input_sha,
                covered_digests,
                extract_ms,
                lean_status,
                lake_ms,
                lean_audit_ms,
            })
        });
        let c_res = h_checks
            .join()
            .map_err(|_| "ci-checks lane panicked".to_owned())
            .and_then(|r| r);
        let f_res = h_formal
            .join()
            .map_err(|_| "ci-formal lane panicked".to_owned())
            .and_then(|r| r);
        match (c_res, f_res) {
            (Ok(c), Ok(f)) => Ok((c, f)),
            (c, f) => {
                let mut errs = Vec::new();
                if let Err(e) = c {
                    errs.push(format!("[checks lane] {e}"));
                }
                if let Err(e) = f {
                    errs.push(format!("[formal/lean lane] {e}"));
                }
                Err(errs.join("\n\n"))
            }
        }
    })?;
    println!(
        "{}",
        serde_json::to_string_pretty(&json!({
            "action": "ci-checks",
            "release_profile": checks.release_profile,
            "roadmap_lock": checks.roadmap_lock,
            "crate_graph": checks.crate_graph,
            "ast_audit": checks.ast_audit,
            "no_os_build": checks.no_os,
            "controls": checks.controls,
            "exact_model": {
                "types_sha256": formal.audit.types_sha256,
                "funs_sha256": formal.audit.funs_sha256,
                "receipt_hit": formal.cached,
                "input_sha256": formal.input_sha,
                "covered_digests": formal.covered_digests,
                "approved_external_symbols": formal.audit.external_symbols.len()
            },
            "lean_audit": formal.lean_status,
            "timings_ms": {
                "checks_and_controls": checks.elapsed_ms,
                "charon_aeneas_extract": formal.extract_ms,
                "lake_build": formal.lake_ms,
                "lean_audit": formal.lean_audit_ms,
                "total": t_total.elapsed().as_millis()
            }
        }))
        .map_err(|err| format!("json error: {err}"))?
    );
    Ok(())
}

/// What the gate's test lane did, and how long each part took.
struct TestLaneOut {
    stdout: String,
    release_binaries: Value,
    build_ms: u128,
    bins_ms: u128,
    run_ms: u128,
    doc_ms: u128,
    lane_ms: u128,
}

/// The nextest configuration the gate runs with: the repository's `rust/.config/nextest.toml`,
/// followed by the overrides in the file `SEMARB_NEXTEST_PRIORITIES` names when it is set. The
/// CI runner writes that file from the last green gate's slowest tests, each with a `priority`,
/// so the longest tests start first instead of finishing last. A priority orders the run; it
/// never selects, skips or bounds a test, and each override sets nothing else.
fn nextest_config_file(paths: &Paths, scratch: &Path) -> Result<PathBuf, String> {
    let repo_config = paths.rust_dir.join(".config").join("nextest.toml");
    let extra = match env::var_os("SEMARB_NEXTEST_PRIORITIES") {
        Some(raw) if !raw.is_empty() => PathBuf::from(raw),
        Some(_) | None => return Ok(repo_config),
    };
    let base = fs::read_to_string(&repo_config)
        .map_err(|err| format!("failed to read {}: {err}", repo_config.display()))?;
    let overrides = fs::read_to_string(&extra)
        .map_err(|err| format!("failed to read {}: {err}", extra.display()))?;
    let merged = scratch.join("nextest.toml");
    fs::write(&merged, format!("{base}\n{overrides}"))
        .map_err(|err| format!("failed to write {}: {err}", merged.display()))?;
    Ok(merged)
}

/// How the gate compiles what it tests.
///
/// A release gate (the default) builds in the release target the shipping binaries come from,
/// with no incremental state, so the binaries it publishes are the ones its tests ran.
///
/// A land gate (the runner sets `SEMARB_XTASK_GATE_LAND=1`) checks a change before it lands and
/// publishes nothing, so it builds in the `land` profile (rust/Cargo.toml): the release profile's
/// semantics (overflow checks on, debug assertions off, the release `cfg`), compiled incrementally
/// into 256 units per crate with the workspace's own crates unoptimized, so a change recompiles
/// only the units it touched and generates no optimized code for them. Its workspace crates are
/// compiled by `clippy-driver` with the clippy lane's `-D warnings`: the build that makes the tests
/// is the lint, of the same targets `--all-targets` reads (lib, bins, tests, and the examples,
/// built beside the run), in one front end instead of two. It runs each test whose key no passing
/// run recorded (test_cache.rs, test_reach.rs). The binaries that ship get their own release gate
/// before a release is staged (`deploy/release.py stage`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum GateBuild {
    Release,
    Land,
}

impl GateBuild {
    fn from_env() -> Self {
        match env::var("SEMARB_XTASK_GATE_LAND").as_deref() {
            Ok("1") => Self::Land,
            Ok(_) | Err(_) => Self::Release,
        }
    }

    /// The compile settings of one cargo command of the test lane or the clippy lane. They are
    /// set on the command, never on the gate's process, so the formal lane's read of the release
    /// profile and the checks lane's cached builds see the profile as the repository states it.
    fn apply(self, cmd: &mut Command) {
        match self {
            Self::Release => {
                cmd.env("CARGO_INCREMENTAL", "0");
            }
            Self::Land => {
                cmd.env("CARGO_INCREMENTAL", "1");
            }
        }
    }

    /// The cargo profile the test lane builds in.
    fn profile(self) -> &'static str {
        match self {
            Self::Release => "release",
            Self::Land => "land",
        }
    }

    /// A land gate's build of the workspace's crates through `driver` (`clippy-driver`), with the
    /// clippy lane's arguments, as `cargo clippy -- -D warnings` passes them.
    fn lint(self, cmd: &mut Command, driver: Option<&Path>) {
        if let (Self::Land, Some(driver)) = (self, driver) {
            cmd.env("RUSTC_WORKSPACE_WRAPPER", driver)
                .env("CLIPPY_ARGS", "-D__CLIPPY_HACKERY__warnings__CLIPPY_HACKERY__");
        }
    }
}

/// The toolchain's `clippy-driver`: the one `cargo clippy` would run, in the toolchain the
/// workspace pins.
fn clippy_driver(paths: &Paths) -> Result<PathBuf, String> {
    let sysroot = run_checked(
        Command::new("rustc")
            .current_dir(&paths.rust_dir)
            .env("PATH", &paths.path_env)
            .args(["--print", "sysroot"]),
        "rustc --print sysroot",
    )?;
    let driver = Path::new(sysroot.trim()).join("bin").join("clippy-driver");
    if !driver.is_file() {
        return Err(format!("the land gate lints with {}, which is not installed", driver.display()));
    }
    Ok(driver)
}

/// What the record answers for in one gate: a land gate's tests, a release gate's binaries, or
/// nothing, where there is no record or it cannot be read.
enum Planned {
    Tests(test_cache::TestPlan),
    Binaries(test_cache::Plan),
    Off,
}

/// A land gate's plan, test by test: every test of every binary the build listed (nextest's test
/// list, read from the binaries it built), each one's reach in the objects the build compiled, and
/// the record looked up. The key's context is the toolchain, the profile and the flags the build
/// compiled with.
#[allow(clippy::too_many_arguments)]
fn plan_by_test(
    paths: &Paths,
    accel: &CiAccel,
    cache: &test_cache::TestCache,
    listed_json: &Value,
    binaries_metadata: &Path,
    cargo_metadata: &Path,
    nextest_config: &Path,
    gate_build: GateBuild,
    rustc_v: &str,
) -> Result<test_cache::TestPlan, String> {
    let mut list = Command::new(&paths.cargo_bin);
    list.current_dir(&paths.rust_dir)
        .env("PATH", &paths.path_env)
        .args(["nextest", "list", "--message-format", "json", "--binaries-metadata"])
        .arg(binaries_metadata)
        .arg("--cargo-metadata")
        .arg(cargo_metadata)
        .arg("--config-file")
        .arg(nextest_config);
    accel.apply(&mut list);
    let t = Instant::now();
    let listing: Value = serde_json::from_str(&run_checked(&mut list, "workspace test list")?)
        .map_err(|err| format!("the test list is no JSON: {err}"))?;
    eprintln!("semarb test lane: tests listed in {:.1} s", t.elapsed().as_secs_f64());
    let target = listed_json["rust-build-meta"]["target-directory"]
        .as_str()
        .ok_or("the binaries metadata names no target directory")?;
    let profile_dir = Path::new(target).join(gate_build.profile());
    let flags = match env::var_os("RUSTFLAGS") {
        Some(flags) => flags.to_string_lossy().into_owned(),
        None => "(no RUSTFLAGS)".to_owned(),
    };
    let context = format!(
        "{}\nprofile {}, linted by clippy-driver\nRUSTFLAGS {flags}\nlinker {}\n",
        rustc_v.trim(),
        gate_build.profile(),
        accel.summary_json()
    );
    let t = Instant::now();
    let (reaches, items) = test_reach::reach_all(&profile_dir, &listing, &context)?;
    eprintln!("semarb test lane: {items} compiled items read, every test's reach in {:.1} s", t.elapsed().as_secs_f64());
    let t = Instant::now();
    let plan = cache.plan_tests(listed_json, &listing, &reaches, &context);
    eprintln!("semarb test lane: tests keyed and looked up in {:.1} s", t.elapsed().as_secs_f64());
    plan
}

/// The gate's test lane:
/// 1. One build (`nextest list`, which builds what `nextest run` runs): every test binary and
///    every unit of the shipping binaries, scheduled by cargo across a slot per CPU. `--lib --bins
///    --tests` leaves out the examples, whose release codegen was 279.9 of 1,672.7 CPU-s of
///    255dad8b's test build: they are research programs nothing ships, clippy's `--all-targets`
///    type-checks and lints every one of them, an example with tests of its own declares
///    `test = true` and is built and run by `--tests`, and a build job builds any one in full.
/// 2. A release gate's shipping binaries: all of their units are built by then, so this hashes
///    them. A land gate builds none (see [`GateBuild`]).
/// 3. The tests (`nextest run` on the binaries the build listed, so it calls no cargo) and the
///    doctests (`cargo test --doc`, which takes cargo's target lock) side by side. The doctests
///    compile with the test build's settings, so they link the libraries it built. A land gate
///    runs only the test binaries no passing run recorded with the same bytes, package
///    executables and runtime inputs (see test_cache.rs), and reports the others' passes under the
///    commit whose gate ran them; a release gate runs every one.
#[allow(clippy::too_many_arguments)]
fn run_test_lane(
    paths: &Paths,
    scratch: &Path,
    accel: &CiAccel,
    cores: usize,
    skip_repro_build: bool,
    gate_build: GateBuild,
    driver: Option<&Path>,
    rustc_v: &str,
) -> Result<TestLaneOut, String> {
    let t0 = Instant::now();
    // The test build and shipping binary checks finish before nextest starts. Let it
    // use the same slots as the build instead of reserving CPUs for finished work.
    let lane_jobs = cores.max(4).to_string();
    let nextest_config = nextest_config_file(paths, scratch)?;
    let binaries_metadata = scratch.join("nextest-binaries.json");
    let cargo_metadata = scratch.join("nextest-cargo-metadata.json");

    let mut build = Command::new(&paths.cargo_bin);
    build
        .current_dir(&paths.rust_dir)
        .env("PATH", &paths.path_env)
        .env("CARGO_BUILD_JOBS", &lane_jobs);
    gate_build.apply(&mut build);
    gate_build.lint(&mut build, driver);
    build
        .args([
            "nextest",
            "list",
            "--workspace",
            "--exclude",
            "xtask",
            "--lib",
            "--bins",
            "--tests",
            "--cargo-profile",
            gate_build.profile(),
            "--locked",
            "--offline",
            "--timings",
            "--list-type",
            "binaries-only",
            "--message-format",
            "json",
            "--config-file",
        ])
        .arg(&nextest_config);
    accel.apply(&mut build);
    let listed = run_checked(&mut build, "workspace release test build")?;
    eprintln!("semarb test lane: built in {:.1} s", t0.elapsed().as_secs_f64());
    fs::write(&binaries_metadata, &listed)
        .map_err(|err| format!("failed to write {}: {err}", binaries_metadata.display()))?;
    let listed_json: Value = serde_json::from_str(&listed)
        .map_err(|err| format!("the test build's binary list is no JSON: {err}"))?;
    let mut metadata = Command::new(&paths.cargo_bin);
    metadata
        .current_dir(&paths.rust_dir)
        .env("PATH", &paths.path_env)
        .args([
            "metadata",
            "--format-version",
            "1",
            "--all-features",
            "--no-deps",
            "--locked",
            "--offline",
        ]);
    let metadata_json = run_checked(&mut metadata, "cargo metadata")?;
    fs::write(&cargo_metadata, metadata_json)
        .map_err(|err| format!("failed to write {}: {err}", cargo_metadata.display()))?;
    // Reuse passes only for the exact executable and verified runtime inputs: a land gate test by
    // test, from each test's reach, a release gate binary by binary. The record never fails a gate:
    // where it cannot be read or kept, every test runs.
    let t_inputs = Instant::now();
    // A land gate traces what each test reads (test_inputs.rs) where the runner asks it to
    // (`SEMARB_XTASK_TRACE_INPUTS=1`) and strace is installed. strace stops a process at each file
    // call, which a test that bounds its own time can fail by (capture's fold of 320,000 frames
    // makes 1.9 M of them: 6-13 s untraced, 100 s traced), so it is off until the trace stops
    // nothing; untraced, a test's key holds every runtime input of the tree.
    let strace = match (gate_build, env::var("SEMARB_XTASK_TRACE_INPUTS").as_deref()) {
        (GateBuild::Land, Ok("1")) => find_executable(&paths.path_env, "strace"),
        (GateBuild::Land, Ok(_) | Err(_)) | (GateBuild::Release, _) => None,
    };
    let trace_dir = scratch.join("trace");
    let cache = match test_cache::TestCache::from_env(&paths.repo_root, gate_build == GateBuild::Land, strace.is_some()) {
        Ok(cache) => cache,
        Err(why) => {
            eprintln!("semarb test cache: off for this gate: {why}");
            None
        }
    };
    eprintln!("semarb test lane: runtime inputs read in {:.1} s", t_inputs.elapsed().as_secs_f64());
    let run_metadata = scratch.join("nextest-binaries-run.json");
    let planned = match &cache {
        None => Planned::Off,
        Some(cache) => {
            let plan = if gate_build == GateBuild::Land {
                plan_by_test(
                    paths,
                    accel,
                    cache,
                    &listed_json,
                    &binaries_metadata,
                    &cargo_metadata,
                    &nextest_config,
                    gate_build,
                    rustc_v,
                )
                .map(Planned::Tests)
            } else {
                cache.plan(&listed_json).map(Planned::Binaries)
            };
            match plan.and_then(|plan| {
                let to_run: BTreeSet<String> = match &plan {
                    Planned::Tests(plan) => plan.run.keys().cloned().collect(),
                    Planned::Binaries(plan) => plan.to_run.clone(),
                    Planned::Off => BTreeSet::new(),
                };
                fs::write(&run_metadata, test_cache::metadata_to_run(&listed_json, &to_run).to_string())
                    .map_err(|err| format!("failed to write {}: {err}", run_metadata.display()))?;
                Ok(plan)
            }) {
                Ok(plan) => plan,
                Err(why) => {
                    eprintln!("semarb test cache: every test runs: {why}");
                    Planned::Off
                }
            }
        }
    };
    let (runs_nothing, filter, run_metadata) = match &planned {
        Planned::Tests(plan) => (plan.run.is_empty(), Some(test_cache::filterset(plan)), run_metadata),
        Planned::Binaries(plan) => (plan.to_run.is_empty(), None, run_metadata),
        Planned::Off => (false, None, binaries_metadata.clone()),
    };
    let build_ms = t0.elapsed().as_millis();
    eprintln!("semarb test lane: planned at {:.1} s", t0.elapsed().as_secs_f64());

    let t_bins = Instant::now();
    let release_binaries = if skip_repro_build || gate_build == GateBuild::Land {
        Value::Null
    } else {
        build_release_binaries(paths, accel, &lane_jobs)?
    };
    let bins_ms = t_bins.elapsed().as_millis();

    let (run, doc) = thread::scope(|inner| {
        let h_run = inner.spawn(|| {
            let t = Instant::now();
            if runs_nothing {
                return (Ok(String::new()), t.elapsed().as_millis());
            }
            let traced = match (&strace, &planned) {
                (Some(strace), Planned::Tests(_)) => {
                    if let Err(err) = fs::create_dir_all(&trace_dir) {
                        return (Err(format!("failed to create {}: {err}", trace_dir.display())), t.elapsed().as_millis());
                    }
                    Some(strace)
                }
                (Some(_), Planned::Binaries(_) | Planned::Off) | (None, _) => None,
            };
            let mut nextest = match traced {
                // File and process calls only, filtered in the kernel; every path whole; every
                // descriptor named by its path; a file per process.
                Some(strace) => {
                    let mut cmd = Command::new(strace);
                    cmd.args(["-f", "--seccomp-bpf", "-qq", "-s", "4096", "-y", "-e", "trace=%file,%process", "-e", "signal=none", "-ff", "-o"])
                        .arg(trace_dir.join("t"))
                        .arg(&paths.cargo_bin);
                    cmd
                }
                None => Command::new(&paths.cargo_bin),
            };
            nextest
                .current_dir(&paths.rust_dir)
                .env("PATH", &paths.path_env)
                .env("NEXTEST_TEST_THREADS", &lane_jobs)
                .args(["nextest", "run", "--binaries-metadata"])
                .arg(&run_metadata)
                .arg("--cargo-metadata")
                .arg(&cargo_metadata)
                .arg("--config-file")
                .arg(&nextest_config)
                .args([
                    "--no-fail-fast",
                    "--status-level",
                    "pass",
                    "--final-status-level",
                    "fail",
                ]);
            if let Some(filter) = &filter {
                nextest.arg("-E").arg(filter);
            }
            accel.apply(&mut nextest);
            (
                run_checked_combined(&mut nextest, "workspace release nextest"),
                t.elapsed().as_millis(),
            )
        });
        let h_doc = inner.spawn(|| {
            let t = Instant::now();
            let mut doctests = Command::new(&paths.cargo_bin);
            doctests
                .current_dir(&paths.rust_dir)
                .env("PATH", &paths.path_env)
                .env("CARGO_BUILD_JOBS", &lane_jobs);
            gate_build.apply(&mut doctests);
            gate_build.lint(&mut doctests, driver);
            doctests
                .args([
                    "test",
                    "--doc",
                    "--workspace",
                    "--exclude",
                    "xtask",
                    "--profile",
                    gate_build.profile(),
                    "--locked",
                    "--offline",
                ]);
            accel.apply(&mut doctests);
            let doc = run_checked(&mut doctests, "workspace release doctests");
            // A land gate lints the examples as it lints the rest: built by the same driver in the
            // same target, after the doctests release the target's lock.
            let doc = match (gate_build, doc) {
                (GateBuild::Land, Ok(doc_out)) => {
                    let mut examples = Command::new(&paths.cargo_bin);
                    examples
                        .current_dir(&paths.rust_dir)
                        .env("PATH", &paths.path_env)
                        .env("CARGO_BUILD_JOBS", &lane_jobs);
                    gate_build.apply(&mut examples);
                    gate_build.lint(&mut examples, driver);
                    examples.args([
                        "build",
                        "--workspace",
                        "--exclude",
                        "xtask",
                        "--examples",
                        "--profile",
                        gate_build.profile(),
                        "--locked",
                        "--offline",
                    ]);
                    accel.apply(&mut examples);
                    run_checked(&mut examples, "workspace examples, linted").map(|ex| format!("{doc_out}\n{ex}"))
                }
                (GateBuild::Land | GateBuild::Release, doc) => doc,
            };
            (doc, t.elapsed().as_millis())
        });
        (
            h_run
                .join()
                .map_err(|_| "the nextest run panicked".to_owned()),
            h_doc
                .join()
                .map_err(|_| "the doctest run panicked".to_owned()),
        )
    });
    let (run_out, run_ms) = run?;
    let (doc_out, doc_ms) = doc?;
    eprintln!(
        "semarb test lane: tests ran in {:.1} s, doctests{} in {:.1} s",
        Duration::from_millis(u64::try_from(run_ms).map_err(|e| e.to_string())?).as_secs_f64(),
        match gate_build {
            GateBuild::Land => " and linted examples",
            GateBuild::Release => "",
        },
        Duration::from_millis(u64::try_from(doc_ms).map_err(|e| e.to_string())?).as_secs_f64(),
    );
    // What the record holds and what this gate adds to it: the runner reads the summary line, and
    // the gate's own checks read a reused pass as the line its recording run printed.
    let mut reused = String::new();
    let head = || -> Result<String, String> {
        run_checked(
            Command::new("git").current_dir(&paths.repo_root).args(["rev-parse", "HEAD"]),
            "git rev-parse HEAD",
        )
        .map(|head| head.trim().to_owned())
    };
    match (&cache, &planned) {
        (Some(cache), Planned::Tests(plan)) => {
            let output = match &run_out {
                Ok(nx) => nx.as_str(),
                Err(failure) => failure.as_str(),
            };
            let read = if cache.traced() {
                let mut by_path = BTreeMap::new();
                if let Some(binaries) = listed_json["rust-binaries"].as_object() {
                    for (binary_id, entry) in binaries {
                        if let Some(path) = entry["binary-path"].as_str() {
                            by_path.insert(path.to_owned(), binary_id.clone());
                        }
                    }
                }
                let mut roots = vec![paths.repo_root.clone()];
                if let Some(target) = listed_json["rust-build-meta"]["target-directory"].as_str() {
                    roots.push(PathBuf::from(target));
                }
                roots.extend(test_cache::input_roots());
                let read = test_inputs::read(&trace_dir, &by_path, &roots);
                // The traces are read once; they are large and the scratch is memory.
                if let Err(err) = fs::remove_dir_all(&trace_dir) {
                    eprintln!("semarb test lane: the traces at {} stay: {err}", trace_dir.display());
                }
                Some(read)
            } else {
                None
            };
            let recorded = match cache
                .revalidate_tests(&paths.repo_root, plan)
                .and_then(|()| head())
                .and_then(|head| match &read {
                    Some(Ok(inputs)) => cache.record_tests(plan, output, &head, Some(inputs)),
                    Some(Err(why)) => Err(format!("the tests' reads could not be read: {why}")),
                    None => cache.record_tests(plan, output, &head, None),
                }) {
                Ok(recorded) => json!(recorded),
                Err(why) => json!({ "not_recorded": why }),
            };
            let summary = json!({
                "per_test": true,
                "traced": cache.traced(),
                "tests": plan.tests,
                "ran": plan.run.values().map(BTreeSet::len).sum::<usize>(),
                "cached": plan.cached.len(),
                "binaries_run": plan.run.len(),
                "unkeyed": plan.unkeyed,
                "recorded": recorded,
                "inputs_sha256": cache.inputs(),
            });
            reused = format!("semarb test cache: {summary}\n{}", test_cache::cached_test_lines(&plan.cached));
        }
        (Some(cache), Planned::Binaries(plan)) => {
            let metadata = serde_json::from_str(&listed).map_err(|err| err.to_string())?;
            cache.revalidate(&paths.repo_root, &metadata, plan)?;
            let recorded = match head().and_then(|head| match &run_out {
                Ok(nx) => cache.record(plan, nx, &head),
                Err(failure) => {
                    let mut list = Command::new(&paths.cargo_bin);
                    list.current_dir(&paths.rust_dir)
                        .env("PATH", &paths.path_env)
                        .args(["nextest", "list", "--message-format", "json", "--binaries-metadata"])
                        .arg(&run_metadata)
                        .arg("--cargo-metadata")
                        .arg(&cargo_metadata)
                        .arg("--config-file")
                        .arg(&nextest_config);
                    accel.apply(&mut list);
                    let listed = run_checked(&mut list, "workspace release test cases")?;
                    let suites = serde_json::from_str(&listed).map_err(|err| err.to_string())?;
                    cache.completed(plan, failure, &suites, &head)
                }
            }) {
                Ok(recorded) => json!(recorded),
                Err(why) => json!({ "not_recorded": why }),
            };
            let summary = json!({
                "binaries": plan.to_run.len() + plan.cached.len(),
                "ran": plan.to_run.len(),
                "cached": plan.cached.len(),
                "unkeyed": plan.unkeyed,
                "recorded": recorded,
                "cached_binaries": plan.cached.iter().map(|b| b.binary_id.clone()).collect::<Vec<_>>(),
                "inputs_sha256": cache.inputs(),
                "nodes": plan.keys,
            });
            reused = format!("semarb test cache: {summary}\n{}", test_cache::cached_lines(&plan.cached));
        }
        (None, _) | (Some(_), Planned::Off) => {}
    }
    match (run_out, doc_out) {
        (Ok(nx), Ok(doc)) => Ok(TestLaneOut {
            stdout: format!("{reused}{nx}\n{doc}"),
            release_binaries,
            build_ms,
            bins_ms,
            run_ms,
            doc_ms,
            lane_ms: t0.elapsed().as_millis(),
        }),
        (nx, doc) => {
            let mut failures = vec![reused];
            if let Err(err) = nx {
                failures.push(err);
            }
            if let Err(err) = doc {
                failures.push(err);
            }
            Err(failures.join("\n\n"))
        }
    }
}

fn cmd_gate_inner(
    paths: &Paths,
    scratch: &Path,
    skip_lean: bool,
    skip_repro_build: bool,
    skip_controls: bool,
) -> Result<(), String> {
    let t_total = Instant::now();
    let accel = CiAccel::detect(paths);
    let gate_build = GateBuild::from_env();
    let rustc_v = run_checked(
        Command::new("rustc")
            .env("PATH", &paths.path_env)
            .arg("-vV"),
        "rustc -vV",
    )?;
    // Four lanes in parallel, each in its own cargo target, so no lane waits on another's lock:
    //   clippy (ci-clippy target): strict workspace release clippy, yielding the CPU.
    //   tests (the release target): one build of every test binary, example and shipping unit;
    //         then the shipping binaries (built already, hashed); then the tests and the doctests
    //         side by side.
    //   checks (xtask-cache/* + receipts): roadmap lock, crate graph, AST audit, no-OS build,
    //         the controls and xtask's own unit tests.
    //   formal (receipts + lean/): the release profile read, Charon+Aeneas extraction, `lake
    //         build` and `Audit.lean`.
    // The release profile read (two `--unit-graph` resolutions, in xtask-cache/unit-graph) runs at
    // the start of the formal lane, which needs `exact`'s unit fingerprint first; the checks lane
    // takes the same read from it when it reaches the no-OS build. Nothing waits for it to start.
    let cores = match thread::available_parallelism() {
        Ok(n) => n.get(),
        Err(_) => 4,
    };
    if find_executable(&paths.path_env, "cargo-nextest").is_none() {
        return Err(
            "the gate runs the workspace's tests with cargo-nextest, which is not on PATH"
                .to_owned(),
        );
    }
    let (profile_tx, profile_rx) = std::sync::mpsc::channel::<Result<(Value, String), String>>();
    let rustc_ref: &str = &rustc_v;
    // A land gate lints in its test build (see GateBuild::lint); a release gate in its clippy lane.
    let driver = match gate_build {
        GateBuild::Land => Some(clippy_driver(paths)?),
        GateBuild::Release => None,
    };
    let driver_ref = driver.as_deref();
    let accel_ref = &accel;
    let (lane_clippy_ms, tests, checks, formal) = thread::scope(|scope| {
        let h_clippy = scope.spawn(|| -> Result<u128, String> {
            let t0 = Instant::now();
            if gate_build == GateBuild::Land {
                return Ok(0);
            }
            let clippy_jobs = (cores / 4).max(2).to_string();
            let clippy_target = xtask_clippy_dir(paths);
            // Clippy checks without generating code and finishes well before the test lane, so it
            // yields the CPU to it.
            let mut clippy = yielding_cargo(paths);
            clippy
                .current_dir(&paths.rust_dir)
                .env("PATH", &paths.path_env)
                .env("CARGO_BUILD_JOBS", &clippy_jobs)
                .env("CARGO_TARGET_DIR", &clippy_target);
            gate_build.apply(&mut clippy);
            clippy
                .args([
                    "clippy",
                    "--workspace",
                    "--all-targets",
                    "--release",
                    "--locked",
                    "--offline",
                    "--",
                    "-D",
                    "warnings",
                ]);
            accel.apply(&mut clippy);
            run_checked(&mut clippy, "workspace release clippy")?;
            Ok(t0.elapsed().as_millis())
        });

        let h_tests =
            scope.spawn(|| run_test_lane(paths, scratch, &accel, cores, skip_repro_build, gate_build, driver_ref, rustc_ref));

        let h_checks = scope.spawn(move || -> Result<ChecksLaneOut, String> {
            let t0 = Instant::now();
            let roadmap_lock = verify_roadmap_lock(paths, false)?;
            let crate_graph = verify_workspace_crate_graph(paths)?;
            let ast_audit = ast_audit::run_audit(&paths.repo_root, ast_audit::AuditMode::Check)?;
            let test_modules = verify_test_modules_declared(paths)?;
            let (release_profile, exact_unit_fp) = profile_rx.recv().map_err(|_| {
                "the formal lane ended before it read the release profile".to_owned()
            })??;
            let no_os = verify_exact_no_os_or_cached(paths, scratch, rustc_ref, &exact_unit_fp)?;
            let controls = if skip_controls {
                json!("skipped")
            } else {
                run_in_tree_controls_or_cached(paths, scratch, rustc_ref)?
            };
            let xtask_unit_target = xtask_cache_dir(paths, "xtask-unit");
            let xtask_jobs = (cores / 6).max(2).to_string();
            let mut xtask_unit = Command::new(&paths.cargo_bin);
            xtask_unit
                .current_dir(&paths.rust_dir)
                .env("PATH", &paths.path_env)
                .env("CARGO_INCREMENTAL", "0")
                .env("CARGO_TARGET_DIR", &xtask_unit_target)
                .env("CARGO_BUILD_JOBS", &xtask_jobs)
                .args([
                    "test",
                    "-p",
                    "xtask",
                    "--release",
                    "--locked",
                    "--offline",
                    "--",
                    "--skip",
                    "the_release_profile_cargo_resolves",
                    "--skip",
                    "each_extraction_control",
                    "--skip",
                    "the_crate_graph_is_the_table",
                    "--skip",
                    "exact_builds_with_no_os",
                ]);
            accel_ref.apply(&mut xtask_unit);
            run_checked(&mut xtask_unit, "xtask fast unit tests")?;
            Ok(ChecksLaneOut {
                release_profile,
                roadmap_lock,
                crate_graph,
                ast_audit,
                test_modules,
                no_os,
                controls,
                elapsed_ms: t0.elapsed().as_millis(),
            })
        });

        let h_extract = scope.spawn(move || -> Result<ExtractLaneOut, String> {
            let t0 = Instant::now();
            let held = release_profile_held(paths, scratch);
            // The checks lane gets the read whether it held or not, so it reports, not hangs.
            let _ = profile_tx.send(held.clone());
            let (_, exact_unit_fp) = held?;
            let profile_ms = t0.elapsed().as_millis();
            let (audit, cached, input_sha, covered_digests) =
                verify_exact_extraction_or_cached(paths, scratch, rustc_ref, &exact_unit_fp)?;
            let extract_ms = t0.elapsed().as_millis();
            let (lean_status, lake_ms, lean_audit_ms) = if skip_lean {
                ("skipped".to_owned(), 0u128, 0u128)
            } else {
                run_lean_build_and_audit(paths)?
            };
            Ok(ExtractLaneOut {
                audit,
                cached,
                input_sha,
                covered_digests,
                profile_ms,
                extract_ms,
                lean_status,
                lake_ms,
                lean_audit_ms,
            })
        });

        // Every lane's verdict is reported: a failure in one lane does not hide another's.
        let clippy_res = h_clippy
            .join()
            .map_err(|_| "clippy lane panicked".to_owned())
            .and_then(|res| res);
        let tests_res = h_tests
            .join()
            .map_err(|_| "rust tests lane panicked".to_owned())
            .and_then(|res| res);
        let checks_res = h_checks
            .join()
            .map_err(|_| "checks/controls lane panicked".to_owned())
            .and_then(|res| res);
        let extract_res = h_extract
            .join()
            .map_err(|_| "charon/aeneas extraction + lean lane panicked".to_owned())
            .and_then(|res| res);
        match (clippy_res, tests_res, checks_res, extract_res) {
            (Ok(clippy_ms), Ok(tests), Ok(checks), Ok(extract)) => {
                Ok::<_, String>((clippy_ms, tests, checks, extract))
            }
            (clippy, tests, checks, extract) => {
                let mut failures: Vec<String> = Vec::new();
                if let Err(err) = clippy {
                    failures.push(format!("[clippy lane] {err}"));
                }
                if let Err(err) = tests {
                    failures.push(format!("[rust tests lane] {err}"));
                }
                if let Err(err) = checks {
                    failures.push(format!("[checks lane] {err}"));
                }
                if let Err(err) = extract {
                    failures.push(format!("[extraction/lean lane] {err}"));
                }
                Err(failures.join("\n\n"))
            }
        }
    })?;
    let workspace_test_stdout = &tests.stdout;
    // Every test's outcome and time goes to the log, green or red: the runner names the slowest
    // tests from it, and orders the next run's longest tests first by them.
    eprintln!("{workspace_test_stdout}");

    verify_checked_acceptance_targets_ran(&checks.roadmap_lock, workspace_test_stdout)?;
    if !test_output_passed_test(
        workspace_test_stdout,
        "live_vs_replay_equivalence_on_real_four_venue_tapes",
    ) {
        return Err(
            "Foundation 0/A gate failed: `live_vs_replay_equivalence_on_real_four_venue_tapes` did not pass in workspace test run"
                .to_owned(),
        );
    }

    // If `F1` is checked in ROADMAP.md, execute AcceptanceF1.lean explicitly.
    if let Some(ids) = checks.roadmap_lock["checked_ids"].as_array() {
        if ids.iter().any(|v| v.as_str() == Some("F1")) {
            check_roadmap_item_gate("F1", paths, true).map_err(|reasons| {
                format!(
                    "roadmap item `F1` marked [x] while acceptance unmet:\n  - {}",
                    reasons.join("\n  - ")
                )
            })?;
        }
    }

    // 7. Gather pins and emit manifest.
    let lean_toolchain = fs::read_to_string(paths.lean_dir.join("lean-toolchain"))
        .map_err(|err| format!("failed to read lean/lean-toolchain: {err}"))?;
    let lock_sha = sha256_file(&paths.rust_dir.join("Cargo.lock"))?;
    let charon_sha = sha256_file(&paths.charon_bin())?;
    let aeneas_sha = sha256_file(&paths.aeneas_bin())?;
    let git_head = run_checked(
        Command::new("git")
            .current_dir(&paths.repo_root)
            .args(["rev-parse", "HEAD"]),
        "git rev-parse HEAD",
    )?;
    let total_ms = t_total.elapsed().as_millis();

    let manifest = json!({
        "git_head": git_head.trim(),
        "rustc": rustc_v.trim(),
        "lean_toolchain": lean_toolchain.trim(),
        "release_profile": checks.release_profile,
        "ci_acceleration": accel.summary_json(),
        "gate_build": match gate_build {
            GateBuild::Release => "release: the shipping binaries' target, non-incremental",
            GateBuild::Land => "land: the land profile, incremental, linted by clippy-driver in the test build, each test keyed by its reach, no shipping binaries",
        },
        "roadmap_lock": checks.roadmap_lock,
        "ast_audit": checks.ast_audit,
        "test_modules": checks.test_modules,
        "pins": {
            "cargo_lock_sha256": lock_sha,
            "charon_sha256": charon_sha,
            "aeneas_sha256": aeneas_sha
        },
        "exact_model": {
            "types_sha256": formal.audit.types_sha256,
            "funs_sha256": formal.audit.funs_sha256,
            "external_templates": 0,
            "receipt_hit": formal.cached,
            "input_sha256": formal.input_sha,
            "covered_digests": formal.covered_digests,
            "approved_external_symbols": formal.audit.external_symbols.into_iter().collect::<Vec<_>>()
        },
        "no_os_build": checks.no_os,
        "crate_graph": checks.crate_graph,
        "controls": checks.controls,
        "live_vs_replay_equivalence": "verified (kalshi, polymarket-us, coinbase, ibkr)",
        "release_binaries": tests.release_binaries,
        "lean_audit": formal.lean_status,
        "timings_ms": {
            "clippy": lane_clippy_ms,
            "rust_tests_lane": tests.lane_ms,
            "rust_test_build": tests.build_ms,
            "release_binaries": tests.bins_ms,
            "rust_test_run": tests.run_ms,
            "rust_doctests": tests.doc_ms,
            "checks_and_controls": checks.elapsed_ms,
            "release_profile_read": formal.profile_ms,
            "charon_aeneas_extract": formal.extract_ms,
            "lake_build": formal.lake_ms,
            "lean_audit": formal.lean_audit_ms,
            "total": total_ms
        }
    });
    if let Some(path) = env::var_os("SEMARB_VERIFIED_MANIFEST") {
        fs::write(path, manifest.to_string()).map_err(|err| err.to_string())?;
    }
    println!(
        "{}",
        serde_json::to_string_pretty(&manifest).map_err(|err| format!("json error: {err}"))?
    );
    Ok(())
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let paths = match Paths::discover() {
        Ok(p) => p,
        Err(err) => {
            eprintln!("xtask error: {err}");
            return ExitCode::FAILURE;
        }
    };

    let result = match args.first().map(String::as_str) {
        Some("extract") => cmd_extract(&paths),
        Some("check-graph-noos") => cmd_check_graph_noos(&paths),
        Some("ci-checks") => cmd_ci_checks(&paths),
        Some("audit-ast") => {
            let mode = match args.get(1).map(String::as_str) {
                None => ast_audit::AuditMode::Check,
                Some("--shrink") => ast_audit::AuditMode::Shrink,
                Some("--init-remaining") => ast_audit::AuditMode::InitRemaining,
                Some(other) => {
                    eprintln!("unknown audit-ast flag: {other}");
                    return ExitCode::FAILURE;
                }
            };
            ast_audit::run_audit(&paths.repo_root, mode).and_then(|val| {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&val)
                        .map_err(|err| format!("json error: {err}"))?
                );
                Ok(())
            })
        }
        Some("reach") => test_reach::cmd(&args[1..]),
        Some("gate") => {
            let mut skip_lean = false;
            let mut skip_repro = false;
            let mut skip_controls = false;
            for flag in args.iter().skip(1) {
                match flag.as_str() {
                    "--skip-lean" => skip_lean = true,
                    "--skip-repro-build" => skip_repro = true,
                    "--skip-controls" => skip_controls = true,
                    other => {
                        eprintln!("unknown flag: {other}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            cmd_gate(&paths, skip_lean, skip_repro, skip_controls)
        }
        Some(other) => Err(format!(
            "unknown subcommand `{other}` (expected `extract`, `check-graph-noos`, `ci-checks`, `audit-ast`, or `gate`)"
        )),
        None => Err("usage: cargo run --release -p xtask -- <extract|check-graph-noos|ci-checks|audit-ast [--shrink|--init-remaining]|gate [--skip-lean] [--skip-repro-build] [--skip-controls]>".to_owned()),
    };

    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("xtask FAILED:\n{err}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    //! The gate's checks that need no extraction, run on this workspace as it stands, so that
    //! `cargo test` is a door to them as well as `xtask gate`. Each carries its control.

    use std::env;
    use std::fs;

    use std::path::PathBuf;

    use super::formal::lean_tokens;
    use super::{
        audit_extracted_lean, release_profile_held, run_in_tree_controls, verify_exact_no_os_build,
        verify_workspace_crate_graph, Paths,
    };

    fn paths() -> Paths {
        match Paths::discover() {
            Ok(found) => found,
            Err(err) => panic!("{err}"),
        }
    }

    /// A directory of one test's own, empty, under the system's temporary directory.
    fn scratch(name: &str) -> PathBuf {
        let directory =
            env::temp_dir().join(format!("semarb-xtask-test-{name}-{}", std::process::id()));
        if directory.exists() {
            let cleared = fs::remove_dir_all(&directory);
            assert!(cleared.is_ok(), "{cleared:?}");
        }
        let made = fs::create_dir_all(&directory);
        assert!(made.is_ok(), "{made:?}");
        directory
    }

    /// A token of Lean code is a dotted name or a literal, whole: a period joins two runs and
    /// is part of no token where it does not, and a comment gives none.
    #[test]
    fn a_lean_token_is_a_dotted_name_or_a_literal_whole() {
        let tokens = lean_tokens(
            "def f (x : Std.U8) : Result U8 := ok 1#u8 -- sorry\n/- axiom -/ .ok x. alloc.vec.Vec.push a..b",
        );
        assert_eq!(
            tokens,
            [
                "def",
                "f",
                "x",
                "Std.U8",
                "Result",
                "U8",
                "ok",
                "1#u8",
                "ok",
                "x",
                "alloc.vec.Vec.push",
                "a",
                "b",
            ]
        );
    }

    #[test]
    fn the_checked_in_model_uses_audited_lean_definitions() {
        if let Err(error) = audit_extracted_lean(&paths().lean_dir.join("Exact")) {
            panic!("{error}");
        }
    }

    /// The release profile cargo resolves for the workspace's own units is the pinned one, and
    /// a workspace with cargo's default profile is read as building `exact` without overflow
    /// checks.
    #[test]
    fn the_release_profile_cargo_resolves_is_the_pinned_one_and_a_default_one_is_not() {
        let scratch = scratch("profile");
        let result = release_profile_held(&paths(), &scratch);
        let removed = fs::remove_dir_all(&scratch);
        assert!(removed.is_ok(), "{removed:?}");
        let (_, exact_fp) = match result {
            Ok(ok) => ok,
            Err(err) => panic!("{err}"),
        };
        assert!(super::bytes_contain(
            exact_fp.as_bytes(),
            b"overflow_checks=true"
        ));
        assert!(super::bytes_contain(
            exact_fp.as_bytes(),
            b"codegen_units=1"
        ));
        assert!(super::bytes_contain(exact_fp.as_bytes(), b"deps=0"));
    }

    /// Each extraction control fails for its own reason: a crate Aeneas cannot model whole is
    /// refused for its templates, a signed remainder panics in the release binary and is refused
    /// for `I8` in its model, and the release marker is one in the binary and in the model.
    #[test]
    fn each_extraction_control_fails_for_its_own_reason() {
        let scratch = scratch("controls");
        let result = run_in_tree_controls(&paths(), &scratch);
        let removed = fs::remove_dir_all(&scratch);
        assert!(result.is_ok(), "{result:?}");
        assert!(removed.is_ok(), "{removed:?}");
    }

    /// The workspace's dependency edges are the table's, and each control workspace, whose
    /// crates break the table's cannot-clauses, is refused for exactly the edges that break
    /// them.
    #[test]
    fn the_crate_graph_is_the_table_s_and_every_forbidden_edge_is_refused() {
        let result = verify_workspace_crate_graph(&paths());
        assert!(result.is_ok(), "{result:?}");
    }

    /// `exact` builds for a target with no operating system, and a crate that uses `std` does not.
    #[test]
    fn exact_builds_with_no_os_and_a_crate_that_uses_std_does_not() {
        let scratch = scratch("noos");
        let result = verify_exact_no_os_build(&paths(), &scratch);
        let removed = fs::remove_dir_all(&scratch);
        assert!(result.is_ok(), "{result:?}");
        assert!(removed.is_ok(), "{removed:?}");
    }

    #[test]
    fn lean_audit_permits_local_payout_cell_and_refuses_forbidden_external_roots() {
        let dir = scratch("lean-audit-cell");
        let ok_types = "structure payout.Cell where\n  x : Std.U64\n";
        let ok_funs = "def f (c : payout.Cell) : Std.U64 := c.x\n";
        assert!(fs::write(dir.join("Types.lean"), ok_types).is_ok());
        assert!(fs::write(dir.join("Funs.lean"), ok_funs).is_ok());
        assert!(audit_extracted_lean(&dir).is_ok());

        for bad in [
            "def bad : core.cell.Cell := sorry\n",
            "def bad : Cell := 0\n",
            "def bad : payout.Cell.I8 := 0\n",
            "def bad : payout.Cell.sorry := 0\n",
            "def bad : SharedI8.add := 0\n",
            "def bad : Init.Data.Float := 0\n",
            "def bad : Std.I8 := 0\n",
        ] {
            assert!(fs::write(dir.join("Funs.lean"), bad).is_ok());
            assert!(
                audit_extracted_lean(&dir).is_err(),
                "expected refusal for {bad}"
            );
        }
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn crate_graph_audit_refuses_exact_build_deps_and_network_crates_in_pure_crates() {
        let exact_build_dep = vec![serde_json::json!({
            "name": "exact",
            "dependencies": [
                { "name": "cc", "kind": "build" }
            ]
        })];
        let err =
            super::audit_crate_graph(&exact_build_dep).expect_err("must refuse exact build dep");
        assert!(err.exact_depends_on.contains("cc"));

        let proposer_net = vec![
            serde_json::json!({
                "name": "exact",
                "dependencies": []
            }),
            serde_json::json!({
                "name": "proposer",
                "dependencies": [
                    { "name": "exact", "kind": null },
                    { "name": "reqwest", "kind": null }
                ]
            }),
        ];
        let err2 =
            super::audit_crate_graph(&proposer_net).expect_err("must refuse reqwest in proposer");
        assert!(err2
            .unauthorized
            .contains(&("proposer".to_owned(), "reqwest".to_owned())));
    }

    #[test]
    fn resolve_target_dir_honors_cargo_target_dir() {
        let rust = std::path::Path::new("/repo/rust");
        assert_eq!(
            super::resolve_target_dir(rust, None),
            PathBuf::from("/repo/rust/target")
        );
        assert_eq!(
            super::resolve_target_dir(rust, Some(std::ffi::OsStr::new(""))),
            PathBuf::from("/repo/rust/target")
        );
        assert_eq!(
            super::resolve_target_dir(rust, Some(std::ffi::OsStr::new("/shared/recorder-target"))),
            PathBuf::from("/shared/recorder-target")
        );
        assert_eq!(
            super::resolve_target_dir(rust, Some(std::ffi::OsStr::new("target/recorder"))),
            PathBuf::from("/repo/rust/target/recorder")
        );
    }

    #[test]
    fn release_unit_pin_requires_cgu1_on_exact_and_overflow_checks_everywhere() {
        let exact_ok = super::ReleaseUnit {
            package: "exact".to_owned(),
            target: "exact".to_owned(),
            is_lib: true,
            overflow_checks: Some(true),
            codegen_units: Some(1),
            unit_fingerprint: String::new(),
        };
        assert!(exact_ok.is_pinned());
        let exact_multi_cgu = super::ReleaseUnit {
            package: "exact".to_owned(),
            target: "exact".to_owned(),
            is_lib: true,
            overflow_checks: Some(true),
            codegen_units: Some(16),
            unit_fingerprint: String::new(),
        };
        assert!(!exact_multi_cgu.is_pinned());
        let exact_no_overflow = super::ReleaseUnit {
            package: "exact".to_owned(),
            target: "exact".to_owned(),
            is_lib: true,
            overflow_checks: Some(false),
            codegen_units: Some(1),
            unit_fingerprint: String::new(),
        };
        assert!(!exact_no_overflow.is_pinned());
        let desk_ok = super::ReleaseUnit {
            package: "desk".to_owned(),
            target: "desk".to_owned(),
            is_lib: true,
            overflow_checks: Some(true),
            codegen_units: Some(16),
            unit_fingerprint: String::new(),
        };
        assert!(desk_ok.is_pinned());
        let desk_no_overflow = super::ReleaseUnit {
            package: "desk".to_owned(),
            target: "desk".to_owned(),
            is_lib: true,
            overflow_checks: Some(false),
            codegen_units: Some(16),
            unit_fingerprint: String::new(),
        };
        assert!(!desk_no_overflow.is_pinned());
    }

    #[test]
    fn test_output_matcher_recognizes_both_cargo_test_and_nextest_formats() {
        let cargo_out = "test live_vs_replay_equivalence_on_real_four_venue_tapes ... ok\n";
        let nextest_out =
            "        PASS [   0.421s] intake::accounts live_vs_replay_equivalence_on_real_four_venue_tapes\n";
        assert!(super::test_output_passed_test(
            cargo_out,
            "live_vs_replay_equivalence_on_real_four_venue_tapes"
        ));
        assert!(super::test_output_passed_test(
            nextest_out,
            "live_vs_replay_equivalence_on_real_four_venue_tapes"
        ));
        assert!(!super::test_output_passed_test(
            "        FAIL [   0.421s] intake::accounts live_vs_replay_equivalence_on_real_four_venue_tapes\n",
            "live_vs_replay_equivalence_on_real_four_venue_tapes"
        ));
        // In a crate's one integration test binary the test sits under its file's module.
        assert!(super::test_output_passed_test(
            "        PASS [   0.421s] (12/859) intake::it accounts::live_vs_replay_equivalence_on_real_four_venue_tapes\n",
            "live_vs_replay_equivalence_on_real_four_venue_tapes"
        ));
        assert!(super::test_output_passed_test(
            "test accounts::live_vs_replay_equivalence_on_real_four_venue_tapes ... ok\n",
            "live_vs_replay_equivalence_on_real_four_venue_tapes"
        ));
        // A different test whose name merely ends the same way is not it.
        assert!(!super::test_output_passed_test(
            "        PASS [   0.421s] intake::it accounts::not_live_vs_replay_equivalence_on_real_four_venue_tapes\n",
            "live_vs_replay_equivalence_on_real_four_venue_tapes"
        ));
    }

    #[test]
    fn every_file_in_a_crates_one_test_binary_is_declared() {
        // The repository as it stands: every crate's tests/it holds only declared modules.
        let held = super::verify_test_modules_declared(&paths()).expect("declared");
        assert!(held["modules_declared"]["intake"].as_u64().is_some_and(|n| n >= 15));
        // A file dropped into tests/it with no `mod` for it is named.
        let root = env::temp_dir().join(format!("semarb-xtask-it-{}", std::process::id()));
        let it = root.join("rust").join("demo").join("tests").join("it");
        fs::create_dir_all(&it).expect("dirs");
        fs::write(it.join("main.rs"), "mod kept;\n").expect("main");
        fs::write(it.join("kept.rs"), "").expect("kept");
        fs::write(it.join("forgotten.rs"), "").expect("forgotten");
        let mut demo = paths();
        demo.rust_dir = root.join("rust");
        let err = super::verify_test_modules_declared(&demo).expect_err("forgotten is refused");
        assert!(super::bytes_contain(err.as_bytes(), b"forgotten.rs"), "{err}");
        fs::write(it.join("main.rs"), "mod kept;\nmod forgotten;\n").expect("main");
        assert!(super::verify_test_modules_declared(&demo).is_ok());
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn roadmap_lock_passes_current_and_refuses_tampering_or_premature_checkoff() {
        let p = paths();
        assert!(super::verify_roadmap_lock(&p, false).is_ok());
        // Synthetic empty root has zero acceptance suites: EVERY track item must be refused.
        let empty_root = scratch("roadmap-empty-root");
        let empty_paths = Paths {
            repo_root: empty_root.clone(),
            rust_dir: empty_root.join("rust"),
            lean_dir: empty_root.join("lean"),
            aeneas_dir: p.aeneas_dir.clone(),
            cargo_bin: p.cargo_bin.clone(),
            lake_bin: p.lake_bin.clone(),
            path_env: p.path_env.clone(),
        };
        for id in [
            "B1", "B2", "B3", "C1", "C2", "C3", "D1", "D2", "D3", "D4", "E1", "E2", "E3", "F1",
            "F2",
        ] {
            assert!(
                super::check_roadmap_item_gate(id, &empty_paths, false).is_err(),
                "expected refusal on empty root for {id}"
            );
        }
        // On live repo, C1's executable acceptance suites exist while all remaining B..F items stay refused.
        assert!(super::check_roadmap_item_gate("C1", &p, false).is_ok());
        for id in [
            "B1", "B2", "B3", "C2", "C3", "D1", "D2", "D3", "D4", "E1", "E2", "E3", "F1", "F2",
        ] {
            assert!(
                super::check_roadmap_item_gate(id, &p, false).is_err(),
                "expected premature checkoff refusal for {id}"
            );
        }
        let _ = fs::remove_dir_all(&empty_root);
    }

    #[test]
    fn lean_disk_module_walk_and_exact_input_digest_are_complete_and_sensitive() {
        let p = paths();
        let mods = super::collect_lean_disk_modules(&p.lean_dir).expect("walk lean dir");
        assert!(mods.contains("Exact.Types"));
        assert!(mods.contains("Exact.Funs"));
        assert!(mods.contains("SemArb.World.Amount"));
        assert!(mods.contains("S1.CanonicalRealization"));
        assert!(mods.contains("PortChecks.SetRepresentation"));

        let fp_a = "edition=\"2021\"|features=[]|deps=0|overflow_checks=true|codegen_units=1";
        let fp_b = "edition=\"2021\"|features=[]|deps=0|overflow_checks=true|codegen_units=16";
        let (d1, e_map) =
            super::exact_extraction_input_digests(&p, "rustc-a", fp_a).expect("digest a");
        let d2 = super::exact_extraction_input_sha256(&p, "rustc-a", fp_a).expect("digest a2");
        let d3 = super::exact_extraction_input_sha256(&p, "rustc-b", fp_a).expect("digest b");
        let d4 = super::exact_extraction_input_sha256(&p, "rustc-a", fp_b).expect("digest fp");
        assert_eq!(d1, d2);
        assert_ne!(d1, d3, "rustc change must invalidate extraction digest");
        assert_ne!(
            d1, d4,
            "exact profile change must invalidate extraction digest"
        );
        assert!(e_map.contains_key("rust/xtask/src/formal.rs"));
        assert!(e_map.contains_key("exact_release_unit"));
        assert!(
            !e_map.contains_key("rust/xtask/src/main.rs"),
            "unrelated main.rs edits must not invalidate formal extraction receipt"
        );
        assert!(
            !e_map.contains_key("rust/Cargo.lock"),
            "unrelated workspace Cargo.lock edits must not invalidate zero-dep exact receipt"
        );

        let (n1, n_map) = super::no_os_input_digests(&p, "rustc-a", fp_a).expect("no-os digest a");
        let (n2, _) = super::no_os_input_digests(&p, "rustc-b", fp_a).expect("no-os digest b");
        let (n3, _) = super::no_os_input_digests(&p, "rustc-a", fp_b).expect("no-os digest fp");
        assert_ne!(n1, n2, "rustc change must invalidate no-OS digest");
        assert_ne!(n1, n3, "exact profile change must invalidate no-OS digest");
        assert!(n_map.contains_key("rust/exact/src"));
        assert!(n_map.contains_key("rust/xtask/controls/std_in_noos"));
        assert!(n_map.contains_key("rust/xtask/src/formal.rs"));
        assert!(!n_map.contains_key("rust/xtask/src/main.rs"));

        let (c1, c_map) = super::controls_input_digests(&p, "rustc-a").expect("controls digest a");
        let (c2, _) = super::controls_input_digests(&p, "rustc-b").expect("controls digest b");
        assert_ne!(c1, c2, "rustc change must invalidate controls digest");
        assert!(c_map.contains_key("rust/xtask/controls/unmodeled_external"));
        assert!(c_map.contains_key("rust/xtask/controls/signed_rem_divergence"));
        assert!(c_map.contains_key("rust/xtask/controls/release_cfg_probe"));
        assert!(c_map.contains_key("rust/xtask/src/formal.rs"));
        assert!(!c_map.contains_key("rust/xtask/src/main.rs"));
    }
}
