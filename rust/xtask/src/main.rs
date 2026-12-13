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

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::thread;
use std::time::Instant;

use serde_json::{json, Value};
use sha2::{Digest, Sha256};

/// Positive allowlist of verified external Lean symbols permitted inside `exact`'s Aeneas model.
/// Any dotted reference outside this set causes the gate to fail.
const ALLOWED_EXTERNAL_SYMBOLS: &[&str] = &[
    "Aeneas.Std",
    "Array.index_usize",
    "Array.make",
    "Array.to_slice",
    "SharedUsize.Insts.CoreOpsArithAddUsizeUsize.add",
    "Slice.index_usize",
    "Slice.len",
    "Std.Array.empty",
    "Std.U8",
    "Std.U16",
    "Std.U32",
    "Std.U64",
    "Std.U128",
    "Std.Usize",
    "U8.checked_add",
    "U8.checked_sub",
    "U8.checked_mul",
    "U16.checked_add",
    "U16.checked_sub",
    "U16.checked_mul",
    "U32.checked_add",
    "U32.checked_sub",
    "U32.checked_mul",
    "U64.checked_add",
    "U64.checked_sub",
    "U64.checked_mul",
    "U128.checked_add",
    "U128.checked_sub",
    "U128.checked_mul",
    "Usize.checked_add",
    "Usize.checked_sub",
    "Usize.checked_mul",
    "alloc.boxed.Box",
    "alloc.vec.CloneVec.clone",
    "alloc.vec.IntoIteratorVec.into_iter",
    "alloc.vec.Vec",
    "alloc.vec.Vec.deref",
    "alloc.vec.Vec.index",
    "alloc.vec.Vec.index_mut",
    "alloc.vec.Vec.is_empty",
    "alloc.vec.Vec.len",
    "alloc.vec.Vec.new",
    "alloc.vec.Vec.push",
    "alloc.vec.into_iter.IntoIter",
    "alloc.vec.into_iter.IteratorIntoIter.next",
    "alloc.vec.partial_eq.PartialEqVec.eq",
    "core.clone.Clone",
    "core.clone.CloneBool",
    "core.clone.CloneU8",
    "core.clone.CloneU16",
    "core.clone.CloneU32",
    "core.clone.CloneU64",
    "core.clone.CloneU128",
    "core.clone.CloneUsize",
    "core.clone.CloneallocvecVec",
    "core.clone.impls.CloneBool.clone",
    "core.clone.impls.CloneU8.clone",
    "core.clone.impls.CloneU16.clone",
    "core.clone.impls.CloneU32.clone",
    "core.clone.impls.CloneU64.clone",
    "core.clone.impls.CloneU128.clone",
    "core.clone.impls.CloneUsize.clone",
    "core.cmp.Eq",
    "core.cmp.Eq.assert_fields_are_eq.default",
    "core.cmp.PartialEq",
    "core.cmp.PartialEqBool",
    "core.cmp.PartialEqU8",
    "core.cmp.PartialEqU16",
    "core.cmp.PartialEqU32",
    "core.cmp.PartialEqU64",
    "core.cmp.PartialEqU128",
    "core.cmp.PartialEqUsize",
    "core.cmp.PartialEqVec",
    "core.cmp.impls.PartialEqBool.eq",
    "core.cmp.impls.PartialEqShared.eq",
    "core.cmp.impls.PartialEqU8.eq",
    "core.cmp.impls.PartialEqU16.eq",
    "core.cmp.impls.PartialEqU32.eq",
    "core.cmp.impls.PartialEqU64.eq",
    "core.cmp.impls.PartialEqU128.eq",
    "core.cmp.impls.PartialEqUsize.eq",
    "core.convert.num.FromU128U64.from",
    "core.convert.num.FromU64U32.from",
    "core.convert.num.FromU64U16.from",
    "core.convert.num.FromU64U8.from",
    "core.marker.Copy",
    "core.marker.StructuralPartialEq",
    "core.num.U128.from_le_bytes",
    "core.num.U128.to_le_bytes",
    "core.num.U64.MAX",
    "core.num.U64.from_le_bytes",
    "core.num.U64.to_le_bytes",
    "core.num.U32.from_le_bytes",
    "core.num.U32.to_le_bytes",
    "core.option.Option.is_some",
    "core.slice.Slice.is_empty",
    "core.slice.index.SliceIndexUsizeSlice",
];

/// The first segments of the dotted names held strictly to `ALLOWED_EXTERNAL_SYMBOLS`: a name of
/// more than one segment whose first segment is one of these is a reference into an audited
/// library.
const AUDITED_EXTERNAL_ROOTS: &[&str] = &[
    "core",
    "alloc",
    "std",
    "Std",
    "Aeneas",
    "Init",
    "Lean",
    "Batteries",
    "Float",
    "String",
    "U8",
    "U16",
    "U32",
    "U64",
    "U128",
    "Usize",
    "I8",
    "I16",
    "I32",
    "I64",
    "I128",
    "Isize",
    "F32",
    "F64",
    "SharedU8",
    "SharedU16",
    "SharedU32",
    "SharedU64",
    "SharedU128",
    "SharedUsize",
    "SharedI8",
    "SharedI16",
    "SharedI32",
    "SharedI64",
    "SharedI128",
    "SharedIsize",
    "SharedF32",
    "SharedF64",
    "UScalar",
    "IScalar",
    "Slice",
    "Array",
];

/// The two files of an extracted model. A directory Aeneas wrote a model into holds these and
/// nothing else.
const MODEL_FILES: [&str; 2] = ["Types.lean", "Funs.lean"];

/// The files Aeneas writes beside a model for what it could not model, to be filled in by hand.
const EXTERNAL_TEMPLATES: [&str; 2] = ["TypesExternal_Template.lean", "FunsExternal_Template.lean"];

/// The line a release binary built with overflow checks prints where a remainder overflows.
const REMAINDER_OVERFLOW: &str = "attempt to calculate the remainder with overflow";

/// The compiler's code for a crate it cannot find.
const CRATE_NOT_FOUND: &str = "E0463";

/// Standalone tokens strictly disallowed in `exact`'s extracted Lean model.
/// Only unsigned scalars (`U8`, `U16`, `U32`, `U64`, `U128`, `Usize`) are permitted.
const FORBIDDEN_STANDALONE_TOKENS: &[&str] = &[
    "axiom",
    "sorry",
    "sorryAx",
    "I8",
    "I16",
    "I32",
    "I64",
    "I128",
    "Isize",
    "IScalar",
    "F32",
    "F64",
    "Str",
    "Wrapping",
    "Saturating",
    "HashMap",
    "BTreeMap",
    "BTreeSet",
    "RefCell",
    "Cell",
];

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
    ("judge", "reading"),
    ("latent", "exact"),
    ("latent", "reading"),
    ("latent", "view"),
    ("proposer", "exact"),
    ("reading", "exact"),
    ("reading", "view"),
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

const NO_OS_TARGET: &str = "aarch64-unknown-none";

struct Paths {
    repo_root: PathBuf,
    rust_dir: PathBuf,
    lean_dir: PathBuf,
    aeneas_dir: PathBuf,
    cargo_bin: PathBuf,
    lake_bin: PathBuf,
    path_env: String,
}

impl Paths {
    fn discover() -> Result<Paths, String> {
        let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let rust_dir = manifest_dir
            .parent()
            .ok_or_else(|| "cannot locate rust/ directory".to_owned())?
            .to_path_buf();
        let repo_root = rust_dir
            .parent()
            .ok_or_else(|| "cannot locate repository root".to_owned())?
            .to_path_buf();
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

    fn charon_bin(&self) -> PathBuf {
        self.aeneas_dir.join("charon")
    }

    fn aeneas_bin(&self) -> PathBuf {
        self.aeneas_dir.join("aeneas")
    }
}

fn sha256_bytes(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    let digest = hasher.finalize();
    let mut out = String::with_capacity(64);
    for byte in digest {
        out.push_str(&format!("{byte:02x}"));
    }
    out
}

fn sha256_file(path: &Path) -> Result<String, String> {
    let bytes =
        fs::read(path).map_err(|err| format!("failed to read {}: {err}", path.display()))?;
    Ok(sha256_bytes(&bytes))
}

fn run_checked(cmd: &mut Command, label: &str) -> Result<String, String> {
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

/// Optional zero-semantics-change CI acceleration (`sccache`, `cargo-nextest`, Linux `mold`/`ld.lld`).
/// Never touches Charon/Aeneas extraction (`extract_crate_to` explicitly clears `RUSTC_WRAPPER`
/// and `RUSTFLAGS`). Never wraps `clippy-driver` with `sccache` (sccache rejects clippy-driver's
/// `rustc` + input argument pair as `multiple input files`). Applies identical `RUSTFLAGS` across
/// `clippy`, `nextest`, and `build` so Cargo never invalidates fingerprints between phases.
struct CiAccel {
    sccache_bin: Option<PathBuf>,
    sccache_dir: Option<PathBuf>,
    nextest_bin: Option<PathBuf>,
    linux_linker: Option<&'static str>,
}

impl CiAccel {
    fn detect(paths: &Paths) -> Self {
        let no_sccache = matches!(env::var("SEMARB_NO_SCCACHE").as_deref(), Ok("1" | "true"));
        let sccache_bin = if no_sccache {
            None
        } else {
            match env::var("RUSTC_WRAPPER") {
                Ok(val) if !val.is_empty() => Some(PathBuf::from(val)),
                Ok(_) | Err(_) => find_executable(&paths.path_env, "sccache"),
            }
        };
        let sccache_dir = if sccache_bin.is_some() {
            match env::var("SCCACHE_DIR") {
                Ok(val) if !val.is_empty() => Some(PathBuf::from(val)),
                Ok(_) | Err(_) => {
                    let fast_cache = PathBuf::from("/fast/sccache");
                    if Path::new("/fast").is_dir() {
                        Some(fast_cache)
                    } else {
                        match env::var("HOME") {
                            Ok(h) if !h.is_empty() => {
                                Some(PathBuf::from(h).join(".cache").join("semarb-sccache"))
                            }
                            Ok(_) | Err(_) => None,
                        }
                    }
                }
            }
        } else {
            None
        };
        let no_nextest = matches!(env::var("SEMARB_NO_NEXTEST").as_deref(), Ok("1" | "true"));
        let nextest_bin = if no_nextest {
            None
        } else {
            find_executable(&paths.path_env, "cargo-nextest")
        };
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
        Self {
            sccache_bin,
            sccache_dir,
            nextest_bin,
            linux_linker,
        }
    }

    fn apply_rustflags(&self, cmd: &mut Command) {
        if let Some(linker) = self.linux_linker {
            let arg = format!("-C link-arg=-fuse-ld={linker}");
            let joined = match env::var("RUSTFLAGS") {
                Ok(v) if !v.trim().is_empty() => format!("{v} {arg}"),
                Ok(_) | Err(_) => arg,
            };
            cmd.env("RUSTFLAGS", joined);
        }
    }

    fn apply(&self, cmd: &mut Command, use_sccache: bool) {
        self.apply_rustflags(cmd);
        if use_sccache {
            if let Some(ref wrapper) = self.sccache_bin {
                cmd.env("RUSTC_WRAPPER", wrapper);
                if let Some(ref dir) = self.sccache_dir {
                    let _ = fs::create_dir_all(dir);
                    cmd.env("SCCACHE_DIR", dir);
                    cmd.env("SCCACHE_CACHE_SIZE", "40G");
                }
            }
        } else {
            cmd.env_remove("RUSTC_WRAPPER");
        }
    }

    fn summary_json(&self) -> Value {
        json!({
            "sccache": self.sccache_bin.is_some(),
            "nextest": self.nextest_bin.is_some(),
            "linux_linker": self.linux_linker,
            "linux_lld": self.linux_linker.is_some(),
            "exact_codegen_units": 1,
            "workspace_codegen_units": 16
        })
    }
}

fn test_output_passed_test(output: &str, test_name: &str) -> bool {
    let cargo_marker = format!("test {test_name} ... ok");
    output.lines().any(|line| {
        let t = line.trim();
        if t == cargo_marker {
            return true;
        }
        let mut toks = t.split_whitespace();
        toks.next() == Some("PASS") && toks.last() == Some(test_name)
    })
}
/// Strip Lean `-- ...` line comments and nested `/- ... -/` block comments without regex.
fn strip_lean_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(len);
    let mut i: usize = 0;
    let mut block_depth: usize = 0;
    while i < len {
        if block_depth > 0 {
            if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                block_depth += 1;
                i += 2;
            } else if i + 1 < len && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                i += 2;
            } else {
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
        } else if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth = 1;
            i += 2;
        } else if i + 1 < len && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
        } else {
            out.push(char::from(bytes[i]));
            i += 1;
        }
    }
    out
}

/// The names and literals of Lean code, its comments left out. A token is one or more runs of
/// letters, digits, `_` and `#`, joined where a single period stands between two runs
/// (`Std.U8`, `alloc.vec.Vec.push`, `1#u8`). A period anywhere else ends a token and is part of
/// none.
fn lean_tokens(src: &str) -> Vec<String> {
    let clean = strip_lean_comments(src);
    let mut tokens = Vec::new();
    let mut current = String::new();
    // A period has been read after the token so far. It joins the token to a run that follows.
    let mut period = false;
    for ch in clean.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' || ch == '#' {
            if period {
                current.push('.');
                period = false;
            }
            current.push(ch);
        } else if ch == '.' && !current.is_empty() && !period {
            period = true;
        } else {
            if !current.is_empty() {
                tokens.push(std::mem::take(&mut current));
            }
            period = false;
        }
    }
    if !current.is_empty() {
        tokens.push(current);
    }
    tokens
}

/// The parts of a token: what stands between its periods and its `#`.
fn parts_of(token: &str) -> impl Iterator<Item = &str> {
    token.split(['.', '#'])
}

struct ExtractionAudit {
    external_symbols: BTreeSet<String>,
    types_sha256: String,
    funs_sha256: String,
}

/// One thing an extracted model holds that it may not.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Violation {
    /// A token with a part that is one of `FORBIDDEN_STANDALONE_TOKENS`.
    Forbidden { file: &'static str, token: String },
    /// A reference into an audited library that `ALLOWED_EXTERNAL_SYMBOLS` does not have.
    Unapproved { file: &'static str, token: String },
}

impl fmt::Display for Violation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Violation::Forbidden { file, token } => {
                write!(f, "{file}: forbidden token `{token}`")
            }
            Violation::Unapproved { file, token } => write!(
                f,
                "{file}: unapproved external symbol `{token}` (not in positive allowlist)"
            ),
        }
    }
}

/// Why an extracted model is refused.
#[derive(Debug)]
enum ExtractionRefusal {
    /// The directory, or one of the model's two files, could not be read.
    Unreadable(String),
    /// The directory holds other files than the model's two, by name.
    OtherFiles(BTreeSet<String>),
    /// What the model's code holds that it may not.
    Violations(BTreeSet<Violation>),
}

impl fmt::Display for ExtractionRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ExtractionRefusal::Unreadable(why) => write!(f, "{why}"),
            ExtractionRefusal::OtherFiles(names) => {
                write!(
                    f,
                    "the extraction holds files other than Types.lean and Funs.lean:"
                )?;
                for name in names {
                    write!(f, " {name}")?;
                }
                Ok(())
            }
            ExtractionRefusal::Violations(found) => {
                write!(f, "positive allowlist audit failed:")?;
                for violation in found {
                    write!(f, "\n  {violation}")?;
                }
                Ok(())
            }
        }
    }
}

/// Audit a directory produced by `aeneas -backend lean -split-files`:
/// 1. It holds `Types.lean` and `Funs.lean` and no other file (what Aeneas could not model it
///    writes as a template beside them, so a template is a file that is not one of the two);
/// 2. No token has a forbidden part (`axiom`, `sorry`, `I8..Isize`, `F32/F64`, `Wrapping`, ...);
/// 3. Every dotted reference into an audited library is one of `ALLOWED_EXTERNAL_SYMBOLS`.
fn audit_extracted_lean(lean_out_dir: &Path) -> Result<ExtractionAudit, ExtractionRefusal> {
    let entries = fs::read_dir(lean_out_dir).map_err(|err| {
        ExtractionRefusal::Unreadable(format!("failed to read {}: {err}", lean_out_dir.display()))
    })?;
    let mut others = BTreeSet::new();
    for entry in entries {
        let entry = entry
            .map_err(|err| ExtractionRefusal::Unreadable(format!("dir entry error: {err}")))?;
        let name = entry.file_name().to_string_lossy().into_owned();
        if !MODEL_FILES.contains(&name.as_str()) {
            others.insert(name);
        }
    }
    if !others.is_empty() {
        return Err(ExtractionRefusal::OtherFiles(others));
    }

    let read = |file: &str| {
        let path = lean_out_dir.join(file);
        fs::read_to_string(&path).map_err(|err| {
            ExtractionRefusal::Unreadable(format!("missing {}: {err}", path.display()))
        })
    };
    let types_src = read("Types.lean")?;
    let funs_src = read("Funs.lean")?;

    let allowed: BTreeSet<&str> = ALLOWED_EXTERNAL_SYMBOLS.iter().copied().collect();
    let forbidden: BTreeSet<&str> = FORBIDDEN_STANDALONE_TOKENS.iter().copied().collect();
    let audited: BTreeSet<&str> = AUDITED_EXTERNAL_ROOTS.iter().copied().collect();

    let mut found_externals = BTreeSet::new();
    let mut violations = BTreeSet::new();

    for (file, src) in [("Types.lean", &types_src), ("Funs.lean", &funs_src)] {
        for token in lean_tokens(src) {
            let mut segments = token.split('.');
            let root = segments.next();
            let dotted = segments.next().is_some();
            let is_audited_external = dotted && root.is_some_and(|root| audited.contains(root));
            // Allow `payout.Cell` (our local struct `exact::payout::Cell`) ONLY at segment 1
            // following segment 0 == `"payout"`, while still checking every OTHER segment/part
            // of the token so `payout.Cell.I8` or `payout.Cell.sorry` can never bypass the gate!
            let has_forbidden = {
                let mut prev_seg: Option<&str> = None;
                let mut bad = false;
                for (idx, seg) in token.split('.').enumerate() {
                    let is_local_cell_seg =
                        idx == 1 && prev_seg == Some("payout") && seg == "Cell";
                    if !is_local_cell_seg && seg.split('#').any(|part| forbidden.contains(part)) {
                        bad = true;
                        break;
                    }
                    prev_seg = Some(seg);
                }
                bad
            };
            if has_forbidden {
                violations.insert(Violation::Forbidden { file, token });
                continue;
            }
            if is_audited_external {
                if allowed.contains(token.as_str()) {
                    found_externals.insert(token);
                } else {
                    violations.insert(Violation::Unapproved { file, token });
                }
            }
        }
    }

    if !violations.is_empty() {
        return Err(ExtractionRefusal::Violations(violations));
    }

    Ok(ExtractionAudit {
        external_symbols: found_externals,
        types_sha256: sha256_bytes(types_src.as_bytes()),
        funs_sha256: sha256_bytes(funs_src.as_bytes()),
    })
}

/// Persistent per-stage Cargo cache root inside the active target directory so Charon, no-OS,
/// and in-tree controls keep warm dependency artifacts without colliding with the main workspace
/// build lock or leaving artifacts in source directories.
fn xtask_cache_dir(paths: &Paths, bucket: &str) -> PathBuf {
    let target = resolve_target_dir(&paths.rust_dir, env::var_os("CARGO_TARGET_DIR").as_deref());
    target.join("xtask-cache").join(bucket)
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

fn extract_crate_to(
    paths: &Paths,
    work_dir: &Path,
    crate_stem: &str,
    extra_cargo_args: &[&str],
    out_dir: &Path,
    charon_cache_bucket: Option<&str>,
) -> Result<(), String> {
    if out_dir.exists() {
        fs::remove_dir_all(out_dir)
            .map_err(|err| format!("failed to clear {}: {err}", out_dir.display()))?;
    }
    fs::create_dir_all(out_dir)
        .map_err(|err| format!("failed to create {}: {err}", out_dir.display()))?;

    let llbc_path = out_dir.join(format!("{crate_stem}.llbc"));
    let (charon_target, cleanup_target) = match charon_cache_bucket {
        Some(bucket) => (xtask_cache_dir(paths, bucket), false),
        None => (out_dir.join("charon-target"), true),
    };
    let mut charon = Command::new(paths.charon_bin());
    charon
        .current_dir(work_dir)
        .env("PATH", &paths.path_env)
        .env_remove("RUSTC_WRAPPER")
        .env_remove("RUSTFLAGS")
        .env("CARGO_INCREMENTAL", "0")
        .env("CARGO_TARGET_DIR", &charon_target)
        .arg("cargo")
        .arg("--preset=aeneas")
        .arg("--dest-file")
        .arg(&llbc_path)
        .arg("--")
        .arg("--release");
    for arg in extra_cargo_args {
        charon.arg(arg);
    }
    run_checked(&mut charon, "charon --release extraction")?;

    let mut aeneas = Command::new(paths.aeneas_bin());
    aeneas
        .current_dir(work_dir)
        .env("PATH", &paths.path_env)
        .arg("-backend")
        .arg("lean")
        .arg("-split-files")
        .arg("-abort-on-error")
        .arg("-warnings-as-errors")
        .arg("-dest")
        .arg(out_dir)
        .arg(&llbc_path);
    run_checked(&mut aeneas, "aeneas Lean generation")?;

    fs::remove_file(&llbc_path).map_err(|err| format!("failed to remove temporary llbc: {err}"))?;
    if cleanup_target && charon_target.exists() {
        fs::remove_dir_all(&charon_target)
            .map_err(|err| format!("failed to remove charon's build directory: {err}"))?;
    }
    Ok(())
}

/// A unit of one of a workspace's own packages in the release build cargo resolves there, with
/// the two settings of its profile the proofs are of.
#[derive(Debug, Clone, PartialEq, Eq)]
struct ReleaseUnit {
    package: String,
    target: String,
    overflow_checks: Option<bool>,
    codegen_units: Option<u64>,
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
        // A unit of a package that is not the workspace's own is a dependency's.
        let Some(package) = members.get(id) else {
            continue;
        };
        let Some(target) = unit.pointer("/target/name").and_then(Value::as_str) else {
            return Err(format!(
                "cargo's unit graph has a unit of `{package}` with no target"
            ));
        };
        // Running a build script compiles nothing: the script was built by its own unit, and the
        // profile cargo states for the running is none any code is built with.
        if unit.get("mode").and_then(Value::as_str) == Some("run-custom-build") {
            continue;
        }
        found.push(ReleaseUnit {
            package: package.clone(),
            target: target.to_owned(),
            overflow_checks: unit
                .pointer("/profile/overflow_checks")
                .and_then(Value::as_bool),
            codegen_units: unit
                .pointer("/profile/codegen_units")
                .and_then(Value::as_u64),
        });
    }
    Ok(found)
}

/// The release configuration the proofs are of (`overflow-checks = true`, `codegen-units = 1`)
/// is the one cargo resolves for every unit of the workspace's own packages, `exact` among them.
/// The control is the `forbidden_edge` workspace, whose release profile is cargo's own default:
/// the same reading has to find its `exact` built without overflow checks.
fn release_profile_held(paths: &Paths, scratch: &Path) -> Result<Value, String> {
    let units = release_units(paths, &paths.rust_dir, scratch)?;
    if !units.iter().any(|unit| unit.package == "exact") {
        return Err(
            "release profile: the graph read has no unit of `exact`, so nothing was held"
                .to_owned(),
        );
    }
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
    Ok(json!({
        "overflow_checks": true,
        "codegen_units": 1,
        "exact_codegen_units": 1,
        "workspace_codegen_units": 16,
        "units_held": units.len(),
        "default_profile_refused": true
    }))
}

fn verify_release_profile_pin(paths: &Paths) -> Result<Value, String> {
    let scratch = env::temp_dir().join(format!("semarb-xtask-profile-{}", std::process::id()));
    if scratch.exists() {
        let _ = fs::remove_dir_all(&scratch);
    }
    fs::create_dir_all(&scratch).map_err(|err| format!("failed to create scratch dir: {err}"))?;
    let held = release_profile_held(paths, &scratch);
    let _ = fs::remove_dir_all(&scratch);
    held
}

/// Whether cargo's JSON messages (`--message-format=json`, one object to a line) hold a compiler
/// diagnostic of this error code.
fn has_compiler_error(messages: &str, code: &str) -> bool {
    messages.lines().any(|line| {
        let Ok(message) = serde_json::from_str::<Value>(line) else {
            return false;
        };
        message.get("reason").and_then(Value::as_str) == Some("compiler-message")
            && message
                .pointer("/message/code/code")
                .and_then(Value::as_str)
                == Some(code)
    })
}

fn run_in_tree_controls(paths: &Paths, scratch_root: &Path) -> Result<Value, String> {
    let controls_dir = paths.rust_dir.join("xtask").join("controls");
    // Run all three isolated in-tree controls concurrently with persistent per-control caches.
    thread::scope(|scope| {
        let h_unmodeled = scope.spawn(|| -> Result<String, String> {
            // Control 1: unmodeled_external MUST fail Aeneas zero-template / positive allowlist check.
            let unmodeled_dir = controls_dir.join("unmodeled_external");
            let unmodeled_out = scratch_root.join("ctrl_unmodeled");
            extract_crate_to(
                paths,
                &unmodeled_dir,
                "unmodeled_external",
                &["--lib"],
                &unmodeled_out,
                Some("ctrl-unmodeled-charon"),
            )?;
            let unmodeled_refusal = match audit_extracted_lean(&unmodeled_out) {
                Ok(_) => {
                    return Err(
                        "control failure: `unmodeled_external` unexpectedly passed positive allowlist"
                            .to_owned(),
                    );
                }
                Err(refusal) => refusal,
            };
            let for_its_templates = match &unmodeled_refusal {
                ExtractionRefusal::OtherFiles(names) => names
                    .iter()
                    .all(|name| EXTERNAL_TEMPLATES.contains(&name.as_str())),
                ExtractionRefusal::Unreadable(_) | ExtractionRefusal::Violations(_) => false,
            };
            if !for_its_templates {
                return Err(format!(
                    "control failure: `unmodeled_external` failed for wrong reason: {unmodeled_refusal}"
                ));
            }
            Ok(unmodeled_refusal.to_string())
        });

        let h_rem = scope.spawn(|| -> Result<String, String> {
            // Control 2: signed_rem_divergence (Finding 2b):
            //   (a) Release binary MUST panic on `i8::MIN % -1` with overflow checks enabled;
            //   (b) Charon/Aeneas extraction succeeds, and positive allowlist MUST reject `I8`.
            let rem_dir = controls_dir.join("signed_rem_divergence");
            let rem_target = xtask_cache_dir(paths, "ctrl-rem-build");
            let mut rem_build = Command::new(&paths.cargo_bin);
            rem_build
                .current_dir(&rem_dir)
                .env("PATH", &paths.path_env)
                .env("CARGO_INCREMENTAL", "0")
                .env("CARGO_TARGET_DIR", &rem_target)
                .args(["build", "--release", "--bin", "signed_rem_divergence"]);
            run_checked(&mut rem_build, "control build signed_rem_divergence")?;
            let rem_bin = rem_target.join("release").join("signed_rem_divergence");
            let rem_run = Command::new(&rem_bin)
                .output()
                .map_err(|err| format!("failed to run signed_rem_divergence: {err}"))?;
            if rem_run.status.success() {
                return Err(
                    "control failure: release binary did not panic on `i8::MIN % -1` (overflow checks off?)"
                        .to_owned(),
                );
            }
            let rem_stderr = String::from_utf8_lossy(&rem_run.stderr).into_owned();
            if !rem_stderr.lines().any(|line| line == REMAINDER_OVERFLOW) {
                return Err(format!(
                    "control failure: `i8::MIN % -1` failed without overflow panic: {rem_stderr}"
                ));
            }
            let rem_out = scratch_root.join("ctrl_rem_lean");
            extract_crate_to(
                paths,
                &rem_dir,
                "signed_rem_divergence",
                &["--lib"],
                &rem_out,
                Some("ctrl-rem-charon"),
            )?;
            let rem_refusal = match audit_extracted_lean(&rem_out) {
                Ok(_) => {
                    return Err(
                        "control failure: `signed_rem_divergence` unexpectedly passed positive allowlist"
                            .to_owned(),
                    );
                }
                Err(refusal) => refusal,
            };
            let for_its_signed_scalar = match &rem_refusal {
                ExtractionRefusal::Violations(found) => {
                    found.iter().any(|violation| match violation {
                        Violation::Forbidden { file: _, token } => {
                            parts_of(token).any(|part| part == "I8")
                        }
                        Violation::Unapproved { file: _, token: _ } => false,
                    })
                }
                ExtractionRefusal::Unreadable(_) | ExtractionRefusal::OtherFiles(_) => false,
            };
            if !for_its_signed_scalar {
                return Err(format!(
                    "control failure: `signed_rem_divergence` failed for wrong reason: {rem_refusal}"
                ));
            }
            Ok(rem_refusal.to_string())
        });

        let h_cfg = scope.spawn(|| -> Result<(), String> {
            // Control 3: release_cfg_probe:
            //   (a) Release binary returns "1";
            //   (b) Charon/Aeneas `--release` extraction passes positive allowlist and emits `1#u8`.
            let cfg_dir = controls_dir.join("release_cfg_probe");
            let cfg_target = xtask_cache_dir(paths, "ctrl-cfg-build");
            let mut cfg_build = Command::new(&paths.cargo_bin);
            cfg_build
                .current_dir(&cfg_dir)
                .env("PATH", &paths.path_env)
                .env("CARGO_INCREMENTAL", "0")
                .env("CARGO_TARGET_DIR", &cfg_target)
                .args(["build", "--release", "--bin", "release_cfg_probe"]);
            run_checked(&mut cfg_build, "control build release_cfg_probe")?;
            let cfg_bin = cfg_target.join("release").join("release_cfg_probe");
            let cfg_stdout =
                run_checked(&mut Command::new(&cfg_bin), "control run release_cfg_probe")?;
            if cfg_stdout.trim() != "1" {
                return Err(format!(
                    "control failure: release_cfg_probe returned {:?}, expected \"1\"",
                    cfg_stdout.trim()
                ));
            }
            let cfg_out = scratch_root.join("ctrl_cfg_lean");
            extract_crate_to(
                paths,
                &cfg_dir,
                "release_cfg_probe",
                &["--lib"],
                &cfg_out,
                Some("ctrl-cfg-charon"),
            )?;
            let _ = audit_extracted_lean(&cfg_out).map_err(|refusal| refusal.to_string())?;
            let cfg_funs = fs::read_to_string(cfg_out.join("Funs.lean"))
                .map_err(|err| format!("failed to read release_cfg_probe Funs.lean: {err}"))?;
            let cfg_tokens = lean_tokens(&cfg_funs);
            let says_one = cfg_tokens.iter().any(|token| token == "1#u8");
            let says_zero = cfg_tokens.iter().any(|token| token == "0#u8");
            if !says_one || says_zero {
                return Err(format!(
                    "control failure: release_cfg_probe Lean extraction did not reflect release cfg:\n{cfg_funs}"
                ));
            }
            Ok(())
        });

        let unmodeled_err = h_unmodeled
            .join()
            .map_err(|_| "unmodeled_external control thread panicked".to_owned())??;
        let rem_allowlist_err = h_rem
            .join()
            .map_err(|_| "signed_rem_divergence control thread panicked".to_owned())??;
        h_cfg
            .join()
            .map_err(|_| "release_cfg_probe control thread panicked".to_owned())??;

        Ok(json!({
            "unmodeled_external_rejected": unmodeled_err,
            "signed_rem_release_panicked": true,
            "signed_rem_allowlist_rejected": rem_allowlist_err,
            "release_cfg_probe_rust_and_lean_agree_on_1": true
        }))
    })
}

/// Gate §6.1: Verify `exact` compiles cleanly with no OS (`--target aarch64-unknown-none`)
/// AND verify the in-tree negative control `std_in_noos` (`std::time::SystemTime::now()`) FAILS
/// on the same target for missing `std`.
fn verify_exact_no_os_build(paths: &Paths, _scratch_root: &Path) -> Result<Value, String> {
    let noos_target = xtask_cache_dir(paths, "noos-exact");
    let ctrl_dir = paths
        .rust_dir
        .join("xtask")
        .join("controls")
        .join("std_in_noos");
    let ctrl_target = xtask_cache_dir(paths, "noos-ctrl");

    thread::scope(|scope| {
        let h_exact = scope.spawn(|| -> Result<(), String> {
            let mut exact_cmd = Command::new(&paths.cargo_bin);
            exact_cmd
                .current_dir(&paths.rust_dir)
                .env("PATH", &paths.path_env)
                .env("CARGO_INCREMENTAL", "0")
                .env("CARGO_TARGET_DIR", &noos_target)
                .args([
                    "build",
                    "-p",
                    "exact",
                    "--lib",
                    "--release",
                    "--locked",
                    "--offline",
                    "--target",
                    NO_OS_TARGET,
                ]);
            let _ = run_checked(&mut exact_cmd, "no-OS build of exact")?;
            Ok(())
        });

        let h_ctrl = scope.spawn(|| -> Result<(), String> {
            let ctrl_out = Command::new(&paths.cargo_bin)
                .current_dir(&ctrl_dir)
                .env("PATH", &paths.path_env)
                .env("CARGO_INCREMENTAL", "0")
                .env("CARGO_TARGET_DIR", &ctrl_target)
                .args([
                    "build",
                    "--lib",
                    "--release",
                    "--target",
                    NO_OS_TARGET,
                    "--message-format=json",
                ])
                .output()
                .map_err(|err| format!("failed to spawn std_in_noos control build: {err}"))?;
            if ctrl_out.status.success() {
                return Err(
                    "control failure: `std_in_noos` unexpectedly built under no-OS target".to_owned(),
                );
            }
            let ctrl_messages = String::from_utf8_lossy(&ctrl_out.stdout).into_owned();
            if !has_compiler_error(&ctrl_messages, CRATE_NOT_FOUND) {
                let ctrl_stderr = String::from_utf8_lossy(&ctrl_out.stderr).into_owned();
                return Err(format!(
                    "control failure: `std_in_noos` failed for wrong reason:\n{ctrl_messages}\n{ctrl_stderr}"
                ));
            }
            Ok(())
        });

        h_exact
            .join()
            .map_err(|_| "no-OS exact build thread panicked".to_owned())??;
        h_ctrl
            .join()
            .map_err(|_| "std_in_noos control thread panicked".to_owned())??;
        Ok::<(), String>(())
    })?;

    Ok(json!({
        "target": NO_OS_TARGET,
        "exact_built": true,
        "std_in_noos_rejected": true
    }))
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

/// Workspace crates that must remain strictly network/socket-free (only `wire`, `capture`,
/// `judge` may touch sockets/TLS/HTTP).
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

fn build_release_binaries(paths: &Paths, accel: &CiAccel) -> Result<Value, String> {
    // Use `--workspace --bins` so Cargo resolves the exact same unified feature graph already
    // compiled by workspace tests (zero duplicate `burn-flex` recompilation).
    let mut cmd = Command::new(&paths.cargo_bin);
    cmd.current_dir(&paths.rust_dir)
        .env("PATH", &paths.path_env)
        .env("CARGO_INCREMENTAL", "0")
        .args(["build", "--workspace", "--bins", "--locked", "--offline", "--release"]);
    accel.apply(&mut cmd, true);
    run_checked(&mut cmd, "release build capture, desk and zstar")?;
    let target_dir = resolve_target_dir(&paths.rust_dir, env::var_os("CARGO_TARGET_DIR").as_deref());
    let release_dir = target_dir.join("release");
    Ok(json!({
        "capture_sha256": sha256_file(&release_dir.join("capture"))?,
        "desk_sha256": sha256_file(&release_dir.join("desk"))?,
        "zstar_sha256": sha256_file(&release_dir.join("zstar"))?,
        "supervisor_sha256": sha256_file(&paths.repo_root.join(".agents/tools/live_desk.py"))?,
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
    "284b3e1e788663f8a0697afca6cbf4072a0473ad2f9b2395075ff6f5a318268e";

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
        "C2" => &[("proposer", "acceptance_c2_soplex"), ("desk", "acceptance_c2")],
        "C3" => &[("capture", "acceptance_c3_drill")],
        "D1" => &[("reading", "acceptance_d1")],
        "D2" => &[("reading", "acceptance_d2")],
        "D3" => &[("reading", "acceptance_d3"), ("judge", "acceptance_d3")],
        "D4" => &[("reading", "acceptance_d4")],
        "E1" => &[("latent", "acceptance_e1")],
        "E2" => &[("latent", "acceptance_e2")],
        "E3" => &[("desk", "acceptance_e3")],
        "F2" => &[("desk", "acceptance_f2")],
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
                    let mut has_judge = false;
                    let mut reading_default_features = false;
                    if let Some(pkgs) = val["packages"].as_array() {
                        for pkg in pkgs {
                            if pkg["name"].as_str() == Some("desk") {
                                if let Some(deps) = pkg["dependencies"].as_array() {
                                    for d in deps {
                                        if d["kind"].is_null() {
                                            match d["name"].as_str() {
                                                Some("proposer") => has_proposer = true,
                                                Some("judge") => has_judge = true,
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
                    if !has_judge {
                        unmet.push("desk missing normal dependency on `judge`".to_owned());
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
/// workspace `Cargo.toml`, `Cargo.lock`, `rust-toolchain.toml`, `exact/Cargo.toml`, `exact/src/**`,
/// `xtask/src/main.rs` (allowlist & audit logic), `charon` binary, `aeneas` binary, and `rustc -vV`.
fn exact_extraction_input_digests(
    paths: &Paths,
    rustc_v: &str,
) -> Result<(String, BTreeMap<String, String>), String> {
    named_input_digests(
        paths,
        &[
            ("rust/Cargo.toml", paths.rust_dir.join("Cargo.toml")),
            ("rust/Cargo.lock", paths.rust_dir.join("Cargo.lock")),
            (
                "rust/rust-toolchain.toml",
                paths.rust_dir.join("rust-toolchain.toml"),
            ),
            (
                "rust/exact/Cargo.toml",
                paths.rust_dir.join("exact").join("Cargo.toml"),
            ),
            (
                "rust/xtask/src/main.rs",
                paths.rust_dir.join("xtask").join("src").join("main.rs"),
            ),
            ("bin/charon", paths.charon_bin()),
            ("bin/aeneas", paths.aeneas_bin()),
        ],
        &[("rust/exact/src", paths.rust_dir.join("exact").join("src"))],
        &[("rustc -vV", rustc_v)],
    )
}

#[cfg(test)]
fn exact_extraction_input_sha256(paths: &Paths, rustc_v: &str) -> Result<String, String> {
    exact_extraction_input_digests(paths, rustc_v).map(|(sha, _)| sha)
}

/// Cryptographic digest of every input that determines the `aarch64-unknown-none` no-OS check
/// (both `exact` positive build and `std_in_noos` negative control).
fn no_os_input_digests(
    paths: &Paths,
    rustc_v: &str,
) -> Result<(String, BTreeMap<String, String>), String> {
    named_input_digests(
        paths,
        &[
            ("rust/Cargo.toml", paths.rust_dir.join("Cargo.toml")),
            ("rust/Cargo.lock", paths.rust_dir.join("Cargo.lock")),
            (
                "rust/rust-toolchain.toml",
                paths.rust_dir.join("rust-toolchain.toml"),
            ),
            (
                "rust/exact/Cargo.toml",
                paths.rust_dir.join("exact").join("Cargo.toml"),
            ),
            (
                "rust/xtask/src/main.rs",
                paths.rust_dir.join("xtask").join("src").join("main.rs"),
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
        &[("rustc -vV", rustc_v), ("target", NO_OS_TARGET)],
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
                "rust/xtask/src/main.rs",
                paths.rust_dir.join("xtask").join("src").join("main.rs"),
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
) -> Result<Value, String> {
    let force = matches!(
        env::var("SEMARB_FORCE_CONTROLS").as_deref(),
        Ok("1" | "true")
    );
    let (input_sha, input_digests) = no_os_input_digests(paths, rustc_v)?;
    let receipt_path = xtask_cache_dir(paths, "noos-receipt.json");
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
        let _ = fs::write(&receipt_path, text);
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
    let receipt_path = xtask_cache_dir(paths, "controls-receipt.json");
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
        let _ = fs::write(&receipt_path, text);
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
) -> Result<(ExtractionAudit, bool, String, BTreeMap<String, String>), String> {
    let committed_dir = paths.lean_dir.join("Exact");
    let force_extract = matches!(env::var("SEMARB_FORCE_EXTRACT").as_deref(), Ok("1" | "true"));
    let (input_sha, input_digests) = exact_extraction_input_digests(paths, rustc_v)?;
    let receipt_path = xtask_cache_dir(paths, "exact-extract-receipt.json");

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
    for file in ["Types.lean", "Funs.lean"] {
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
        let _ = fs::write(&receipt_path, text);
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
    no_os: Value,
    controls: Value,
    elapsed_ms: u128,
}

struct ExtractLaneOut {
    audit: ExtractionAudit,
    cached: bool,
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
    let (checks, formal) = thread::scope(|scope| {
        let h_checks = scope.spawn(|| -> Result<ChecksLaneOut, String> {
            let t0 = Instant::now();
            let release_profile = release_profile_held(paths, scratch)?;
            let roadmap_lock = verify_roadmap_lock(paths, false)?;
            let crate_graph = verify_workspace_crate_graph(paths)?;
            let ast_audit = ast_audit::run_audit(&paths.repo_root, ast_audit::AuditMode::Check)?;
            let no_os = verify_exact_no_os_or_cached(paths, scratch, &rustc_v)?;
            let controls = run_in_tree_controls_or_cached(paths, scratch, &rustc_v)?;
            Ok(ChecksLaneOut {
                release_profile,
                roadmap_lock,
                crate_graph,
                ast_audit,
                no_os,
                controls,
                elapsed_ms: t0.elapsed().as_millis(),
            })
        });
        let h_formal = scope.spawn(|| -> Result<ExtractLaneOut, String> {
            let t0 = Instant::now();
            let (audit, cached, input_sha, covered_digests) =
                verify_exact_extraction_or_cached(paths, scratch, &rustc_v)?;
            let extract_ms = t0.elapsed().as_millis();
            let (lean_status, lake_ms, lean_audit_ms) = run_lean_build_and_audit(paths)?;
            Ok(ExtractLaneOut {
                audit,
                cached,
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

fn cmd_gate_inner(
    paths: &Paths,
    scratch: &Path,
    skip_lean: bool,
    skip_repro_build: bool,
    skip_controls: bool,
) -> Result<(), String> {
    let t_total = Instant::now();
    let accel = CiAccel::detect(paths);
    let rustc_v = run_checked(
        Command::new("rustc")
            .env("PATH", &paths.path_env)
            .arg("-vV"),
        "rustc -vV",
    )?;

    // Run four lock-disjoint lanes in parallel:
    //   Lane A1 (isolated xtask-cache/clippy-target): strict workspace release clippy (zero sccache
    //           wrapper on clippy-driver, identical RUSTFLAGS, 100% overlapped with tests + binaries!).
    //   Lane A2 (main Cargo target): parallel `cargo nextest` (+ doctests) + fast xtask unit tests
    //           + release binaries (`capture`, `desk`, `zstar`), using `mold`/`ld.lld`.
    //   Lane B (isolated xtask-cache/*): release profile pin + roadmap lock + crate graph +
    //           positive AST canonical-realization audit + content-addressed no-OS & 3 controls.
    //   Lane C (isolated xtask-cache/charon-exact + lean/): content-addressed Charon+Aeneas
    //           extraction + overlapped multi-core `lake build` + `Audit.lean`.
    let (
        lane_clippy_ms,
        (release_binaries, workspace_test_stdout, lane_rust_ms),
        checks,
        formal,
    ) = thread::scope(|scope| {
        let h_clippy = scope.spawn(|| -> Result<u128, String> {
            let t0 = Instant::now();
            let cores = match thread::available_parallelism() {
                Ok(n) => n.get(),
                Err(_) => 4,
            };
            let clippy_jobs = (cores / 3).max(2).to_string();
            let clippy_target = xtask_cache_dir(paths, "clippy-target");
            let mut clippy = Command::new(&paths.cargo_bin);
            clippy
                .current_dir(&paths.rust_dir)
                .env("PATH", &paths.path_env)
                .env("CARGO_INCREMENTAL", "0")
                .env("CARGO_BUILD_JOBS", &clippy_jobs)
                .env("CARGO_TARGET_DIR", &clippy_target)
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
            // Never wrap clippy-driver in sccache (multiple input files), but keep identical RUSTFLAGS.
            accel.apply(&mut clippy, false);
            run_checked(&mut clippy, "workspace release clippy")?;
            Ok(t0.elapsed().as_millis())
        });

        let h_rust = scope.spawn(|| -> Result<(Value, String, u128), String> {
            let t0 = Instant::now();
            let cores = match thread::available_parallelism() {
                Ok(n) => n.get(),
                Err(_) => 4,
            };
            let rust_jobs = ((cores * 2) / 3).max(4).to_string();
            // 4. Workspace tests in --release --locked --offline: use `cargo-nextest` (parallel
            //    scheduling across all test binaries + doc-tests) when installed, falling back
            //    cleanly to `cargo test`.
            let test_stdout = if accel.nextest_bin.is_some() {
                let mut nextest = Command::new(&paths.cargo_bin);
                nextest
                    .current_dir(&paths.rust_dir)
                    .env("PATH", &paths.path_env)
                    .env("CARGO_INCREMENTAL", "0")
                    .env("CARGO_BUILD_JOBS", &rust_jobs)
                    .env("NEXTEST_TEST_THREADS", &rust_jobs)
                    .args([
                        "nextest",
                        "run",
                        "--workspace",
                        "--exclude",
                        "xtask",
                        "--release",
                        "--locked",
                        "--offline",
                        "--no-fail-fast",
                        "--status-level",
                        "pass",
                        "--final-status-level",
                        "fail",
                    ]);
                accel.apply(&mut nextest, true);
                let nx_out = run_checked_combined(&mut nextest, "workspace release nextest")?;
                let mut doctests = Command::new(&paths.cargo_bin);
                doctests
                    .current_dir(&paths.rust_dir)
                    .env("PATH", &paths.path_env)
                    .env("CARGO_INCREMENTAL", "0")
                    .env("CARGO_BUILD_JOBS", &rust_jobs)
                    .args([
                        "test",
                        "--doc",
                        "--workspace",
                        "--exclude",
                        "xtask",
                        "--release",
                        "--locked",
                        "--offline",
                    ]);
                accel.apply(&mut doctests, true);
                let doc_out = run_checked(&mut doctests, "workspace release doctests")?;
                format!("{nx_out}\n{doc_out}")
            } else {
                let mut tests = Command::new(&paths.cargo_bin);
                tests
                    .current_dir(&paths.rust_dir)
                    .env("PATH", &paths.path_env)
                    .env("CARGO_INCREMENTAL", "0")
                    .env("CARGO_BUILD_JOBS", &rust_jobs)
                    .args([
                        "test",
                        "--workspace",
                        "--exclude",
                        "xtask",
                        "--release",
                        "--locked",
                        "--offline",
                        "--no-fail-fast",
                    ]);
                accel.apply(&mut tests, true);
                run_checked(&mut tests, "workspace release tests")?
            };

            let mut xtask_unit = Command::new(&paths.cargo_bin);
            xtask_unit
                .current_dir(&paths.rust_dir)
                .env("PATH", &paths.path_env)
                .env("CARGO_INCREMENTAL", "0")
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
            accel.apply(&mut xtask_unit, true);
            run_checked(&mut xtask_unit, "xtask fast unit tests")?;

            // 5. Bind all live processes and the supervisor to this build.
            let binaries = if skip_repro_build {
                Value::Null
            } else {
                build_release_binaries(paths, &accel)?
            };
            Ok((binaries, test_stdout, t0.elapsed().as_millis()))
        });

        let h_checks = scope.spawn(|| -> Result<ChecksLaneOut, String> {
            let t0 = Instant::now();
            let release_profile = release_profile_held(paths, scratch)?;
            let roadmap_lock = verify_roadmap_lock(paths, false)?;
            let crate_graph = verify_workspace_crate_graph(paths)?;
            let ast_audit = ast_audit::run_audit(&paths.repo_root, ast_audit::AuditMode::Check)?;
            let no_os = verify_exact_no_os_or_cached(paths, scratch, &rustc_v)?;
            let controls = if skip_controls {
                json!("skipped")
            } else {
                run_in_tree_controls_or_cached(paths, scratch, &rustc_v)?
            };
            Ok(ChecksLaneOut {
                release_profile,
                roadmap_lock,
                crate_graph,
                ast_audit,
                no_os,
                controls,
                elapsed_ms: t0.elapsed().as_millis(),
            })
        });

        let h_extract = scope.spawn(|| -> Result<ExtractLaneOut, String> {
            let t0 = Instant::now();
            let (audit, cached, input_sha, covered_digests) =
                verify_exact_extraction_or_cached(paths, scratch, &rustc_v)?;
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
        let rust_res = h_rust
            .join()
            .map_err(|_| "rust test/build lane panicked".to_owned())
            .and_then(|res| res);
        let checks_res = h_checks
            .join()
            .map_err(|_| "checks/controls lane panicked".to_owned())
            .and_then(|res| res);
        let extract_res = h_extract
            .join()
            .map_err(|_| "charon/aeneas extraction + lean lane panicked".to_owned())
            .and_then(|res| res);
        match (clippy_res, rust_res, checks_res, extract_res) {
            (Ok(clippy_ms), Ok(rust), Ok(checks), Ok(extract)) => {
                Ok::<_, String>((clippy_ms, rust, checks, extract))
            }
            (clippy, rust, checks, extract) => {
                let mut failures: Vec<String> = Vec::new();
                if let Err(err) = clippy {
                    failures.push(format!("[clippy lane] {err}"));
                }
                if let Err(err) = rust {
                    failures.push(format!("[rust lane] {err}"));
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

    verify_checked_acceptance_targets_ran(&checks.roadmap_lock, &workspace_test_stdout)?;
    if !test_output_passed_test(
        &workspace_test_stdout,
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
        "roadmap_lock": checks.roadmap_lock,
        "ast_audit": checks.ast_audit,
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
        "release_binaries": release_binaries,
        "lean_audit": formal.lean_status,
        "timings_ms": {
            "phase1_clippy": lane_clippy_ms,
            "phase1_rust_test_build": lane_rust_ms,
            "phase1_checks_and_controls": checks.elapsed_ms,
            "phase1_charon_aeneas_extract": formal.extract_ms,
            "phase2_lake_build": formal.lake_ms,
            "phase2_lean_audit": formal.lean_audit_ms,
            "total": total_ms
        }
    });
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

    use super::{
        audit_extracted_lean, lean_tokens, release_profile_held, run_in_tree_controls,
        verify_exact_no_os_build, verify_workspace_crate_graph, Paths,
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
        assert!(result.is_ok(), "{result:?}");
        assert!(removed.is_ok(), "{removed:?}");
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
            assert!(audit_extracted_lean(&dir).is_err(), "expected refusal for {bad}");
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
        let err = super::audit_crate_graph(&exact_build_dep).expect_err("must refuse exact build dep");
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
            overflow_checks: Some(true),
            codegen_units: Some(1),
        };
        assert!(exact_ok.is_pinned());
        let exact_multi_cgu = super::ReleaseUnit {
            package: "exact".to_owned(),
            target: "exact".to_owned(),
            overflow_checks: Some(true),
            codegen_units: Some(16),
        };
        assert!(!exact_multi_cgu.is_pinned());
        let exact_no_overflow = super::ReleaseUnit {
            package: "exact".to_owned(),
            target: "exact".to_owned(),
            overflow_checks: Some(false),
            codegen_units: Some(1),
        };
        assert!(!exact_no_overflow.is_pinned());
        let desk_ok = super::ReleaseUnit {
            package: "desk".to_owned(),
            target: "desk".to_owned(),
            overflow_checks: Some(true),
            codegen_units: Some(16),
        };
        assert!(desk_ok.is_pinned());
        let desk_no_overflow = super::ReleaseUnit {
            package: "desk".to_owned(),
            target: "desk".to_owned(),
            overflow_checks: Some(false),
            codegen_units: Some(16),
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

        let d1 = super::exact_extraction_input_sha256(&p, "rustc-a").expect("digest a");
        let d2 = super::exact_extraction_input_sha256(&p, "rustc-a").expect("digest a2");
        let d3 = super::exact_extraction_input_sha256(&p, "rustc-b").expect("digest b");
        assert_eq!(d1, d2);
        assert_ne!(d1, d3, "rustc change must invalidate extraction digest");

        let (n1, n_map) = super::no_os_input_digests(&p, "rustc-a").expect("no-os digest a");
        let (n2, _) = super::no_os_input_digests(&p, "rustc-b").expect("no-os digest b");
        assert_ne!(n1, n2, "rustc change must invalidate no-OS digest");
        assert!(n_map.contains_key("rust/exact/src"));
        assert!(n_map.contains_key("rust/xtask/controls/std_in_noos"));
        assert!(n_map.contains_key("rust/xtask/src/main.rs"));

        let (c1, c_map) = super::controls_input_digests(&p, "rustc-a").expect("controls digest a");
        let (c2, _) = super::controls_input_digests(&p, "rustc-b").expect("controls digest b");
        assert_ne!(c1, c2, "rustc change must invalidate controls digest");
        assert!(c_map.contains_key("rust/xtask/controls/unmodeled_external"));
        assert!(c_map.contains_key("rust/xtask/controls/signed_rem_divergence"));
        assert!(c_map.contains_key("rust/xtask/controls/release_cfg_probe"));
        assert!(c_map.contains_key("rust/xtask/src/main.rs"));
    }
}
