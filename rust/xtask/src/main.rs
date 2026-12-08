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
//! - Deterministic byte-identical release `desk` rebuilds with remapped paths;
//! - Full Lean 4.36 build (`env -u CI lake build`) and zero-non-standard-axiom audit;
//! - Structured JSON manifest with every source, pin, model, and binary digest.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use serde_json::{json, Value};
use sha2::{Digest, Sha256};

/// Positive allowlist of verified external Lean symbols permitted inside `exact`'s Aeneas model.
/// Any dotted reference outside this set causes the gate to fail.
const ALLOWED_EXTERNAL_SYMBOLS: &[&str] = &[
    "Aeneas.Std",
    "Array.index_usize",
    "Array.make",
    "Array.to_slice",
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
    "alloc.vec.Vec",
    "alloc.vec.Vec.deref",
    "alloc.vec.Vec.index",
    "alloc.vec.Vec.index_mut",
    "alloc.vec.Vec.is_empty",
    "alloc.vec.Vec.len",
    "alloc.vec.Vec.new",
    "alloc.vec.Vec.push",
    "alloc.vec.partial_eq.PartialEqVec.eq",
    "core.clone.Clone",
    "core.clone.CloneBool",
    "core.clone.CloneU8",
    "core.clone.CloneU16",
    "core.clone.CloneU32",
    "core.clone.CloneU64",
    "core.clone.CloneU128",
    "core.clone.CloneUsize",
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
    "core.slice.Slice.is_empty",
    "core.slice.index.SliceIndexUsizeSlice",
];

/// Dotted prefixes audited strictly against `ALLOWED_EXTERNAL_SYMBOLS`.
const AUDITED_EXTERNAL_PREFIXES: &[&str] = &[
    "core.", "alloc.", "std.", "Std.", "Aeneas.", "U8.", "U16.", "U32.", "U64.", "U128.", "Usize.",
    "I8.", "I16.", "I32.", "I64.", "I128.", "Isize.", "F32.", "F64.", "UScalar.", "IScalar.",
    "Slice.", "Array.",
];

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
/// `codec` cannot append or send, `reading` and `latent` cannot send, append, or see a record
/// outside the permitted view, the proposer (the table's `search`) sees exact numbers and
/// nothing of custody or the wire. `exact` depends on nothing at all and is held to that apart
/// from this list.
///
/// One edge is here that the table's row for `reading` and `latent` does not name:
/// `latent -> reading`, by which a source's amendment reaches the subjects it invalidates. It
/// gives `latent` nothing the row forbids. A crate that is not a member today has no edge to
/// check; its row is what it is held to on the day it is one.
///
/// `capture` is the table's row for the one process that holds the keys and the sockets (the
/// lead's ruling of 8 December): it depends on `codec`, `tape` and `wire`, and so names nothing
/// that decides, nothing that makes a fact, and nothing of the search or the learned state. The
/// check is of the edges a crate declares: what `capture` reaches through `codec` it reaches by
/// `codec`'s own surface, which is `codec`'s row to keep.
const ALLOWED_WORKSPACE_EDGES: &[(&str, &str)] = &[
    ("capture", "codec"),
    ("capture", "tape"),
    ("capture", "wire"),
    ("codec", "exact"),
    ("dataset", "exact"),
    ("dataset", "tape"),
    ("desk", "capture"),
    ("desk", "codec"),
    ("desk", "dataset"),
    ("desk", "exact"),
    ("desk", "intake"),
    ("desk", "latent"),
    ("desk", "proposer"),
    ("desk", "reading"),
    ("desk", "tape"),
    ("desk", "wire"),
    ("intake", "codec"),
    ("intake", "exact"),
    ("intake", "tape"),
    ("latent", "dataset"),
    ("latent", "exact"),
    ("latent", "reading"),
    ("proposer", "exact"),
    ("reading", "dataset"),
    ("reading", "exact"),
    ("wire", "codec"),
    ("wire", "exact"),
    ("wire", "tape"),
];

/// What the audit says of the control workspace, once for each edge it must refuse: its `tape`
/// depends on its `codec`, and its `capture` on everything a recorder cannot link.
const FORBIDDEN_EDGE_CONTROLS: &[&str] = &[
    "unauthorized workspace edge `tape -> codec`",
    "unauthorized workspace edge `capture -> dataset`",
    "unauthorized workspace edge `capture -> exact`",
    "unauthorized workspace edge `capture -> latent`",
    "unauthorized workspace edge `capture -> proposer`",
    "unauthorized workspace edge `capture -> reading`",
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
        let path_env = format!(
            "{}:{}:{}",
            cargo_parent.display(),
            aeneas_dir.display(),
            existing_path
        );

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

/// Tokenize Lean code into identifier-like runs (`[A-Za-z0-9_.]`) after stripping comments.
fn lean_tokens(src: &str) -> Vec<String> {
    let clean = strip_lean_comments(src);
    let mut tokens = Vec::new();
    let mut current = String::new();
    for ch in clean.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' || ch == '.' {
            current.push(ch);
        } else if !current.is_empty() {
            let trimmed = current.trim_matches('.').to_owned();
            if !trimmed.is_empty() {
                tokens.push(trimmed);
            }
            current.clear();
        }
    }
    if !current.is_empty() {
        let trimmed = current.trim_matches('.').to_owned();
        if !trimmed.is_empty() {
            tokens.push(trimmed);
        }
    }
    tokens
}

struct ExtractionAudit {
    external_symbols: BTreeSet<String>,
    types_sha256: String,
    funs_sha256: String,
}

/// Audit a directory produced by `aeneas -backend lean -split-files`:
/// 1. Zero `*External_Template.lean` files;
/// 2. `Types.lean` and `Funs.lean` present;
/// 3. Zero forbidden standalone tokens (`axiom`, `sorry`, `I8..Isize`, `F32/F64`, `Wrapping`, ...);
/// 4. Every dotted external reference lies inside `ALLOWED_EXTERNAL_SYMBOLS`.
fn audit_extracted_lean(lean_out_dir: &Path) -> Result<ExtractionAudit, String> {
    let entries = fs::read_dir(lean_out_dir)
        .map_err(|err| format!("failed to read {}: {err}", lean_out_dir.display()))?;
    let mut templates = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|err| format!("dir entry error: {err}"))?;
        let name = entry.file_name().to_string_lossy().into_owned();
        if name.ends_with("External_Template.lean") {
            templates.push(name);
        }
    }
    if !templates.is_empty() {
        templates.sort();
        return Err(format!(
            "Aeneas emitted unmodeled external templates: {}",
            templates.join(", ")
        ));
    }

    let types_path = lean_out_dir.join("Types.lean");
    let funs_path = lean_out_dir.join("Funs.lean");
    let types_src = fs::read_to_string(&types_path)
        .map_err(|err| format!("missing {}: {err}", types_path.display()))?;
    let funs_src = fs::read_to_string(&funs_path)
        .map_err(|err| format!("missing {}: {err}", funs_path.display()))?;

    let allowed: BTreeSet<&str> = ALLOWED_EXTERNAL_SYMBOLS.iter().copied().collect();
    let forbidden: BTreeSet<&str> = FORBIDDEN_STANDALONE_TOKENS.iter().copied().collect();

    let mut found_externals = BTreeSet::new();
    let mut violations = BTreeSet::new();

    for (label, src) in [("Types.lean", &types_src), ("Funs.lean", &funs_src)] {
        for tok in lean_tokens(src) {
            if forbidden.contains(tok.as_str()) || tok.split('.').any(|seg| forbidden.contains(seg))
            {
                violations.insert(format!("{label}: forbidden token `{tok}`"));
                continue;
            }
            let is_audited_external = AUDITED_EXTERNAL_PREFIXES
                .iter()
                .any(|prefix| tok.starts_with(prefix));
            if is_audited_external {
                if allowed.contains(tok.as_str()) {
                    found_externals.insert(tok);
                } else {
                    violations.insert(format!(
                        "{label}: unapproved external symbol `{tok}` (not in positive allowlist)"
                    ));
                }
            }
        }
    }

    if !violations.is_empty() {
        let joined = violations.into_iter().collect::<Vec<_>>().join("\n  ");
        return Err(format!("positive allowlist audit failed:\n  {joined}"));
    }

    Ok(ExtractionAudit {
        external_symbols: found_externals,
        types_sha256: sha256_bytes(types_src.as_bytes()),
        funs_sha256: sha256_bytes(funs_src.as_bytes()),
    })
}

fn extract_crate_to(
    paths: &Paths,
    work_dir: &Path,
    crate_stem: &str,
    extra_cargo_args: &[&str],
    out_dir: &Path,
) -> Result<(), String> {
    if out_dir.exists() {
        fs::remove_dir_all(out_dir)
            .map_err(|err| format!("failed to clear {}: {err}", out_dir.display()))?;
    }
    fs::create_dir_all(out_dir)
        .map_err(|err| format!("failed to create {}: {err}", out_dir.display()))?;

    let llbc_path = out_dir.join(format!("{crate_stem}.llbc"));
    let mut charon = Command::new(paths.charon_bin());
    charon
        .current_dir(work_dir)
        .env("PATH", &paths.path_env)
        .env("CARGO_INCREMENTAL", "0")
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
    Ok(())
}

fn verify_release_profile_pin(paths: &Paths) -> Result<(), String> {
    let cargo_toml = fs::read_to_string(paths.rust_dir.join("Cargo.toml"))
        .map_err(|err| format!("failed to read rust/Cargo.toml: {err}"))?;
    let mut in_release = false;
    let mut has_overflow_checks = false;
    let mut has_codegen_units_one = false;
    for raw_line in cargo_toml.lines() {
        let line = raw_line.trim();
        if line.starts_with('[') {
            in_release = line == "[profile.release]";
            continue;
        }
        if in_release {
            if line == "overflow-checks = true" {
                has_overflow_checks = true;
            } else if line == "codegen-units = 1" {
                has_codegen_units_one = true;
            }
        }
    }
    if !has_overflow_checks || !has_codegen_units_one {
        return Err(
            "rust/Cargo.toml [profile.release] must pin `overflow-checks = true` and `codegen-units = 1`"
                .to_owned(),
        );
    }
    Ok(())
}

fn run_in_tree_controls(paths: &Paths, scratch_root: &Path) -> Result<Value, String> {
    let controls_dir = paths.rust_dir.join("xtask").join("controls");

    // Control 1: unmodeled_external MUST fail Aeneas zero-template / positive allowlist check.
    let unmodeled_dir = controls_dir.join("unmodeled_external");
    let unmodeled_out = scratch_root.join("ctrl_unmodeled");
    extract_crate_to(
        paths,
        &unmodeled_dir,
        "unmodeled_external",
        &["--lib"],
        &unmodeled_out,
    )?;
    let unmodeled_err = match audit_extracted_lean(&unmodeled_out) {
        Ok(_) => {
            return Err(
                "control failure: `unmodeled_external` unexpectedly passed positive allowlist"
                    .to_owned(),
            );
        }
        Err(msg) => {
            if !msg.contains("External_Template.lean") {
                return Err(format!(
                    "control failure: `unmodeled_external` failed for wrong reason: {msg}"
                ));
            }
            msg
        }
    };

    // Control 2: signed_rem_divergence (Finding 2b):
    //   (a) Release binary MUST panic on `i8::MIN % -1` with overflow checks enabled;
    //   (b) Charon/Aeneas extraction succeeds, and positive allowlist MUST reject `I8`.
    let rem_dir = controls_dir.join("signed_rem_divergence");
    let rem_target = scratch_root.join("ctrl_rem_target");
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
    let _ = fs::remove_dir_all(&rem_target);
    if rem_run.status.success() {
        return Err(
            "control failure: release binary did not panic on `i8::MIN % -1` (overflow checks off?)"
                .to_owned(),
        );
    }
    let rem_stderr = String::from_utf8_lossy(&rem_run.stderr).into_owned();
    if !rem_stderr.contains("remainder with overflow") {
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
    )?;
    let rem_allowlist_err = match audit_extracted_lean(&rem_out) {
        Ok(_) => {
            return Err(
                "control failure: `signed_rem_divergence` unexpectedly passed positive allowlist"
                    .to_owned(),
            );
        }
        Err(msg) => {
            if !msg.contains("Std.I8") && !msg.contains("forbidden token `I8`") {
                return Err(format!(
                    "control failure: `signed_rem_divergence` failed for wrong reason: {msg}"
                ));
            }
            msg
        }
    };

    // Control 3: release_cfg_probe:
    //   (a) Release binary returns "1";
    //   (b) Charon/Aeneas `--release` extraction passes positive allowlist and emits `1#u8`.
    let cfg_dir = controls_dir.join("release_cfg_probe");
    let cfg_target = scratch_root.join("ctrl_cfg_target");
    let mut cfg_build = Command::new(&paths.cargo_bin);
    cfg_build
        .current_dir(&cfg_dir)
        .env("PATH", &paths.path_env)
        .env("CARGO_INCREMENTAL", "0")
        .env("CARGO_TARGET_DIR", &cfg_target)
        .args(["build", "--release", "--bin", "release_cfg_probe"]);
    run_checked(&mut cfg_build, "control build release_cfg_probe")?;
    let cfg_bin = cfg_target.join("release").join("release_cfg_probe");
    let cfg_stdout = run_checked(&mut Command::new(&cfg_bin), "control run release_cfg_probe")?;
    let _ = fs::remove_dir_all(&cfg_target);
    if cfg_stdout.trim() != "1" {
        return Err(format!(
            "control failure: release_cfg_probe returned {:?}, expected \"1\"",
            cfg_stdout.trim()
        ));
    }
    let cfg_out = scratch_root.join("ctrl_cfg_lean");
    extract_crate_to(paths, &cfg_dir, "release_cfg_probe", &["--lib"], &cfg_out)?;
    let _ = audit_extracted_lean(&cfg_out)?;
    let cfg_funs = fs::read_to_string(cfg_out.join("Funs.lean"))
        .map_err(|err| format!("failed to read release_cfg_probe Funs.lean: {err}"))?;
    if !cfg_funs.contains("1#u8") || cfg_funs.contains("0#u8") {
        return Err(format!(
            "control failure: release_cfg_probe Lean extraction did not reflect release cfg:\n{cfg_funs}"
        ));
    }

    Ok(json!({
        "unmodeled_external_rejected": unmodeled_err,
        "signed_rem_release_panicked": true,
        "signed_rem_allowlist_rejected": rem_allowlist_err,
        "release_cfg_probe_rust_and_lean_agree_on_1": true
    }))
}

/// Gate §6.1: Verify `exact` compiles cleanly with no OS (`--target aarch64-unknown-none`)
/// AND verify the in-tree negative control `std_in_noos` (`std::time::SystemTime::now()`) FAILS
/// on the same target for missing `std`.
fn verify_exact_no_os_build(paths: &Paths, scratch_root: &Path) -> Result<Value, String> {
    let noos_target = scratch_root.join("noos_exact_target");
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
    let exact_res = run_checked(&mut exact_cmd, "no-OS build of exact");
    let _ = fs::remove_dir_all(&noos_target);
    exact_res?;

    let ctrl_dir = paths
        .rust_dir
        .join("xtask")
        .join("controls")
        .join("std_in_noos");
    let ctrl_target = scratch_root.join("noos_ctrl_target");
    let ctrl_out = Command::new(&paths.cargo_bin)
        .current_dir(&ctrl_dir)
        .env("PATH", &paths.path_env)
        .env("CARGO_INCREMENTAL", "0")
        .env("CARGO_TARGET_DIR", &ctrl_target)
        .args(["build", "--lib", "--release", "--target", NO_OS_TARGET])
        .output()
        .map_err(|err| format!("failed to spawn std_in_noos control build: {err}"))?;
    let _ = fs::remove_dir_all(&ctrl_target);
    if ctrl_out.status.success() {
        return Err(
            "control failure: `std_in_noos` unexpectedly built under no-OS target".to_owned(),
        );
    }
    let ctrl_stderr = String::from_utf8_lossy(&ctrl_out.stderr).into_owned();
    if !ctrl_stderr.contains("can't find crate for `std`") && !ctrl_stderr.contains("E0463") {
        return Err(format!(
            "control failure: `std_in_noos` failed for wrong reason:\n{ctrl_stderr}"
        ));
    }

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

/// Hold a workspace's packages to `ALLOWED_WORKSPACE_EDGES`: every normal dependency of one of
/// its crates on another is an edge of the table, and `exact` has no normal dependency at all.
fn audit_crate_graph(packages: &[Value]) -> Result<Value, String> {
    let mut workspace_crates: BTreeSet<String> = BTreeSet::new();
    for pkg in packages {
        if let Some(name) = pkg.get("name").and_then(Value::as_str) {
            workspace_crates.insert(name.to_owned());
        }
    }

    let allowed: BTreeSet<(&str, &str)> = ALLOWED_WORKSPACE_EDGES.iter().copied().collect();
    let mut observed_edges: BTreeSet<String> = BTreeSet::new();
    let mut violations: Vec<String> = Vec::new();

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
            let is_normal = match dep.get("kind") {
                None | Some(Value::Null) => true,
                Some(_) => false,
            };
            if !is_normal {
                continue;
            }
            let to = match dep.get("name").and_then(Value::as_str) {
                Some(name) => name,
                None => continue,
            };
            if from == "exact" {
                violations.push(format!("`exact` has forbidden normal dependency `{to}`"));
                continue;
            }
            if workspace_crates.contains(to) {
                observed_edges.insert(format!("{from} -> {to}"));
                if !allowed.contains(&(from, to)) {
                    violations.push(format!(
                        "unauthorized workspace edge `{from} -> {to}` (not in §5 positive allowlist)"
                    ));
                }
            }
        }
    }

    if !violations.is_empty() {
        violations.sort();
        return Err(format!(
            "crate-graph §6.6 audit failed:\n  {}",
            violations.join("\n  ")
        ));
    }

    Ok(json!({
        "workspace_crates": workspace_crates.into_iter().collect::<Vec<_>>(),
        "internal_edges": observed_edges.into_iter().collect::<Vec<_>>(),
        "exact_normal_dependencies": 0
    }))
}

/// Gate, section 6.6: the workspace's own graph is the table's, and the control's is not. The
/// control (`controls/forbidden_edge`) is a workspace whose `tape` depends on its `codec`, by
/// which custody would read a frame's meaning, and whose `capture` depends on `exact`,
/// `proposer`, `latent`, `reading` and `dataset`. The audit has to refuse it, and name every one
/// of those edges.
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
    let graph = audit_crate_graph(&packages)?;
    let ctrl_dir = paths
        .rust_dir
        .join("xtask")
        .join("controls")
        .join("forbidden_edge");
    let refusal = match audit_crate_graph(&workspace_packages(paths, &ctrl_dir)?) {
        Ok(_) => {
            return Err(
                "control failure: `forbidden_edge` passed the crate-graph audit".to_owned(),
            );
        }
        Err(msg) => msg,
    };
    for expected in FORBIDDEN_EDGE_CONTROLS {
        if !refusal.contains(expected) {
            return Err(format!(
                "control failure: `forbidden_edge` was refused without `{expected}`:\n{refusal}"
            ));
        }
    }
    Ok(json!({
        "workspace": graph,
        "forbidden_edges_refused": FORBIDDEN_EDGE_CONTROLS.len()
    }))
}

fn cmd_check_graph_noos(paths: &Paths) -> Result<(), String> {
    verify_release_profile_pin(paths)?;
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
            "no_os_build": no_os,
            "crate_graph": graph,
        }))
        .map_err(|err| format!("json error: {err}"))?
    );
    Ok(())
}

fn verify_reproducible_release_desk(paths: &Paths, scratch_root: &Path) -> Result<String, String> {
    let t1 = scratch_root.join("repro_build_1");
    let t2 = scratch_root.join("repro_build_2");
    let remap_rust = format!(
        "--remap-path-prefix={}=/semarb/rust",
        paths.rust_dir.display()
    );
    let home = env::var("HOME").map_err(|_| "HOME unset".to_owned())?;
    let remap_home = format!("--remap-path-prefix={home}=/home/builder");
    let rustflags = format!("{remap_rust} {remap_home}");

    let mut digests = Vec::with_capacity(2);
    for (idx, target) in [(1usize, &t1), (2usize, &t2)] {
        let mut cmd = Command::new(&paths.cargo_bin);
        cmd.current_dir(&paths.rust_dir)
            .env("PATH", &paths.path_env)
            .env("CARGO_INCREMENTAL", "0")
            .env("CARGO_TARGET_DIR", target)
            .env("RUSTFLAGS", &rustflags)
            .args([
                "build",
                "--locked",
                "--offline",
                "--release",
                "-p",
                "desk",
                "--bin",
                "desk",
            ]);
        let build_res = run_checked(&mut cmd, &format!("reproducible release build #{idx}"));
        let digest = match build_res {
            Ok(_) => sha256_file(&target.join("release").join("desk")),
            Err(err) => {
                let _ = fs::remove_dir_all(target);
                return Err(err);
            }
        };
        let _ = fs::remove_dir_all(target);
        digests.push(digest?);
    }
    let d1 = digests[0].clone();
    let d2 = digests[1].clone();
    if d1 != d2 {
        return Err(format!(
            "release desk binary is not byte-identical across clean builds: {d1} != {d2}"
        ));
    }
    Ok(d1)
}

fn cmd_extract(paths: &Paths) -> Result<(), String> {
    verify_release_profile_pin(paths)?;
    let dest = paths.lean_dir.join("Exact");
    let scratch = env::temp_dir().join(format!("semarb-xtask-extract-{}", std::process::id()));
    extract_crate_to(
        paths,
        &paths.rust_dir,
        "exact",
        &["-p", "exact", "--lib", "--locked", "--offline"],
        &scratch,
    )?;
    let audit = audit_extracted_lean(&scratch)?;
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
    verify_release_profile_pin(paths)?;

    let scratch = env::temp_dir().join(format!("semarb-xtask-gate-{}", std::process::id()));
    if scratch.exists() {
        let _ = fs::remove_dir_all(&scratch);
    }
    fs::create_dir_all(&scratch).map_err(|err| format!("failed to create scratch dir: {err}"))?;

    let result = cmd_gate_inner(paths, &scratch, skip_lean, skip_repro_build, skip_controls);
    let _ = fs::remove_dir_all(&scratch);
    result
}

fn cmd_gate_inner(
    paths: &Paths,
    scratch: &Path,
    skip_lean: bool,
    skip_repro_build: bool,
    skip_controls: bool,
) -> Result<(), String> {
    // 1. Strict Clippy on workspace & exact in --release.
    let mut clippy = Command::new(&paths.cargo_bin);
    clippy
        .current_dir(&paths.rust_dir)
        .env("PATH", &paths.path_env)
        .env("CARGO_INCREMENTAL", "0")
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
    run_checked(&mut clippy, "workspace release clippy")?;

    // 1b. Gate §6.1 no-OS build of `exact` (+ `std_in_noos` negative control) and §6.6 crate graph.
    let no_os_json = verify_exact_no_os_build(paths, scratch)?;
    let crate_graph_json = verify_workspace_crate_graph(paths)?;

    // 2. Release Charon + Aeneas extraction of `exact` + positive allowlist + committed diff check.
    let exact_out = scratch.join("exact_lean");
    extract_crate_to(
        paths,
        &paths.rust_dir,
        "exact",
        &["-p", "exact", "--lib", "--locked", "--offline"],
        &exact_out,
    )?;
    let audit = audit_extracted_lean(&exact_out)?;

    let committed_dir = paths.lean_dir.join("Exact");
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

    // 3. In-tree pass/fail and executable-vs-model semantic differential controls.
    let controls_json = if skip_controls {
        json!("skipped")
    } else {
        run_in_tree_controls(paths, scratch)?
    };

    // 4. Workspace tests in --release --locked --offline.
    let mut tests = Command::new(&paths.cargo_bin);
    tests
        .current_dir(&paths.rust_dir)
        .env("PATH", &paths.path_env)
        .env("CARGO_INCREMENTAL", "0")
        .args(["test", "--workspace", "--release", "--locked", "--offline"]);
    run_checked(&mut tests, "workspace release tests")?;

    // 5. Reproducible byte-identical release `desk` binary check.
    let desk_sha256 = if skip_repro_build {
        "skipped".to_owned()
    } else {
        verify_reproducible_release_desk(paths, scratch)?
    };

    // 6. Lean 4.36 full build (`CI` unset) + Audit.lean.
    let lean_status = if skip_lean {
        "skipped".to_owned()
    } else {
        let mut lake = Command::new(&paths.lake_bin);
        lake.current_dir(&paths.lean_dir)
            .env_remove("CI")
            .arg("build");
        run_checked(&mut lake, "lake build (CI unset)")?;
        let audit_file = paths.lean_dir.join("Audit.lean");
        if audit_file.exists() {
            let mut lean_audit = Command::new(&paths.lake_bin);
            lean_audit
                .current_dir(&paths.lean_dir)
                .env_remove("CI")
                .args(["env", "lean", "Audit.lean"]);
            run_checked(&mut lean_audit, "Audit.lean axiom audit")?
                .trim()
                .to_owned()
        } else {
            "built (Audit.lean absent)".to_owned()
        }
    };

    // 7. Gather pins and emit manifest.
    let rustc_v = run_checked(
        Command::new("rustc")
            .env("PATH", &paths.path_env)
            .arg("-vV"),
        "rustc -vV",
    )?;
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

    let manifest = json!({
        "git_head": git_head.trim(),
        "rustc": rustc_v.trim(),
        "lean_toolchain": lean_toolchain.trim(),
        "release_profile": {
            "overflow_checks": true,
            "codegen_units": 1
        },
        "pins": {
            "cargo_lock_sha256": lock_sha,
            "charon_sha256": charon_sha,
            "aeneas_sha256": aeneas_sha
        },
        "exact_model": {
            "types_sha256": audit.types_sha256,
            "funs_sha256": audit.funs_sha256,
            "external_templates": 0,
            "approved_external_symbols": audit.external_symbols.into_iter().collect::<Vec<_>>()
        },
        "no_os_build": no_os_json,
        "crate_graph": crate_graph_json,
        "controls": controls_json,
        "reproducible_desk_release_sha256": desk_sha256,
        "lean_audit": lean_status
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
            "unknown subcommand `{other}` (expected `extract`, `check-graph-noos`, or `gate`)"
        )),
        None => Err("usage: cargo run --release -p xtask -- <extract|check-graph-noos|gate [--skip-lean] [--skip-repro-build] [--skip-controls]>".to_owned()),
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

    use super::{verify_exact_no_os_build, verify_workspace_crate_graph, Paths};

    fn paths() -> Paths {
        match Paths::discover() {
            Ok(found) => found,
            Err(err) => panic!("{err}"),
        }
    }

    /// The workspace's dependency edges are the table's, and a workspace whose `tape` depends on
    /// its `codec`, and whose `capture` depends on what decides, is refused for each such edge.
    #[test]
    fn the_crate_graph_is_the_table_s_and_every_forbidden_edge_is_refused() {
        let result = verify_workspace_crate_graph(&paths());
        assert!(result.is_ok(), "{result:?}");
    }

    /// `exact` builds for a target with no operating system, and a crate that uses `std` does not.
    #[test]
    fn exact_builds_with_no_os_and_a_crate_that_uses_std_does_not() {
        let scratch =
            env::temp_dir().join(format!("semarb-xtask-test-noos-{}", std::process::id()));
        let made = fs::create_dir_all(&scratch);
        assert!(made.is_ok(), "{made:?}");
        let result = verify_exact_no_os_build(&paths(), &scratch);
        let removed = fs::remove_dir_all(&scratch);
        assert!(result.is_ok(), "{result:?}");
        assert!(removed.is_ok(), "{removed:?}");
    }
}
