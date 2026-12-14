//! Isolated formal-extraction, no-OS build, and in-tree control verification for `exact`.
//!
//! Kept in its own module so content-addressed receipts for Charon+Aeneas extraction,
//! `aarch64-unknown-none` no-OS checks, and the three extraction controls hash **only** this
//! formal harness (plus `rust/exact`, `rust/xtask/controls`, `rust/rust-toolchain.toml`,
//! `exact`'s resolved Cargo release unit, `rustc -vV`, `charon`, and `aeneas`). Edits to
//! unrelated workspace crates, `ALLOWED_WORKSPACE_EDGES`, `ast_audit.rs`, or CLI flags in
//! `main.rs` never trigger spurious Charon+Aeneas rebuilds while any change to extraction rules,
//! `ALLOWED_EXTERNAL_SYMBOLS`, toolchain, or `exact` immediately invalidates the receipt.

use std::collections::BTreeSet;
use std::fmt;
use std::fs;
use std::path::Path;
use std::process::Command;
use std::thread;

use serde_json::{json, Value};

use super::{run_checked, sha256_bytes, xtask_cache_dir, Paths};

/// Positive allowlist of verified external Lean symbols permitted inside `exact`'s Aeneas model.
/// Any dotted reference outside this set causes the gate to fail.
pub(crate) const ALLOWED_EXTERNAL_SYMBOLS: &[&str] = &[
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
pub(crate) const AUDITED_EXTERNAL_ROOTS: &[&str] = &[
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
pub(crate) const MODEL_FILES: [&str; 2] = ["Types.lean", "Funs.lean"];

/// The files Aeneas writes beside a model for what it could not model, to be filled in by hand.
pub(crate) const EXTERNAL_TEMPLATES: [&str; 2] =
    ["TypesExternal_Template.lean", "FunsExternal_Template.lean"];

/// The line a release binary built with overflow checks prints where a remainder overflows.
pub(crate) const REMAINDER_OVERFLOW: &str = "attempt to calculate the remainder with overflow";

/// The compiler's code for a crate it cannot find.
pub(crate) const CRATE_NOT_FOUND: &str = "E0463";

/// Standalone tokens strictly disallowed in `exact`'s extracted Lean model.
/// Only unsigned scalars (`U8`, `U16`, `U32`, `U64`, `U128`, `Usize`) are permitted.
pub(crate) const FORBIDDEN_STANDALONE_TOKENS: &[&str] = &[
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

pub(crate) const NO_OS_TARGET: &str = "aarch64-unknown-none";

/// Strip Lean `-- ...` line comments and nested `/- ... -/` block comments without regex.
pub(crate) fn strip_lean_comments(src: &str) -> String {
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
pub(crate) fn lean_tokens(src: &str) -> Vec<String> {
    let clean = strip_lean_comments(src);
    let mut tokens = Vec::new();
    let mut current = String::new();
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
pub(crate) fn parts_of(token: &str) -> impl Iterator<Item = &str> {
    token.split(['.', '#'])
}

pub(crate) struct ExtractionAudit {
    pub(crate) external_symbols: BTreeSet<String>,
    pub(crate) types_sha256: String,
    pub(crate) funs_sha256: String,
}

/// One thing an extracted model holds that it may not.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Violation {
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
pub(crate) enum ExtractionRefusal {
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
/// 1. It holds `Types.lean` and `Funs.lean` and no other file;
/// 2. No token has a forbidden part (`axiom`, `sorry`, `I8..Isize`, `F32/F64`, `Wrapping`, ...);
/// 3. Every dotted reference into an audited library is one of `ALLOWED_EXTERNAL_SYMBOLS`.
pub(crate) fn audit_extracted_lean(
    lean_out_dir: &Path,
) -> Result<ExtractionAudit, ExtractionRefusal> {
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
            // Allow `payout.Cell` (local struct `exact::payout::Cell`) ONLY at segment 1
            // following segment 0 == `"payout"`, while still checking every other segment/part.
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

pub(crate) fn extract_crate_to(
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
        // Charon's driver keeps cargo's default mtime freshness in its own target directory.
        .env_remove("CARGO_UNSTABLE_CHECKSUM_FRESHNESS")
        .env_remove("CARGO_BUILD_FINGERPRINT")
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

/// Whether cargo's JSON messages (`--message-format=json`, one object to a line) hold a compiler
/// diagnostic of this error code.
pub(crate) fn has_compiler_error(messages: &str, code: &str) -> bool {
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

pub(crate) fn run_in_tree_controls(paths: &Paths, scratch_root: &Path) -> Result<Value, String> {
    let controls_dir = paths.rust_dir.join("xtask").join("controls");
    thread::scope(|scope| {
        let h_unmodeled = scope.spawn(|| -> Result<String, String> {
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
pub(crate) fn verify_exact_no_os_build(paths: &Paths, _scratch_root: &Path) -> Result<Value, String> {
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
