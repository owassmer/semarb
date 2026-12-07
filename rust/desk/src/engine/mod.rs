//! Unified SemArb execution engine (`desk engine`): ties `exact`, `tape`, `wire`, `codec`,
//! `dataset`, `reading`, `latent`, and canonical `rows/` into one audited decision-to-dispatch loop.

pub mod controller;
pub mod ledger;
pub mod live_crossvenue;
pub mod live_order;
pub mod rows_loader;

use std::path::Path;
use std::process::ExitCode;
use std::time::Duration;

use tape::receipt::{self, Settings};

use crate::engine::controller::{
    hex32, ledger_from_balances, load_verified_weight_bundle, make_system_clock,
    reconcile_live_balances, run_cross_venue_cycle, verified_bundle_pinsker_d,
    VerbatimIdenticalPair,
};
use crate::engine::ledger::{format_decimal_q_lossy, parse_decimal_q};
use crate::engine::live_crossvenue::{run_live_crossvenue_loop, LiveCrossVenueConfig};
use crate::engine::live_order::{AuthorityGate, LiveSigners};
use crate::engine::rows_loader::CanonicalRows;
use crate::this_run;

/// `desk engine verify-rows ROWS_DIR`: load canonical `rows/` and print pinned SHA-256 digests.
pub fn cli_verify_rows(rows_dir: &Path) -> ExitCode {
    match CanonicalRows::load_from_dir(rows_dir) {
        Ok(rows) => {
            let out = serde_json::json!({
                "status": "ok",
                "establishes_rows": rows.establishes_row_count,
                "world_provisions": rows.world_provision_count,
                "world_protocols": rows.world_protocol_count,
                "establishes_sha256": hex32(rows.establishes_sha256),
                "world_sha256": hex32(rows.world_sha256),
                "version_digest": hex32(rows.version_digest),
            });
            if let Ok(s) = serde_json::to_string_pretty(&out) {
                println!("{s}");
            }
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("desk engine verify-rows failed: {err}");
            ExitCode::from(1)
        }
    }
}

/// `desk engine check-bundle BUNDLE_DIR`: cryptographically verify `WeightBundle` + KL radius.
pub fn cli_check_bundle(bundle_dir: &Path) -> ExitCode {
    match load_verified_weight_bundle(bundle_dir) {
        Ok(bundle) => {
            let pinsker = match verified_bundle_pinsker_d(&bundle) {
                Ok(q) => Some(format_decimal_q_lossy(&q, 4)),
                Err(_) => None,
            };
            let out = serde_json::json!({
                "status": "ok",
                "model_id": bundle.manifest().model_id,
                "architecture_version": bundle.manifest().architecture_version,
                "bundle_digest": hex32(bundle.bundle_digest()),
                "weights_sha256": hex32(bundle.manifest().weights_sha256),
                "tensor_count": bundle.manifest().tensors.len(),
                "calibration_entries": bundle.manifest().calibration.len(),
                "verified_pinsker_outer_d": pinsker,
            });
            if let Ok(s) = serde_json::to_string_pretty(&out) {
                println!("{s}");
            }
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("desk engine check-bundle failed: {err}");
            ExitCode::from(1)
        }
    }
}

/// `desk engine reconcile --tape TAPE_DIR`: read-only live signed balance reconciliation via `wire`.
pub fn cli_reconcile(tape_dir: &Path) -> ExitCode {
    let run_res = (|| -> Result<serde_json::Value, String> {
        let signers = LiveSigners::from_env()?;
        let clock = make_system_clock();
        let run = this_run::run().map_err(|e| format!("this_run: {e}"))?;
        let settings = Settings {
            level: 3,
            segment_bytes: 64 * 1024 * 1024,
            mark_every: Duration::from_secs(1),
            hold_bytes: 16 * 1024 * 1024,
            feeds: 0,
        };
        let (tape_handle, _) = receipt::open(tape_dir, &settings, run, clock.clone())
            .map_err(|e| format!("open tape: {e}"))?;
        let receipt = tape_handle.receipt();
        let balances = reconcile_live_balances(&signers, &receipt, clock)?;
        receipt.sync().map_err(|e| format!("receipt sync: {e}"))?;
        tape_handle
            .close()
            .map_err(|e| format!("tape close: {e}"))?;
        let mut formatted = serde_json::Map::new();
        for (k, v) in balances {
            formatted.insert(
                k,
                serde_json::Value::String(format_decimal_q_lossy(&v, 6)),
            );
        }
        Ok(serde_json::json!({
            "status": "ok",
            "mode": "read_only_reconcile",
            "balances_usd": formatted,
        }))
    })();
    match run_res {
        Ok(v) => {
            if let Ok(s) = serde_json::to_string_pretty(&v) {
                println!("{s}");
            }
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("desk engine reconcile failed: {err}");
            ExitCode::from(1)
        }
    }
}

/// `desk engine paper-crossvenue --rows ROWS --bundle BUNDLE --mandate MANDATE --pairs PAIRS --tape TAPE`
/// Runs the full audited cross-venue decision + `exact::{certificate,funding,authority}` + durable
/// `Receipt::sync()` loop in PAPER mode (zero wire writes!).
pub fn cli_paper_crossvenue(
    rows_dir: &Path,
    bundle_dir: &Path,
    mandate_path: &Path,
    pairs_path: &Path,
    tape_dir: &Path,
) -> ExitCode {
    let res = (|| -> Result<serde_json::Value, String> {
        let rows = CanonicalRows::load_from_dir(rows_dir)?;
        let bundle = load_verified_weight_bundle(bundle_dir)?;
        let mut gate = AuthorityGate::load_from_file(mandate_path)?;
        let pairs_raw = std::fs::read_to_string(pairs_path)
            .map_err(|e| format!("read {}: {e}", pairs_path.display()))?;
        let pairs: Vec<VerbatimIdenticalPair> = serde_json::from_str(&pairs_raw)
            .map_err(|e| format!("parse {}: {e}", pairs_path.display()))?;

        let mut init_bal = std::collections::BTreeMap::new();
        init_bal.insert("kalshi:shard2".to_owned(), parse_decimal_q("22.6911")?);
        init_bal.insert("pmus:retail".to_owned(), parse_decimal_q("155.4499")?);
        let mut ledger = ledger_from_balances(&init_bal);

        let clock = make_system_clock();
        let run = this_run::run().map_err(|e| format!("this_run: {e}"))?;
        let settings = Settings {
            level: 3,
            segment_bytes: 64 * 1024 * 1024,
            mark_every: Duration::from_secs(1),
            hold_bytes: 16 * 1024 * 1024,
            feeds: 0,
        };
        let (tape_handle, _) = receipt::open(tape_dir, &settings, run, clock.clone())
            .map_err(|e| format!("open tape: {e}"))?;
        let _ = gate.recover_from_tape(tape_dir)?;
        let receipt = tape_handle.receipt();

        let qty = parse_decimal_q("5")?;
        let min_floor = parse_decimal_q("0.01")?;
        let report = run_cross_venue_cycle(
            "paper_crossvenue",
            &rows,
            &bundle,
            &pairs,
            &mut gate,
            &mut ledger,
            &receipt,
            clock,
            &qty,
            &min_floor,
            None,
        )?;
        tape_handle
            .close()
            .map_err(|e| format!("tape close: {e}"))?;
        serde_json::to_value(&report).map_err(|e| format!("serialize report: {e}"))
    })();

    match res {
        Ok(v) => {
            if let Ok(s) = serde_json::to_string_pretty(&v) {
                println!("{s}");
            }
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("desk engine paper-crossvenue failed: {err}");
            ExitCode::from(1)
        }
    }
}

/// `desk engine live-crossvenue --mode paper|live --rows ROWS --bundle BUNDLE --mandate MANDATE --tape TAPE --duration SECS [--log PATH]`
#[allow(clippy::too_many_arguments)]
pub fn cli_live_crossvenue(
    live_mode: bool,
    rows_dir: &Path,
    bundle_dir: &Path,
    mandate_path: &Path,
    tape_dir: &Path,
    duration_secs: u64,
    event_log: Option<&Path>,
) -> ExitCode {
    let res = (|| -> Result<serde_json::Value, String> {
        let rows = CanonicalRows::load_from_dir(rows_dir)?;
        let bundle = load_verified_weight_bundle(bundle_dir)?;
        let mut gate = AuthorityGate::load_from_file(mandate_path)?;
        let signers = LiveSigners::from_env()?;

        let clock = make_system_clock();
        let run = this_run::run().map_err(|e| format!("this_run: {e}"))?;
        let settings = Settings {
            level: 3,
            segment_bytes: 64 * 1024 * 1024,
            mark_every: Duration::from_secs(1),
            hold_bytes: 16 * 1024 * 1024,
            feeds: 0,
        };
        // Acquire exclusive tape writer lock FIRST, then recover prior mandate consumption & stops!
        let (tape_handle, _) = receipt::open(tape_dir, &settings, run, clock.clone())
            .map_err(|e| format!("open tape: {e}"))?;
        let _ = gate.recover_from_tape(tape_dir)?;
        let receipt = tape_handle.receipt();

        let cfg = LiveCrossVenueConfig {
            live_mode,
            duration_secs,
            ..LiveCrossVenueConfig::default()
        };
        let summary = run_live_crossvenue_loop(
            &cfg,
            &rows,
            &bundle,
            &mut gate,
            &signers,
            &receipt,
            clock,
            event_log,
        )?;
        receipt.sync().map_err(|e| format!("final receipt sync: {e}"))?;
        tape_handle
            .close()
            .map_err(|e| format!("tape close: {e}"))?;
        serde_json::to_value(&summary).map_err(|e| format!("serialize summary: {e}"))
    })();

    match res {
        Ok(v) => {
            if let Ok(s) = serde_json::to_string_pretty(&v) {
                println!("{s}");
            }
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("desk engine live-crossvenue failed: {err}");
            ExitCode::from(1)
        }
    }
}
