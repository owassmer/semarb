//! The desk's one binary.
//!
//! - `desk tape check PATH`: what each segment of JSON lines at PATH holds.
//! - `desk tape handover SEGMENT`: what receipt costs the thread that hands a frame over.
//! - `desk tape import SOURCE TAPE`: the segments of JSON lines in SOURCE onto the tape TAPE.
//! - `desk tape segments TAPE`: what each segment of a tape holds.
//! - `desk record --plan PLAN --tape TAPE [--seconds N]`: run the capture engine into TAPE.
//! - `desk capture check-plan PLAN`: validate a capture plan and print its canonical digest.
//! - `desk capture verify-replay TAPE`: replay every `capture/act` trace against TAPE.
//! - `desk capture print-default-plan`: emit the default read-only capture plan JSON.
//! - `desk host`: what this process states of itself as a writer.

mod tape_commands;

use std::env;
use std::path::Path;
use std::process::ExitCode;

use desk::{capture, engine, this_run};

fn main() -> ExitCode {
    let arguments: Vec<String> = env::args().skip(1).collect();
    let words: Vec<&str> = arguments.iter().map(String::as_str).collect();
    match words.as_slice() {
        ["tape", "check", path] => tape_commands::check(Path::new(path)),
        ["tape", "handover", path] => tape_commands::handover(Path::new(path)),
        ["tape", "import", source, tape] => {
            tape_commands::import(Path::new(source), Path::new(tape))
        }
        ["tape", "segments", path] => tape_commands::segments_of(Path::new(path)),
        ["record", "--plan", plan, "--tape", tape] => {
            capture::cli_record(Path::new(plan), Path::new(tape), None)
        }
        ["record", "--plan", plan, "--tape", tape, "--seconds", secs] => {
            match secs.parse::<u64>() {
                Ok(s) => capture::cli_record(Path::new(plan), Path::new(tape), Some(s)),
                Err(err) => {
                    eprintln!("invalid --seconds {secs:?}: {err}");
                    ExitCode::from(2)
                }
            }
        }
        ["capture", "check-plan", plan] => capture::cli_check_plan(Path::new(plan)),
        ["capture", "verify-replay", tape] => capture::cli_verify_replay(Path::new(tape)),
        ["capture", "print-default-plan"] => capture::cli_print_default_plan(),
        ["engine", "verify-rows", rows_dir] => engine::cli_verify_rows(Path::new(rows_dir)),
        ["engine", "check-bundle", bundle_dir] => engine::cli_check_bundle(Path::new(bundle_dir)),
        ["engine", "reconcile", "--tape", tape] => engine::cli_reconcile(Path::new(tape)),
        [
            "engine",
            "paper-crossvenue",
            "--rows",
            rows,
            "--bundle",
            bundle,
            "--mandate",
            mandate,
            "--pairs",
            pairs,
            "--tape",
            tape,
        ] => engine::cli_paper_crossvenue(
            Path::new(rows),
            Path::new(bundle),
            Path::new(mandate),
            Path::new(pairs),
            Path::new(tape),
        ),
        [
            "engine",
            "live-crossvenue",
            "--mode",
            mode,
            "--rows",
            rows,
            "--bundle",
            bundle,
            "--mandate",
            mandate,
            "--tape",
            tape,
            "--duration",
            secs,
        ] => match (*mode, secs.parse::<u64>()) {
            ("paper", Ok(d)) => engine::cli_live_crossvenue(
                false,
                Path::new(rows),
                Path::new(bundle),
                Path::new(mandate),
                Path::new(tape),
                d,
                None,
            ),
            ("live", Ok(d)) => engine::cli_live_crossvenue(
                true,
                Path::new(rows),
                Path::new(bundle),
                Path::new(mandate),
                Path::new(tape),
                d,
                None,
            ),
            _ => {
                eprintln!("invalid --mode {mode:?} (expected paper|live) or --duration {secs:?}");
                ExitCode::from(2)
            }
        },
        [
            "engine",
            "live-crossvenue",
            "--mode",
            mode,
            "--rows",
            rows,
            "--bundle",
            bundle,
            "--mandate",
            mandate,
            "--tape",
            tape,
            "--duration",
            secs,
            "--log",
            log_path,
        ] => match (*mode, secs.parse::<u64>()) {
            ("paper", Ok(d)) => engine::cli_live_crossvenue(
                false,
                Path::new(rows),
                Path::new(bundle),
                Path::new(mandate),
                Path::new(tape),
                d,
                Some(Path::new(log_path)),
            ),
            ("live", Ok(d)) => engine::cli_live_crossvenue(
                true,
                Path::new(rows),
                Path::new(bundle),
                Path::new(mandate),
                Path::new(tape),
                d,
                Some(Path::new(log_path)),
            ),
            _ => {
                eprintln!("invalid --mode {mode:?} (expected paper|live) or --duration {secs:?}");
                ExitCode::from(2)
            }
        },
        ["host"] => match this_run::run() {
            Ok(run) => {
                println!("{run:#?}");
                ExitCode::SUCCESS
            }
            Err(error) => {
                eprintln!("{error}");
                ExitCode::from(1)
            }
        },
        _ => {
            eprintln!(
                "usage: desk tape check PATH | tape handover SEGMENT | tape import SOURCE TAPE | tape segments TAPE | record --plan PLAN --tape TAPE [--seconds N] | capture check-plan PLAN | capture verify-replay TAPE | capture print-default-plan | host"
            );
            ExitCode::from(2)
        }
    }
}
