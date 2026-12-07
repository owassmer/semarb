//! The desk's one binary.
//!
//! - `desk tape check PATH`: what each segment of JSON lines at PATH holds.
//! - `desk tape handover SEGMENT`: what receipt costs the thread that hands a frame over.
//! - `desk tape import SOURCE`: the segments of JSON lines in SOURCE onto the tape beside it.
//! - `desk tape segments TAPE`: what each segment of a tape holds.

mod tape_commands;
mod this_run;

use std::env;
use std::path::Path;
use std::process::ExitCode;

fn main() -> ExitCode {
    let arguments: Vec<String> = env::args().skip(1).collect();
    let words: Vec<&str> = arguments.iter().map(String::as_str).collect();
    match words.as_slice() {
        ["tape", "check", path] => tape_commands::check(Path::new(path)),
        ["tape", "handover", path] => tape_commands::handover(Path::new(path)),
        ["tape", "import", path] => tape_commands::import(Path::new(path)),
        ["tape", "segments", path] => tape_commands::segments_of(Path::new(path)),
        _ => {
            eprintln!("usage: desk tape check|handover|import|segments PATH");
            ExitCode::from(2)
        }
    }
}
