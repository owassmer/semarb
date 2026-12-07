//! The desk's one binary.
//!
//! `desk tape check PATH` reads every segment of JSON lines at PATH (one segment, or a
//! directory of them, in name order) through to where its bytes stop. For each it prints the
//! process that wrote it, its number of records and of availability markers, whether it is
//! closed or open, and the digest of its records. It exits 1 if a segment could not be read as
//! that format, and 2 if PATH could not be listed.

use std::env;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use tape::jsonl::{self, End, Next, Opened, RecordsDigest};

fn main() -> ExitCode {
    let arguments: Vec<String> = env::args().skip(1).collect();
    let words: Vec<&str> = arguments.iter().map(String::as_str).collect();
    match words.as_slice() {
        ["tape", "check", path] => tape_check(Path::new(path)),
        _ => {
            eprintln!("usage: desk tape check PATH");
            ExitCode::from(2)
        }
    }
}

fn tape_check(path: &Path) -> ExitCode {
    let segments = match segments(path) {
        Ok(segments) => segments,
        Err(error) => {
            eprintln!("{}: {error}", path.display());
            return ExitCode::from(2);
        }
    };
    let mut faults = 0u64;
    for (name, segment) in &segments {
        match check(segment) {
            Ok(found) => println!("{name}  {found}"),
            Err(error) => {
                faults += 1;
                println!("{name}  fault: {error}");
            }
        }
    }
    println!("{} segments, {faults} with a fault", segments.len());
    if faults == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

/// The segments at a path, each with the name it is printed under: the file itself, or the
/// files of a directory named as the recorder names its segments, in name order.
fn segments(path: &Path) -> io::Result<Vec<(String, PathBuf)>> {
    if !fs::metadata(path)?.is_dir() {
        let name = match path.file_name().and_then(|name| name.to_str()) {
            Some(name) => name.to_owned(),
            None => path.display().to_string(),
        };
        return Ok(vec![(name, path.to_path_buf())]);
    }
    let mut found = Vec::new();
    for entry in fs::read_dir(path)? {
        let entry = entry?;
        if let Some(name) = entry.file_name().to_str() {
            if name.ends_with(".jsonl.zst") {
                found.push((name.to_owned(), entry.path()));
            }
        }
    }
    found.sort();
    Ok(found)
}

/// What one segment holds, as one line.
fn check(path: &Path) -> Result<String, jsonl::Error> {
    let mut segment = match jsonl::open(path)? {
        Opened::Empty => return Ok("no line yet  open".to_owned()),
        Opened::Segment(segment) => segment,
    };
    let mut digest = RecordsDigest::default();
    let mut records = 0u64;
    let mut markers = 0u64;
    let end = loop {
        match segment.next_line()? {
            Next::Record(record) => {
                digest.record(&record);
                records += 1;
            }
            Next::Available(_) => markers += 1,
            Next::End(end) => break end,
        }
    };
    let end = match end {
        End::Closed => "closed",
        End::Open => "open",
    };
    Ok(format!(
        "pid {}  records {records}  markers {markers}  {end}  sha256 {}",
        segment.header().host_pid,
        digest.hex()
    ))
}
