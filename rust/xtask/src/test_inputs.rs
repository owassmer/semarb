//! What each test read at runtime, from a system-call trace of the run, so a test's record holds
//! the files it read and not every file of the tree.
//!
//! The land gate runs nextest under `strace -f -ff` (file and process calls only, by seccomp, so
//! the trace costs little): one file per process, every path argument whole, every descriptor
//! decoded to the path it names. A process is a test's where nextest started its binary with
//! `--exact <test>`, and every process it starts is its test's too. A raw system call is traced as
//! a libc call is: the crates that call the kernel directly (`rustix`) are seen.
//!
//! Of what a test's processes touched, a path is
//! - an output where any of them opened it to write, created, renamed, linked or removed it: it is
//!   none of the test's inputs;
//! - read where it was opened to read or run as a program: its bytes are an input;
//! - listed where it was opened as a directory: its entries' names are an input;
//! - looked at where its metadata was read: its kind and length are an input;
//! - absent where a test looked for it and it was not there: that it is still absent is an input.
//!
//! Only paths under the roots the gate names (the repository, the target directory and the
//! runtime input directories) are inputs: the system, the toolchain and the test's scratch are
//! the gate's environment, which its context states.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::path::{Path, PathBuf};

use sha2::{Digest, Sha256};

/// How a test touched a path.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Access {
    /// Its bytes were read (opened to read, or run).
    Read,
    /// Its entries were listed.
    Listed,
    /// Its metadata was read.
    Looked,
    /// It was looked for and not there.
    Absent,
}

impl Access {
    fn name(self) -> &'static str {
        match self {
            Access::Read => "read",
            Access::Listed => "listed",
            Access::Looked => "looked",
            Access::Absent => "absent",
        }
    }

    pub(crate) fn parse(name: &str) -> Option<Access> {
        match name {
            "read" => Some(Access::Read),
            "listed" => Some(Access::Listed),
            "looked" => Some(Access::Looked),
            "absent" => Some(Access::Absent),
            _ => None,
        }
    }
}

/// Each test's inputs, by binary id and test name.
pub(crate) type Inputs = BTreeMap<(String, String), BTreeSet<(PathBuf, Access)>>;

/// One process's trace, as read.
#[derive(Default)]
struct Process {
    /// The test this process was started as: its binary's path and its name.
    test: Option<(String, String)>,
    children: Vec<u32>,
    touched: Vec<(PathBuf, Touch)>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Touch {
    Is(Access),
    Wrote,
}

/// The tests' inputs in the trace directory `dir` (`strace -ff -o <dir>/t`), each test named by
/// the binary id `binaries` maps its binary's path to, keeping the paths under `roots`.
pub(crate) fn read(dir: &Path, binaries: &BTreeMap<String, String>, roots: &[PathBuf]) -> Result<Inputs, String> {
    let mut processes: HashMap<u32, Process> = HashMap::new();
    for entry in fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let path = entry.map_err(|e| e.to_string())?.path();
        let Some(pid) = path.extension().and_then(|e| e.to_str()).and_then(number) else { continue };
        let text = fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        processes.insert(pid, process(&text));
    }
    // Each process's test: its own, or the nearest of its ancestors'.
    let mut parent: HashMap<u32, u32> = HashMap::new();
    for (pid, p) in &processes {
        for child in &p.children {
            parent.insert(*child, *pid);
        }
    }
    let mut inputs: Inputs = BTreeMap::new();
    let mut written: BTreeMap<(String, String), BTreeSet<PathBuf>> = BTreeMap::new();
    for (pid, p) in &processes {
        let mut at = Some(*pid);
        let mut test = None;
        let mut hops = 0usize;
        while let Some(cur) = at {
            if let Some(t) = processes.get(&cur).and_then(|q| q.test.clone()) {
                test = Some(t);
                break;
            }
            at = parent.get(&cur).copied();
            hops += 1;
            if hops > processes.len() {
                break;
            }
        }
        let Some((binary, name)) = test else { continue };
        let Some(binary_id) = binaries.get(&binary) else { continue };
        let key = (binary_id.clone(), name);
        let own = Path::new(&binary);
        for (path, touch) in &p.touched {
            if path == own || !roots.iter().any(|root| path.starts_with(root)) {
                continue;
            }
            match touch {
                Touch::Wrote => {
                    written.entry(key.clone()).or_default().insert(path.clone());
                }
                Touch::Is(access) => {
                    inputs.entry(key.clone()).or_default().insert((path.clone(), *access));
                }
            }
        }
    }
    for (key, paths) in &mut inputs {
        if let Some(outputs) = written.get(key) {
            paths.retain(|(path, _)| !outputs.contains(path));
        }
    }
    Ok(inputs)
}

/// One process's trace file: the test it was started as, the processes it started, and what it
/// touched.
fn process(text: &str) -> Process {
    let mut p = Process::default();
    for line in text.lines() {
        let Some((call, rest)) = line.split_once('(') else { continue };
        let result = match line.rsplit_once(") = ") {
            Some((_, result)) => result,
            None => continue,
        };
        match call {
            "execve" => {
                if p.test.is_none() {
                    p.test = exact_test(rest);
                }
                if let (Some(path), true) = (quoted(rest, 0), ok(result)) {
                    p.touched.push((PathBuf::from(path), Touch::Is(Access::Read)));
                }
            }
            "clone" | "clone3" | "fork" | "vfork" => {
                if let Some(child) = result.split_whitespace().next().and_then(number) {
                    p.children.push(child);
                }
            }
            "openat" | "open" | "openat2" | "creat" => {
                let flags = rest;
                let writes = ["O_WRONLY", "O_RDWR", "O_CREAT", "O_TRUNC"].iter().any(|f| has_flag(flags, f));
                let resolved = resolved(result);
                let asked = argument_path(rest, call == "openat" || call == "openat2");
                match (resolved, asked) {
                    (Some(path), _) => {
                        let touch = if writes || call == "creat" {
                            Touch::Wrote
                        } else if has_flag(flags, "O_DIRECTORY") {
                            Touch::Is(Access::Listed)
                        } else {
                            Touch::Is(Access::Read)
                        };
                        p.touched.push((path, touch));
                    }
                    (None, Some(path)) if absent(result) && !writes => p.touched.push((path, Touch::Is(Access::Absent))),
                    (None, Some(path)) if writes => p.touched.push((path, Touch::Wrote)),
                    (None, Some(_)) | (None, None) => {}
                }
            }
            "stat" | "lstat" | "newfstatat" | "statx" | "access" | "faccessat" | "faccessat2" | "readlink" | "readlinkat" => {
                let at = matches!(call, "newfstatat" | "statx" | "faccessat" | "faccessat2" | "readlinkat");
                if let Some(path) = argument_path(rest, at) {
                    if ok(result) {
                        p.touched.push((path, Touch::Is(Access::Looked)));
                    } else if absent(result) {
                        p.touched.push((path, Touch::Is(Access::Absent)));
                    }
                }
            }
            "mkdir" | "mkdirat" | "unlink" | "unlinkat" | "rmdir" | "symlink" | "symlinkat" | "truncate" | "chmod" | "fchmodat" | "utimensat" => {
                let at = matches!(call, "mkdirat" | "unlinkat" | "fchmodat" | "utimensat");
                if let Some(path) = argument_path(rest, at) {
                    p.touched.push((path, Touch::Wrote));
                }
            }
            "rename" | "renameat" | "renameat2" | "link" | "linkat" => {
                let at = matches!(call, "renameat" | "renameat2" | "linkat");
                for which in [0usize, 1] {
                    if let Some(path) = nth_path(rest, at, which) {
                        p.touched.push((path, Touch::Wrote));
                    }
                }
            }
            _ => {}
        }
    }
    p
}

/// A decimal process id.
fn number(text: &str) -> Option<u32> {
    text.parse::<u32>().into_iter().next()
}

/// `path` with its `.` and `..` components taken lexically, as the kernel took them.
fn normal(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for part in path.components() {
        match part {
            std::path::Component::ParentDir => {
                out.pop();
            }
            std::path::Component::CurDir => {}
            std::path::Component::RootDir | std::path::Component::Prefix(_) | std::path::Component::Normal(_) => out.push(part),
        }
    }
    out
}

/// Whether a call's result is a success: its value, read as a number, is not negative.
fn ok(result: &str) -> bool {
    match result.split(['<', ' ']).next().map(str::parse::<i64>) {
        Some(Ok(value)) => value >= 0,
        Some(Err(_)) | None => false,
    }
}

fn absent(result: &str) -> bool {
    result.split_whitespace().nth(1) == Some("ENOENT") || result.split_whitespace().nth(1) == Some("ENOTDIR")
}

fn has_flag(args: &str, flag: &str) -> bool {
    args.split(['|', ',', ' ', ')']).any(|token| token == flag)
}

/// The path a successful call's result names (`= 3</abs/path>`).
fn resolved(result: &str) -> Option<PathBuf> {
    let (_, rest) = result.split_once('<')?;
    let (path, _) = rest.rsplit_once('>')?;
    Some(PathBuf::from(path))
}

/// The `n`th quoted string of a call's arguments, unescaped.
fn quoted(args: &str, n: usize) -> Option<String> {
    let chars: Vec<char> = args.chars().collect();
    let mut i = 0usize;
    let mut index = 0usize;
    while i < chars.len() {
        if chars[i] != '"' {
            i += 1;
            continue;
        }
        i += 1;
        let mut s = String::new();
        while i < chars.len() && chars[i] != '"' {
            if chars[i] == '\\' && i + 1 < chars.len() {
                i += 1;
                s.push(match chars[i] {
                    'n' => '\n',
                    't' => '\t',
                    other => other,
                });
            } else {
                s.push(chars[i]);
            }
            i += 1;
        }
        i += 1;
        if index == n {
            return Some(s);
        }
        index += 1;
    }
    None
}

/// The directory a call's first argument decodes to (`AT_FDCWD</cwd>` or `3</dir>`).
fn dir_argument(args: &str) -> Option<PathBuf> {
    let first = args.split(", ").next()?;
    let (_, rest) = first.split_once('<')?;
    let (path, _) = rest.rsplit_once('>')?;
    Some(PathBuf::from(path))
}

/// The path a call names: its first quoted argument, against its directory argument where it is
/// relative.
fn argument_path(args: &str, at: bool) -> Option<PathBuf> {
    nth_path(args, at, 0)
}

fn nth_path(args: &str, at: bool, n: usize) -> Option<PathBuf> {
    let path = PathBuf::from(quoted(args, n)?);
    if path.is_absolute() {
        return Some(normal(&path));
    }
    let base = if at { dir_argument(args)? } else { return None };
    Some(normal(&base.join(path)))
}

/// The test an `execve` starts: nextest runs a test as `<binary> --exact <name>`, directly or as
/// one argument of its double spawn (`"--exact <name> --nocapture"`).
fn exact_test(args: &str) -> Option<(String, String)> {
    let mut strings = Vec::new();
    let mut n = 0;
    while let Some(s) = quoted(args, n) {
        strings.push(s);
        n += 1;
    }
    for (i, s) in strings.iter().enumerate() {
        let words: Vec<&str> = s.split_whitespace().collect();
        let name = match words.as_slice() {
            ["--exact", name, ..] => Some((*name).to_owned()),
            ["--exact"] => strings.get(i + 1).cloned(),
            _ => None,
        };
        if let (Some(name), Some(binary)) = (name, i.checked_sub(1).and_then(|b| strings.get(b))) {
            return Some((binary.clone(), name));
        }
    }
    None
}

/// The digest of one input as it is now: a file's bytes, a directory's entry names, a path's kind
/// and length, or that it is absent; `memo` holds each path's digests already taken in this gate.
pub(crate) fn digest(path: &Path, access: Access, memo: &mut HashMap<(PathBuf, Access), String>) -> Result<String, String> {
    if let Some(d) = memo.get(&(path.to_path_buf(), access)) {
        return Ok(d.clone());
    }
    let meta = fs::metadata(path);
    let value = match (access, meta) {
        (Access::Absent, Err(e)) if e.kind() == std::io::ErrorKind::NotFound => "absent".to_owned(),
        (Access::Absent, Err(e)) => return Err(format!("{}: {e}", path.display())),
        (Access::Absent, Ok(_)) => "present".to_owned(),
        (Access::Read | Access::Listed | Access::Looked, Err(e)) if e.kind() == std::io::ErrorKind::NotFound => "absent".to_owned(),
        (Access::Read | Access::Listed | Access::Looked, Err(e)) => return Err(format!("{}: {e}", path.display())),
        (Access::Looked, Ok(meta)) => format!("{}:{}", if meta.is_dir() { "dir" } else { "file" }, meta.len()),
        (Access::Listed, Ok(meta)) if meta.is_dir() => {
            let mut names: Vec<String> = Vec::new();
            for entry in fs::read_dir(path).map_err(|e| format!("{}: {e}", path.display()))? {
                names.push(entry.map_err(|e| e.to_string())?.file_name().to_string_lossy().into_owned());
            }
            names.sort();
            let mut h = Sha256::new();
            for name in names {
                h.update(name.as_bytes());
                h.update(b"\0");
            }
            hex(&h.finalize())
        }
        (Access::Read | Access::Listed, Ok(meta)) if meta.is_dir() => "dir".to_owned(),
        (Access::Read | Access::Listed, Ok(_)) => {
            let mut file = fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
            let mut h = Sha256::new();
            let mut buffer = vec![0u8; 1 << 20];
            loop {
                let n = std::io::Read::read(&mut file, &mut buffer).map_err(|e| format!("{}: {e}", path.display()))?;
                if n == 0 {
                    break;
                }
                h.update(&buffer[..n]);
            }
            hex(&h.finalize())
        }
    };
    memo.insert((path.to_path_buf(), access), value.clone());
    Ok(value)
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// An input as a record states it: path, access, digest.
pub(crate) fn line(path: &Path, access: Access, digest: &str) -> serde_json::Value {
    serde_json::json!([path.to_string_lossy(), access.name(), digest])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_traced_test_reads_writes_lists_and_misses_paths_and_its_children_are_its_own() {
        let dir = std::env::temp_dir().join(format!("semarb-trace-{}", std::process::id()));
        fs::create_dir_all(&dir).expect("dir");
        let test = r#"execve("/proc/self/exe", ["/proc/self/exe", "__double-spawn", "--", "/t/land/it-1", "--exact a::b --nocapture"], 0x1 /* 3 vars */) = 0
openat(AT_FDCWD</r/rust/codec>, "/r/rows/sources/kalshi.json", O_RDONLY|O_CLOEXEC) = 3</r/rows/sources/kalshi.json>
openat(AT_FDCWD</r/rust/codec>, "../../rows/missing.json", O_RDONLY|O_CLOEXEC) = -1 ENOENT (No such file or directory)
openat(AT_FDCWD</r/rust/codec>, "/r/rows/sources", O_RDONLY|O_NONBLOCK|O_CLOEXEC|O_DIRECTORY) = 4</r/rows/sources>
openat(AT_FDCWD</r/rust/codec>, "/r/scratch/out.json", O_WRONLY|O_CREAT|O_TRUNC|O_CLOEXEC, 0666) = 5</r/scratch/out.json>
openat(AT_FDCWD</r/rust/codec>, "/r/scratch/out.json", O_RDONLY|O_CLOEXEC) = 5</r/scratch/out.json>
statx(AT_FDCWD</r/rust/codec>, "/r/rows/evidence", AT_STATX_SYNC_AS_STAT, STATX_ALL, {stx_mask=STATX_BASIC_STATS}) = 0
openat(AT_FDCWD</r/rust/codec>, "/usr/lib/libc.so.6", O_RDONLY|O_CLOEXEC) = 3</usr/lib/libc.so.6>
clone3({flags=CLONE_VM|CLONE_VFORK, exit_signal=SIGCHLD, stack=0x1, stack_size=0x9000}, 88) = 102
"#;
        let child = r#"execve("/t/land/decide", ["/t/land/decide", "replay"], 0x1 /* 3 vars */) = 0
openat(AT_FDCWD</r/rust/codec>, "/r/deploy/hosts/ashburn.json", O_RDONLY|O_CLOEXEC) = 3</r/deploy/hosts/ashburn.json>
"#;
        let other = r#"execve("/t/land/it-1", ["/t/land/it-1", "--list", "--format", "terse"], 0x1 /* 3 vars */) = 0
openat(AT_FDCWD</r/rust/codec>, "/r/rows/sources/coinbase.json", O_RDONLY|O_CLOEXEC) = 3</r/rows/sources/coinbase.json>
"#;
        fs::write(dir.join("t.101"), test).expect("write");
        fs::write(dir.join("t.102"), child).expect("write");
        fs::write(dir.join("t.103"), other).expect("write");
        let binaries = BTreeMap::from([("/t/land/it-1".to_owned(), "codec::it".to_owned())]);
        let inputs = read(&dir, &binaries, &[PathBuf::from("/r"), PathBuf::from("/t")]).expect("read");
        let got: Vec<(String, Access)> = inputs[&("codec::it".to_owned(), "a::b".to_owned())]
            .iter()
            .map(|(p, a)| (p.to_string_lossy().into_owned(), *a))
            .collect();
        assert_eq!(
            got,
            vec![
                ("/r/deploy/hosts/ashburn.json".to_owned(), Access::Read),
                ("/r/rows/evidence".to_owned(), Access::Looked),
                ("/r/rows/missing.json".to_owned(), Access::Absent),
                ("/r/rows/sources".to_owned(), Access::Listed),
                ("/r/rows/sources/kalshi.json".to_owned(), Access::Read),
                ("/t/land/decide".to_owned(), Access::Read),
            ]
        );
        assert_eq!(inputs.len(), 1);
        fs::remove_dir_all(&dir).expect("cleanup");
    }
}
