//! Binary verification nodes. Edges bind the exact test executable, package programs,
//! tracked runtime data, pinned models, private evidence and verifier. Shipping
//! and incremental builds use disjoint stores. A normal standalone gate is cold.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, SystemTime};

use serde_json::{json, Value};
use sha2::{Digest, Sha256};

use crate::test_inputs::{self, Access, Inputs};
use crate::test_reach::Reaches;
use crate::{run_checked, sha256_bytes, sha256_file};

/// How long a recorded pass stands.
pub(crate) const TTL: Duration = Duration::from_secs(12 * 60 * 60);

/// The environment variables a test reads its inputs from: their values are part of every key.
const INPUT_ENV: [&str; 3] = [
    "SEMARB_PRIVATE_EVIDENCE",
    "SEMARB_TEST_READER",
    "SEMARB_PRIOR",
];

/// The record, in a directory of its own.
pub(crate) struct TestCache {
    dir: PathBuf,
    /// Every runtime input of the tree (see [`inputs_digest`]): a binary's key, and a test's where
    /// its reads are not traced.
    inputs: String,
    /// The verifier, the test runner and the runtime input variables: a traced test's key, whose
    /// record states the inputs it read.
    global: String,
    /// Whether the tests' reads are traced (see test_inputs.rs).
    traced: bool,
    ttl: Duration,
}

/// A binary a passing run recorded: its tests, and the commit whose gate ran them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct CachedBinary {
    pub(crate) binary_id: String,
    pub(crate) tests: Vec<String>,
    pub(crate) head: String,
}

/// What one gate runs and what it takes from the record. A binary whose key cannot be made
/// (`unkeyed`, with why) runs, and is not recorded: the record never stops a test from running.
#[derive(Debug, Default)]
pub(crate) struct Plan {
    pub(crate) to_run: BTreeSet<String>,
    pub(crate) cached: Vec<CachedBinary>,
    pub(crate) unkeyed: BTreeMap<String, String>,
    pub(crate) keys: BTreeMap<String, String>,
}

/// A test a record answers for, and the commit whose gate ran it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct CachedTest {
    pub(crate) binary_id: String,
    pub(crate) test: String,
    pub(crate) head: String,
}

/// What a land gate runs, test by test ([`TestCache::plan_tests`]): a test runs unless a passing
/// run recorded the same key, which binds the test's own name, the digest of every workspace item
/// it reaches in the objects its binary was linked from (test_reach.rs), the gate's toolchain and
/// profile, the tree's runtime inputs and, where it reaches `std::process`, its package's
/// executables. A test whose key cannot be made runs, and is not recorded.
#[derive(Debug, Default)]
pub(crate) struct TestPlan {
    /// Each binary's tests to run.
    pub(crate) run: BTreeMap<String, BTreeSet<String>>,
    /// The binaries every one of whose tests runs: the filter names the binary alone.
    pub(crate) whole: BTreeSet<String>,
    pub(crate) cached: Vec<CachedTest>,
    pub(crate) unkeyed: BTreeMap<String, String>,
    pub(crate) keys: BTreeMap<(String, String), String>,
    /// Each binary's path and its file's identity as planned (device, inode, length, modification
    /// time): a binary relinked while its tests run voids the plan. Its keys come from the objects
    /// it was linked from, not from its bytes, so its identity is what the plan depends on.
    pub(crate) binaries: BTreeMap<String, (PathBuf, String)>,
    pub(crate) tests: usize,
}

impl TestCache {
    pub(crate) fn from_env(repo_root: &Path, land: bool, traced: bool) -> Result<Option<TestCache>, String> {
        let root = if land {
            env::var_os("SEMARB_XTASK_TEST_CACHE")
        } else {
            env::var_os("SEMARB_XTASK_RECEIPT_DIR")
                .filter(|root| !root.is_empty())
                .map(|root| PathBuf::from(root).join("release-tests").into_os_string())
        };
        let dir = match root {
            Some(raw) if !raw.is_empty() => PathBuf::from(raw),
            Some(_) | None => return Ok(None),
        };
        fs::create_dir_all(&dir)
            .map_err(|err| format!("failed to create {}: {err}", dir.display()))?;
        // A traced gate keys its tests by what they read, not by the tree.
        let inputs = if traced { String::new() } else { inputs_digest(repo_root)? };
        Ok(Some(TestCache {
            dir,
            inputs,
            global: global_digest()?,
            traced,
            ttl: TTL,
        }))
    }

    #[cfg(test)]
    pub(crate) fn at(dir: &Path, inputs: &str, ttl: Duration) -> TestCache {
        TestCache {
            dir: dir.to_path_buf(),
            inputs: inputs.to_owned(),
            global: inputs.to_owned(),
            traced: false,
            ttl,
        }
    }

    pub(crate) fn traced(&self) -> bool {
        self.traced
    }

    pub(crate) fn revalidate(&self, repo_root: &Path, metadata: &Value, plan: &Plan) -> Result<(), String> {
        if inputs_digest(repo_root)? != self.inputs || self.plan(metadata)?.keys != plan.keys {
            return Err("verification inputs changed while testing".into());
        }
        Ok(())
    }

    pub(crate) fn inputs(&self) -> &str {
        &self.inputs
    }

    /// Each test binary `metadata` (nextest's `--binaries-metadata`) lists, keyed, and looked up.
    pub(crate) fn plan(&self, metadata: &Value) -> Result<Plan, String> {
        self.collect()?;
        let binaries = metadata["rust-binaries"]
            .as_object()
            .ok_or("the binaries metadata lists no rust-binaries")?;
        let target_dir = metadata["rust-build-meta"]["target-directory"]
            .as_str()
            .ok_or("the binaries metadata names no target directory")?;
        let mut executables: BTreeMap<PathBuf, String> = BTreeMap::new();
        let mut plan = Plan::default();
        for (binary_id, entry) in binaries {
            let key = match self.key(metadata, target_dir, binary_id, entry, &mut executables) {
                Ok(key) => key,
                Err(why) => {
                    plan.to_run.insert(binary_id.clone());
                    plan.unkeyed.insert(binary_id.clone(), why);
                    continue;
                }
            };
            match self.lookup(&key) {
                Ok(Some(record)) => plan.cached.push(CachedBinary {
                    binary_id: binary_id.clone(),
                    tests: record.tests,
                    head: record.head,
                }),
                Ok(None) => {
                    plan.to_run.insert(binary_id.clone());
                }
                // An unreadable record is no record: the binary runs, and its pass replaces it.
                Err(why) => {
                    plan.to_run.insert(binary_id.clone());
                    plan.unkeyed.insert(binary_id.clone(), why);
                }
            }
            plan.keys.insert(binary_id.clone(), key);
        }
        Ok(plan)
    }

    /// The key of one test binary: its bytes, its package's executables, and this tree's inputs.
    fn key(
        &self,
        metadata: &Value,
        target_dir: &str,
        binary_id: &str,
        entry: &Value,
        executables: &mut BTreeMap<PathBuf, String>,
    ) -> Result<String, String> {
        let binary_path = entry["binary-path"].as_str().ok_or("no binary-path")?;
        let mut hasher = Sha256::new();
        hasher.update(b"semarb binary verification v2\n");
        hasher.update(binary_id.as_bytes());
        hasher.update(entry.to_string().as_bytes());
        hasher.update(sha256_file(Path::new(binary_path))?.as_bytes());
        hasher.update(b"\n");
        let package = entry["package-id"].as_str().ok_or("no package-id")?;
        hasher.update(package_executables(metadata, target_dir, package, executables)?.as_bytes());
        hasher.update(self.inputs.as_bytes());
        Ok(hex(hasher))
    }

    /// Each test the test list `listing` names, keyed from its reach in `reaches` and looked up.
    pub(crate) fn plan_tests(&self, metadata: &Value, listing: &Value, reaches: &Reaches, context: &str) -> Result<TestPlan, String> {
        self.collect()?;
        let target_dir = metadata["rust-build-meta"]["target-directory"]
            .as_str()
            .ok_or("the binaries metadata names no target directory")?;
        let suites = listing["rust-suites"].as_object().ok_or("the test list has no rust-suites")?;
        let mut executables: BTreeMap<PathBuf, String> = BTreeMap::new();
        let mut memo = std::collections::HashMap::new();
        let mut plan = TestPlan::default();
        for (binary_id, suite) in suites {
            let entry = &metadata["rust-binaries"][binary_id.as_str()];
            let path = PathBuf::from(entry["binary-path"].as_str().ok_or_else(|| format!("{binary_id} has no binary-path"))?);
            let identity = file_identity(&path)?;
            plan.binaries.insert(binary_id.clone(), (path, identity));
            let cases = suite["testcases"].as_object().ok_or_else(|| format!("{binary_id} lists no testcases"))?;
            let mut runs = BTreeSet::new();
            let mut listed = 0usize;
            for (test, case) in cases {
                // An ignored test is not run by the gate, and is neither run nor recorded here.
                if case["ignored"] == true {
                    continue;
                }
                listed += 1;
                let reach = match reaches.get(binary_id).and_then(|per| per.get(test)) {
                    Some(Some(reach)) => reach,
                    Some(None) | None => {
                        runs.insert(test.clone());
                        plan.unkeyed.insert(format!("{binary_id} {test}"), "no root of the test is a workspace item".into());
                        continue;
                    }
                };
                let mut hasher = Sha256::new();
                if self.traced {
                    // What the test reads is in its record, checked at lookup.
                    hasher.update(b"semarb test verification v2\n");
                    for part in [binary_id.as_str(), test.as_str(), reach.digest.as_str(), context, self.global.as_str()] {
                        hasher.update(part.len().to_le_bytes());
                        hasher.update(part.as_bytes());
                    }
                } else {
                    hasher.update(b"semarb test verification v1\n");
                    for part in [binary_id.as_str(), test.as_str(), reach.digest.as_str(), context] {
                        hasher.update(part.len().to_le_bytes());
                        hasher.update(part.as_bytes());
                    }
                    if reach.spawns {
                        let package = entry["package-id"].as_str().ok_or("no package-id")?;
                        hasher.update(package_executables(metadata, target_dir, package, &mut executables)?.as_bytes());
                    }
                    hasher.update(self.inputs.as_bytes());
                }
                let key = hex(hasher);
                match self.lookup_test(&key, &mut memo) {
                    Ok(Some(head)) => plan.cached.push(CachedTest { binary_id: binary_id.clone(), test: test.clone(), head }),
                    Ok(None) => {
                        runs.insert(test.clone());
                    }
                    Err(why) => {
                        runs.insert(test.clone());
                        plan.unkeyed.insert(format!("{binary_id} {test}"), why);
                    }
                }
                plan.keys.insert((binary_id.clone(), test.clone()), key);
            }
            plan.tests += listed;
            if !runs.is_empty() {
                if runs.len() == listed {
                    plan.whole.insert(binary_id.clone());
                }
                plan.run.insert(binary_id.clone(), runs);
            }
        }
        Ok(plan)
    }

    /// The inputs are those the plan was made under, and every binary is the one it planned.
    pub(crate) fn revalidate_tests(&self, repo_root: &Path, plan: &TestPlan) -> Result<(), String> {
        if !self.traced && inputs_digest(repo_root)? != self.inputs {
            return Err("verification inputs changed while testing".into());
        }
        if global_digest()? != self.global {
            return Err("the verifier, the test runner or the runtime input variables changed while testing".into());
        }
        for (binary_id, (path, identity)) in &plan.binaries {
            if file_identity(path)? != *identity {
                return Err(format!("{binary_id} changed while testing"));
            }
        }
        Ok(())
    }

    /// Record each test of the plan that passed in `output`, alone: a test runs in a process of its
    /// own, so a pass stands whatever its neighbours did. Returns how many it recorded.
    /// A traced gate records each test with the inputs its trace shows, digested now; a test the
    /// trace does not show ran unseen and is not recorded.
    pub(crate) fn record_tests(&self, plan: &TestPlan, output: &str, head: &str, traced: Option<&Inputs>) -> Result<usize, String> {
        let dir = self.dir.join("tests");
        fs::create_dir_all(&dir).map_err(|err| format!("failed to create {}: {err}", dir.display()))?;
        let mut memo = std::collections::HashMap::new();
        let mut recorded = 0;
        for (binary_id, tests) in passed_tests_by_binary(output) {
            let Some(planned) = plan.run.get(&binary_id) else { continue };
            for test in tests {
                if !planned.contains(&test) {
                    continue;
                }
                let Some(key) = plan.keys.get(&(binary_id.clone(), test.clone())) else { continue };
                let read = match (self.traced, traced) {
                    (false, _) => Value::Null,
                    (true, Some(inputs)) => match inputs.get(&(binary_id.clone(), test.clone())) {
                        Some(paths) => {
                            let mut lines = Vec::new();
                            for (path, access) in paths {
                                let digest = test_inputs::digest(path, *access, &mut memo)?;
                                lines.push(test_inputs::line(path, *access, &digest));
                            }
                            Value::Array(lines)
                        }
                        None => continue,
                    },
                    (true, None) => continue,
                };
                let evidence = json!({ "key": key, "binary_id": binary_id, "test": test, "head": head, "inputs": read });
                let record = json!({ "sha256": sha256_bytes(evidence.to_string().as_bytes()), "evidence": evidence });
                let path = dir.join(format!("{key}.json"));
                let staged = dir.join(format!(".{key}.{}.tmp", std::process::id()));
                fs::write(&staged, record.to_string()).map_err(|err| format!("failed to write {}: {err}", staged.display()))?;
                fs::rename(&staged, &path).map_err(|err| format!("failed to write {}: {err}", path.display()))?;
                recorded += 1;
            }
        }
        Ok(recorded)
    }

    fn lookup_test(&self, key: &str, memo: &mut std::collections::HashMap<(PathBuf, Access), String>) -> Result<Option<String>, String> {
        let path = self.dir.join("tests").join(format!("{key}.json"));
        if !path.is_file() || !self.fresh(&path) {
            return Ok(None);
        }
        let text = fs::read_to_string(&path).map_err(|err| format!("failed to read {}: {err}", path.display()))?;
        let value: Value = serde_json::from_str(&text).map_err(|err| format!("{} is no record: {err}", path.display()))?;
        let evidence = &value["evidence"];
        if evidence["key"] != key || value["sha256"] != sha256_bytes(evidence.to_string().as_bytes()) {
            return Err(format!("{} has a different verification commitment", path.display()));
        }
        if self.traced {
            // The record stands only where every input it read is as it was.
            let inputs = evidence["inputs"].as_array().ok_or_else(|| format!("{} states no inputs", path.display()))?;
            for input in inputs {
                let (Some(file), Some(access), Some(digest)) = (input[0].as_str(), input[1].as_str(), input[2].as_str()) else {
                    return Err(format!("{} states an input that is no input", path.display()));
                };
                let access = Access::parse(access).ok_or_else(|| format!("{} states an unknown access", path.display()))?;
                if test_inputs::digest(Path::new(file), access, memo)? != digest {
                    return Ok(None);
                }
            }
        }
        match evidence["head"].as_str() {
            Some(head) => Ok(Some(head.to_owned())),
            None => Err(format!("{} names no commit", path.display())),
        }
    }

    /// Record every binary this gate ran, with the tests that passed in it, from the output of a
    /// run in which every test passed. Returns how many it recorded.
    /// A failed workspace run can still finish independent binaries. Only
    /// retain a binary when nextest lists exactly the passes we observed.
    pub(crate) fn completed(&self, plan: &Plan, output: &str, listing: &Value, head: &str) -> Result<usize, String> {
        let mut passed = passed_tests_by_binary(output);
        passed.retain(|id, tests| {
            let suite = &listing["rust-suites"][id];
            let Some(cases) = suite["testcases"].as_object() else { return false };
            if suite["status"] != "listed" || suite["binary-id"] != *id {
                return false;
            }
            let mut required = BTreeSet::new();
            for (name, case) in cases {
                if case["ignored"] == true {
                    continue;
                }
                if case["ignored"] != false || case["filter-match"]["status"] != "matches" {
                    return false;
                }
                required.insert(name);
            }
            tests.len() == required.len() && tests.iter().collect::<BTreeSet<_>>() == required
        });
        self.store_passes(plan, &passed, head)
    }

    pub(crate) fn record(&self, plan: &Plan, output: &str, head: &str) -> Result<usize, String> {
        self.store_passes(plan, &passed_tests_by_binary(output), head)
    }

    fn store_passes(&self, plan: &Plan, passed: &BTreeMap<String, Vec<String>>, head: &str) -> Result<usize, String> {
        let mut recorded = 0;
        for binary_id in &plan.to_run {
            let Some(key) = plan.keys.get(binary_id) else {
                continue;
            };
            let tests = match passed.get(binary_id) {
                Some(tests) => tests.clone(),
                None => continue,
            };
            let evidence = json!({ "key": key, "binary_id": binary_id, "tests": tests, "head": head });
            let record = json!({
                "sha256": sha256_bytes(evidence.to_string().as_bytes()),
                "evidence": evidence,
            });
            let path = self.dir.join(format!("{key}.json"));
            let staged = self.dir.join(format!(".{key}.{}.tmp", std::process::id()));
            fs::write(&staged, record.to_string())
                .map_err(|err| format!("failed to write {}: {err}", staged.display()))?;
            fs::rename(&staged, &path)
                .map_err(|err| format!("failed to write {}: {err}", path.display()))?;
            recorded += 1;
        }
        Ok(recorded)
    }

    fn lookup(&self, key: &str) -> Result<Option<CachedBinary>, String> {
        let path = self.dir.join(format!("{key}.json"));
        if !path.is_file() || !self.fresh(&path) {
            return Ok(None);
        }
        let text = fs::read_to_string(&path)
            .map_err(|err| format!("failed to read {}: {err}", path.display()))?;
        let value: Value = serde_json::from_str(&text)
            .map_err(|err| format!("{} is no record: {err}", path.display()))?;
        let evidence = &value["evidence"];
        if evidence["key"] != key || value["sha256"] != sha256_bytes(evidence.to_string().as_bytes()) {
            return Err(format!("{} has a different verification commitment", path.display()));
        }
        let value = evidence;
        let tests = value["tests"]
            .as_array()
            .ok_or_else(|| format!("{} lists no tests", path.display()))?
            .iter()
            .map(|test| test.as_str().map(str::to_owned))
            .collect::<Option<Vec<String>>>()
            .ok_or_else(|| format!("{} lists a test that is no name", path.display()))?;
        let (Some(binary_id), Some(head)) = (value["binary_id"].as_str(), value["head"].as_str()) else {
            return Err(format!("{} names no binary or commit", path.display()));
        };
        Ok(Some(CachedBinary {
            binary_id: binary_id.to_owned(),
            tests,
            head: head.to_owned(),
        }))
    }

    /// A record written within the TTL. One whose time cannot be read, or lies ahead of the
    /// clock, does not stand.
    fn fresh(&self, path: &Path) -> bool {
        let written = match fs::metadata(path).and_then(|meta| meta.modified()) {
            Ok(written) => written,
            Err(_) => return false,
        };
        match SystemTime::now().duration_since(written) {
            Ok(age) => age < self.ttl,
            Err(_) => false,
        }
    }

    /// Remove the records past the TTL, so the directory holds what can still be used.
    fn collect(&self) -> Result<(), String> {
        for dir in [self.dir.clone(), self.dir.join("tests")] {
            let entries = match fs::read_dir(&dir) {
                Ok(entries) => entries,
                Err(err) if err.kind() == std::io::ErrorKind::NotFound => continue,
                Err(err) => return Err(format!("failed to read {}: {err}", dir.display())),
            };
            for entry in entries.flatten() {
                let path = entry.path();
                if path.extension() == Some(OsStr::new("json")) && !self.fresh(&path) {
                    fs::remove_file(&path)
                        .map_err(|err| format!("failed to remove {}: {err}", path.display()))?;
                }
            }
        }
        Ok(())
    }
}

/// A file's identity on its filesystem: device, inode, length and modification time.
fn file_identity(path: &Path) -> Result<String, String> {
    use std::os::unix::fs::MetadataExt;
    let meta = fs::metadata(path).map_err(|err| format!("{}: {err}", path.display()))?;
    Ok(format!("{}:{}:{}:{}.{}", meta.dev(), meta.ino(), meta.len(), meta.mtime(), meta.mtime_nsec()))
}

/// The executables of `package`, by name and digest, one line each.
fn package_executables(
    metadata: &Value,
    target_dir: &str,
    package: &str,
    executables: &mut BTreeMap<PathBuf, String>,
) -> Result<String, String> {
    let mut out = String::new();
    if let Some(listed) = metadata["rust-build-meta"]["non-test-binaries"][package].as_array() {
        let mut own: Vec<(String, PathBuf)> = Vec::new();
        for exe in listed {
            let (Some(name), Some(rel)) = (exe["name"].as_str(), exe["path"].as_str()) else {
                return Err(format!("{package} lists an executable with no name or path"));
            };
            own.push((name.to_owned(), Path::new(target_dir).join(rel)));
        }
        own.sort();
        for (name, path) in own {
            let digest = match executables.get(&path) {
                Some(digest) => digest.clone(),
                None => {
                    let digest = sha256_file(&path)?;
                    executables.insert(path.clone(), digest.clone());
                    digest
                }
            };
            out.push_str(&format!("{name}={digest}\n"));
        }
    }
    Ok(out)
}

/// The nextest filter that runs exactly the plan's tests: a binary all of whose tests run by its
/// id, another by its id and each test's exact name. A name the filter grammar cannot hold whole
/// (a parenthesis, a comma or a space) runs its whole binary.
pub(crate) fn filterset(plan: &TestPlan) -> String {
    let plain = |name: &str| !name.chars().any(|c| matches!(c, '(' | ')' | ',') || c.is_whitespace());
    let mut terms = Vec::new();
    for (binary_id, tests) in &plan.run {
        if plan.whole.contains(binary_id) || !plain(binary_id) || !tests.iter().all(|test| plain(test)) {
            terms.push(format!("binary_id(={binary_id})"));
        } else {
            let names: Vec<String> = tests.iter().map(|test| format!("test(={test})")).collect();
            terms.push(format!("(binary_id(={binary_id}) & ({}))", names.join(" | ")));
        }
    }
    terms.join(" | ")
}

/// One line per test the per-test record answers for, as [`cached_lines`] writes them.
pub(crate) fn cached_test_lines(cached: &[CachedTest]) -> String {
    let mut out = String::new();
    for test in cached {
        let head: String = test.head.chars().take(12).collect();
        out.push_str(&format!("        PASS [cached from {head}] {} {}\n", test.binary_id, test.test));
    }
    out
}

/// `metadata` with only the binaries this gate runs: nextest runs what it lists.
pub(crate) fn metadata_to_run(metadata: &Value, to_run: &BTreeSet<String>) -> Value {
    let mut filtered = metadata.clone();
    if let Some(binaries) = filtered["rust-binaries"].as_object_mut() {
        binaries.retain(|binary_id, _| to_run.contains(binary_id));
    }
    filtered
}

/// The tests each binary passed, from nextest's output: `PASS [ 1.2s] (k/n) <binary> <test>`.
/// Any other status, a leak included, records nothing for its test.
pub(crate) fn passed_tests_by_binary(output: &str) -> BTreeMap<String, Vec<String>> {
    let mut passed: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for line in output.lines() {
        let tokens: Vec<&str> = line.split_whitespace().collect();
        if let ["PASS", .., binary_id, test] = tokens.as_slice() {
            passed
                .entry((*binary_id).to_owned())
                .or_default()
                .push((*test).to_owned());
        }
    }
    passed
}

/// One line per test a record carries, in the shape the gate's own checks read a pass by: its
/// first word PASS, its last the test, and between them the commit whose gate ran it.
pub(crate) fn cached_lines(cached: &[CachedBinary]) -> String {
    let mut out = String::new();
    for binary in cached {
        let head: String = binary.head.chars().take(12).collect();
        for test in &binary.tests {
            out.push_str(&format!(
                "        PASS [cached from {head}] {} {test}\n",
                binary.binary_id
            ));
        }
    }
    out
}

/// The digest of every input a test reads at runtime that no binary holds.
fn inputs_digest(repo_root: &Path) -> Result<String, String> {
    let mut hasher = Sha256::new();
    let listing = run_checked(
        Command::new("git")
            .current_dir(repo_root)
            .args(["ls-tree", "-r", "-z", "--full-tree", "HEAD"]),
        "git ls-tree",
    )?;
    for entry in tree_entries_outside_compiled_sources(listing.as_bytes()) {
        hasher.update(entry);
        hasher.update(b"\0");
    }
    let verifier = env::current_exe().map_err(|err| err.to_string())?;
    hasher.update(sha256_file(&verifier)?);
    let nextest = crate::find_executable(&env::var("PATH").map_err(|e| e.to_string())?, "cargo-nextest")
        .ok_or("missing cargo-nextest")?;
    hasher.update(sha256_file(Path::new(&nextest))?);
    for name in INPUT_ENV {
        hasher.update(name.as_bytes());
        if let Some(value) = env::var_os(name) {
            let root = PathBuf::from(value);
            hasher.update(root.as_os_str().as_encoded_bytes());
            hasher.update(input_tree(&root)?);
        }
        hasher.update(b"\n");
    }
    Ok(hex(hasher))
}

/// The directories the runtime input variables name: a traced test's reads under them are inputs.
pub(crate) fn input_roots() -> Vec<PathBuf> {
    INPUT_ENV.iter().filter_map(env::var_os).filter(|v| !v.is_empty()).map(PathBuf::from).collect()
}

/// The verifier, the test runner, and the runtime input variables' names and values.
fn global_digest() -> Result<String, String> {
    let mut hasher = Sha256::new();
    let verifier = env::current_exe().map_err(|err| err.to_string())?;
    hasher.update(sha256_file(&verifier)?);
    let nextest = crate::find_executable(&env::var("PATH").map_err(|e| e.to_string())?, "cargo-nextest")
        .ok_or("missing cargo-nextest")?;
    hasher.update(sha256_file(Path::new(&nextest))?);
    for name in INPUT_ENV {
        hasher.update(name.as_bytes());
        if let Some(value) = env::var_os(name) {
            hasher.update(value.as_encoded_bytes());
        }
        hasher.update(b"\n");
    }
    Ok(hex(hasher))
}

fn hex(hasher: Sha256) -> String {
    let mut out = String::with_capacity(64);
    for byte in hasher.finalize() {
        out.push_str(&format!("{byte:02x}"));
    }
    out
}

/// The entries of `git ls-tree -r -z` that are not the workspace's Rust sources: every tracked
/// file but a `.rs` file under `rust/`, which compiles into the binaries the key already holds.
pub(crate) fn tree_entries_outside_compiled_sources(listing: &[u8]) -> Vec<&[u8]> {
    listing
        .split(|byte| *byte == 0)
        .filter(|entry| !entry.is_empty())
        .filter(|entry| {
            // An entry with no path, or a path that is not UTF-8, is kept: it is in the digest.
            let path = match entry.iter().position(|byte| *byte == b'\t') {
                Some(tab) => &entry[tab + 1..],
                None => return true,
            };
            let path = match std::str::from_utf8(path) {
                Ok(path) => Path::new(path),
                Err(_) => return true,
            };
            let first = path.components().next().map(|c| c.as_os_str());
            !(first == Some(OsStr::new("rust")) && path.extension() == Some(OsStr::new("rs")))
        })
        .collect()
}

fn input_tree(root: &Path) -> Result<String, String> {
    let mut paths = Vec::new();
    let mut pending = vec![root.to_owned()];
    while let Some(path) = pending.pop() {
        let meta = fs::symlink_metadata(&path).map_err(|err| format!("{}: {err}", path.display()))?;
        if meta.is_dir() {
            for entry in fs::read_dir(&path).map_err(|err| err.to_string())? {
                pending.push(entry.map_err(|err| err.to_string())?.path());
            }
        } else if meta.is_file() {
            paths.push((meta.len(), path));
        } else {
            return Err(format!("non-regular verification input {}", path.display()));
        }
    }
    // Timestamps can collide within one filesystem tick, including ctime.
    // Read mutable inputs by bytes, largest first to balance the workers.
    paths.sort_unstable();
    let cpus = std::thread::available_parallelism().map_err(|e| e.to_string())?;
    let workers = cpus.get().min(paths.len());
    let pending = std::sync::Mutex::new(paths);
    std::thread::scope(|scope| {
        let mut handles = Vec::new();
        for _ in 0..workers {
            handles.push(scope.spawn(|| -> Result<_, String> {
                let mut files = BTreeMap::new();
                loop {
                    let next = pending.lock().map_err(|e| e.to_string())?.pop();
                    let Some((_, path)) = next else { break };
                    let name = path.to_str().ok_or("non-UTF8 verification input")?.to_owned();
                    files.insert(name, content(&path)?);
                }
                Ok(files)
            }));
        }
        let mut files = BTreeMap::new();
        for handle in handles {
            files.extend(handle.join().map_err(|_| "verification worker panicked")??);
        }
        Ok(crate::combine_named_digests(&files))
    })
}

fn content(path: &Path) -> Result<String, String> {
    let mut file = fs::File::open(path).map_err(|err| err.to_string())?;
    let mut hasher = Sha256::new();
    let mut buffer = vec![0u8; 128 * 1024];
    loop {
        let size = std::io::Read::read(&mut file, &mut buffer).map_err(|err| err.to_string())?;
        if size == 0 {
            break;
        }
        hasher.update(&buffer[..size]);
    }
    Ok(hex(hasher))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn world(root: &Path) -> Value {
        let target = root.join("target");
        fs::create_dir_all(target.join("release")).expect("target");
        fs::write(root.join("capture-it"), b"capture's tests").expect("binary");
        fs::write(root.join("view-lib"), b"view's tests").expect("binary");
        fs::write(target.join("release").join("capture"), b"capture the binary").expect("exe");
        json!({
            "rust-build-meta": {
                "target-directory": target.to_str().expect("utf-8"),
                "non-test-binaries": {
                    "path+file:///w/capture#0.0.0": [
                        {"name": "capture", "kind": "bin-exe", "path": "release/capture"}
                    ]
                }
            },
            "rust-binaries": {
                "capture::it": {
                    "binary-path": root.join("capture-it").to_str().expect("utf-8"),
                    "package-id": "path+file:///w/capture#0.0.0"
                },
                "view": {
                    "binary-path": root.join("view-lib").to_str().expect("utf-8"),
                    "package-id": "path+file:///w/view#0.0.0"
                }
            }
        })
    }

    const RUN: &str = "\
        PASS [   1.234s] (  1/3) capture::it ops::restarts\n\
        SLOW [> 30.000s] capture::it ops::slow_one\n\
        PASS [  31.000s] (  2/3) capture::it ops::slow_one\n\
        PASS [   0.010s] (  3/3) view state::merges\n\
     Summary [  31.300s] 3 tests run: 3 passed, 0 skipped\n";

    fn scratch(name: &str) -> PathBuf {
        let dir = env::temp_dir().join(format!("semarb-test-cache-{name}-{}", std::process::id()));
        if dir.exists() {
            fs::remove_dir_all(&dir).expect("clean");
        }
        fs::create_dir_all(&dir).expect("scratch");
        dir
    }

    #[test]
    fn a_binary_runs_again_exactly_when_its_bytes_its_packages_executables_or_its_inputs_change() {
        let root = scratch("keys");
        let metadata = world(&root);
        let cache = TestCache::at(&root.join("record"), "inputs-1", TTL);
        fs::create_dir_all(root.join("record")).expect("record");

        let first = cache.plan(&metadata).expect("a plan");
        assert_eq!(first.to_run.len(), 2);
        assert_eq!(cache.record(&first, RUN, "a1b2c3d4e5f6a7b8").expect("recorded"), 2);

        let second = cache.plan(&metadata).expect("a plan");
        assert!(second.to_run.is_empty(), "both passed with these bytes: {:?}", second.to_run);
        let capture = second
            .cached
            .iter()
            .find(|b| b.binary_id == "capture::it")
            .expect("capture's record");
        assert_eq!(capture.tests, vec!["ops::restarts", "ops::slow_one"]);

        // The package's own executable changes, and its test binary does not relink: it runs.
        fs::write(root.join("target").join("release").join("capture"), b"capture, changed").expect("exe");
        let third = cache.plan(&metadata).expect("a plan");
        assert_eq!(third.to_run, BTreeSet::from(["capture::it".to_owned()]));

        // A test binary's own bytes change: it runs, and the other does not.
        fs::write(root.join("target").join("release").join("capture"), b"capture the binary").expect("exe");
        fs::write(root.join("view-lib"), b"view's tests, changed").expect("binary");
        let fourth = cache.plan(&metadata).expect("a plan");
        assert_eq!(fourth.to_run, BTreeSet::from(["view".to_owned()]));

        // The inputs no binary holds change: every binary runs.
        let other_inputs = TestCache::at(&root.join("record"), "inputs-2", TTL);
        assert_eq!(other_inputs.plan(&metadata).expect("a plan").to_run.len(), 2);
        fs::remove_dir_all(&root).expect("clean");
    }

    #[test]
    fn a_partial_run_only_reuses_complete_independent_binaries() {
        let root = scratch("partial");
        let metadata = world(&root);
        let cache = TestCache::at(&root.join("record"), "inputs", TTL);
        fs::create_dir_all(&cache.dir).unwrap();
        let plan = cache.plan(&metadata).unwrap();
        let case = json!({"ignored":false,"filter-match":{"status":"matches"}});
        let listing = json!({"rust-suites":{
            "capture::it":{"status":"listed","binary-id":"capture::it","testcases":{
                "ops::restarts":case,"ops::slow_one":case}},
            "view":{"status":"listed","binary-id":"view","testcases":{"state::merges":case}}
        }});
        let failed = RUN.replace("PASS [  31.000s]", "FAIL [  31.000s]");
        assert_eq!(cache.completed(&plan, &failed, &listing, "a1b2c3d4e5f6").unwrap(), 1);
        let next = cache.plan(&metadata).unwrap();
        assert_eq!(next.to_run, BTreeSet::from(["capture::it".to_owned()]));
        assert_eq!(next.cached[0].binary_id, "view");
        assert_eq!(cache.completed(&plan, &format!("{RUN}{RUN}"), &listing, "a1b2c3d4e5f6").unwrap(), 0);
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn identical_size_evidence_replacement_invalidates_the_result() {
        let root = scratch("input-changes");
        let data = root.join("evidence");
        fs::create_dir_all(&data).unwrap();
        let path = data.join("receipt");
        fs::write(&path, b"old").unwrap();
        let old = input_tree(&data).unwrap();
        let original = path.metadata().unwrap().modified().unwrap();
        fs::write(&path, b"new").unwrap();
        fs::File::options().write(true).open(&path).unwrap().set_modified(original).unwrap();
        assert_ne!(old, input_tree(&data).unwrap());
        fs::write(&path, b"old").unwrap();
        assert_eq!(old, input_tree(&data).unwrap());
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn a_binary_whose_key_cannot_be_made_runs_and_is_not_recorded() {
        let root = scratch("unkeyed");
        let metadata = world(&root);
        fs::create_dir_all(root.join("record")).expect("record");
        fs::remove_file(root.join("target").join("release").join("capture")).expect("exe");
        let cache = TestCache::at(&root.join("record"), "inputs", TTL);
        let plan = cache.plan(&metadata).expect("a plan, whatever one binary's key");
        assert_eq!(plan.to_run.len(), 2);
        assert!(plan.unkeyed.contains_key("capture::it"), "{:?}", plan.unkeyed);
        assert_eq!(cache.record(&plan, RUN, "head").expect("recorded"), 1, "view alone");
        let again = cache.plan(&metadata).expect("a plan");
        assert_eq!(again.to_run, BTreeSet::from(["capture::it".to_owned()]));
        fs::remove_dir_all(&root).expect("clean");
    }

    #[test]
    fn a_record_past_its_time_does_not_stand_and_is_removed() {
        let root = scratch("ttl");
        let metadata = world(&root);
        fs::create_dir_all(root.join("record")).expect("record");
        let cache = TestCache::at(&root.join("record"), "inputs", TTL);
        let plan = cache.plan(&metadata).expect("a plan");
        cache.record(&plan, RUN, "head").expect("recorded");
        let expired = TestCache::at(&root.join("record"), "inputs", Duration::ZERO);
        assert_eq!(expired.plan(&metadata).expect("a plan").to_run.len(), 2);
        let left = fs::read_dir(root.join("record")).expect("record").count();
        assert_eq!(left, 0, "the expired records are removed");
        fs::remove_dir_all(&root).expect("clean");
    }

    #[test]
    fn only_passes_are_taken_from_the_output_and_reported_in_the_shape_the_gate_reads() {
        let passed = passed_tests_by_binary(
            "PASS [ 1.0s] (1/4) capture::it a::passes\n\
             FAIL [ 2.0s] (2/4) capture::it a::fails\n\
             LEAK [ 1.0s] (3/4) view leaks::handles\n\
             TIMEOUT [300.0s] (4/4) reading::it live::hangs\n",
        );
        assert_eq!(passed, BTreeMap::from([("capture::it".to_owned(), vec!["a::passes".to_owned()])]));
        let lines = cached_lines(&[CachedBinary {
            binary_id: "desk".to_owned(),
            tests: vec!["live_vs_replay_equivalence_on_real_four_venue_tapes".to_owned()],
            head: "0123456789abcdef".to_owned(),
        }]);
        assert_eq!(
            lines,
            "        PASS [cached from 0123456789ab] desk live_vs_replay_equivalence_on_real_four_venue_tapes\n"
        );
        assert!(crate::test_output_passed_test(&lines, "live_vs_replay_equivalence_on_real_four_venue_tapes"));
    }

    #[test]
    fn the_inputs_leave_out_the_workspaces_rust_sources_alone() {
        let listing = b"100644 blob aaaa\trust/view/src/state.rs\0\
100644 blob bbbb\trust/view/Cargo.toml\0\
100644 blob cccc\trows/sources/kalshi.json\0\
100644 blob dddd\t.agents/tools/zs_factor_clocks.rs\0\
100644 blob eeee\trust/capture/tests/fixtures/frame.json\0";
        let kept: Vec<&str> = tree_entries_outside_compiled_sources(listing)
            .into_iter()
            .map(|entry| std::str::from_utf8(entry).expect("utf-8"))
            .collect();
        assert_eq!(
            kept,
            vec![
                "100644 blob bbbb\trust/view/Cargo.toml",
                "100644 blob cccc\trows/sources/kalshi.json",
                "100644 blob dddd\t.agents/tools/zs_factor_clocks.rs",
                "100644 blob eeee\trust/capture/tests/fixtures/frame.json",
            ]
        );
    }

    #[test]
    fn the_run_lists_only_the_binaries_it_runs() {
        let root = scratch("filter");
        let metadata = world(&root);
        let filtered = metadata_to_run(&metadata, &BTreeSet::from(["view".to_owned()]));
        let ids: Vec<&String> = filtered["rust-binaries"].as_object().expect("binaries").keys().collect();
        assert_eq!(ids, vec!["view"]);
        assert_eq!(filtered["rust-build-meta"], metadata["rust-build-meta"]);
        fs::remove_dir_all(&root).expect("clean");
    }
}
