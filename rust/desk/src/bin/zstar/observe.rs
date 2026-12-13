//! Long-lived public observation issuer. Input selects an already recorded
//! claim, never supplies a price, features, test vector, grade or funding.
use desk::settlement::journal::{Issuer, Journal};
use desk::settlement::observation::{protocol, Program};
use desk::settlement::score::{LogLoss, Score};
use latent::Latent;
use proposer::q_to_ratio_string as ratio;
use serde::Deserialize;
use serde_json::{json, Value};
use std::io::{BufRead, Write};
use std::path::Path;
use tape::blob::digest_hex;
#[path = "observe/recovery.rs"]
mod recovery;

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
enum Command {
    Sync,
    Advance,
    Issue {
        role: String,
        ticker: String,
        close_ns: u64,
    },
}

struct Observer {
    issuer: Issuer,
    journal: Journal,
    program: Program,
    plan: ([u8; 32], u64),
    graded: std::collections::BTreeSet<u64>,
}

impl Observer {
    fn open(dir: &Path, plan: &Path) -> Result<Self, String> {
        let issuer = Issuer::open(dir, Latent::new(43), None)?;
        let bytes = std::fs::read(plan).map_err(|e| e.to_string())?;
        let program = Program::parse(&bytes)?;
        let hash = issuer
            .desk()
            .blob_store()
            .put(&bytes)
            .map_err(|e| e.to_string())?;
        Ok(Self {
            issuer,
            journal: Journal::audit(dir, None)?,
            program,
            plan: (hash, u64::try_from(bytes.len()).map_err(|_| "plan size")?),
            graded: std::collections::BTreeSet::new(),
        })
    }
    fn run(&mut self, cmd: Command) -> Result<Value, String> {
        let cut = self.issuer.advance()?;
        for i in self.journal.advance_before(cut)? {
            let issued = self.journal.binding(i)?;
            if issued
                .manifest
                .observation
                .as_ref()
                .is_none_or(|o| o.plan_sha256 != self.plan.0)
            {
                return Err("foreign program on observation tape".into());
            }
        }
        let tape = digest_hex(&self.journal.tape_identity());
        match cmd {
            Command::Sync => Ok(
                json!({"tape":tape,"cut":cut,"plan":digest_hex(&self.plan.0),"issues":self.journal.entries().len()}),
            ),
            Command::Advance => {
                let mut results = Vec::new();
                for entry in self.journal.entries() {
                    if self.graded.contains(&entry.issue.seq) {
                        continue;
                    }
                    if let Some(y) = entry.scoring_grade()? {
                        let mut metrics = Vec::new();
                        let family = entry
                            .issue
                            .manifest
                            .calibration
                            .as_ref()
                            .ok_or("no registered protocol")?;
                        for h in &family.hypotheses {
                            if h.vertices.is_empty() {
                                return Err("empty forecast family".into());
                            }
                            for (j, vertex) in h.vertices.iter().enumerate() {
                                let p = vertex
                                    .iter()
                                    .map(|q| intake::forecast::number(q))
                                    .collect::<Result<Vec<_>, _>>()?;
                                let score = Score::distribution(
                                    &entry.forecast.domain.outcomes,
                                    &p,
                                    &y,
                                    8,
                                )?;
                                let log = match score.log_loss {
                                    LogLoss::Infinite => json!("infinite"),
                                    LogLoss::Finite(s) => json!([ratio(&s.lower), ratio(&s.upper)]),
                                };
                                let mut metric = json!({"id":digest_hex(&h.id),"brier":ratio(&score.brier),"log_loss":log});
                                if h.vertices.len() > 1 {
                                    metric["vertex"] = json!(j);
                                }
                                metrics.push(metric);
                            }
                        }
                        results.push(json!({"seq":entry.issue.seq,"digest":digest_hex(&entry.issue.manifest_sha256),"first":entry.first_usable,"finals":entry.resolved.iter().flatten().map(|(s,q)|(*s,ratio(q))).collect::<Vec<_>>(),"scores":metrics}));
                    }
                }
                for r in &results {
                    self.graded.insert(r["seq"].as_u64().ok_or("seq")?);
                }
                Ok(
                    json!({"tape":tape,"cut":cut,"plan":digest_hex(&self.plan.0),"issues":self.journal.entries().len(),"grades":results}),
                )
            }
            Command::Issue {
                role,
                ticker,
                close_ns,
            } => {
                let id = protocol(&self.plan.0, &role);
                let prior = self.journal.entries().iter().rev().find(|x| {
                    x.issue
                        .manifest
                        .calibration
                        .as_ref()
                        .is_some_and(|f| f.protocol == id)
                });
                if prior.is_some_and(|x| x.issue.manifest.close_wall_ns >= close_ns) {
                    return Err("duplicate or stale scheduled issue".into());
                }
                let forecast = self.program.derive(
                    self.issuer.desk(),
                    self.plan,
                    &role,
                    ticker.as_bytes(),
                    prior.map(|x| x.issue.manifest_sha256),
                )?;
                let deadline = forecast.observation.before_ns;
                let now = tape::clock::now().wall_ns;
                if now >= deadline {
                    return Err("observation issue deadline elapsed".into());
                }
                let earliest = forecast.domain.claims().try_fold(u64::MAX, |time, claim| {
                    intake::forecast::close(self.issuer.desk().view(), &claim).map(|t| time.min(t))
                })?;
                if earliest != close_ns {
                    return Err("requested close mismatch".into());
                }
                let (s, m) = self.issuer.submit_observation(forecast)?;
                let added = self
                    .journal
                    .advance_before(s.checked_add(1).ok_or("sequence overflow")?)?;
                if added.len() != 1 {
                    return Err("unexpected concurrent issue".into());
                }
                let issued = self.journal.binding(added.start)?;
                if issued.seq != s || issued.manifest != m {
                    return Err("different recorded issue".into());
                }
                Ok(
                    json!({"seq":s,"wall_ns":issued.wall_ns,"tape":tape,"digest":digest_hex(&issued.manifest_sha256),"manifest":issued.manifest}),
                )
            }
        }
    }
}

/// The recorder is the sole writer. Receipt, not an attempted publication,
/// advances the schedule. A missed slot cannot be backfilled after the fact.
pub(super) fn roll(args: &[String]) -> Result<(), String> {
    let (path, plan, options) = match args {
        [flag, plan] if flag == "--protocol" => {
            let bytes = std::fs::read(plan).map_err(|e| e.to_string())?;
            let program = Program::parse(&bytes)?;
            let report = json!({
                "plan":digest_hex(&program.plan_sha256()),
                "completion_protocol":program.completion_protocol()?
            });
            println!("{report}");
            return Ok(());
        }
        [path, plan, options @ ..] => (path, plan, options),
        _ => return Err(super::USAGE.into()),
    };
    let (retire,options)=match options {
        [rest @ ..,flag] if flag=="--reconcile-only"=>(true,rest),
        _=>(false,options),
    };
    let (follow, inspect, options) = match options {
        [rest @ .., flag] if flag == "--follow" => (true, false, rest),
        [rest @ .., flag] if flag == "--inspect" => (false, true, rest),
        _ => (false, false, options),
    };
    let (supervised, options) = match options {
        [rest @ .., flag] if flag == "--supervised" => (true, rest),
        _ => (false, options),
    };
    if retire && (inspect || follow){return Err("conflicting rolling modes".into());}
    let guard_env = std::env::var_os("SEMARB_SUPERVISED_ISSUER");
    if supervised != guard_env.is_some() || (supervised && (!follow || guard_env.as_deref() != Some(std::ffi::OsStr::new("1")))) {
        return Err("supervised issuance requires --supervised --follow and SEMARB_SUPERVISED_ISSUER=1".into());
    }
    let blobs = match options {
        [] => None,
        [key, path] if key == "--blob-dir" => Some(std::path::PathBuf::from(path)),
        _ => return Err(super::USAGE.into()),
    };
    let bytes = std::fs::read(plan).map_err(|e| e.to_string())?;
    let program = Program::parse(&bytes)?;
    if inspect {
        // Inspect the whole tape with today's reader. A changed reading
        // can change membership at a past cut. Reproducing a registered
        // forecast still requires its original law in the journal below.
        let mut desk = desk::Desk::open_view_only(Path::new(path)).map_err(|e| e.to_string())?;
        if let Some(root) = blobs {
            desk.set_blob_dir(root);
        }
        let records = desk.catch_up().map_err(|e| e.to_string())?;
        if records == 0 || records != desk.view().cut_u64() || desk.counts().decode_errors != 0 {
            return Err("incomplete public inspection prefix".into());
        }
        let model = program.initial_model(&desk.blob_store())?;
        let mut report = program.inspect_rolling(desk.view())?;
        report["scope"] = json!("current public reading with read-only economic comparisons");
        report["initial_weights_sha256"] = json!(digest_hex(model.digest()));
        if let Some(origin) = model.archive_origin() {
            report["initial_training"] = json!({
                "sha256":digest_hex(&origin.training),"available_ns":origin.available_ns
            });
        }
        println!("{report}");
        return Ok(());
    }
    let mut audit = Journal::audit(Path::new(path), blobs.clone())?;
    let plan = program.plan_sha256();
    let mut pending = None;
    let mut last = None;
    let mut empty_count = 0;
    let mut output = std::io::stdout().lock();
    // Reconcile the plan before allowing submission. Re-read the prefix
    // after authorization: the supervisor may have waited for a selector.
    let next = program.reconcile_rolling(&mut audit)?;
    if retire {
        let receipt = recovery::status(Path::new(path), &audit, next, &program)?;
        println!("{receipt}");
        return Ok(());
    }
    let initial = program.initial_model(&audit.desk().blob_store())?;
    let guard = recovery::Guard::start(Path::new(path), &bytes, &audit, next, &program, &mut output)?;
    let tape=audit.tape_identity();
    let verified_cut=audit.desk().view().cut_u64();
    drop(audit);
    let mut journal = Journal::open(Path::new(path), initial, blobs)?;
    if journal.tape_identity()!=tape {return Err("issuer tape replaced after supervisor handshake".into());}
    loop {
        let step = journal.rolling(&program)?;
        let cut = step.journal().desk().view().cut_u64();
        let trained = step.trained();
        if cut<verified_cut {return Err("issuer prefix regressed after supervisor handshake".into());}
        let mut row = json!({"plan":digest_hex(&plan),"cut":cut,"issues":step.journal().entries().len(),"trained":trained});
        if let Some((seq, expected)) = pending.take() {
            let receipt = step.journal()
                .entries()
                .iter()
                .find(|i| i.issue.seq == seq)
                .ok_or("unobserved forecast acknowledgement")?;
            if receipt.issue.manifest != expected {
                return Err("recorded portfolio differs from publication".into());
            }
            guard.clear()?;
            row["verified_issue"] = json!(seq);
        }
        if let Some((seq, m)) = step.publish(|deadline, digest| guard.prepare(cut, deadline, digest))? {
            row["submitted"] = json!(seq);
            pending = Some((seq, m));
        }
        let empty = journal.empty_windows(plan).skip(empty_count).collect::<Vec<_>>();
        if !empty.is_empty() {
            empty_count += empty.len();
            row["empty_windows"] = json!(empty);
        }
        if last.is_none()
            || row.get("empty_windows").is_some()
            || trained != 0
            || pending.is_some()
            || row.get("verified_issue").is_some()
        {
            writeln!(output, "{row}")
                .and_then(|()| output.flush())
                .map_err(|e| e.to_string())?;
        }
        if pending.is_none() && !follow {
            return Ok(());
        }
        if last == Some(cut) {
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
        last = Some(cut);
    }
}

pub(super) fn run(args: &[String]) -> Result<(), String> {
    let [path, plan] = args else {
        return Err(super::USAGE.into());
    };
    let mut o = Observer::open(Path::new(path), Path::new(plan))?;
    let mut output = std::io::stdout().lock();
    for request in std::io::stdin().lock().lines() {
        let response = match serde_json::from_str(&request.map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())
            .and_then(|cmd| o.run(cmd))
        {
            Ok(v) => v,
            Err(reason) => json!({"error":reason}),
        };
        writeln!(output, "{response}")
            .and_then(|()| output.flush())
            .map_err(|e| e.to_string())?;
    }
    Ok(())
}
