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
            Command::Sync => Ok(json!({"tape":tape,"cut":cut,"plan":digest_hex(&self.plan.0),"issues":self.journal.entries().len()})),
            Command::Advance => {
                let mut results = Vec::new();
                for entry in self.journal.entries() {
                    if self.graded.contains(&entry.issue.seq) {
                        continue;
                    }
                    if let Some(y) = entry.grades() {
                        let mut metrics = Vec::new();
                        let family = entry
                            .issue
                            .manifest
                            .calibration
                            .as_ref()
                            .ok_or("no registered protocol")?;
                        for h in &family.hypotheses {
                            let [vertex] = h.vertices.as_slice() else {
                                return Err("point score requires one vertex".into());
                            };
                            let p = vertex
                                .iter()
                                .map(|q| intake::forecast::number(q))
                                .collect::<Result<Vec<_>, _>>()?;
                            let score =
                                Score::distribution(&entry.forecast.domain.outcomes, &p, &y, 8)?;
                            let log = match score.log_loss {
                                LogLoss::Infinite => json!("infinite"),
                                LogLoss::Finite(s) => json!([ratio(&s.lower), ratio(&s.upper)]),
                            };
                            metrics.push(json!({"id":digest_hex(&h.id),"brier":ratio(&score.brier),"log_loss":log}));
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
                if intake::forecast::close(
                    self.issuer.desk().view(),
                    &forecast.domain.claims().next().ok_or("claim")?,
                )? != close_ns
                {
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
