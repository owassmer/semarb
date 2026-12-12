//! Read-only assessment control on a finite, authenticated prefix. It never
//! replaces the current exact-only decision with the historical decision.
use desk::decide::{decide_view, DecideConfig, ShadowAssessment};
use desk::persistence::{write_assessed_payload, write_canonical_payload};
use desk::settlement::journal::Journal;
use latent::Latent;
use reading::corpus::Corpus;
use serde_json::json;
use std::path::Path;
use tape::blob::{digest_hex, sha256_bytes};

pub(super) fn run(args: &[String]) -> Result<(), String> {
    let [dir, plan, tail, output] = args else {
        return Err(super::USAGE.into());
    };
    let output = Path::new(output);
    std::fs::create_dir(output).map_err(|e| e.to_string())?;
    let expected = sha256_bytes(&std::fs::read(plan).map_err(|e| e.to_string())?);
    let model = sha256_bytes(&Latent::new(43).to_bytes().map_err(|e| e.to_string())?);
    let mut journal = Journal::audit(Path::new(dir), None)?;
    let indices = journal.advance_before(tail.parse().map_err(|_| "invalid tail")?)?;
    let tape = journal.tape_identity();
    for i in indices {
        let issue = journal.binding(i)?;
        let m = &issue.manifest;
        if m.observation
            .as_ref()
            .is_none_or(|o| o.plan_sha256 != expected)
            || m.model_sha256 != model
            || m.reading.is_some()
        {
            return Err("foreign program, reader or issuer".into());
        }
        let mut summary = json!({"tape":digest_hex(&tape),"issue":issue.seq,"cut":m.cut,"digest":digest_hex(&issue.manifest_sha256)});
        match ShadowAssessment::from_journal(&journal, tape, m.cut, issue.seq, &m.domain, None) {
            Ok(assessment) => {
                let view = assessment.view();
                let corpus = Corpus::from_view(view);
                let config = DecideConfig::default();
                let base = decide_view(view, &corpus, None, &config);
                let pair = decide_view(view, &corpus, Some(&assessment), &config);
                let mut base_bytes = Vec::new();
                let mut control = Vec::new();
                write_canonical_payload(
                    base.economic.as_ref().ok_or("no exact decision")?,
                    &mut base_bytes,
                )?;
                write_canonical_payload(
                    pair.economic.as_ref().ok_or("lost exact decision")?,
                    &mut control,
                )?;
                if pair.cut != m.cut || base_bytes != control {
                    return Err("assessment changed exact-only decision".into());
                }
                let mut payload = Vec::new();
                write_assessed_payload(&assessment, &pair, &mut payload)?;
                summary["exact_sha256"] = json!(digest_hex(&sha256_bytes(&base_bytes)));
                summary["pair_sha256"] = json!(digest_hex(&sha256_bytes(&payload)));
                summary["survivors"] = json!(assessment.survivors().len());
                summary["shadow"] = match pair.shadow.as_ref().ok_or("missing shadow")? {
                    Ok(d) => {
                        json!({"admitted":d.admitted,"selected":d.selected.len(),"failure":d.failure})
                    }
                    Err(reason) => json!({"refused":reason}),
                };
                std::fs::write(output.join(format!("{}.json", issue.seq)), payload)
                    .map_err(|e| e.to_string())?;
            }
            Err(reason) => summary["refused"] = json!(reason),
        }
        println!("{summary}");
    }
    Ok(())
}
