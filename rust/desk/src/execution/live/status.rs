//! Launch logs are public. Build the projection from scratch; the original
//! cut, private decision payload, and replay evidence remain on the tape.
use serde_json::{json, Value};
use std::collections::BTreeMap;

fn code(row: &Value) -> &'static str {
    match row.get("refused").and_then(Value::as_str) {
        Some("no current forecast window") => "no_current_window",
        Some("activation window closed") => "expired",
        Some("issued menu already committed") => "consumed",
        Some("aggregate scoring partition is not a native cash law") => "shadow_only",
        Some("settlement forecast only: no executable public roster") => "no_roster",
        Some("no positive paired improvement") => "nonpositive_lower_bound",
        Some("no prior resolved calibration evidence") => "no_prior_grade",
        Some("no precommitted public execution evidence") => "missing_execution_evidence",
        Some("no armed verifier in this run") => "no_verifier",
        Some("model not registered before forecast") => "unregistered_policy",
        Some("native payout support or original public evidence changed") => "changed_publication",
        Some("policy comparison gap exceeds verified tolerance") => "comparison_gap",
        Some("different funded bases or clocks require joint continuation") => "incomparable",
        Some(_) => "refused_private_detail",
        None if row.get("excluded_allocations").is_some() => "allocation_excluded",
        None => "assessed",
    }
}

fn counts(row: &Value, fields: &[&str]) -> Value {
    let mut result = json!({});
    for k in fields {
        if let Some(n) = row[*k].as_u64() {
            result[*k] = json!(n);
        }
    }
    result
}

pub(super) fn policy(issue: Option<u64>, funding: Option<u64>, cut: u64, rows: &[Value], result: &Value) -> Value {
    let mut issues = Vec::new();
    let mut reasons = BTreeMap::new();
    let mut alternatives = 0usize;
    for row in rows {
        *reasons.entry(code(row)).or_insert(0usize) += 1;
        let Some(seq) = row["issue"].as_u64() else {
            continue;
        };
        let mut summary = counts(row, &["evidence_cut", "decision_cut"]);
        summary["issue"] = json!(seq);
        summary["reason"] = json!(code(row));
        summary["keeper"] = counts(
            &row["keeper"],
            &[
                "pools",
                "eligible",
                "production",
                "total_covered",
                "available_covered",
                "inventory_covered",
                "holds_covered",
                "conserved",
            ],
        );
        summary["population"] = counts(
            &row["public_population"],
            &["members", "market_alternatives"],
        );
        if let Some(items) = row["alternatives"].as_array() {
            summary["evaluations"] = json!(items.len());
            alternatives += items.len();
            for item in items {
                *reasons.entry(code(item)).or_insert(0) += 1;
            }
        }
        if let Some(proofs) = row["family"]["exclusions"].as_array() {
            summary["bounded_subtrees"] = json!(proofs.len());
        }
        issues.push(summary);
    }
    let outcome = match result["decision"].as_str() {
        Some("hold") => "hold",
        Some("eligible") => "eligible",
        Some("recorded") => "recorded",
        _ if result["durable_intents"].is_u64() => "intents_recorded",
        _ => "outcome_private_detail",
    };
    let mut public = counts(
        result,
        &["decision_seq", "durable_intents", "observed_through"],
    );
    public["cut"] = json!(cut);
    public["decision"] = json!(outcome);
    json!({"issue":issue,"funding_seq":funding,"result":public,"comparisons":issues,"evaluations":alternatives,"reasons":reasons})
}

#[test]
fn allowlist_does_not_export_private_material() {
    let secret = "private-keeper-account";
    let row = json!({"issue":4,"keeper":{"eligible":1,"production":secret,"account":secret},"selected":{"wires":[secret]},"alternatives":[{"refused":secret,"frontier":{"orders":[secret]}},{"refused":"no positive paired improvement"}]});
    let value = policy(
        Some(4),
        None,
        9,
        &[row],
        &json!({"decision":"hold","account":secret,"wires":[secret]}),
    );
    assert_eq!(value["comparisons"][0]["keeper"], json!({"eligible":1}));
    assert_eq!(value["reasons"]["nonpositive_lower_bound"], 1);
    assert_eq!(value["reasons"]["refused_private_detail"], 1);
    assert_eq!(value["result"], json!({"decision":"hold","cut":9}));
    assert!(!serde_json::to_vec(&value)
        .unwrap()
        .windows(secret.len())
        .any(|w| w == secret.as_bytes()));
}
