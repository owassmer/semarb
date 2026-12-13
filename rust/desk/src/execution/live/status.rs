//! Launch logs are public. Build the projection from scratch; the original
//! cut, private decision payload, and replay evidence remain on the tape.
use serde_json::{json, Value};
use std::collections::BTreeMap;

fn code(row: &Value) -> &'static str {
    match row.get("refused").and_then(Value::as_str) {
        Some("no current forecast window") => "no_current_window",
        Some("activation window closed") => "expired",
        Some("issued ticket already committed") => "consumed",
        Some("aggregate scoring partition is not a native cash law") => "shadow_only",
        Some("settlement forecast only: no executable public roster") => "no_roster",
        Some("no positive paired improvement") => "nonpositive_lower_bound",
        Some("no strict improvement over holding under the supported unresolved completion") => {
            "unresolved_completion_bound"
        }
        Some("no prior resolved calibration evidence") => "no_prior_grade",
        Some("no precommitted public execution evidence") => "missing_execution_evidence",
        Some("no armed verifier in this run") => "no_verifier",
        Some("model not registered before forecast") => "unregistered_policy",
        Some("native payout support or original public evidence changed") => "changed_publication",
        Some("policy comparison gap exceeds verified tolerance") => "comparison_gap",
        Some("different opening balances require a common funded conversion") => "incomparable",
        Some(_) => "refused_private_detail",
        None if row.get("excluded_allocations").is_some() => "allocation_excluded",
        None => "assessed",
    }
}

// Keep the selector's diagnosis even when admission stops a positive
// comparison. Only counters can leave the private economic receipt.
const DIAGNOSES: &[&str] = &[
    "not_priced",
    "incompatible_completion_floor",
    "no_strict_improvement_at_capacity",
    "public_evidence_alone_insufficient",
    "missing_transfer_evidence",
    "unregistered_transfer",
    "forward_comparison_refused",
    "insufficient_completion_floor",
    "positive_comparison_not_activated",
    "positive_comparison",
];

fn counts(row: &Value, fields: &[&str]) -> Value {
    let mut result = json!({});
    for k in fields {
        if let Some(n) = row[*k].as_u64() {
            result[*k] = json!(n);
        }
    }
    result
}

pub(in crate::execution) fn policy(issue: Option<u64>, funding: Option<u64>, cut: u64, rows: &[Value], result: &Value) -> Value {
    let mut issues = Vec::new();
    let mut reasons = BTreeMap::new();
    let mut evaluations = 0usize;
    for row in rows {
        if row.get("refused").is_some() {
            *reasons.entry(code(row)).or_insert(0usize) += 1;
        }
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
            // A public screen or refused allocation has no paired value.
            // Only the selector's completed act/hold comparison counts.
            let paired = items.iter().filter(|item| {
                let bound = &item["horizon"];
                bound["positive_lower"].is_string() && bound["relative_lower"].is_string()
            }).count();
            summary["evaluations"] = json!(paired);
            summary["diagnoses"] = counts(&row["evidence_gaps"]["counts"], DIAGNOSES);
            evaluations += paired;
            for item in items {
                if item.get("refused").is_some() {
                    *reasons.entry(code(item)).or_insert(0) += 1;
                }
            }
        }
        if let Some(proofs) = row["family"]["exclusions"].as_array() {
            summary["bounded_subtrees"] = json!(proofs.len());
        }
        let family = &row["family"];
        if let Some(books) = family["physical_books"].as_u64() {
            summary["physical_books"] = json!(books);
            // A single bound can cover more choices than any machine
            // integer can count. Preserve exact counts without exporting
            // the individual ladders or counting them as paired solves.
            for key in ["original", "retired", "current", "declared_bounded", "additional_bounded"] {
                if let Some(n) = family["coverage"][key].as_str().filter(|s| {
                    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
                }) {
                    summary["coverage"][key] = json!(n);
                }
            }
        }
        issues.push(summary);
    }
    let outcome = match result["decision"].as_str() {
        Some("hold") => "hold",
        Some("eligible") => "eligible",
        Some("recorded") => "recorded",
        Some("reprice") => "reprice",
        _ if result["durable_intents"].is_u64() => "intents_recorded",
        _ => "outcome_private_detail",
    };
    let mut public = counts(
        result,
        &["decision_seq", "durable_intents", "observed_through"],
    );
    public["cut"] = json!(cut);
    public["decision"] = json!(outcome);
    if let Some(last) = rows.last().filter(|r| r.get("decision").is_some()) {
        if last.get("refused").is_some() {
            public["reason"] = json!(code(last));
        }
        if let Some(n) = last["admitted_programs"]
            .as_u64()
            .or_else(|| last["choice"]["admitted_programs"].as_u64())
        {
            public["admitted_programs"] = json!(n);
        }
    }
    json!({"issue":issue,"funding_seq":funding,"result":public,"comparisons":issues,"evaluations":evaluations,"reasons":reasons})
}

#[test]
fn no_window_and_a_failed_comparison_do_not_claim_economic_dominance() {
    let hold = json!({"decision":"hold","cut":9});
    let gaps = [json!({"decision":"hold","refused":"no current forecast window"})];
    let idle = policy(None, Some(8), 9, &gaps, &hold);
    assert_eq!(idle["result"]["reason"], "no_current_window");
    assert_eq!(idle["evaluations"], 0);
    let rows = [
        json!({"issue":4, "alternatives":[{"horizon":{"positive_lower":"1/8","relative_lower":"1/16"}},{}], "evidence_gaps":{"counts":{
            "positive_comparison_not_activated":1, "not_priced":1, "sensitive":99
        }}}),
        json!({"decision":"hold","admitted_programs":2,
            "refused":"different opening balances require a common funded conversion"}),
    ];
    let blocked = policy(Some(4), None, 9, &rows, &hold);
    assert_eq!(blocked["evaluations"], 1);
    assert_eq!(blocked["comparisons"][0]["evaluations"], 1);
    assert_eq!(blocked["comparisons"][0]["diagnoses"],
        json!({"positive_comparison_not_activated":1,"not_priced":1}));
    assert_eq!(blocked["result"]["admitted_programs"], 2);
    assert_eq!(blocked["reasons"], json!({"incomparable":1}));
}

#[test]
fn sweep_bound_keeps_large_counts_without_claiming_funded_comparisons() {
    let count = "40593745163650849820";
    let receipt = json!({"issue":4, "family":{
        "physical_books":497, "coverage":{"current":count,"retired":"0","original":"private"},
        "ladders":[{"account":"private"}]},
        "refused":"no strict improvement over holding under the supported unresolved completion"});
    let public = policy(Some(4), None, 9, &[receipt], &json!({"decision":"hold"}));
    let summary = &public["comparisons"][0];
    assert_eq!(summary["reason"], "unresolved_completion_bound");
    assert_eq!(summary["physical_books"], 497);
    assert_eq!(summary["coverage"], json!({"current":count,"retired":"0"}));
    assert!(summary.get("ladders").is_none());
    assert_eq!(public["evaluations"], 0);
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
