//! One line on standard error every ten seconds: where the decision loop is
//! and for how long, how far it trails the publishers, and why the latest
//! decision proposed what it did. It runs on its own thread, so a loop that
//! is stuck in one stage still says which stage and since when.
use serde_json::{json, Map, Value};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, AtomicU8, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

// classified(objective_output): the live visibility interval Owen set on 2026-12-16.
const EVERY: Duration = Duration::from_secs(10);
// classified(objective_output): the most frequent reasons shown for each refusing stage.
const REASONS: usize = 3;

fn seconds(ns: u64) -> f64 {
    Duration::from_nanos(ns).as_secs_f64()
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Stage {
    Starting,
    Following,
    Repairing,
    AwaitingOwner,
    AwaitingCheckpoint,
    Draining,
    Warming,
    Pricing,
    Searching,
    Idle,
}

impl Stage {
    const ALL: [Stage; 10] = [
        Stage::Starting,
        Stage::Following,
        Stage::Repairing,
        Stage::AwaitingOwner,
        Stage::AwaitingCheckpoint,
        Stage::Draining,
        Stage::Warming,
        Stage::Pricing,
        Stage::Searching,
        Stage::Idle,
    ];

    fn name(self) -> &'static str {
        match self {
            Stage::Starting => "starting",
            Stage::Following => "following publications",
            Stage::Repairing => "repairing a lapped reader",
            Stage::AwaitingOwner => "awaiting the market owner",
            Stage::AwaitingCheckpoint => "awaiting the empirical checkpoint",
            Stage::Draining => "draining the market",
            Stage::Warming => "warming valuations",
            Stage::Pricing => "pricing the menu on the fold loop",
            Stage::Searching => "searching a portfolio",
            Stage::Idle => "idle",
        }
    }

    fn index(self) -> u8 {
        match self {
            Stage::Starting => 0,
            Stage::Following => 1,
            Stage::Repairing => 2,
            Stage::AwaitingOwner => 3,
            Stage::AwaitingCheckpoint => 4,
            Stage::Draining => 5,
            Stage::Warming => 6,
            Stage::Pricing => 7,
            Stage::Searching => 8,
            Stage::Idle => 9,
        }
    }
}

#[derive(Default)]
pub(super) struct Pulse {
    stage: AtomicU8,
    since_ns: AtomicU64,
    cut: AtomicU64,
    published: AtomicU64,
    decisions: AtomicU64,
    failures: AtomicU64,
    decided_ns: AtomicU64,
    latest: Mutex<Option<Value>>,
}

fn now_ns() -> u64 {
    tape::clock::now().wall_ns
}

impl Pulse {
    pub(super) fn start() -> std::io::Result<Arc<Self>> {
        let pulse = Arc::new(Self::default());
        pulse.since_ns.store(now_ns(), Ordering::Relaxed);
        let beat = Arc::clone(&pulse);
        std::thread::Builder::new()
            .name("heartbeat".into())
            .spawn(move || loop {
                std::thread::sleep(EVERY);
                eprintln!("{}", json!({ "heartbeat": beat.report(now_ns()) }));
            })?;
        Ok(pulse)
    }

    pub(super) fn stage(&self, stage: Stage) {
        if self.stage.swap(stage.index(), Ordering::Relaxed) != stage.index() {
            self.since_ns.store(now_ns(), Ordering::Relaxed);
        }
    }

    pub(super) fn progress(&self, cut: u64, published: u64) {
        self.cut.store(cut, Ordering::Relaxed);
        self.published.store(published, Ordering::Relaxed);
    }

    pub(super) fn decided(&self, row: &Value) {
        self.decisions.fetch_add(1, Ordering::Relaxed);
        self.decided_ns.store(now_ns(), Ordering::Relaxed);
        if let Ok(mut latest) = self.latest.lock() {
            *latest = Some(funnel(row));
        }
    }

    pub(super) fn failed(&self) {
        self.failures.fetch_add(1, Ordering::Relaxed);
    }

    fn report(&self, at_ns: u64) -> Value {
        let index = self.stage.load(Ordering::Relaxed);
        let stage = Stage::ALL.into_iter().find(|s| s.index() == index);
        let cut = self.cut.load(Ordering::Relaxed);
        let published = self.published.load(Ordering::Relaxed);
        let decided_ns = self.decided_ns.load(Ordering::Relaxed);
        let since = |from: u64| at_ns.checked_sub(from).filter(|_| from != 0).map(seconds);
        json!({
            "at_utc_ns": at_ns,
            "stage": stage.map(Stage::name),
            "stage_seconds": since(self.since_ns.load(Ordering::Relaxed)),
            "cut": cut,
            "published": published,
            "behind": published.checked_sub(cut),
            "decisions": self.decisions.load(Ordering::Relaxed),
            "failed_decisions": self.failures.load(Ordering::Relaxed),
            "since_decision_seconds": since(decided_ns),
            "latest": match self.latest.lock() {
                Ok(latest) => latest.clone(),
                Err(_) => None,
            },
        })
    }
}

/// Per stage: its total refusals, and each reason with its count.
type Stages<'a> = BTreeMap<&'a str, (u64, Vec<(u64, &'a str)>)>;

/// What the latest decision considered, refused and did, from its report row.
/// Refusals are grouped by their stage: the text before the first colon.
pub(super) fn funnel(row: &Value) -> Value {
    let decision = &row["decision"];
    let count = |value: &Value| value.as_array().map(Vec::len);
    let mut stages: Stages<'_> = BTreeMap::new();
    if let Some(refusals) = decision["refusals"].as_object() {
        for (reason, number) in refusals {
            let Some(number) = number.as_u64() else { continue };
            let stage = match reason.split_once(':') {
                Some((stage, _)) => stage,
                None => reason.as_str(),
            };
            let entry = stages.entry(stage).or_default();
            entry.0 += number;
            entry.1.push((number, reason.as_str()));
        }
    }
    let refused: Map<String, Value> = stages
        .into_iter()
        .map(|(stage, (total, mut reasons))| {
            reasons.sort_unstable_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(b.1)));
            reasons.truncate(REASONS);
            let top: Map<String, Value> = reasons
                .into_iter()
                .map(|(number, reason)| (reason.to_owned(), json!(number)))
                .collect();
            (stage.to_owned(), json!({ "total": total, "top": top }))
        })
        .collect();
    let timing = &row["timing"];
    let recording = match (row["recording_started_ns"].as_u64(), row["recording_finished_ns"].as_u64()) {
        (Some(start), Some(end)) => end.checked_sub(start).map(seconds),
        _ => None,
    };
    json!({
        "cut": decision["cut"],
        "error": row.get("error"),
        "columns_total": decision["columns_total"],
        "columns_projected": decision["columns_projected"],
        "credal_rows": decision["credal_rows"],
        "scopes": decision["scopes"],
        "system_one_claims": decision["system_one"]["claims"],
        "orders": count(&decision["orders"]),
        "authorizations": count(&decision["authorizations"]),
        "prepared": row.get("preparation").filter(|value| !value.is_null()).is_some(),
        "unavailable_columns": row["unavailable_columns"].as_object().map(Map::len),
        "sent": count(&row["sent"]),
        "recorded": row["recorded"].get("Ok").is_some(),
        "search_interrupted": decision["search_interrupted"],
        "seconds": {
            "menus": timing["menus"],
            "credal": timing["credal"],
            "searches": timing["searches"],
            "recording": recording,
        },
        "refused": refused,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_funnel_groups_refusals_by_stage_and_keeps_the_largest_reasons() {
        let row = json!({
            "decision": {
                "cut": 59109, "columns_total": 30118, "columns_projected": 30033, "credal_rows": 2,
                "scopes": 6065, "system_one": {"claims": 164}, "orders": [], "authorizations": [],
                "search_interrupted": false,
                "refusals": {
                    "fill law: cold IOC missing latency or depletion rate": 20741,
                    "fill law: no contact evidence for resting order": 9377,
                    "fill law: measured whole-fill floor is zero": 1,
                    "fill law: a fourth reason": 2,
                    "book: no listing declaration": 47729,
                    "uncategorised": 5,
                },
            },
            "recorded": {"Ok": "recorded:3981459"},
            "recording_started_ns": 1_000_000_000u64, "recording_finished_ns": 3_500_000_000u64,
            "preparation": null, "unavailable_columns": {}, "sent": [],
            "timing": {"menus": 1.55, "credal": 1.42, "searches": 0.39},
        });
        let funnel = funnel(&row);
        assert_eq!(funnel["columns_total"], 30118);
        assert_eq!(funnel["orders"], 0);
        assert_eq!(funnel["prepared"], false);
        assert_eq!(funnel["recorded"], true);
        assert_eq!(funnel["seconds"]["recording"], 2.5);
        let fill = &funnel["refused"]["fill law"];
        assert_eq!(fill["total"], 20741 + 9377 + 1 + 2);
        let top = fill["top"].as_object().unwrap();
        assert_eq!(top.len(), REASONS);
        assert!(!top.contains_key("fill law: measured whole-fill floor is zero"));
        assert_eq!(funnel["refused"]["book"]["total"], 47729);
        assert_eq!(funnel["refused"]["uncategorised"]["total"], 5);
        // A failed decision still reports, with its error and nothing considered.
        let failed = super::funnel(&json!({"cut": 7, "error": "solver stopped"}));
        assert_eq!(failed["error"], "solver stopped");
        assert!(failed["refused"].as_object().unwrap().is_empty());
    }

    #[test]
    fn a_stuck_stage_reports_how_long_it_has_held() {
        let pulse = Pulse::default();
        pulse.since_ns.store(1, Ordering::Relaxed);
        pulse.stage(Stage::Repairing);
        pulse.progress(100, 4_000);
        let since = pulse.since_ns.load(Ordering::Relaxed);
        pulse.stage(Stage::Repairing);
        assert_eq!(pulse.since_ns.load(Ordering::Relaxed), since);
        let report = pulse.report(since + 30_000_000_000);
        assert_eq!(report["stage"], "repairing a lapped reader");
        assert_eq!(report["stage_seconds"], 30.0);
        assert_eq!(report["behind"], 3_900);
        assert!(report["latest"].is_null() && report["since_decision_seconds"].is_null());
    }
}
