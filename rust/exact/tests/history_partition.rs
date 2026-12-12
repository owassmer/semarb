//! Partition replays the actual PMUS execution population. Slices, validity
//! intervals and corruptions are controlled tests, not issuer attestations.
use exact::certificate::Verdict;
use exact::conservation::partition::{check_history_partition, Entry, Request, Window};
use flate2::read::GzDecoder;
use serde_json::Value;

fn request() -> Request {
    Request {
        scope: 7,
        start: 0,
        end: 12,
        as_of: 11,
        attested: 54_953,
        through: 55_087,
    }
}
fn window(entries: &[Entry], start: u64, end: u64) -> Window {
    Window {
        scope: 7,
        start,
        end,
        issued: 10,
        stable_through: 11,
        observed: 54_953,
        version: 2,
        active_version: 2,
        first: entries.partition_point(|e| e.effective < start),
        entries: entries
            .iter()
            .filter(|e| e.effective >= start && e.effective < end)
            .map(|e| Entry {
                effective: e.effective,
                occurrence: e.occurrence,
                revision: e.revision,
            })
            .collect(),
    }
}
fn established(r: &Request, rows: &[Entry], index: &[usize], windows: &[Window]) -> bool {
    matches!(check_history_partition(r,rows,index,windows), Verdict::Established{checked} if checked==r.attested)
}

#[test]
fn complete_overlaps_and_omissions_across_retained_executions() {
    let raw = include_bytes!("../../../tests/fixtures/exchange_truth/pmus_activities.json.gz");
    let activities: Vec<Value> = serde_json::from_reader(GzDecoder::new(raw.as_slice())).unwrap();
    let mut executions = Vec::new();
    for activity in &activities {
        if activity["type"] != "ACTIVITY_TYPE_TRADE" {
            continue;
        }
        let t = &activity["trade"];
        let exec = &t[if t["isAggressor"].as_bool().unwrap() {
            "aggressorExecution"
        } else {
            "passiveExecution"
        }];
        let stamp = exec["transactTime"].as_str().unwrap();
        let (whole, frac) = stamp.split_once('.').unwrap();
        let digits = frac.split_once('Z').unwrap().0;
        let key = (whole, format!("{digits:0<9}"));
        executions.push((
            exec["id"].as_str().unwrap(),
            key,
            serde_json::to_vec(exec).unwrap(),
        ));
    }
    executions.sort_by_key(|e| e.0);
    assert!(executions.windows(2).all(|pair| pair[0].0 != pair[1].0));
    let mut dates = executions.iter().map(|e| &e.1).collect::<Vec<_>>();
    dates.sort();
    dates.dedup();
    assert_eq!((executions.len(), dates.len()), (1258, 1214));
    let mut revisions = executions.iter().map(|e| &e.2).collect::<Vec<_>>();
    revisions.sort();
    revisions.dedup();
    let mut ledger = executions
        .iter()
        .enumerate()
        .map(|(occurrence, (_, date, payload))| Entry {
            occurrence,
            effective: 2 * u64::try_from(dates.binary_search(&date).unwrap()).unwrap() + 1,
            revision: u64::try_from(revisions.binary_search(&payload).unwrap()).unwrap(),
        })
        .collect::<Vec<_>>();
    ledger.sort_by_key(|e| (e.effective, e.occurrence));
    let mut index = vec![0; ledger.len()];
    for (i, e) in ledger.iter().enumerate() {
        index[e.occurrence] = i;
    }
    let r = Request {
        end: 2428,
        ..request()
    };
    for split in 0..=r.end {
        let left = window(&ledger, 0, (split + 1).min(r.end));
        let right = window(&ledger, split.min(r.end - 1), r.end);
        let mut w = [left, right];
        assert!(established(&r, &ledger, &index, &w));
        if !w[1].entries.is_empty() {
            w[1].entries[0].revision += 1;
            assert!(!established(&r, &ledger, &index, &w));
            w[1].entries.remove(0);
            w[1].first += 1;
            assert!(!established(&r, &ledger, &index, &w));
        }
    }
    let words = [window(&ledger, 0, r.end)];
    ledger[1].occurrence = ledger[0].occurrence;
    assert!(!established(&r, &ledger, &index, &words));
}

#[test]
fn explicit_empty_requires_coverage_and_validity_not_consecutive_receipts() {
    let r = request();
    let ok = |windows: &[Window]| established(&r, &[], &[], windows);
    assert!(ok(&[window(&[], 0, 8), window(&[], 8, 12)]));
    assert!(!ok(&[]));
    assert!(!ok(&[window(&[], 1, 12)]));
    assert!(!ok(&[window(&[], 0, 7), window(&[], 8, 12)]));
    assert!(!ok(&[window(&[], 0, 11)]));
    for w in [
        Window {
            scope: 8,
            ..window(&[], 0, 12)
        },
        Window {
            observed: r.through,
            ..window(&[], 0, 12)
        },
        Window {
            issued: 12,
            ..window(&[], 0, 12)
        },
        Window {
            stable_through: 10,
            ..window(&[], 0, 12)
        },
        Window {
            active_version: 3,
            ..window(&[], 0, 12)
        },
        Window {
            first: usize::MAX,
            ..window(&[], 0, 12)
        },
    ] {
        assert!(!ok(&[window(&[], 0, 12), w]));
    }
    let later = Request {
        as_of: 12,
        attested: 55_170,
        through: 55_179,
        ..request()
    };
    assert!(!established(&later, &[], &[], &[window(&[], 0, 12)]));
    assert!(!established(
        &Request {
            through: r.attested,
            ..request()
        },
        &[],
        &[],
        &[window(&[], 0, 12)]
    ));
}

#[test]
fn backdated_change_must_be_consistent_even_after_full_cover() {
    let r = request();
    let mut rows = [
        Entry {
            occurrence: 0,
            effective: 1,
            revision: 1,
        },
        Entry {
            occurrence: 1,
            effective: 8,
            revision: 1,
        },
    ];
    let stale = window(&rows, 0, 12);
    rows[1].revision = 2;
    let new = window(&rows, 5, 12);
    assert!(!established(&r, &rows, &[0, 1], &[stale, new]));
    let mut active = [window(&rows, 0, 12), window(&rows, 5, 12)];
    assert!(established(&r, &rows, &[0, 1], &active));
    active[1].entries.clear();
    assert!(!established(&r, &rows, &[0, 1], &active));
    rows[1].occurrence = 0;
    assert!(!established(&r, &rows, &[0, 1], &[window(&rows, 0, 12)]));
}
