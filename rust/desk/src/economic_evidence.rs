//! Private diagnostics for the selected physical prefix. These are differences
//! between verified bounds, not new probabilities or a source of authority.
use exact::num::{Part, Q};
use intake::forecast::number;
use proposer::q_to_ratio_string as ratio;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
#[path = "economic_partition.rs"]
mod partition;

impl super::support::Identified {
    /// Join the solved grade and event rows to their exact endpoint states.
    /// Hold credits are upper envelopes; basket credits are lower envelopes.
    /// Never publish this projection in an activation or logging stream.
    pub(super) fn diagnostic(&self) -> Value {
        let mut receipt = self.receipt();
        let q = self.envelope.query();
        let model = q.model;
        let paths = model
            .actions
            .iter()
            .enumerate()
            .map(|(a, action)| {
                let start = &model.states[action.from_state];
                action
                    .outcomes
                    .iter()
                    .enumerate()
                    .map(|(i, path)| {
                        let end = &model.states[path.next_state];
                        let delta = start
                            .pools
                            .iter()
                            .zip(&end.pools)
                            .map(|(x, y)| {
                                json!([x.pool_id, ratio(&y.opening_cash.sub(&x.opening_cash))])
                            })
                            .collect::<Vec<_>>();
                        let released = if a == q.hold {
                            None
                        } else {
                            self.envelope.released_quantities(i)
                                .map(|v| v.iter().map(ratio).collect::<Vec<_>>())
                        };
                        json!({"state":path.next_state,"grade":q.support.grades[a][i],
                            "seconds":ratio(&path.elapsed),"complete":q.event[a][i],
                            "released_quantities":released,"cash_change":delta})
                    })
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        receipt["cash_paths"] = json!({"hold":q.hold,"paths":paths,
            "scope":"spendable cash bounds by pool at the comparison horizon; hold upper, action lower, not actual postings or arrival times"});
        receipt
    }
}

fn rational(v: &Value) -> Result<Q, String> {
    number(v.as_str().ok_or("missing exact comparison coordinate")?)
}

/// Bind each priced point back to the immutable menu, not its rank after
/// retirement. Distinct funding assignments can share an order vector.
fn tickets(menu: &[Value], item: &Value) -> Result<(), String> {
    let Some(ids) = item["legs"].as_array() else {
        if item.get("program").is_some() {
            return Err("unattributed native allocation".into());
        }
        return Ok(()); // A whole-batch refusal is not a priced point.
    };
    let Some(qty) = item["quantities"].as_array() else {
        if item.get("program").is_some() {
            return Err("missing native allocation quantities".into());
        }
        return Ok(());
    };
    let instructions = item["frontier"]["orders"]["instructions"].as_array();
    if ids.is_empty()
        || qty.len() != ids.len()
        || instructions.is_some_and(|v| v.len() != ids.len())
    {
        return Err("native allocation dimension".into());
    }
    let mut books = BTreeSet::new();
    let mut previous = None;
    for (j, (index, amount)) in ids.iter().zip(qty).enumerate() {
        let i = usize::try_from(index.as_u64().ok_or("missing ticket ordinal")?)
            .map_err(|_| "ticket ordinal overflow")?;
        let ticket = menu.get(i).ok_or("foreign ticket")?;
        let book = ticket["book_group"]
            .as_u64()
            .ok_or("missing canonical book")?;
        if previous.is_some_and(|last| last >= i)
            || !books.insert(book)
            || ticket["index"] != *index
        {
            return Err("noncanonical quantity vector".into());
        }
        previous = Some(i);
        let order = &ticket["order"];
        let lot = rational(&ticket["lot"])?;
        let first = rational(&ticket["first_lot"])?;
        let count = rational(&ticket["lots"])?;
        let size = rational(amount)?;
        let lots = proposer::qmath::q_div(&size, &lot).map_err(|e| e.to_string())?;
        if !lot.is_positive()
            || !first.is_positive()
            || lots.sub(&first).is_negative()
            || !matches!(first.floored().part, Part::Whole)
            || !matches!(lots.floored().part, Part::Whole)
            || !matches!(count.floored().part, Part::Whole)
            || lots.sub(&count).is_positive()
            || lot.mul(&count) != rational(&order["quantity"])?
        {
            return Err("quantity outside registered grid".into());
        }
        if let Some(rows) = instructions {
            let w = &rows[j];
            if ticket.get("refused").is_some()
                || w["listing"] != ticket["listing"]
                || w["quantity"] != *amount
                || ["origin", "buy", "limit", "book_seq"]
                    .iter()
                    .any(|&k| w[k] != order[k])
            {
                return Err("priced order differs from registered quantity vector".into());
            }
        }
    }
    Ok(())
}

fn gap(item: &Value) -> Result<Value, String> {
    let f = &item["frontier"];
    if f.is_null() {
        return Ok(json!({"status":"not_priced"}));
    }
    let t = &item["transport"];
    let h = &item["horizon"];
    let mut result = json!({});
    let possible = f["possible"]
        .as_bool()
        .ok_or("missing paired capacity test")?;
    let capacity = rational(&f["maximum_compatible_mass"])?;
    let mut transfer_blocked = false;
    if !f["required_mass_strictly_above"].is_null() {
        let required = rational(&f["required_mass_strictly_above"])?;
        result["capacity_minus_boundary"] = json!(ratio(&capacity.sub(&required)));
        if let Some(paid) = t.get("paid") {
            result["paid_drift_strictly_below"] = json!(ratio(&rational(&paid["historical_average_lower"])?.sub(&required)));
            result["paid_slack"] = json!(ratio(&rational(&paid["completion_lower"])?.sub(&required)));
        }
        if !f["required_public_floor_strictly_above"].is_null() {
            // The producer has charged the joint violation allowance once.
            // Even perfect observed persistence cannot contribute more than 1.
            let public = rational(&f["required_public_floor_strictly_above"])?;
            transfer_blocked = !Q::one().sub(&public).is_positive();
            result["transfer_allowance"] = json!(ratio(&public.sub(&required)));
            result["perfect_public_slack"] = json!(ratio(&Q::one().sub(&public)));
            if !t.is_null() {
                let observed = rational(&t["historical_average_lower"])?;
                result["public_slack"] = json!(ratio(&observed.sub(&public)));
                result["violation_budget_strictly_below"] = json!(ratio(&observed.sub(&required)));
            }
        }
    }
    let above_capacity = !t.is_null()
        && rational(&t["completion_lower"])?
            .sub(&capacity)
            .is_positive();
    let passed = !h.is_null()
        && rational(&h["positive_lower"])?.is_positive()
        && rational(&h["relative_lower"])?.is_positive();
    let status = if above_capacity {
        "incompatible_completion_floor"
    } else if !possible {
        "no_strict_improvement_at_capacity"
    } else if !passed && transfer_blocked && t.get("paid").is_none() {
        "public_evidence_alone_insufficient"
    } else if t.is_null() {
        "missing_transfer_evidence"
    } else if t.get("witness").is_some() && t["pinned"] == false {
        "unregistered_transfer"
    } else if h.is_null() {
        "forward_comparison_refused"
    } else if !passed {
        "insufficient_completion_floor"
    } else if item.get("refused").is_some() {
        "positive_comparison_not_activated"
    } else {
        "positive_comparison"
    };
    result["status"] = json!(status);
    Ok(result)
}

pub(super) fn explain(row: &mut Value) -> Result<(), String> {
    let mut items = row["alternatives"].take();
    let mut counts = BTreeMap::new();
    for item in items.as_array_mut().ok_or("missing comparison rows")? {
        if let Some(menu) = row["family"]["orders"].as_array() {
            tickets(menu, item)?;
        }
        let diagnosis = gap(item)?;
        let status = diagnosis["status"].as_str().ok_or("missing diagnosis")?;
        *counts.entry(status.to_owned()).or_insert(0usize) += 1;
        item["diagnosis"] = diagnosis;
    }
    row["alternatives"] = items;
    partition::check(row)?;
    row["evidence_gaps"] = json!({"counts":counts,"scope":"comparison rows, not distinct portfolios; strict excess over zero and holding at the stated horizon. Nonpositive lower bounds do not rule out profit."});
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn strict_floor_missing_evidence_and_contradictory_mass_are_distinct() {
        let mut row = json!({"frontier":{"possible":true,"maximum_compatible_mass":"3/4","required_mass_strictly_above":"1/2","required_public_floor_strictly_above":"11/2"}});
        let blocked = gap(&row).unwrap();
        assert_eq!(blocked["status"], "public_evidence_alone_insufficient");
        assert_eq!(blocked["perfect_public_slack"], "-9/2");
        let mut direct = row.clone();
        direct["transport"] = json!({"historical_average_lower":"1/2","completion_lower":"3/5",
            "paid":{"historical_average_lower":"7/10","completion_lower":"3/5"}});
        direct["horizon"] = json!({"positive_lower":"1/10","relative_lower":"1/10"});
        let diagnostic = gap(&direct).unwrap();
        assert_eq!(diagnostic["paid_drift_strictly_below"], "1/5");
        assert_eq!(diagnostic["paid_slack"], "1/10");
        assert_eq!(diagnostic["status"], "positive_comparison");
        direct["transport"].as_object_mut().unwrap().remove("paid");
        assert_eq!(gap(&direct).unwrap()["status"], "positive_comparison");
        direct["refused"] = json!("expired quote");
        assert_eq!(gap(&direct).unwrap()["status"], "positive_comparison_not_activated");
        row["frontier"]["required_public_floor_strictly_above"] = json!("1");
        assert_eq!(
            gap(&row).unwrap()["status"],
            "public_evidence_alone_insufficient"
        );
        row["frontier"]["required_public_floor_strictly_above"] = json!("3/5");
        assert_eq!(gap(&row).unwrap()["status"], "missing_transfer_evidence");
        row["transport"] = json!({"completion_lower":"1/2","historical_average_lower":"3/5"});
        row["horizon"] = json!({"positive_lower":"1/2000","relative_lower":"0"});
        let tie = gap(&row).unwrap();
        assert_eq!(tie["public_slack"], "0");
        assert_eq!(tie["status"], "insufficient_completion_floor");
        row["transport"]["completion_lower"] = json!("4/5");
        assert_eq!(
            gap(&row).unwrap()["status"],
            "incompatible_completion_floor"
        );
    }

    #[test]
    fn priced_size_cannot_change_limit_lot_book_or_column() {
        let leg = json!({"origin":"x","listing":[1],"buy":true,"book_seq":2,"quantity":"3/100","limit":"1/2"});
        let mut ticket =
            json!({"index":0,"lot":"1/100","first_lot":"1","lots":"3","order":leg,"listing":[1],"book_group":0});
        let mut row = json!({"program":1,"legs":[0],"quantities":["1/100"],"frontier":{"orders":{"instructions":[leg]}}});
        row["frontier"]["orders"]["instructions"][0]["quantity"] = json!("1/100");
        let check = |t: &Value, r: &Value| tickets(std::slice::from_ref(t), r);
        check(&ticket, &row).unwrap();
        let mut clipped = ticket.clone();
        clipped["first_lot"] = json!("2");
        assert!(check(&clipped, &row).is_err());
        for raw in ["0", "-1/100", "1/200", "4/100"] {
            let mut wrong = row.clone();
            wrong["quantities"][0] = json!(raw);
            wrong["frontier"]["orders"]["instructions"][0]["quantity"] = json!(raw);
            assert!(check(&ticket, &wrong).is_err());
        }
        for key in ["buy", "limit", "book_seq", "origin", "listing", "quantity"] {
            let mut wrong = row.clone();
            wrong["frontier"]["orders"]["instructions"][0][key] = Value::Null;
            assert!(check(&ticket, &wrong).is_err());
        }
        let mut other = ticket.clone();
        other["index"] = json!(1);
        assert!(tickets(
            &[ticket.clone(), other],
            &json!({"legs":[0,1],"quantities":["1/100","1/100"]})
        )
        .is_err());
        ticket["refused"] = json!("book replaced");
        assert!(check(&ticket, &row).is_err());
    }
}
