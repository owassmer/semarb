//! Fair exploration over broker declarations, not a ranking by expected return.
//! Keep siblings adjacent in the rotation. The event ID is an acquisition
//! hint, not a hypothesis that the published questions have identical payoffs.
use exact::schema::{Param, ParamValue};
use serde_json::{json, Value};
use std::{collections::BTreeMap, fs, path::Path};
use view::{scoped_key, View};

fn term<'a>(params: &'a [Param], name: &[u8]) -> Result<&'a ParamValue, String> {
    let mut matching = params
        .iter()
        .filter(|p| p.quantity.id().registry() == b"term" && p.quantity.id().code() == name);
    let value = matching
        .next()
        .ok_or_else(|| format!("missing {}", String::from_utf8_lossy(name)))?;
    if matching.next().is_some() {
        return Err("conflicting public parameter".into());
    }
    Ok(&value.value)
}
fn label<'a>(params: &'a [Param], name: &[u8]) -> Result<&'a str, String> {
    let ParamValue::Quantity { quantity } = term(params, name)? else {
        return Err("invalid broker label".into());
    };
    std::str::from_utf8(quantity.id().code()).map_err(|e| e.to_string())
}
fn rotate<T: Clone>(rows: &[T], limit: usize, epoch: usize) -> Vec<T> {
    let n = rows.len();
    if n <= limit {
        return rows.to_vec();
    }
    let wide = |x: usize| u128::try_from(x).expect("addressable count");
    let start = (wide(epoch) * wide(limit)) % wide(n);
    rows.iter()
        .cycle()
        .skip(usize::try_from(start).expect("within rows"))
        .take(limit)
        .cloned()
        .collect()
}
pub(super) fn publish(view: &View, args: &[String]) -> Result<(), String> {
    let [top, depth, epoch, output] = args else {
        return Err("expected TOP DEPTH EPOCH OUTPUT".into());
    };
    let number = |s: &String| s.parse::<usize>().map_err(|e| e.to_string());
    let (top, depth, epoch) = (number(top)?, number(depth)?, number(epoch)?);
    let at = view.current_utc().ok_or("no public clock")?;
    let catalog = view.public_agreements().collect::<BTreeMap<_, _>>();
    let mut requests = BTreeMap::new();
    let mut excluded = 0usize;
    for (id, params) in &catalog {
        if id.0 != b"ibkr conid" {
            continue;
        }
        let ParamValue::Agreement { agreement } = term(params, b"event")? else {
            return Err("missing event".into());
        };
        let group = scoped_key(agreement.id());
        let parent = catalog.get(&group).ok_or("missing broker calendar")?;
        let exchange = label(parent, b"exchange")?;
        let ParamValue::Instant { value } = term(parent, b"close time")? else {
            return Err("invalid close".into());
        };
        if !matches!(
            term(params, b"publication ready")?,
            ParamValue::Flag { value: true }
        ) || !matches!(
            term(params, b"publication restricted")?,
            ParamValue::Flag { value: false }
        ) || value.ticks_ns().compare(at.ticks_ns()) != exact::num::Cmp::Greater
        {
            excluded += 1;
            continue;
        }
        let conid = std::str::from_utf8(&id.1)
            .map_err(|e| e.to_string())?
            .parse::<i32>()
            .map_err(|e| e.to_string())?;
        if conid <= 0 || conid.to_string().as_bytes() != id.1 {
            return Err("invalid conid".into());
        }
        let side = label(params, b"side")?;
        let canonical = match (exchange, side) {
            ("FORECASTX", "YES") => true,
            ("FORECASTX", "NO") => false,
            _ => return Err("unbound broker depth convention".into()),
        };
        requests.insert(
            (group, conid),
            (canonical, json!({"conid":conid,"exchange":exchange})),
        );
    }
    let all: Vec<Value> = requests.values().map(|(_, v)| v.clone()).collect();
    let canonical: Vec<Value> = requests
        .values()
        .filter(|(yes, _)| *yes)
        .map(|(_, v)| v.clone())
        .collect();
    let quotes = rotate(&all, top, epoch);
    let books = rotate(&canonical, depth, epoch);
    if quotes.is_empty() && books.is_empty() {
        return Err("no eligible demand; not replacing roster".into());
    }
    println!(
        "{}",
        json!({"eligible_top":all.len(),"eligible_depth":canonical.len(),"excluded":excluded,"top":quotes.len(),"depth":books.len(),"epoch":epoch})
    );
    let path = Path::new(output);
    let tmp = path.with_extension(format!("{}.tmp", std::process::id()));
    let file = fs::File::create_new(&tmp).map_err(|e| e.to_string())?;
    serde_json::to_writer(&file, &json!({"top":quotes,"depth":books}))
        .map_err(|e| e.to_string())?;
    file.sync_all().map_err(|e| e.to_string())?;
    fs::rename(tmp, path).map_err(|e| e.to_string())
}

#[cfg(test)]
mod tests {
    use super::rotate;
    #[test]
    fn covers_nondivisible_budgets() {
        for n in 1usize..30 {
            let rows: Vec<_> = (0..n).collect();
            for cap in 1..=n + 1 {
                let mut visited = std::collections::BTreeSet::new();
                for e in 0..n.div_ceil(cap) {
                    let batch = rotate(&rows, cap, e);
                    assert_eq!(batch.len(), n.min(cap));
                    visited.extend(batch);
                }
                assert_eq!(visited.len(), n);
            }
        }
    }
}
