//! The parent roster and each child cursor are different populations.
//! Apply the same wire grammar at acquisition and reconstruction. No
//! wallet id is ever assembled from a currency, balance or historical list.
use serde_json::Value;
use std::collections::BTreeMap;

pub type Roster = BTreeMap<String, String>;

pub fn add_page(roster: &mut Roster, page: &Value) -> Result<(), &'static str> {
    for item in page["accounts"].as_array().ok_or("missing wallet roster")? {
        let id = item["uuid"]
            .as_str()
            .filter(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-'))
            .ok_or("invalid wallet id")?;
        let unit = item["currency"]
            .as_str()
            .filter(|s| !s.is_empty())
            .ok_or("missing wallet unit")?;
        if roster.insert(id.to_owned(), unit.to_owned()).is_some() {
            return Err("duplicate wallet in roster");
        }
    }
    Ok(())
}

pub fn target(template: &str, id: &str) -> Result<String, &'static str> {
    let (head, tail) = template
        .split_once("{uuid}")
        .ok_or("missing wallet placeholder")?;
    if tail.split_once("{uuid}").is_some()
        || id.is_empty()
        || !id.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
    {
        return Err("invalid wallet substitution");
    }
    Ok(format!("{head}{id}{tail}"))
}

pub fn next(
    body: &Value,
    path: &[String],
    cursor: Option<&str>,
    limit: u32,
    unit: &str,
) -> Result<Option<String>, &'static str> {
    let rows = body["data"].as_array().ok_or("missing transaction rows")?;
    if rows
        .iter()
        .any(|r| r["amount"]["currency"].as_str() != Some(unit))
    {
        return Err("foreign wallet currency");
    }
    let pagination = body.get("pagination").ok_or("missing wallet pagination")?;
    if pagination["limit"].as_u64() != Some(u64::from(limit))
        || rows.len() > usize::try_from(limit).map_err(|_| "wallet page length overflow")?
    {
        return Err("wallet range mismatch");
    }
    let echoed = match pagination.get("starting_after") {
        Some(Value::String(v)) if !v.is_empty() => Some(v.as_str()),
        Some(Value::Null) => None,
        _ => return Err("invalid wallet cursor echo"),
    };
    if echoed != cursor {
        return Err("foreign wallet page");
    }
    let end = path
        .iter()
        .try_fold(body, |v, k| v.get(k))
        .ok_or("missing wallet continuation")?;
    if end.is_null() && pagination.get("next_uri").is_some_and(Value::is_null) {
        return Ok(None);
    }
    end.as_str()
        .filter(|s| !s.is_empty())
        .map(|s| Some(s.to_owned()))
        .ok_or("invalid wallet continuation")
}
