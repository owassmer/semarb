use exact::instant::Offset;
use exact::num::{Mag, Q};
use exact::schema::{Param, ParamValue};
use reading::joint::{Joint, Row};
use reading::measurement::calendar::Calendar;
use reading::program::{numeral, Binding, Kind, Program};
use reading::safetensors::hex;
use reading::source_text::SourceText;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

pub fn calendar() -> Calendar {
    let mut calendar = Calendar::english();
    for (zone, hours) in [("EST", 5), ("EDT", 4)] {
        calendar.offsets.insert(
            zone.to_owned(),
            vec![Offset::Behind {
                hours: Mag::from_u64(hours),
                minutes: Mag::zero(),
            }],
        );
    }
    calendar
}

/// Conditional experiment. Neither a scalar nor a time by itself identifies a world
/// coordinate. Keep a lone-scalar probe separate from the time-addressed observations.
fn exercise(
    program: &Program,
    text: &SourceText<'_>,
    params: &[Param],
    value: &Q,
    calendar: &Calendar,
    trace: &mut Value,
) -> Result<BTreeSet<Vec<String>>, String> {
    let mut joint = Joint::default();
    let mut alternatives = BTreeSet::new();
    let input = program.inputs();
    let measured: Vec<_> = input
        .iter()
        .filter(|i| matches!(i.kind, Kind::Measurement))
        .collect();
    if program.proposition().is_some()
        || measured.is_empty()
        || input.iter().any(|i| {
            matches!(
                i.kind,
                Kind::Parameter | Kind::Proposition | Kind::Samples { .. } | Kind::Midpoint { .. }
            )
        })
    {
        return Ok(alternatives);
    }
    let param = |key: &[u8]| {
        params
            .iter()
            .find(|p| p.quantity.id().registry() == b"term" && p.quantity.id().code() == key)
            .map(|p| &p.value)
    };
    let instant = |field: &[u8]| match param(field) {
        Some(ParamValue::Instant { value }) => Ok(value),
        _ => Err("missing instant"),
    };
    if measured.len() == 1 {
        let frame = program.frame(measured[0])?;
        if frame.arguments.contains_key("instant") {
            frame.at(text, calendar, &[(instant(b"close time")?, ())])?;
            trace["route"] = json!("dated_statistic");
        } else if matches!(frame.operator, "statistic" | "observation") {
            trace["route"] = json!("unverified_scalar");
        } else {
            return Ok(alternatives);
        }
        joint.bind(measured[0], Binding::Measurement(value.clone()))?;
    } else {
        let frames = measured
            .iter()
            .map(|o| program.frame(o))
            .collect::<Result<Vec<_>, _>>()?;
        if frames.iter().any(|f| !f.arguments.contains_key("instant")) {
            return Ok(alternatives);
        }
        let times = [
            (instant(b"open_time")?, "open"),
            (instant(b"close time")?, "close"),
        ];
        let mut targets = Vec::new();
        for key in ["floor strike", "custom_strike.floor_strike"] {
            if let Some(ParamValue::Scalar { value }) = param(key.as_bytes()) {
                targets.push((key, value.clone()));
            }
        }
        // This is an extra named witness, not a rule that a subtitle overrides a term.
        if let Some(ParamValue::Inline { text, .. }) = param(b"yes_sub_title") {
            let s = std::str::from_utf8(text.bytes()).map_err(|e| e.to_string())?;
            let amounts: Vec<_> = s
                .split_whitespace()
                .filter_map(|x| match x.as_bytes() {
                    [b'$', price @ ..] => numeral(price),
                    number => numeral(number),
                })
                .collect();
            if let [amount] = amounts.as_slice() {
                targets.push(("yes_sub_title", amount.clone()));
            }
        }
        if targets.is_empty() {
            return Ok(alternatives);
        }
        let mut seen = BTreeSet::new();
        for (frame, slot) in frames.iter().zip(measured) {
            let role = *frame.at(text, calendar, &times)?;
            if !seen.insert(role) {
                return Err("non-bijective instant binding".to_owned());
            }
            if role == "open" {
                let key = reading::joint::dependency(&slot.cite, "opening quotation")?;
                let rows = targets
                    .iter()
                    .map(|(field, target)| Row {
                        choices: BTreeMap::from([(key, (*field).to_owned())]),
                        inputs: vec![(slot, Binding::Measurement(target.clone()))],
                    })
                    .collect();
                joint.factor(rows)?;
            } else {
                joint.bind(slot, Binding::Measurement(value.clone()))?;
            }
        }
        if seen.len() != times.len() {
            return Err("incomplete publication binding".to_owned());
        }
        trace["route"] = json!("timestamp_hypothesis");
        trace["target_fields"] = json!(targets.iter().map(|t| t.0).collect::<Vec<_>>());
        trace["target_conflict"] = json!(targets.iter().any(|(_, x)| x != &targets[0].1));
    }
    for (n, operand) in input.iter().enumerate() {
        if let Kind::Boundary {
            lower: true,
            operator,
            ..
        } = &operand.kind
        {
            let key = reading::joint::dependency(&program.nodes()[operator].span, "membership")?;
            joint.membership(key, operand, input.get(n + 1).ok_or("unpaired boundary")?)?;
        }
    }
    let mut fault = None;
    let mut support = Vec::new();
    joint.visit(&[program], |choice,effects| {
        let mut consequences=Vec::new();
        for (node,fires) in &effects[0] {
            if *fires {match text.text_at(&node.span){Ok(quote)=>consequences.push(format!("{}:{quote}",node.kind)),Err(e)=>fault=Some(e.to_string())}}
        }
        consequences.sort();
        if !choice.is_empty(){support.push(json!({"effects":consequences,"assignment":choice.iter().map(|(k,v)|(hex(k),v)).collect::<BTreeMap<_,_>>()}));}
        alternatives.insert(consequences);
    })?;
    if let Some(e) = fault {
        return Err(e);
    }
    if !support.is_empty() {
        trace["support"]
            .as_array_mut()
            .ok_or("support")?
            .extend(support);
    }
    Ok(alternatives)
}

pub fn check(
    programs: &[Program],
    text: &SourceText<'_>,
    params: &[Param],
    fix: &view::PayoutFix,
    calendar: &Calendar,
    trace: &mut Value,
) -> Result<&'static str, String> {
    let Some(stated) = &fix.stated_underlying else {
        return Ok("no_stated_input");
    };
    let Some(value) = &stated.value else {
        return Ok("nonnumeric_statement");
    };
    let mut all = BTreeSet::new();
    trace["support"] = json!([]);
    for program in programs {
        let outcomes = match exercise(program, text, params, value, calendar, trace) {
            Ok(outcomes) => outcomes,
            Err(error) => {
                trace["failure"] = json!(error);
                return Ok("binding_failure");
            }
        };
        if outcomes.is_empty() {
            return Ok("requires_other_observations");
        }
        all.extend(outcomes);
    }
    trace["guard_consequences"] = json!(all);
    trace["stated"] = json!(stated.text);
    trace["result"] = json!(fix.label);
    if all.len() != 1 {
        return Ok("interpretations_differ");
    }
    let Some(consequences) = all.first() else {
        return Err("missing interpretation".to_owned());
    };
    match consequences.as_slice() {
        [] => Ok("guard_false"),
        [one] => {
            let (kind, label) = one.split_once(':').ok_or("missing consequence kind")?;
            if kind != "resolution" {
                return Ok("non_resolution_effect");
            }
            if label.eq_ignore_ascii_case(&fix.label) {
                Ok("fired_label_agrees")
            } else {
                Ok("fired_label_differs")
            }
        }
        [_, _, ..] => Ok("overlapping_consequences"),
    }
}
