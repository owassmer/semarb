//! Learn a date-bearing link between two cited measurement descriptions.
//! Separate the issuer's literal type from the numeric branch: T is never 0.
use super::{Basis, Input};
use crate::formula::Bindings;
use crate::{
    calendar::Calendar,
    formula::{Awards, Graph, ValueExpr as E},
    rules::order,
};
use exact::num::Q;
use serde_json::Value;
use std::sync::OnceLock;
use view::release::{Observation, Series};
struct Slots {
    between: String,
    last: String,
    station_first: bool,
    area_separator: Option<String>,
}
struct Link {
    slots: Option<Slots>,
    mandate: Option<String>,
    prefix: String,
    tail: String,
    suffix: String,
    unit: String,
    series: Series,
}
fn fit() -> Vec<Link> {
    include_str!("../../training/observations.jsonl")
        .lines()
        .map(|line| {
            let row: Value = serde_json::from_str(line).expect("alignment");
            let field = |k: &str| row[k].as_str().expect("field");
            let parsed = order::parse(field("text")).expect("declaration");
            let (a, b) = parsed.subject.split_once(field("date")).expect("date");
            let (prefix, slots) = if let Some(city) = row["city"].as_str() {
                let station = field("subject");
                let (first, after) = a.split_once(city).expect("city");
                if let Some((prefix, between)) = first.split_once(station) {
                    (
                        prefix,
                        Some(Slots {
                            between: between.into(),
                            last: after.into(),
                            station_first: true,
                            area_separator: None,
                        }),
                    )
                } else {
                    let (between, last) = after.split_once(station).expect("station");
                    let (area_separator, last) = match row["area"].as_str() {
                        Some(name) => {
                            let (separator, tail) = last.split_once(name).expect("area");
                            (Some(separator.to_owned()), tail)
                        }
                        None => (None, last),
                    };
                    (
                        first,
                        Some(Slots {
                            between: between.into(),
                            last: last.into(),
                            station_first: false,
                            area_separator,
                        }),
                    )
                }
            } else {
                (a, None)
            };
            Link {
                slots,
                mandate: row["mandate"].as_str().map(str::to_owned),
                prefix: prefix.into(),
                tail: b.into(),
                suffix: parsed.suffix.into(),
                unit: parsed.unit.into(),
                series: Series {
                    party: field("party").into(),
                    quantity: field("quantity").into(),
                    subject: field("subject").into(),
                    period: String::new(),
                    unit: field("unit").into(),
                },
            }
        })
        .collect()
}
pub(super) fn identify(
    r: &order::Reading<'_>,
    secondary: Option<&crate::corpus::Document>,
    evidence: &mut Vec<crate::source_text::PassageText>,
) -> Result<Option<Series>, String> {
    static MODEL: OnceLock<Vec<Link>> = OnceLock::new();
    static CAL: OnceLock<Calendar> = OnceLock::new();
    let mut keys = std::collections::BTreeSet::new();
    for l in MODEL.get_or_init(fit) {
        if l.unit != r.unit || l.suffix != r.suffix {
            continue;
        }
        let Some(body) = order::slot(r.subject, &l.prefix, &l.tail) else {
            continue;
        };
        let mut series = l.series.clone();
        let day = if let Some(slots) = &l.slots {
            let Some((location, date)) = body.rsplit_once(&slots.last) else {
                continue;
            };
            let location = if let Some(sep) = &slots.area_separator {
                let Some((head, area)) = location.rsplit_once(sep) else {
                    continue;
                };
                if area.is_empty() {
                    continue;
                }
                head
            } else {
                location
            };
            // Station identifiers can follow a parenthetical airport name.
            let pair = if slots.station_first {
                location.split_once(&slots.between)
            } else {
                location.rsplit_once(&slots.between)
            };
            let Some((first, second)) = pair else {
                continue;
            };
            if first.is_empty() || second.is_empty() {
                continue;
            }
            series.subject = if slots.station_first { first } else { second }.into();
            if let Some(mandate) = &l.mandate {
                let Some(doc) = secondary else { continue };
                let text = std::str::from_utf8(doc.bytes()).map_err(|e| e.to_string())?;
                let Some((pre, _)) = text.split_once(mandate) else {
                    continue;
                };
                evidence.push(crate::source_text::PassageText::Verbatim(
                    doc.passage(pre.len()..pre.len() + mandate.len())
                        .map_err(|e| e.to_string())?,
                ));
            }
            date
        } else {
            body
        };
        let fields: Vec<_> = day.split_whitespace().collect();
        let [m, d, y] = fields.as_slice() else {
            return Err("unbound observation date".into());
        };
        let calendar = CAL.get_or_init(Calendar::english);
        let month = *calendar.months.get(*m).ok_or("unbound month")?;
        let n = order::slot(d, "", ",")
            .ok_or("day separator")?
            .parse()
            .map_err(|_| "invalid day")?;
        let year = y.parse().map_err(|_| "invalid year")?;
        crate::combination::authority::Day::new(year, month, n)?;
        let full = calendar
            .months
            .iter()
            .filter(|(_, j)| **j == month)
            .map(|(name, _)| name)
            .max_by_key(|s| s.len())
            .ok_or("no month")?;
        series.period = if l.slots.is_some() {
            format!("{year:04}-{month:02}-{n:02}")
        } else {
            format!("{} {n} {year}", full.to_uppercase())
        };
        keys.insert(series);
    }
    if keys.len() > 1 {
        return Err("competing publication identities".into());
    }
    Ok(keys.pop_first())
}
impl Basis {
    /// Bind a release by all its typed fields. A known code has its own
    /// branch. Missing values, new symbols and unattached conditions fail.
    pub fn report(&self, o: &Observation) -> Result<Bindings, String> {
        if !o.series_keys().any(|key| self.series.as_ref() == Some(key)) {
            return Err("foreign measurement".into());
        }
        if o.status.is_some() && o.official != Some(true) {
            return Err("no official report on this occurrence".into());
        }
        let numeric = o
            .numeric
            .as_ref()
            .or_else(|| self.conversions.get(&o.literal));
        let mut out = Bindings::new();
        let mut matched = false;
        for (k, role) in &self.inputs {
            let bit = |b| if b { Q::one() } else { Q::zero() };
            let v = match role {
                Input::Measurement if Some(k) == self.reported.as_ref() => {
                    let Some(q) = numeric else { continue };
                    q.clone()
                }
                Input::Coded => bit(numeric.is_none()),
                Input::Qualifier { name } => {
                    let yes = *name == o.literal;
                    matched |= yes;
                    bit(yes)
                }
                Input::Measurement
                | Input::Proposition
                | Input::Boundary { .. }
                | Input::Participant { .. }
                | Input::Structured
                | Input::UnitAmount => continue,
            };
            out.insert(k.clone(), v);
        }
        if numeric.is_none() && !matched {
            return Err(format!("unbound reporting code {:?}", o.literal));
        }
        Ok(out)
    }
    pub(super) fn tagged(&self, graph: &Graph, world: &Bindings) -> Result<Awards, String> {
        self.specialize_report(graph, world)?.evaluate(world)
    }
    pub(super) fn specialize_report(
        &self,
        graph: &Graph,
        world: &Bindings,
    ) -> Result<Graph, String> {
        let [flow] = graph.flows.as_slice() else {
            return Err("expected a single tagged implication".into());
        };
        let [r] = graph.requirements.as_slice() else {
            return Err("unpaired tag".into());
        };
        let E::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } = &flow.when
        else {
            return Err("missing reporting guard".into());
        };
        let E::Input { name } = a.as_ref() else {
            return Err("missing code operand".into());
        };
        if !matches!(self.inputs.get(name), Some(Input::Coded))
            || !matches!(b.as_ref(),E::Const{value} if value.is_zero())
            || flow.when != r.when
        {
            return Err("different reporting conditions".into());
        }
        let v = world.get(name).ok_or("report type missing")?;
        if !v.is_zero() && *v != Q::one() {
            return Err("invalid reporting guard".into());
        }
        for (k, role) in &self.inputs {
            if matches!(role, Input::Qualifier { .. })
                && world.get(k).is_some_and(|x| !x.is_zero() && x != &Q::one())
            {
                return Err("non-boolean code".into());
            }
        }
        // Specialize just the proven outer switch. No numeric surrogate is
        // introduced for a symbolic report, even in an inactive expression.
        let guard = if v.is_zero() { when_le } else { otherwise };
        let mut specialized = graph.clone();
        specialized.flows[0].when = (**guard).clone();
        specialized.requirements[0].when = (**guard).clone();
        Ok(specialized)
    }
}
