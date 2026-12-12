//! Compile observation scopes, conditions and register transfers into dated
//! guarded expressions. Coordinates are simple returns indexed by *both*
//! the observation and the reference. Bounds printed in native units are
//! divided by that same reference's initial fixing, never a basket average.
use super::{
    expression::{constant, le, truth},
    graph::{and, not, or},
    schedule::Provision,
    Bindings, Clock, Flow, FlowKey, Graph, Requirement, Review, Statement, Terms, ValueExpr,
};
use crate::combination::authority::Day;
use exact::{
    amount::{Rounding, ScalarExpr as E},
    num::{PosQ, Q},
};
use std::collections::{BTreeMap, BTreeSet};

type Definitions = BTreeMap<String, ValueExpr>;
pub type AssetId = (Vec<u8>, Vec<u8>);
pub struct Units {
    pub cash: AssetId,
    pub securities: BTreeMap<String, AssetId>,
}
/// Caller supplies the observation calendar, not a set of chosen prices.
/// On an excluded observation the price is not read even if reported.
pub struct Monitoring {
    pub trading_days: BTreeSet<Day>,
    pub excluded: BTreeSet<(Day, String)>,
}
pub fn coordinate(day: Day, reference: &str) -> String {
    format!("{:?}:{}", day.fields(), reference)
}
fn input(name: String) -> ValueExpr {
    E::Input { name }
}
fn plus(a: ValueExpr, b: ValueExpr) -> ValueExpr {
    E::Add {
        a: Box::new(a),
        b: Box::new(b),
    }
}
fn times(a: ValueExpr, b: ValueExpr) -> ValueExpr {
    E::Mul {
        a: Box::new(a),
        b: Box::new(b),
    }
}
fn extremum(xs: impl Iterator<Item = ValueExpr>, least: bool) -> Result<ValueExpr, String> {
    xs.reduce(|x, y| {
        let (a, b) = (Box::new(x), Box::new(y));
        if least {
            E::Least { a, b }
        } else {
            E::Greatest { a, b }
        }
    })
    .ok_or_else(|| "empty determination population".to_owned())
}
fn resolve(p: &Provision, d: &Definitions) -> Result<ValueExpr, String> {
    match p.expression.resolve(d)? {
        Statement::Predicate(e) | Statement::Value(e) => Ok(e),
        Statement::Award { .. } | Statement::Definition(..) => {
            Err("expected scalar or guard".into())
        }
    }
}
fn award(p: &Provision, d: &Definitions) -> Result<(ValueExpr, ValueExpr), String> {
    match p.expression.resolve(d)? {
        Statement::Award { when, amount } => Ok((when, amount)),
        Statement::Definition(..) | Statement::Value(_) | Statement::Predicate(_) => {
            Err("expected payment".into())
        }
    }
}
fn key(r: &Review, role: &str, asset: &AssetId) -> FlowKey {
    FlowKey::scheduled(
        format!("{role}:{:?}", r.observation.fields()),
        asset.clone(),
        Clock::Scheduled(r.observation),
        Clock::Scheduled(r.payment),
    )
}
impl Terms {
    fn level(&self, k: &str, name: &str) -> Result<Option<Q>, String> {
        let Some(row) = self.layout.levels.get(k) else {
            return Ok(None);
        };
        let v = row.get(name).ok_or("no strike for subject")?;
        let i = self
            .layout
            .levels
            .get("initial")
            .and_then(|a| a.get(name))
            .ok_or("no matching initial fixing")?;
        if !i.is_positive() {
            return Err("nonpositive initial fixing".into());
        }
        let Q::Of { sign, size } = i else {
            unreachable!()
        };
        Ok(Some(v.over(*sign, size)))
    }
    fn bind_levels(&self, name: &str, d: &mut Definitions) -> Result<(), String> {
        for (row, k) in [
            ("loss", "strike"),
            ("income", "coupon-level"),
            ("call", "call-level"),
        ] {
            if let Some(x) = self.level(row, name)? {
                let v = constant(x);
                if d.insert(k.into(), v.clone()).is_some_and(|old| old != v) {
                    return Err(format!("conflicting absolute and normalized {row} levels"));
                }
            }
        }
        Ok(())
    }
    /// Bind the same predicate separately to each name before quantifying.
    /// A disappearing fixing is excluded only by its cited disregard clause.
    fn monitor(
        &self,
        p: &Provision,
        calendar: &Monitoring,
        defs: &Definitions,
    ) -> Result<ValueExpr, String> {
        if !self.layout.roles.contains("window") || !self.layout.roles.contains("exclude") {
            return Err("missing window or disruption rule".into());
        }
        let last = self.layout.dates.last().ok_or("no maturity")?.observation;
        let start = self.layout.start.ok_or("no monitoring origin")?;
        if calendar.trading_days.first().is_none_or(|d| *d <= start)
            || calendar.trading_days.last() != Some(&last)
            || self
                .layout
                .dates
                .iter()
                .any(|r| !calendar.trading_days.contains(&r.observation))
            || calendar.excluded.iter().any(|(day, name)| {
                !calendar.trading_days.contains(day) || !self.layout.names.contains(name)
            })
        {
            return Err("inconsistent trading-day scope".into());
        }
        let mut seen = truth(false);
        for day in &calendar.trading_days {
            for name in &self.layout.names {
                if calendar.excluded.contains(&(*day, name.clone())) {
                    continue;
                }
                let mut d = defs.clone();
                self.bind_levels(name, &mut d)?;
                d.insert("return".into(), input(coordinate(*day, name)));
                seen = or(resolve(p, &d)?, seen);
            }
        }
        Ok(seen)
    }
    /// Compile the scheduled, undisrupted observation and payment dates.
    /// Monitoring exclusions affect the running barrier only. Adjusted
    /// schedules and adjusted initial values require their own authority.
    pub fn history(&self, units: &Units, monitoring: Option<&Monitoring>) -> Result<Graph, String> {
        self.check()?;
        let l = &self.layout;
        if l.covered.is_empty() || l.names.is_empty() || l.dates.is_empty() {
            return Err("unclosed schedule or population".into());
        }
        if l.names.len() > 1 && !l.roles.contains("minimum") {
            return Err("unbound aggregate".into());
        }
        let coupon = self.unique("coupon")?.ok_or("missing income clause")?;
        let call = self.unique("call")?;
        let carry = self.unique("carry")?;
        let delivery = self.unique("delivery")?;
        let hit = self.unique("hit")?;
        if l.roles.contains("carry") && carry.is_none()
            || call.is_some() != l.dates.iter().any(|r| r.callable)
        {
            return Err("unconsumed carry or redemption".into());
        }
        let base = self.definitions(&Bindings::new())?;
        let dates = &l.dates;
        let mut live = truth(true);
        let mut arrears = truth(false);
        let mut graph = Graph {
            requirements: vec![],
            flows: vec![],
        };
        for (i, r) in dates.iter().enumerate() {
            let last = i + 1 == dates.len();
            let mut eligible = truth(true);
            let mut called = truth(r.callable);
            let mut income = None;
            let mut redemption = None;
            let mut current = base.clone();
            current.insert("arrears".into(), arrears.clone());
            for name in &l.names {
                let mut d = current.clone();
                self.bind_levels(name, &mut d)?;
                for (k, q) in &r.parameters {
                    if d.insert(k.clone(), constant(q.clone()))
                        .is_some_and(|v| v != constant(q.clone()))
                    {
                        return Err(format!("competing dated definition of {k}"));
                    }
                }
                d.insert("return".into(), input(coordinate(r.observation, name)));
                let (guard, q) = award(&coupon, &d)?;
                if income.replace(q.clone()).is_some_and(|v| v != q) {
                    return Err("competing income amounts".into());
                }
                eligible = and(guard, eligible);
                if let Some(p) = call.as_ref().filter(|_| r.callable) {
                    let (guard, q) = award(p, &d)?;
                    if redemption.replace(q.clone()).is_some_and(|v| v != q) {
                        return Err("competing redemption amounts".into());
                    }
                    called = and(guard, called);
                }
            }
            let mut issue = |k: FlowKey, when: ValueExpr, amount: ValueExpr, p: &Provision| {
                let mut evidence = p.evidence.clone();
                evidence.push(r.evidence.clone());
                graph.requirements.push(Requirement {
                    obligation: k.obligation.clone(),
                    when: when.clone(),
                    evidence: evidence.clone(),
                });
                graph.flows.push(Flow {
                    key: k,
                    when,
                    amount,
                    evidence,
                });
            };
            if let (Some(amount), Some(p)) = (redemption, &call) {
                issue(
                    key(r, "call", &units.cash),
                    and(live.clone(), called.clone()),
                    amount,
                    p,
                );
                live = and(live, not(called));
            }
            if !last || l.roles.contains("additional") {
                let amount = income.ok_or("empty coupon population")?;
                let due = if carry.is_some() {
                    plus(amount, arrears.clone())
                } else {
                    amount
                };
                issue(
                    key(r, "income", &units.cash),
                    and(live.clone(), eligible.clone()),
                    due,
                    &coupon,
                );
            }
            if !last {
                if let Some(p) = &carry {
                    current.insert("eligible".into(), eligible);
                    arrears = resolve(p, &current)?;
                }
                continue;
            }
            let values = || {
                l.names
                    .iter()
                    .map(|name| input(coordinate(r.observation, name)))
            };
            let worst = extremum(values(), true)?;
            current.insert("return".into(), worst.clone());
            current.insert("best-return".into(), extremum(values(), false)?);
            if let Some(hit) = &hit {
                let event = match (
                    l.roles.contains("monitor"),
                    l.roles.contains("terminal"),
                    monitoring,
                ) {
                    (true, false, Some(c)) => self.monitor(hit, c, &base)?,
                    (false, true, None) => resolve(hit, &current)?,
                    _ => return Err("unbound trigger window".into()),
                };
                current.insert("trigger-event".into(), event);
            } else if monitoring.is_some() {
                return Err("extraneous trigger observations".into());
            }
            // An independently earned final coupon reads every component's
            // own absolute threshold. Do not compare a rounded common ratio.
            let mut terminal = self.redemption.clone();
            if !terminal.supplements.is_empty() && l.levels.contains_key("income") {
                for p in &mut terminal.supplements {
                    let Statement::Value(E::IfLe {
                        a,
                        when_le,
                        otherwise,
                        ..
                    }) = &mut p.expression
                    else {
                        return Err("nonconditional final supplement".into());
                    };
                    if !matches!(**a, E::IfLe { .. })
                        || !matches!(**when_le,E::Const{ref value} if value.is_zero())
                        || !matches!(**otherwise,E::Input{ref name} if name=="coupon")
                    {
                        return Err("inconsistent supplemental scope".into());
                    }
                    **a = eligible.clone();
                }
            }
            let payment = key(r, "redemption", &units.cash);
            let mut basis = l.covered.clone();
            basis.extend_from_slice(&l.evidence);
            basis.push(r.evidence.clone());
            graph.requirements.push(Requirement {
                obligation: payment.obligation.clone(),
                when: live.clone(),
                evidence: basis,
            });
            let mut add = |k: FlowKey, when: ValueExpr, amount: ValueExpr, p: &Provision| {
                let mut evidence = p.evidence.clone();
                evidence.push(r.evidence.clone());
                graph.flows.push(Flow {
                    key: k,
                    when: and(live.clone(), when),
                    amount,
                    evidence,
                });
            };
            if let Some(p) = &delivery {
                if l.names.len() != 1
                    || !l.roles.contains("fraction")
                    || !l.roles.contains("additional")
                {
                    return Err("unbound delivery or fractional entitlement".into());
                }
                let name = l.names.first().ok_or("missing security")?;
                let asset = units
                    .securities
                    .get(name)
                    .ok_or("no native security binding")?;
                if asset == &units.cash {
                    return Err("delivery is not its cash equivalent".into());
                }
                self.bind_levels(name, &mut current)?;
                let raw = |k: &str| {
                    l.levels
                        .get(k)
                        .and_then(|row| row.get(name))
                        .cloned()
                        .ok_or("no delivery terms")
                };
                current.insert("shares".into(), constant(raw("shares")?));
                let (guard, shares) = award(p, &current)?;
                let whole = E::Round {
                    mode: Rounding::Down,
                    quantum: PosQ::one(),
                    a: Box::new(shares.clone()),
                };
                let fraction = plus(
                    shares,
                    E::Neg {
                        a: Box::new(whole.clone()),
                    },
                );
                let price = times(constant(raw("initial")?), plus(truth(true), worst));
                add(key(r, "redemption", asset), guard.clone(), whole, p);
                add(payment.clone(), guard, times(fraction, price), p);
            }
            for p in terminal.link()? {
                let (guard, amount) = award(&p, &current)?;
                add(payment.clone(), guard, amount, &p);
            }
        }
        if graph.ports().iter().any(|name| {
            !name
                .split_once(':')
                .is_some_and(|(_, x)| l.names.contains(x))
        }) {
            return Err(format!("unresolved measurement: {:?}", graph.ports()));
        }
        Ok(graph)
    }
    /// Feasible extrema of a population with nonnegative terminal prices.
    /// The event is computed, not supplied as a free binary choice.
    pub fn extremal_maturity(
        &self,
        key: FlowKey,
        params: &Bindings,
    ) -> Result<(Graph, Vec<ValueExpr>), String> {
        let mut g = self.maturity(key, params)?;
        let l = &self.layout;
        if l.names.len() < 2 || !l.roles.contains("minimum") || l.covered.is_empty() {
            return Err("no cited multi-component minimum".into());
        }
        if params.keys().any(|x| {
            matches!(
                x.as_str(),
                "return" | "best-return" | "trigger-event" | "prior-minimum"
            )
        }) {
            return Err("shadowed observation".into());
        }
        let min = input("return".into());
        let floor = constant(Q::one().neg());
        let mut domain = vec![le(floor.clone(), min.clone(), true)];
        if let Some(hit) = self.unique("hit")? {
            let mut defs = self.definitions(params)?;
            if l.roles.contains("monitor")
                && l.roles.contains("window")
                && l.roles.contains("exclude")
            {
                let prior = input("prior-minimum".into());
                domain.push(le(floor, prior.clone(), true));
                defs.insert(
                    "return".into(),
                    E::Least {
                        a: Box::new(prior),
                        b: Box::new(input("current-minimum".into())),
                    },
                );
                // Bind the fresh current variable after substituting the
                // historical minimum, avoiding a recursive definition.
            } else if l.roles.contains("terminal") {
                domain.push(le(min.clone(), input("best-return".into()), true));
            } else {
                return Err("unbound observation dependency".into());
            }
            let event = Statement::Value(resolve(&hit, &defs)?)
                .resolve(&BTreeMap::from([("current-minimum".into(), min)]))?;
            let Statement::Value(event) = event else {
                unreachable!()
            };
            let d = BTreeMap::from([("trigger-event".into(), event)]);
            for f in &mut g.flows {
                let Statement::Award { when, amount } = (Statement::Award {
                    when: f.when.clone(),
                    amount: f.amount.clone(),
                })
                .resolve(&d)?
                else {
                    unreachable!()
                };
                f.when = when;
                f.amount = amount;
                f.evidence.extend_from_slice(&hit.evidence);
            }
        }
        Ok((g, domain))
    }
}
