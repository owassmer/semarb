//! Assembly before valuation. Keep all occurrences (including repeated
//! statements in the summary), even when several share one economic effect.
use super::{
    expression::{constant, truth},
    schedule::{Provision, Schedule},
    Bindings, Clock, Flow, FlowKey, Grammar, Graph, Requirement, Statement, ValueExpr,
};
use crate::source_text::{PassageText, SourceText};
use exact::amount::ScalarExpr as E;
use std::{collections::BTreeMap, ops::Range};

#[derive(Clone)]
pub struct Site {
    pub page: usize,
    pub span: Range<usize>,
    pub kind: String,
    pub provision: Provision,
}
#[derive(Default, Clone)]
pub struct Terms {
    pub sites: Vec<Site>,
    pub layout: super::Layout,
    pub redemption: Schedule,
    pub fixed: Bindings,
    pub lower: Bindings,
    /// Relative indications beside independently printed absolute levels
    /// are not necessarily the operative thresholds (rounding matters).
    pub ratios: Bindings,
    pub errors: Vec<String>,
}
fn bind(map: &mut Bindings, key: String, value: exact::num::Q) -> Result<(), String> {
    if map.get(&key).is_some_and(|v| *v != value) {
        return Err(format!("conflicting bindings of {key}"));
    }
    map.insert(key, value);
    Ok(())
}
impl Grammar {
    pub fn published() -> Result<Self, String> {
        Self::fit(include_str!("../../training/formula.jsonl"))
    }
    /// Assemble the already applicable layers as one agreement. Never
    /// concatenate text: a token or clause cannot straddle versions. The
    /// caller supplies scope, not roles, names, or a privileged first layer.
    pub fn assemble(&self, layers: &[&crate::corpus::Document]) -> Result<Terms, String> {
        let mut docs = BTreeMap::new();
        for &d in layers {
            if let Some(old) = docs.insert(view::scoped_key(d.version().source.id()), d) {
                if old.version() != d.version() {
                    return Err("competing editions in one scope".into());
                }
            }
        }
        if docs.is_empty() {
            return Err("empty governing scope".into());
        }
        let mut terms = Terms::default();
        for d in docs.into_values() {
            let source = SourceText::read(d).map_err(|e| e.to_string())?;
            let t = self.extract(&source)?;
            for (dst, values) in [
                (&mut terms.fixed, t.fixed),
                (&mut terms.ratios, t.ratios),
                (&mut terms.lower, t.lower),
            ] {
                for (name, value) in values {
                    bind(dst, name, value)?;
                }
            }
            terms.layout.join(t.layout)?;
            for site in t.sites {
                terms.attach(&site.kind, &site.provision)?;
                terms.sites.push(site);
            }
            terms.errors.extend(t.errors);
        }
        for (k, v) in &terms.layout.levels {
            if v.keys().ne(terms.layout.names.iter()) {
                return Err(format!("{k} does not cover assembled population"));
            }
        }
        Ok(terms)
    }
    pub fn extract(&self, source: &SourceText<'_>) -> Result<Terms, String> {
        let mut terms = Terms::default();
        for page in 1..=source.page_count() {
            let chart = self.read(source, page)?;
            let raw = source.page(page).ok_or("missing page")?;
            for kind in [
                "heading",
                "assertion",
                "definition",
                "lower_bound",
                "ratio",
                "relative-level",
                "award",
                "exception",
                "scope",
                "floor",
                "supplement",
                "call",
                "coupon",
                "carry",
                "hit",
                "delivery",
                "monitor",
                "guard",
                "cash",
            ] {
                for id in chart.maximal(kind) {
                    let span = chart.span(id);
                    let role = matches!(
                        kind,
                        "award"
                            | "exception"
                            | "call"
                            | "coupon"
                            | "delivery"
                            | "floor"
                            | "supplement"
                            | "carry"
                    );
                    if role && !chart.complete(id) {
                        terms
                            .errors
                            .push(format!("incomplete {kind} p{page}:{span:?}"));
                        continue;
                    }
                    let (expression, evidence) = match chart.lower(id, &BTreeMap::new()) {
                        Ok(result) => result,
                        Err(e) => {
                            terms.errors.push(format!("p{page}:{span:?}: {e}"));
                            continue;
                        }
                    };
                    let p = Provision {
                        expression,
                        evidence,
                    };
                    if kind == "relative-level" {
                        let start = raw[..span.start]
                            .rsplit_once('\n')
                            .map(|(s, _)| s.len() + 1)
                            .into_iter()
                            .sum::<usize>();
                        if let Some((title, _)) = raw[start..span.start].split_once(':') {
                            let a = start + title.len() - title.trim_start().len();
                            if let Ok(i) = chart.whole("level", a..a + title.trim().len()) {
                                let (heading, _) = chart.lower(i, &BTreeMap::new())?;
                                if let Statement::Value(E::Input { name }) = heading {
                                    let v = p
                                        .expression
                                        .evaluate(&Bindings::new())?
                                        .ok_or("missing ratio")?;
                                    if let Err(why) = bind(&mut terms.ratios, name, v) {
                                        terms.errors.push(why);
                                    }
                                }
                            }
                        }
                    }
                    if let Err(e) = terms.attach(kind, &p) {
                        terms.errors.push(e);
                    }
                    terms.sites.push(Site {
                        page,
                        span,
                        kind: kind.to_owned(),
                        provision: p,
                    });
                }
            }
            match chart.layout(&terms) {
                Ok(l) => {
                    if let Err(e) = terms.layout.join(l) {
                        terms.errors.push(e)
                    }
                }
                Err(e) => terms.errors.push(e),
            }
        }
        Ok(terms)
    }
}
impl Terms {
    fn attach(&mut self, kind: &str, p: &Provision) -> Result<(), String> {
        let s = &mut self.redemption;
        match kind {
            "heading" | "definition" | "lower_bound" | "ratio" => {
                let Statement::Definition(name, _) = &p.expression else {
                    return Err(format!("{kind} has no name"));
                };
                if !p.expression.inputs().is_empty() {
                    if kind == "definition" {
                        s.definitions.push(p.clone());
                    }
                } else {
                    let v = p.expression.evaluate(&Bindings::new())?.ok_or("no value")?;
                    let target = if matches!(kind, "definition" | "heading") {
                        &mut self.fixed
                    } else if kind == "ratio" {
                        &mut self.ratios
                    } else {
                        &mut self.lower
                    };
                    bind(target, name.clone(), v)?;
                }
            }
            "award" => s.cases.push(p.clone()),
            "exception" => s.exceptions.push(p.clone()),
            "scope" => s.scopes.push(p.clone()),
            "floor" => s.floors.push(p.clone()),
            "supplement" => s.supplements.push(p.clone()),
            _ => (),
        }
        Ok(())
    }
    pub fn unique(&self, kind: &str) -> Result<Option<Provision>, String> {
        let mut value: Option<Provision> = None;
        for site in self.sites.iter().filter(|s| s.kind == kind) {
            if let Some(p) = &mut value {
                if p.expression != site.provision.expression {
                    return Err(format!("distinct {kind} clauses need explicit scopes"));
                }
                p.evidence.extend_from_slice(&site.provision.evidence);
            } else {
                value = Some(site.provision.clone());
            }
        }
        Ok(value)
    }
    pub fn bindings(&self, additional: &Bindings) -> Result<Bindings, String> {
        let mut facts = self.fixed.clone();
        for (name, q) in additional {
            bind(&mut facts, name.clone(), q.clone())?;
        }
        for (name, v) in &self.lower {
            if facts.get(name).is_some_and(|q| q.sub(v).is_negative()) {
                return Err(format!("below stated bound: {name}"));
            }
        }
        self.redemption.check_bindings(&facts)?;
        Ok(facts)
    }
    pub fn check(&self) -> Result<(), String> {
        if !self.errors.is_empty() {
            return Err(self.errors.join("; "));
        }
        let d = self.definitions(&Bindings::new())?;
        for p in self.sites.iter().filter(|s| s.kind == "assertion") {
            if p.provision
                .expression
                .resolve(&d)?
                .evaluate(&Bindings::new())?
                != Some(exact::num::Q::one())
            {
                return Err("inconsistent stated identity".into());
            }
        }
        let uses_event = self
            .redemption
            .link()?
            .iter()
            .any(|p| p.expression.inputs().contains("trigger-event"));
        if self.unique("hit")?.is_some() != uses_event {
            return Err("unattached event or consequence without event definition".into());
        }
        if self.unique("carry")?.is_some()
            && !self
                .redemption
                .link()?
                .iter()
                .any(|p| p.expression.inputs().contains("arrears"))
            && self.unique("delivery")?.is_none()
        {
            return Err("unattached carry".into());
        }
        Ok(())
    }
    pub(super) fn definitions(
        &self,
        facts: &Bindings,
    ) -> Result<BTreeMap<String, ValueExpr>, String> {
        let mut defs = BTreeMap::new();
        for p in &self.redemption.definitions {
            if let Statement::Definition(k, e) = &p.expression {
                defs.insert(k.clone(), e.clone());
            }
        }
        for (name, v) in self.bindings(facts)? {
            defs.insert(name, constant(v));
        }
        Ok(defs)
    }
    pub(super) fn evidence(&self) -> Vec<PassageText> {
        self.sites
            .iter()
            .filter(|s| s.kind != "guard" && s.kind != "cash")
            .flat_map(|s| s.provision.evidence.iter().cloned())
            .collect()
    }
    /// Conditional on reaching this event. A separately owed supplement is
    /// counted once by Schedule. The native unit is supplied by the caller.
    pub fn maturity(&self, key: FlowKey, facts: &Bindings) -> Result<Graph, String> {
        self.check()?;
        if self.unique("delivery")?.is_some() {
            return Err("delivery requires native asset binding".into());
        }
        let defs = self.definitions(facts)?;
        let mut flows = vec![];
        for mut p in self.redemption.link()? {
            p.expression = p.expression.resolve(&defs)?;
            flows.push(Flow::from_award(key.clone(), p)?);
        }
        Ok(Graph {
            flows,
            requirements: vec![Requirement {
                obligation: key.obligation,
                when: truth(true),
                evidence: self.evidence(),
            }],
        })
    }
}
impl FlowKey {
    pub fn scheduled(
        obligation: String,
        asset: (Vec<u8>, Vec<u8>),
        observation: Clock,
        due: Clock,
    ) -> Self {
        Self {
            obligation,
            asset,
            observation,
            due,
        }
    }
}
