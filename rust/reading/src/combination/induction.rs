//! Learn semantic anchors over complete governing layers, not product IDs or a
//! catalog description. The chart is the model output. Its typed interpretation
//! is a hypothesis with a cited graph, never authority to restrict a world.
use super::{
    authority,
    dependency::Links,
    production,
    terms::{Plan, Timing},
};
use crate::align::{Example, Head};
use crate::quantity::quantity;
use crate::safetensors::hex;
use crate::source_text::{PassageText, SourceText};
use exact::num::{PosMag, PosQ, Sign, Q};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

// Semantic predicates, not spellings or issuers. Null competes at every token.
pub(super) const TAGS: [&str; 43] = [
    "product",
    "all",
    "descending",
    "discard",
    "selected",
    "down",
    "cent",
    "quantum",
    "complement",
    "count_win",
    "count_loss",
    "await",
    "correction",
    "freeze",
    "override",
    "review",
    "due",
    "expiration",
    "expire_by",
    "latest_resolution",
    "latest_expiry",
    "prior",
    "inherit",
    "nonbinary",
    "award",
    "discretion",
    "fallback",
    "nearest",
    "impossible",
    "zero",
    "immediate",
    "as_practicable",
    "last_settlement",
    "condition",
    "then",
    "terminate",
    "cost",
    "fee_excluded",
    "minimum",
    "maximum",
    "declared_unit",
    "restriction",
    "thereafter",
];
const N: usize = TAGS.len() + 1;
fn labels() -> impl Iterator<Item = &'static str> {
    TAGS.into_iter()
}

pub struct Reader {
    head: Head<N>,
    links: Links,
    dates: authority::Reader,
    grammar: Arc<production::Grammar>,
    version: [u8; 32],
}

pub struct Anchor {
    pub site: PassageText,
    pub scores: [i64; N],
}

pub struct Chart {
    pub version: [u8; 32],
    pub anchors: Vec<Anchor>,
    pub deadlines: Vec<Timing>,
    pub dates: Vec<authority::Dated>,
    root: exact::schema::SourceVersion,
    grammar: Arc<production::Grammar>,
    pub(crate) sites: BTreeMap<&'static str, Vec<PassageText>>,
    quanta: Vec<PosQ>,
    bounds: Vec<(&'static str, PosQ)>,
}

impl Reader {
    /// Fit only on pinned, annotated layers. A coordinate, rendering or digest
    /// mismatch invalidates the whole training run. IDs are not model inputs.
    pub fn fit(layers: &[String]) -> Result<Self, String> {
        let tags = include_str!("../../training/combination-tags.jsonl");
        let mut rows = Vec::new();
        let mut links = Links::default();
        let mut labeled = BTreeMap::new();
        let mut keys = BTreeSet::new();
        let bodies: BTreeMap<_, _> = layers
            .iter()
            .map(|text| (hex(&Sha256::digest(text).into()), text))
            .collect();
        let scopes = production::SCOPES
            .lines()
            .map(serde_json::from_str::<Value>)
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| e.to_string())?;
        let full = tags
            .lines()
            .map(serde_json::from_str::<Value>)
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| e.to_string())?;
        for row in full.iter().chain(&scopes) {
            let (key, body) = if let Some(key) = row["sha256"].as_str() {
                if !keys.insert(key.to_owned()) {
                    return Err("duplicate supervision layer".into());
                }
                let body = bodies
                    .get(key)
                    .ok_or_else(|| format!("missing or changed training layer {key}"))?;
                (key, body.as_str())
            } else {
                (
                    row["file"].as_str().ok_or("missing fragment origin")?,
                    row["text"].as_str().ok_or("missing training fragment")?,
                )
            };
            let mut marks = Vec::new();
            for tag in row["tags"].as_array().ok_or("missing supervision")? {
                let (start, end, role, quote): (usize, usize, String, String) =
                    serde_json::from_value(tag.clone()).map_err(|e| e.to_string())?;
                let channel = labels()
                    .position(|k| k == role)
                    .ok_or("unknown graph role")?
                    + 1;
                if body.get(start..end) != Some(&quote) {
                    return Err("invalid supervised address".into());
                }
                marks.push((start..end, channel));
            }
            if let Some(deadlines) = row.get("deadlines") {
                let arcs: Vec<super::dependency::Example> =
                    serde_json::from_value(deadlines.clone()).map_err(|e| e.to_string())?;
                links.learn(body, &marks, &arcs)?;
            }
            labeled.insert(
                key.to_owned(),
                marks.iter().map(|(_, k)| TAGS[*k - 1].to_owned()).collect(),
            );
            rows.push(Example {
                body,
                marks,
                question: "",
            });
        }
        if keys.len() != layers.len() {
            return Err("duplicate or unannotated training input".into());
        }
        let mut hash = Sha256::new().chain_update(b"SemArb:composition:v1\0");
        for content in [
            tags,
            production::GRAPHS,
            production::SCOPES,
            include_str!("projection.rs"),
            authority::TRAINING,
            include_str!("authority.rs"),
            include_str!("../calendar.rs"),
            include_str!("induction.rs"),
            include_str!("dependency.rs"),
            include_str!("terms.rs"),
            include_str!("production.rs"),
            include_str!("selection.rs"),
            include_str!("timeline.rs"),
            include_str!("network.rs"),
            include_str!("circuit.rs"),
            include_str!("../align.rs"),
            include_str!("../quantity.rs"),
            include_str!("../source_text.rs"),
            include_str!("../pdf.rs"),
            include_str!("../../../Cargo.lock"),
        ] {
            hash.update(Sha256::digest(content));
        }
        Ok(Self {
            head: Head::fit_scoped(&rows, false, true, 300)?,
            links,
            dates: authority::Reader::fit()?,
            grammar: Arc::new(production::Grammar::fit(labeled)?),
            version: hash.finalize().into(),
        })
    }
    pub fn version(&self) -> [u8; 32] {
        self.version
    }
    pub fn read(&self, source: &SourceText<'_>) -> Result<Chart, String> {
        let mut out = Chart {
            version: self.version,
            anchors: Vec::new(),
            deadlines: Vec::new(),
            dates: self.dates.read(source)?,
            root: source.original().version().clone(),
            grammar: self.grammar.clone(),
            sites: BTreeMap::new(),
            quanta: Vec::new(),
            bounds: Vec::new(),
        };
        for page in 1..=source.page_count() {
            let raw = source.page(page).ok_or("no text layer")?;
            let chart = self.head.read("", raw);
            let mut page_anchors = Vec::with_capacity(chart.sites.len());
            for (i, scores) in chart.sites {
                let site = source
                    .cite(page, chart.tokens[i].span.clone())
                    .map_err(|e| e.to_string())?;
                let best = scores.iter().max().ok_or("no channels")?;
                for (channel, kind) in labels().enumerate() {
                    if scores[channel + 1] != *best || *best <= scores[0] {
                        continue;
                    }
                    out.sites.entry(kind).or_default().push(site.clone());
                    if matches!(kind, "quantum" | "minimum" | "maximum") {
                        // Parenthetical numeral of the denomination, never a
                        // price tick found elsewhere in the document.
                        let mut found = false;
                        for t in &chart.tokens[i + 1..] {
                            let spelling = &raw[t.span.clone()];
                            if t.numeric {
                                let Some(Q::Of {
                                    sign: Sign::Pos,
                                    size,
                                }) = quantity(spelling)
                                else {
                                    return Err("invalid quantum".into());
                                };
                                if kind == "quantum" {
                                    out.quanta.push(size);
                                } else {
                                    out.bounds.push((kind, size));
                                }
                                out.sites.entry("magnitude").or_default().push(
                                    source
                                        .cite(page, t.span.clone())
                                        .map_err(|e| e.to_string())?,
                                );
                                found = true;
                                break;
                            }
                            if matches!(spelling, "." | ";" | ")" | "?") {
                                break;
                            }
                        }
                        if !found {
                            return Err("unaddressed monetary quantum".into());
                        }
                    } else if kind == "cent" {
                        out.quanta.push(PosQ::unit_fraction(
                            PosMag::from_u64(100).expect("one dollar in cents"),
                        ));
                    }
                }
                page_anchors.push((i, Anchor { site, scores }));
            }
            out.deadlines.extend(self.links.read(
                source,
                page,
                raw,
                &chart.tokens,
                &page_anchors,
            )?);
            out.anchors.extend(page_anchors.into_iter().map(|(_, a)| a));
        }
        Ok(out)
    }
}

impl Chart {
    pub fn roles(&self) -> &BTreeMap<&'static str, Vec<PassageText>> {
        &self.sites
    }
    pub fn plan(&self) -> Result<Plan, String> {
        if self.sites.contains_key("declared_unit") || !self.bounds.is_empty() {
            return Err("requires a cited declaration-specific quantum".into());
        }
        let quantum = self.quanta.first();
        if self.quanta.iter().any(|x| Some(x) != quantum) {
            return Err("competing rounding units require distinct scopes".into());
        }
        self.grammar.compose(
            &self.root,
            &self.sites,
            &self.deadlines,
            &self.dates,
            quantum,
        )
    }
    /// A contractual reference to the declared tick is distinct from a literal
    /// cent. Only this operator can consume an externally stated increment.
    pub fn bind_quantum(&self, text: &SourceText<'_>, site: &PassageText) -> Result<Plan, String> {
        if !self.sites.contains_key("declared_unit")
            || !self.quanta.is_empty()
            || !self.sites.contains_key("minimum")
            || !self.sites.contains_key("maximum")
        {
            return Err("no unique tick reference".into());
        }
        let Some(Q::Of {
            sign: Sign::Pos,
            size,
        }) = quantity(text.text_at(site).map_err(|e| e.to_string())?)
        else {
            return Err("not a positive quantum".into());
        };
        for &(kind, ref bound) in &self.bounds {
            let cmp = size.compare(bound);
            if (kind == "minimum" && cmp == exact::num::Cmp::Less)
                || (kind == "maximum" && cmp == exact::num::Cmp::Greater)
            {
                return Err("outside declared tick domain".into());
            }
        }
        let mut plan = self.grammar.compose(
            &self.root,
            &self.sites,
            &self.deadlines,
            &self.dates,
            Some(&size),
        )?;
        plan.evidence.push(site.clone());
        Ok(plan)
    }
}
