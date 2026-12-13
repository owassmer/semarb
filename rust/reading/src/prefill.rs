//! The typed question and the identity of the deployment that answered it.

use std::fmt;

use exact::num::Mag;
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};

use crate::comparison::{self, Effect, Effects, Established};
use crate::corpus::{Closure, DocumentError};
use crate::relation::{Alternatives, AnswerError, PairReading, Reading, Support};
use crate::source_text::{self, PassageText, SourceText};

pub const NAME: &str = "joint_support";
pub const COMPARISON: &str = "comparison_effect";

/// The alias asked and the deployment and version that may answer it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Deployment {
    pub requested: String,
    pub model: String,
    pub version: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Order {
    AThenB,
    BThenA,
}

/// The two expressions being compared and the premises the comparison uses. A binding's use
/// and its definition are independently addressable in the corpus.
#[derive(Clone)]
pub struct Context {
    pub cut: Mag,
    pub a: PassageText,
    pub b: PassageText,
    pub when: Vec<PassageText>,
    pub bindings: Vec<Binding>,
    pub rules: Vec<PassageText>,
}

#[derive(Clone)]
pub struct Binding {
    pub occurrence: PassageText,
    pub definition: PassageText,
}

/// The unresolved dependency, asked in both symmetric orders.
pub struct PairQuestion {
    deployment: Deployment,
    context: Context,
    alternatives: [Alternatives; 2],
    forward: Value,
    reverse: Value,
}

#[derive(Debug)]
pub enum Unavailable {
    SourcesOwed,
    SourcesDisputed,
    Unread,
    Passage(DocumentError),
    Text(std::str::Utf8Error),
    Extracted(source_text::Fault),
}

impl fmt::Display for Unavailable {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SourcesOwed => f.write_str("the dependency still owes governing sources"),
            Self::SourcesDisputed => f.write_str("the governing versions disagree"),
            Self::Unread => f.write_str("the dependency still owes reference readings"),
            Self::Passage(reason) => reason.fmt(f),
            Self::Text(reason) => reason.fmt(f),
            Self::Extracted(reason) => reason.fmt(f),
        }
    }
}

impl std::error::Error for Unavailable {}

struct Grounding<'a> {
    scope: &'a Closure<'a>,
    layers: Vec<SourceText<'a>>,
}

impl<'a> Grounding<'a> {
    fn closed(scope: &'a Closure<'a>) -> Result<Self, Unavailable> {
        if !scope.disputed.is_empty() {
            return Err(Unavailable::SourcesDisputed);
        }
        if !scope.owed.is_empty() {
            return Err(Unavailable::SourcesOwed);
        }
        if !scope.unread.is_empty() {
            return Err(Unavailable::Unread);
        }
        Ok(Self {
            scope,
            layers: Vec::new(),
        })
    }

    fn text(&mut self, passage: &PassageText) -> Result<&str, Unavailable> {
        if let PassageText::Verbatim(passage) = passage {
            let bytes = self.scope.bytes_at(passage).map_err(Unavailable::Passage)?;
            return std::str::from_utf8(bytes).map_err(Unavailable::Text);
        }
        let version = &passage.original().version;
        let at = match self
            .layers
            .iter()
            .position(|layer| layer.original().version() == version)
        {
            Some(at) => at,
            None => {
                let document = self.scope.document(version).map_err(Unavailable::Passage)?;
                let layer = SourceText::read(document).map_err(Unavailable::Extracted)?;
                let at = self.layers.len();
                self.layers.push(layer);
                at
            }
        };
        self.layers[at]
            .text_at(passage)
            .map_err(Unavailable::Extracted)
    }
}

fn grounded_state(
    grounding: &mut Grounding<'_>,
    context: &Context,
    date: &str,
) -> Result<String, Unavailable> {
    let mut state = format!("{date}\n");
    for condition in &context.when {
        state.push_str("\nCondition\n");
        state.push_str(grounding.text(condition)?);
        state.push('\n');
    }
    for binding in &context.bindings {
        state.push_str("\nBinding\n");
        state.push_str(grounding.text(&binding.occurrence)?);
        state.push_str("\nDefinition\n");
        state.push_str(grounding.text(&binding.definition)?);
        state.push('\n');
    }
    for rule in &context.rules {
        state.push_str("\nGoverning passage\n");
        state.push_str(grounding.text(rule)?);
        state.push('\n');
    }
    Ok(state)
}

fn request(
    deployment: &Deployment,
    alternatives: &Alternatives,
    stated: &str,
    a: &str,
    b: &str,
) -> Value {
    json!({
        "model": deployment.requested,
        "state": format!("{stated}\nPredicate A\n{a}\n\nPredicate B\n{b}"),
        "questions": { (NAME): alternatives.question() }
    })
}

/// The resolved operands and governing evidence of a comparison edge. `established` contains
/// cell effects already fixed by the compiler under `when`, not predictions or outcomes.
pub struct ComparisonSite {
    pub cut: u64,
    pub clause: PassageText,
    pub first: PassageText,
    pub second: PassageText,
    pub when: Vec<PassageText>,
    pub bindings: Vec<Binding>,
    pub governing: Vec<PassageText>,
    pub established: Vec<Established>,
}

pub enum ComparisonRead {
    Determined(Effect),
    Residual(ComparisonQuestion),
}

pub struct ComparisonQuestion<T = Effect> {
    deployment: Deployment,
    request: Value,
    digest: [u8; 32],
    alternatives: Vec<(String, T)>,
}

#[derive(Debug)]
pub enum ComparisonFault {
    Grounding(Unavailable),
    Conflict(comparison::Conflict),
    EmptyPassage,
    Address,
    ReplyIdentity,
    Probabilities,
}

impl fmt::Display for ComparisonFault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Grounding(reason) => reason.fmt(f),
            Self::Conflict(conflict) => write!(
                f,
                "conflicting effects on {:?} at {} and {}",
                conflict.cell, conflict.first, conflict.second
            ),
            Self::EmptyPassage => f.write_str("the comparison's source passage is empty"),
            Self::Address => f.write_str("a source address exceeds the archive's coordinate width"),
            Self::ReplyIdentity => {
                f.write_str("the reply does not name this request and deployment")
            }
            Self::Probabilities => {
                f.write_str("the reply does not state a distribution on this partition")
            }
        }
    }
}

impl std::error::Error for ComparisonFault {}

fn compact(at: &Mag) -> Result<u64, ComparisonFault> {
    match at {
        Mag::Small { value } => Ok(*value),
        Mag::Wide { .. } => Err(ComparisonFault::Address),
    }
}

pub fn address(passage: &PassageText) -> Result<Value, ComparisonFault> {
    let original = passage.original();
    let id = original.version.source.id();
    let original = json!([
        id.registry(),
        id.code(),
        original.version.digest.bytes(),
        compact(original.span.start())?,
        compact(original.span.stop())?
    ]);
    Ok(match passage {
        PassageText::Verbatim(_) => original,
        PassageText::Cell {
            page,
            address,
            layer,
            bytes,
            ..
        } => {
            let worksheet = &address.worksheet;
            let shared = address
                .shared
                .as_ref()
                .map(|(p, index)| json!([p.name, p.compressed.start, p.compressed.end, index]));
            json!([
                original,
                page,
                layer.bytes(),
                bytes.start,
                bytes.end,
                address.sheet.as_ref(),
                address.coordinate,
                [
                    worksheet.name,
                    worksheet.compressed.start,
                    worksheet.compressed.end
                ],
                shared
            ])
        }
        PassageText::Pdf {
            page, layer, bytes, ..
        } => json!([original, page, layer.bytes(), bytes.start, bytes.end]),
    })
}

/// Construct the residual question after the clause graph has fixed its operands, conditions,
/// source bindings and all exact cell consequences. The menu is derived here, never supplied as
/// free-form labels by a caller.
pub fn comparison(
    deployment: Deployment,
    scope: &Closure<'_>,
    site: &ComparisonSite,
) -> Result<ComparisonRead, ComparisonFault> {
    let mut grounding = Grounding::closed(scope).map_err(ComparisonFault::Grounding)?;
    let mut addresses = Vec::new();
    let mut state = String::new();
    let mut append = |label: &str, passage: &PassageText| {
        let quote = grounding
            .text(passage)
            .map_err(ComparisonFault::Grounding)?;
        if quote.trim().is_empty() {
            return Err(ComparisonFault::EmptyPassage);
        }
        addresses.push(address(passage)?);
        state.push_str(label);
        state.push('\n');
        state.push_str(quote);
        state.push_str("\n\n");
        Ok(())
    };
    append("Operative comparison clause", &site.clause)?;
    append("First operand", &site.first)?;
    append("Second operand", &site.second)?;
    for when in &site.when {
        append("Applicable condition", when)?;
    }
    for binding in &site.bindings {
        append("Bound occurrence", &binding.occurrence)?;
        append("Governing definition", &binding.definition)?;
    }
    for passage in &site.governing {
        append("Governing passage", passage)?;
    }
    for established in &site.established {
        let consequence = if established.holds {
            "the comparison holds"
        } else {
            "the comparison is false"
        };
        let heading = format!(
            "Established: when {}, {consequence}. Source:",
            established.cell.phrase()
        );
        append(&heading, &established.by)?;
    }
    let alternatives =
        match comparison::effects(&site.established).map_err(ComparisonFault::Conflict)? {
            Effects::Determined(effect) => return Ok(ComparisonRead::Determined(effect)),
            Effects::Alternatives(alternatives) => alternatives,
        };
    Ok(ComparisonRead::Residual(ComparisonQuestion::new(
        deployment, site.cut, addresses, state,
        "Which complete ordering relation does the quoted comparison impose on the two bound operands under the applicable conditions?",
        alternatives.into_iter().map(|effect| (effect.key(), effect.description(), effect)),
    )))
}

impl<T: Copy> ComparisonQuestion<T> {
    fn new(
        deployment: Deployment,
        cut: u64,
        addresses: Vec<Value>,
        state: String,
        instructions: &str,
        choices: impl Iterator<Item = (String, String, T)>,
    ) -> Self {
        let mut criteria = serde_json::Map::new();
        let mut alternatives = Vec::new();
        for (key, description, effect) in choices {
            criteria.insert(key.clone(), Value::String(description));
            alternatives.push((key, effect));
        }
        let request = json!({
            "model": deployment.requested,
            "state": state,
            "questions": { (COMPARISON): {
                "type": "choice", "instructions": instructions, "criteria": criteria,
            }},
        });
        let named = json!([
            deployment.model,
            deployment.version,
            cut,
            addresses,
            request
        ]);
        let digest = Sha256::digest(named.to_string().as_bytes()).into();
        Self {
            deployment,
            request,
            digest,
            alternatives,
        }
    }
    pub fn request(&self) -> &Value {
        &self.request
    }

    pub fn digest(&self) -> [u8; 32] {
        self.digest
    }

    /// Read the whole coupled effect law. An inconsistent or incomplete reply is not a label.
    pub fn read(&self, reply: &Reply) -> Result<Vec<(T, f64)>, ComparisonFault> {
        if reply.request != self.digest
            || reply.version != self.deployment.version
            || reply.body["model"].as_str() != Some(self.deployment.model.as_str())
        {
            return Err(ComparisonFault::ReplyIdentity);
        }
        let answer = &reply.body["answers"][COMPARISON];
        let probabilities = answer["probabilities"]
            .as_object()
            .filter(|p| p.len() == self.alternatives.len() && answer["type"] == "choice")
            .ok_or(ComparisonFault::Probabilities)?;
        let law = self
            .alternatives
            .iter()
            .map(|(key, effect)| {
                let p = probabilities
                    .get(key)
                    .and_then(Value::as_f64)
                    .filter(|p| p.is_finite() && (0.0..=1.0).contains(p))
                    .ok_or(ComparisonFault::Probabilities)?;
                Ok((*effect, p))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let total: f64 = law.iter().map(|(_, mass)| *mass).sum();
        if (total - 1.0).abs() > 1e-5 {
            return Err(ComparisonFault::Probabilities);
        }
        Ok(law)
    }
}

/// What the endpoint answered for an exact request, including the revision named by its reply.
pub struct Reply {
    pub request: [u8; 32],
    pub version: String,
    pub body: Value,
}

/// Each answer is retained in its own order and pooled by the relation law. The request
/// identities bind the reading to the exact state, wording, and serving version.
pub struct PairAnswer {
    pub deployment: Deployment,
    pub context: Context,
    pub supports: Vec<Support>,
    pub requests: [[u8; 32]; 2],
    pub relations: PairReading,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Fault {
    Request(Order),
    Deployment(Order),
    Question(Order),
    Probabilities { order: Order, reason: AnswerError },
}

impl fmt::Display for Fault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Request(order) => write!(f, "the {order:?} reply answers a different request"),
            Self::Deployment(order) => {
                write!(f, "the {order:?} reply names a different deployment")
            }
            Self::Question(order) => {
                write!(f, "the {order:?} reply does not answer the pair question")
            }
            Self::Probabilities { order, reason } => write!(f, "the {order:?} reply: {reason}"),
        }
    }
}

impl std::error::Error for Fault {}

impl PairQuestion {
    pub fn conditioned(
        deployment: Deployment,
        date: &str,
        scope: &Closure<'_>,
        context: Context,
        unresolved: Alternatives,
    ) -> Result<PairQuestion, Unavailable> {
        let mut grounding = Grounding::closed(scope)?;
        let stated = grounded_state(&mut grounding, &context, date)?;
        let a = grounding.text(&context.a)?.to_owned();
        let b = grounding.text(&context.b)?;
        let swapped = unresolved.swapped();
        let forward = request(&deployment, &unresolved, &stated, &a, b);
        let reverse = request(&deployment, &swapped, &stated, b, &a);
        Ok(PairQuestion {
            deployment,
            context,
            alternatives: [unresolved, swapped],
            forward,
            reverse,
        })
    }

    fn alternatives(&self, order: Order) -> &Alternatives {
        match order {
            Order::AThenB => &self.alternatives[0],
            Order::BThenA => &self.alternatives[1],
        }
    }

    pub fn request(&self, order: Order) -> &Value {
        match order {
            Order::AThenB => &self.forward,
            Order::BThenA => &self.reverse,
        }
    }

    pub fn digest(&self, order: Order) -> [u8; 32] {
        let bytes = json!([
            self.deployment.model,
            self.deployment.version,
            self.request(order)
        ]);
        Sha256::digest(bytes.to_string().as_bytes()).into()
    }

    pub fn read(&self, order: Order, reply: &Reply) -> Result<Reading, Fault> {
        if reply.request != self.digest(order) {
            return Err(Fault::Request(order));
        }
        if reply.body["model"].as_str() != Some(self.deployment.model.as_str())
            || reply.version != self.deployment.version
        {
            return Err(Fault::Deployment(order));
        }
        let answer = &reply.body["answers"][NAME];
        let Some(probabilities) = answer["probabilities"].as_object() else {
            return Err(Fault::Question(order));
        };
        if answer["type"] != "choice" {
            return Err(Fault::Question(order));
        }
        Reading::from_options(self.alternatives(order).supports(), probabilities)
            .map_err(|reason| Fault::Probabilities { order, reason })
    }

    pub fn answer(&self, forward: &Reply, reverse: &Reply) -> Result<PairAnswer, Fault> {
        let left = self.read(Order::AThenB, forward)?;
        let right = self.read(Order::BThenA, reverse)?;
        Ok(PairAnswer {
            deployment: self.deployment.clone(),
            context: self.context.clone(),
            supports: self.alternatives(Order::AThenB).supports().to_vec(),
            requests: [forward.request, reverse.request],
            relations: PairReading::of(left, right),
        })
    }
}
