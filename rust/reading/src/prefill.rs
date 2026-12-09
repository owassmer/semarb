//! The typed question and the identity of the deployment that answered it.

use std::fmt;

use exact::num::Mag;
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};

use crate::corpus::{Closure, DocumentError};
use crate::relation::{Alternatives, AnswerError, PairReading, Reading, Support};
use crate::source_text::{self, PassageText, SourceText};

pub const NAME: &str = "joint_support";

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

impl Grounding<'_> {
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
        if !scope.disputed.is_empty() {
            return Err(Unavailable::SourcesDisputed);
        }
        if !scope.owed.is_empty() {
            return Err(Unavailable::SourcesOwed);
        }
        if !scope.unread.is_empty() {
            return Err(Unavailable::Unread);
        }
        let mut grounding = Grounding {
            scope,
            layers: Vec::new(),
        };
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
