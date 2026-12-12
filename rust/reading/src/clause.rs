//! Lower cited numeric clauses to exact payout expressions. This is the boundary after reading:
//! it accepts typed operators and verbatim evidence, not words to match or model scores. Each
//! interpretation is lowered separately; neither closure nor a choice between interpretations is
//! inferred here.

use exact::amount::ScalarExpr;
use exact::payout::{FormWritten, PayInput};
use exact::schema::{Citation, Code, Passage};
use exact::text::Text;

use crate::corpus::{Closure, DocumentError};

pub type Amount = ScalarExpr<PayInput>;

/// An ordered comparison over exact amounts in one coordinate and unit, as bound by the reader.
pub enum Order {
    Less,
    AtMost,
}

impl Order {
    /// Strict comparison is the complement of the reversed non-strict comparison. Both lower
    /// into the same exact operator, preserving the boundary at equality.
    pub fn select<I>(
        self,
        left: ScalarExpr<I>,
        right: ScalarExpr<I>,
        holds: ScalarExpr<I>,
        fails: ScalarExpr<I>,
    ) -> ScalarExpr<I> {
        let (a, b, when_le, otherwise) = match self {
            Self::AtMost => (left, right, holds, fails),
            Self::Less => (right, left, fails, holds),
        };
        ScalarExpr::IfLe {
            a: Box::new(a),
            b: Box::new(b),
            when_le: Box::new(when_le),
            otherwise: Box::new(otherwise),
        }
    }
}

/// The inclusion operand is read only on the equality face. Nothing
/// about the spelling of an interval implies either boundary convention.
pub(crate) fn boundary<I: Clone>(
    a: ScalarExpr<I>,
    b: ScalarExpr<I>,
    included: ScalarExpr<I>,
) -> ScalarExpr<I> {
    let bit = |value| ScalarExpr::Const { value };
    let tie = Order::AtMost.select(a.clone(), b.clone(), included, bit(exact::num::Q::zero()));
    Order::Less.select(a, b, bit(exact::num::Q::one()), tie)
}

/// A cash expression addressed to the passages its reading used. A branch carries the passages
/// that bind its operands and comparison; its two continuations carry their own evidence.
pub struct CashClause {
    pub passages: Vec<Passage>,
    pub effect: Effect,
}

pub enum Effect {
    Amount(Amount),
    Compare {
        order: Order,
        left: Amount,
        right: Amount,
        holds: Box<CashClause>,
        fails: Box<CashClause>,
    },
}

#[derive(Debug)]
pub enum Fault {
    Uncited,
    Passage(DocumentError),
}

pub struct CitedForm {
    pub form: FormWritten,
    pub citations: Vec<Citation>,
}

fn lower(
    clause: CashClause,
    scope: &Closure<'_>,
    citations: &mut Vec<Citation>,
) -> Result<Amount, Fault> {
    if clause.passages.is_empty() {
        return Err(Fault::Uncited);
    }
    for passage in clause.passages {
        let bytes = scope.bytes_at(&passage).map_err(Fault::Passage)?;
        if bytes.is_empty() {
            return Err(Fault::Uncited);
        }
        let id = passage.version.source.id();
        let citation = Citation {
            source: Code {
                registry: Text::from_bytes(id.registry()),
                code: Text::from_bytes(id.code()),
            },
            version: passage.version.digest,
            span: passage.span,
        };
        if !citations.contains(&citation) {
            citations.push(citation);
        }
    }
    match clause.effect {
        Effect::Amount(amount) => Ok(amount),
        Effect::Compare {
            order,
            left,
            right,
            holds,
            fails,
        } => Ok(order.select(
            left,
            right,
            lower(*holds, scope, citations)?,
            lower(*fails, scope, citations)?,
        )),
    }
}

impl CitedForm {
    /// Lower each side independently: there is no assumed complement or payout total. Settlement
    /// basis and precedence belong to the containing product, not to the clause's cash expression.
    pub fn lower(
        scope: &Closure<'_>,
        name: Text,
        yes: CashClause,
        no: CashClause,
    ) -> Result<Self, Fault> {
        let mut citations = Vec::new();
        let yes = lower(yes, scope, &mut citations)?;
        let no = lower(no, scope, &mut citations)?;
        Ok(Self {
            form: FormWritten { name, yes, no },
            citations,
        })
    }
}
