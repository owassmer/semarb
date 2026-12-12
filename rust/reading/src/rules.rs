//! Lower the publisher's conditional settlement descriptions to exact payout forms.
//! A shared value is a premise of this read. The governing bases still select what value pays.

use std::collections::BTreeMap;
use std::ops::Range;

use exact::amount::ScalarExpr;
use exact::decimal::{self, Exponents};
use exact::name::Source;
use exact::num::{Cmp, Mag, Q};
use exact::payout::{
    self, Cell, FormWritten, Held, Paid, PayInput, Position, ProductWritten, Said,
};
use exact::schema::{Citation, Code, ParamValue, Passage, SourceVersion};
use exact::text::Text;
use view::View;

use crate::clause::Order;
use crate::corpus::{Closure, Corpus, Rulebook, SourceEvidence};
use crate::relation::{self, Support};
use crate::settlement::ListingEvidence;
use crate::source_text::Section;
use crate::validation::ListingProgram;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Comparison {
    Greater,
    AtLeast,
    Less,
    AtMost,
}

impl Comparison {
    fn by_kalshi_strike(strike: &[u8]) -> Option<Self> {
        match strike {
            b"greater" => Some(Self::Greater),
            b"greater_or_equal" => Some(Self::AtLeast),
            b"less" => Some(Self::Less),
            b"less_or_equal" => Some(Self::AtMost),
            _ => None,
        }
    }

    fn strike_term(self) -> &'static [u8] {
        match self {
            Self::Greater | Self::AtLeast => b"floor strike",
            Self::Less | Self::AtMost => b"cap strike",
        }
    }

    fn form_index(self) -> usize {
        match self {
            Self::Greater => 0,
            Self::AtLeast => 1,
            Self::Less => 2,
            Self::AtMost => 3,
        }
    }

    fn form(self) -> FormWritten {
        let side = |yes: bool| {
            let settled = ScalarExpr::Input {
                name: PayInput::Settled,
            };
            let strike = ScalarExpr::Input {
                name: PayInput::Param { at: 0 },
            };
            let whole = ScalarExpr::Input {
                name: PayInput::Param { at: 1 },
            };
            let zero = ScalarExpr::Const { value: Q::zero() };
            let (left, right, order) = match self {
                Self::Greater => (strike, settled, Order::Less),
                Self::AtLeast => (strike, settled, Order::AtMost),
                Self::Less => (settled, strike, Order::Less),
                Self::AtMost => (settled, strike, Order::AtMost),
            };
            let (holds, fails) = if yes { (whole, zero) } else { (zero, whole) };
            order.select(left, right, holds, fails)
        };
        let name = match self {
            Self::Greater => b"greater".as_slice(),
            Self::AtLeast => b"at least",
            Self::Less => b"less",
            Self::AtMost => b"at most",
        };
        FormWritten {
            name: Text::from_bytes(name),
            yes: side(true),
            no: side(false),
        }
    }
}

/// The addressed condition and numeric operand in the publisher's description. Its amount and
/// direction agree with the separately typed listing parameters.
pub struct Threshold {
    pub predicate: Passage,
    pub operand: Passage,
    pub comparison: Comparison,
    pub strike: Q,
    pub whole: Q,
}

/// Text binding the left operand and the subject's qualification. Same spelling brings two
/// expressions into one inquiry. Whether the governing bases give them the same value is open.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Coordinate {
    subject: String,
    before_number: String,
    after_number: String,
}

struct Clause<'a> {
    subject: &'a str,
    before_number: &'a str,
    after_number: &'a str,
    comparison: Comparison,
    strike: Q,
    predicate: Range<usize>,
    operand: Range<usize>,
}

const COMPARISONS: &[(&str, Comparison)] = &[
    (" greater than or equal to ", Comparison::AtLeast),
    (" less than or equal to ", Comparison::AtMost),
    (" at or above ", Comparison::AtLeast),
    (" at or below ", Comparison::AtMost),
    (" no less than ", Comparison::AtLeast),
    (" no more than ", Comparison::AtMost),
    (" at least ", Comparison::AtLeast),
    (" at most ", Comparison::AtMost),
    (" more than ", Comparison::Greater),
    (" greater than ", Comparison::Greater),
    (" less than ", Comparison::Less),
    (" above ", Comparison::Greater),
    (" below ", Comparison::Less),
    (" exceeds ", Comparison::Greater),
];

fn strip_head<'a>(text: &'a str, head: &str) -> Option<&'a str> {
    let bytes = text.as_bytes();
    let hb = head.as_bytes();
    if bytes.len() >= hb.len() && &bytes[..hb.len()] == hb {
        text.get(hb.len()..)
    } else {
        None
    }
}

fn strip_tail<'a>(text: &'a str, tail: &str) -> Option<&'a str> {
    let bytes = text.as_bytes();
    let tb = tail.as_bytes();
    if bytes.len() >= tb.len() && &bytes[bytes.len() - tb.len()..] == tb {
        text.get(..bytes.len() - tb.len())
    } else {
        None
    }
}

fn locate_subslice(haystack: &str, needle: &str) -> Option<usize> {
    let hb = haystack.as_bytes();
    let nb = needle.as_bytes();
    if nb.is_empty() {
        return Some(0);
    }
    if nb.len() > hb.len() {
        return None;
    }
    hb.windows(nb.len()).position(|w| w == nb)
}

fn clause(text: &str) -> Option<Clause<'_>> {
    const IF: &str = "If ";
    let after_if = strip_head(text, IF)?;
    let condition = strip_tail(after_if, ", then the market resolves to Yes.")?;
    let (at, words, comparison) = COMPARISONS
        .iter()
        .filter_map(|(words, comparison)| {
            Some((locate_subslice(condition, words)?, *words, *comparison))
        })
        .min_by_key(|(at, _, _)| *at)?;
    let subject = condition.get(..at)?.trim_end();
    let after_comparison = at + words.len();
    let body = condition.get(after_comparison..)?;
    let (before_number, written) = match strip_head(body, "$") {
        Some(number) => ("$", number),
        None => ("", body),
    };
    let length = written
        .bytes()
        .take_while(|byte| byte.is_ascii_digit() || matches!(byte, b'.' | b'-' | b'+'))
        .count();
    let written_number = written.get(..length)?;
    let after_number = written.get(length..)?;
    let continuation = match strip_head(after_number, "%") {
        Some(rest) => rest,
        None => after_number,
    };
    let starts_delimiter = matches!(continuation.as_bytes().first(), Some(b' ' | b'('));
    if subject.is_empty()
        || (!starts_delimiter && !continuation.is_empty())
        || COMPARISONS
            .iter()
            .any(|(words, _)| locate_subslice(after_number, words).is_some())
        || locate_subslice(continuation, ", and ").is_some()
        || locate_subslice(continuation, ", or ").is_some()
    {
        return None;
    }
    let operand_start = IF.len() + after_comparison + before_number.len();
    Some(Clause {
        subject,
        before_number,
        after_number,
        comparison,
        strike: decimal::read(written_number.as_bytes(), Exponents::None)?,
        predicate: IF.len()..IF.len() + condition.len(),
        operand: operand_start..operand_start + length,
    })
}

fn term<'a>(book: &'a Rulebook<'_>, field: &[u8]) -> Option<&'a ParamValue> {
    book.listing
        .params
        .iter()
        .find(|param| {
            let id = param.quantity.id();
            id.registry() == b"term" && id.code() == field
        })
        .map(|param| &param.value)
}

fn quantity<'a>(book: &'a Rulebook<'_>, field: &[u8], registry: &[u8]) -> Option<&'a [u8]> {
    let ParamValue::Quantity { quantity } = term(book, field)? else {
        return None;
    };
    let id = quantity.id();
    (id.registry() == registry).then(|| id.code())
}

fn threshold(book: &Rulebook<'_>, scope: &Closure<'_>) -> Option<(Coordinate, Threshold)> {
    if book.listing.agreement.id().registry() != b"kalshi market"
        || quantity(book, b"market type", b"kalshi market type")? != b"binary"
        || quantity(book, b"settlement bounds", b"kalshi settlement bounds")? != b"default"
    {
        return None;
    }
    let comparison =
        Comparison::by_kalshi_strike(quantity(book, b"strike type", b"kalshi strike type")?)?;
    let ParamValue::Scalar { value: strike } = term(book, comparison.strike_term())? else {
        return None;
    };
    let ParamValue::Scalar { value: whole } = term(book, b"notional value")? else {
        return None;
    };
    let ParamValue::Inline { source, text } = term(book, b"primary rules")? else {
        return None;
    };
    let doc = scope
        .documents
        .iter()
        .find(|doc| &doc.version().source == source && doc.bytes() == text.bytes())?;
    let Ok(doc_text) = std::str::from_utf8(doc.bytes()) else {
        return None;
    };
    let parsed = clause(doc_text)?;
    if parsed.comparison != comparison
        || &parsed.strike != strike
        || whole.compare(&Q::zero()) != Cmp::Greater
    {
        return None;
    }
    let coordinate = Coordinate {
        subject: parsed.subject.to_owned(),
        before_number: parsed.before_number.to_owned(),
        after_number: parsed.after_number.to_owned(),
    };
    let Ok(predicate) = doc.passage(parsed.predicate) else {
        return None;
    };
    let Ok(operand) = doc.passage(parsed.operand) else {
        return None;
    };
    let threshold = Threshold {
        predicate,
        operand,
        comparison,
        strike: strike.clone(),
        whole: whole.clone(),
    };
    Some((coordinate, threshold))
}

pub struct ListingRule {
    pub listing: ListingEvidence,
    pub threshold: Threshold,
    pub sources_owed: Vec<Source>,
    pub sources_disputed: Vec<Source>,
    pub served: Vec<SourceEvidence>,
    pub unread: Vec<SourceVersion>,
}

/// An inquiry over the listings whose conditions name a common comparison coordinate. Each
/// cash cell is conditional on their ordinary forms applying to one value in that interval.
pub struct SharedValue {
    pub listings: Vec<ListingRule>,
    /// For each listing in order, the YES holding followed by the NO holding.
    pub cash: Option<Vec<Cell>>,
}

impl SharedValue {
    /// Joint support of two ordinary YES predicates under the shared-value condition, on Q.
    pub fn support(&self, a: usize, b: usize) -> Option<Support> {
        let truth = |cell: &Cell, index: usize| {
            let Paid::Exact { value } = cell.paid.get(index.checked_mul(2)?)? else {
                return None;
            };
            Some(*value != Q::zero())
        };
        let cells = self
            .cash
            .as_ref()?
            .iter()
            .map(|cell| Some(relation::Cell::of(truth(cell, a)?, truth(cell, b)?)))
            .collect::<Option<Vec<_>>>()?;
        Some(Support::of(cells))
    }
}

pub struct Compiled {
    pub cut: Mag,
    pub declarations: usize,
    pub shared_values: Vec<SharedValue>,
    pub supplied_documents: Vec<StructuredSource>,
}

/// The publisher's structure in the exact version at this cut. A partial read of the body
/// leaves the document's semantic and reference dependencies open.
pub struct StructuredSource {
    pub version: SourceVersion,
    pub sections: Result<Vec<Section>, String>,
}

fn citation(passage: &Passage) -> Citation {
    let id = passage.version.source.id();
    Citation {
        source: Code {
            registry: Text::from_bytes(id.registry()),
            code: Text::from_bytes(id.code()),
        },
        version: passage.version.digest.clone(),
        span: passage.span.clone(),
    }
}

fn binary_product(passages: Vec<Citation>) -> ProductWritten {
    ProductWritten {
        product: Code {
            registry: Text::from_bytes(b"kalshi market type"),
            code: Text::from_bytes(b"binary"),
        },
        params: vec![
            Text::from_bytes(b"strike"),
            Text::from_bytes(b"notional value"),
        ],
        constants: Vec::new(),
        asset: Code {
            registry: Text::from_bytes(b"asset"),
            code: Text::from_bytes(b"USD"),
        },
        bases: Vec::new(),
        forms: [
            Comparison::Greater,
            Comparison::AtLeast,
            Comparison::Less,
            Comparison::AtMost,
        ]
        .into_iter()
        .map(Comparison::form)
        .collect(),
        passages,
    }
}

/// The program this reader gives one listing, for the settlement instrument.
pub fn listing_program(book: &Rulebook<'_>, scope: &Closure<'_>) -> Option<ListingProgram> {
    let (_, threshold) = threshold(book, scope)?;
    Some(ListingProgram {
        product: binary_product(vec![citation(&threshold.predicate)]),
        form: threshold.comparison.form_index(),
        said: vec![
            Said::Number {
                value: threshold.strike,
            },
            Said::Number {
                value: threshold.whole,
            },
        ],
    })
}

fn shared_cash(listings: &[ListingRule]) -> Option<Vec<Cell>> {
    let product = binary_product(
        listings
            .iter()
            .map(|rule| citation(&rule.threshold.predicate))
            .collect(),
    );
    let positions: Vec<_> = listings
        .iter()
        .flat_map(|rule| {
            let id = rule.listing.listing.id();
            [Held::Yes, Held::No].map(|held| Position {
                listing: Code {
                    registry: Text::from_bytes(id.registry()),
                    code: Text::from_bytes(id.code()),
                },
                product: 0,
                form: rule.threshold.comparison.form_index(),
                held,
                said: vec![
                    Said::Number {
                        value: rule.threshold.strike.clone(),
                    },
                    Said::Number {
                        value: rule.threshold.whole.clone(),
                    },
                ],
            })
        })
        .collect();
    payout::on_shared_value(&[product], &positions)
}

impl Compiled {
    /// Compile the comparisons present in the same declared universe the desk trades.
    pub fn at(view: &View, corpus: &Corpus) -> Self {
        let mut declarations = 0;
        let mut groups = BTreeMap::<Coordinate, Vec<ListingRule>>::new();
        let mut documents = BTreeMap::new();
        for book in Rulebook::listings(view) {
            declarations += 1;
            let scope = book.close(corpus);
            for source in &scope.served {
                let Ok(document) = scope.document(&source.version) else {
                    continue;
                };
                let id = source.version.source.id();
                let key = (
                    id.registry().to_vec(),
                    id.code().to_vec(),
                    source.version.digest.bytes().to_vec(),
                );
                documents.entry(key).or_insert_with(|| StructuredSource {
                    version: source.version.clone(),
                    sections: document
                        .sections()
                        .map(<[Section]>::to_vec)
                        .map_err(ToString::to_string),
                });
            }
            if let Some((coordinate, threshold)) = threshold(&book, &scope) {
                let unread = scope
                    .unread
                    .iter()
                    .map(|doc| doc.version().clone())
                    .collect();
                let served = scope.served;
                let sources_owed = scope.owed;
                let sources_disputed = scope.disputed;
                groups.entry(coordinate).or_default().push(ListingRule {
                    listing: ListingEvidence {
                        listing: book.listing.agreement,
                        records: book.listing.records,
                        obligations: book.listing.obligations,
                    },
                    threshold,
                    sources_owed,
                    sources_disputed,
                    served,
                    unread,
                });
            }
        }
        let shared_values = groups
            .into_values()
            .map(|listings| {
                let cash = shared_cash(&listings);
                SharedValue { listings, cash }
            })
            .collect();
        Compiled {
            cut: view.cut(),
            declarations,
            shared_values,
            supplied_documents: documents.into_values().collect(),
        }
    }
}
