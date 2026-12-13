//! Lower a hand-annotated clause from a recorded market. The annotation is a lowering oracle,
//! not a claim that the reader can infer the annotation itself.

use codec::declared_frame;
use exact::decimal::{self, Exponents};
use exact::num::Q;
use exact::payout::{self, PayInput, ProductWritten};
use exact::schema::{Code, Passage};
use exact::text::Text;
use reading::clause::{Amount, CashClause, CitedForm, Effect, Fault, Order};
use reading::corpus::{Corpus, DocumentError, Rulebook};
use view::{Stamp, View};

// Kalshi GET /markets?status=settled, kalshi_settled/p000145.json.gz, market KXDOGE-26DEC0908-B0.022.
const PAGE: &[u8] = include_bytes!("fixtures/kalshi_settled_interval.json");

fn number(text: &[u8]) -> Q {
    decimal::read(text, Exponents::None).expect("verbatim decimal")
}

fn literal(value: Q) -> Amount {
    Amount::Const { value }
}

fn interval(passage: &Passage, lo: Q, hi: Q, inside: Q, outside: Q) -> CashClause {
    let cash = |value| CashClause {
        passages: vec![passage.clone()],
        effect: Effect::Amount(literal(value)),
    };
    let settled = || Amount::Input {
        name: PayInput::Settled,
    };
    CashClause {
        passages: vec![passage.clone()],
        effect: Effect::Compare {
            order: Order::AtMost,
            left: literal(lo),
            right: settled(),
            holds: Box::new(CashClause {
                passages: vec![passage.clone()],
                effect: Effect::Compare {
                    order: Order::AtMost,
                    left: settled(),
                    right: literal(hi),
                    holds: Box::new(cash(inside)),
                    fails: Box::new(cash(outside.clone())),
                },
            }),
            fails: Box::new(cash(outside)),
        },
    }
}

#[test]
fn a_cited_closed_interval_preserves_both_boundaries_and_reproduces_the_recorded_payout() {
    let mut view = View::new();
    for (seq, event) in declared_frame("kalshi", "rest/markets", "", 0, PAGE)
        .expect("recorded market")
        .iter()
        .enumerate()
    {
        view.apply(
            u64::try_from(seq).expect("record number"),
            Stamp {
                wall_ns: 0,
                monotonic_ns: 0,
            },
            event,
        );
    }
    let book = Rulebook::listings(&view).next().expect("recorded listing");
    let fix = view
        .payout_fix(&book.listing.agreement)
        .expect("recorded fix");
    let stated = fix
        .stated_underlying
        .as_ref()
        .and_then(|s| s.value.as_ref())
        .expect("recorded value");
    let corpus = Corpus::default();
    let scope = book.close(&corpus);
    let doc = scope
        .documents
        .iter()
        .find(|doc| doc.version().source.id().registry() == b"kalshi rules_primary")
        .expect("recorded primary rule");
    let passage = doc.passage(0..doc.bytes().len()).expect("rule passage");
    let lo = number(b"0.0200000");
    let hi = number(b"0.0249999");
    let yes = || interval(&passage, lo.clone(), hi.clone(), Q::one(), Q::zero());
    let no = || interval(&passage, lo.clone(), hi.clone(), Q::zero(), Q::one());
    let name = || Text::from_bytes(b"closed interval");
    let Ok(lowered) = CitedForm::lower(&scope, name(), yes(), no()) else {
        panic!("the cited interval lowers");
    };
    assert_eq!(lowered.citations.len(), 1, "both sides cite the same rule");
    let product = ProductWritten {
        product: Code {
            registry: Text::from_bytes(b"test"),
            code: Text::from_bytes(b"recorded interval"),
        },
        params: Vec::new(),
        constants: Vec::new(),
        asset: Code {
            registry: Text::from_bytes(b"asset"),
            code: Text::from_bytes(b"USD"),
        },
        bases: Vec::new(),
        forms: vec![lowered.form],
        passages: lowered.citations,
    };
    let pays = |value: &Q| payout::pays(&product, 0, &[], value).expect("exact evaluation");
    assert!(pays(stated).yes == fix.value);
    for value in [&lo, &hi] {
        let sides = pays(value);
        assert!(sides.yes == Q::one() && sides.no.is_zero());
    }
    for value in [number(b"0.0199999"), number(b"0.0250000")] {
        let sides = pays(&value);
        assert!(sides.yes.is_zero() && sides.no == Q::one());
    }

    let mut uncited = yes();
    uncited.passages.clear();
    assert!(matches!(
        CitedForm::lower(&scope, name(), uncited, no()),
        Err(Fault::Uncited)
    ));
    let mut other_version = yes();
    other_version.passages[0].version.digest = scope
        .documents
        .iter()
        .find(|other| other.version().digest != doc.version().digest)
        .expect("another archived text")
        .version()
        .digest
        .clone();
    assert!(matches!(
        CitedForm::lower(&scope, name(), other_version, no()),
        Err(Fault::Passage(DocumentError::Version))
    ));
}
