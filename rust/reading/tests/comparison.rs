//! A residual is formed from a cited local operator site, never from a payout menu.

use codec::declared_frame;
use exact::amount::ScalarExpr;
use exact::num::Q;
use exact::payout::{self, FormWritten, PayInput, ProductWritten};
use exact::schema::{Code, ParamValue};
use exact::text::Text;
use reading::comparison::{Cell, Established};
use reading::corpus::{Corpus, Document};
use reading::prefill::{
    comparison, ComparisonFault, ComparisonRead, ComparisonSite, Deployment, COMPARISON,
};
use reading::source_text::{PassageText, SourceText};
use view::Event;

const PAGE: &[u8] = include_bytes!("fixtures/kalshi_settled_markets.json");

fn code(registry: &[u8], value: &[u8]) -> Code {
    Code {
        registry: Text::from_bytes(registry),
        code: Text::from_bytes(value),
    }
}

#[test]
fn only_the_unresolved_ordering_cells_are_asked() {
    let events = declared_frame("kalshi", "rest/markets", "", 0, PAGE).expect("venue records");
    let document = events
        .iter()
        .find_map(|event| {
            let Event::ListingDeclared {
                listing, params, ..
            } = event
            else {
                return None;
            };
            if listing.id().code() != b"KXETHD-26DEC0822-T1854.99" {
                return None;
            }
            params.iter().find_map(|param| {
                let ParamValue::Inline { source, .. } = &param.value else {
                    return None;
                };
                if source.id().registry() != b"kalshi rules_primary" {
                    return None;
                }
                Document::inline(&param.value)
            })
        })
        .expect("real ETH comparison");
    let source = document.version().source.clone();
    let mut corpus = Corpus::default();
    corpus
        .file(document, Vec::new())
        .expect("file the local comparison passage");
    let scope = corpus.close(&[source]);
    let doc = scope.documents[0];
    let text = SourceText::read(doc).expect("read ETH comparison");
    let complete = text
        .cite(1, 0..doc.bytes().len())
        .expect("entire local comparison");
    let operand = |quoted: &str| -> PassageText {
        let at = doc
            .bytes()
            .windows(quoted.len())
            .position(|span| span == quoted.as_bytes())
            .expect("verbatim operand");
        text.subpassage(&complete, at..at + quoted.len())
            .expect("operand address")
    };
    let mut site = ComparisonSite {
        cut: 0,
        clause: complete.clone(),
        first: operand("the simple average of the sixty seconds of CF Benchmarks' Ethereum Real-Time Index (ERTI) before 10 PM EST"),
        second: operand("1854.99"),
        when: Vec::new(), bindings: Vec::new(), governing: Vec::new(),
        // Hand-annotated premises on a real clause. Omit the equality consequence as a control
        // for question construction, not as a claim that the ordinary rule is ambiguous.
        established: vec![
            Established { cell: Cell::Less, holds: false, by: complete.clone() },
            Established { cell: Cell::Greater, holds: true, by: complete.clone() },
        ],
    };
    let deployment = || Deployment {
        requested: "groundhog".to_owned(),
        model: "groundhog".to_owned(),
        version: "comparison-fixture".to_owned(),
    };
    let ComparisonRead::Residual(question) =
        comparison(deployment(), &scope, &site).expect("comparison")
    else {
        panic!("equality still needs a judgment");
    };
    let criteria = question.request()["questions"][COMPARISON]["criteria"]
        .as_object()
        .expect("complete criteria");
    assert_eq!(criteria.len(), 2);
    assert!(criteria.contains_key("effect_4") && criteria.contains_key("effect_6"));
    let state = question.request()["state"].as_str().expect("cited state");
    let archived = std::str::from_utf8(doc.bytes()).expect("primary rules");
    let expected = format!(concat!(
        "Operative comparison clause\n{0}\n\n",
        "First operand\nthe simple average of the sixty seconds of CF Benchmarks' Ethereum Real-Time Index (ERTI) before 10 PM EST\n\n",
        "Second operand\n1854.99\n\n",
        "Established: when the first value is below the second, the comparison is false. Source:\n{0}\n\n",
        "Established: when the first value is above the second, the comparison holds. Source:\n{0}\n\n",
    ), archived);
    assert_eq!(
        state, expected,
        "predictive state contains only the cited comparison and its grounds"
    );
    site.cut = 1;
    let ComparisonRead::Residual(later) =
        comparison(deployment(), &scope, &site).expect("comparison at next cut")
    else {
        panic!("still unresolved");
    };
    assert_ne!(later.digest(), question.digest());

    site.established.push(Established {
        cell: Cell::Equal,
        holds: false,
        by: complete.clone(),
    });
    let ComparisonRead::Determined(effect) =
        comparison(deployment(), &scope, &site).expect("comparison")
    else {
        panic!("a determined operator issues no question");
    };
    let literal = |value| ScalarExpr::Const { value };
    let yes = effect.select(
        ScalarExpr::Input {
            name: PayInput::Settled,
        },
        literal(Q::from_u64(7)),
        literal(Q::one()),
        literal(Q::zero()),
    );
    let product = ProductWritten {
        product: code(b"fixture", b"comparison"),
        params: Vec::new(),
        constants: Vec::new(),
        asset: code(b"asset", b"USD"),
        bases: Vec::new(),
        forms: vec![FormWritten {
            name: Text::from_bytes(b"above"),
            yes,
            no: literal(Q::zero()),
        }],
        passages: Vec::new(),
    };
    for (x, expected) in [(6, 0), (7, 0), (8, 1)] {
        assert!(
            payout::pays(&product, 0, &[], &Q::from_u64(x))
                .expect("exact effect")
                .yes
                == Q::from_u64(expected)
        );
    }
    site.established.push(Established {
        cell: Cell::Equal,
        holds: true,
        by: complete,
    });
    assert!(matches!(
        comparison(deployment(), &scope, &site),
        Err(ComparisonFault::Conflict(_))
    ));
}
