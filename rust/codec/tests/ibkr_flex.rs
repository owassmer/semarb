//! Original, publicly redacted issuer XML: the account holder reported that an importer
//! replaced the native USD units with the account's EUR base currency. Its original report
//! and publication receipt are retained together; it supplies no user-account admission.

use exact::unit::Dimension;
use view::{Event, KeeperStatement, StatementNodeKind, View};

const ORIGINAL: &[u8] =
    include_bytes!("../../../rows/evidence/fixtures/ibkr/flex/public_mixed_currency.xml");
const SBE: &[u8] = include_bytes!(
    "../../../rows/evidence/sources/bc790e3162b8c29ab730aa688764f49991d0e0bdefc707d7adaf42b2e81e4a16.xml"
);

fn decode(bytes: &[u8]) -> Vec<Event> {
    codec::decode_frame(
        "ibkr",
        codec::ibkr_flex::CHANNEL,
        "delivery-alias",
        0,
        bytes,
    )
    .expect("original Flex XML")
}

fn statement(events: &[Event]) -> &KeeperStatement {
    events
        .iter()
        .find_map(|event| {
            if let Event::AccountStatement { statement, .. } = event {
                Some(statement.as_ref())
            } else {
                None
            }
        })
        .expect("native statement")
}

fn changed(from: &str, to: &str) -> Vec<u8> {
    let original = std::str::from_utf8(ORIGINAL).expect("original UTF-8");
    assert!(
        original.split_once(from).is_some(),
        "mutation must touch the original source"
    );
    original.replacen(from, to, 1).into_bytes()
}

#[test]
fn original_native_units_report_scope_and_other_sections_survive_import() {
    let events = decode(ORIGINAL);
    let report = statement(&events);
    assert_eq!(report.query_name.as_deref(), Some("PortfolioPerformance"));
    assert_eq!(report.report_type.as_deref(), Some("AF"));
    assert_eq!(report.from_date.as_deref(), Some("20240704"));
    assert_eq!(report.to_date.as_deref(), Some("20250703"));
    assert_eq!(report.account.id().code(), b"REDACTED");
    assert!(report.environment.is_none());
    let generated = report.generated_at.as_ref().expect("native written clock");
    assert_eq!(generated.written, "20250704;065224 EDT");
    assert!(
        generated.instant.is_none(),
        "a timezone abbreviation is not guessed as UTC"
    );
    let rows: Vec<_> = report.rows().expect("source-bound index").collect();
    let count = |name: &str| {
        rows.iter()
            .filter(|(_, row)| row.name().is_some_and(|n| n.local == name))
            .count()
    };
    assert_eq!(count("Trade"), 18);
    assert_eq!(count("CashTransaction"), 15);
    assert_eq!(
        count("CorporateAction"),
        1,
        "noncash sections cannot disappear"
    );
    let (cash_node, cash) = rows
        .iter()
        .find(|(_, row)| row.name().is_some_and(|n| n.local == "CashTransaction"))
        .expect("native cash movement");
    assert_eq!(cash.attribute("currency"), Some("USD"));
    assert_eq!(cash.attribute("amount"), Some("-4.73"));
    assert_eq!(cash.attribute("fxRateToBase"), Some("0.88379"));
    let amount = report
        .quantities
        .iter()
        .find(|quantity| quantity.node == *cash_node && quantity.attribute == "amount")
        .expect("explicit native unit");
    assert!(
        matches!(amount.unit.numerator(), Dimension::Asset { asset } if asset == &codec::num::asset("USD"))
    );
    assert!(
        amount.value
            == codec::num::parse_q_str("control", "Flex", "amount", "-4.73")
                .expect("native decimal")
    );
    assert!(!report.quantities.is_empty());
    for quantity in &report.quantities {
        let row = &report.nodes[quantity.node];
        assert!(row.attribute(&quantity.attribute).is_some());
        if quantity.attribute == "ibCommission" {
            let currency = row
                .attribute("ibCommissionCurrency")
                .expect("commission's own currency");
            assert!(
                matches!(quantity.unit.numerator(), Dimension::Asset { asset } if asset == &codec::num::asset(currency))
            );
        }
    }
    let mut view = View::new();
    for event in &events {
        assert!(event.is_permanent());
        view.apply(
            7,
            view::Stamp {
                wall_ns: 11,
                monotonic_ns: 13,
            },
            event,
        );
    }
    assert!(
        view.accounts().values().all(|ledger| ledger.attested_cut.is_none()
            && ledger.active_inception_completion.is_none()),
        "historical rows cannot become an ambient current cash balance"
    );
    assert!(
        view.all_account_positions().is_empty(),
        "a custom report does not establish current complete inventory"
    );
    assert_eq!(view.account_statements("ibkr", "REDACTED").count(), 1);
    assert_eq!(view.account_statements("ibkr", "delivery-alias").count(), 0);
    assert_eq!(
        view.retained_source(&report.source)
            .expect("original source")
            .bytes(),
        ORIGINAL
    );
    assert!(!codec::frame_is_rolling_market_data(
        "ibkr",
        codec::ibkr_flex::CHANNEL,
        "delivery-alias",
        0,
        ORIGINAL
    ));
}

#[test]
fn original_byte_spans_cover_exact_native_elements_and_namespace_schema() {
    for bytes in [ORIGINAL, SBE] {
        let nodes = codec::ibkr_flex::parse_xml(bytes).expect("original XML");
        for node in nodes.iter() {
            let raw = bytes
                .get(node.span.start..node.span.end)
                .expect("span is inside original bytes");
            assert!(!raw.is_empty());
            if let Some(parent) = node.parent {
                let parent = &nodes[parent];
                assert!(node.span.start >= parent.span.start && node.span.end <= parent.span.end);
            }
            if let StatementNodeKind::Element { name, .. } = &node.kind {
                assert_eq!(
                    raw.first(),
                    Some(&b'<'),
                    "{} at {}..{}",
                    name.local,
                    node.span.start,
                    node.span.end
                );
                assert_eq!(raw.last(), Some(&b'>'));
                if raw.get(raw.len() - 2..) != Some(b"/>") {
                    let closing = match &name.prefix {
                        Some(prefix) => format!("</{prefix}:{}>", name.local),
                        None => format!("</{}>", name.local),
                    };
                    let closing_start = raw.len().checked_sub(closing.len())
                        .expect("the original element contains its complete closing tag");
                    assert_eq!(&raw[closing_start..], closing.as_bytes());
                }
            }
        }
    }
    let native = codec::ibkr_flex::parse_xml(SBE).expect("native published schema");
    assert!(
        native
            .iter()
            .any(|node| node.name().is_some_and(|name| name.namespace.is_some()))
    );
    assert!(
        native
            .iter()
            .any(|node| matches!(node.kind, StatementNodeKind::Declaration { .. }))
    );
    assert!(
        codec::ibkr_flex::decode("", SBE).is_err(),
        "a published XML schema is not an account report"
    );
}

#[test]
fn revisions_retain_both_originals_and_redelivery_does_not_move_the_cut() {
    let original = decode(ORIGINAL);
    let modified = decode(&changed("amount=\"-4.73\"", "amount=\"-4.74\""));
    assert!(statement(&original).source != statement(&modified).source);
    let mut view = View::new();
    for (cut, events) in [(3, &original), (9, &original), (12, &modified)] {
        for event in events {
            view.apply(
                cut,
                view::Stamp {
                    wall_ns: cut,
                    monotonic_ns: cut,
                },
                event,
            );
        }
    }
    let revisions: Vec<_> = view.account_statements("ibkr", "REDACTED").collect();
    assert_eq!(revisions.len(), 2);
    assert_eq!(revisions[0].cut, 3);
    assert_eq!(revisions[1].cut, 12);
    assert!(view.accounts().values().all(|ledger| ledger.attested_cut.is_none()
        && ledger.active_inception_completion.is_none()));
}

#[test]
fn malformed_count_truncated_source_and_omitted_account_do_not_acquire_scope() {
    for altered in [
        changed("count=\"1\"", "count=\"2\""),
        changed(" accountId=\"REDACTED\"", ""),
        changed("</FlexQueryResponse>", ""),
    ] {
        assert!(codec::ibkr_flex::decode("delivery-alias", &altered).is_err());
    }
    for native in ["U123456", "DU123456"] {
        let events = decode(&changed(
            "accountId=\"REDACTED\"",
            &format!("accountId=\"{native}\""),
        ));
        assert!(
            statement(&events).environment.is_none(),
            "an account prefix is not an environment attestation"
        );
    }
    let no_unit = decode(&changed(
        "<CashTransaction model=\"\" currency=\"USD\" fxRateToBase=\"0.88379\"",
        "<CashTransaction model=\"\" fxRateToBase=\"0.88379\"",
    ));
    let report = statement(&no_unit);
    let (node, row) = report
        .rows()
        .expect("source rows")
        .find(|(_, row)| row.attribute("amount") == Some("-4.73"))
        .expect("native cash row remains present");
    assert_eq!(row.attribute("currency"), None);
    assert!(
        !report
            .quantities
            .iter()
            .any(|quantity| quantity.node == node && quantity.attribute == "amount"),
        "missing USD cannot inherit EUR from the account base currency"
    );
}

#[test]
fn unicode_and_crlf_preserve_original_byte_offsets() {
    let original = std::str::from_utf8(ORIGINAL).expect("original UTF-8");
    let modified = original
        .replacen("PortfolioPerformance", "Révision δ", 1)
        .replacen(
            "<Trades>",
            "<!--annotation α--><?viewer original?><![CDATA[<uninterpreted>]]><Trades>",
            1,
        )
        .replace('\n', "\r\n");
    let events = decode(modified.as_bytes());
    let report = statement(&events);
    assert_eq!(report.query_name.as_deref(), Some("Révision δ"));
    assert!(report.nodes.iter().any(
        |node| matches!(&node.kind, StatementNodeKind::Comment(value) if value == "annotation α")
    ));
    assert!(report.nodes.iter().any(
        |node| matches!(&node.kind, StatementNodeKind::CData(value) if value == "<uninterpreted>")
    ));
    assert!(report.nodes.iter().any(|node| matches!(&node.kind, StatementNodeKind::ProcessingInstruction { name, .. } if name == "viewer")));
    for node in report.nodes.iter().filter(|node| node.name().is_some()) {
        let raw = &modified.as_bytes()[node.span.start..node.span.end];
        assert_eq!(raw.first(), Some(&b'<'));
        assert_eq!(raw.last(), Some(&b'>'));
    }
}
