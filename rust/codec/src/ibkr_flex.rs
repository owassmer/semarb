//! IBKR's original Flex XML reports. The XML parser retains every source element and
//! original byte span; the report does not acquire inception or live-account scope on import.

use std::collections::BTreeSet;
use std::sync::Arc;

use exact::name::{Agreement, Asset, Scoped};
use exact::num::PosQ;
use exact::unit::{Denominator, Dimension, UnitSpec};
use view::{
    Event, KeeperStatement, StatementAttribute, StatementClock, StatementName, StatementNode,
    StatementNodeKind, StatementQuantity, StatementSpan,
};
use xml::reader::{EventReader, ParserConfig, XmlEvent};

use crate::DecodeError;

const ORIGIN: &str = "ibkr";
pub const CHANNEL: &str = "flex/statement";

fn error(detail: impl Into<String>) -> DecodeError {
    DecodeError::new(ORIGIN, CHANNEL, detail)
}

fn name(value: xml::name::OwnedName) -> StatementName {
    StatementName {
        local: value.local_name,
        prefix: value.prefix,
        namespace: value.namespace,
    }
}

/// This locates the end of an already parsed lexical token; it does not interpret XML.
fn token_end(bytes: &[u8], start: usize, terminator: &[u8]) -> Result<usize, DecodeError> {
    let tail = bytes
        .get(start..)
        .ok_or_else(|| error("XML token starts outside its source"))?;
    tail.windows(terminator.len())
        .position(|part| part == terminator)
        .and_then(|offset| start.checked_add(offset)?.checked_add(terminator.len()))
        .ok_or_else(|| error("XML token has no original closing delimiter"))
}

fn tag_end(bytes: &[u8], start: usize) -> Result<usize, DecodeError> {
    let mut quote = None;
    for (offset, byte) in bytes
        .get(start..)
        .ok_or_else(|| error("XML tag is outside source"))?
        .iter()
        .enumerate()
    {
        match (quote, *byte) {
            (None, b'\'' | b'"') => quote = Some(*byte),
            (Some(active), found) if active == found => quote = None,
            (None, b'>') => {
                return start
                    .checked_add(offset)
                    .and_then(|end| end.checked_add(1))
                    .ok_or_else(|| error("XML tag offset overflow"));
            }
            (None | Some(_), _) => {}
        }
    }
    Err(error("XML tag has no original closing delimiter"))
}

fn text_end(bytes: &[u8], start: usize) -> Result<usize, DecodeError> {
    let offset = bytes
        .get(start..)
        .ok_or_else(|| error("Flex text is outside source"))?
        .iter()
        .position(|byte| *byte == b'<');
    match offset {
        Some(offset) => start
            .checked_add(offset)
            .ok_or_else(|| error("XML text offset overflow")),
        None => Ok(bytes.len()),
    }
}

/// Lossless source indexing shared by the report decoder and original-document controls.
pub fn parse_xml(payload: &[u8]) -> Result<Arc<[StatementNode]>, DecodeError> {
    std::str::from_utf8(payload).map_err(|_| error("Flex source is not UTF-8"))?;
    let mut reader = EventReader::new_with_config(
        payload,
        ParserConfig::new()
            .ignore_comments(false)
            .ignore_root_level_whitespace(false)
            .coalesce_characters(true)
            .cdata_to_characters(false)
            .trim_whitespace(false),
    );
    let mut nodes: Vec<StatementNode> = Vec::new();
    let mut stack: Vec<usize> = Vec::new();
    // Diagnostic line/column positions do not promise lexical starts for deferred events.
    // Every retained event consumes its actual raw token in order; an empty-element end
    // consumes no second token. UTF-8 and CRLF offsets consequently stay byte exact.
    let mut cursor = if payload.get(..3) == Some(b"\xef\xbb\xbf") {
        3
    } else {
        0
    };
    loop {
        let event = reader
            .next()
            .map_err(|failure| error(format!("invalid Flex XML: {failure}")))?;
        if reader.doctype().is_some() {
            return Err(error(
                "Flex statement must not contain an external or internal document type",
            ));
        }
        let start = cursor;
        let parent = stack.last().copied();
        let (kind, end, opens) = match event {
            XmlEvent::StartDocument {
                version,
                encoding,
                standalone,
            } => {
                if !encoding.eq_ignore_ascii_case("UTF-8")
                    && !encoding.eq_ignore_ascii_case("US-ASCII")
                {
                    return Err(error(
                        "Flex XML encoding does not match retained UTF-8 bytes",
                    ));
                }
                // xml-rs emits a default declaration even when none was in the source.
                if !payload.get(start..).is_some_and(|tail| {
                    tail.get(..5) == Some(b"<?xml")
                        && tail.get(5).is_some_and(u8::is_ascii_whitespace)
                }) {
                    continue;
                }
                (
                    StatementNodeKind::Declaration {
                        version: version.to_string(),
                        encoding,
                        standalone,
                    },
                    token_end(payload, start, b"?>")?,
                    false,
                )
            }
            XmlEvent::EndDocument => {
                if !stack.is_empty() {
                    return Err(error("Flex XML ended inside an element"));
                }
                if cursor != payload.len() {
                    let tail = payload
                        .get(cursor..)
                        .ok_or_else(|| error("Flex XML cursor is outside its source"))?;
                    if !tail
                        .iter()
                        .all(|byte| matches!(byte, b' ' | b'\t' | b'\r' | b'\n'))
                    {
                        return Err(error(
                            "Flex XML parser did not bind every original lexical token",
                        ));
                    }
                    // xml-rs does not emit a final root-level whitespace buffer at EOF.
                    // Keep those exact original bytes as the same XML whitespace category.
                    nodes.push(StatementNode {
                        parent: None,
                        span: StatementSpan {
                            start: cursor,
                            end: payload.len(),
                        },
                        kind: StatementNodeKind::Whitespace(
                            std::str::from_utf8(tail)
                                .map_err(|_| error("XML trailing whitespace is not UTF-8"))?
                                .to_owned(),
                        ),
                    });
                }
                break;
            }
            XmlEvent::StartElement {
                name: native_name,
                attributes,
                namespace,
            } => {
                if payload.get(start) != Some(&b'<') {
                    return Err(error("XML element is not at its original opening token"));
                }
                let mut seen = BTreeSet::new();
                let mut decoded = Vec::new();
                for attribute in attributes {
                    let attribute_name = name(attribute.name);
                    if !seen.insert((
                        attribute_name.namespace.clone(),
                        attribute_name.local.clone(),
                    )) {
                        return Err(error("Flex element repeats an attribute identity"));
                    }
                    decoded.push(StatementAttribute {
                        name: attribute_name,
                        value: attribute.value,
                    });
                }
                (
                    StatementNodeKind::Element {
                        name: name(native_name),
                        attributes: decoded,
                        namespaces: namespace.0.into_iter().collect(),
                    },
                    tag_end(payload, start)?,
                    true,
                )
            }
            XmlEvent::EndElement { name: native_name } => {
                let index = stack
                    .pop()
                    .ok_or_else(|| error("Flex XML closes an absent element"))?;
                let node = nodes
                    .get_mut(index)
                    .ok_or_else(|| error("Flex element index is invalid"))?;
                if node.name() != Some(&name(native_name)) {
                    return Err(error("Flex element names disagree"));
                }
                let closing = node
                    .span
                    .end
                    .checked_sub(2)
                    .ok_or_else(|| error("XML element span has no opening tag"))?;
                if payload.get(closing..node.span.end) != Some(b"/>") {
                    if payload
                        .get(start..)
                        .is_none_or(|tail| tail.get(..2) != Some(b"</"))
                    {
                        return Err(error("XML element is not at its original closing token"));
                    }
                    node.span.end = tag_end(payload, start)?;
                    cursor = node.span.end;
                }
                continue;
            }
            XmlEvent::ProcessingInstruction { name, data } => (
                StatementNodeKind::ProcessingInstruction { name, data },
                token_end(payload, start, b"?>")?,
                false,
            ),
            XmlEvent::CData(value) => (
                StatementNodeKind::CData(value),
                token_end(payload, start, b"]]>")?,
                false,
            ),
            XmlEvent::Comment(value) => (
                StatementNodeKind::Comment(value),
                token_end(payload, start, b"-->")?,
                false,
            ),
            XmlEvent::Characters(value) => (
                StatementNodeKind::Characters(value),
                text_end(payload, start)?,
                false,
            ),
            XmlEvent::Whitespace(value) => (
                StatementNodeKind::Whitespace(value),
                text_end(payload, start)?,
                false,
            ),
        };
        let index = nodes.len();
        nodes.push(StatementNode {
            parent,
            span: StatementSpan { start, end },
            kind,
        });
        cursor = end;
        if opens {
            stack.push(index);
        }
    }
    Ok(Arc::from(nodes))
}

fn is_element(node: &StatementNode, local: &str) -> bool {
    node.name()
        .is_some_and(|name| name.local == local && name.namespace.is_none())
}

fn field(node: &StatementNode, key: &str) -> Option<String> {
    node.attribute(key)
        .filter(|value| !value.is_empty())
        .map(str::to_owned)
}

fn quantities(nodes: &[StatementNode], root: usize) -> Result<Vec<StatementQuantity>, DecodeError> {
    let span = &nodes
        .get(root)
        .ok_or_else(|| error("statement has no original root"))?
        .span;
    let mut result = Vec::new();
    for (node, row) in nodes
        .iter()
        .enumerate()
        .filter(|(_, row)| row.span.start >= span.start && row.span.end <= span.end)
    {
        let Some(row_name) = row.name() else {
            continue;
        };
        if row_name.namespace.is_some() {
            continue;
        }
        let fields: &[&str] = match row_name.local.as_str() {
            "CashTransaction" => &["amount"],
            "CashReportCurrency" => &[
                "startingCash",
                "startingCashSec",
                "startingCashCom",
                "endingCash",
                "endingCashSec",
                "endingCashCom",
                "endingSettledCash",
                "endingSettledCashSec",
                "endingSettledCashCom",
                "commissions",
                "commissionsSec",
                "commissionsCom",
                "deposits",
                "withdrawals",
                "depositWithdrawals",
                "dividends",
                "brokerInterest",
                "netTradesSales",
                "netTradesPurchases",
                "withholdingTax",
                "clientFees",
                "clientFeesSec",
                "clientFeesCom",
            ],
            "Trade" => &[
                "proceeds",
                "netCash",
                "taxes",
                "tradeMoney",
                "cost",
                "fifoPnlRealized",
                "mtmPnl",
            ],
            "OpenPosition" => &[
                "positionValue",
                "costBasisMoney",
                "fifoPnlUnrealized",
                "accruedInt",
            ],
            "StmtFund" => &["debit", "credit", "amount", "balance"],
            // The full native element/attributes remain retained even when no quantity
            // projection is licensed by one of the documented native field meanings above.
            _ => &[],
        };
        if let Some(currency) = row
            .attribute("currency")
            .filter(|value| !value.is_empty() && *value != "BASE_SUMMARY")
        {
            let unit = UnitSpec::of(
                Dimension::Asset {
                    asset: crate::num::asset(currency),
                },
                Denominator::One,
                PosQ::one(),
            );
            for attribute in fields {
                if let Some(written) = row.attribute(attribute).filter(|value| !value.is_empty()) {
                    result.push(StatementQuantity {
                        node,
                        attribute: (*attribute).to_owned(),
                        value: crate::num::parse_q_str(ORIGIN, CHANNEL, attribute, written)?,
                        unit: unit.clone(),
                    });
                }
            }
        }
        if row_name.local == "Trade" {
            if let (Some(written), Some(currency)) = (
                row.attribute("ibCommission")
                    .filter(|value| !value.is_empty()),
                row.attribute("ibCommissionCurrency")
                    .filter(|value| !value.is_empty()),
            ) {
                result.push(StatementQuantity {
                    node,
                    attribute: "ibCommission".to_owned(),
                    value: crate::num::parse_q_str(ORIGIN, CHANNEL, "ibCommission", written)?,
                    unit: UnitSpec::of(
                        Dimension::Asset {
                            asset: crate::num::asset(currency),
                        },
                        Denominator::One,
                        PosQ::one(),
                    ),
                });
            }
        }
        if let Some(conid) = row.attribute("conid").filter(|value| !value.is_empty()) {
            let attribute = match row_name.local.as_str() {
                "Trade" => Some("quantity"),
                "OpenPosition" => Some("position"),
                _ => None,
            };
            if let Some(attribute) = attribute {
                if let Some(written) = row.attribute(attribute).filter(|value| !value.is_empty()) {
                    result.push(StatementQuantity {
                        node,
                        attribute: attribute.to_owned(),
                        value: crate::num::parse_q_str(ORIGIN, CHANNEL, attribute, written)?,
                        unit: UnitSpec::of(
                            Dimension::Asset {
                                asset: Asset::of(Scoped::of(b"ibkr conid", conid.as_bytes())),
                            },
                            Denominator::One,
                            PosQ::one(),
                        ),
                    });
                }
            }
        }
    }
    Ok(result)
}

/// Project only issuer-denominated cash ledger entries with their own native identity.
/// The row's signed amount is recorded; no fee, transfer agreement, initial balance or
/// current account attestation is manufactured from it.
fn cash_transactions(report: &KeeperStatement) -> Result<Vec<Event>, DecodeError> {
    let mut events = Vec::new();
    let mut seen = BTreeSet::new();
    for quantity in &report.quantities {
        let row = report.nodes.get(quantity.node).ok_or_else(|| error("cash row index is invalid"))?;
        if !is_element(row, "CashTransaction") || quantity.attribute != "amount" { continue; }
        let Some(native_account) = row.attribute("accountId").filter(|value| !value.is_empty()) else { continue; };
        let Some(transaction_id) = row.attribute("transactionID").filter(|value| !value.is_empty()) else { continue; };
        let Some(transaction_type) = row.attribute("type").filter(|value| !value.is_empty()) else { continue; };
        let Dimension::Asset { asset } = quantity.unit.numerator() else {
            return Err(error("cash transaction quantity does not carry its native currency"));
        };
        if !seen.insert((native_account, transaction_id)) {
            return Err(error("statement repeats a native cash transaction identity"));
        }
        let posting_id = format!("cash_transaction:{transaction_id}");
        let date_time = field(row, "dateTime").map(|written| StatementClock {
            instant: crate::num::parse_rfc3339("ibkr Flex cash transaction", &written), written,
        });
        events.push(Event::CashPosting {
            origin: ORIGIN.to_owned(), account: native_account.to_owned(), asset: asset.clone(),
            posting_id: posting_id.clone(), amount: quantity.value.clone(), kind: transaction_type.to_owned(),
            effective_at: date_time.as_ref().and_then(|clock| clock.instant.clone()),
        });
        events.push(Event::AccountEvidence {
            origin: ORIGIN.to_owned(), account: native_account.to_owned(), asset: asset.clone(),
            fact: view::AccountFact::StatementCashTransaction {
                transaction: Box::new(view::StatementCashTransaction {
                    transaction_id: transaction_id.to_owned(), posting_id,
                    statement_id: report.record_id.clone(), source: report.source.clone(), node: quantity.node,
                    account: Agreement::of(Scoped::of(b"ibkr statement account", native_account.as_bytes())),
                    asset: asset.clone(), amount: quantity.value.clone(), transaction_type: transaction_type.to_owned(),
                    description: field(row, "description"), date_time,
                }),
            },
        });
    }
    Ok(events)
}

pub fn decode(account: &str, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
    let nodes = parse_xml(payload)?;
    let roots: Vec<_> = nodes
        .iter()
        .enumerate()
        .filter(|(_, node)| node.parent.is_none() && node.name().is_some())
        .collect();
    if roots.len() != 1 || !is_element(roots[0].1, "FlexQueryResponse") {
        return Err(error("source is not an original FlexQueryResponse report"));
    }
    let (query_node, query) = roots[0];
    let containers: Vec<_> = nodes
        .iter()
        .enumerate()
        .filter(|(_, node)| node.parent == Some(query_node) && is_element(node, "FlexStatements"))
        .collect();
    if containers.len() != 1 {
        return Err(error(
            "Flex response does not contain one statement inventory",
        ));
    }
    let (container, inventory) = containers[0];
    let statements: Vec<_> = nodes
        .iter()
        .enumerate()
        .filter(|(_, node)| node.parent == Some(container) && is_element(node, "FlexStatement"))
        .collect();
    if let Some(count) = inventory.attribute("count") {
        let count: usize = count
            .parse()
            .map_err(|_| error("invalid Flex statement inventory count"))?;
        if count != statements.len() {
            return Err(error(
                "Flex statement count does not match original members",
            ));
        }
    }
    let document = crate::accounting::native_document(ORIGIN, CHANNEL, account, payload);
    let source = document.version().clone();
    let digest = String::from_utf8(source.digest.lower_hex()).expect("digest is ASCII");
    let mut events = vec![document.into_event()];
    for (statement_node, statement) in statements {
        let native_account = field(statement, "accountId")
            .ok_or_else(|| error("Flex statement omitted its own account identity"))?;
        let generated_at = field(statement, "whenGenerated").map(|written| StatementClock {
            instant: crate::num::parse_rfc3339("ibkr Flex statement", &written),
            written,
        });
        let report = KeeperStatement {
            record_id: format!("flex/{digest}/{}", statement.span.start),
            source: source.clone(),
            account: Agreement::of(Scoped::of(
                b"ibkr statement account",
                native_account.as_bytes(),
            )),
            query_name: field(query, "queryName"),
            report_type: field(query, "type"),
            from_date: field(statement, "fromDate"),
            to_date: field(statement, "toDate"),
            generated_at,
            environment: field(statement, "environment"),
            query_node,
            statement_node,
            nodes: nodes.clone(),
            quantities: quantities(&nodes, statement_node)?,
        };
        events.extend(cash_transactions(&report)?);
        events.push(Event::AccountStatement {
            origin: ORIGIN.to_owned(),
            account: native_account,
            statement: Box::new(report),
        });
    }
    Ok(events)
}
