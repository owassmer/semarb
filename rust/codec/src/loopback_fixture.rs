//! Explicitly constructed issuer evidence for custody loopback controls. This adapter is absent
//! from normal builds and accepts only the named local drill account. It is not a venue parser.

use crate::{
    num::{parse_q_value, usd_asset},
    DecodeError,
};
use exact::amount::ScalarExpr;
use exact::conservation::{Occurrence, PostingTerm};
use exact::name::{Scoped, Source};
use serde_json::Value;
use view::{AccountFact, Event, PositionFact, RetainedSourceDocument};

pub fn decode(channel: &str, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
    let err = |detail: &str| DecodeError::new("loopback-test-issuer", channel, detail);
    if channel != "complete-account" {
        return Err(err("unknown test issuer channel"));
    }
    let value: Value =
        serde_json::from_slice(payload).map_err(|_| err("invalid test issuer statement"))?;
    if value["origin"] != "kalshi"
        || value["account"] != "drill-key"
        || value["complete_position_inventory"] != serde_json::json!([])
    {
        return Err(err("test issuer did not state the drill account's complete inventory"));
    }
    let instruction = value
        .get("payment_instruction")
        .ok_or_else(|| err("missing independently recorded payment instruction"))?;
    let record_id = instruction["id"]
        .as_str()
        .filter(|id| !id.is_empty())
        .ok_or_else(|| err("missing payment instruction ID"))?;
    let instructed = parse_q_value(
        "loopback-test-issuer",
        channel,
        "instructed amount",
        &instruction["amount"],
    )?;
    let posted = parse_q_value(
        "loopback-test-issuer",
        channel,
        "keeper posting",
        &value["cash_posting"],
    )?;
    let term_text = value["payment_term"]
        .as_str()
        .ok_or_else(|| err("missing published payment term"))?;
    if term_text != "A completed transfer credits its signed instructed amount." {
        return Err(err(
            "test payment term does not license the declared posting",
        ));
    }
    let source = |code: &str| Source::of(Scoped::of(b"loopback-test-issuer", code.as_bytes()));
    let statement =
        RetainedSourceDocument::from_bytes(source("complete-account"), payload.to_vec());
    let instruction_doc = RetainedSourceDocument::from_bytes(
        source(record_id),
        serde_json::to_vec(instruction).expect("test instruction JSON"),
    );
    let term_doc =
        RetainedSourceDocument::from_bytes(source("payment-term"), term_text.as_bytes().to_vec());
    let occurrence_id = crate::accounting::identity(&["loopback-test-issuer", record_id]);
    let term_id = crate::accounting::identity(&["loopback-test-issuer", "payment-term"]);
    let mut events = vec![
        statement.into_account_event("kalshi", "drill-key"),
        instruction_doc
            .clone()
            .into_account_event("kalshi", "drill-key"),
        term_doc.clone().into_event(),
        Event::CashPosting {
            origin: "kalshi".to_owned(),
            account: "drill-key".to_owned(),
            asset: usd_asset(),
            posting_id: record_id.to_owned(),
            amount: posted,
            kind: "test_completed_transfer".to_owned(),
            effective_at: None,
            order: None,
        },
    ];
    for fact in [
        AccountFact::Occurrence {
            occurrence: Occurrence {
                id: occurrence_id,
                inputs: vec![instructed],
            },
        },
        AccountFact::OccurrenceSource {
            occurrence_id,
            source: instruction_doc.version().clone(),
            record_id: record_id.to_owned(),
        },
        AccountFact::PostingTerm {
            term: PostingTerm {
                id: term_id,
                input_count: 1,
                expression: ScalarExpr::Input { name: 0 },
            },
            source: term_doc.version().clone(),
        },
        AccountFact::PostingCause {
            posting_id: record_id.to_owned(),
            occurrence_id,
            term_id,
            order_id: None,
        },
    ] {
        events.push(Event::AccountEvidence {
            origin: "kalshi".to_owned(),
            account: "drill-key".to_owned(),
            asset: usd_asset(),
            fact,
        });
    }
    events.push(Event::PositionEvidence {
        origin: "kalshi".to_owned(),
        account: "drill-key".to_owned(),
        fact: PositionFact::Inventory {
            attestations: Vec::new(),
        },
    });
    Ok(events)
}
