//! Explicitly constructed issuer evidence for custody loopback controls. This adapter is absent
//! from normal builds and accepts only the named local drill account. It is not a venue parser.

use crate::{
    num::{parse_q_value, usd_asset},
    DecodeError,
};
use exact::amount::ScalarExpr;
use exact::conservation::{CoverageRequirement, HistoryCoverage, Occurrence, PostingTerm};
use exact::name::{Scoped, Source};
use exact::schema::{Digest, SourceVersion};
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
        || value["from_account_opening"] != true
        || value["all_cash_streams"] != true
        || value["complete_position_inventory"] != serde_json::json!([])
    {
        return Err(err(
            "test issuer did not attest complete inception and position scope",
        ));
    }
    let attestation_cut = value["attestation_cut"]
        .as_u64()
        .ok_or_else(|| err("missing attestation cut"))?;
    let inventory_cut = value["inventory_cut"]
        .as_u64()
        .ok_or_else(|| err("missing inventory cut"))?;
    let digest_text = value["balance_sha256"]
        .as_str()
        .ok_or_else(|| err("missing balance source identity"))?;
    let digest = Digest::from_lower_hex(digest_text.as_bytes())
        .ok_or_else(|| err("invalid balance digest"))?;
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
    let balance_source = SourceVersion {
        source: Source::of(Scoped::of(
            b"venue-frame",
            format!("kalshi/drill-key/rest/balance/{digest_text}").as_bytes(),
        )),
        digest,
    };
    let sources = vec![
        statement.version().clone(),
        instruction_doc.version().clone(),
        term_doc.version().clone(),
        balance_source,
    ];
    let occurrence_id = crate::accounting::identity(&["loopback-test-issuer", record_id]);
    let term_id = crate::accounting::identity(&["loopback-test-issuer", "payment-term"]);
    let completion_id =
        crate::accounting::identity(&["loopback-test-issuer", "complete-account", record_id]);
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
        AccountFact::InceptionCoverage {
            completion_id,
            attestation_cut,
            required: vec![CoverageRequirement {
                stream: 1,
                through: attestation_cut,
            }],
            observed: vec![HistoryCoverage {
                stream: 1,
                from_inception: true,
                through: attestation_cut,
            }],
            sources: sources.clone(),
        },
    ] {
        events.push(Event::AccountEvidence {
            origin: "kalshi".to_owned(),
            account: "drill-key".to_owned(),
            asset: usd_asset(),
            fact,
        });
    }
    for fact in [
        PositionFact::Inventory {
            attestations: Vec::new(),
        },
        PositionFact::InceptionCoverage {
            required: vec![CoverageRequirement {
                stream: 2,
                through: inventory_cut,
            }],
            observed: vec![HistoryCoverage {
                stream: 2,
                from_inception: true,
                through: inventory_cut,
            }],
            inventory_cut,
            sources,
        },
    ] {
        events.push(Event::PositionEvidence {
            origin: "kalshi".to_owned(),
            account: "drill-key".to_owned(),
            fact,
        });
    }
    Ok(events)
}
