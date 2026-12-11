//! Original native account records, with their original framing, clocks and producer contract.
//! Later governing documents and archived public observations keep their later receipt cuts.

use std::path::Path;

use intake::Fold;
use serde_json::Value;
use tape::record::{Direction, Envelope, Record, Seq};

fn text<'a>(value: &'a Value, field: &str) -> &'a str {
    value[field]
        .as_str()
        .filter(|value| !value.is_empty())
        .expect("original named field")
}

pub fn original_records() -> Vec<Envelope> {
    let receipt: Value =
        serde_json::from_slice(&evidence::read("native-account-sources/receipt.json"))
            .expect("original source inventory");
    let bytes = evidence::read("native-account-sources/envelopes.bin");
    let mut remaining = bytes.as_slice();
    let mut records = Vec::new();
    while !remaining.is_empty() {
        let size = usize::try_from(u32::from_le_bytes(
            remaining
                .get(..4)
                .expect("original record length")
                .try_into()
                .expect("four-byte length"),
        ))
        .expect("native record fits memory");
        let end = 4usize.checked_add(size).expect("native frame size");
        records.push(
            tape::record::decode_body(remaining.get(4..end).expect("complete original envelope"))
                .expect("original native framing"),
        );
        remaining = &remaining[end..];
    }
    let sequences: Vec<_> = records.iter().map(|record| record.seq.0).collect();
    let expected: Vec<_> = receipt["selected_original_sequences"]
        .as_array()
        .expect("original selected sequences")
        .iter()
        .map(|value| value.as_u64().expect("native sequence"))
        .collect();
    assert_eq!(sequences, expected);
    assert!(sequences.windows(2).all(|pair| pair[0] < pair[1]));

    // The compact fixture is compared to the sealed source, not trusted as a rewritten tape.
    for segment in receipt["original_segments"]
        .as_array()
        .expect("sealed segment inventory")
    {
        evidence::read(&format!(
            "native-account-sources/original_tape/{}",
            text(segment, "file")
        ));
    }
    let mut reader = tape::store::TapeReader::open(
        &evidence::root().join("native-account-sources/original_tape"),
    )
    .expect("original sealed source");
    let mut matched = 0;
    while matched < records.len() {
        let original = reader
            .read_next()
            .expect("original sequencing and checksums")
            .expect("selected occurrence is present on the sealed source");
        if original.seq == records[matched].seq {
            assert!(
                original == records[matched],
                "selected native envelope differs from its original source"
            );
            matched += 1;
        }
    }
    records
}

pub fn append_governing_sources(records: &mut Vec<Envelope>) {
    let mut last = records.last().expect("original evidence prefix").seq.0;
    let mut append = |record| {
        last = last.checked_add(1).expect("evidence cut fits tape");
        records.push(Envelope {
            seq: Seq(last),
            stamp: tape::clock::now(),
            record,
        });
    };
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    for frame in intake::provenance::load_source_bundle(&directory)
        .expect("retained original governing sources")
        .frames
    {
        append(Record::Frame {
            stream_id: 0,
            origin: frame.origin,
            channel: frame.channel,
            account: String::new(),
            direction: Direction::In,
            kind: 0,
            payload: frame.payload,
        });
    }
    let selections: Value = serde_json::from_slice(&evidence::read(
        "native-account-sources/public_selection.json",
    ))
    .expect("original public receipt selection");
    for selection in selections.as_array().expect("public capture inventory") {
        let manifest_name = text(selection, "manifest");
        let manifest: Value = serde_json::from_slice(&evidence::read(manifest_name))
            .expect("original public manifest");
        let indices: Vec<_> = selection["indices"]
            .as_array()
            .expect("original page indices")
            .iter()
            .map(|index| {
                usize::try_from(index.as_u64().expect("page index"))
                    .expect("page index fits memory")
            })
            .collect();
        for index in &indices {
            let path = Path::new(manifest_name)
                .parent()
                .expect("capture directory")
                .join(text(&manifest["entries"][*index], "file"));
            evidence::read(path.to_str().expect("original response path"));
        }
        // The archived selector predates the producer's distinct status channels. Its actual
        // HTTP receipts select the settled route; no response, query or clock is rewritten.
        let channel = if selection["origin"] == "kalshi"
            && selection["path"] == "/trade-api/v2/events"
            && selection["channel"] == "rest/events"
        {
            for index in &indices {
                let query = &manifest["entries"][*index]["params"];
                assert_eq!(query["status"], "settled");
                assert_eq!(query["with_nested_markets"], "true");
            }
            "rest/events_settled"
        } else {
            text(selection, "channel")
        };
        let pages = intake::archive::load_capture_entries(
            &evidence::root().join(manifest_name),
            text(selection, "origin"),
            "",
            &[(text(selection, "path").to_owned(), channel.to_owned())],
            Some(&indices),
        )
        .expect("original public pages and observation clocks");
        assert_eq!(pages.len(), indices.len());
        for page in pages {
            append(page);
        }
    }
    let receipts: Value = serde_json::from_slice(&evidence::read(
        "native-account-sources/issuer_selection.json",
    ))
    .expect("original issuer receipts");
    for receipt in receipts.as_array().expect("issuer inventory") {
        append(Record::Frame {
            stream_id: 0,
            origin: text(receipt, "origin").to_owned(),
            channel: "issuer/gmail".to_owned(),
            account: text(receipt, "account").to_owned(),
            direction: Direction::In,
            kind: 200,
            payload: evidence::read(text(receipt, "path")),
        });
    }
}

pub fn replay(records: &[Envelope]) -> Fold {
    let mut fold = Fold::new();
    for record in records {
        let outcome = fold.take(record);
        if let Some(error) = outcome.decode_error {
            let source = match &record.record {
                Record::Frame {
                    origin, channel, ..
                } => format!("{origin}/{channel}"),
                Record::Began { .. }
                | Record::OrderIntent { .. }
                | Record::OrderOutcome { .. }
                | Record::Forecast { .. }
                | Record::EconomicDecision { .. }
                | Record::DecisionEntropy { .. }
                | Record::PolicyCommitment { .. }
                | Record::Word { .. }
                | Record::Stopped { .. } => "native tape envelope".to_owned(),
            };
            panic!(
                "original {source} at cut {} did not decode: {}",
                record.seq.0, error.detail
            );
        }
    }
    fold.prepare_source_texts()
        .expect("retained governing PDF text");
    fold
}
