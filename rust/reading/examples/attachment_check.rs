//! Native/published checkpoint parity for directed attachments of cited operands.
//! Usage: attachment_check CHECKPOINT REFERENCE_JSON

use std::num::NonZeroUsize;
use std::ops::Range;
use std::path::Path;

use burn::prelude::Device;
use codec::decode_frame;
use exact::schema::ParamValue;
use reading::attachment::{CitedPair, Error, Head, Input, Pair};
use reading::boundary;
use reading::corpus::Document;
use reading::encoder::Encoder;
use reading::extraction::Reader;
use reading::processor::{Labels, Processor};
use reading::source_text::{PassageText, SourceText};
use serde_json::{json, Value};
use view::Event;

const PAGE: &[u8] = include_bytes!("../tests/fixtures/kalshi_settled_interval_tie.json");

fn range(value: &Value) -> Result<Range<usize>, &'static str> {
    let at = |index: usize| {
        let at = value[index]
            .as_u64()
            .ok_or("word address is not a natural number")?;
        usize::try_from(at).map_err(|_| "word address does not fit usize")
    };
    Ok(at(0)?..at(1)?)
}

struct Evidence {
    words: Range<usize>,
    address: PassageText,
    logits: Vec<f32>,
}

fn spans(
    reader: &Reader<'_>,
    text: &SourceText<'_>,
    clause: &PassageText,
    block: usize,
) -> Result<Vec<Evidence>, String> {
    let mut captured = Vec::new();
    reader
        .read(
            text,
            clause,
            NonZeroUsize::new(block).ok_or("empty span block")?,
            |span| {
                captured.push(Evidence {
                    words: span.words,
                    address: span.passage,
                    logits: span.logits.to_vec(),
                });
            },
        )
        .map_err(|e| e.to_string())?;
    Ok(captured)
}

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [checkpoint, reference] = args.as_slice() else {
        return Err("usage: attachment_check CHECKPOINT REFERENCE_JSON".to_owned());
    };
    let checkpoint = Path::new(checkpoint);
    let reference: Value =
        serde_json::from_slice(&std::fs::read(reference).map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?;
    let relation = reference["relation"].as_str().ok_or("missing relation")?;
    let cases = reference["pairs"]
        .as_array()
        .filter(|cases| !cases.is_empty())
        .ok_or("missing cases")?;
    let pairs = cases
        .iter()
        .map(|case| {
            Ok(Pair {
                head: range(&case["head"])?,
                tail: range(&case["tail"])?,
            })
        })
        .collect::<Result<Vec<_>, &str>>()?;
    let events = decode_frame("kalshi", "rest/markets", "", 0, PAGE).map_err(|e| e.to_string())?;
    let doc = events
        .iter()
        .find_map(|event| {
            let Event::ListingDeclared { params, .. } = event else {
                return None;
            };
            params.iter().find_map(|param| {
                let ParamValue::Inline { source, .. } = &param.value else {
                    return None;
                };
                if source.id().registry() == b"kalshi rules_primary" {
                    Document::inline(&param.value)
                } else {
                    None
                }
            })
        })
        .ok_or("missing retained clause")?;
    let text = SourceText::read(&doc).map_err(|e| e.to_string())?;
    let clause = text
        .cite(1, 0..doc.bytes().len())
        .map_err(|e| e.to_string())?;
    let processor = Processor::load(checkpoint).map_err(|e| e.to_string())?;
    let device = Device::default();
    let encoder = Encoder::load(checkpoint, device.clone()).map_err(|e| e.to_string())?;
    let head = Head::load(checkpoint, device.clone()).map_err(|e| e.to_string())?;
    let span_head = boundary::Head::load(checkpoint, device).map_err(|e| e.to_string())?;
    let labels = Labels::read(&Path::new(env!("CARGO_MANIFEST_DIR")).join("spans.json"))
        .map_err(|e| e.to_string())?;
    let reader = Reader {
        processor: &processor,
        encoder: &encoder,
        boundary: &span_head,
        labels: &labels,
    };
    let input = Input::prepare(&processor, &text, &clause, relation).map_err(|e| e.to_string())?;
    if json!(input.ids()) != reference["ids"] {
        return Err("native and reference relation inputs differ".to_owned());
    }
    let small = spans(&reader, &text, &clause, 31)?;
    let large = spans(&reader, &text, &clause, 127)?;
    let n = input.words().len();
    let expected_spans = n * (n + 1) / 2;
    if small.len() != expected_spans || large.len() != expected_spans {
        return Err("span blocks did not emit the complete triangular set".to_owned());
    }
    let mut span_error = 0.0_f32;
    for (a, b) in small.iter().zip(&large) {
        if a.words != b.words || a.address != b.address || a.logits.len() != b.logits.len() {
            return Err("span block size changed the universe of scores".to_owned());
        }
        for (a, b) in a.logits.iter().zip(&b.logits) {
            span_error = span_error.max((a - b).abs());
        }
    }
    println!("{expected_spans} cited spans; changing block size 31 -> 127 changed logits by at most {span_error:.3e}");
    if span_error > 1e-3 {
        return Err("span block execution changed the scores".to_owned());
    }
    let find = |words: &Range<usize>| {
        small
            .iter()
            .find(|span| &span.words == words)
            .map(|span| &span.address)
            .ok_or("reference operand absent from the span table")
    };
    let cited = pairs
        .iter()
        .map(|pair| {
            Ok(CitedPair {
                head: find(&pair.head)?,
                tail: find(&pair.tail)?,
            })
        })
        .collect::<Result<Vec<_>, &str>>()?;
    let out = head
        .read_cited(&encoder, &input, &cited)
        .map_err(|e| e.to_string())?;
    if out.len() != cases.len() {
        return Err("not every supplied attachment was scored".to_owned());
    }
    let mut worst = 0.0_f64;
    for (attachment, case) in out.iter().zip(cases) {
        let expected = case["logit"].as_f64().ok_or("missing logit")?;
        worst = worst.max((f64::from(attachment.logit) - expected).abs());
        println!(
            "{:<25} -> {:<25} {:+.6}",
            text.text_at(&attachment.head).map_err(|e| e.to_string())?,
            text.text_at(&attachment.tail).map_err(|e| e.to_string())?,
            attachment.logit
        );
    }
    // An invalid extra operand must be rejected rather than silently cut or remapped.
    let invalid = Pair {
        head: 0..input.words().len() + 1,
        tail: 0..1,
    };
    if !matches!(
        head.read(&encoder, &input, &[invalid]),
        Err(Error::Operand { at: 0 })
    ) {
        return Err("out-of-source operand was not rejected".to_owned());
    }
    println!(
        "{} exact token IDs; {} scored attachments; maximum logit difference {worst:.3e}",
        input.ids().len(),
        out.len()
    );
    if worst > 1e-3 {
        return Err("relation checkpoint parity failed".to_owned());
    }
    Ok(())
}
