//! Check the native choice head on an archived settlement whose value is exactly at a bound.
//! Usage: judgment_check CHECKPOINT [REFERENCE_JSON]

use std::path::Path;

use burn::prelude::Device;
use codec::decode_frame;
use exact::num::Q;
use exact::payout::{self, PayInput, ProductWritten, Said};
use exact::schema::{Code, ParamValue, Passage};
use exact::text::Text;
use reading::clause::{Amount, CashClause, Effect, Order};
use reading::corpus::{Corpus, Rulebook};
use reading::encoder::Encoder;
use reading::judgment::{FormDraft, Head, OptionOf};
use reading::processor::Processor;
use serde_json::{json, Value};
use view::{Stamp, View};

const PAGE: &[u8] = include_bytes!("../tests/fixtures/kalshi_settled_interval_tie.json");
const QUESTION: &str = "Payout at the two exact endpoints of the interval in the contract";

#[derive(Clone, Copy)]
struct Endpoints {
    lower: bool,
    upper: bool,
}

impl Endpoints {
    fn option(lower: bool, upper: bool) -> OptionOf<Self> {
        let side = |included| if included { "YES" } else { "NO" };
        OptionOf {
            prompt: format!(
                "lower endpoint pays {}; upper endpoint pays {}",
                side(lower),
                side(upper)
            ),
            content: Self { lower, upper },
        }
    }

    fn on(self, passage: &Passage, inside: Amount, outside: Amount) -> CashClause {
        let terminal = |amount| CashClause {
            passages: vec![passage.clone()],
            effect: Effect::Amount(amount),
        };
        let order = |include| if include { Order::AtMost } else { Order::Less };
        let input = |name| Amount::Input { name };
        let compare = |include, left, right, holds, fails| CashClause {
            passages: vec![passage.clone()],
            effect: Effect::Compare {
                order: order(include),
                left,
                right,
                holds: Box::new(holds),
                fails: Box::new(fails),
            },
        };
        compare(
            self.lower,
            input(PayInput::Param { at: 0 }),
            input(PayInput::Settled),
            compare(
                self.upper,
                input(PayInput::Settled),
                input(PayInput::Param { at: 1 }),
                terminal(inside),
                terminal(outside.clone()),
            ),
            terminal(outside),
        )
    }
}

fn code(registry: &[u8], name: &[u8]) -> Code {
    Code {
        registry: Text::from_bytes(registry),
        code: Text::from_bytes(name),
    }
}

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let (checkpoint, reference) = match args.as_slice() {
        [checkpoint] => (Path::new(checkpoint), None),
        [checkpoint, reference] => (Path::new(checkpoint), Some(Path::new(reference))),
        [] | [_, _, _, ..] => {
            return Err("usage: judgment_check CHECKPOINT [REFERENCE_JSON]".to_owned())
        }
    };
    let mut view = View::new();
    for (at, event) in decode_frame("kalshi", "rest/markets", "", 0, PAGE)
        .map_err(|e| e.to_string())?
        .iter()
        .enumerate()
    {
        view.apply(
            u64::try_from(at).map_err(|e| e.to_string())?,
            Stamp {
                wall_ns: 0,
                monotonic_ns: 0,
            },
            event,
        );
    }
    let book = Rulebook::listings(&view)
        .next()
        .ok_or("the fixture has no listing")?;
    let binding = |field: &[u8]| {
        book.listing
            .params
            .iter()
            .find_map(|param| match &param.value {
                ParamValue::Scalar { value }
                    if param.quantity.id().registry() == b"term"
                        && param.quantity.id().code() == field =>
                {
                    Some(Said::Number {
                        value: value.clone(),
                    })
                }
                ParamValue::Scalar { .. }
                | ParamValue::Inline { .. }
                | ParamValue::Instant { .. }
                | ParamValue::Asset { .. }
                | ParamValue::Quantity { .. }
                | ParamValue::Flag { .. }
                | ParamValue::Legs { .. }
                | ParamValue::Agreement { .. }
                | ParamValue::Source { .. } => None,
            })
            .ok_or("the fixture has no declared scalar")
    };
    let said = [
        binding(b"floor strike")?,
        binding(b"cap strike")?,
        binding(b"notional value")?,
    ];
    let corpus = Corpus::default();
    let scope = book.close(&corpus);
    let doc = scope
        .documents
        .iter()
        .find(|doc| doc.version().source.id().registry() == b"kalshi rules_primary")
        .ok_or("the fixture has no primary rule")?;
    let passage = doc
        .passage(0..doc.bytes().len())
        .map_err(|e| e.to_string())?;
    let device = Device::default();
    let processor = Processor::load(checkpoint).map_err(|e| e.to_string())?;
    let encoder = Encoder::load(checkpoint, device.clone()).map_err(|e| e.to_string())?;
    let head = Head::load(checkpoint, device).map_err(|e| e.to_string())?;
    let menu = || {
        [false, true]
            .into_iter()
            .flat_map(|lower| [false, true].map(|upper| Endpoints::option(lower, upper)))
            .map(|OptionOf { prompt, content }| {
                let cash = || Amount::Input {
                    name: PayInput::Param { at: 2 },
                };
                let zero = || Amount::Const { value: Q::zero() };
                OptionOf {
                    content: FormDraft {
                        name: Text::from_bytes(prompt.as_bytes()),
                        yes: content.on(&passage, cash(), zero()),
                        no: content.on(&passage, zero(), cash()),
                    },
                    prompt,
                }
            })
            .collect::<Vec<_>>()
    };
    let passages = std::slice::from_ref(&passage);
    let alternatives = menu();
    let input = Head::prepare(
        &processor,
        &scope,
        passages,
        QUESTION,
        alternatives.iter().map(|a| a.prompt.as_str()),
    )
    .map_err(|e| e.to_string())?;
    let scores = head
        .read_forms(
            &encoder,
            &processor,
            &scope,
            passages,
            QUESTION,
            alternatives,
        )
        .map_err(|e| e.to_string())?;
    let reversed = head
        .read_forms(
            &encoder,
            &processor,
            &scope,
            passages,
            QUESTION,
            menu().into_iter().rev().collect(),
        )
        .map_err(|e| e.to_string())?;
    if scores.len() != reversed.len()
        || scores.iter().zip(&reversed).any(|(a, b)| {
            a.alternative.prompt != b.alternative.prompt || a.logit.to_bits() != b.logit.to_bits()
        })
    {
        return Err("permuting the options changed a judgment".to_owned());
    }

    // Outcomes are consulted only after the entire menu has been read.
    let fix = view
        .payout_fix(&book.listing.agreement)
        .ok_or("the fixture has no determination")?;
    let stated = fix
        .stated_underlying
        .as_ref()
        .and_then(|value| value.value.as_ref())
        .ok_or("the fixture has no stated number")?;
    let mut rows = Vec::new();
    for scored in scores {
        let lowered = scored.alternative.content;
        let program = ProductWritten {
            product: code(b"diagnostic", b"interval"),
            params: [b"lower".as_slice(), b"upper", b"notional"]
                .map(Text::from_bytes)
                .to_vec(),
            constants: Vec::new(),
            asset: code(b"asset", b"USD"),
            bases: Vec::new(),
            forms: vec![lowered.form],
            passages: lowered.citations,
        };
        let paid = payout::pays(&program, 0, &said, stated)
            .ok_or("the lowered candidate does not evaluate")?;
        rows.push(json!({"option": scored.alternative.prompt, "logit": scored.logit, "matches_recorded_cash": paid.yes == fix.value}));
    }
    if let Some(reference) = reference {
        let expected: Value =
            serde_json::from_slice(&std::fs::read(reference).map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())?;
        if expected["ids"] != json!(input.ids) {
            return Err("checkpoint input ids differ from the reference".to_owned());
        }
        let expected = expected["scores"]
            .as_array()
            .filter(|list| list.len() == rows.len())
            .ok_or("reference choice count differs")?;
        let mut worst = 0.0_f64;
        for (actual, expected) in rows.iter().zip(expected) {
            if actual["option"] != expected["option"] {
                return Err("reference options differ".to_owned());
            }
            let difference = (actual["logit"].as_f64().ok_or("native logit")?
                - expected["logit"].as_f64().ok_or("reference logit")?)
            .abs();
            worst = worst.max(difference);
        }
        println!(
            "{} token IDs match; maximum logit error {worst:.3e}",
            input.ids.len()
        );
        if worst > 1e-3 {
            return Err("classifier logits differ from the reference".to_owned());
        }
    }
    println!(
        "{}",
        json!({"question": QUESTION, "token_count": input.ids.len(), "option_permutation_bit_identical": true, "alternatives": rows})
    );
    Ok(())
}
