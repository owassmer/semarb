//! System One's root, on recorded venue data: a fold restored from the root another wrote at any
//! receipt carries on exactly as the fold it was written from, and a root is refused where it
//! cannot be that.
//!
//! The recording is what a tape gives the fold, in order: the venues' declarations from
//! `rows/sources`; Kalshi's KXBTCD hour (its series, the two governing documents its markets
//! name, CF Benchmarks' relayed values for that hour, then its settled event); then 120 settled
//! KXHIGHNY markets in replies of twenty. The fold is opened on this checkout's reader edition,
//! its documents index and witness, as the catalog opens one (`native::open`).

use std::sync::Arc;

use reading::semantic::live::SystemOne;
use reading::semantic::root;
use serde_json::Value;
use view::encoding::Encoded;
use view::Stamp;

const MARKETS: &str = include_str!("../fixtures/kalshi_kxhighny_markets_reply.json");
const LADDER: &str = include_str!("../fixtures/kalshi_kxbtcd_event_reply.json");
const RELAYED: &str = include_str!("../fixtures/kalshi_relayed_cf_benchmarks_values.json");
const GOVERNING: [(&str, &[u8]); 2] = [
    ("https://assets.kalshi.com/contract_terms/BTC.pdf", include_bytes!("../fixtures/kalshi_contract_terms_BTC.pdf")),
    (
        "https://assets.kalshi.com/regulatory/product-certifications/BTC.pdf",
        include_bytes!("../fixtures/kalshi_product_certification_BTC.pdf"),
    ),
];

/// One decoded step of a recording: events applied to the view (declared frames) or stream ticks.
struct DecodedStep {
    apply_to_view: bool,
    events: Vec<view::Event>,
}

struct Recording {
    steps: Vec<DecodedStep>,
    /// Structural restore checkpoints: cut 0, after governing PDFs, mid-ticks, after settled
    /// event, mid-construction markets, and final step.
    checkpoints: Vec<usize>,
}

fn push_frame(
    steps: &mut Vec<DecodedStep>,
    origin: &str,
    channel: &str,
    bytes: &[u8],
) -> Result<(), String> {
    let events = codec::declared_frame(origin, channel, "", 1, bytes).map_err(|e| format!("{e:?}"))?;
    steps.push(DecodedStep { apply_to_view: true, events });
    Ok(())
}

fn recording() -> Result<Recording, String> {
    let mut steps = Vec::new();
    let dir = codec::terms::locate_sources_dir().ok_or("rows/sources")?;
    for f in codec::provenance::load_scoped_bundle(&dir, |_| false).map_err(|e| e.to_string())?.frames {
        push_frame(&mut steps, &f.origin, &f.channel, &f.payload)?;
    }
    let ladder: Value = serde_json::from_str(LADDER).map_err(|e| e.to_string())?;
    let json = |v: &Value| serde_json::to_vec(v).map_err(|e| e.to_string());
    push_frame(&mut steps, "kalshi", "rest/series", &json(&ladder["series"])?)?;
    for (url, body) in GOVERNING {
        push_frame(&mut steps, "issuer", "http/governing", &super::live::governing_record(url, body))?;
    }
    let after_governing = steps.len();
    let ticks: Vec<(String, u64, String)> = serde_json::from_str(RELAYED).map_err(|e| e.to_string())?;
    let tick_start = steps.len();
    // classified(test_fixture): relayed values per step, so a root falls between ticks of one hour
    for chunk in ticks.chunks(250) {
        let events = chunk.iter().map(|(index, ms, value)| relayed(index, *ms, value)).collect();
        steps.push(DecodedStep { apply_to_view: false, events });
    }
    let mid_ticks = tick_start + (steps.len() - tick_start) / 2;
    push_frame(&mut steps, "kalshi", "rest/events_settled", &json(&ladder["events_settled"])?)?;
    let after_settled = steps.len();
    let markets: Value = serde_json::from_str(MARKETS).map_err(|e| e.to_string())?;
    let market_start = steps.len();
    // classified(test_fixture): markets per reply, so a root falls between members of one construction
    for chunk in markets["markets"].as_array().ok_or("markets")?.chunks(20) {
        push_frame(&mut steps, "kalshi", "rest/markets", &json(&serde_json::json!({"cursor": "", "markets": chunk}))?)?;
    }
    let mid_markets = market_start + (steps.len() - market_start) / 2;
    let mut checkpoints = vec![0, after_governing, mid_ticks, after_settled, mid_markets, steps.len()];
    checkpoints.sort_unstable();
    checkpoints.dedup();
    Ok(Recording { steps, checkpoints })
}

/// A relayed value as the fold meets it once Kalshi's declaration names the channel's publisher.
fn relayed(index: &str, ms: u64, value: &str) -> view::Event {
    use exact::instant::{Precision, UtcInstant};
    use exact::name::{Asset, Clock, Party, Quantity, Scoped};
    use exact::num::{Int, Mag, PosMag, PosQ, Sign};
    use exact::unit::{Denominator, Dimension, UnitSpec};
    view::Event::StreamTick {
        party: Party::of(Scoped::of(b"publisher", b"cf benchmarks")),
        quantity: Quantity::of(Scoped::of(b"cf benchmarks", index.as_bytes())),
        stream_label: index.to_owned(),
        value: reading::quantity::quantity(value).expect("a decimal"),
        unit: UnitSpec::of(
            Dimension::Asset { asset: Asset::of(Scoped::of(b"asset", b"USD")) },
            Denominator::One,
            PosQ::one(),
        ),
        valid_at: Some(UtcInstant::on(
            Clock::of(Scoped::of(b"clock", b"cfbenchmarks")),
            Int::of(Sign::Pos, Mag::from_u128(u128::from(ms) * 1_000_000)),
            Precision::of(PosMag::from_u64(1_000_000).expect("positive")),
        )),
    }
}

/// Take `step` into the view, and into `one` where one is folding.
fn take(view: &mut view::Folded, one: Option<&mut SystemOne>, step: &DecodedStep) -> Result<(), String> {
    if step.apply_to_view {
        let stamp = Stamp { monotonic_ns: view.cut_u64(), wall_ns: 1_797_134_400_000_000_000 };
        let seq = view.cut_u64();
        for ev in &step.events {
            view.apply(seq, stamp, ev);
        }
    }
    match one {
        Some(one) => one.apply_transition(view, &step.events),
        None => Ok(()),
    }
}

fn manifest() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../deploy/system-one/manifest.json")
}

fn edition_declarations() -> Result<Vec<view::Event>, String> {
    let dir = codec::terms::locate_sources_dir().ok_or("rows/sources")?;
    let mut events = Vec::new();
    for f in codec::provenance::load_scoped_bundle(&dir, |_| false)
        .map_err(|e| e.to_string())?
        .frames
    {
        events.extend(
            codec::declared_frame(&f.origin, &f.channel, "", 1, &f.payload)
                .map_err(|e| format!("{e:?}"))?,
        );
    }
    Ok(events)
}

/// A fold opened as the catalog opens one: on the edition's documents index, Axis 1 partition
/// bundle, and raw-reply witness decoded with this checkout's own venue declarations.
fn opened_with(version: &str, declarations: &[view::Event]) -> Result<SystemOne, String> {
    let mut decode = |origin: &str, channel: &str, seq: u64, payload: &[u8]| {
        codec::declared_frame(origin, channel, "", seq, payload).map_err(|e| e.to_string())
    };
    let mut one = reading::semantic::native::open_with_witness(
        version,
        Arc::new(|_| Err("inline archive".into())),
        Some(&manifest()),
        declarations,
        &mut decode,
    )?;
    one.keep_lessons();
    Ok(one)
}

fn lowered_bytes(one: &SystemOne) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    one.lowered()?.encode(&mut bytes);
    Ok(bytes)
}

/// Every root of the uninterrupted fold, at each structural phase boundary and before the first
/// step, equals the root of a fold restored from it there and carried through every step since:
/// the state, its lowering and its census are those of the fold that never stopped.
#[test]
fn a_restored_fold_carries_on_exactly_as_the_fold_it_was_written_from() -> Result<(), String> {
    let code_id = root::code_identity();
    assert!(code_id != [0u8; 32], "build-time code identity is populated");
    assert_eq!(code_id, root::code_identity(), "code identity is deterministic");

    let declarations = edition_declarations()?;
    let Recording { steps, checkpoints } = recording()?;
    let mut view = view::Folded::default();
    let mut whole = opened_with("system-one test", &declarations)?;
    let cut0 = root::cut0_digest(&whole);
    assert_eq!(
        cut0,
        root::cut0_digest(&opened_with("system-one test", &declarations)?),
        "cut0 digest is deterministic across opens"
    );
    assert_ne!(
        cut0,
        root::cut0_digest(&SystemOne::new("system-one test")?),
        "cut0 digest changes when edition and witness differ"
    );

    let mut roots = vec![root::write(&whole)];
    for step in &steps {
        take(&mut view, Some(&mut whole), step)?;
        roots.push(root::write(&whole));
    }
    assert_eq!(root::write(&whole), roots[steps.len()], "a root is a function of the state");
    let last = lowered_bytes(&whole)?;
    let census = whole.decision_census().clone();

    for at in checkpoints {
        let mut view = view::Folded::default();
        for step in &steps[..at] {
            take(&mut view, None, step)?;
        }
        let mut restored = root::read(opened_with("system-one test", &declarations)?, &roots[at])?;
        assert!(root::write(&restored) == roots[at], "the root restored at step {at} states what was written");
        for (n, step) in steps.iter().enumerate().skip(at) {
            take(&mut view, Some(&mut restored), step)?;
            assert!(root::write(&restored) == roots[n + 1], "restored at step {at}, the state after step {} differs", n + 1);
        }
        assert!(lowered_bytes(&restored)? == last, "restored at step {at}, the lowering differs");
        assert!(*restored.decision_census() == census, "restored at step {at}, the census differs");
    }
    Ok(())
}

/// A root restores only into a fold that can be what wrote it: one written in another form, by
/// another version, on another documents edition, or cut short, is refused.
#[test]
fn a_root_of_another_form_version_or_edition_is_refused() -> Result<(), String> {
    let declarations = edition_declarations()?;
    let Recording { steps, .. } = recording()?;
    let mut view = view::Folded::default();
    let mut one = opened_with("system-one test", &declarations)?;
    for step in &steps {
        take(&mut view, Some(&mut one), step)?;
    }
    let bytes = root::write(&one);
    assert!(root::read(opened_with("system-one test", &declarations)?, &bytes).is_ok());

    let mut other_form = bytes.clone();
    other_form[0] ^= 1;
    assert!(root::read(opened_with("system-one test", &declarations)?, &other_form).is_err(), "another form");

    let other_version = opened_with("another version", &declarations)?;
    assert!(root::read(other_version, &bytes).is_err(), "another version");

    let unpinned = SystemOne::new("system-one test")?;
    assert!(root::read(unpinned, &bytes).is_err(), "another edition");

    assert!(root::read(opened_with("system-one test", &declarations)?, &bytes[..bytes.len() - 1]).is_err(), "cut short");
    let mut longer = bytes.clone();
    longer.push(0);
    assert!(root::read(opened_with("system-one test", &declarations)?, &longer).is_err(), "bytes after the state");
    Ok(())
}
