//! The catalog compiled from the publishers' schemas alone, read by `codec::rows_description`
//! and held by `exact::evidence::in_force`.
//!
//! `rows/compiled/pure.json` is what `rows/compile_schemas.py --mode pure` writes: every
//! channel's telling and every row's shape, from each publisher's own schema, with no departure
//! and no meaning. Loading it is the claim that the reader resolves every label to a place, that
//! every description is a row, and that the set is one a frame has one reading under.

use std::fs;
use std::path::Path;

use codec::rows_description::LoadedCatalog;

#[test]
fn the_catalog_compiled_from_schemas_alone_is_in_force() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/compiled/pure.json");
    let bytes = fs::read(&path).expect("rows/compiled/pure.json is in the tree");
    let catalog = match LoadedCatalog::from_json_bytes(&bytes) {
        Ok(loaded) => loaded,
        Err(err) => panic!("{} is not in force: {err}", path.display()),
    };
    // The counts are of the tree as committed, so that a catalog that lost a channel or a row
    // is seen.
    assert_eq!(catalog.channels.len(), 44);
    assert_eq!(catalog.rows.len(), 101);
}

/// The exchange tree `codec::tree::http_exchange_node` builds is the message its endpoint's
/// compiled row describes: a real Kalshi `/markets` reply, beside its request, fits. The
/// control takes `record` out of `request`, and the frame is then not as its row describes:
/// the member is always there. The same reply is read under the venue-wide name the recorder
/// opened Kalshi's REST stream under before a channel was an endpoint, and under a name no
/// description is of it is not as described, at the channel. (This is the one place outside
/// `intake` that makes an `Arrived`; it does so because the builder and the compiler of the
/// shape are both here.)
#[test]
fn an_exchange_tree_is_as_its_endpoint_s_row_describes() {
    use exact::evidence::{Arrived, Establishes, Flow, Projected, Reading, Stamp, Taken};
    use exact::num::Mag;
    use exact::opt::Opt;
    use exact::text::Text;
    use exact::tree::Node;

    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let bytes = fs::read(root.join("rows/compiled/pure.json")).expect("pure.json");
    let catalog = LoadedCatalog::from_json_bytes(&bytes).expect("in force");
    let fx = fs::read(root.join("rows/evidence/fixtures/kalshi/rest_market_catalog.json"))
        .expect("fixture");
    let w: serde_json::Value = serde_json::from_slice(&fx).expect("json");
    let payload = serde_json::to_vec(&w["payload"]).expect("payload");
    let ex = &w["http_exchange"];
    let headers: Vec<(String, String)> = ex["headers"]
        .as_array()
        .expect("headers")
        .iter()
        .map(|p| {
            (
                p[0].as_str().expect("k").to_owned(),
                p[1].as_str().expect("v").to_owned(),
            )
        })
        .collect();
    // The reader of the reply's body is the grammar its channel's description states, found
    // by the channel's whole name; the two described names state the same one.
    let grammar = catalog
        .received_channel("kalshi", "kalshi/trade-api/v2/markets")
        .expect("the markets endpoint is described")
        .grammar
        .clone();
    assert_eq!(
        catalog
            .received_channel("kalshi", "kalshi/trade-api/v2")
            .expect("the old name is described")
            .grammar,
        grammar
    );
    assert!(catalog
        .received_channel("kalshi", "kalshi/trade-api")
        .is_none());
    let make = |with_record: bool, channel: &str| {
        let body = codec::project_grammar_node(&grammar, &payload).expect("body");
        let mut node = codec::tree::http_exchange_node(
            41,
            ex["method"].as_str().expect("method"),
            ex["target"].as_str().expect("target"),
            None,
            200,
            &headers,
            body,
        )
        .expect("exchange");
        if !with_record {
            if let Node::Object { members } = &mut node {
                for m in members.iter_mut() {
                    if m.key.is(b"request") {
                        if let Node::Object { members: rm } = &mut m.value {
                            rm.retain(|x| !x.key.is(b"record"));
                        }
                    }
                }
            }
        }
        Arrived::from_delivered(
            Mag::from_u64(42),
            Flow::Received {
                origin: Text::from_bytes(b"kalshi"),
                channel: Text::from_bytes(channel.as_bytes()),
            },
            Taken::Imported,
            // Nothing here reads when the record happened, and nobody signed it.
            Stamp {
                wall_ns: Mag::from_u64(0),
                monotonic_ns: Mag::from_u64(0),
            },
            Opt::None,
            Projected::Tree { root: node },
        )
    };
    for channel in ["kalshi/trade-api/v2/markets", "kalshi/trade-api/v2"] {
        match catalog.establishes(&make(true, channel)) {
            Establishes::What { .. } => {}
            Establishes::NotAsDescribed { of, place } => {
                let which = match of {
                    Reading::Codec => "codec".to_owned(),
                    Reading::Channel => "channel".to_owned(),
                    Reading::Row { index } => format!("row {index}"),
                    Reading::Statement => "statement".to_owned(),
                };
                panic!(
                    "under {channel}: not as described, of {which}, at depth {}",
                    place.len()
                );
            }
        }
        assert!(matches!(
            catalog.establishes(&make(false, channel)),
            Establishes::NotAsDescribed {
                of: Reading::Row { .. },
                ..
            }
        ));
    }
    assert!(matches!(
        catalog.establishes(&make(true, "kalshi/trade-api")),
        Establishes::NotAsDescribed {
            of: Reading::Channel,
            ..
        }
    ));
}
