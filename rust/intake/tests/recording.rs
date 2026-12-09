//! What the desk records the markets by, derived from the committed catalog for each scope.

use std::fs;

use exact::text::Text;
use exact::tree::{Member, Node};
use intake::recording::{self, Act};

fn catalog() -> Vec<u8> {
    fs::read(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../rows/compiled/full.json"
    ))
    .unwrap()
}

fn object(members: Vec<(&str, Node)>) -> Node {
    Node::Object {
        members: members
            .into_iter()
            .map(|(key, value)| Member {
                key: Text::from_bytes(key.as_bytes()),
                value,
            })
            .collect(),
    }
}

fn token(written: &str) -> Node {
    Node::Text {
        bytes: Text::from_bytes(written.as_bytes()),
    }
}

/// Kalshi's command, as its row states it, to subscribe its socket to one channel of messages.
fn subscribe(channel: &str) -> Node {
    object(vec![
        (
            "id",
            Node::Number {
                bytes: Text::from_bytes(b"1"),
            },
        ),
        ("cmd", token("subscribe")),
        (
            "params",
            object(vec![(
                "channels",
                Node::Array {
                    items: vec![token(channel)],
                },
            )]),
        ),
    ])
}

/// Whether an act's frame is a socket command that ends or changes a subscription. Listing the
/// subscriptions is a read of Kalshi's request protocol, and changes nothing.
fn changes_a_subscription(act: &Act) -> bool {
    let Node::Object { members } = &act.frame else {
        return false;
    };
    members.iter().any(|member| {
        member.key.bytes() == b"cmd"
            && matches!(
                &member.value,
                Node::Text { bytes }
                    if bytes.bytes() == b"unsubscribe" || bytes.bytes() == b"update_subscription"
            )
    })
}

/// Under PMUS's key the desk reads its balances, the request as the row states it; under Kalshi's
/// it subscribes its socket to each channel the row's table names, prints and tickers among them,
/// one act a channel, and never unsubscribes or changes a subscription; and under no key it takes
/// no read the origin's documents say must be authenticated.
#[test]
fn each_scope_records_what_the_catalog_states_every_value_of() {
    let catalog = catalog();
    let pmus = recording::of(&catalog, "polymarket-us", true).unwrap();
    let balances = Act {
        channel: "api.polymarket.us/v1/account/balances".to_owned(),
        frame: object(vec![
            ("method", token("GET")),
            (
                "path",
                Node::Array {
                    items: vec![token("v1"), token("account"), token("balances")],
                },
            ),
            ("query", object(Vec::new())),
        ]),
    };
    assert!(pmus.acts.contains(&balances));

    let kalshi = recording::of(&catalog, "kalshi", true).unwrap();
    for channel in [
        "trade",
        "ticker",
        "market_lifecycle_v2",
        "cfbenchmarks_value_5hz",
    ] {
        assert!(
            kalshi.acts.contains(&Act {
                channel: "kalshi/trade-api/ws/v2".to_owned(),
                frame: subscribe(channel),
            }),
            "no subscription to {channel}"
        );
    }
    assert!(!kalshi.acts.iter().any(changes_a_subscription));

    let public = recording::of(&catalog, "polymarket-us", false).unwrap();
    assert!(!public
        .acts
        .iter()
        .any(|act| act.channel == balances.channel));
}

/// IBKR's gateway names its subscribing steps for what they ask, its account's summary and its
/// positions, and its protocol states them as beginning from no state: so under no key (the gateway
/// holds the login) the desk asks for both, and never cancels either.
#[test]
fn a_protocol_s_beginning_steps_are_taken_whatever_they_are_named() {
    let ibkr = recording::of(&catalog(), "ibkr", false).unwrap();
    let positions = object(vec![(
        "canonicalMsgId",
        Node::Number {
            bytes: Text::from_bytes(b"61"),
        },
    )]);
    assert!(ibkr.acts.contains(&Act {
        channel: "ibkr/tws-api".to_owned(),
        frame: positions,
    }));
    let cancels = |act: &Act| {
        let Node::Object { members } = &act.frame else {
            return false;
        };
        members.iter().any(|member| {
            member.key.bytes() == b"canonicalMsgId"
                && matches!(&member.value, Node::Number { bytes } if bytes.bytes() == b"63" || bytes.bytes() == b"64")
        })
    };
    assert!(!ibkr.acts.iter().any(cancels));
}
