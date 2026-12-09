//! What the desk records the markets by, derived from the committed catalog for each scope.

use std::fs;

use exact::text::Text;
use exact::tree::{Member, Node};
use intake::recording::{self, Act, LeftOut, Opens, Recording};

fn catalog() -> Vec<u8> {
    fs::read(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../rows/compiled/full.json"
    ))
    .unwrap()
}

/// The committed catalog, edited as the JSON it is.
fn edited(edit: impl FnOnce(&mut serde_json::Value)) -> Vec<u8> {
    let mut json: serde_json::Value = serde_json::from_slice(&catalog()).unwrap();
    edit(&mut json);
    serde_json::to_vec(&json).unwrap()
}

/// The place in the catalog's rows of the row of this id.
fn row_at(json: &serde_json::Value, id: &str) -> usize {
    json["rows"]
        .as_array()
        .unwrap()
        .iter()
        .position(|row| row["rowId"]["code"] == id)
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

fn number(digits: &str) -> Node {
    Node::Number {
        bytes: Text::from_bytes(digits.as_bytes()),
    }
}

/// The act of a recording set on this channel with this frame, where it has one.
fn find<'a>(recording: &'a Recording, channel: &str, frame: &Node) -> Option<&'a Act> {
    recording
        .acts
        .iter()
        .find(|act| act.channel == channel && act.frame == *frame)
}

/// Kalshi's command, as its row states it, to subscribe its default-scale socket to one channel of
/// messages: the scale stated, use_yes_price false, since Kalshi's default is to flip.
fn subscribe(channel: &str) -> Node {
    object(vec![
        ("id", number("1")),
        ("cmd", token("subscribe")),
        (
            "params",
            object(vec![
                (
                    "channels",
                    Node::Array {
                        items: vec![token(channel)],
                    },
                ),
                ("use_yes_price", Node::Flag { value: false }),
            ]),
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

const BALANCES: &str = "api.polymarket.us/v1/account/balances";

/// PMUS's request for the account's balances, as the row states it.
fn balances() -> Node {
    object(vec![
        ("method", token("GET")),
        (
            "path",
            Node::Array {
                items: vec![token("v1"), token("account"), token("balances")],
            },
        ),
        ("query", object(Vec::new())),
    ])
}

/// Under PMUS's key the desk reads its balances, the request as the row states it, an exchange over
/// once answered; under Kalshi's it subscribes its socket to each channel the row's table names,
/// prints and tickers among them, one act a channel since Kalshi gives each channel a subscription
/// of its own, and never unsubscribes or changes a subscription; and under no key it takes no read
/// the origin's documents say must be authenticated.
#[test]
fn each_scope_records_what_the_catalog_states_every_value_of() {
    let catalog = catalog();
    let pmus = recording::of(&catalog, "polymarket-us", true).unwrap();
    let read = find(&pmus, BALANCES, &balances()).expect("PMUS's balances are read");
    assert_eq!(read.opens, Opens::Exchange);

    let kalshi = recording::of(&catalog, "kalshi", true).unwrap();
    for channel in [
        "trade",
        "ticker",
        "market_lifecycle_v2",
        "cfbenchmarks_value_5hz",
    ] {
        let Some(act) = find(&kalshi, "kalshi/trade-api/ws/v2", &subscribe(channel)) else {
            panic!("no subscription to {channel}");
        };
        assert_eq!(act.opens, Opens::Subscription);
    }
    assert!(!kalshi.acts.iter().any(changes_a_subscription));

    let public = recording::of(&catalog, "polymarket-us", false).unwrap();
    assert!(!public.acts.iter().any(|act| act.channel == BALANCES));
}

/// IBKR's gateway names its subscribing steps for what they ask, its account's summary and its
/// positions, and its protocol states them as beginning from no state: so under no key (the gateway
/// holds the login) the desk asks for both, each a subscription, and never cancels either.
#[test]
fn a_protocol_s_beginning_steps_are_taken_whatever_they_are_named() {
    let ibkr = recording::of(&catalog(), "ibkr", false).unwrap();
    let positions = object(vec![("canonicalMsgId", number("61"))]);
    let act = find(&ibkr, "ibkr/tws-api", &positions).expect("the positions are asked for");
    assert_eq!(act.opens, Opens::Subscription);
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

/// IBKR takes an account summary's tags as one comma-separated list in one request, under a limit
/// of two summaries at once, and its row says the list's elements are asked together: so the desk
/// asks for the account's whole summary in one act, every tag of the table in the table's order,
/// for the group "All".
#[test]
fn a_list_asked_together_is_one_act_of_every_value_in_order() {
    let catalog = catalog();
    let json: serde_json::Value = serde_json::from_slice(&catalog).unwrap();
    let row = &json["rows"][row_at(&json, "ibkr.tws_proto.req_account_summary")];
    let tags = row["group"]["shape"]["members"]
        .as_array()
        .unwrap()
        .iter()
        .find(|member| member["key"] == "tags")
        .unwrap()["shape"]["element"]["shape"]["read"]["table"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| token(entry["token"]["value"].as_str().unwrap()))
        .collect::<Vec<_>>();
    assert_eq!(tags.len(), 31);
    let summary = object(vec![
        ("canonicalMsgId", number("62")),
        ("reqId", number("1")),
        ("group", token("All")),
        ("tags", Node::Array { items: tags }),
    ]);
    let ibkr = recording::of(&catalog, "ibkr", false).unwrap();
    let act = find(&ibkr, "ibkr/tws-api", &summary).expect("the whole summary is one act");
    assert_eq!(act.opens, Opens::Subscription);
    let summaries = ibkr
        .acts
        .iter()
        .filter(|act| act.row == "ibkr.tws_proto.req_account_summary")
        .count();
    assert_eq!(summaries, 1);
}

/// A list of table values whose row does not say how the venue takes its elements leaves the row
/// out, named with the list's place: how many acts it makes, and against which of the venue's
/// limits, is the venue's to say. Taking the summary's statement away leaves the summary out.
#[test]
fn a_list_whose_asking_is_unstated_leaves_its_row_out() {
    let catalog = edited(|json| {
        let at = row_at(json, "ibkr.tws_proto.req_account_summary");
        json["rows"][at]["asked"] = serde_json::Value::Array(Vec::new());
    });
    let ibkr = recording::of(&catalog, "ibkr", false).unwrap();
    assert!(!ibkr
        .acts
        .iter()
        .any(|act| act.row == "ibkr.tws_proto.req_account_summary"));
    assert!(ibkr.left_out.contains(&LeftOut {
        row: "ibkr.tws_proto.req_account_summary".to_owned(),
        channel: "ibkr/tws-api".to_owned(),
        why: "it does not say how the elements of its list at tags are asked".to_owned(),
    }));
}

/// A step that acts is never taken, whatever closes its cost: Kalshi's order protocol begins with
/// its creation, from no state, and once a schedule closes the protocol the desk still neither
/// takes nor names any of its rows, since recording only informs.
#[test]
fn a_step_that_acts_is_never_taken() {
    let catalog = edited(|json| {
        json["terms"]["schedules"][0]["protocols"]
            .as_array_mut()
            .unwrap()
            .push(serde_json::json!({"registry": "protocol", "code": "kalshi order"}));
    });
    let json: serde_json::Value = serde_json::from_slice(&catalog).unwrap();
    let orders: Vec<String> = json["rows"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|row| row["request"]["protocol"]["code"] == "kalshi order")
        .map(|row| row["rowId"]["code"].as_str().unwrap().to_owned())
        .collect();
    assert!(!orders.is_empty(), "the catalog states Kalshi's order");
    for keyed in [true, false] {
        let kalshi = recording::of(&catalog, "kalshi", keyed).unwrap();
        assert!(!kalshi.acts.iter().any(|act| orders.contains(&act.row)));
        assert!(!kalshi
            .left_out
            .iter()
            .any(|left| orders.contains(&left.row)));
    }
}

const SOCKET: &str = "kalshi/trade-api/ws/v2";

/// The shape of the member of this key in an object's shape.
fn member_shape<'a>(shape: &'a serde_json::Value, key: &str) -> &'a serde_json::Value {
    &shape["members"]
        .as_array()
        .unwrap()
        .iter()
        .find(|member| member["key"] == key)
        .unwrap()["shape"]
}

/// The row Kalshi's default-scale socket tells a subscribe as, and the channels its table names.
fn subscribe_row(json: &serde_json::Value) -> (String, Vec<String>) {
    let socket = json["channels"]
        .as_array()
        .unwrap()
        .iter()
        .find(|channel| channel["flow"]["kind"] == "sent" && channel["flow"]["channel"] == SOCKET)
        .unwrap();
    let row = socket["telling"]["kinds"]
        .as_array()
        .unwrap()
        .iter()
        .find(|kind| kind["token"]["value"] == "subscribe")
        .unwrap()["telling"]["row"]
        .as_str()
        .unwrap()
        .to_owned();
    let params = member_shape(
        &json["rows"][row_at(json, &row)]["group"]["shape"],
        "params",
    );
    let channels = member_shape(params, "channels")["element"]["shape"]["read"]["table"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| entry["token"]["value"].as_str().unwrap().to_owned())
        .collect();
    (row, channels)
}

/// The socket's subscribe told one step deeper, by the first channel it names: each of `channels`
/// leads to the row `to` names for it.
fn told_by_first_channel(
    json: &mut serde_json::Value,
    channels: &[String],
    to: impl Fn(&str) -> String,
) {
    let socket = json["channels"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|channel| channel["flow"]["kind"] == "sent" && channel["flow"]["channel"] == SOCKET)
        .unwrap();
    let subscribe = socket["telling"]["kinds"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|kind| kind["token"]["value"] == "subscribe")
        .unwrap();
    subscribe["telling"] = serde_json::json!({
        "kind": "byToken",
        "path": [{"key": "params"}, {"key": "channels"}, {"position": 0}],
        "kinds": channels
            .iter()
            .map(|channel| serde_json::json!({
                "token": {"kind": "text", "value": channel},
                "telling": {"kind": "row", "row": to(channel)},
            }))
            .collect::<Vec<_>>(),
    });
}

/// A channel may tell a row one step deeper than its command, by the first channel a subscribe
/// names, so that many tokens lead to one row: the row is still taken once, each of its acts once,
/// and they are the acts its command alone told. A way that leads to the row but to none of its
/// frames (a channel its table doesn't name) doesn't make it a row left out, since it gives acts.
#[test]
fn a_row_its_channel_tells_many_ways_is_taken_once() {
    let catalog = catalog();
    let json: serde_json::Value = serde_json::from_slice(&catalog).unwrap();
    let (row, channels) = subscribe_row(&json);
    let frames = |recording: &Recording| -> Vec<Node> {
        recording
            .acts
            .iter()
            .filter(|act| act.channel == SOCKET && act.row == row)
            .map(|act| act.frame.clone())
            .collect()
    };
    let before = frames(&recording::of(&catalog, "kalshi", true).unwrap());
    assert!(!before.is_empty(), "the command alone tells subscriptions");
    let mut told = channels.clone();
    told.push("a_channel_its_row_does_not_name".to_owned());
    let retold = edited(|json| told_by_first_channel(json, &told, |_| row.clone()));
    let derived = recording::of(&retold, "kalshi", true).unwrap();
    let after = frames(&derived);
    assert_eq!(after.len(), before.len(), "each act once");
    for frame in &before {
        assert!(after.contains(frame), "the same acts");
    }
    assert!(
        !derived
            .left_out
            .iter()
            .any(|left| left.row == row && left.channel == SOCKET),
        "a row that gives acts on its channel is not left out there"
    );
}

/// A frame its channel tells as another row is that row's: where the first channel trade leads to a
/// row of its own, the subscribe to trade is that row's one act, and the subscribe row, whose table
/// still names trade, has no act for it.
#[test]
fn a_frame_its_channel_tells_as_another_row_is_that_row_s() {
    let json: serde_json::Value = serde_json::from_slice(&catalog()).unwrap();
    let (row, channels) = subscribe_row(&json);
    let own = "a.row.of.its.own".to_owned();
    let retold = edited(|json| {
        let mut copy = json["rows"][row_at(json, &row)].clone();
        copy["rowId"]["code"] = serde_json::Value::String(own.clone());
        json["rows"].as_array_mut().unwrap().push(copy);
        told_by_first_channel(json, &channels, |channel| {
            if channel == "trade" {
                own.clone()
            } else {
                row.clone()
            }
        });
    });
    let kalshi = recording::of(&retold, "kalshi", true).unwrap();
    let trade: Vec<&Act> = kalshi
        .acts
        .iter()
        .filter(|act| act.channel == SOCKET && act.frame == subscribe("trade"))
        .collect();
    assert_eq!(trade.len(), 1, "one subscribe to trade");
    assert_eq!(trade[0].row, own);
    assert_eq!(kalshi.acts.iter().filter(|act| act.row == own).count(), 1);
}

/// A channel the catalog says is served nowhere leaves its rows out, named so: no run can open its
/// connection. Taking the balances channel's servers away leaves the balances out.
#[test]
fn a_channel_served_nowhere_leaves_its_rows_out() {
    let catalog = edited(|json| {
        let channel = json["channels"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|channel| {
                channel["flow"]["kind"] == "sent" && channel["flow"]["channel"] == BALANCES
            })
            .unwrap();
        channel["servers"] = serde_json::Value::Array(Vec::new());
    });
    let pmus = recording::of(&catalog, "polymarket-us", true).unwrap();
    assert!(find(&pmus, BALANCES, &balances()).is_none());
    assert!(pmus
        .left_out
        .iter()
        .any(|left| left.channel == BALANCES && left.why == "its channel states no server"));
}
