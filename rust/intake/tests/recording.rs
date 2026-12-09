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

/// Kalshi's command, as its row states it, to subscribe its socket to one channel of messages. The
/// act leaves out the command's number, which the custodian counts on each connection.
fn subscribe(channel: &str) -> Node {
    object(vec![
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

/// Kalshi's command to subscribe its socket to a CF Benchmarks channel for every index, by the
/// token Kalshi states for every index.
fn subscribe_every_index(channel: &str) -> Node {
    object(vec![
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
                (
                    "index_ids",
                    Node::Array {
                        items: vec![token("all")],
                    },
                ),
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
    for (channel, frame) in [
        ("trade", subscribe("trade")),
        ("ticker", subscribe("ticker")),
        ("market_lifecycle_v2", subscribe("market_lifecycle_v2")),
        (
            "cfbenchmarks_value_5hz",
            subscribe_every_index("cfbenchmarks_value_5hz"),
        ),
    ] {
        let Some(act) = find(&kalshi, "kalshi/trade-api/ws/v2", &frame) else {
            panic!("no subscription to {channel}");
        };
        assert_eq!(act.opens, Opens::Subscription);
    }
    assert!(!kalshi.acts.iter().any(changes_a_subscription));

    let public = recording::of(&catalog, "polymarket-us", false).unwrap();
    assert!(!public.acts.iter().any(|act| act.channel == BALANCES));
}

#[test]
fn coinbase_s_public_schedule_carries_anonymous_reads_only() {
    let catalog = catalog();
    let missing_charge = "its origin's terms close no charge for it";
    let anonymous = recording::of(&catalog, "coinbase", false).unwrap();
    assert!(anonymous.acts.iter().any(|act| {
        act.channel == "api.coinbase.com/api/v3/brokerage/market/products"
            && act.opens == Opens::Exchange
    }));
    assert!(anonymous.acts.iter().any(|act| {
        act.row == "coinbase.ws.command.subscribe.heartbeats" && act.opens == Opens::Subscription
    }));
    for (row, opens) in [
        (
            "coinbase_advanced_openapi.RetailBrokerageApi_GetPublicProductBook.request",
            Opens::Exchange,
        ),
        ("coinbase.ws.command.subscribe.level2", Opens::Subscription),
    ] {
        assert!(
            anonymous.waiting.iter().any(|wanted| {
                wanted.row == row
                    && wanted.opens == opens
                    && wanted.registries.contains("coinbase product")
            }),
            "the product's own name fills {row}"
        );
    }
    assert!(anonymous
        .left_out
        .iter()
        .all(|row| row.why != missing_charge));

    let keyed = recording::of(&catalog, "coinbase", true).unwrap();
    assert!(keyed.acts.is_empty());
    for channel in [
        "api.coinbase.com/api/v3/brokerage/accounts",
        "coinbase/advanced-trade/ws/user",
    ] {
        assert!(keyed
            .left_out
            .iter()
            .any(|row| row.channel == channel && row.why == missing_charge));
    }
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
/// for the group "All". Its request id is no part of the act: the custodian writes it, a count on
/// the session.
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

/// The socket's subscribe, told one step deeper than its command by the first channel it names:
/// each channel the telling names, with the row it leads to.
fn subscribe_rows(json: &serde_json::Value) -> Vec<(String, String)> {
    let socket = json["channels"]
        .as_array()
        .unwrap()
        .iter()
        .find(|channel| channel["flow"]["kind"] == "sent" && channel["flow"]["channel"] == SOCKET)
        .unwrap();
    socket["telling"]["kinds"]
        .as_array()
        .unwrap()
        .iter()
        .find(|kind| kind["token"]["value"] == "subscribe")
        .unwrap()["telling"]["kinds"]
        .as_array()
        .unwrap()
        .iter()
        .map(|kind| {
            (
                kind["token"]["value"].as_str().unwrap().to_owned(),
                kind["telling"]["row"].as_str().unwrap().to_owned(),
            )
        })
        .collect()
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

/// Kalshi's socket tells its subscribe one step deeper than its command, by the first channel it
/// names, each channel to a row of its own, and the member that is the telling is given the token
/// that leads there: so each row is taken once, with one act, the subscribe its channel names.
/// Where a second token leads to a row, one Kalshi's document does not name, the row is still
/// taken once and gives one act for each token, each once, and it is not left out.
#[test]
fn a_row_its_channel_tells_many_ways_is_taken_once() {
    let catalog = catalog();
    let json: serde_json::Value = serde_json::from_slice(&catalog).unwrap();
    let rows = subscribe_rows(&json);
    let row_of = |channel: &str| -> String {
        rows.iter()
            .find(|(told, _)| told == channel)
            .unwrap()
            .1
            .clone()
    };
    let acts_of = |recording: &Recording, row: &str| -> Vec<Node> {
        recording
            .acts
            .iter()
            .filter(|act| act.channel == SOCKET && act.row == row)
            .map(|act| act.frame.clone())
            .collect()
    };
    let kalshi = recording::of(&catalog, "kalshi", true).unwrap();
    for channel in ["trade", "ticker", "market_lifecycle_v2"] {
        assert!(
            acts_of(&kalshi, &row_of(channel)) == vec![subscribe(channel)],
            "{channel}: one act, the subscribe its channel names"
        );
    }
    let trade = row_of("trade");
    let stray = "a_channel_its_document_does_not_name";
    let mut told: Vec<String> = rows.iter().map(|(channel, _)| channel.clone()).collect();
    told.push(stray.to_owned());
    let retold = edited(|json| {
        told_by_first_channel(json, &told, |channel| {
            match rows.iter().find(|(named, _)| named == channel) {
                Some((_, row)) => row.clone(),
                None => trade.clone(),
            }
        })
    });
    let derived = recording::of(&retold, "kalshi", true).unwrap();
    let after = acts_of(&derived, &trade);
    assert_eq!(after.len(), 2, "an act for each token, each once");
    assert!(after.contains(&subscribe("trade")));
    assert!(after.contains(&subscribe(stray)));
    assert!(
        !derived
            .left_out
            .iter()
            .any(|left| left.row == trade && left.channel == SOCKET),
        "a row that gives acts on its channel is not left out there"
    );
}

/// A frame its channel tells as one row is that row's alone: the subscribe to trade is the trade
/// row's one act, and no other subscribe row, though its schema admits trade among the channels
/// Kalshi names, has an act for it.
#[test]
fn a_frame_its_channel_tells_as_another_row_is_that_row_s() {
    let kalshi = recording::of(&catalog(), "kalshi", true).unwrap();
    let trade: Vec<&Act> = kalshi
        .acts
        .iter()
        .filter(|act| act.channel == SOCKET && act.frame == subscribe("trade"))
        .collect();
    assert_eq!(trade.len(), 1, "one subscribe to trade");
    assert_eq!(trade[0].row, "kalshi.ws_v2.command.subscribe.trade");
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

/// NTP's client datagram, as RFC 4330 section 5 states a unicast client's request: LI 0, VN 4, Mode
/// 3 and every other field 0, without the transmit timestamp, which the custodian writes as the
/// datagram departs.
fn client_datagram() -> Node {
    let mut members = vec![
        ("li", number("0")),
        ("version", number("4")),
        ("mode", number("3")),
    ];
    for zero in [
        "stratum",
        "poll",
        "precision",
        "rootDelay",
        "rootDispersion",
        "refId",
        "referenceTs",
        "originTs",
        "receiveTs",
    ] {
        members.push((zero, number("0")));
    }
    object(members)
}

/// A number the catalog does not state is no part of any act: the desk asks the time server with
/// every field of the client's datagram the catalog states, and leaves out a read whose number only
/// a record of the tape can give, PMUS's market by its id, named as needing a value the catalog
/// does not state.
#[test]
fn a_number_the_catalog_does_not_state_is_no_part_of_any_act() {
    let catalog = catalog();
    let ntp = recording::of(&catalog, "cloudflare_ntp", false).unwrap();
    let act = find(&ntp, "ntp/v4", &client_datagram()).expect("the time server is asked");
    assert_eq!(act.opens, Opens::Exchange);
    assert_eq!(ntp.acts.len(), 1, "one datagram, every field stated");
    let pmus = recording::of(&catalog, "polymarket-us", false).unwrap();
    let by_id = "pmus_markets_openapi.MarketService_GetMarketsByID.request";
    assert!(!pmus.acts.iter().any(|act| act.row == by_id));
    assert!(pmus.left_out.contains(&LeftOut {
        row: by_id.to_owned(),
        channel: "gateway.polymarket.us/v1/market/id/{id}".to_owned(),
        why: "it needs a value the catalog does not state".to_owned(),
    }));
}

/// The custodian writes into each act the places its row carries, and those alone: Kalshi's socket
/// command its number on the connection, IBKR's account summary its request id, NTP's datagram its
/// transmit timestamp as it departs. A frame its channel tells as no row has no places told, and
/// neither has a channel nothing is sent on.
#[test]
fn the_custodian_writes_into_each_act_the_places_its_row_carries() {
    let catalog = catalog();
    let carrying = recording::Carrying::of(&catalog).unwrap();
    let place = |key: &str, writes: recording::Writes| {
        vec![recording::Carried {
            path: vec![key.to_owned()],
            writes,
        }]
    };
    assert_eq!(
        carrying.places("kalshi", SOCKET, &subscribe("ticker")),
        Ok(place("id", recording::Writes::Count).as_slice())
    );
    assert_eq!(
        carrying.places("cloudflare_ntp", "ntp/v4", &client_datagram()),
        Ok(place("transmitTs", recording::Writes::DepartureNtp64).as_slice())
    );
    let ibkr = recording::of(&catalog, "ibkr", false).unwrap();
    let summary = ibkr
        .acts
        .iter()
        .find(|act| act.row == "ibkr.tws_proto.req_account_summary")
        .expect("the account's summary is asked for");
    assert_eq!(
        carrying.places("ibkr", "ibkr/tws-api", &summary.frame),
        Ok(place("reqId", recording::Writes::Count).as_slice())
    );
    assert_eq!(
        carrying.places(
            "kalshi",
            SOCKET,
            &object(vec![("cmd", token("a command Kalshi does not name"))])
        ),
        Err(recording::Untold::NoRow)
    );
    assert_eq!(
        carrying.places(
            "kalshi",
            "a channel nothing is sent on",
            &subscribe("ticker")
        ),
        Err(recording::Untold::NoChannel)
    );
}
