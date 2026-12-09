//! The connections a run opens, from the servers the committed catalog states.

use std::collections::BTreeMap;
use std::fs;

use capture::endpoints::{served, NotServed};
use capture::{Endpoint, Served};
use codec::rows_description::{ChannelMeta, LoadedCatalog};

fn channels() -> Vec<ChannelMeta> {
    let bytes = fs::read(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../rows/compiled/full.json"
    ))
    .unwrap();
    LoadedCatalog::from_json_bytes(&bytes).unwrap().channels
}

const KALSHI_SOCKET: &str = "kalshi/trade-api/ws/v2";
const KALSHI_BALANCE: &str = "external-api.kalshi.com/trade-api/v2/portfolio/balance";

fn no_hosts() -> BTreeMap<String, Vec<String>> {
    BTreeMap::new()
}

/// The servers a run names for one channel, in order.
fn naming(channel: &str, servers: &[&str]) -> BTreeMap<String, Vec<String>> {
    BTreeMap::from([(
        channel.to_owned(),
        servers.iter().map(|server| (*server).to_owned()).collect(),
    )])
}

/// The connections the run opens to a channel of an origin's: each one's server, ordinal and
/// endpoint, in order.
fn to<'a>(opened: &'a [Served], origin: &str, channel: &str) -> Vec<(&'a str, u64, &'a Endpoint)> {
    opened
        .iter()
        .filter(|served| served.origin == origin && served.channel == channel)
        .map(|served| (served.server.as_str(), served.ordinal, &served.endpoint))
        .collect()
}

/// A read goes to the one server its channel is served at, by the host and port it connects to, an
/// NTP exchange to the one time server Cloudflare names on the port RFC 5905 assigns; Kalshi's
/// socket, served at two of Kalshi's production servers, goes to the one the run names, and opens
/// nothing where the run names none; a channel no archived document places yet opens nothing; and
/// a name for a server the catalog does not state the channel is served at, Kalshi's demo among
/// them, is refused by name.
#[test]
fn a_channel_goes_where_the_catalog_serves_it_and_among_several_where_the_run_names() {
    let channels = channels();
    let opened = served(
        &channels,
        &naming(KALSHI_SOCKET, &["external-api-ws.kalshi.com"]),
        &no_hosts(),
    )
    .unwrap();
    assert_eq!(
        to(
            &opened,
            "polymarket-us",
            "api.polymarket.us/v1/account/balances"
        ),
        vec![(
            "api.polymarket.us:443",
            0,
            &Endpoint::Http {
                connect: "api.polymarket.us:443".to_owned(),
                server_name: "api.polymarket.us".to_owned(),
                host: "api.polymarket.us".to_owned(),
            }
        )]
    );
    assert_eq!(
        to(&opened, "kalshi", KALSHI_SOCKET),
        vec![(
            "external-api-ws.kalshi.com:443",
            0,
            &Endpoint::Ws {
                connect: "external-api-ws.kalshi.com:443".to_owned(),
                server_name: "external-api-ws.kalshi.com".to_owned(),
                host: "external-api-ws.kalshi.com".to_owned(),
                target: "/trade-api/ws/v2".to_owned(),
            }
        )]
    );
    assert_eq!(
        to(&opened, "cloudflare_ntp", "ntp/v4"),
        vec![(
            "time.cloudflare.com:123",
            0,
            &Endpoint::Ntp {
                connect: "time.cloudflare.com:123".to_owned(),
            }
        )]
    );
    assert!(to(&opened, "pyth", "hermes.pyth.network/v2/price_feeds").is_empty());
    let unnamed = served(&channels, &BTreeMap::new(), &no_hosts()).unwrap();
    assert!(to(&unnamed, "kalshi", KALSHI_SOCKET).is_empty());
    assert!(to(&unnamed, "kalshi", KALSHI_BALANCE).is_empty());
    assert!(matches!(
        served(&channels, &naming(KALSHI_SOCKET, &["demo-api.kalshi.co"]), &no_hosts()),
        Err(NotServed::Channel { channel, host }) if channel == KALSHI_SOCKET && host == "demo-api.kalshi.co"
    ));
}

/// A channel the run names two servers for opens a connection to each, so its two connections take
/// two paths; one server named twice opens two connections to it, ordinals 0 and 1, so a channel
/// served at one place is still carried twice. Each connection is named by the host and port it
/// connects to and its ordinal there.
#[test]
fn a_channel_opens_a_connection_for_each_server_named() {
    let channels = channels();
    let two_paths = served(
        &channels,
        &naming(
            KALSHI_SOCKET,
            &["external-api-ws.kalshi.com", "api.elections.kalshi.com"],
        ),
        &no_hosts(),
    )
    .unwrap();
    let opened: Vec<(&str, u64)> = to(&two_paths, "kalshi", KALSHI_SOCKET)
        .into_iter()
        .map(|(server, ordinal, _)| (server, ordinal))
        .collect();
    assert_eq!(
        opened,
        vec![
            ("external-api-ws.kalshi.com:443", 0),
            ("api.elections.kalshi.com:443", 0)
        ]
    );
    let one_place = served(
        &channels,
        &naming(
            KALSHI_SOCKET,
            &["external-api-ws.kalshi.com", "external-api-ws.kalshi.com"],
        ),
        &no_hosts(),
    )
    .unwrap();
    let opened: Vec<(&str, u64)> = to(&one_place, "kalshi", KALSHI_SOCKET)
        .into_iter()
        .map(|(server, ordinal, _)| (server, ordinal))
        .collect();
    assert_eq!(
        opened,
        vec![
            ("external-api-ws.kalshi.com:443", 0),
            ("external-api-ws.kalshi.com:443", 1)
        ]
    );
}

/// IBKR's gateway is served at four sockets on one host, so a run names its socket by host and
/// port: the gateway's session goes to the one named; a socket the catalog does not state is
/// refused, and so is the host alone, which names all four and so no one of them.
#[test]
fn a_gateway_s_socket_is_named_by_its_host_and_port() {
    let channels = channels();
    let opened = served(
        &channels,
        &naming("ibkr/tws-api", &["127.0.0.1:4001"]),
        &no_hosts(),
    )
    .unwrap();
    assert_eq!(
        to(&opened, "ibkr", "ibkr/tws-api"),
        vec![(
            "127.0.0.1:4001",
            0,
            &Endpoint::Tws {
                connect: "127.0.0.1:4001".to_owned(),
            }
        )]
    );
    assert!(served(
        &channels,
        &naming("ibkr/tws-api", &["127.0.0.1:4003"]),
        &no_hosts()
    )
    .is_err());
    assert!(served(
        &channels,
        &naming("ibkr/tws-api", &["127.0.0.1"]),
        &no_hosts()
    )
    .is_err());
}

/// An origin's channels served at both hosts of one exchange instance go to the host the run names
/// for the origin, one for each transport where they differ: Kalshi's REST reads to its REST host
/// and its socket to its socket host. A channel named for itself goes where it is named, over its
/// origin's host: the socket to the other production server, so a second connection of the book
/// takes another path. A host at which none of the origin's channels is served is refused.
#[test]
fn an_origin_s_host_takes_each_of_its_channels_served_there() {
    let channels = channels();
    let hosts = BTreeMap::from([(
        "kalshi".to_owned(),
        vec![
            "external-api.kalshi.com".to_owned(),
            "external-api-ws.kalshi.com".to_owned(),
        ],
    )]);
    let opened = served(&channels, &BTreeMap::new(), &hosts).unwrap();
    assert_eq!(
        to(&opened, "kalshi", KALSHI_BALANCE),
        vec![(
            "external-api.kalshi.com:443",
            0,
            &Endpoint::Http {
                connect: "external-api.kalshi.com:443".to_owned(),
                server_name: "external-api.kalshi.com".to_owned(),
                host: "external-api.kalshi.com".to_owned(),
            }
        )]
    );
    assert!(matches!(
        to(&opened, "kalshi", KALSHI_SOCKET).as_slice(),
        [(_, 0, Endpoint::Ws { connect, .. })] if connect == "external-api-ws.kalshi.com:443"
    ));
    let elections = served(
        &channels,
        &naming(KALSHI_SOCKET, &["api.elections.kalshi.com"]),
        &hosts,
    )
    .unwrap();
    assert!(matches!(
        to(&elections, "kalshi", KALSHI_SOCKET).as_slice(),
        [(_, 0, Endpoint::Ws { connect, target, .. })]
            if connect == "api.elections.kalshi.com:443" && target == "/trade-api/ws/v2"
    ));
    let elsewhere = BTreeMap::from([("kalshi".to_owned(), vec!["demo-api.kalshi.co".to_owned()])]);
    assert!(matches!(
        served(&channels, &BTreeMap::new(), &elsewhere),
        Err(NotServed::Origin { origin, host }) if origin == "kalshi" && host == "demo-api.kalshi.co"
    ));
}

/// The recording configuration names the REST endpoint and both socket endpoints at the origin.
/// A new channel name retains both independent socket paths and the REST endpoint stays single.
#[test]
fn origin_endpoints_carry_both_socket_paths_across_catalog_renames() {
    let mut channels = channels();
    let hosts = BTreeMap::from([(
        "kalshi".to_owned(),
        vec![
            "https://external-api.kalshi.com".to_owned(),
            "wss://external-api-ws.kalshi.com".to_owned(),
            "wss://api.elections.kalshi.com".to_owned(),
        ],
    )]);
    let renamed = "a channel at both of Kalshi's published socket endpoints";
    for channel in &mut channels {
        if channel.channel == KALSHI_SOCKET {
            channel.channel = renamed.to_owned();
        }
    }
    let opened = served(&channels, &BTreeMap::new(), &hosts).unwrap();
    assert_eq!(
        to(&opened, "kalshi", renamed)
            .into_iter()
            .map(|(server, _, _)| server)
            .collect::<Vec<_>>(),
        [
            "external-api-ws.kalshi.com:443",
            "api.elections.kalshi.com:443"
        ]
    );
    assert!(matches!(
        to(&opened, "kalshi", KALSHI_BALANCE).as_slice(),
        [("external-api.kalshi.com:443", 0, Endpoint::Http { .. })]
    ));
}

#[test]
fn the_origin_selects_its_gateway_by_port() {
    let channels = channels();
    let at = |host: &str| BTreeMap::from([("ibkr".to_owned(), vec![host.to_owned()])]);
    let opened = served(&channels, &BTreeMap::new(), &at("tcp://127.0.0.1:4001")).unwrap();
    assert!(matches!(
        to(&opened, "ibkr", "ibkr/tws-api").as_slice(),
        [("127.0.0.1:4001", 0, Endpoint::Tws { .. })]
    ));
    assert!(matches!(
        served(&channels, &BTreeMap::new(), &at("tcp://127.0.0.1")),
        Err(NotServed::Channel { .. })
    ));
}
