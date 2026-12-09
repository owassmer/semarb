//! Where each channel's connection goes, from the servers the committed catalog states.

use std::collections::BTreeMap;
use std::fs;

use capture::endpoints::{served, NotServed};
use capture::Endpoint;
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
const KALSHI_YES_SCALE: &str = "kalshi/trade-api/ws/v2;use_yes_price=true";
const KALSHI_BALANCE: &str = "external-api.kalshi.com/trade-api/v2/portfolio/balance";

fn no_hosts() -> BTreeMap<String, Vec<String>> {
    BTreeMap::new()
}

/// A read goes to the one server its channel is served at, an NTP exchange to the one time server
/// Cloudflare names on the port RFC 5905 assigns; Kalshi's socket, served at two of Kalshi's
/// production servers, goes to the one the run names, and opens nothing where the run names none;
/// a channel no archived document places yet opens nothing; and a name for a server the catalog
/// does not state the channel is served at, Kalshi's demo among them, is refused by name.
#[test]
fn a_channel_goes_where_the_catalog_serves_it_and_among_several_where_the_run_names() {
    let channels = channels();
    let named = BTreeMap::from([(
        KALSHI_SOCKET.to_owned(),
        "external-api-ws.kalshi.com".to_owned(),
    )]);
    let endpoint = served(&channels, &named, &no_hosts()).unwrap();
    assert_eq!(
        endpoint("polymarket-us", "api.polymarket.us/v1/account/balances"),
        Some(Endpoint::Http {
            connect: "api.polymarket.us:443".to_owned(),
            server_name: "api.polymarket.us".to_owned(),
            host: "api.polymarket.us".to_owned(),
        })
    );
    assert_eq!(
        endpoint("kalshi", KALSHI_SOCKET),
        Some(Endpoint::Ws {
            connect: "external-api-ws.kalshi.com:443".to_owned(),
            server_name: "external-api-ws.kalshi.com".to_owned(),
            host: "external-api-ws.kalshi.com".to_owned(),
            target: "/trade-api/ws/v2".to_owned(),
        })
    );
    assert_eq!(
        endpoint("cloudflare_ntp", "ntp/v4"),
        Some(Endpoint::Ntp {
            connect: "time.cloudflare.com:123".to_owned(),
        })
    );
    assert_eq!(endpoint("pyth", "hermes.pyth.network/v2/price_feeds"), None);
    let unnamed = served(&channels, &BTreeMap::new(), &no_hosts()).unwrap();
    assert_eq!(unnamed("kalshi", KALSHI_SOCKET), None);
    assert_eq!(unnamed("kalshi", KALSHI_BALANCE), None);
    let demo = BTreeMap::from([(KALSHI_SOCKET.to_owned(), "demo-api.kalshi.co".to_owned())]);
    assert!(matches!(
        served(&channels, &demo, &no_hosts()),
        Err(NotServed::Channel { channel, host }) if channel == KALSHI_SOCKET && host == "demo-api.kalshi.co"
    ));
}

/// IBKR's gateway is served at four sockets on one host, so a run names its socket by host and
/// port: the gateway's session goes to the one named; a socket the catalog does not state is
/// refused, and so is the host alone, which names all four and so no one of them.
#[test]
fn a_gateway_s_socket_is_named_by_its_host_and_port() {
    let channels = channels();
    let named = |server: &str| BTreeMap::from([("ibkr/tws-api".to_owned(), server.to_owned())]);
    let endpoint = served(&channels, &named("127.0.0.1:4001"), &no_hosts()).unwrap();
    assert_eq!(
        endpoint("ibkr", "ibkr/tws-api"),
        Some(Endpoint::Tws {
            connect: "127.0.0.1:4001".to_owned(),
        })
    );
    assert!(served(&channels, &named("127.0.0.1:4003"), &no_hosts()).is_err());
    assert!(served(&channels, &named("127.0.0.1"), &no_hosts()).is_err());
}

/// An origin's channels served at both hosts of one exchange instance go to the host the run names
/// for the origin, one for each transport where they differ: Kalshi's REST reads to its REST host
/// and its socket to its socket host. A channel named for itself goes where it is named: the
/// yes-scale socket to the other production server, so the two connections of the book take two
/// paths. A host at which none of the origin's channels is served is refused, and so are two hosts
/// that each pick out a server of one channel.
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
    let named = BTreeMap::from([(
        KALSHI_YES_SCALE.to_owned(),
        "api.elections.kalshi.com".to_owned(),
    )]);
    let endpoint = served(&channels, &named, &hosts).unwrap();
    assert_eq!(
        endpoint("kalshi", KALSHI_BALANCE),
        Some(Endpoint::Http {
            connect: "external-api.kalshi.com:443".to_owned(),
            server_name: "external-api.kalshi.com".to_owned(),
            host: "external-api.kalshi.com".to_owned(),
        })
    );
    assert!(matches!(
        endpoint("kalshi", KALSHI_SOCKET),
        Some(Endpoint::Ws { connect, .. }) if connect == "external-api-ws.kalshi.com:443"
    ));
    assert!(matches!(
        endpoint("kalshi", KALSHI_YES_SCALE),
        Some(Endpoint::Ws { connect, target, .. })
            if connect == "api.elections.kalshi.com:443" && target == "/trade-api/ws/v2"
    ));
    let elsewhere = BTreeMap::from([("kalshi".to_owned(), vec!["demo-api.kalshi.co".to_owned()])]);
    assert!(matches!(
        served(&channels, &BTreeMap::new(), &elsewhere),
        Err(NotServed::Origin { origin, host }) if origin == "kalshi" && host == "demo-api.kalshi.co"
    ));
    let both = BTreeMap::from([(
        "kalshi".to_owned(),
        vec![
            "external-api-ws.kalshi.com".to_owned(),
            "api.elections.kalshi.com".to_owned(),
        ],
    )]);
    assert!(matches!(
        served(&channels, &BTreeMap::new(), &both),
        Err(NotServed::Ambiguous { .. })
    ));
}
