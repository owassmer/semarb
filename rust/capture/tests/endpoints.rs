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

/// A read goes to the one server its channel is served at; Kalshi's socket, served at two of
/// Kalshi's production servers, goes to the one the run names, and opens nothing where the run
/// names none; a channel no archived document places yet opens nothing; and a name for a server the
/// catalog does not state the channel is served at, Kalshi's demo among them, is refused by name.
#[test]
fn a_channel_goes_where_the_catalog_serves_it_and_among_several_where_the_run_names() {
    let channels = channels();
    let named = BTreeMap::from([(
        KALSHI_SOCKET.to_owned(),
        "external-api-ws.kalshi.com".to_owned(),
    )]);
    let endpoint = served(&channels, &named).unwrap();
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
    assert_eq!(endpoint("cloudflare_ntp", "ntp/v4"), None);
    let unnamed = served(&channels, &BTreeMap::new()).unwrap();
    assert_eq!(unnamed("kalshi", KALSHI_SOCKET), None);
    let demo = BTreeMap::from([(KALSHI_SOCKET.to_owned(), "demo-api.kalshi.co".to_owned())]);
    assert!(matches!(
        served(&channels, &demo),
        Err(NotServed { channel, host }) if channel == KALSHI_SOCKET && host == "demo-api.kalshi.co"
    ));
}

/// IBKR's gateway is served at four sockets on one host, so a run names its socket by host and
/// port: the gateway's session goes to the one named; a socket the catalog does not state is
/// refused, and so is the host alone, which names all four and so no one of them.
#[test]
fn a_gateway_s_socket_is_named_by_its_host_and_port() {
    let channels = channels();
    let named = |server: &str| BTreeMap::from([("ibkr/tws-api".to_owned(), server.to_owned())]);
    let endpoint = served(&channels, &named("127.0.0.1:4001")).unwrap();
    assert_eq!(
        endpoint("ibkr", "ibkr/tws-api"),
        Some(Endpoint::Tws {
            connect: "127.0.0.1:4001".to_owned(),
        })
    );
    assert!(served(&channels, &named("127.0.0.1:4003")).is_err());
    assert!(served(&channels, &named("127.0.0.1")).is_err());
}
