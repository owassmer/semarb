mod common;

use std::fs;
use std::path::{Path, PathBuf};

use codec::transport::{http1, BodyEnd, Endpoints};
use common::{clock, full, run, scratch, settings, KEY};
use exact::description::Code;
use exact::evidence::{Flow, Reading};
use exact::history::{Mechanism, Written};
use exact::name::Agreement;
use exact::num::{Int, Mag, PosMag, Sign, Q};
use exact::opt::Opt;
use exact::terms::DrawnOn;
use exact::text::Text;
use exact::tree::Segment;
use exact::view::{CashWindow, Force, Gave, Range, Read, Reply, View};
use intake::fold::{Fold, Took};
use serde_json::Value;
use tape::receipt::{self, Clock, Receipt};
use tape::record::{Frame, Why};

fn evidence() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/evidence")
}

fn json(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn frame(kind: u8, bytes: &[u8]) -> Frame {
    Frame {
        kind,
        bytes: bytes.to_vec(),
    }
}

// The captures retain the authenticated bodies, request targets and status, without the
// credentials. The marked key gives those requests one named test account through the door.
fn exchange(
    receipt: &Receipt,
    clock: &Clock,
    origin: &str,
    channel: &str,
    target: &str,
    response: (u64, &[u8]),
    signed: bool,
) {
    let host = channel.split_once('/').unwrap().0;
    let stream = receipt
        .open(
            origin,
            channel,
            http1::TRANSPORT,
            &format!("https://{host}"),
            clock(),
        )
        .unwrap();
    let address = Endpoints {
        local: "127.0.0.1:41200".to_owned(),
        peer: "127.0.0.1:443".to_owned(),
    };
    stream
        .received(frame(http1::ADDRESSES, &address.encode()), clock())
        .unwrap();
    let marker = if signed {
        format!("Authorization: <redacted scheme=ARCHIVE version=1 reusable=false wire_len=88 spki_sha256={KEY}>\r\n")
    } else {
        String::new()
    };
    let request = format!("GET {target} HTTP/1.1\r\nHost: {host}\r\n{marker}\r\n");
    stream
        .sent(frame(http1::REQUEST_PART, request.as_bytes()), clock())
        .unwrap();
    stream
        .sent(frame(http1::REQUEST_END, b""), clock())
        .unwrap();
    let (status, body) = response;
    let head = format!("HTTP/1.1 {status} Response\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n", body.len());
    stream
        .received(frame(http1::RESPONSE_HEAD_PART, head.as_bytes()), clock())
        .unwrap();
    stream
        .received(frame(http1::RESPONSE_HEAD_END, b""), clock())
        .unwrap();
    stream
        .received(frame(http1::BODY_PART, body), clock())
        .unwrap();
    let end = BodyEnd::StatedLength(u64::try_from(body.len()).unwrap()).encode();
    stream
        .received(frame(http1::BODY_END, &end), clock())
        .unwrap();
    stream.end(Why::Origin, clock()).unwrap();
}

fn account_replies(
    receipt: &Receipt,
    clock: &Clock,
    capture: &str,
    origin: &str,
    host: &str,
    paths: &[&str],
) {
    let directory = evidence().join("captures").join(capture);
    let manifest = json(&directory.join("manifest.json"));
    for entry in manifest["entries"].as_array().unwrap() {
        let path = entry["path"].as_str().unwrap();
        if !paths.contains(&path) {
            continue;
        }
        let query = entry["params"]
            .as_object()
            .unwrap()
            .iter()
            .map(|(k, v)| {
                let value = match v {
                    Value::String(value) => value.clone(),
                    Value::Number(_) | Value::Bool(_) => v.to_string(),
                    Value::Array(_) | Value::Object(_) | Value::Null => {
                        panic!("capture parameter {k} is not a scalar")
                    }
                };
                format!(
                    "{}={}",
                    codec::percent_encode(k),
                    codec::percent_encode(&value)
                )
            })
            .collect::<Vec<_>>()
            .join("&");
        let target = if query.is_empty() {
            path.to_owned()
        } else {
            format!("{path}?{query}")
        };
        let body = fs::read(directory.join(entry["file"].as_str().unwrap())).unwrap();
        exchange(
            receipt,
            clock,
            origin,
            &format!("{host}{path}"),
            &target,
            (entry["http_status"].as_u64().unwrap(), &body),
            true,
        );
    }
}

fn read_tape(directory: &Path) -> (Fold, Vec<Agreement>) {
    let mut fold = Fold::of_catalog(&full(), View::under).unwrap();
    let mut accounts = Vec::new();
    for record in common::deliveries(directory) {
        match fold.take(&record).unwrap() {
            Took::Gave {
                gave: Gave::World { held },
                ..
            } => {
                for statement in held {
                    if statement.force() == Force::Constitutive {
                        if let Written::Keeper { account, .. } =
                            &statement.stated().occurrence().written
                        {
                            if !accounts.contains(account) {
                                accounts.push(account.clone());
                            }
                        }
                    }
                }
            }
            Took::Gave {
                gave: Gave::Owed { owed },
                ..
            } => {
                let channel = match owed.flow() {
                    Flow::Received { channel, .. } | Flow::Sent { channel, .. } => channel,
                    Flow::Stated { channel } => channel,
                };
                let reader = match owed.reading() {
                    Reading::Codec => "codec".to_owned(),
                    Reading::Channel => "channel".to_owned(),
                    Reading::Row { index } => format!("row {index}"),
                    Reading::Statement => "statement".to_owned(),
                };
                let path: Vec<_> = owed
                    .place()
                    .iter()
                    .map(|segment| match segment {
                        Segment::Key { name } => String::from_utf8_lossy(name.bytes()).into_owned(),
                        Segment::Position { position } => position.to_string(),
                    })
                    .collect();
                panic!(
                    "archive exchange on {} was owed by the {reader} at {}",
                    String::from_utf8_lossy(channel.bytes()),
                    path.join(".")
                );
            }
            Took::Gave { .. } | Took::Carried { .. } | Took::Custody { .. } | Took::NotAfter => {}
        }
    }
    (fold, accounts)
}

fn amount(sign: Sign, numerator: u64, denominator: u64) -> Q {
    Q::from_u64_ratio(sign, numerator, PosMag::from_u64(denominator).unwrap())
}

fn balance() -> DrawnOn {
    DrawnOn {
        asset: Code {
            registry: Text::from_bytes(b"asset"),
            code: Text::from_bytes(b"USD"),
        },
        projection: Code {
            registry: Text::from_bytes(b"quantity"),
            code: Text::from_bytes(b"balance"),
        },
    }
}

#[test]
fn the_account_capture_reconciles_through_the_keeper_view() {
    let directory = scratch("pmus-keeper-cash");
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    for _ in 0..2 {
        account_replies(
            &tape.receipt(),
            &clock,
            "20261205T073848Z",
            "polymarket-us",
            "api.polymarket.us",
            &["/v1/account/balances", "/v1/portfolio/activities"],
        );
    }
    tape.close().unwrap();
    let (fold, accounts) = read_tape(&directory);
    fs::remove_dir_all(&directory).unwrap();
    let [account] = accounts.as_slice() else {
        panic!("one PMUS account")
    };
    let view = fold.view();
    let end = view.pages().last().expect("the archived last page");
    let Opt::Some { value: coverage } = view.coverage(&end.scope) else {
        panic!("the cursor chain reaches PMUS's stated last page");
    };
    assert_eq!(coverage.records.len(), 71);
    assert!(coverage.at == end.at);
    let mut anonymous = end.scope.clone();
    anonymous.credential = Opt::None;
    assert!(matches!(view.coverage(&anonymous), Opt::None));
    let read = Read::Whole {
        mechanism: Mechanism::Keeper {
            account: account.clone(),
        },
        range: Range {
            registry: Opt::None,
            through: Opt::None,
            list: Opt::Some {
                value: end.scope.clone(),
            },
        },
    };
    let Reply::Fixed { entries } = view.reply(&read) else {
        panic!("the keeper's entries over one completed traversal");
    };
    assert_eq!(entries.len(), 2676);
    let projection = balance();
    let movement = fold.view().cash_movement(
        account,
        &projection.asset,
        &CashWindow {
            after: None,
            through: None,
        },
    );
    let Opt::Some { value: attested } = fold.view().cash_attestation(account, &projection) else {
        panic!("keeper balance")
    };
    assert_eq!(movement.postings, 2676);
    assert!(attested.value == amount(Sign::Pos, 1_554_499, 10_000));
    assert!(movement
        .residual(&Q::zero(), &attested.value)
        .is_some_and(|amount| amount.is_zero()));
}

#[test]
fn dated_member_and_subaccount_postings_reconcile_through_the_keeper_view() {
    let directory = scratch("kalshi-keeper-cash");
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    for capture in ["20261205T0700Z", "20261205T073848Z"] {
        account_replies(
            &receipt,
            &clock,
            capture,
            "kalshi",
            "external-api.kalshi.com",
            &[
                "/trade-api/v2/portfolio/balance",
                "/trade-api/v2/portfolio/fills",
                "/trade-api/v2/portfolio/settlements",
                "/trade-api/v2/portfolio/deposits",
            ],
        );
    }
    tape.close().unwrap();
    let (fold, accounts) = read_tape(&directory);
    fs::remove_dir_all(&directory).unwrap();
    let projection = balance();
    let view = fold.view();
    let member = accounts
        .iter()
        .find(|account| account.id().registry() == b"kalshi credential")
        .unwrap();
    let subaccount = accounts
        .iter()
        .find(|account| account.id().registry() == b"kalshi subaccount")
        .unwrap();
    assert_eq!(
        accounts.len(),
        2,
        "the retained fills belong to one subaccount"
    );
    let window = CashWindow {
        after: Some(Int::of(Sign::Pos, Mag::from_u64(1_796_291_786_000_000_000))),
        through: None,
    };
    let included = view.cash_movement(member, &projection.asset, &window);
    let filled = view.cash_movement(subaccount, &projection.asset, &window);
    assert!(included.unplaced.is_empty() && filled.unplaced.is_empty());
    assert!(included.disputed.is_empty() && filled.disputed.is_empty());
    assert_eq!((included.postings, filled.postings), (179, 416));
    let opening = amount(Sign::Pos, 10_031, 100);
    let Opt::Some { value: attested } = view.cash_attestation(subaccount, &projection) else {
        panic!("keeper balance")
    };
    assert!(attested.value == amount(Sign::Pos, 226_911, 10_000));
    assert!(attested
        .value
        .sub(&opening.add(&included.total).add(&filled.total))
        .is_zero());
}

#[test]
fn an_events_page_declares_its_markets_before_their_books() {
    let directory = scratch("publisher-listings");
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let captured =
        json(&evidence().join("fixtures/polymarket-us/catalog/rest_events_price_range.json"));
    let body = serde_json::to_vec(&captured["payload"]).unwrap();
    exchange(
        &receipt,
        &clock,
        "polymarket-us",
        captured["channel"].as_str().unwrap(),
        captured["http_exchange"]["target"].as_str().unwrap(),
        (200, &body),
        false,
    );
    tape.close().unwrap();
    let (fold, _) = read_tape(&directory);
    fs::remove_dir_all(&directory).unwrap();
    let listings = fold.view().listings();
    assert_eq!(listings.len(), 28);
    for listing in listings {
        assert!(listing.agreement.id().registry() == b"polymarket-us market");
        assert!(!listing.terms.is_empty());
        assert!(listing
            .records
            .iter()
            .all(|record| record.compare(fold.view().next()) == exact::num::Cmp::Less));
        assert!(fold.view().listing(&listing.agreement).is_some());
    }
}

#[test]
fn coinbase_names_the_cash_projection_and_each_listed_product() {
    let directory = scratch("coinbase-products-and-balances");
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let archive = evidence().join("fixtures/coinbase");
    for (name, signed) in [
        ("account/rest_accounts.json", true),
        ("rest_product_spot.json", false),
        ("rest_product_cde_future.json", false),
    ] {
        let capture = json(&archive.join(name));
        let body = serde_json::to_vec(&capture["payload"]).unwrap();
        exchange(
            &receipt,
            &clock,
            "coinbase",
            capture["channel"].as_str().unwrap(),
            capture["http_exchange"]["target"].as_str().unwrap(),
            (200, &body),
            signed,
        );
    }
    tape.close().unwrap();
    let (fold, accounts) = read_tape(&directory);
    fs::remove_dir_all(&directory).unwrap();
    let view = fold.view();
    let reported = |name| DrawnOn {
        asset: Code {
            registry: Text::from_bytes(b"asset"),
            code: Text::from_bytes(b"CBETH"),
        },
        projection: Code {
            registry: Text::from_bytes(b"quantity"),
            code: Text::from_bytes(name),
        },
    };
    assert_eq!(accounts.len(), 3);
    let matching = accounts
        .iter()
        .find(|account| {
            matches!(
                view.cash_attestation(account, &reported(b"available balance")),
                Opt::Some { .. }
            )
        })
        .unwrap();
    let Opt::Some { value: available } =
        view.cash_attestation(matching, &reported(b"available balance"))
    else {
        panic!("CBETH available")
    };
    let Opt::Some { value: held } =
        view.cash_attestation(matching, &reported(b"pending transfer hold"))
    else {
        panic!("CBETH hold")
    };
    assert!(available.value == amount(Sign::Pos, 42_673_136, 10_000_000_000_000_000));
    assert!(held.value.is_zero());
    let products = view.listings();
    assert_eq!(products.len(), 2);
    for product in products {
        assert!(matches!(
            product.agreement.id().code(),
            b"BTC-USD" | b"BIP-20DEC30-CDE"
        ));
        assert!(!product.terms.is_empty());
    }
}
