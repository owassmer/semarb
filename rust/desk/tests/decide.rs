//! End-to-end integration tests for `desk::decide`:
//! - Venue-enforced `MutuallyExclusiveEvent` short-basket certification & non-exhaustive buy refusal;
//! - Compiled governing-text `SharedValue` threshold-ladder inversion certification;
//! - Single-listing crossed L2 book certification & active-maintenance exclusion;
//! - Cross-venue `SemanticClause` equivalence & monotone void widening;
//! - Exact rounded-UP decimal formatting and canonical `capture::orders` JSON submission generation.

use std::fs;
use std::path::PathBuf;

use desk::decide::{
    build_order_submissions, evaluate_semantic_clauses, format_q_decimal_ceil,
    inspect_scopes as decide_view, DecideConfig, ScopeStatus,
};
use desk::Desk;
use exact::name::{Agreement, Asset, Quantity, Scoped, Source};
use exact::num::{PosMag, Sign, Q};
use exact::schema::{BookExtent, BookLevel, Param, ParamValue};
use exact::text::Text;
use proposer::{ConstraintAuthority, SemanticClause, SemanticConstraint};
use reading::corpus::Corpus;
use tape::record::{Direction, Record};
use tape::store::{TapeConfig, TapeWriter};
use view::{Event, Stamp, View};

fn q(n: u64, d: u64) -> Q {
    Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(d).expect("nz"))
}

fn usd() -> Asset {
    Asset::of(Scoped::of(b"asset", b"USD"))
}

fn kalshi_market(code: &str) -> Agreement {
    Agreement::of(Scoped::of(b"kalshi market", code.as_bytes()))
}

fn kalshi_event(code: &str) -> Agreement {
    Agreement::of(Scoped::of(b"kalshi event", code.as_bytes()))
}

fn pmus_market(slug: &str) -> Agreement {
    Agreement::of(Scoped::of(b"polymarket-us market", slug.as_bytes()))
}

fn term_param(name: &[u8], value: ParamValue) -> Param {
    Param {
        quantity: Quantity::of(Scoped::of(b"term", name)),
        value,
    }
}

fn stamp(cut: u64) -> Stamp {
    Stamp {
        wall_ns: 1_796_860_000_000_000_000 + cut * 1_000_000,
        monotonic_ns: 1_000_000 + cut * 1_000_000,
    }
}

fn seed_funded_kalshi_view() -> View {
    let mut view = View::new();
    let sources_dir = intake::terms::locate_sources_dir().expect("rows/sources dir");
    for ev in intake::terms::load_venue_terms_dir(&sources_dir).expect("load venue terms") {
        view.apply(
            0,
            Stamp {
                wall_ns: 0,
                monotonic_ns: 0,
            },
            &ev,
        );
    }
    view.apply(
        1,
        stamp(1),
        &Event::BalanceAttested {
            origin: "kalshi".to_owned(),
            account: "acct-1".to_owned(),
            asset: usd(),
            total_cash: Some(Q::from_u64(500)),
            available: Some(Q::from_u64(500)),
            hold: Some(Q::zero()),
            net_liquidation: None,
        },
    );
    view.apply(
        2,
        stamp(2),
        &Event::WordStated {
            bound_asset: usd(),
            bound_loss: Q::from_u64(100),
            acting: vec!["kalshi".to_owned(), "polymarket-us".to_owned()],
        },
    );
    view
}

fn kalshi_fee_params() -> Vec<Param> {
    vec![
        term_param(
            b"fee_type",
            ParamValue::Quantity {
                quantity: Quantity::of(Scoped::of(b"kalshi fee_type", b"quadratic")),
            },
        ),
        term_param(b"fee_multiplier", ParamValue::Scalar { value: Q::one() }),
    ]
}

#[test]
fn mutually_exclusive_event_certifies_short_surplus_and_kills_non_exhaustive_buy_basket() {
    let mut view = seed_funded_kalshi_view();
    let ev_sell = kalshi_event("EV-OVERBID");
    let ev_buy = kalshi_event("EV-CHEAP-NONEXH");
    let src = Source::of(Scoped::of(b"kalshi", b"rulebook"));

    // Event 1: 3 mutually exclusive markets with bids at $0.45 each (sum $1.35 > $1.00 + fees)
    // Selling 10 of each collects $13.50 - fees and pays at most $10.00 in every AtMostOne world!
    for (idx, ticker) in ["EV-OVERBID-A", "EV-OVERBID-B", "EV-OVERBID-C"]
        .iter()
        .enumerate()
    {
        let cut = 10 + u64::try_from(idx).expect("idx");
        view.apply(
            cut,
            stamp(cut),
            &Event::ListingDeclared {
                listing: kalshi_market(ticker),
                constituting_source: src.clone(),
                params: vec![
                    term_param(b"quote_currency", ParamValue::Asset { asset: usd() }),
                    term_param(
                        b"event",
                        ParamValue::Agreement {
                            agreement: ev_sell.clone(),
                        },
                    ),
                    term_param(b"mutually_exclusive", ParamValue::Flag { value: true }),
                    term_param(b"notional value", ParamValue::Scalar { value: Q::one() }),
                    term_param(b"full_payout", ParamValue::Scalar { value: Q::one() }),
                    term_param(b"price_tick", ParamValue::Scalar { value: q(1, 100) }),
                    term_param(b"least_fill", ParamValue::Scalar { value: q(1, 100) }),
                    term_param(
                        b"fee_type",
                        ParamValue::Quantity {
                            quantity: Quantity::of(Scoped::of(b"kalshi fee_type", b"quadratic")),
                        },
                    ),
                    term_param(b"fee_multiplier", ParamValue::Scalar { value: Q::one() }),
                ],
                legs: Vec::new(),
            },
        );
        view.apply(
            cut + 10,
            stamp(cut + 10),
            &Event::BookSnapshot {
                origin: "kalshi".to_owned(),
                stream_id: 1,
                listing: kalshi_market(ticker),
                extent: BookExtent::Full,
                bids: vec![BookLevel {
                    price: q(45, 100),
                    qty: Q::from_u64(10),
                }],
                asks: vec![BookLevel {
                    price: q(50, 100),
                    qty: Q::from_u64(10),
                }],
                sequence: Some(1),
            },
        );
    }

    // Event 2: 3 mutually exclusive markets with asks at $0.25 each (sum $0.75 < $1.00),
    // bids at $0.20 (sum $0.60 < $1.00). Because AtMostOne includes the all-NO (0,0,0) world,
    // buying all 3 has NO certified surplus -> MUST be PROVABLY DEAD (`U = 0`)!
    for (idx, ticker) in ["EV-CHEAP-A", "EV-CHEAP-B", "EV-CHEAP-C"]
        .iter()
        .enumerate()
    {
        let cut = 40 + u64::try_from(idx).expect("idx");
        view.apply(
            cut,
            stamp(cut),
            &Event::ListingDeclared {
                listing: kalshi_market(ticker),
                constituting_source: src.clone(),
                params: vec![
                    term_param(b"quote_currency", ParamValue::Asset { asset: usd() }),
                    term_param(
                        b"event",
                        ParamValue::Agreement {
                            agreement: ev_buy.clone(),
                        },
                    ),
                    term_param(b"mutually_exclusive", ParamValue::Flag { value: true }),
                    term_param(b"notional value", ParamValue::Scalar { value: Q::one() }),
                    term_param(b"full_payout", ParamValue::Scalar { value: Q::one() }),
                    term_param(b"price_tick", ParamValue::Scalar { value: q(1, 100) }),
                    term_param(b"least_fill", ParamValue::Scalar { value: q(1, 100) }),
                    term_param(
                        b"fee_type",
                        ParamValue::Quantity {
                            quantity: Quantity::of(Scoped::of(b"kalshi fee_type", b"quadratic")),
                        },
                    ),
                    term_param(b"fee_multiplier", ParamValue::Scalar { value: Q::one() }),
                ],
                legs: Vec::new(),
            },
        );
        view.apply(
            cut + 10,
            stamp(cut + 10),
            &Event::BookSnapshot {
                origin: "kalshi".to_owned(),
                stream_id: 1,
                listing: kalshi_market(ticker),
                extent: BookExtent::Full,
                bids: vec![BookLevel {
                    price: q(20, 100),
                    qty: Q::from_u64(10),
                }],
                asks: vec![BookLevel {
                    price: q(25, 100),
                    qty: Q::from_u64(10),
                }],
                sequence: Some(1),
            },
        );
    }

    let summary = decide_view(&view, &Corpus::default(), None, &DecideConfig::default());
    assert_eq!(summary.certified_surplus, 1);
    assert_eq!(summary.provably_dead, 1);
    assert_eq!(summary.refuted, 0);
    assert_eq!(summary.rejected, 0);

    let sell_dec = summary
        .decisions
        .iter()
        .find(|d| d.id == "me:kalshi:EV-OVERBID")
        .expect("sell event decision");
    match &sell_dec.status {
        ScopeStatus::CertifiedSurplus {
            floor,
            legs,
            partial_fill_worst,
            fragility_order,
            pool_funded,
            word_admitted,
            ..
        } => {
            assert!(floor.is_positive(), "expected positive after-fee floor");
            assert_eq!(legs.len(), 3);
            assert_eq!(fragility_order.len(), 3);
            assert!(partial_fill_worst.is_some());
            assert!(*pool_funded);
            assert!(*word_admitted);
        }
        ScopeStatus::ProvablyDead { .. }
        | ScopeStatus::OpenGap { .. }
        | ScopeStatus::Refuted { .. }
        | ScopeStatus::Rejected { .. } => {
            panic!("EV-OVERBID must certify positive surplus")
        }
    }

    let buy_dec = summary
        .decisions
        .iter()
        .find(|d| d.id == "me:kalshi:EV-CHEAP-NONEXH")
        .expect("buy event decision");
    assert!(matches!(buy_dec.status, ScopeStatus::ProvablyDead { .. }));

    // Build canonical capture::orders JSON submissions and check fields.
    let eval_at = view.current_utc().expect("view current_utc");
    let payloads = build_order_submissions(sell_dec, &view, &eval_at, 9_999_999_999, "sub-test")
        .expect("submissions");
    assert_eq!(payloads.len(), 3);
    for (idx, raw) in payloads.iter().enumerate() {
        let v: serde_json::Value = serde_json::from_slice(raw).expect("valid json");
        assert_eq!(v["client_order_id"], format!("sub-test-{idx}"));
        assert_eq!(v["origin"], "kalshi");
        assert_eq!(v["method"], "POST");
        assert_eq!(v["target"], "/trade-api/v2/portfolio/events/orders");
        assert_eq!(v["body"]["client_order_id"], format!("sub-test-{idx}"));
        assert_eq!(v["body"]["side"], "ask");
        assert_eq!(v["body"]["time_in_force"], "immediate_or_cancel");
        assert_eq!(v["body"]["self_trade_prevention_type"], "taker_at_cross");
    }
}

#[test]
fn conditional_shared_value_does_not_certify_and_maintenance_excludes_venue() {
    let mut view = seed_funded_kalshi_view();
    let src = Source::of(Scoped::of(b"kalshi", b"rulebook"));

    // Two Kalshi binary threshold markets sharing one compiled comparison coordinate:
    // M-100: If Index X is above 100, then the market resolves to Yes. (ask $0.40 -> cheaper!)
    // M-200: If Index X is above 200, then the market resolves to Yes. (bid $0.65 -> inverted!)
    let specs = [
        (
            "LAD-100",
            Q::from_u64(100),
            "If Index X is above 100, then the market resolves to Yes.",
            q(35, 100),
            q(40, 100),
        ),
        (
            "LAD-200",
            Q::from_u64(200),
            "If Index X is above 200, then the market resolves to Yes.",
            q(65, 100),
            q(70, 100),
        ),
    ];
    for (i, (ticker, strike, rule, bid, ask)) in specs.iter().enumerate() {
        let cut = 10 + u64::try_from(i).expect("i");
        view.apply(
            cut,
            stamp(cut),
            &Event::ListingDeclared {
                listing: kalshi_market(ticker),
                constituting_source: src.clone(),
                params: vec![
                    term_param(b"quote_currency", ParamValue::Asset { asset: usd() }),
                    term_param(
                        b"market type",
                        ParamValue::Quantity {
                            quantity: Quantity::of(Scoped::of(b"kalshi market type", b"binary")),
                        },
                    ),
                    term_param(
                        b"settlement bounds",
                        ParamValue::Quantity {
                            quantity: Quantity::of(Scoped::of(
                                b"kalshi settlement bounds",
                                b"default",
                            )),
                        },
                    ),
                    term_param(
                        b"strike type",
                        ParamValue::Quantity {
                            quantity: Quantity::of(Scoped::of(b"kalshi strike type", b"greater")),
                        },
                    ),
                    term_param(
                        b"floor strike",
                        ParamValue::Scalar {
                            value: strike.clone(),
                        },
                    ),
                    term_param(b"notional value", ParamValue::Scalar { value: Q::one() }),
                    term_param(b"full_payout", ParamValue::Scalar { value: Q::one() }),
                    term_param(b"price_tick", ParamValue::Scalar { value: q(1, 100) }),
                    term_param(b"least_fill", ParamValue::Scalar { value: q(1, 100) }),
                    term_param(
                        b"fee_type",
                        ParamValue::Quantity {
                            quantity: Quantity::of(Scoped::of(b"kalshi fee_type", b"quadratic")),
                        },
                    ),
                    term_param(b"fee_multiplier", ParamValue::Scalar { value: Q::one() }),
                    term_param(
                        b"primary rules",
                        ParamValue::Inline {
                            source: Source::of(Scoped::of(
                                b"kalshi rules_primary",
                                ticker.as_bytes(),
                            )),
                            text: Text::from_bytes(rule.as_bytes()),
                        },
                    ),
                ],
                legs: Vec::new(),
            },
        );
        view.apply(
            cut + 10,
            stamp(cut + 10),
            &Event::BookSnapshot {
                origin: "kalshi".to_owned(),
                stream_id: 1,
                listing: kalshi_market(ticker),
                extent: BookExtent::Full,
                bids: vec![BookLevel {
                    price: bid.clone(),
                    qty: Q::from_u64(20),
                }],
                asks: vec![BookLevel {
                    price: ask.clone(),
                    qty: Q::from_u64(20),
                }],
                sequence: Some(1),
            },
        );
    }

    let summary = decide_view(&view, &Corpus::default(), None, &DecideConfig::default());
    assert_eq!(summary.certified_surplus, 0);
    let economic = summary.economic.as_ref().expect("joint native decision");
    assert!(!economic.admitted);
    assert!(economic
        .obligations
        .iter()
        .any(|o| o.required == "all governing payout bases and source closure"));
    let lad = summary
        .decisions
        .iter()
        .find(|d| d.id == "ladder:0")
        .expect("compiled ladder scope");
    assert!(matches!(lad.status, ScopeStatus::Rejected { .. }));

    // Activating exchange maintenance must suppress the venue completely.
    view.apply(
        100,
        stamp(100),
        &Event::Maintenance {
            origin: "kalshi".to_owned(),
            active: true,
        },
    );
    let paused = decide_view(&view, &Corpus::default(), None, &DecideConfig::default());
    assert_eq!(paused.active_full_books, 0);
    assert_eq!(paused.scopes_evaluated, 0);
}

#[test]
fn cross_venue_semantic_clauses_certify_equivalence_and_monotone_void_kills_phantom_arb() {
    let mut view = seed_funded_kalshi_view();
    view.apply(
        3,
        stamp(3),
        &Event::BalanceAttested {
            origin: "polymarket-us".to_owned(),
            account: "pmus-1".to_owned(),
            asset: usd(),
            total_cash: Some(Q::from_u64(500)),
            available: Some(Q::from_u64(500)),
            hold: Some(Q::zero()),
            net_liquidation: None,
        },
    );
    let k_mkt = kalshi_market("KXBTC-15M");
    let p_mkt = pmus_market("pmus-btc-15m");
    let k_src = Source::of(Scoped::of(b"kalshi", b"rulebook"));
    let p_src = Source::of(Scoped::of(b"polymarket-us", b"rulebook"));
    view.apply(
        8,
        stamp(8),
        &Event::ListingDeclared {
            listing: k_mkt.clone(),
            constituting_source: k_src,
            params: vec![
                term_param(b"quote_currency", ParamValue::Asset { asset: usd() }),
                term_param(b"full_payout", ParamValue::Scalar { value: Q::one() }),
                term_param(b"price_tick", ParamValue::Scalar { value: q(1, 100) }),
                term_param(b"least_fill", ParamValue::Scalar { value: q(1, 100) }),
                kalshi_fee_params()[0].clone(),
                kalshi_fee_params()[1].clone(),
            ],
            legs: Vec::new(),
        },
    );
    view.apply(
        9,
        stamp(9),
        &Event::ListingDeclared {
            listing: p_mkt.clone(),
            constituting_source: p_src,
            params: vec![
                term_param(b"quote_currency", ParamValue::Asset { asset: usd() }),
                term_param(b"price_tick", ParamValue::Scalar { value: q(1, 100) }),
                term_param(b"least_fill", ParamValue::Scalar { value: q(1, 100) }),
                term_param(
                    b"product_kind",
                    ParamValue::Quantity {
                        quantity: Quantity::of(Scoped::of(
                            b"polymarket-us product kind",
                            b"straight",
                        )),
                    },
                ),
            ],
            legs: Vec::new(),
        },
    );
    view.apply(
        10,
        stamp(10),
        &Event::BookSnapshot {
            origin: "kalshi".to_owned(),
            stream_id: 1,
            listing: k_mkt.clone(),
            extent: BookExtent::Full,
            bids: vec![BookLevel {
                price: q(65, 100),
                qty: Q::from_u64(10),
            }],
            asks: vec![BookLevel {
                price: q(70, 100),
                qty: Q::from_u64(10),
            }],
            sequence: Some(1),
        },
    );
    view.apply(
        11,
        stamp(11),
        &Event::BookSnapshot {
            origin: "polymarket-us".to_owned(),
            stream_id: 2,
            listing: p_mkt.clone(),
            extent: BookExtent::Full,
            bids: vec![BookLevel {
                price: q(35, 100),
                qty: Q::from_u64(10),
            }],
            asks: vec![BookLevel {
                price: q(40, 100),
                qty: Q::from_u64(10),
            }],
            sequence: Some(1),
        },
    );

    let legs = vec![
        ("kalshi".to_owned(), k_mkt),
        ("polymarket-us".to_owned(), p_mkt),
    ];
    let equiv = vec![SemanticClause {
        constraint: SemanticConstraint::Equivalent { left: 0, right: 1 },
        authority: ConstraintAuthority::Established,
    }];
    let dec = evaluate_semantic_clauses(
        "kalshi_vs_pmus_btc15m",
        &legs,
        &equiv,
        64,
        &view,
        &DecideConfig::default(),
    )
    .expect("semantic eval");
    assert!(matches!(
        dec.status,
        ScopeStatus::CertifiedSurplus {
            pool_funded: true,
            word_admitted: true,
            ..
        }
    ));

    // Adding single-venue void discretion on PMUS (leg 1 can void to 0 while Kalshi leg 0 pays 1)
    // widens Gamma monotonically with world (1, 0) and kills the Tier-1 spread arb!
    let mut with_void = equiv;
    with_void.push(SemanticClause {
        constraint: SemanticConstraint::VoidOrDiscretionAdmitted {
            indices: vec![1],
            void_payoff: Q::zero(),
        },
        authority: ConstraintAuthority::Established,
    });
    let dead = evaluate_semantic_clauses(
        "kalshi_vs_pmus_with_void",
        &legs,
        &with_void,
        64,
        &view,
        &DecideConfig::default(),
    )
    .expect("semantic void eval");
    assert!(matches!(dead.status, ScopeStatus::ProvablyDead { .. }));
}

#[test]
fn decimal_ceil_formatting_and_tape_backed_self_cross_refusal_work() {
    assert_eq!(format_q_decimal_ceil(&q(1, 3), 4).expect("dec"), "0.3334");
    assert_eq!(
        format_q_decimal_ceil(&q(46, 100), 4).expect("dec"),
        "0.4600"
    );
    assert_eq!(format_q_decimal_ceil(&Q::zero(), 4).expect("dec"), "0.0000");

    let dir = PathBuf::from("/tmp").join(format!(
        "sa-desk-decide-{}",
        tape::clock::now().monotonic_ns % 1_000_000
    ));
    let _ = fs::remove_dir_all(&dir);
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
    let bundle = intake::provenance::load_source_bundle(
        &intake::terms::locate_sources_dir().expect("source declarations"),
    )
    .expect("recordable source bundle");
    for frame in bundle.frames {
        writer
            .append(Record::Frame {
                stream_id: 0,
                origin: frame.origin,
                channel: frame.channel,
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: frame.payload,
            })
            .expect("record source evidence before dependent books");
    }
    // Write a Kalshi balance + crossed full L2 orderbook_snapshot (yes=0.60, no=0.60 -> bid 0.60 > ask 0.40!).
    writer
        .append(Record::Frame {
            stream_id: 1,
            origin: "kalshi".to_owned(),
            channel: "rest/balance".to_owned(),
            account: "acct".to_owned(),
            direction: Direction::In,
            kind: 200,
            payload: br#"{"balance":10000,"balance_dollars":"100.0000"}"#.to_vec(),
        })
        .expect("bal");
    writer
        .append(Record::Frame {
            stream_id: 1,
            origin: "kalshi".to_owned(),
            channel: "rest/series".to_owned(),
            account: String::new(),
            direction: Direction::In,
            kind: 200,
            payload:
                br#"{"series":{"ticker":"KXCROSS","fee_type":"quadratic","fee_multiplier":1}}"#
                    .to_vec(),
        })
        .expect("series");
    writer
        .append(Record::Frame {
            stream_id: 1,
            origin: "kalshi".to_owned(),
            channel: "rest/events".to_owned(),
            account: String::new(),
            direction: Direction::In,
            kind: 200,
            payload: br#"{"events":[{"event_ticker":"KXCROSS-EV","series_ticker":"KXCROSS","markets":[{"ticker":"KXCROSS-1","event_ticker":"KXCROSS-EV","notional_value_dollars":"1.0000","fractional_trading_enabled":true,"price_ranges":[{"start":"0.0000","end":"1.0000","step":"0.0100"}]}]}]}"#.to_vec(),
        })
        .expect("mkt");
    writer
        .append(Record::Frame {
            stream_id: 2,
            origin: "kalshi".to_owned(),
            channel: "ws/v2".to_owned(),
            account: String::new(),
            direction: Direction::In,
            kind: 1,
            payload: br#"{"type":"orderbook_snapshot","sid":1,"seq":1,"msg":{"market_ticker":"KXCROSS-1","yes_dollars_fp":[["0.60","10"]],"no_dollars_fp":[["0.60","10"]]}}"#.to_vec(),
        })
        .expect("snap");
    writer.flush().expect("flush live session tape");

    let mut desk = Desk::open_view_only(&dir).expect("open desk");
    desk.catch_up().expect("catch_up");
    let summary = decide_view(
        desk.view(),
        &Corpus::default(),
        None,
        &DecideConfig::default(),
    );
    assert_eq!(summary.certified_surplus, 0);
    assert!(summary
        .decisions
        .iter()
        .any(|d| d.id == "crossed:kalshi:KXCROSS-1"
            && matches!(d.status, ScopeStatus::Rejected { .. })));
    assert!(summary
        .economic
        .as_ref()
        .is_some_and(|d| !d.admitted && d.selected.is_empty()));

    // Sealing the capture session (`Record::Stopped`) MUST retire live session books cleanly.
    writer.close("done").expect("close");
    desk.catch_up().expect("catch_up stopped");
    assert_eq!(desk.stopped_reason(), Some("done"));
    assert!(
        desk.view().books().is_empty(),
        "Record::Stopped must retire live session books"
    );
    let _ = fs::remove_dir_all(&dir);
}
