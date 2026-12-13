//! Original public contract list and TWS BBO callbacks. Only in the
//! controlled branch are their values injected as one-level ladders.
//! These are neither raw depth receipts nor fills nor an authorized order.
use super::*;
use exact::{
    name::{Asset, Quantity, Scoped, Source},
    schema::{BookExtent, BookLevel, Param},
};
use intake::{
    forecast::number,
    order_wire::{OutboundOrderIntent, TimeInForce},
    Fold,
};
use tape::record::{Direction, Envelope, Record, Seq};
use view::{Event, Stamp};

fn listing(name: &str) -> Agreement {
    Agreement::of(Scoped::of(b"ibkr", name.as_bytes()))
}
fn original(depth: bool) -> View {
    let mut f = Fold::new();
    f.load_default_venue_terms().unwrap();
    let body = include_bytes!("fixtures/atl-public.json");
    assert_eq!(
        tape::blob::digest_hex(&tape::blob::sha256_bytes(body)),
        "9be00e268b12982769725c30ac3eb862d3cb0b7b7a33516295347688ca176531"
    );
    let seq = f.view().cut_u64();
    let out = f.take(&Envelope {
        seq: Seq(seq),
        stamp: tape::clock::Stamp {
            wall_ns: 1797119928267082956,
            monotonic_ns: 1,
        },
        record: Record::Frame {
            origin: "ibkr-public".into(),
            channel: "rest/prediction/contract/list:FORECASTX:853047310".into(),
            account: String::new(),
            direction: Direction::In,
            stream_id: 2,
            kind: 200,
            payload: body.to_vec(),
        },
    });
    assert!(
        out.decode_error.is_none(),
        "{:?}",
        out.decode_error.map(|e| e.detail)
    );
    let mut view = std::mem::take(f.view_mut());
    let rows = include_str!("fixtures/atl-tws.jsonl");
    assert_eq!(
        tape::blob::digest_hex(&tape::blob::sha256_bytes(rows.as_bytes())),
        "5534bc7e18534e7129bd8d62bc20e44186e7c0e9e0aa548b98f11da87f6e6088"
    );
    for line in rows.lines() {
        let row: Value = serde_json::from_str(line).unwrap();
        let stamp = Stamp {
            wall_ns: row["wall_ns"].as_u64().unwrap(),
            monotonic_ns: row["mono_ns"].as_u64().unwrap(),
        };
        let id = listing(row["localSymbol"].as_str().unwrap());
        let event = if row["kind"] == "contract" {
            let param = |key: &[u8], value: ParamValue| Param {
                quantity: Quantity::of(Scoped::of(b"term", key)),
                value,
            };
            let cid = row["conid"].as_u64().unwrap();
            let symbol = |name: &[u8], label: &[u8]| {
                param(
                    name,
                    ParamValue::Quantity {
                        quantity: Quantity::of(Scoped::of(name, label)),
                    },
                )
            };
            Event::ListingDeclared {
                listing: id,
                constituting_source: Source::of(Scoped::of(b"ibkr", b"tws")),
                params: vec![
                    param(
                        b"con_id",
                        ParamValue::Scalar {
                            value: Q::from_u64(cid),
                        },
                    ),
                    param(
                        b"contract",
                        ParamValue::Agreement {
                            agreement: Agreement::of(Scoped::of(
                                b"ibkr conid",
                                cid.to_string().as_bytes(),
                            )),
                        },
                    ),
                    param(
                        b"quote_currency",
                        ParamValue::Asset {
                            asset: Asset::of(Scoped::of(b"asset", b"USD")),
                        },
                    ),
                    symbol(b"exchange", row["exchange"].as_str().unwrap().as_bytes()),
                    symbol(b"sec_type", b"OPT"),
                    symbol(b"right", row["right"].as_str().unwrap().as_bytes()),
                ],
                legs: vec![],
            }
        } else {
            assert_eq!(row["marketDataType"], 1);
            let q = |k: &str| number(row[k].as_str().unwrap()).unwrap();
            Event::BookSnapshot {
                origin: "ibkr".into(),
                listing: id,
                stream_id: 3,
                extent: if depth {
                    BookExtent::Full
                } else {
                    BookExtent::Top
                },
                bids: vec![BookLevel {
                    price: q("bid"),
                    qty: q("bidSize"),
                }],
                asks: vec![BookLevel {
                    price: q("ask"),
                    qty: q("askSize"),
                }],
                sequence: None,
            }
        };
        view.apply(view.cut_u64(), stamp, &event);
    }
    view
}

#[test]
fn atlanta_separate_strikes_use_one_resource_per_side() -> Result<(), String> {
    let top = original(false);
    assert_eq!(top.top_quotes().len(), 4);
    assert!(discover(&top)?.is_empty());
    let mut view = original(true);
    let s = scan(&view)?;
    let singles: Vec<_> = s.proposals.iter().filter(|p| p.legs.len() == 1).collect();
    assert_eq!(singles.len(), 4);
    for p in singles {
        assert_eq!(p.cells.len(), 3);
        assert!(p.ordinary.contains(&vec![Q::one()]) && p.ordinary.contains(&vec![Q::zero()]));
        assert!(p.legs[0].quantity == Q::one());
        assert!(p.receipt["orders"][0]["question"]["separating"]
            .as_array()
            .is_some_and(Vec::is_empty));
    }
    let find = |a: &Order| a.listing.1 == b"UHATL_121326_54_YES";
    let candidate = s
        .proposals
        .iter()
        .find(|p| {
            p.legs.iter().any(find) && p.legs.iter().any(|o| o.listing.1 == b"UHATL_121326_55_NO")
        })
        .ok_or_else(|| format!("no native sibling: {:?}", s.reports))?;
    // A declaration alone does not fix the observed quantity. Exercise
    // the separate native binder on retained bytes without manufacturing a
    // measurement in the producer or inserting it in the actual scan.
    assert!(candidate.publication.is_none());
    let published = &candidate.legs[0].authority;
    let site = published.first().unwrap();
    let row = candidate.ordinary[0].clone();
    let control = Trigger {
        seq: site.seq,
        sha256: site.sha256,
        sources: published.clone(),
        ordinary: vec![row.clone(), row.clone()],
    };
    assert!(control.clone().bind(&view, candidate)?.ordinary == [row]);
    let mut changed = control.clone();
    changed.sha256[0] ^= 1;
    assert!(changed.bind(&view, candidate).is_err());
    let mut future = control.clone();
    future.seq = view.cut_u64();
    future.sources[0].seq = future.seq;
    assert!(future.bind(&view, candidate).is_err());
    let mut foreign = control.clone();
    foreign.ordinary.push(vec![Q::zero(), Q::zero()]);
    assert!(foreign.bind(&view, candidate).is_err());
    let mut partial = control;
    partial.ordinary[0].pop();
    assert!(partial.bind(&view, candidate).is_err());
    let receipt = &candidate.receipt;
    eprintln!("ATL reports {:?} execution {}", s.reports, receipt);
    assert_eq!(candidate.legs.len(), 2);
    assert_eq!(candidate.cells.len(), 5);
    assert!(
        candidate.ordinary
            == vec![
                vec![Q::zero(), Q::one()],
                vec![Q::zero(), Q::one()],
                vec![Q::one(), Q::one()],
                vec![Q::one(), Q::one()],
                vec![Q::one(), Q::zero()]
            ]
    );
    assert_eq!(receipt["gross_draw"], "109/100");
    let at = view.current_utc().unwrap();
    let origin = "ibkr";
    let no = listing("UHATL_121326_55_NO");
    let yes = listing("UHATL_121326_55_YES");
    let authority = view.book(origin, &yes).unwrap();
    let issued = authority.cut;
    assert_ne!(issued, view.book(origin, &no).unwrap().cut);
    assert_eq!(candidate.legs[1].book_seq, issued);
    let inv = view.liquidity_inventory(&at);
    assert_eq!((inv.resources.len(), inv.routes.len()), (4, 8));
    for (i, (leg, (price, debit, cid))) in candidate
        .legs
        .iter()
        .zip([("0.81", "41/50", 954926347), ("0.26", "27/100", 954926357)])
        .enumerate()
    {
        assert!(
            leg.side == Side::Buy
                && leg.limit == number(price)?
                && leg.close_ns == 1797220740000000000
        );
        assert_eq!(receipt["orders"][i]["gross_debit"], debit);
        let order = OutboundOrderIntent {
            origin: leg.origin.clone(),
            account: "control".into(),
            client_order_id: format!("control-{i}"),
            listing_code: String::from_utf8(leg.listing.1.clone()).unwrap(),
            intent: view::OrderIntent::BuyLong,
            qty: leg.quantity.clone(),
            limit_price: leg.limit.clone(),
            worst_debit: number(debit)?,
            worst_loss: number(debit)?,
            time_in_force: TimeInForce::ImmediateOrCancel,
            post_only: false,
            deadline_monotonic_ns: 500000000000000,
        };
        let bytes = super::super::reserve::checked_wire(
            &view,
            &Asset::of(Scoped::of(b"asset", b"USD")),
            &order,
        )?;
        let wire: Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(wire["body"]["contract"]["con_id"], cid);
        assert_eq!(wire["body"]["action"], "BUY");
        let checked = intake::liquidity::admit_wire_liquidity(&view, origin, &wire["body"], &at)?;
        assert_eq!(checked.reservation.uses.len(), 1);
        let u = &checked.reservation.uses[0];
        assert_eq!(u.observation.cut, leg.book_seq);
        assert!(
            u.resource.canonical_listing.id().code()
                == if i == 0 {
                    b"UHATL_121326_54_YES"
                } else {
                    b"UHATL_121326_55_YES"
                }
        );
    }
    let stamp = view.last_stamp().unwrap();
    let invalidate = Event::BookSnapshot {
        origin: origin.into(),
        listing: yes,
        stream_id: 3,
        extent: BookExtent::Full,
        bids: vec![],
        asks: vec![],
        sequence: None,
    };
    view.apply(view.cut_u64(), stamp, &invalidate);
    assert!(discover(&view)?
        .iter()
        .all(|p| p.legs.iter().all(|o| o.listing != scoped_key(no.id()))));
    Ok(())
}
