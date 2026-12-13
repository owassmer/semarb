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
pub(in crate::economic) fn original(depth: bool) -> View {
    atlanta(depth, false)
}

pub(in crate::economic) fn atlanta(depth: bool, two_dates: bool) -> View {
    let mut f = Fold::declared().expect("checked-in declarations");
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
    let mut records: Vec<Value> = rows.lines().map(|s| serde_json::from_str(s).unwrap()).collect();
    if two_dates {
        // Distinct measurement date on the same original contract list.
        // Controlled TWS binding, one lot on each side at the original
        // public prices. No claim of simultaneous executable depth.
        let list: Value = serde_json::from_slice(body).unwrap();
        let day = &list["complex_contracts"][4];
        assert_eq!(day["expiration"], "20261212");
        assert_eq!(day["strike"], 54.0);
        let mut wall = records.last().unwrap()["wall_ns"].as_u64().unwrap();
        let mut mono = records.last().unwrap()["mono_ns"].as_u64().unwrap();
        for (leg, right) in [("yes", "C"), ("no", "P")] {
            let conid = &day["contracts"][0][format!("conid_{leg}")];
            let name = format!("UHATL_121226_54_{}", leg.to_uppercase());
            for mut row in [
                json!({"kind":"contract","conid":conid,"right":right,"exchange":"FORECASTX"}),
                json!({"kind":"bbo","marketDataType":1,"bid":day[format!("bid_{leg}")].to_string(),"ask":day[format!("ask_{leg}")].to_string(),"bidSize":"1","askSize":"1"}),
            ] {
                wall += 1;
                mono += 1;
                row["wall_ns"] = json!(wall);
                row["mono_ns"] = json!(mono);
                row["localSymbol"] = json!(name);
                records.push(row);
            }
        }
    }
    for row in records {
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
fn atlanta_reusable_public_market_cannot_borrow_size_or_claims() -> Result<(), String> {
    use crate::economic::valuation::Frontier;
    let top = original(false);
    let frontier = Frontier::at(&top)?;
    let key = |name| scoped_key(listing(name).id());
    let yes = key("UHATL_121326_54_YES");
    let no = key("UHATL_121326_55_NO");
    let unquoted = Binder::new(&top, &frontier)?;
    assert!(unquoted.offers(&yes).is_empty());
    assert!(!unquoted.authority(&yes)?.is_empty());
    assert!(unquoted.publication(&[yes.clone(), no.clone()])?.is_none());
    let roster = [yes.clone(), no.clone()];
    let image = unquoted
        .ordinary(&roster)?
        .ok_or("missing native joint grades")?;
    let mut expected = vec![
        vec![Q::zero(), Q::one()],
        vec![Q::one(), Q::one()],
        vec![Q::one(), Q::zero()],
    ];
    assert_eq!(image.rows.len(), expected.len());
    assert!(expected.iter().all(|r| image.rows.contains(r)));
    assert!(image
        .sources
        .iter()
        .any(|s| s.registry == b"governing-document"));
    for k in &roster {
        assert!(unquoted
            .authority(k)?
            .iter()
            .all(|s| image.sources.contains(s)));
    }
    let reverse = unquoted
        .ordinary(&[no.clone(), yes.clone(), yes.clone()])?
        .unwrap();
    for r in &mut expected {
        r.reverse();
        r.push(r[1].clone());
    }
    assert!(
        reverse.rows.len() == expected.len() && reverse.rows.iter().all(|r| expected.contains(r))
    );
    assert!(reverse.sources == image.sources);
    let opposite = key("UHATL_121326_54_NO");
    let mirror = unquoted.ordinary(&[yes.clone(), opposite])?.unwrap();
    assert_eq!(mirror.rows.len(), 2);
    assert!(mirror.rows.iter().all(|r| r[0].add(&r[1]) == Q::one()));
    assert!(unquoted
        .ordinary(&[yes.clone(), key("undeclared")])?
        .is_none());
    let view = original(true);
    let mut f = Frontier::at(&view)?;
    let b = Binder::new(&view, &f)?;
    assert!(b.ordinary(&roster)?.as_ref() == Some(&image));
    let fresh = scan(&view)?;
    assert!(b
        .scan()?
        .proposals
        .iter()
        .map(|p| &p.receipt)
        .eq(fresh.proposals.iter().map(|p| &p.receipt)));
    let legs = [&yes, &no]
        .into_iter()
        .map(|claim| {
            let [offer] = b.offers(claim) else {
                panic!("unexpected route count")
            };
            assert!(offer.side == Side::Buy && offer.cumulative == offer.capacity);
            Request {
                listing: claim.clone(),
                origin: offer.origin.clone(),
                side: offer.side,
                limit: offer.limit.clone(),
                quantity: offer.lot.clone(),
            }
        })
        .collect::<Vec<_>>();
    assert!(unquoted.bind(&legs).is_err());
    let priced = b.bind(&legs)?;
    assert_eq!(priced.books.len(), 2);
    assert!(priced.books.iter().all(|s| priced.evidence.contains(s)));
    assert_eq!(priced.receipt["gross_by_asset"][0][1], "109/100");
    assert_eq!(b.bind(&legs)?.receipt, priced.receipt);
    // A real three-column ordinary strip with a conflicting sibling in
    // the middle. The two-leg hedge beats every singleton on the minimum
    // but still loses nine cents in the outer cells. Hold is separate.
    let mut requests = legs.clone();
    let sibling = key("UHATL_121326_55_YES");
    let ask = &b.offers(&sibling)[0];
    requests.insert(
        1,
        Request {
            listing: sibling,
            origin: ask.origin.clone(),
            side: ask.side,
            limit: ask.limit.clone(),
            quantity: ask.lot.clone(),
        },
    );
    let (z, o) = (Q::zero(), Q::one());
    let cells = vec![
        vec![z.clone(), z.clone(), o.clone()],
        vec![o.clone(), z.clone(), o.clone()],
        vec![o.clone(), o, z],
    ];
    let (mut records, mut reports) = (Vec::new(), Vec::new());
    let menu = b.portfolios(&requests, &cells, &mut records, &mut reports)?;
    assert_eq!(menu, vec![vec![0], vec![1], vec![2], vec![0, 2]]);
    assert_eq!(reports.last().unwrap()["minimum"], "-9/100");
    assert_eq!(reports.last().unwrap()["maximum"], "91/100");
    assert!(priced.evidence.iter().all(|s| records.contains(s)));
    assert!(unquoted
        .portfolios(&requests, &cells, &mut records, &mut reports)
        .is_err());
    assert!(b
        .portfolios(&requests[..2], &cells, &mut records, &mut reports)
        .is_err());
    let mut too_large = legs.clone();
    too_large[1].quantity = Q::from_u64(15);
    assert!(b.bind(&too_large).is_err());
    let rested = b.bind_resting(&too_large)?;
    assert_eq!(rested.receipt["orders"][1]["undisplayed"], "1");
    assert_eq!(rested.receipt["orders"][1]["gross_debit"], "81/20");
    let mut split = legs.clone();
    split.push(legs[0].clone());
    assert!(b.bind(&split).is_err());
    let mut crossed = legs.clone();
    crossed[1].listing = key("UHATL_121326_54_NO");
    assert!(b.bind(&crossed).is_err());
    let mut offgrid = legs.clone();
    offgrid[0].limit = number("0.811")?;
    assert!(b.bind(&offgrid).is_err());
    let mut broker_sell = legs.clone();
    broker_sell[1].side = Side::Sell;
    assert!(b.bind_resting(&broker_sell).is_err());
    let route = b.offers(&yes)[0].route_id;
    f.inventory.routes[usize::try_from(route - 1).unwrap()].capacity = Q::one();
    assert!(Binder::new(&view, &f).is_err());
    let mut foreign = Frontier::at(&view)?;
    foreign.cut += 1;
    assert!(Binder::new(&view, &foreign).is_err());
    Ok(())
}

/// Real contract, event and question bodies. Only the determination
/// sequence is an intervention. A label removes worlds from K, not from
/// the declared graph, and a correction restores them at the new cut.
#[test]
fn nominal_outcome_conditions_the_connected_roster_only() -> Result<(), String> {
    use crate::economic::valuation::Frontier;
    use exact::{
        num::PosQ,
        schema::FixBasis,
        unit::{Denominator, Dimension, UnitSpec},
    };
    let mut view = original(true);
    let key = |name| scoped_key(listing(name).id());
    let sibling = key("UHATL_121326_55_YES");
    let roster = [key("UHATL_121326_54_YES"), key("UHATL_121326_55_NO")];
    let read = |v: &View| -> Result<_, String> {
        let f = Frontier::at(v)?;
        let b = Binder::new(v, &f)?;
        assert_eq!(b.ordinary(&roster)?.unwrap().rows.len(), 3);
        b.joint(&roster)?.ok_or("missing joint".into())
    };
    let before = read(&view)?;
    let settle = |v: &mut View, preliminary, basis, value| {
        let seq = v.cut_u64();
        let stamp = v.last_stamp().unwrap();
        v.apply(
            seq,
            Stamp {
                wall_ns: stamp.wall_ns + 1,
                monotonic_ns: stamp.monotonic_ns + 1,
            },
            &Event::Determination {
                listing: listing("UHATL_121326_55_YES"),
                value,
                unit: UnitSpec::of(
                    Dimension::Asset {
                        asset: Asset::of(Scoped::of(b"asset", b"USD")),
                    },
                    Denominator::Of {
                        dimension: Dimension::Count,
                    },
                    PosQ::one(),
                ),
                label: "controlled".to_owned(),
                basis: Some(basis),
                preliminary,
                stated_underlying: None,
            },
        );
        seq
    };
    settle(&mut view, true, FixBasis::Nominal, Q::one());
    assert!(read(&view)?.image == before.image);
    let mut exceptional = view.clone();
    settle(&mut exceptional, false, FixBasis::Review, Q::one());
    assert!(read(&exceptional)?.image == before.image);
    let seq = settle(&mut view, false, FixBasis::Nominal, Q::one());
    let learned = read(&view)?;
    assert!(learned.image.rows == [vec![Q::one(), Q::zero()]]);
    assert_eq!(learned.determinations.get(&sibling), Some(&seq));
    settle(&mut view, false, FixBasis::Nominal, Q::one());
    assert!(read(&view)?.image == learned.image);
    settle(&mut view, false, FixBasis::Nominal, Q::zero());
    let revoked = read(&view)?;
    assert!(revoked.image == before.image && revoked.determinations.is_empty());
    assert!(revoked.excluded.contains_key(&sibling));
    Ok(())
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
