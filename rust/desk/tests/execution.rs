//! Retained native keeper records. Reblocking changes receipt order but never
//! the recorded order, fill, commission or settlement identifiers.
use desk::execution::ExecutionJournal;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use tape::record::{Direction, Record};
use tape::store::{TapeConfig, TapeWriter};

struct Tape(PathBuf);
impl Drop for Tape {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}
fn tape() -> (Tape, TapeWriter) {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let p = std::env::temp_dir().join(format!(
        "execution-{}-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns,
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    let w = TapeWriter::open(&p, TapeConfig::unbounded()).unwrap();
    (Tape(p), w)
}
fn frame(channel: &str, account: &str, payload: Vec<u8>) -> Record {
    Record::Frame {
        stream_id: 1,
        origin: "kalshi".into(),
        channel: channel.into(),
        account: account.into(),
        direction: Direction::In,
        kind: 200,
        payload,
    }
}
fn raw(name: &str) -> Vec<u8> {
    evidence::read(&format!("20261205T0700Z/kalshi/{name}.json"))
}
fn receipt(t: &Tape) -> Value {
    let mut cursor = ExecutionJournal::open(&t.0, None, None).unwrap();
    cursor.catch_up().unwrap();
    cursor.receipt().unwrap()
}

#[test]
fn native_execution_occurrences_precede_order_states_and_are_not_decisions() {
    let (t, w) = tape();
    let mut actual = BTreeMap::new();
    for key in ["portfolio_fills_p1", "portfolio_fills_p2"] {
        let bytes = raw(key);
        let doc: Value = serde_json::from_slice(&bytes).unwrap();
        for f in doc["fills"].as_array().unwrap() {
            assert!(actual
                .insert(
                    f["fill_id"].as_str().unwrap().to_owned(),
                    f["order_id"].as_str().unwrap().to_owned()
                )
                .is_none());
        }
        w.append_durable(frame("rest/fills", "keeper", bytes))
            .unwrap();
    }
    let mut cursor = ExecutionJournal::open(&t.0, None, None).unwrap();
    cursor.catch_up().unwrap();
    let pending = cursor.receipt().unwrap();
    assert!(pending["accounts"][0]["orders"]
        .as_array()
        .unwrap()
        .iter()
        .all(|o| o["terminal_quantity"].is_null()));
    let mut ids = BTreeSet::new();
    for key in [
        "portfolio_orders_executed_p1",
        "portfolio_orders_canceled_p2",
        "portfolio_orders_canceled_p1",
        "portfolio_orders_resting_p1",
    ] {
        let bytes = raw(key);
        let doc: Value = serde_json::from_slice(&bytes).unwrap();
        for o in doc["orders"].as_array().unwrap() {
            ids.insert(o["order_id"].as_str().unwrap().to_owned());
        }
        w.append_durable(frame("rest/orders", "keeper", bytes))
            .unwrap();
    }
    w.append_durable(frame(
        "rest/settlements",
        "keeper",
        raw("portfolio_settlements_p1"),
    ))
    .unwrap();
    w.append_durable(frame("rest/fills", "keeper", raw("portfolio_fills_p1")))
        .unwrap();
    cursor.catch_up().unwrap();
    let live = cursor.receipt().unwrap();
    assert_eq!(live, receipt(&t));
    assert_eq!(ids.len(), 568);
    assert_eq!(actual.len(), 208);
    let groups = live["accounts"][0]["claim_cash"]["groups"]
        .as_array()
        .expect("trade identity partition");
    let mut realized = exact::num::Q::zero();
    let mut allocated = BTreeSet::new();
    let mut trades = BTreeSet::new();
    for claim in groups {
        assert!(claim["without_principal"].as_array().unwrap().is_empty());
        assert!(claim["without_matching_commission"]
            .as_array()
            .unwrap()
            .is_empty());
        for id in claim["trades"].as_array().unwrap() {
            assert!(trades.insert(id.as_str().unwrap()));
        }
        for id in claim["postings"].as_array().unwrap() {
            assert!(allocated.insert(id.as_str().unwrap()));
        }
        realized = realized.add(&intake::forecast::number(claim["net"].as_str().unwrap()).unwrap());
    }
    assert_eq!(trades.len(), 208);
    assert_eq!(allocated.len(), 2 * 208 + 2 * 89);
    assert_eq!(proposer::q_to_ratio_string(&realized), "-826189/10000");
    let orders = live["accounts"][0]["orders"].as_array().unwrap();
    let mut missing = 0;
    let mut paired = BTreeMap::new();
    for order in orders {
        let id = order["order"].as_str().unwrap();
        if !ids.contains(id) {
            missing += 1;
            assert!(order["terminal_quantity"].is_null());
        }
        for trade in order["fills"].as_array().unwrap() {
            assert!(paired
                .insert(trade["id"].as_str().unwrap().to_owned(), id.to_owned())
                .is_none());
        }
    }
    assert_eq!(missing, 10);
    assert_eq!(paired, actual);
    let mut applications = BTreeMap::new();
    for posting in live["accounts"][0]["postings"].as_array().unwrap() {
        if let Some(edge) = posting["order_execution"].as_array() {
            let trade = edge[1].as_str().unwrap();
            assert_eq!(actual[trade], edge[0].as_str().unwrap());
            applications
                .entry(trade)
                .or_insert_with(BTreeSet::new)
                .insert(posting["posting"].as_str().unwrap());
        }
    }
    assert_eq!(applications.len(), 208);
    assert!(
        applications.values().all(|ids| ids.len() == 2),
        "one principal and one fee occurrence for every fill"
    );
    assert!(cursor.observations().unwrap().is_empty());
    assert!(cursor.reservations(0, "not-a-decision", 1).is_err());
}

/// Preexisting positions do not vanish when a new authorization starts.
/// All original fills and paired disposals use the same posting identities.
#[test]
fn equal_opposite_preexisting_claims_are_not_a_free_position() {
    use exact::num::Q;
    use serde_json::json;
    let original: Value = serde_json::from_slice(&raw("portfolio_settlements_p1")).unwrap();
    let settlements = original["settlements"].as_array().unwrap();
    let same = settlements
        .iter()
        .filter(|s| {
            s["yes_count_fp"] == s["no_count_fp"]
                && intake::forecast::number(s["yes_count_fp"].as_str().unwrap())
                    .unwrap()
                    .is_positive()
        })
        .collect::<Vec<_>>();
    assert_eq!(same.len(), 26);
    let tickers = same
        .iter()
        .map(|s| s["ticker"].as_str().unwrap())
        .collect::<BTreeSet<_>>();
    let mut trades = Vec::new();
    for key in ["portfolio_fills_p1", "portfolio_fills_p2"] {
        let page: Value = serde_json::from_slice(&raw(key)).unwrap();
        trades.extend(
            page["fills"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|t| tickers.contains(t["ticker"].as_str().unwrap()))
                .cloned(),
        );
    }
    let (t, w) = tape();
    w.append_durable(frame(
        "rest/fills",
        "keeper",
        serde_json::to_vec(&json!({"fills":trades})).unwrap(),
    ))
    .unwrap();
    let mut desk = desk::Desk::open_view_only(&t.0).unwrap();
    desk.catch_up().unwrap();
    let check = |v: &view::View| {
        let mut v = v.clone();
        let unit = v.accounts().values().next().unwrap().asset.clone();
        let cut = v.cut_u64();
        v.apply(
            cut,
            view::Stamp {
                wall_ns: cut + 1,
                monotonic_ns: cut + 1,
            },
            &view::Event::WordStated {
                bound_asset: unit.clone(),
                bound_loss: Q::one(),
                acting: vec!["kalshi".into()],
            },
        );
        v.check_shared_allocation("kalshi", &unit, &Q::one(), &Q::one())
    };
    let positions = desk.view().account_positions("kalshi", "keeper").unwrap();
    assert_eq!(positions.positions.len(), 26);
    assert!(positions
        .positions
        .values()
        .all(|p| exact::conservation::sum_postings(
            &p.postings.values().cloned().collect::<Vec<_>>()
        )
        .is_zero()));
    assert!(matches!(check(desk.view()),Err(e) if e=="prior execution lacks complete disposition"));
    let post = |rows: Value| {
        w.append_durable(frame(
            "rest/settlements",
            "keeper",
            serde_json::to_vec(&json!({"settlements":rows})).unwrap(),
        ))
        .unwrap()
    };
    post(json!(&same[1..]));
    desk.catch_up().unwrap();
    assert!(check(desk.view()).is_err());
    post(json!([same[0]]));
    desk.catch_up().unwrap();
    assert!(check(desk.view()).unwrap().is_zero());
    let mut cold = desk::Desk::open_view_only(&t.0).unwrap();
    cold.catch_up().unwrap();
    assert!(check(cold.view()).unwrap().is_zero());
    // No trial or budget on the tape: proving the absence of old units is
    // not certification of available cash or of an actual capital release.
    assert!(cold.view().capital_releases().is_empty());
}

/// Replay the original 10.37 of 11 terminal and fills. The cancellation
/// acknowledgment and stale poll are constructed interleavings, not claims
/// that these messages arrived in the historical account.
#[test]
fn independent_terminal_count_survives_cancel_in_either_order() {
    use exact::cumulative::Cumulative;
    use serde_json::json;
    use view::state::OrderCancellationObligation as Need;
    let id = "01a23d7e-e0d8-7025-a35a-7ed277960096";
    let terminal = raw(&format!("order_{id}"));
    let original: Value = serde_json::from_slice(&terminal).unwrap();
    let mut stale = original.clone();
    stale["order"]["status"] = json!("resting");
    stale["order"]["fill_count_fp"] = json!("10.00");
    let mut omitted = original.clone();
    omitted["order"]
        .as_object_mut()
        .unwrap()
        .remove("fill_count_fp");
    let cancel = |qty: &str| {
        serde_json::to_vec(&json!({"order_id":id,"reduced_by":qty,"ts_ms":1796328067675_i64}))
            .unwrap()
    };
    let q = |s| intake::forecast::number(s).unwrap();
    for cancel_first in [true, false] {
        for reduction in ["0.63", "0.62"] {
            let (t, w) = tape();
            let put = |v| w.append_durable(frame("rest/order", "keeper", v)).unwrap();
            let mut d = desk::Desk::open_view_only(&t.0).unwrap();
            if cancel_first {
                put(cancel(reduction));
                put(serde_json::to_vec(&stale).unwrap());
                d.catch_up().unwrap();
                let l = d.view().accounts().values().next().unwrap();
                assert!(l.orders[id].filled.is_none());
            }
            put(terminal.clone());
            d.catch_up().unwrap();
            let l = d.view().accounts().values().next().unwrap();
            let at = l.orders[id].cut;
            assert!(matches!(
                l.check_order_cumulative(id),
                Some(Cumulative::Differs { .. })
            ));
            put(cancel(reduction));
            put(serde_json::to_vec(&omitted).unwrap());
            put(serde_json::to_vec(&stale).unwrap());
            put(terminal.clone());
            for key in ["portfolio_fills_p1", "portfolio_fills_p2"] {
                w.append_durable(frame("rest/fills", "keeper", raw(key)))
                    .unwrap();
            }
            d.catch_up().unwrap();
            let mut cold = desk::Desk::open_view_only(&t.0).unwrap();
            cold.catch_up().unwrap();
            for v in [cold.view(), d.view()] {
                let l = v.accounts().values().next().unwrap();
                assert_eq!(l.orders[id].cut, at);
                assert!(
                    matches!(l.check_order_cumulative(id),Some(Cumulative::Agrees{filled,fills:2}) if filled==q("10.37"))
                );
                let needs = v.order_cancellation_obligations("kalshi", "keeper", &l.asset, id);
                assert_eq!(
                    needs.contains(&Need::FinalExecutionCountAndQuantityLineage),
                    reduction != "0.63"
                );
                assert!(needs.contains(&Need::CompletePostingClosure));
                assert!(!needs.contains(&Need::RetainedCancellationSourceMissing));
            }
            let mut incompatible = original.clone();
            incompatible["order"]["fill_count_fp"] = json!("10.36");
            put(serde_json::to_vec(&incompatible).unwrap());
            d.catch_up().unwrap();
            let l = d.view().accounts().values().next().unwrap();
            assert!(!l.conflicts.is_empty());
            assert!(d
                .view()
                .order_cancellation_obligations("kalshi", "keeper", &l.asset, id)
                .contains(&Need::FinalExecutionCountAndQuantityLineage));
        }
    }
}

/// Real quantity, executions and native limit; a constructed authority,
/// submission and position marks let us vary inventory independently.
#[test]
fn one_reserved_order_does_not_own_the_rest_of_its_listing() {
    use exact::{
        name::{Agreement, Asset, Scoped},
        num::Q,
        schema::Digest,
    };
    use serde_json::json;
    use view::{Event, OrderIntent, PositionFact, View};
    let q = |s| intake::forecast::number(s).unwrap();
    let id = "01a23d7e-e0d8-7025-a35a-7ed277960096";
    let bytes = raw(&format!("order_{id}"));
    let o: Value = serde_json::from_slice(&bytes).unwrap();
    let order = &o["order"];
    let ticker = order["ticker"].as_str().unwrap();
    let client = order["client_order_id"].as_str().unwrap();
    let listing = Agreement::of(Scoped::of(b"kalshi market", ticker.as_bytes()));
    let usd = Asset::of(Scoped::of(b"asset", b"USD"));
    let account = "keeper";
    let mut fold = intake::Fold::new();
    let apply = |v: &mut View, e| {
        let cut = v.cut_u64();
        v.apply(
            cut,
            view::Stamp {
                wall_ns: cut + 1,
                monotonic_ns: cut + 1,
            },
            &e,
        )
    };
    apply(
        fold.view_mut(),
        Event::WordStated {
            bound_asset: usd.clone(),
            bound_loss: q("30"),
            acting: vec!["kalshi".into()],
        },
    );
    let sent = fold.view().cut_u64();
    apply(
        fold.view_mut(),
        Event::OrderSubmitted {
            client_order_id: client.into(),
            origin: "kalshi".into(),
            account: account.into(),
            asset: usd.clone(),
            worst_debit: q("6"),
            worst_loss: q("6"),
            order_intent: Some(OrderIntent::BuyLong),
            listing: Some(listing.clone()),
            body_sha256: Digest::from_bytes(&tape::blob::sha256_bytes(&bytes)),
            body_bytes: u64::try_from(bytes.len()).unwrap(),
            governing_term_sources: vec![],
        },
    );
    fold.view_mut()
        .record_order_limit(
            ("kalshi".into(), account.into(), client.into()),
            sent,
            q("11"),
            q("0.52"),
        )
        .unwrap();
    let mut push = |channel, bytes| {
        let seq = fold.view().cut_u64();
        let outcome = fold.take(&tape::record::Envelope {
            seq: tape::record::Seq(seq),
            stamp: tape::clock::Stamp {
                wall_ns: seq + 1,
                monotonic_ns: seq + 1,
            },
            record: frame(channel, account, bytes),
        });
        assert!(outcome.decode_error.is_none());
    };
    push("rest/order", bytes);
    let mut trades = Vec::new();
    for key in ["portfolio_fills_p1", "portfolio_fills_p2"] {
        let page: Value = serde_json::from_slice(&raw(key)).unwrap();
        trades.extend(
            page["fills"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|f| f["order_id"] == id)
                .cloned(),
        );
    }
    assert_eq!(trades.len(), 2);
    push(
        "rest/fills",
        serde_json::to_vec(&json!({"fills":trades})).unwrap(),
    );
    let mark = |v: &mut View, quantity| {
        apply(
            v,
            Event::PositionEvidence {
                origin: "kalshi".into(),
                account: account.into(),
                fact: PositionFact::Attestation {
                    listing: listing.clone(),
                    quantity,
                },
            },
        )
    };
    let check = |v: &View| v.check_shared_allocation("kalshi", &usd, &Q::zero(), &Q::zero());
    let mut v = fold.view().clone();
    mark(&mut v, q("10.37"));
    assert!(check(&v).unwrap() == q("24"));
    for wrong in ["100", "10", "0", "-10.37"] {
        let mut changed = v.clone();
        mark(&mut changed, q(wrong));
        assert!(check(&changed).is_err());
    }
    // An additional trade under the original client exceeds the WAL cap
    // even if the signed inventory and every position application agree.
    let mut excess = trades
        .iter()
        .find(|f| f["count_fp"] == "10.00")
        .unwrap()
        .clone();
    excess["fill_id"] = json!("overfill");
    let seq = fold.view().cut_u64();
    assert!(fold
        .take(&tape::record::Envelope {
            seq: tape::record::Seq(seq),
            stamp: tape::clock::Stamp {
                wall_ns: seq + 1,
                monotonic_ns: seq + 1
            },
            record: frame(
                "rest/fills",
                account,
                serde_json::to_vec(&json!({"fills":[excess]})).unwrap()
            )
        })
        .decode_error
        .is_none());
    mark(fold.view_mut(), q("20.37"));
    assert_eq!(
        match check(fold.view()) {
            Err(e) => e,
            Ok(_) => panic!("admitted overfill"),
        },
        "fills exceed submitted quantity"
    );
}

/// Counterfactual tape: actual recorded maker executions and discharges in an
/// isolated account, with a constructed pre-send prefix, client correlation,
/// deposit/balance, inventory and pagination. These are NOT live capital.
#[test]
fn lost_ack_recovers_only_at_the_first_covered_spendable_cut() {
    use exact::{
        funding::{Funded, LossRoom},
        num::Q,
    };
    use serde_json::json;
    const ORIGIN: &str = "polymarket-us";
    let capture = "20261205T073848Z";
    let manifest: Value =
        serde_json::from_slice(&evidence::read(&format!("{capture}/manifest.json"))).unwrap();
    let mut activities = Vec::new();
    for page in manifest["entries"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|p| p["path"] == "/v1/portfolio/activities")
    {
        let bytes = evidence::read(&format!("{capture}/{}", page["file"].as_str().unwrap()));
        let value: Value = serde_json::from_slice(&bytes).unwrap();
        activities.extend(value["activities"].as_array().unwrap().iter().cloned());
    }
    let deposit = activities
        .iter()
        .find(|a| {
            a["type"] == "ACTIVITY_TYPE_ACCOUNT_DEPOSIT"
                && a["accountBalanceChange"]["amount"]["value"] == "65"
        })
        .unwrap();
    let q = |s: &str| intake::forecast::number(s).unwrap();
    for (slug, net, total, remaining, settled) in [
        // Two independent terminal orders, 20 bought at .47 then sold
        // at .50, with NO resolution record. Both clients share one return.
        (
            "cpceth-eth-updown-15m-2026-12-03-1415z",
            "3/5",
            "65.60",
            "30",
            false,
        ),
        (
            "cpc-btc-updown-1h-2026-12-03-1400z",
            "41/5",
            "73.2",
            "30",
            true,
        ),
        (
            "cpceth-eth-above-hr-2026-12-03-2000z-1575",
            "-126/25",
            "59.96",
            "24.96",
            true,
        ),
    ] {
        let trades = activities
            .iter()
            .filter(|a| a["trade"]["marketSlug"] == slug)
            .collect::<Vec<_>>();
        let payments = activities
            .iter()
            .filter(|a| a["positionResolution"]["marketSlug"] == slug)
            .collect::<Vec<_>>();
        assert_eq!(payments.len(), usize::from(settled));
        assert_eq!(trades.len() + payments.len(), 2);
        let rows = payments
            .iter()
            .chain(&trades)
            .copied()
            .chain(std::iter::once(deposit))
            .collect::<Vec<_>>();
        let (t, offline) = tape();
        drop(offline);
        let w = TapeWriter::open_live(&t.0, TapeConfig::unbounded()).unwrap();
        let append = |r| w.append_durable(r).unwrap();
        let push = |origin: &str, channel: &str, direction: Direction, v: Value| {
            append(Record::Frame {
                stream_id: 7,
                origin: origin.into(),
                channel: channel.into(),
                account: "cycle".into(),
                direction,
                kind: 200,
                payload: serde_json::to_vec(&v).unwrap(),
            })
        };
        let inbound = |channel: &str, v| push(ORIGIN, channel, Direction::In, v);
        let request = |stream: &str| {
            let base = format!("/v1/portfolio/{stream}");
            push(
                "capture",
                "history/request",
                Direction::Out,
                json!({"schema":1,"origin":ORIGIN,"channel":format!("rest/{stream}"),"base_path":base,"target":format!("{base}?limit=100"),"cursor":null,"cursor_param":"cursor","limit":100,"walk_id":format!("covered-{stream}"),"page":1}),
            )
        };
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
        for f in intake::provenance::load_source_bundle(&path)
            .unwrap()
            .frames
        {
            append(Record::Frame {
                stream_id: 1,
                origin: f.origin,
                channel: f.channel,
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: f.payload,
            });
        }
        inbound(
            "rest/markets",
            json!({"market":trades[0]["trade"]["market"]}),
        );
        append(Record::Word {
            said: "isolated-test".into(),
            at: "test".into(),
            given_in: "test".into(),
            bound_asset: "USD".into(),
            bound_loss: "30".into(),
            acting: vec![ORIGIN.into()],
        });
        let mut orders = Vec::new();
        for (i, trade) in trades.iter().enumerate() {
            let (client, cap) = if i == 0 {
                ("control-client", "20")
            } else {
                ("second-client", "10")
            };
            let mut order = trade["trade"]["passiveExecution"]["order"].clone();
            order["clientOrderId"] = json!(client);
            append(Record::OrderIntent {
                client_order_id: client.into(),
                origin: ORIGIN.into(),
                account: "cycle".into(),
                asset: "USD".into(),
                worst_loss: cap.into(),
                worst_debit: cap.into(),
                deadline_monotonic_ns: 1,
                payload: serde_json::to_vec(&json!({"body":order})).unwrap(),
            });
            append(Record::OrderOutcome {
                client_order_id: client.into(),
                origin: ORIGIN.into(),
                account: "cycle".into(),
                status: tape::record::DispatchStatus::WireUncertain,
                detail: "loopback:lost acknowledgement".into(),
            });
            orders.push(order);
        }
        inbound("rest/orders", json!({"orders":orders}));
        inbound("rest/activities", json!({"activities":rows}));
        let balance = || {
            inbound(
                "rest/balances",
                json!({"balances":[{"currency":"USD","currentBalance":total,"buyingPower":total}]}),
            )
        };
        balance();
        request("positions");
        inbound(
            "rest/positions",
            json!({"positions":{},"nextCursor":"","eof":true}),
        );
        let mut live = ExecutionJournal::open(&t.0, None, None).unwrap();
        live.catch_up().unwrap();
        assert_eq!(live.receipt().unwrap()["capital_releases"], json!([]));
        let mut hot = ExecutionJournal::live(&t.0, None, None).unwrap();
        let (issue, funding) = hot.next_decision().unwrap();
        assert!(issue.is_none() && funding.is_some());
        request("activities");
        inbound(
            "rest/activities",
            json!({"activities":rows,"nextCursor":"","eof":true}),
        );
        let at = live.catch_up().unwrap() - 1;
        let r = live.receipt().unwrap();
        assert_eq!(
            r["accounts"][0]["conservation"], true,
            "{}",
            r["accounts"][0]["claim_cash"]
        );
        assert_eq!(r["capital_releases"][0]["at"], at, "{}", r["clients"]);
        assert_eq!(r["capital_releases"][0]["net"], net);
        let (choice, rows_at_release) = live.select().unwrap();
        assert!(choice.is_none());
        while hot.desk().view().cut_u64() <= at {
            let (issue, funding) = hot.next_decision().unwrap();
            assert!(issue.is_none());
            assert_eq!(funding, Some(hot.desk().view().cut_u64() - 1));
        }
        assert_eq!(hot.select().unwrap().1, rows_at_release);
        assert_eq!(hot.receipt().unwrap(), r);
        let verdict = rows_at_release.last().unwrap();
        assert_eq!(verdict["refused"], "no current forecast window");
        assert_eq!(verdict["funding_seq"], at);
        assert_eq!(verdict["continuation"], r["continuation"]);
        assert_eq!(r["continuation"]["open_intents"], json!([]));
        let released = r["continuation"]["events"].as_array().unwrap().last().unwrap();
        assert_eq!(released[0], at);
        let [edge] = released[1].as_array().unwrap().as_slice() else { panic!("one payment edge") };
        assert_eq!(edge["event"], "released");
        assert_eq!(edge["intents"].as_array().unwrap().len(), trades.len());
        assert!(edge["intents"].as_array().unwrap().iter().all(|i| i["decision_leg"].is_null()));
        assert_eq!(r, receipt(&t));
        let mut desk = desk::Desk::open_view_only(&t.0).unwrap();
        desk.catch_up().unwrap();
        let v = desk.view();
        assert!(v.open_reserves().is_empty());
        let asset = &v.accounts().values().next().unwrap().asset;
        assert!(
            matches!(v.check_funded(ORIGIN,"cycle",asset,&q(total)), Funded::Admits{left} if left.is_zero())
        );
        assert!(
            matches!(v.check_loss_room(ORIGIN,asset,&Q::zero()),Some(LossRoom::Within{remaining:room}) if room==q(remaining))
        );
        assert!(v
            .check_shared_allocation(ORIGIN, asset, &q(remaining), &q(remaining))
            .unwrap()
            .is_zero());
        assert!(v
            .check_shared_allocation(ORIGIN, asset, &q(remaining).add(&q("0.0001")), &Q::zero())
            .is_err());
        // Re-observation cannot extend coverage or reset the recovery clock.
        balance();
        live.catch_up().unwrap();
        assert_eq!(
            live.receipt().unwrap()["capital_releases"],
            r["capital_releases"]
        );
        assert_eq!(v.capital_releases().len(), 1);
        assert_eq!(v.capital_releases()[0].clients.len(), trades.len());
        assert_eq!(
            v.capital_releases()[0].cash.discharges.len(),
            payments.len()
        );
        let mut revised = orders[0].clone();
        revised["cumQuantity"] = json!("99");
        inbound("rest/orders", json!({"orders":[revised]}));
        let revoked = live.catch_up().unwrap() - 1;
        let corrected = live.receipt().unwrap();
        assert_eq!(corrected["capital_releases"][0]["retracted_at"], revoked);
        let (choice, rows_after) = live.select().unwrap();
        assert!(choice.is_none());
        assert_eq!(rows_after.last().unwrap()["funding_seq"], revoked);
        while hot.desk().view().cut_u64() <= revoked {
            let (issue, funding) = hot.next_decision().unwrap();
            assert!(issue.is_none());
            assert_eq!(funding, Some(hot.desk().view().cut_u64() - 1));
        }
        assert_eq!(hot.select().unwrap().1, rows_after);
        assert_eq!(hot.receipt().unwrap(), corrected);
        let reverted = &corrected["continuation"];
        assert_eq!(reverted["open_intents"].as_array().unwrap().len(), trades.len());
        let reversal = reverted["events"].as_array().unwrap().last().unwrap();
        assert_eq!(reversal[0], revoked);
        assert_eq!(reversal[1][0]["event"], "retracted");
        assert_eq!(reversal[1][0]["intents"], edge["intents"]);
        assert_eq!(reversal[1][0]["released_at"], at);
        assert_eq!(corrected, receipt(&t));
        // The released prefix remains reproducible *after* correction, but
        // a later cursor cannot rewrite it from the corrected history.
        let path = t.0.join("private-policy.json");
        assert!(live.publish_policy(at + 1, &path).is_err());
        assert!(!path.exists());
        let run = |cut: u64, flag: &str| {
            std::process::Command::new(env!("CARGO_BIN_EXE_desk"))
                .arg("execution").arg(&t.0).args(["--as-of-cut", &cut.to_string(), "--policy-output"])
                .arg(&path).args((!flag.is_empty()).then_some(flag)).output().unwrap()
        };
        assert!(!run(at + 1, "--dispatch").status.success());
        assert!(!run(revoked + 2, "").status.success());
        assert!(!path.exists());
        let replay = run(at + 1, "");
        assert!(replay.status.success(), "{}", String::from_utf8_lossy(&replay.stderr));
        let private: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        assert_eq!(private["comparisons"], json!(rows_at_release));
        assert_eq!(private["cut"], at + 1);
        assert_eq!(private["admitted"], false);
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            assert_eq!(std::fs::metadata(&path).unwrap().permissions().mode() & 0o777, 0o600);
        }
        assert!(run(at + 1, "").status.success());
        assert!(!run(revoked + 1, "").status.success());
        // A corrected order reopens exposure, not the pre-write state. A
        // stale rejection must not release the original uncertain reserve.
        append(Record::OrderOutcome {
            client_order_id: "control-client".into(),
            origin: ORIGIN.into(),
            account: "cycle".into(),
            status: tape::record::DispatchStatus::PreSendRefused,
            detail: "late contradictory refusal".into(),
        });
        desk.catch_up().unwrap();
        let mut replay = desk::Desk::open_view_only(&t.0).unwrap();
        replay.catch_up().unwrap();
        for v in [desk.view(), replay.view()] {
            assert_eq!(v.open_reserves().len(), trades.len());
            let r = &v.open_reserves()[&(
                ORIGIN.to_owned(),
                "cycle".to_owned(),
                "control-client".to_owned(),
            )];
            assert_eq!(
                r.dispatch_status,
                Some(view::DispatchOutcome::WireUncertain)
            );
            assert!(r.terminal_filled_cut.is_some());
            assert!(r.original_debit == q("20"));
            assert!(v
                .check_shared_allocation(ORIGIN, &r.asset, &q("11"), &Q::zero())
                .is_err());
        }
    }
}

#[test]
fn transport_needs_the_scoped_intent_and_same_run_clock() {
    use intake::transport::{Receipt, WriteOutcome};
    use tape::record::DispatchStatus;
    let begin = || Record::Began {
        run_id: 42,
        monotonic_clock: "test".into(),
        binary_sha256: [2; 32],
    };
    for fault in 0..8 {
        let (t, w) = tape();
        w.append_durable(begin()).unwrap();
        let client = "transport-test";
        let at = w
            .append_durable(Record::OrderIntent {
                client_order_id: client.into(),
                origin: "kalshi".into(),
                account: "keeper".into(),
                asset: "USD".into(),
                worst_loss: "1".into(),
                worst_debit: "1".into(),
                deadline_monotonic_ns: u64::MAX,
                payload: br#"{"body":{}}"#.to_vec(),
            })
            .unwrap();
        let now = tape::clock::now().monotonic_ns;
        w.append_durable(Record::OrderOutcome {
            client_order_id: client.into(),
            origin: "kalshi".into(),
            account: "keeper".into(),
            status: if fault == 6 {
                DispatchStatus::PreSendRefused
            } else {
                DispatchStatus::WireUncertain
            },
            detail: "lost response".into(),
        })
        .unwrap();
        let mut write = Receipt {
            schema: 1,
            intent_seq: at.seq.0,
            run_id: 42,
            origin: "kalshi".into(),
            account: "keeper".into(),
            client_order_id: client.into(),
            write_start_monotonic_ns: now,
            write_end_monotonic_ns: now,
            write_outcome: WriteOutcome::Flushed,
            response_monotonic_ns: None,
        };
        match fault {
            1 => write.intent_seq -= 1,
            2 => write.account = "foreign".into(),
            3 => write.run_id = 43,
            4 => write.write_start_monotonic_ns = 0,
            5 => {
                w.append_durable(begin()).unwrap();
            }
            7 => {
                w.append_durable(write.clone().into_frame().unwrap())
                    .unwrap();
            }
            _ => {}
        }
        w.append_durable(write.into_frame().unwrap()).unwrap();
        let mut j = ExecutionJournal::open(&t.0, None, None).unwrap();
        if fault == 0 {
            j.catch_up().unwrap();
            assert_eq!(j.publish(None).unwrap()["write_attempts"], 1);
            assert_eq!(j.receipt().unwrap(), receipt(&t));
        } else {
            assert!(j.catch_up().is_err(), "foreign receipt {fault}");
            assert!(j.receipt().is_err());
        }
    }
}

#[test]
fn repeated_fill_identity_is_scoped_by_account_and_cannot_switch_orders() {
    let (t, w) = tape();
    let bytes = raw("portfolio_fills_p1");
    for account in ["first", "second"] {
        w.append_durable(frame("rest/fills", account, bytes.clone()))
            .unwrap();
    }
    let mut cursor = ExecutionJournal::open(&t.0, None, None).unwrap();
    cursor.catch_up().unwrap();
    assert_eq!(
        cursor.receipt().unwrap()["accounts"]
            .as_array()
            .unwrap()
            .len(),
        2
    );
    let mut d: Value = serde_json::from_slice(&bytes).unwrap();
    d["fills"][0]["order_id"] = Value::String("not-the-original-order".into());
    w.append_durable(frame(
        "rest/fills",
        "first",
        serde_json::to_vec(&d).unwrap(),
    ))
    .unwrap();
    assert!(cursor.catch_up().is_err());
    assert!(cursor.step().is_err());
    assert!(cursor.receipt().is_err());
}
