//! An order the venue states open in an account in custody, which no submission on the tape
//! names, is custody's (ACCEPTANCE B2): its hold is reserved at the gate's own bounds, the gate
//! admits its cancel, and it is not the desk's own submission.
//!
//! The tape is the first ledger of tape-20261214T0536Z, as recorded on Ashburn. In its first
//! second IBKR's session states order fc-rest-20261214T043803Z open: BUY 1 NHS_1226_790000_YES
//! LMT 0.01 GTC, which the desk entered on the tape before (tape-20261214T0436Z) and could not
//! cancel on this one. Its venue/terms frames are read under the checked-in declarations: a
//! release's recorded declaration need not parse under a later grammar, and what this control
//! holds is the hold, not that release's declarations.

use capture::orders::{wire_request, Local};
use intake::Fold;
use tape::record::Record;
use tape::store::TapeReader;
use view::{Act, OrderRequest};

/// Where the ledger is kept in the private store (`SEMARB_PRIVATE_EVIDENCE`).
const FIRST: &str = "tape-20261214T0536Z-first-ledger";
/// The order the venue states open, by the client id it was entered under (its orderRef).
const HELD: &str = "fc-rest-20261214T043803Z";

#[test]
fn an_order_the_venue_states_open_at_the_tape_start_is_held_and_its_cancel_admitted() {
    // Panics unless the file is pinned and its bytes are the pinned bytes.
    let _ = evidence::read(&format!("{FIRST}/ledger_00000000.zst"));
    let dir = evidence::root().join(FIRST);
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms().expect("published declarations and their documents");
    let mut reader = TapeReader::open_with_rolling_limit(&dir, 0).expect("open the ledger");
    let mut held = None;
    let mut wall_ns = 0;
    while let Some(env) = reader.read_next().expect("read the ledger") {
        if matches!(&env.record, Record::Frame { channel, .. } if channel == "venue/terms") {
            continue;
        }
        wall_ns = env.stamp.wall_ns;
        let _ = fold.take(&env);
        held = fold
            .view()
            .open_reserves()
            .keys()
            .find(|(origin, _, client)| origin == "ibkr" && client == HELD)
            .cloned();
        if held.is_some() {
            break;
        }
    }
    let key = held.expect("the venue's open order is held as a reserve");
    let view = fold.folded();
    let reserve = &view.open_reserves()[&key];
    // One contract bought at 0.01: the gate's bound is its principal and fee, nothing less.
    assert!(reserve.worst_debit.is_positive());
    assert!(reserve.worst_loss.is_positive());
    // It is custody's, not the desk's own: its fees stand as the venue states them.
    let ledger = view
        .accounts()
        .values()
        .find(|ledger| {
            ledger.origin == "ibkr"
                && ledger.account == key.1
                && ledger.orders.values().any(|order| order.client_order_id == HELD)
        })
        .expect("the account the venue states the order in");
    let order_id = view
        .exchange_order_id_for("ibkr", &key.1, HELD)
        .expect("its venue identity");
    let others = view.open_reserves().iter()
        .filter(|(k, r)| *k != &key && r.origin == key.0 && r.account == key.1 && r.asset == reserve.asset)
        .fold(exact::num::Q::zero(), |sum, (_, r)| sum.add(&r.worst_debit));
    for target in [HELD, order_id.as_str()] {
        let after = view.derived_post_cancel_encumbrance(&key.0, &key.1, &reserve.asset, target);
        assert!(after.as_ref() == Some(&others));
    }
    assert!(view.derived_post_cancel_encumbrance(&key.0, &key.1, &reserve.asset, "").is_none());
    assert!(!view.desk_submitted(ledger, &order_id));
    // It rests, so it takes none of the displayed depth: the uses every decision binds
    // against the inventory hold without a reservation recorded for it.
    assert!(view.held_order(&key));
    let inventory = view.liquidity_inventory(&view::terms::utc_from_wall_ns(wall_ns));
    if let Err(error) = view::liquidity::reserved_uses(view, &inventory) {
        panic!("a held order stops the reserved uses binding: {:?}", error.reason);
    }
    // The gate admits its cancel: it names an open order with a venue identity.
    let request = OrderRequest {
        client_order_id: "cancel-fc-rest-20261214T043803Z".to_owned(),
        origin: "ibkr".to_owned(),
        account: Some(key.1.clone()),
        act: Act::Cancel {
            client_order_id: HELD.to_owned(),
        },
        deadline_monotonic_ns: u64::MAX,
        decision: None,
        guards: Vec::new(),
        contingent: None,
        semantic: None,
    };
    let local = Local {
        wall_ns,
        monotonic_ns: 0,
        host: None,
        credential_account: Default::default(),
        credentialed: false,
        sessions: Default::default(),
    };
    if let Err(refusal) = wire_request(view, &request, &local) {
        panic!("the gate refuses the held order's cancel: {}", refusal.reason);
    }
    // Positive control: a cancel naming the raw venue order_id also resolves through the held
    // order's client_order_id and is admitted cleanly (matching cross-tape PMUS held cancels).
    let by_venue_id = OrderRequest {
        client_order_id: "cancel-by-venue-id".to_owned(),
        origin: "ibkr".to_owned(),
        account: Some(key.1.clone()),
        act: Act::Cancel {
            client_order_id: order_id.clone(),
        },
        deadline_monotonic_ns: u64::MAX,
        decision: None,
        guards: Vec::new(),
        contingent: None,
        semantic: None,
    };
    if let Err(refusal) = wire_request(view, &by_venue_id, &local) {
        panic!(
            "the gate refuses the held order's cancel by raw venue order_id: {}",
            refusal.reason
        );
    }
    // Adversarial control: an unknown venue order_id still refuses fail-closed.
    let unknown_id = OrderRequest {
        client_order_id: "cancel-unknown-venue-id".to_owned(),
        origin: "ibkr".to_owned(),
        account: Some(key.1.clone()),
        act: Act::Cancel {
            client_order_id: "999999999".to_owned(),
        },
        deadline_monotonic_ns: u64::MAX,
        decision: None,
        guards: Vec::new(),
        contingent: None,
        semantic: None,
    };
    let Err(refusal) = wire_request(view, &unknown_id, &local) else {
        panic!("unknown raw venue id must be refused");
    };
    assert_eq!(refusal.reason, "cancel_names_no_open_order");
}
