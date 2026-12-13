//! Retained PMUS declarations, depth, and pinned keeper balances through the production
//! compiler. The probabilities below are diagnostic inputs to the lowerer, not recorded
//! forecasts, successful calibration, or a claim of executable admission.

use std::path::Path;

use exact::certificate::RejectReason;
use exact::growth_certificate::matrix_vector;
use exact::sparse::{after_cost_affine, check_sparse_growth};
use intake::{forecast::number, Fold};
use tape::clock::Stamp;
use tape::record::{Direction, Envelope, Record, Seq};

use super::*;

#[path = "economic_measured_tests.rs"]
mod measured;

fn number_q(raw: &str) -> Q {
    number(raw).expect("exact diagnostic numeral")
}

fn public_payload(path: &str) -> Vec<u8> {
    let full = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../rows/evidence/fixtures")
        .join(path);
    let document: Value = serde_json::from_slice(&std::fs::read(full).expect("retained fixture"))
        .expect("retained JSON");
    serde_json::to_vec(&document["payload"]).expect("original payload values")
}

fn append(fold: &mut Fold, origin: &str, channel: &str, account: &str, payload: Vec<u8>) -> u64 {
    let seq = fold.view().cut_u64();
    let outcome = fold.take(&Envelope {
        seq: Seq(seq),
        stamp: Stamp {
            wall_ns: 1_796_835_491_000_000_000 + seq,
            monotonic_ns: seq + 1,
        },
        record: Record::Frame {
            stream_id: seq + 1,
            origin: origin.to_owned(),
            channel: channel.to_owned(),
            account: account.to_owned(),
            direction: Direction::In,
            kind: 200,
            payload,
        },
    });
    assert!(outcome.decode_error.is_none(), "{:?}", outcome.decode_error);
    seq
}

fn recorded_market() -> (Fold, EconomicInput, NativeDomain) {
    let mut fold = Fold::new();
    let sources = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    for source in intake::provenance::load_source_bundle(&sources)
        .expect("source declarations and archived law")
        .frames
    {
        append(
            &mut fold,
            &source.origin,
            &source.channel,
            "",
            source.payload,
        );
    }
    let catalog_seq = append(
        &mut fold,
        "polymarket-us",
        "rest/events",
        "",
        public_payload("polymarket-us/catalog/rest_events_price_range.json"),
    );
    append(
        &mut fold,
        "polymarket-us",
        "rest/book",
        "",
        public_payload("polymarket-us/catalog/rest_market_book.json"),
    );
    let listing = fold
        .view()
        .listings()
        .into_iter()
        .find(|listing| listing.agreement.id().code() == b"cpc-btc-pricerange-yr-12-31-2026-47500")
        .expect("the original recorded BTC range market");
    let authority = listing
        .params
        .iter()
        .find_map(|parameter| {
            if parameter.quantity.id().code() == b"description" {
                if let ParamValue::Inline { source, text } = &parameter.value {
                    return Some(SourceVersion {
                        registry: source.id().registry().to_vec(),
                        code: source.id().code().to_vec(),
                        sha256: tape::blob::sha256_bytes(text.bytes()),
                        seq: catalog_seq,
                    });
                }
            }
            None
        })
        .expect("retained public settlement clause");
    let (asset, full) = public_payout(fold.view(), &listing).expect("declared payout unit");
    let proposal = NativeDomain {
        factors: vec![NativeFactor {
            grading: None,
            id: "recorded-pmus-btc-range".to_owned(),
            asset: scoped_key(asset.id()),
            claims: vec![scoped_key(listing.agreement.id())],
            outcomes: vec![vec!["0".into()], vec![qs(&full)]],
            authority: vec![authority],
        }],
        rows: vec![vec![0], vec![1]],
    };
    let public = native_domain(fold.view(), &Corpus::from_view(fold.view()), &proposal)
        .expect("public domain before any account input");
    assert!(fold.view().accounts().is_empty());
    append(
        &mut fold,
        "polymarket-us",
        "rest/balances",
        "recorded-account",
        evidence::read("20261205T0700Z/pmus/account_balances.json"),
    );
    let funded = native_domain(fold.view(), &Corpus::from_view(fold.view()), &proposal)
        .expect("same public domain with private keeper coordinates");
    assert_eq!(
        public, funded,
        "cash cannot rewrite the predictive payout domain"
    );
    let at = fold.view().current_utc().expect("recorded clock");
    let input = compile_view(fold.view(), &Corpus::from_view(fold.view()), &at);
    assert!(
        !input.orders.is_empty(),
        "the original book must reach the native order compiler"
    );
    assert_eq!(input.factors.len(), 1);
    assert!(input.pools.iter().any(|pool| pool.cash.is_positive()));
    assert!(input
        .orders
        .iter()
        .all(|order| order.provenance.cut > catalog_seq));
    (fold, input, funded)
}

#[test]
fn retained_pmus_wire_baskets_share_one_atomic_reservation() {
    use crate::economic::reserve::{Basket, Limit, Refusal, Reservations};
    let (fold, input, _) = recorded_market();
    let native = input
        .orders
        .iter()
        .find(|o| matches!(o.side, Side::Buy))
        .unwrap();
    let order = evaluate_order(native, &Q::one()).unwrap().unwrap();
    assert_eq!(qs(&order.limit_price), "11/50");
    assert_eq!(order.route_uses.len(), 2);
    crate::execution::check_basket_identity(
        fold.view(),
        vec![
            order.clone(),
            evaluate_order(native, &Q::from_u64(2)).unwrap().unwrap(),
        ],
    );
    let offers = [order.clone()];
    let basket = |id_prefix| Basket {
        orders: &offers,
        id_prefix,
        deadline_monotonic_ns: 1000,
    };
    let book = Reservations::compile(fold.view(), &[basket("left"), basket("right")]).unwrap();
    // The attested dollar figure is not inception proof or a loss word.
    assert!(matches!(
        crate::decide::build_economic_order_submissions(&book, 0),
        Err(Refusal::MissingAuthority)
    ));
    assert!(matches!(
        book.reserve_shadow(0, 1000),
        Err(Refusal::Deadline)
    ));
    let receipt = book
        .reserve_shadow(0, 10)
        .expect("complete conditional basket");
    assert_eq!(receipt.order_sha256.len(), 1);
    assert!(receipt
        .debits
        .iter()
        .any(|(key, q)| *key == Limit::Cash(native.pool_id) && *q == order.worst_debit));
    assert_eq!(receipt.debits.len(), 5);
    assert!(matches!(
        book.reserve_shadow(0, 11),
        Err(Refusal::AlreadyReserved)
    ));
    let before = book.remaining();
    assert!(matches!(
        book.reserve_shadow(1, 12),
        Err(Refusal::Short(Limit::Route(_)))
    ));
    assert!(
        book.remaining() == before,
        "route refusal must not burn staged cash"
    );
    assert!(Reservations::compile(fold.view(), &[basket("left"), basket("left")]).is_err());
    let mut changed = offers.clone();
    changed[0].worst_debit = Q::zero();
    assert!(Reservations::compile(
        fold.view(),
        &[Basket {
            orders: &changed,
            ..basket("bad-debit")
        }]
    )
    .is_err());
    changed = offers.clone();
    changed[0].route_uses.pop();
    assert!(Reservations::compile(
        fold.view(),
        &[Basket {
            orders: &changed,
            ..basket("hidden-use")
        }]
    )
    .is_err());
    changed = offers.clone();
    changed[0].provenance.epoch += 1;
    assert!(Reservations::compile(
        fold.view(),
        &[Basket {
            orders: &changed,
            ..basket("stale")
        }]
    )
    .is_err());
    // Both users see the same one-tenth contract offered at .20. Only one
    // can consume that route, even if the deeper .22 level remains large.
    let concurrent = Reservations::compile(fold.view(), &[basket("a"), basket("b")]).unwrap();
    let go = std::sync::Barrier::new(2);
    let race = |i| {
        go.wait();
        concurrent.reserve_shadow(i, 20).is_ok()
    };
    std::thread::scope(|scope| {
        let one = scope.spawn(|| race(0));
        let two = race(1);
        assert_ne!(one.join().unwrap(), two);
    });
    if std::env::var_os("SEMARB_ECONOMIC_PROFILE").is_some() {
        use std::time::Instant;
        let mut success = Vec::new();
        let mut refused = Vec::new();
        for _ in 0..10000 {
            // Independent trials of the same observed cut, not recycled cash.
            let trial =
                Reservations::trial(fold.view(), &input, &[basket("a"), basket("b")]).unwrap();
            let start = Instant::now();
            let receipt = trial.reserve_shadow(0, 20).unwrap();
            success.push(start.elapsed().as_nanos());
            assert_eq!(receipt.debits.len(), 5);
            let start = Instant::now();
            let result = trial.reserve_shadow(1, 21);
            refused.push(start.elapsed().as_nanos());
            assert!(matches!(result, Err(Refusal::Short(Limit::Route(_)))));
        }
        for (lane, mut times) in [("admit", success), ("refuse", refused)] {
            times.sort_unstable();
            eprintln!(
                "reservation {lane} wall ns n=10000 p50={} p99={} p99.9={} max={}",
                times[4999], times[9899], times[9989], times[9999]
            );
        }
    }
}

/// Real PMUS book, schedule, and keeper cash. The fill/settlement coupling and
/// clock are deliberately changed between controls, not observed executions.
#[test]
fn retained_pmus_release_values_joint_toxicity_and_separates_censoring() {
    use crate::economic::release::compile;
    use crate::settlement::response::{Basket, Fill, Law, Leg, Path};
    let (fold, input, domain) = recorded_market();
    let native = input
        .orders
        .iter()
        .find(|o| matches!(o.side, Side::Buy))
        .unwrap();
    let price = native.levels[1].price.clone();
    let leg = Leg {
             liquidity: crate::settlement::response::Liquidity::Marketable,
        origin: native.origin.clone(),
        listing: scoped_key(native.listing.id()),
        side: Side::Buy,
        limit: price.clone(),
        quantity: Q::from_u64(2),
        condition: "limit_gtc".into(),
        reduce_only: false,
        book_seq: Some(native.provenance.cut),
    };
    let path = |settlement_row, fills| Path {
        trajectory: None,
        settlement_row,
        fills,
        elapsed_ns: 60_000_000_000,
        released: true,
        successor: "settled".into(),
    };
    let partial = || {
        vec![vec![Fill {
            quantity: Q::one(),
            price: price.clone(),
            elapsed_ns: 1_000_000,
            role: view::TermRole::Taker,
        }]]
    };
    let mut menu = vec![
        Basket {
            tag: "hold".into(),
            legs: vec![],
            outcomes: vec![path(0, vec![]), path(1, vec![])],
        },
        Basket {
            tag: "two".into(),
            legs: vec![leg],
            outcomes: vec![
                path(0, partial()),
                path(0, vec![vec![]]),
                path(1, partial()),
                path(1, vec![vec![]]),
            ],
        },
    ];
    let half = number_q("1/2");
    let law = |probs| Law {
        id: [4; 32],
        vertex: 0,
        probabilities: vec![vec![half.clone(); 2], probs],
    };
    let gap = number_q("1/10000000");
    let compare =
        |menu: &[Basket], law: Law| compile(fold.view(), &input, &domain, menu, &[law], 4, &gap);
    let independent = compare(&menu, law(vec![number_q("1/4"); 4])).expect("independent control");
    assert!(independent.solution.lower.is_positive());
    assert!(independent.solution.action_probability == [Q::zero(), Q::one()]);
    assert!(independent.beats_hold());
    // Append another native settlement coordinate. Hold is common and
    // the marginal distribution, book and funding of A do not change.
    {
        let mut joint = domain.clone();
        let a = joint.factors[0].asset.clone();
        let b = (a.0.clone(), b"EUR".to_vec());
        let mut foreign = joint.factors[0].clone();
        foreign.id.push_str("-foreign");
        foreign.asset = b.clone();
        let mut other = scoped_key(native.listing.id());
        other.1.extend_from_slice(b"-foreign");
        foreign.claims = vec![other.clone()];
        joint.factors.push(foreign);
        for row in &mut joint.rows {
            row.push(row[0]);
        }
        let sibling = |listing| Leg {
            liquidity: crate::settlement::response::Liquidity::Marketable,
            origin: native.origin.clone(), listing, side: Side::Buy,
            limit: price.clone(), quantity: Q::from_u64(2),
            condition: "limit_gtc".into(), reduce_only:false,
            book_seq:Some(native.provenance.cut),
        };
        let action = |tag:&str,legs:Vec<Leg>| Basket {
            tag:tag.into(),outcomes:(0..2).map(|i|path(i,legs.iter().map(|_|Vec::new()).collect())).collect(),legs,
        };
        menu.push(action("sibling",vec![sibling(other.clone())]));
        menu.push(action("joint",vec![sibling(scoped_key(native.listing.id())),sibling(other)]));
        let groups = release::scopes(fold.view(), &joint, &menu);
        assert_eq!(groups.units[&a], [0,1]);
        assert_eq!(groups.units[&b], [0,2]);
        assert_eq!(groups.excluded.len(),1);
        assert_eq!(groups.excluded[0].action,3);
        let mut mixed = law(vec![number_q("1/4");4]);
        mixed.probabilities.extend([vec![half.clone();2],vec![half.clone();2]]);
        let recalculated = |unit| release::compile_component(fold.view(),&input,&joint,&menu,
            std::slice::from_ref(&mixed),(unit, &groups.units[unit]), (4,&gap));
        let after = recalculated(&a).expect("independent funded sibling");
        assert!(after.solution.lower == independent.solution.lower);
        assert!(after.solution.upper == independent.solution.upper);
        assert!(after.policy.model == independent.policy.model);
        assert!(recalculated(&b).is_err());
        menu.truncate(2);
    }
    // A closed, common-clock decision is the one-stage case of the
    // causal policy game. Exercise the ordinary economic caller and keep
    // the diagnostic unwritable even with a positive growth witness.
    use crate::economic::{decide_input, PolicyTask, PolicyValue};
    let mut timed = input.clone();
    timed.policy = Some(PolicyTask::from_release(&independent, Q::from_u64(60)).unwrap());
    let result = decide_input(&timed);
    assert!(!result.admitted && result.activation.is_none());
    let Some(PolicyValue::Through(finite)) = &result.policy else {
        panic!("missing finite plan: {:?}", result.failure);
    };
    assert!(finite.action_probability == independent.solution.action_probability);
    assert!(finite.lower_rate == independent.solution.lower && finite.upper_rate == independent.solution.upper);
    assert!(PolicyTask::from_release(&independent, Q::from_u64(59)).is_err());
    // Fixed read charged before every branch of the recorded PMUS menu.
    // The observation and release kernel are controlled alternatives.
    let read = |p: &crate::economic::release::Valuation, labels: &[u64], cost: &Q| {
        crate::economic::information::read::price(&input, p, labels, native.pool_id, cost)
    };
    let price_of_read = native.terms.balance_grid.to_q();
    let revealed = read(&independent, &[0, 1], &price_of_read).unwrap();
    assert!(
        revealed["conditional_funding"]["net"].is_string(),
        "{revealed}"
    );
    let no_answer = read(&independent, &[0, 0], &price_of_read).unwrap();
    // A perfectly informative read avoids the one-quarter mass on a
    // losing single fill. No answer leaves the original strategy net of
    // exactly the read debit, even if the order never fills.
    let loss = independent.policy.model.actions[1].outcomes[0].pool_paths[0].postings[0]
        .posting
        .amount
        .neg();
    assert_eq!(
        revealed["conditional_funding"]["net"],
        qs(&loss.mul(&number_q("1/4")).sub(&price_of_read))
    );
    assert_eq!(
        no_answer["selected_net_cash_change"],
        qs(
            &number_q(no_answer["best_committed_cash_change"].as_str().unwrap())
                .sub(&price_of_read)
        )
    );
    eprintln!("PMUS paid-read control: revealed={revealed} no_answer={no_answer}");
    assert!(no_answer["conditional_funding"]["refused"].is_string());
    assert!(number_q(no_answer["net_improvement_nats"][1].as_str().unwrap()).is_negative());
    assert!(read(&independent, &[0, 1], &input.pools[0].cash).is_err());
    assert!(read(&independent, &[0], &price_of_read).is_err());
    let choice = independent.choose(&Q::zero()).unwrap();
    assert_eq!(choice.instructions.len(), 1);
    assert_eq!(choice.instructions[0].native_id, native.id);
    assert!(choice.instructions[0].maximum_debit.is_positive());
    assert!(!choice.resources.is_empty());
    let commitments = independent
        .wire_commitments(fold.view(), &half, "native-choice", 1000)
        .unwrap();
    assert_eq!(commitments.len(), 1);
    assert_ne!(
        commitments,
        independent
            .wire_commitments(fold.view(), &half, "other-choice", 1000)
            .unwrap()
    );
    assert!(independent.choose(&Q::one()).is_err());
    // Same public action, two private allocations. The first is fully
    // encumbered: a reject here must not throw away the funded competitor.
    let mut split = input.clone();
    let mut account = split.pools[0].clone();
    split.pools[0].encumbrance = split.pools[0].cash.clone();
    account.id = 2;
    account.account = "second-keeper".into();
    let mut route = native.clone();
    route.pool_id = account.id;
    route.account = account.account.clone();
    route.id = "unencumbered-route".into();
    split.pools.push(account);
    split.orders.push(route);
    let funded = compile(
        fold.view(),
        &split,
        &domain,
        &menu,
        &[law(vec![number_q("1/4"); 4])],
        4,
        &gap,
    )
    .unwrap();
    assert_eq!(funded.excluded_allocations.len(), 1);
    let short = &funded.excluded_allocations[0]["funding"];
    assert_eq!(short[0]["shortfall"], qs(&choice.instructions[0].maximum_debit));
    assert_eq!(short[1]["shortfall"], "0");
    assert_eq!(funded.choose(&half).unwrap().instructions[0].pool_id, 2);
    assert_eq!(funded.policy.model.states[0].pools.len(), 2);
    // No fresh exposure may be disguised as a disposal of inventory.
    menu[1].legs[0].reduce_only = true;
    let unowned = compare(&menu, law(vec![number_q("1/4"); 4])).unwrap();
    assert_eq!(unowned.excluded_allocations.len(), 1);
    assert!(unowned.choose(&half).unwrap().instructions.is_empty());
    menu[1].legs[0].reduce_only = false;
    let postings = &independent.policy.model.actions[1].outcomes[0].pool_paths[0].postings;
    assert_eq!(postings.len(), 2);
    assert!(
        postings[0].posting.amount.neg().sub(&price).is_positive(),
        "fee must survive lowering"
    );
    assert!(postings[1].posting.amount.is_zero());
    let toxic = || law(vec![half.clone(), Q::zero(), Q::zero(), half.clone()]);
    let selected = compare(&menu, toxic()).expect("same marginals; only losing trades fill");
    assert!(selected.solution.action_probability == [Q::one(), Q::zero()]);
    assert!(selected.solution.lower.is_zero() && selected.solution.upper.is_zero());
    assert!(selected.choose(&half).unwrap().instructions.is_empty());
    assert!(selected
        .wire_commitments(fold.view(), &half, "toxic", 1000)
        .unwrap()
        .is_empty());
    // A zero-mass path is still a physical path. No converting the horizon to release.
    menu[1].outcomes[2].released = false;
    let open = compare(&menu, toxic()).unwrap();
    assert_eq!(open.open_executions, vec![1]);
    assert_eq!(open.action_indices, vec![0]);
    assert!(open.solution.lower.is_zero());
    // No paid-arm data. Compare the actual limit, fee and native cash with
    // controlled public completion floors under adversarial coupling. Even
    // though this menu has no full fill we must fund (and price) its risk.
    let horizon=|cost:&Q| crate::economic::release::horizon::build(&input,&open,&domain,1,(Q::from_u64(60),cost),vec![vec![half.clone(),half.clone()]],&[]).unwrap();
    let one_tick = crate::economic::release::horizon::build(
        &input, &open, &domain, 1, (proposer::q_ratio_u64(1, 1_000_000_000).unwrap(), &Q::zero()),
        vec![vec![half.clone(),half.clone()]], &[],
    ).unwrap();
    let query = one_tick.query();
    let sol = proposer::growth::outer::solve(query.model, query.censored, query.open, query.hold, query.terms, query.support).unwrap();
    let forward = query.paired_at(&sol, &Q::one()).unwrap();
    let (upper, paired) = query.ceilings_at(&sol, &forward).unwrap();
    for gap in [upper.sub(&forward.positive_lower), paired.sub(&forward.relative_lower)] {
        assert!(!gap.is_negative() && !gap.sub(&open.policy.maximum_gap).is_positive());
    }
    let stress=|cost:&Q,mass:&Q|{
        let h=horizon(cost);let q=h.query();
        let sol=proposer::growth::outer::solve(q.model,q.censored,q.open,q.hold,q.terms,q.support).unwrap();
        let mut at=q.paired_at(&sol,mass).unwrap();q.verify_at(&sol,mass,&at).unwrap();
        let rates=(at.positive_lower.clone(),at.relative_lower.clone());
        at.relative_lower=at.relative_lower.add(&Q::one());assert!(q.verify_at(&sol,mass,&at).is_err());
        let debit=&open.program(1).unwrap().instructions[0].maximum_debit;
        let need=proposer::growth::prefix::requirements(q.model,1,q.terms).unwrap();
        assert!(need.cash_draw==*debit);
        eprintln!("PMUS controlled horizon mass={} charge={} peak={} lower={} relative={}",qs(mass),qs(cost),qs(debit),qs(&rates.0),qs(&rates.1));
        rates
    };
    let inverse=|cost:&Q|crate::settlement::support::Frontier::solve(horizon(cost)).unwrap().receipt().unwrap();
    let boundary=inverse(&Q::zero());
    // Same PMUS route, both limit units reserved in every branch. A keeper-
    // reconciled singleton means exactly one unit is charged and paid; the
    // rest becomes usable again. Unknown final counts still lose the cap.
    let with_events=|events:&[(Vec<Q>,Q)]| crate::economic::release::horizon::build(&input,&open,&domain,1,(Q::from_u64(60),&Q::zero()),vec![vec![half.clone(),half.clone()]],events);
    let partial_event=(vec![Q::one()],Q::one());
    let mut ev=with_events(std::slice::from_ref(&partial_event)).unwrap();
    let cmp=|h:&crate::economic::release::horizon::Envelope|{
        let q=h.query(); let sol=proposer::growth::outer::solve(q.model,q.censored,q.open,q.hold,q.terms,q.support).unwrap();
        let at=q.paired_at(&sol,&Q::zero()).unwrap();q.verify_at(&sol,&Q::zero(),&at).unwrap();at.relative_lower
    };
    assert!(cmp(&ev).is_positive());
    assert!(ev.economics().unwrap().prefix.cash_draw==open.program(1).unwrap().instructions[0].maximum_debit);
    let partial_value = ev.query().reprice(&Q::zero()).unwrap();
    let partial_prices = ev.price_limits(&input, open.program(1).unwrap(),
        &ev.economics().unwrap(), &partial_value).unwrap();
    assert!(partial_prices["orders"][0]["last_strict"]["limit"].is_string());
    // A recovered single unit owes the one-unit schedule, regardless of
    // the two-unit reserve. Check the exact product of terminal balances.
    for name in ["last_strict", "first_non_strict_or_unfunded"] {
        let point = &partial_prices["orders"][0][name];
        let limit = number_q(point["limit"].as_str().unwrap());
        let debit = super::order_debit(&native.terms, Side::Buy, &Q::one(), &limit).unwrap();
        let w = &ev.model.states[0].pools[0].opening_cash;
        let x = w.sub(&debit);
        let gain = x.mul(&x.add(&Q::one())).sub(&w.mul(w));
        assert_eq!(gain.is_positive(), name == "last_strict", "{point}");
    }
    ev.law.restrictions.clear();assert!(cmp(&ev).is_negative());
    let none=with_events(&[(vec![Q::zero()],Q::one())]).unwrap();assert!(cmp(&none).is_zero());
    assert!(with_events(&[partial_event.clone(),partial_event]).is_err());
    assert!(with_events(&[(vec![Q::from_u64(3)],Q::one())]).is_err());
    assert_eq!(boundary["possible"],true);
    // At capacity the two grades pay 0 and 2. At the break-even gross
    // debit D, (W-D)(W-D+2)=W², with no logs or LP in this cross-check.
    let h=horizon(&Q::zero());
    let opening=&h.model.states[0].pools[0].opening_cash;
    let difference=|s:&Value| {
        let d=number_q(s.as_str().unwrap());
        let left=opening.sub(&d);
        left.mul(&left.add(&Q::from_u64(2))).sub(&opening.mul(opening))
    };
    let band=&boundary["at_capacity"]["cost"]["break_even_debit"];
    assert!(difference(&band[0]).is_positive()&&difference(&band[1]).is_negative());
    let unit=&boundary["at_capacity"]["cost"]["break_even_cost_per_unit"];
    for j in 0..2 {assert!(number_q(unit[j].as_str().unwrap()).mul(&Q::from_u64(2))==number_q(band[j].as_str().unwrap()));}
    // At 50% execution all successful trades may land on the losing
    // grade. Test the negative-margin branch independently as well.
    let q=h.query();
    let sol=proposer::growth::outer::solve(q.model,q.censored,q.open,q.hold,q.terms,q.support).unwrap();
    let paid=q.paired_at(&sol,&half).unwrap();
    assert!(q.reprice(&half).unwrap() == paid);
    let economics = h.economics().unwrap();
    let toxic_prices = h.price_limits(&input,open.program(1).unwrap(),&economics,&paid).unwrap();
    assert!(toxic_prices["orders"][0]["last_strict"].is_null());
    let perfect = q.paired_at(&sol, &Q::one()).unwrap();
    let prices = h.price_limits(&input,open.program(1).unwrap(),&economics,&perfect).unwrap();
    let last = &prices["orders"][0]["last_strict"];
    let next = &prices["orders"][0]["first_non_strict_or_unfunded"];
    assert!(difference(&last["maximum_debit"]).is_positive(), "{last}");
    assert!(!difference(&next["maximum_debit"]).is_positive(), "{next}");
    assert!(number_q(next["limit"].as_str().unwrap()).sub(&number_q(last["limit"].as_str().unwrap()))
        == native.terms.price_tick.to_q());
    let clock = economics.recovery(&perfect, &perfect.positive_lower).unwrap();
    assert_eq!(clock["seconds_strictly_below"], "60");
    assert!(economics.recovery(&paid,&Q::zero()).unwrap()["seconds_strictly_below"].is_null());
    eprintln!("PMUS conditional native-price control {prices} partial {partial_prices}");
    let bad=h.economics().unwrap().limits(&paid).unwrap();
    assert_eq!(bad["break_even_debit"][0],"0");
    assert!(number_q(bad["break_even_debit"][1].as_str().unwrap()).sub(&number_q("0.4689")).is_negative());
    let cut=number_q(boundary["required_mass_strictly_above"].as_str().unwrap());
    assert!(!stress(&Q::zero(),&cut).0.is_positive());
    assert!(stress(&Q::zero(),&cut.add(&number_q("1/1000000"))).0.is_positive());
    assert_eq!(inverse(&Q::from_u64(2))["possible"],false);
    eprintln!("verified native frontier {boundary}");
    let positive=stress(&Q::zero(),&number_q("99/100"));
    assert!(positive.0.is_positive()&&positive.1.is_positive());
    assert!(stress(&Q::zero(),&half).0.is_negative());
    let displaced=stress(&Q::from_u64(2),&number_q("99/100"));
    assert!(displaced.0==positive.0 && displaced.1.is_negative());
    menu[1].outcomes[2].fills[0][0].quantity = Q::from_u64(2);
    let known = compare(&menu, toxic()).unwrap();
    assert_eq!(known.solution.bounded_actions, vec![0, 1]);
    let unknown_time = compare(&menu, law(vec![number_q("1/4"); 4])).unwrap();
    assert_eq!(unknown_time.solution.bounded_actions, vec![0]);
    assert!(PolicyTask::from_release(&unknown_time, Q::from_u64(60)).is_err());
    assert!(PolicyTask::from_release(&open, Q::from_u64(60)).is_err());
    assert!(crate::economic::information::read::price(
        &input,
        &unknown_time,
        &[0, 1],
        native.pool_id,
        &price_of_read
    )
    .is_err());
    assert!(
        unknown_time.solution.endpoints.lower.is_positive()
            && unknown_time.solution.upper.is_zero()
    );
    menu[1].outcomes[2].fills[0][0].quantity = Q::one();
    // Even without a release date, the gross terminal loss under toxic fills
    // is identified: half of paths lose the 22-cent purchase, half never fill.
    let mut censored = menu;
    for path in &mut censored[1].outcomes {
        path.released = false;
    }
    let diagnostic =
        crate::economic::release::sensitivity(fold.view(), &domain, &censored, &[toxic()]).unwrap();
    let row = &diagnostic[1]["laws"][0];
    assert_eq!(row["fill_probability"], "1/2");
    assert_eq!(row["censored_probability"], "1");
    assert_eq!(
        row["expected_terminal_pnl_before_charges"][0]["gross"],
        "-11/100"
    );
    let mut menu = censored;
    for path in &mut menu[1].outcomes {
        path.released = true;
    }
    menu[1].outcomes[2].fills[0][0].quantity = Q::from_u64(3);
    assert!(compare(&menu, toxic()).is_err());
}

#[test]
fn retained_pmus_continuation_uses_observed_reports_not_future_grades() -> Result<(), String> {
    use crate::settlement::response::{Basket, Fill, Law, Leg, Liquidity, Path, Step, Transition::*};
    let (fold, input, domain) = recorded_market();
    let native = input.orders.iter().find(|o| matches!(o.side, Side::Buy)).unwrap();
    let price = native.levels[1].price.clone();
    let end = 60_000_000_000;
    let step = |elapsed_ns, event| Step { elapsed_ns, sequence: None, leg: 0, event };
    // Recorded market, cash and fee schedule. The fill clock, cancel reply
    // and information content of the intervening depth update are controls.
    let menu = |hidden: bool, inconsistent: bool| {
        let pair = |cancel: bool| Basket {
            tag: if cancel {"pull"} else {"leave"}.into(),
            legs: vec![Leg { liquidity: Liquidity::Marketable, origin: native.origin.clone(),
                listing: scoped_key(native.listing.id()), side: Side::Buy, limit: price.clone(),
                quantity: Q::one(), condition: "limit_gtc".into(), reduce_only:false,
                book_seq:Some(native.provenance.cut) }],
            outcomes: (0..2).map(|grade| {
                let signal = if hidden { 0 } else if cancel && inconsistent { 1-grade } else { grade };
                let mut steps = vec![step(0,Submit), step(1,Depth { buy:true, price:qs(&price),quantity:(signal+1).to_string() })];
                let fills = if cancel {
                    steps.extend([step(2,CancelRequested),step(3,Canceled),step(4,FinalCount { quantity:"0".into() })]);
                    vec![]
                } else {
                    steps.push(step(4,Execution{ index:0 }));
                    vec![Fill { quantity:Q::one(),price:price.clone(),elapsed_ns:4,role:view::TermRole::Taker }]
                };
                Path { trajectory:Some(steps),settlement_row:grade,fills:vec![fills],elapsed_ns:end,released:true,successor:grade.to_string() }
            }).collect(),
        };
        vec![Basket { tag:"hold".into(), legs:vec![], outcomes: (0..2).map(|grade| Path {
            trajectory:None,settlement_row:grade,fills:vec![],elapsed_ns:end,released:true,successor:grade.to_string()
        }).collect() },pair(true),pair(false)]
    };
    let run = |actions:&[Basket]| {
        let laws = [Law { id:[1;32],vertex:0,probabilities:vec![vec![number_q("1/2");2];3] }];
        release::compile(fold.view(),&input,&domain,actions,&laws,8,&number_q("1/10000000"))
    };
    let visible = menu(false,false);
    let p = run(&visible)?;
    assert!(p.program(1)?.strategy.as_ref().unwrap().needs_successor());
    assert!(!p.program(2)?.strategy.as_ref().unwrap().needs_successor());
    let encode = |i| release::Valuation::encode(&input,fold.view(),p.program(i)?,"pmus-prefix",1000);
    assert_eq!(encode(1).unwrap_err(), "conditional successor needs its own fresh activation");
    assert_eq!(encode(2)?.len(),1);
    let causal = p.causal(&visible,end)?;
    let plan = causal.receipt();
    assert!(causal.at(1).is_none());
    let root = causal.at(2).ok_or("missing funded fallback")?;
    assert!(root.lower_rate.sub(&p.solution.upper).is_positive());
    assert!(root.action_probability.iter().all(|x| x.is_zero() || x == &Q::one()));
    assert_eq!(plan["improves_fixed"],true,"{plan}");
    {
        use proposer::growth::outer::{frontier::At, Certificate};
        let price = Certificate { value:number_q("1/100"), primal:Vec::new(),dual:Vec::new() };
        let bound = At { mass: Q::one(), elapsed:Q::from_u64(60),
            positive_lower:number_q("1/6000"), relative_lower:number_q("1/6000"),
            positive:vec![price.clone()], relative:vec![price] };
        let tree = std::sync::Arc::new(p.causal(&visible,end)?);
        let mut selected = tree.select(2,&p,&bound)?.ok_or("missing selected successor")?;
        assert!(selected.plan.lower_rate.sub(&bound.positive_lower).is_positive());
        selected.check(&p,2,&bound)?;
        let routes=selected.routes(end)?;
        assert_eq!(routes.len(),2);
        assert_eq!(routes.iter().filter(|r|!r.commands.is_empty()).count(),1);
        assert!(routes.iter().all(|r|r.at.0==2 && r.before==end && r.signals.len()==1));
        for route in routes {
            let gain=route.change.ok_or("missing observable continuation price")?;
            assert_eq!(gain.lower_nats.is_positive(),!route.commands.is_empty());
        }
        assert!(selected.check(&p,1,&bound).is_err());
        selected.plan.proof.clear();
        assert!(selected.check(&p,2,&bound).is_err());
    }
    assert!(p.causal(&visible,end-1).is_err());
    let blind = menu(true,false);
    let a = run(&blind)?;
    let blind_value = a.causal(&blind,end)?;
    let same = blind_value.receipt();
    assert!(!blind_value.at(2).unwrap().lower_rate.sub(&a.solution.upper).is_positive());
    assert_eq!(same["improves_fixed"],false);
    assert_eq!(same["lower_rate"],qs(&a.solution.lower));
    // One response never acknowledges its final fill count. It belongs
    // in the causal model at full locked debit, even if the censor
    // removes its fixed-release reward from the renewal problem.
    let mut censored = menu(false, false);
    let pending = &mut censored[2].outcomes[0];
    pending.released = false;
    pending.fills[0].clear();
    pending.trajectory.as_mut().unwrap().truncate(2);
    let open = run(&censored)?;
    assert_eq!(open.open_executions, vec![2]);
    let bounds = open.causal(&censored, end)?;
    let actual = bounds.at(2).ok_or("missing censored allocation")?;
    assert!(!actual.lower_rate.sub(&root.upper_rate).is_positive());
    let reserved = qs(&open.program(2)?.instructions[0].maximum_debit.neg());
    assert!(bounds.receipt()["menus"].as_array().unwrap().iter().any(|m| {
        m["branches"].as_array().unwrap().iter().any(|b| {
            let branch: serde_json::Value = serde_json::from_str(b[0].as_str().unwrap()).unwrap();
            branch[1] == 0 && branch[2].as_array().is_some_and(|pools| {
                pools.iter().any(|pool| pool[0] == json!([end]) && pool[1] == json!([reserved]))
            })
        })
    }));
    // A hidden intraperiod cash change with the same terminal amount
    // cannot become a different private information state.
    let mut shifted = run(&visible)?;
    let pool = shifted.policy.model.actions[2].outcomes[0].pool_paths.iter_mut()
        .find(|p| !p.postings.is_empty()).unwrap();
    pool.maintenance[0] = Q::one();
    assert!(shifted.causal(&visible,end).is_err());
    // Both reports have marginal probability one half, but the assignment
    // to grade differs under the two *future* cancellation instructions.
    let inconsistent = menu(false,true);
    assert!(matches!(run(&inconsistent)?.causal(&inconsistent,end),
        Err(reason) if reason == "later command changes earlier joint observation law"));
    Ok(())
}

fn diagnostic_survivor(id: u8, probabilities: &[Q]) -> Survivor {
    Survivor {
        id: [id; 32],
        wealth: Q::one(),
        pending_stake: Q::zero(),
        settled_stakes: 0,
        domain: ProjectedCredalDomain {
            a: vec![vec![Q::one()]],
            b: vec![Q::one()],
            projection: probabilities.iter().cloned().map(|p| vec![p]).collect(),
        },
    }
}

fn checked_wealth(problem: &SparseGrowthProblem, candidate: &[Q]) -> Vec<Q> {
    let (base, exposure) = opt(after_cost_affine(problem, candidate.len()), "dimensions")
        .expect("compiled affine wealth");
    let contribution =
        opt(matrix_vector(&exposure, candidate), "dimensions").expect("complete native candidate");
    base.iter()
        .zip(contribution)
        .map(|(base, change)| base.add(&change))
        .collect()
}

#[test]
fn diagnostic_joint_law_changes_retained_pmus_orders_with_native_checks_intact() {
    let (_fold, input, domain) = recorded_market();
    let baseline = decide_input(&input);
    assert!(baseline.failure.is_none(), "{:?}", baseline.failure);
    assert!(baseline.portfolio.is_some());
    assert!(
        baseline.selected.is_empty(),
        "a lone unlinked range claim has no static surplus"
    );

    // Two persistent-law alternatives are convexified only inside this static expectation.
    // Their probabilities are an explicit sensitivity control, never a calibration receipt.
    let survivors = vec![
        diagnostic_survivor(1, &[number_q("1/4"), number_q("3/4")]),
        diagnostic_survivor(2, &[number_q("1/5"), number_q("4/5")]),
    ];
    let law = JointValuation {
        domain: &domain,
        survivors: &survivors,
    };
    let decision = decide_input_conditioned(&input, Some(&law));
    assert!(decision.failure.is_none(), "{:?}", decision.failure);
    assert!(
        !decision.selected.is_empty(),
        "K must change actual native quantities"
    );
    assert!(decision
        .selected
        .iter()
        .all(|order| matches!(order.side, Side::Buy)));
    assert!(
        !decision.admitted,
        "diagnostic K and an incomplete account history do not admit an order"
    );
    let certificate = decision
        .portfolio
        .as_ref()
        .expect("independently checked joint portfolio");
    assert!(certificate.checked.lower.is_positive());

    let mut problem = compile_problem(&input).expect("complete original native problem");
    let original_a = problem.growth.portfolio_a.clone();
    let original_b = problem.growth.portfolio_b.clone();
    condition_problem(&input, &mut problem, &law).expect("joint payout lowering");
    assert!(problem.growth.portfolio_a == original_a);
    assert!(problem.growth.portfolio_b == original_b);
    assert!(problem.growth.credal.projection[0].iter().all(Q::is_zero));
    let independently_checked = checked(check_sparse_growth(&problem.growth, &certificate.witness))
        .expect("the pure checker accepts the complete conditioned problem");
    assert!(independently_checked == certificate.checked);
    assert!(certificate
        .checked
        .candidate_wealth
        .iter()
        .all(Q::is_positive));

    let mut entries = Vec::new();
    let mut uses = Vec::new();
    for selected in &decision.selected {
        let (index, order) = input
            .orders
            .iter()
            .enumerate()
            .find(|(_, o)| o.id == selected.id)
            .expect("selection names its original native order");
        assert!(selected.provenance == order.provenance);
        let spec = OrderSpec {
            side: order.side,
            quantity: selected.quantity.clone(),
            limit: selected.limit_price.clone(),
            least_fill: order.terms.least_fill.clone(),
            price_tick: order.terms.price_tick.clone(),
        };
        let debit = opt(
            binary_order_debit(
                &spec,
                order.terms.binary_unit().unwrap(),
                std::slice::from_ref(&order.terms.taker_fee),
                &order.terms.balance_grid,
            ),
            "native order debit",
        )
        .expect("source-law debit bound");
        assert!(debit == selected.worst_debit);
        assert!(
            selected.gross_fee.is_positive(),
            "retained taker fees are not zeroed by K"
        );
        assert!(
            certificate.witness.candidate[problem.order_columns[index].fee]
                == selected.fee_and_slippage_bound
        );
        assert!(!q_lt(&selected.fee_and_slippage_bound, &selected.gross_fee));
        entries.push(CertPoolEntry {
            pool_id: order.pool_id,
            amount: debit,
        });
        uses.extend(selected.route_uses.iter().cloned());
    }
    let pools: Vec<_> = input
        .pools
        .iter()
        .map(|pool| CertPoolBalance {
            pool_id: pool.id,
            cash: pool.cash.clone(),
            existing_encumbrance: pool.encumbrance.clone(),
        })
        .collect();
    checked(check_pool_funding(&pools, &entries, &[]))
        .expect("actual retained native cash funds the orders");
    checked(view::liquidity::check_inventory_uses(
        &input.resources,
        &input.routes,
        &input.reserved,
        &uses,
    ))
    .expect("each original native depth resource is counted once");
    let first = &pools[0];
    assert!(!matches!(
        check_pool_funding(
            &pools,
            &[CertPoolEntry {
                pool_id: first.pool_id,
                amount: first.cash.add(&Q::one()),
            }],
            &[]
        ),
        Verdict::Established { .. }
    ));
    let first_route = &input.routes[0];
    assert!(!matches!(
        view::liquidity::check_inventory_uses(
            &input.resources,
            &input.routes,
            &input.reserved,
            &[RouteUse {
                route_id: first_route.id,
                quantity: first_route.capacity.add(&Q::one())
            }],
        ),
        Verdict::Established { .. }
    ));
}

#[test]
fn finite_diagnostic_payout_domain_keeps_omitted_native_support_and_zero_mass_solvency() {
    let (fold, input, mut domain) = recorded_market();
    // Forecast only the actual declared high payout. This finite integration model deliberately
    // omits the native low endpoint; that endpoint still constrains the entire portfolio.
    let full = domain.factors[0].outcomes[1].clone();
    domain.factors[0].outcomes = vec![full];
    domain.rows = vec![vec![0]];
    let domain = native_domain(fold.view(), &Corpus::from_view(fold.view()), &domain)
        .expect("a probability integration domain need not enumerate hard support");
    let survivors = vec![diagnostic_survivor(1, &[Q::one()])];
    let law = JointValuation {
        domain: &domain,
        survivors: &survivors,
    };
    let mut problem = compile_problem(&input).expect("original native support");
    let original_a = problem.growth.portfolio_a.clone();
    let original_b = problem.growth.portfolio_b.clone();
    let seed = solve_static_portfolio(&problem.growth, problem.native_columns)
        .expect("strictly solvent original static candidate");
    condition_problem(&input, &mut problem, &law).expect("condition finite expectation only");
    assert!(problem.growth.portfolio_a == original_a);
    assert!(problem.growth.portfolio_b == original_b);
    assert_eq!(problem.growth.base_cash.len(), 2);
    assert!(problem.growth.credal.projection[0].iter().all(Q::is_zero));
    let reference = checked_wealth(&problem.growth, &seed.primal);
    let positive = proposer::sparse_portfolio::certify_joint_portfolio(
        &problem.growth,
        &seed.primal,
        &reference,
        problem.native_columns,
        12,
    )
    .expect("the full native hard-support witness is checked despite zero probability");
    assert!(positive.checked.adverse_law[0].is_zero());

    // Decrease the independent worst-payoff witness until hard-support wealth is exactly zero.
    // This keeps the original sparse inequalities feasible and leaves the finite K row unchanged.
    // A checker that silently dropped its probability-zero row would accept this forged witness.
    let mut invalid = seed.primal.clone();
    let (_, negative) = problem.factor_columns[0];
    invalid[negative] = invalid[negative].add(&reference[0].mul(&problem.growth.bankroll.to_q()));
    invalid[problem.native_columns..].fill(Q::zero());
    let used = opt(
        sparse_matrix_vector(&problem.growth.portfolio_a, &invalid),
        "dimensions",
    )
    .expect("altered support witness");
    for (i, (bound, used)) in problem.growth.portfolio_b.iter().zip(used).enumerate() {
        invalid[problem.native_columns + i] = bound.sub(&used);
    }
    checked(check_sparse_primal(
        &problem.growth.portfolio_a,
        &problem.growth.portfolio_b,
        &invalid,
    ))
    .expect("the source funding, capacity and endpoint inequalities remain feasible");
    let wealth = checked_wealth(&problem.growth, &invalid);
    assert!(wealth[0].is_zero());
    assert!(wealth[1] == reference[1] && wealth[1].is_positive());
    let mut forged = positive.witness;
    forged.candidate = invalid;
    assert!(matches!(
        check_sparse_growth(&problem.growth, &forged),
        Verdict::Rejected {
            reason: RejectReason::LogDomain
        }
    ));
}

#[test]
fn production_fee_dispatch_keeps_published_law_when_retained_fills_fit_empirical_mode() {
    let (mut fold, input, _domain) = recorded_market();
    let order = input
        .orders
        .iter()
        .find(|order| matches!(order.side, Side::Buy))
        .expect("a prospective native buy with retained published terms");
    let OrderFeeFoldSpec::CumulativeCap {
        rounding,
        quantum,
        empirical_buy_per_price_level,
    } = &order.terms.order_fold
    else {
        panic!("the retained PMUS cumulative-cap declaration");
    };
    assert!(
        *empirical_buy_per_price_level,
        "the empirical observation remains source metadata"
    );

    // Original receipt order is the reverse of this order's execution prefix. Preserve both
    // complete pages; the production application must recover the prefix from cumQuantity.
    // Execution receipts are not invented L2 levels or a new claim about available depth.
    let account = "recorded-fee-history";
    for page in ["p042", "p043"] {
        append(
            &mut fold,
            "polymarket-us",
            "rest/activities",
            account,
            evidence::read(&format!(
                "20261205T073848Z/pmus/portfolio_activities_{page}.json"
            )),
        );
    }
    let usd = input
        .pools
        .iter()
        .find(|pool| pool.id == order.pool_id)
        .expect("the prospective order's bound native cash pool")
        .asset
        .clone();
    let ledger = fold
        .view()
        .account("polymarket-us", account, &usd)
        .expect("the retained executions' native cash ledger");
    assert!(ledger.conflicts.is_empty());
    let (posting_id, _) = ledger
        .order_fee_inputs
        .iter()
        .find(|(_, inputs)| {
            inputs.order_id == "E3KDFGY015P1"
                && inputs.cumulative_quantity.as_ref() == Some(&number_q("10"))
        })
        .expect("the second actual execution, identified by its native cumulative quantity");
    let application =
        match fold
            .view()
            .order_fee_application("polymarket-us", account, &usd, posting_id)
        {
            Ok(application) => application,
            Err(_) => panic!("the source-bound complete execution prefix was rejected"),
        };
    assert_eq!(application.prefix.len(), 2);
    assert!(application
        .sources
        .iter()
        .all(|source| fold.view().has_retained_source(source)));
    assert!(application.term.rate == order.terms.taker_rate);
    assert!(application.term.rounding == *rounding);
    assert!(application.term.quantum == *quantum);
    assert!(&application.term.full_payout == order.terms.binary_unit().unwrap());
    assert!(application.prefix[0].cumulative_quantity == number_q("5"));
    assert!(application.prefix[1].cumulative_quantity == number_q("10"));
    assert!(application.prefix.iter().all(|occurrence| {
        occurrence.fill.qty == number_q("5") && occurrence.fill.yes_price == number_q("0.61")
    }));
    assert!(application.prefix[0].amount == number_q("-0.08"));
    assert!(application.prefix[1].amount == number_q("-0.09"));
    assert!(application.prefix[1].cumulative_fee == number_q("0.17"));

    let fills: Vec<_> = application
        .prefix
        .iter()
        .map(|occurrence| occurrence.fill.clone())
        .collect();
    let fees =
        evaluate_order_fees(&order.terms, &fills).expect("production published fee dispatch");
    // At the source rate, each original fill has raw fee 0.08267025. Its independently
    // rounded charge is 0.08, and the published cumulative cap may only reduce it.
    assert!(fees == vec![number_q("0.08"), number_q("0.08")]);
    assert!(sum(fees) == number_q("0.16"));
    assert!(matches!(application.check_amount(),
        Verdict::Refuted {
            kind: exact::certificate::WitnessKind::PostingTermMismatch,
            loc: exact::certificate::WitnessLoc::Index { index: 1 },
            violation,
        } if violation == number_q("0.01")));

    // Prospective API terms do not prove this historical order's entry channel. Retain
    // the numerical comparison as conditional; automatic generation is not API entry.
    assert_eq!(application.unresolved_scope.len(), 1);
    assert_eq!(application.unresolved_scope[0].term, "order_entry");
    assert_eq!(
        application.unresolved_scope[0].values,
        vec!["api".to_owned()]
    );
    assert!(matches!(
        application.check(),
        Verdict::Rejected {
            reason: RejectReason::PostingTermMissing
        }
    ));
}
