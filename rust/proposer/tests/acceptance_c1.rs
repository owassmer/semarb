//! Locked `docs/ACCEPTANCE.md` §C1 executable acceptance suite for `proposer` delegation and
//! zero-duplicate kernel soundness (plus real recorded 148-basket Kalshi cohort verification).

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

use exact::amount::Rounding;
use exact::certificate::{
    CertClearingRule, CertConditioningWitness, RejectReason, Verdict, WitnessKind, WitnessLoc,
};
use exact::decimal::{read as read_decimal, Exponents};
use exact::fees::FeeSchedule;
use exact::num::{PosMag, PosQ, Q};
use exact::opt::Opt;
use proposer::{
    allocate_across_pools, build_and_verify_funding_witness, certify_dated_calendar_arb,
    enumerate_admissible_worlds, evaluate_semantic_scope, evaluate_separator_lower_bound,
    grow_floored_step, marshall_olkin_renewal_rate, model_free_put_strip_es_bound,
    optimal_fragility_order, propose, propose_credal_transport, propose_desk_work_voi,
    propose_treasury_transfer, q_from_i64, q_from_u64, q_ratio_u64, shrunk_lr_evalue,
    solve_tier1_bracket, solve_topk_cvar_subbasket, stated_worlds, verify_clearing_margin,
    verify_fills_fee_schedules, verify_lp_solution, verify_partial_fill_exposure,
    verify_tier1_bracket, AffinePiece,
    BookLevel, Budget, CandidateMove, CanonicalLegFill, CommonShockSpec, ConstraintAuthority,
    CredalTransportRequest, DeskWorkVoiRequest, DiscreteLaw, EscrowStatus, FactorClique,
    FactorGraph, FundedTicketLedger, FundingSpec, FundingWitness, InstrumentBook, LpSolution,
    PiecewiseAffinePayoff, PoolBalance, PoolKey, ProposalTier, ProposerError, PutStripQuote,
    RenewalOpportunity, SemanticClause, SemanticConstraint, SequentialLegSpec, StandardFormLp,
    Stated, ThreeWayReading, TreasuryState, TreasuryTransferRequest,
};

fn qu(numer: u64, denom: u64) -> Q {
    q_ratio_u64(numer, denom).expect("non-zero denom")
}

fn pos_q(numer: u64, denom: u64) -> PosQ {
    PosQ::of(
        PosMag::from_u64(numer).expect("numer > 0"),
        PosMag::from_u64(denom).expect("denom > 0"),
    )
}

fn parse_ratio_str(raw: &str) -> Q {
    if let Some((n_str, d_str)) = raw.split_once('/') {
        let n: u64 = n_str.parse().expect("numer");
        let d: u64 = d_str.parse().expect("denom");
        qu(n, d)
    } else {
        let n: u64 = raw.parse().expect("int");
        q_from_u64(n)
    }
}

#[test]
fn c1_proposer_delegates_all_checks_with_zero_shadowed_verifiers() {
    // 1. Flat ticket fee coupling in conjugate_at + Budget::risk_of + solve_tier1_bracket:
    let bk = InstrumentBook::with_ticket_fee(
        vec![BookLevel::new(qu(40, 100), q_from_u64(10), Q::zero()).expect("ask")],
        vec![BookLevel::new(qu(60, 100), q_from_u64(10), Q::zero()).expect("bid")],
        q_from_u64(2),
    )
    .expect("book");
    // At p=0.50, lambda=1, cap=1:
    //   ask margin = 0.50 - 0.40 - 0.40 = -0.30 (0)
    //   bid margin = 0.60 - 0.50 - 1*(1 - 0.60) = -0.30 (0)
    // At p=0.90, lambda=1, cap=1:
    //   ask margin = 0.90 - 0.40 - 0.40 = 0.10 -> 10*0.10 = 1.00; (1+1)*2 = 4 -> max(0, 1 - 4) = 0!
    assert!(bk.conjugate_at(&qu(90, 100), &Q::one(), &Q::one()).is_zero());
    // At p=1.50, lambda=1, cap=1: ask margin = 1.50 - 0.80 = 0.70 -> 7.00 - (1+1)*2 = 3.00!
    assert!(bk.conjugate_at(&qu(15, 10), &Q::one(), &Q::one()) == q_from_u64(3));
    let bud = Budget::new(q_from_u64(10), vec![Q::one()]);
    let risk = bud.risk_of(
        std::slice::from_ref(&bk),
        &[CanonicalLegFill {
            instrument: 0,
            is_buy: true,
            level_index: 0,
            qty: q_from_u64(10),
        }],
    );
    // 10 * 0.40 + flat_ticket_fee(2) = 6!
    assert!(risk == q_from_u64(6));

    // 2. LP verifier delegates directly to `#![no_std]` `exact::certificate::check_lp_solution`,
    //    returning typed `ProposerError::Refuted { kind: WitnessKind::LpDualInfeasible, .. }`!
    let lp = StandardFormLp::build(
        vec![vec![Q::one(), Q::one()]],
        vec![q_from_u64(4)],
        vec![q_from_u64(2), q_from_u64(5)],
    )
    .expect("lp");
    let forged_lp = LpSolution::Optimal {
        primal: vec![q_from_u64(4), Q::zero()],
        dual: vec![q_from_u64(3)],
        objective: q_from_u64(8),
        basis: proposer::CertifiedBasis {
            kept_rows: vec![0],
            basis_cols: vec![0],
            b_inv: vec![vec![Q::one()]],
            dual: vec![q_from_u64(3)],
            null_row_identities: Vec::new(),
        },
        pivots: 0,
    };
    assert!(matches!(
        verify_lp_solution(&lp, &forged_lp),
        Err(ProposerError::Refuted {
            kind: WitnessKind::LpDualInfeasible,
            loc: WitnessLoc::Index { index: 0 },
            violation,
        }) if violation == Q::one()
    ));

    // 3. `optimal_fragility_order` is strictly transitive on the 3-cycle counterexample
    //    `(p=1, u=10), (p=1, u=0), (p=1/2, u=1)` AND places `(p=1, u=10)` strictly last!
    let cycle_legs = vec![
        SequentialLegSpec {
            id: 0,
            fill_prob: Q::one(),
            unwind_cost: q_from_u64(10),
        },
        SequentialLegSpec {
            id: 1,
            fill_prob: Q::one(),
            unwind_cost: Q::zero(),
        },
        SequentialLegSpec {
            id: 2,
            fill_prob: qu(1, 2),
            unwind_cost: Q::one(),
        },
        SequentialLegSpec {
            id: 3,
            fill_prob: Q::zero(),
            unwind_cost: q_from_u64(10),
        },
    ];
    let (ord, expected_cost) = optimal_fragility_order(&cycle_legs).expect("transitive sort");
    assert_eq!(ord[0], 3, "p=0 leg must go first");
    assert_eq!(ord[3], 0, "p=1, u>0 leg must go strictly last");
    assert!(expected_cost.is_zero(), "putting p=0 first gives 0 expected unwind cost");

    // 4. `TreasuryState` crash-safe tombstones + encumbrance guard + unknown destination rejection:
    let pa = PoolKey::of(b"venue", b"a");
    let pb = PoolKey::of(b"venue", b"b");
    let p_missing = PoolKey::of(b"venue", b"missing");
    let mut cash = BTreeMap::new();
    cash.insert(pa.clone(), q_from_u64(100));
    cash.insert(pb.clone(), q_from_u64(50));
    let mut enc = BTreeMap::new();
    enc.insert(pa.clone(), q_from_u64(85)); // Only $15 unencumbered!
    let mut tr = TreasuryState::with_encumbrance(cash, enc, BTreeMap::new());
    tr.credit_verified_migration(pa.clone(), pb.clone(), &pos_q(50, 1))
        .expect("mig");
    // Cannot transfer $20 when $85 of $100 is encumbered!
    assert!(matches!(
        tr.initiate_transfer("tx-enc".to_owned(), &pa, &pb, &pos_q(20, 1), &Q::zero(), &Q::zero()),
        Err(ProposerError::Refuted {
            kind: WitnessKind::PoolShortfall,
            loc: WitnessLoc::Pool { pool_id: 1 },
            violation,
        }) if violation == q_from_u64(5)
    ));
    // Cannot transfer into unknown destination pool!
    tr.credit_verified_migration(pa.clone(), p_missing.clone(), &pos_q(10, 1))
        .expect("mig");
    assert!(matches!(
        tr.initiate_transfer("tx-miss".to_owned(), &pa, &p_missing, &pos_q(10, 1), &Q::zero(), &Q::zero()),
        Err(ProposerError::Rejected(RejectReason::PoolMissing))
    ));
    // Valid $10 transfer -> settle -> tombstone blocks re-initiation AND double-settlement!
    assert!(tr
        .initiate_transfer("tx-ok".to_owned(), &pa, &pb, &pos_q(10, 1), &Q::zero(), &Q::zero())
        .expect("init"));
    tr.settle_transfer("tx-ok").expect("settle");
    assert_eq!(tr.escrow["tx-ok"].status, EscrowStatus::Settled);
    assert!(
        !tr.initiate_transfer("tx-ok".to_owned(), &pa, &pb, &pos_q(10, 1), &Q::zero(), &Q::zero())
            .expect("settled key replay must be idempotent no-op")
    );
    assert!(tr.settle_transfer("tx-ok").is_err(), "double-settle must fail");
    assert!(tr.refund_transfer("tx-ok").is_err(), "refund after settle must fail");

    // 5. Risk-reducing cancel at $0 free headroom admitted via `build_and_verify_funding_witness`:
    let zero_headroom = vec![PoolBalance {
        pool: pa.clone(),
        cash: q_from_u64(100),
        existing_encumbrance: q_from_u64(100),
    }];
    assert!(build_and_verify_funding_witness(
        &zero_headroom,
        &FundingSpec::CancelOrder {
            pool: pa.clone(),
            post_cancel_encumbrance: q_from_u64(60),
        },
    )
    .is_ok());
    // Exposure-increasing cancel at $0 headroom MUST fail!
    assert!(matches!(
        build_and_verify_funding_witness(
            &zero_headroom,
            &FundingSpec::CancelOrder {
                pool: pa.clone(),
                post_cancel_encumbrance: q_from_u64(110),
            },
        ),
        Err(ProposerError::Rejected(RejectReason::CancelIncreasesExposure))
    ));

    // 6. `propose_treasury_transfer` enforces `amount <= verified_equity_migration` & unencumbered cash:
    let pools_enc = vec![
        PoolBalance {
            pool: pa.clone(),
            cash: q_from_u64(100),
            existing_encumbrance: q_from_u64(90), // only $10 unencumbered
        },
        PoolBalance {
            pool: pb.clone(),
            cash: q_from_u64(10),
            existing_encumbrance: Q::zero(),
        },
    ];
    let mut shadows = BTreeMap::new();
    shadows.insert(pa.clone(), Q::zero());
    shadows.insert(pb.clone(), qu(1, 10));
    // Amount $5 > verified_equity_migration $2 -> Ok(None) (anti-Martingale gate!)
    assert!(propose_treasury_transfer(
        &pools_enc,
        &shadows,
        TreasuryTransferRequest {
            id: "x-over-mig".to_owned(),
            from_pool: pa.clone(),
            to_pool: pb.clone(),
            amount: pos_q(5, 1),
            transfer_fee: Q::zero(),
            transit_secs: Q::zero(),
            horizon_secs: pos_q(100, 1),
            verified_equity_migration: q_from_u64(2),
        },
    )
    .expect("check")
    .is_none());
    // Amount $15 > unencumbered $10 -> Err(PoolShortfall)!
    assert!(matches!(
        propose_treasury_transfer(
            &pools_enc,
            &shadows,
            TreasuryTransferRequest {
                id: "x-over-enc".to_owned(),
                from_pool: pa.clone(),
                to_pool: pb.clone(),
                amount: pos_q(15, 1),
                transfer_fee: Q::zero(),
                transit_secs: Q::zero(),
                horizon_secs: pos_q(100, 1),
                verified_equity_migration: q_from_u64(20),
            },
        ),
        Err(ProposerError::Refuted {
            kind: WitnessKind::PoolShortfall,
            loc: WitnessLoc::Pool { pool_id: 1 },
            violation,
        }) if violation == q_from_u64(5)
    ));

    // 7. `allocate_across_pools` preserves `per_pool_post_encumbrance_floor` into aggregate funding:
    let mut post_map = BTreeMap::new();
    post_map.insert(pa.clone(), q_from_u64(95));
    let mut lock_map = BTreeMap::new();
    lock_map.insert(pa.clone(), q_from_u64(10));
    let cands = vec![CandidateMove {
        id: "m1".to_owned(),
        tier: ProposalTier::Tier1CertifiedSurplus,
        net_gain: Q::one(),
        recovery_seconds: PosQ::one(),
        pool_lockup: lock_map.clone(),
        funding: FundingWitness {
            per_pool_additional_reserve: lock_map,
            per_pool_post_encumbrance_floor: post_map,
        },
    }];
    // Pool A has cash=100, existing=90, post_cancel_floor=95, additional=10 -> max(90,95)+10=105 > 100!
    assert!(matches!(
        allocate_across_pools(&pools_enc, &cands),
        Err(ProposerError::Refuted {
            kind: WitnessKind::PoolShortfall,
            loc: WitnessLoc::Pool { pool_id: 1 },
            violation,
        }) if violation == q_from_u64(5)
    ));

    // 8. `marshall_olkin_renewal_rate` deduplicates `active_indices`!
    let opps = vec![RenewalOpportunity {
        id: "o1".to_owned(),
        intensity_alpha: Q::one(),
        log_gain_g: qu(1, 10),
        occupation_tau: Q::one(),
    }];
    let shocks = vec![CommonShockSpec {
        rate_beta: Q::zero(),
        footprint: vec![0],
        joint_collision_gain: Q::zero(),
        joint_collision_tau: Q::zero(),
    }];
    let r_once = marshall_olkin_renewal_rate(&opps, &shocks, &[0]).expect("once");
    let r_dup = marshall_olkin_renewal_rate(&opps, &shocks, &[0, 0]).expect("dedup");
    assert!(r_once == r_dup);

    // 9. Simultaneous multi-clause void widening + causal leak propagation in `semantic`:
    let c0 = SemanticConstraint::VoidOrDiscretionAdmitted {
        indices: vec![0],
        void_payoff: qu(1, 2),
    };
    let c1 = SemanticConstraint::VoidOrDiscretionAdmitted {
        indices: vec![1],
        void_payoff: qu(1, 2),
    };
    let worlds_both = enumerate_admissible_worlds(2, &[&c0, &c1], 64).expect("void worlds");
    assert!(
        worlds_both
            .iter()
            .any(|w| w[0] == qu(1, 2) && w[1] == qu(1, 2)),
        "simultaneous void world [1/2, 1/2] MUST be included"
    );

    // Causal leak in `evaluate_semantic_scope` MUST return Err(ConditioningCausalLeak), NEVER None!
    let xv_books = vec![
        InstrumentBook::new(
            vec![BookLevel::new(qu(40, 100), Q::one(), Q::zero()).expect("a0")],
            vec![BookLevel::new(qu(38, 100), Q::one(), Q::zero()).expect("b0")],
        ),
        InstrumentBook::new(
            vec![BookLevel::new(qu(57, 100), Q::one(), Q::zero()).expect("a1")],
            vec![BookLevel::new(qu(55, 100), Q::one(), Q::zero()).expect("b1")],
        ),
    ];
    let xv_clauses = vec![SemanticClause {
        constraint: SemanticConstraint::Equivalent { left: 0, right: 1 },
        authority: ConstraintAuthority::Probabilistic(Box::new(
            ThreeWayReading::of(
                qu(995, 1000),
                qu(2, 1000),
                qu(3, 1000),
                qu(2, 10_000),
                "s1:xv".to_owned(),
            )
            .expect("3way"),
        )),
    }];
    assert!(matches!(
        evaluate_semantic_scope(
            &xv_books,
            &xv_clauses,
            qu(1, 2000),
            PosMag::from_u64(10_000).expect("nz"),
            q_from_u64(2),
            32,
            CertConditioningWitness {
                conditioning_event_worlds: vec![0, 1, 2, 3],
                conditioning_mass_floor: Q::one(),
                model_training_cut: 500,
                issued_cut: 400, // training > issued = causal leak!
                determination_cut: Opt::None,
            },
        ),
        Err(ProposerError::Rejected(RejectReason::ConditioningCausalLeak))
    ));

    // 10. `solve_topk_cvar_subbasket` accounts for `flat_ticket_fee` AND ragged clique guard works:
    let sub_books = vec![
        InstrumentBook::with_ticket_fee(
            Vec::new(),
            vec![BookLevel::new(qu(60, 100), Q::one(), Q::zero()).expect("b0")],
            qu(10, 100),
        )
        .expect("bk0"),
        InstrumentBook::with_ticket_fee(
            Vec::new(),
            vec![BookLevel::new(qu(55, 100), Q::one(), Q::zero()).expect("b1")],
            qu(10, 100),
        )
        .expect("bk1"),
    ];
    // Gross surplus = 0.60 + 0.55 - 1.00 = 0.15, minus 0.20 flat ticket fees = -0.05 -> dominated by 0!
    let topk = solve_topk_cvar_subbasket(&sub_books, &Q::one(), None).expect("topk");
    assert!(topk.certified_surplus.is_zero());

    let fg = FactorGraph::build(
        vec![2],
        vec![FactorClique {
            vars: vec![0],
            allowed_tuples: vec![vec![0], vec![1]],
        }],
    )
    .expect("fg");
    assert!(matches!(
        evaluate_separator_lower_bound(&fg, &[vec![Q::zero()]], &[]),
        Err(ProposerError::DimensionMismatch {
            expected: 2,
            actual: 1
        })
    ));

    // 11. `PiecewiseAffinePayoff::exact_infimum_verdict` preserves `Refuted(RightTailRay)`:
    let short_call = PiecewiseAffinePayoff::call(q_from_u64(100), Q::one())
        .expect("call")
        .scale(&q_from_i64(-1));
    assert!(matches!(
        short_call.exact_infimum_verdict(),
        Verdict::Refuted {
            kind: WitnessKind::RightTailRay,
            ..
        }
    ));

    // 11b. Full-line `PiecewiseAffinePayoff::from_full_line_pieces` (negative knots, CPI/spreads):
    let neg_cpi = PiecewiseAffinePayoff::from_full_line_pieces(
        vec![AffinePiece {
            start_knot: q_from_i64(-2),
            at_knot: q_from_i64(-3),
            right_limit: q_from_i64(-3),
            slope: Q::one(),
        }],
        Q::zero(),
        q_from_i64(-3),
    )
    .expect("full line");
    assert!(matches!(
        neg_cpi.exact_infimum_verdict(),
        Verdict::Established { checked } if checked == q_from_i64(-3)
    ));
    assert!(
        certify_dated_calendar_arb(&qu(40, 100), &qu(45, 100), &pos_q(95, 100), &PosQ::one())
            .expect("cal")
            .expect("positive npv")
            .certified_funded_npv
            == qu(10, 100)
    );
    let es = model_free_put_strip_es_bound(
        &q_from_u64(100),
        &PosQ::one(),
        &pos_q(1, 10),
        &[PutStripQuote {
            strike: q_from_u64(90),
            forward_put_price: Q::one(),
        }],
    )
    .expect("es");
    assert!(es.upper_bound == q_from_u64(20));

    // 12. Direct proposer delegates for clearing margin, pathwise solvency, partial-fill exposure,
    //     GROW e-process, VoI, post-grid scan, and Tier-2 credal:
    assert!(
        verify_clearing_margin(&CertClearingRule::DeclaredWorstScenario {
            positions: vec![q_from_i64(-12)],
            world_payoffs: vec![vec![Q::one()], vec![qu(7, 12)]],
        })
        .expect("clearing")
            == q_from_u64(12)
    );
    assert!(
        verify_partial_fill_exposure(
            &[vec![Q::zero(), Q::zero()], vec![Q::one(), Q::one()]],
            &[q_from_u64(100), q_from_u64(100)],
            &[q_from_u64(50), q_from_u64(50)],
            &[Q::zero(), Q::zero()],
            None,
        )
        .expect("pf")
            == q_from_i64(-100)
    );
    let p_null = DiscreteLaw::of(vec![qu(1, 2), qu(1, 2)]).expect("null");
    let p_alt = DiscreteLaw::of(vec![qu(3, 4), qu(1, 4)]).expect("alt");
    let (e_vals, _) = grow_floored_step(&p_null, &p_alt, &PosMag::from_u64(100).expect("nz"))
        .expect("grow");
    let (_lr_vals, _) = shrunk_lr_evalue(&p_null, &p_alt, &qu(1, 2)).expect("lr");
    let mut ticket_ledger = FundedTicketLedger::new(q_from_u64(10)).expect("tl");
    ticket_ledger.open_ticket(1, q_from_u64(4), Q::zero()).expect("open");
    let credited = ticket_ledger
        .settle_ticket_verified(1, &[p_null], &e_vals, &Q::zero(), 0)
        .expect("settle verified");
    assert!(credited == q_from_u64(6));
    assert!(propose_desk_work_voi(
        &pools_enc,
        DeskWorkVoiRequest {
            id: "dead-voi".to_owned(),
            cost_pool: pa,
            current_lower_bound: q_from_i64(-2),
            current_upper_bound: q_from_i64(-1),
            expected_voi_gain: qu(1, 10),
            liquidity_decay_cost: Q::zero(),
            max_cost: qu(1, 100),
            expected_latency_secs: PosQ::one(),
        },
    )
    .expect("dead voi ok(none)")
    .is_none());

    // Post-grid scan::propose verified directly through exact::certificate:
    let scan_books = vec![
        InstrumentBook::new(
            Vec::new(),
            vec![BookLevel::new(qu(60, 100), q_from_u64(5), qu(1, 100)).expect("b")],
        ),
        InstrumentBook::new(
            Vec::new(),
            vec![BookLevel::new(qu(55, 100), q_from_u64(5), qu(1, 100)).expect("b")],
        ),
    ];
    let plan = propose(
        &scan_books,
        Stated::AtMostOne,
        &[Q::one(), Q::one()],
        &[PosQ::one(), PosQ::one()],
        &q_from_u64(50),
    )
    .expect("scan")
    .expect("surplus plan");
    assert!(plan.floor == qu(65, 100));

    // Tier-2 credal with MANDATORY hard solvency cap + checked conditioning support:
    let law = DiscreteLaw::of(vec![qu(9, 10), qu(1, 10)]).expect("law");
    assert!(matches!(
        propose_credal_transport(CredalTransportRequest {
            anchors: vec![law],
            kl_budget_rho: Q::zero(),
            grid_scale: PosMag::from_u64(100).expect("nz"),
            payoff_vec: vec![Q::one(), q_from_i64(-5)],
            downside_vec: vec![Q::zero(), q_from_u64(5)],
            min_expected: Q::zero(),
            loss_budget: q_from_u64(2),
            hard_solvency_cap: q_from_u64(2), // world #1 loses 5 > hard cap 2!
            conditioning: CertConditioningWitness {
                conditioning_event_worlds: vec![0, 1],
                conditioning_mass_floor: Q::one(),
                model_training_cut: 1,
                issued_cut: 2,
                determination_cut: Opt::Some { value: 3 },
            },
        }),
        Err(ProposerError::Refuted {
            kind: WitnessKind::HardSolvencyWorld,
            loc: WitnessLoc::Index { index: 1 },
            violation,
        }) if violation == q_from_u64(3)
    ));
}

#[derive(Debug)]
enum JsonVal {
    Null,
    Bool,
    Int(u64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            bytes: src.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && matches!(self.bytes[self.pos], b' ' | b'\n' | b'\r' | b'\t') {
            self.pos += 1;
        }
    }

    fn peek(&mut self) -> u8 {
        self.skip_ws();
        self.bytes[self.pos]
    }

    fn expect_byte(&mut self, expected: u8) {
        let got = self.peek();
        assert_eq!(got, expected, "JSON syntax error at byte {}", self.pos);
        self.pos += 1;
    }

    fn parse_str(&mut self) -> String {
        self.expect_byte(b'"');
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            if b == b'"' {
                return out;
            }
            if b == b'\\' {
                let esc = self.bytes[self.pos];
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    other => panic!("unsupported JSON escape: {other}"),
                }
            } else {
                out.push(char::from(b));
            }
        }
        panic!("unterminated JSON string");
    }

    fn parse_val(&mut self) -> JsonVal {
        match self.peek() {
            b'"' => JsonVal::Str(self.parse_str()),
            b'[' => {
                self.pos += 1;
                let mut arr = Vec::new();
                if self.peek() == b']' {
                    self.pos += 1;
                    return JsonVal::Arr(arr);
                }
                loop {
                    arr.push(self.parse_val());
                    match self.peek() {
                        b',' => self.pos += 1,
                        b']' => {
                            self.pos += 1;
                            return JsonVal::Arr(arr);
                        }
                        other => panic!("unexpected byte {other} in JSON array"),
                    }
                }
            }
            b'{' => {
                self.pos += 1;
                let mut map = BTreeMap::new();
                if self.peek() == b'}' {
                    self.pos += 1;
                    return JsonVal::Obj(map);
                }
                loop {
                    let k = self.parse_str();
                    self.expect_byte(b':');
                    let v = self.parse_val();
                    map.insert(k, v);
                    match self.peek() {
                        b',' => self.pos += 1,
                        b'}' => {
                            self.pos += 1;
                            return JsonVal::Obj(map);
                        }
                        other => panic!("unexpected byte {other} in JSON object"),
                    }
                }
            }
            b't' => {
                assert_eq!(&self.bytes[self.pos..self.pos + 4], b"true");
                self.pos += 4;
                JsonVal::Bool
            }
            b'f' => {
                assert_eq!(&self.bytes[self.pos..self.pos + 5], b"false");
                self.pos += 5;
                JsonVal::Bool
            }
            b'n' => {
                assert_eq!(&self.bytes[self.pos..self.pos + 4], b"null");
                self.pos += 4;
                JsonVal::Null
            }
            b'0'..=b'9' => {
                let start = self.pos;
                while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                    self.pos += 1;
                }
                let s = std::str::from_utf8(&self.bytes[start..self.pos]).expect("ascii digits");
                JsonVal::Int(s.parse().expect("u64"))
            }
            other => panic!("unexpected JSON byte {other} at {}", self.pos),
        }
    }
}

struct RecordedKalshiBasket {
    event: String,
    listings: Vec<String>,
    upside: Q,
    unit_cost: Q,
    touch_depth: Q,
}

fn parse_recorded_kalshi_cohort(raw: &str) -> Vec<RecordedKalshiBasket> {
    let mut parser = JsonParser::new(raw);
    let JsonVal::Obj(root) = parser.parse_val() else {
        panic!("root JSON must be object");
    };
    let Some(JsonVal::Arr(rows)) = root.get("rows") else {
        panic!("missing rows array");
    };
    let mut out = Vec::with_capacity(rows.len());
    for row in rows {
        let JsonVal::Obj(map) = row else {
            panic!("row must be JSON object");
        };
        let Some(JsonVal::Str(event)) = map.get("event") else {
            panic!("missing event string");
        };
        let Some(JsonVal::Arr(listings)) = map.get("listings") else {
            panic!("missing listings array");
        };
        let Some(JsonVal::Int(native_asks_u64)) = map.get("native_asks") else {
            panic!("missing native_asks int");
        };
        let native_asks = usize::try_from(*native_asks_u64).expect("usize");
        assert_eq!(listings.len(), native_asks);
        let Some(JsonVal::Str(cost_s)) = map.get("unit_cost_before_fee_rounding") else {
            panic!("missing unit_cost_before_fee_rounding");
        };
        let Some(JsonVal::Str(depth_s)) = map.get("touch_depth_contracts") else {
            panic!("missing touch_depth_contracts");
        };
        out.push(RecordedKalshiBasket {
            event: event.clone(),
            listings: listings.iter().map(|id| text(id).to_owned()).collect(),
            upside: parse_ratio_str(text(
                &map["buy_unit_payout_surplus_before_fee_rounding_usd"],
            )),
            unit_cost: parse_ratio_str(cost_s),
            touch_depth: parse_ratio_str(depth_s),
        });
    }
    out
}

#[test]
fn c1_recorded_148_aggregate_baskets_under_conditional_at_most_one_stress() {
    // This is an at-most-one stress, not a legal reading of the 148 events.
    let raw = String::from_utf8(evidence::read(
        "20261205T2338Z-kalshi-buy-cohort/native_books.json",
    ))
    .expect("the recorded Kalshi cohort is UTF-8");
    let rows = parse_recorded_kalshi_cohort(&raw);
    assert_eq!(rows.len(), 148);

    // The pin contains complete basket *aggregates*, not the 986 native
    // ladders or evidence of exhaustiveness. Evaluate precisely two cases:
    // guaranteed unit payment, and at most one winner (including none).
    // Column zero is the all-No assignment, not a synthetic leg price.
    use proposer::replication::support::Support;
    let mut positive = 0;
    let mut conditional = Q::zero();
    let mut costs = Vec::new();
    let mut sizes = Vec::new();
    let mut cliques = Vec::new();
    let mut all = std::collections::BTreeSet::new();
    for (i, row) in rows.iter().enumerate() {
        let n = row.listings.len();
        assert!(
            n >= 2 && row.unit_cost.is_positive() && row.touch_depth.is_positive(),
            "{}",
            row.event
        );
        for listing in &row.listings {
            assert!(all.insert(listing));
        }
        let profit = Q::one().sub(&row.unit_cost).mul(&row.touch_depth);
        assert!(profit.max(&Q::zero()) == row.upside);
        if profit.is_positive() {
            positive += 1;
        }
        conditional = conditional.add(&row.upside);
        let mut pnl = vec![profit; n + 1];
        pnl[0] = row.unit_cost.mul(&row.touch_depth).neg();
        costs.push(pnl);
        sizes.push(n + 1);
        cliques.push(FactorClique {
            vars: vec![i],
            allowed_tuples: (0..=n).map(|k| vec![k]).collect(),
        });
        // Conditional any-unit proof with the aggregate treated as ONE
        // indivisible basket, never prices for unobserved leg fills.
        let books = [InstrumentBook::new(
            vec![
                BookLevel::new(row.unit_cost.clone(), row.touch_depth.clone(), Q::zero()).unwrap(),
            ],
            Vec::new(),
        )];
        let worlds = stated_worlds(Stated::AtMostOne, &[Q::one()]);
        let bracket = solve_tier1_bracket(&books, &worlds, &[], None).unwrap();
        verify_tier1_bracket(&books, &worlds, &[], None, &bracket).unwrap();
        assert!(bracket.is_provably_dead() && bracket.gap().is_zero());
    }
    assert_eq!((all.len(), positive), (986, 146));
    assert!(conditional == qu(749_232_408_969, 25_000_000));
    let graph = FactorGraph::build(sizes, cliques).unwrap();
    let witness = Support::compile(&graph, &[], &vec![0; rows.len()]).unwrap();
    let joint = witness.price(&costs).unwrap();
    assert!(joint.gap.is_zero() && joint.primal_objective.is_negative());
}

fn decimal(s: &str) -> Q {
    read_decimal(s.as_bytes(), Exponents::None).expect("recorded decimal")
}
fn text(x: &JsonVal) -> &str {
    let JsonVal::Str(v) = x else { panic!("text") };
    v
}
fn amount(x: &JsonVal) -> Q {
    let JsonVal::Str(v) = x else {
        panic!("expected decimal string")
    };
    decimal(v)
}
fn object(x: &JsonVal) -> &BTreeMap<String, JsonVal> {
    let JsonVal::Obj(o) = x else {
        panic!("expected object")
    };
    o
}
fn array(x: &JsonVal) -> &[JsonVal] {
    let JsonVal::Arr(v) = x else {
        panic!("expected array")
    };
    v
}

#[path = "outer/sensitivity.rs"]
mod sensitivity;
#[path = "outer/identification.rs"]
mod identification;
#[path="outer/recorded.rs"]
mod recorded;

fn kalshi_book() -> InstrumentBook {
    let raw = fs::read_to_string(
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../rows/evidence/fixtures/kalshi/orderbook_snapshot_populated.json"),
    )
    .unwrap();
    let root = JsonParser::new(&raw).parse_val();
    let JsonVal::Str(mode) = &object(&root)["coordinate_basis"] else {
        panic!("price mode")
    };
    assert_eq!(mode,"Live populated L2 orderbook snapshot with use_yes_price=true (NO levels priced on YES scale)");
    let msg = object(&object(&object(&root)["payload"])["msg"]);
    let side = |key: &str| {
        array(&msg[key])
            .iter()
            .map(|v| {
                let [p, q] = array(v) else {
                    panic!("price/size pair")
                };
                BookLevel::new(amount(p), amount(q), Q::zero()).unwrap()
            })
            .collect()
    };
    let mut book = InstrumentBook::new(side("no_dollars_fp"), side("yes_dollars_fp"));
    book.asks
        .sort_by(|a, b| proposer::qmath::q_cmp(&a.price, &b.price));
    book.bids
        .sort_by(|a, b| proposer::qmath::q_cmp(&b.price, &a.price));
    book
}

fn pmus_book() -> InstrumentBook {
    let raw = fs::read_to_string(
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../rows/evidence/fixtures/polymarket-us/book_open_no_settlement.json"),
    )
    .unwrap();
    let root = JsonParser::new(&raw).parse_val();
    let msg = object(&object(&object(&root)["payload"])["marketData"]);
    let side = |key: &str| {
        array(&msg[key])
            .iter()
            .map(|v| {
                let row = object(v);
                let px = object(&row["px"]);
                let JsonVal::Str(currency) = &px["currency"] else {
                    panic!("currency")
                };
                assert_eq!(currency, "USD");
                BookLevel::new(amount(&px["value"]), amount(&row["qty"]), Q::zero()).unwrap()
            })
            .collect()
    };
    InstrumentBook::new(side("offers"), side("bids"))
}

#[test]
fn yes_mode_must_not_be_complemented_again() {
    let k = kalshi_book();
    let false_ask = Q::one().sub(&k.asks.last().unwrap().price);
    assert!(false_ask == qu(1, 1000));
    assert!(k.bids[0].price.sub(&false_ask).is_positive());
    assert!(k.asks[0].price.sub(&k.bids[0].price) == qu(1, 100));
}

// A controlled depth sweep: one order, one fill per displayed level, gross
// before any rebate paid in arrears. These are not observed executions. The
// independent reference amounts use directed decimal rounding per the
// schedules in rows/sources, not a rounded single-unit fee times quantity.
fn sweep(book: &InstrumentBook, buy: bool, law: FeeSchedule, qty: &str, expected: &str) {
    use exact::fees::{
        eval_accumulator_order_fees, eval_cumulative_cap_order_fees, raw_quadratic_fee, FillTerm,
    };
    let levels = if buy { &book.asks } else { &book.bids };
    let mut fills = Vec::new();
    let mut terms = Vec::new();
    let mut total = Q::zero();
    for (i, l) in levels.iter().enumerate() {
        assert!(
            l.qty.is_positive() && l.price.is_positive() && Q::one().sub(&l.price).is_positive()
        );
        if i > 0 {
            assert_eq!(l.price.sub(&levels[i - 1].price).is_positive(), buy);
        }
        total = total.add(&l.qty);
        terms.push(FillTerm {
            qty: l.qty.clone(),
            yes_price: l.price.clone(),
            outlay_price: if buy {
                l.price.clone()
            } else {
                Q::one().sub(&l.price)
            },
        });
        fills.push(CanonicalLegFill {
            instrument: 0,
            is_buy: buy,
            level_index: i,
            qty: l.qty.clone(),
        });
    }
    assert!(total == decimal(qty));
    let (fees, rate, slack) = match &law {
        FeeSchedule::QuadraticAccumulator {
            rate,
            trade_quantum,
            balance_precision,
        } => (
            eval_accumulator_order_fees(
                rate,
                Rounding::Up,
                trade_quantum,
                balance_precision,
                &terms,
                &Q::one(),
            ),
            rate,
            trade_quantum
                .to_q()
                .mul(&Q::from_u64(u64::try_from(terms.len()).unwrap()))
                .add(&balance_precision.to_q()),
        ),
        FeeSchedule::QuadraticCumulative {
            rate,
            rounding,
            quantum,
            rebate_rate,
        } => {
            assert!(rebate_rate.is_zero());
            (
                eval_cumulative_cap_order_fees(rate, *rounding, quantum, false, &terms, &Q::one()),
                rate,
                qu(1, 200),
            )
        }
        FeeSchedule::Zero
        | FeeSchedule::PerContract { .. }
        | FeeSchedule::Notional { .. }
        | FeeSchedule::Quadratic { .. }
        | FeeSchedule::FlatTicket { .. }
        | FeeSchedule::MinTicketPerContract { .. }
        | FeeSchedule::MinTicketNotional { .. }
        | FeeSchedule::TieredNotional { .. }
        | FeeSchedule::CarryFinancing { .. }
        | FeeSchedule::Composite { .. } => panic!("unrelated fee schedule"),
    };
    let Opt::Some { value: fees } = fees else {
        panic!("fee fold")
    };
    assert_eq!(fees.len(), levels.len());
    assert!(proposer::qmath::q_sum(&fees) == decimal(expected));
    // Independently check the declared conservative envelope on a nonempty
    // plan. The kernel bounds are not the keeper's actual rounded charges.
    let mut bounded = book.clone();
    let side = if buy {
        &mut bounded.asks
    } else {
        &mut bounded.bids
    };
    for level in side {
        let Opt::Some { value: fee } = raw_quadratic_fee(rate, &Q::one(), &level.price, &Q::one())
        else {
            panic!("raw fee")
        };
        level.max_fee_per_ct = fee;
    }
    bounded.flat_ticket_fee = slack;
    let verify = |b: &InstrumentBook| {
        verify_fills_fee_schedules(
            std::slice::from_ref(b),
            &fills,
            &[Q::one()],
            &[vec![law.clone()]],
        )
    };
    verify(&bounded).unwrap();
    bounded.flat_ticket_fee = Q::zero();
    assert!(matches!(
        verify(&bounded),
        Err(ProposerError::Refuted {
            kind: WitnessKind::FeeUnderstated,
            ..
        })
    ));
}

#[test]
fn c1_real_recorded_multi_level_l2_books_with_real_quadratic_fees() {
    let k = kalshi_book();
    let p = pmus_book();
    assert_eq!(
        (k.asks.len(), k.bids.len(), p.asks.len(), p.bids.len()),
        (157, 122, 14, 31)
    );
    assert!(k.asks[0].price == qu(33, 100) && k.bids[0].price == qu(32, 100));
    assert!(p.asks[0].price == qu(77, 100) && p.bids[0].price == qu(76, 100));
    // Conditional scope: Kalshi direct membership, quadratic taker M=1;
    // PMUS API straight taker, no empirical per-price modification.
    let direct = FeeSchedule::QuadraticAccumulator {
        rate: qu(7, 100),
        trade_quantum: pos_q(1, 1_000_000),
        balance_precision: pos_q(1, 10_000),
    };
    let api = FeeSchedule::QuadraticCumulative {
        rate: qu(695, 10_000),
        rounding: Rounding::HalfEven,
        quantum: pos_q(1, 100),
        rebate_rate: Q::zero(),
    };
    sweep(&k, true, direct.clone(), "8147373.48", "10916.353380");
    sweep(&k, false, direct, "8154160.52", "7781.569210");
    sweep(&p, true, api.clone(), "22758.31", "138.61");
    sweep(&p, false, api, "47719.90", "530.33");
    // Independent binary claims. Even relaxing the nonnegative fees to
    // zero on every level leaves no static surplus. Not simultaneous tape.
    let books = [k, p];
    let worlds = vec![
        vec![Q::zero(), Q::zero()],
        vec![Q::one(), Q::zero()],
        vec![Q::zero(), Q::one()],
        vec![Q::one(), Q::one()],
    ];
    let budget = Budget::new(q_from_u64(500), vec![Q::one(), Q::one()]);
    let bracket = solve_tier1_bracket(&books, &worlds, &[], Some(&budget)).unwrap();
    verify_tier1_bracket(&books, &worlds, &[], Some(&budget), &bracket).unwrap();
    assert!(bracket.is_provably_dead() && bracket.gap().is_zero());
}
