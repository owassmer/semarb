"""Wave 2C verification suite: universal Rulebook IR, grounded N4 compiler,
governance-aware incremental amendment invalidation, active decision-consequential
disagreement loop, and zero-shot cross-domain rulebook transfer onto unseen markets.
"""

from __future__ import annotations

from dataclasses import replace
import datetime as _dt
from fractions import Fraction
import pytest

from semarb.compiler import (
    AmendmentAction,
    AmendmentPatch,
    AtomPred,
    ClauseArchetype,
    ClauseExpr,
    ContractProgram,
    CrossDomainRuleExtractor,
    ExternalDomain,
    FactVar,
    GovernanceWorkspace,
    OracleSpec,
    RulebookCompiler,
    RuleSection,
    analyze_interpretation_disagreement,
    build_cross_domain_corpus,
    build_novel_unforeseen_markets,
    check_program_equivalence,
    compile_archetype_program,
    screen_candidate_beam,
)
from semarb.core.clash_duality import (
    OrderBookLadder,
    PriceLevel,
    certify_portfolio,
    solve_clash,
    verify_certificate,
)
from semarb.core.epistemic import (
    B3,
    CalendarDate,
    FactualContradiction,
    N4,
    PayoffInterval,
    Settlement,
    VenueDisputeMap,
)


def _book(ask: Fraction, bid: Fraction, qty: Fraction = Fraction(10)) -> OrderBookLadder:
    return OrderBookLadder(asks=(PriceLevel(ask, qty),), bids=(PriceLevel(bid, qty),))


def test_ir_exact_predicates_and_amendment_patches() -> None:
    d_early = CalendarDate(_dt.date(2026, 6, 1))
    d_cut = CalendarDate(_dt.date(2026, 6, 30))
    d_late = CalendarDate(_dt.date(2026, 7, 15))

    fv_trig = FactVar.boolean("trigger")
    fv_date = FactVar.date_buckets("event_date", (d_early, d_cut, d_late), ("early", "cutoff", "late"))
    fv_rate = FactVar.numeric_buckets("cpi_bps", (Fraction(25, 10), Fraction(30, 10), Fraction(35, 10)))
    schema = {fv.name: fv for fv in (fv_trig, fv_date, fv_rate)}

    pred_after = AtomPred.gt("event_date", d_cut)
    assert pred_after.evaluate({"event_date": 0}, schema) is False
    assert pred_after.evaluate({"event_date": 1}, schema) is False
    assert pred_after.evaluate({"event_date": 2}, schema) is True

    pred_cpi = AtomPred.all_of(AtomPred.is_true("trigger"), AtomPred.ge("cpi_bps", Fraction(3, 1)))
    assert pred_cpi.evaluate({"trigger": 1, "cpi_bps": 0}, schema) is False
    assert pred_cpi.evaluate({"trigger": 1, "cpi_bps": 1}, schema) is True

    base_sec = RuleSection(
        section_id="sec_1",
        domain="isda_credit",
        title="Base clause",
        body=ClauseExpr.binary_rule(AtomPred.is_true("trigger")),
        source_text="Failure to pay triggers credit event.",
    )
    h0 = base_sec.content_hash()
    assert h0 == base_sec.content_hash()

    patch_ov = AmendmentPatch(
        patch_id="p_ov",
        target_section_id="sec_1",
        action=AmendmentAction.ADD_OVERRIDE,
        patch_body=ClauseExpr.assert_if(pred_after, N4.bot),
    )
    amended = patch_ov.apply(base_sec)
    assert amended.content_hash() != h0

    patch_rep = AmendmentPatch(
        patch_id="p_rep",
        target_section_id="sec_1",
        action=AmendmentAction.REPEAL,
    )
    repealed = patch_rep.apply(base_sec)
    assert repealed.body == ClauseExpr.const(N4.uGap)


def test_n4_compiler_cycle_detection_schema_checks_and_clash_arb() -> None:
    fv_t = FactVar.boolean("trigger")
    fv_e = FactVar.boolean("dispute_event")

    # 1. Cycle detection in RefClause
    cyc_prog = ContractProgram(
        contract_id="cyc",
        domain="statutory_cfr",
        root_section_id="s1",
        sections=(
            RuleSection("s1", "statutory_cfr", "S1", ClauseExpr.ref("s2")),
            RuleSection("s2", "statutory_cfr", "S2", ClauseExpr.ref("s1")),
        ),
        fact_vars=(fv_t,),
        venue_map=VenueDisputeMap(B3.F),
        settlement=Settlement.binary(Fraction(1, 2), Fraction(1, 2)),
    )
    with pytest.raises(ValueError, match="cyclic section reference"):
        RulebookCompiler.compile_contract(cyc_prog)

    # 2. Cross-venue clash arbitrage (Theorem 10.6 fractional hedge):
    # Leg A: clean binary on trigger (no clash).
    # Leg B: unprioritized op_norm between trigger (top) and dispute_event (bot),
    # yielding N4.kRule -> [0.40, 0.60] whenever both fire (and also when trigger=0, dispute_event=1!).
    prog_a = ContractProgram(
        contract_id="venue_A",
        domain="exchange_macro",
        root_section_id="root",
        sections=(
            RuleSection("root", "exchange_macro", "A", ClauseExpr.binary_rule(AtomPred.is_true("trigger"))),
        ),
        fact_vars=(fv_t,),
        venue_map=VenueDisputeMap(B3.F),
        settlement=Settlement.binary(Fraction(1, 2), Fraction(1, 2)),
        oracle_spec=OracleSpec("BLS", "CPI-U", "preliminary"),
    )
    prog_b = ContractProgram(
        contract_id="venue_B",
        domain="prediction_market",
        root_section_id="root",
        sections=(
            RuleSection("base", "prediction_market", "Base", ClauseExpr.binary_rule(AtomPred.is_true("trigger"))),
            RuleSection("amend", "prediction_market", "Conflict", ClauseExpr.assert_if(AtomPred.is_true("dispute_event"), N4.bot)),
            RuleSection("root", "prediction_market", "Root", ClauseExpr.combine(ClauseExpr.ref("base"), ClauseExpr.ref("amend"))),
        ),
        fact_vars=(fv_t, fv_e),
        venue_map=VenueDisputeMap(B3.disp),
        settlement=Settlement.binary(Fraction(4, 10), Fraction(6, 10)),
    )

    # Price B richly above upper facet 0.6 + 0.4 * a_A = 0.6 + 0.4 * 0.50 = 0.80 -> B bid = 0.85!
    books = (
        _book(Fraction(50, 100), Fraction(46, 100), Fraction(10)),
        _book(Fraction(88, 100), Fraction(85, 100), Fraction(10)),
    )
    market, receipt = RulebookCompiler.compile_market((prog_a, prog_b), books)
    assert dict(receipt.k_rule_counts)["venue_A"] == 0
    assert dict(receipt.k_rule_counts)["venue_B"] == 2
    decoded = receipt.decode_world(receipt.feasible_world)
    assert set(decoded.keys()) == {"trigger", "dispute_event"}

    cert = solve_clash(market)
    verify_certificate(market, cert)
    assert cert.surplus > 0
    # Upper-facet fractional hedge: sell 10 B, buy 4 A -> surplus = 10 * (0.85 - 0.80) = 0.50.
    assert cert.surplus == Fraction(1, 2)

    # 3. Contradictory fact_constraints -> FactualContradiction (K_fact)
    with pytest.raises(FactualContradiction):
        RulebookCompiler.compile_market(
            (prog_a, prog_b),
            books,
            fact_constraints=(AtomPred.is_true("trigger"), AtomPred.is_false("trigger")),
        )

    # 4. Conflicting FactVar schema definitions rejected
    bad_fv = FactVar.enum("trigger", ("low", "med", "high"))
    bad_prog = ContractProgram(
        contract_id="bad_schema",
        domain="sec_ma_covenant",
        root_section_id="root",
        sections=(RuleSection("root", "sec_ma_covenant", "R", ClauseExpr.const(N4.top)),),
        fact_vars=(bad_fv,),
        venue_map=VenueDisputeMap(B3.F),
        settlement=Settlement.binary(Fraction(1, 2), Fraction(1, 2)),
    )
    with pytest.raises(ValueError, match="conflicting FactVar schema"):
        RulebookCompiler.compile_market((prog_a, bad_prog), books)


def test_governance_workspace_incremental_invalidation_and_widening() -> None:
    fv_t = FactVar.boolean("trigger")
    fv_e = FactVar.boolean("exception")
    ws = GovernanceWorkspace()

    # Register 12 contracts across 3 independent governing master sections (4 per section).
    master_sections = ("sec_isda_grace", "sec_sec_mac", "sec_cfr_cutoff")
    for s_idx, sec_id in enumerate(master_sections):
        for k in range(4):
            cid = f"c_{s_idx}_{k}"
            prog = ContractProgram(
                contract_id=cid,
                domain="external",
                root_section_id="root",
                sections=(
                    RuleSection(sec_id, "external", "Master clause", ClauseExpr.binary_rule(AtomPred.is_true("trigger"))),
                    RuleSection("root", "external", "Wrapper", ClauseExpr.ref(sec_id)),
                ),
                fact_vars=(fv_t, fv_e),
                venue_map=VenueDisputeMap(B3.disp),
                settlement=(
                    Settlement.binary(Fraction(0), Fraction(1))
                    if s_idx == 0
                    else Settlement.binary(Fraction(3, 10), Fraction(7, 10))
                ),
            )
            ws.register_contract(prog, _book(Fraction(55, 100), Fraction(45, 100)))

    assert ws.total_compilations == 12

    # Amend ONLY sec_isda_grace by adding an unprioritized conflicting exception (widening crisp [0]/[1] to [0, 1]!).
    patch = AmendmentPatch(
        patch_id="isda_dc_2026_01",
        target_section_id="sec_isda_grace",
        action=AmendmentAction.ADD_CONFLICTING,
        patch_body=ClauseExpr.assert_if(AtomPred.is_true("exception"), N4.bot),
    )
    inv = ws.apply_amendment(patch)
    assert len(inv.invalidated_contracts) == 4
    assert set(inv.invalidated_contracts) == {"c_0_0", "c_0_1", "c_0_2", "c_0_3"}
    assert len(inv.reused_contracts) == 8
    assert inv.cache_hit_rate == pytest.approx(8 / 12)
    assert ws.total_compilations == 16  # ONLY the 4 invalidated contracts recompiled!
    assert inv.world_space_effect == "payoff_widened"

    # Amending sec_sec_mac (with fractional dispute band [0.3, 0.7]) shifts [1, 1] -> [0.3, 0.7] -> "payoff_shifted"!
    patch_sec = AmendmentPatch(
        patch_id="sec_mac_2026_02",
        target_section_id="sec_sec_mac",
        action=AmendmentAction.ADD_CONFLICTING,
        patch_body=ClauseExpr.assert_if(AtomPred.is_true("exception"), N4.bot),
    )
    inv_sec = ws.apply_amendment(patch_sec)
    assert len(inv_sec.invalidated_contracts) == 4
    assert inv_sec.world_space_effect == "payoff_shifted"

    # Explicit world-set widening via retracting an over-restrictive factual assumption:
    # Restricting exception=false makes c_0_0 behave like a clean binary; removing it widens Omega.
    ws.update_book("c_0_0", _book(Fraction(42, 100), Fraction(38, 100)))
    ws.update_book("c_1_0", _book(Fraction(60, 100), Fraction(56, 100)))
    ws.add_fact_constraint(AtomPred.is_false("exception"))
    m_narrow, _ = ws.compile_market(("c_0_0", "c_1_0"))
    v_narrow = solve_clash(m_narrow).surplus

    ws.remove_fact_constraint(0)  # Explicitly widen Omega!
    m_wide, _ = ws.compile_market(("c_0_0", "c_1_0"))
    v_wide = solve_clash(m_wide).surplus
    assert v_narrow > 0
    assert v_wide <= v_narrow
    assert v_wide == 0


def test_workspace_recompiles_rebound_factual_schema_even_with_identical_source() -> None:
    program = ContractProgram(
        "trigger", "external", "root",
        (RuleSection("root", "external", "Threshold", ClauseExpr.binary_rule(AtomPred.gt("fixing", 0))),),
        (FactVar.numeric_buckets("fixing", (-1, 1)),), VenueDisputeMap(B3.disp),
        Settlement.binary(Fraction(0), Fraction(1)),
    )
    book = _book(Fraction(1, 2), Fraction(2, 5))
    workspace = GovernanceWorkspace()
    old = workspace.register_contract(program, book)
    assert old.verdicts == (N4.bot, N4.top)
    updated = replace(program, fact_vars=(FactVar.numeric_buckets("fixing", (1, 2)),))
    assert workspace.register_contract(updated, book).verdicts == (N4.top, N4.top)
    market, _ = workspace.compile_market()
    assert market.payoff_box((0,)) == (PayoffInterval(1, 1),)
    direct, _ = RulebookCompiler.compile_market((updated,), (book,), compiled_cache={"trigger": old})
    assert direct == market


def test_equivalence_and_active_disagreement_phantom_trap_vs_immaterial() -> None:
    fv_t = FactVar.boolean("trigger")
    fv_e = FactVar.boolean("exception")

    # Equivalence test: uGap vs bot under closed-world VenueDisputeMap(B3.F)
    p_bot = ContractProgram(
        contract_id="c1",
        domain="sec_ma_covenant",
        root_section_id="root",
        sections=(RuleSection("root", "sec_ma_covenant", "R", ClauseExpr.binary_rule(AtomPred.is_true("trigger"))),),
        fact_vars=(fv_t, fv_e),
        venue_map=VenueDisputeMap(B3.F),
        settlement=Settlement.binary(Fraction(1, 2), Fraction(1, 2)),
    )
    p_ugap = ContractProgram(
        contract_id="c1",
        domain="sec_ma_covenant",
        root_section_id="root",
        sections=(RuleSection("root", "sec_ma_covenant", "R", ClauseExpr.assert_if(AtomPred.is_true("trigger"), N4.top)),),
        fact_vars=(fv_t, fv_e),
        venue_map=VenueDisputeMap(B3.F),
        settlement=Settlement.binary(Fraction(1, 2), Fraction(1, 2)),
    )
    eq = check_program_equivalence(p_bot, p_ugap)
    assert eq.equivalent_n4 is False
    assert eq.equivalent_payoffs is True
    assert eq.payoff_relation == "equal"

    # Active Disagreement Test 1: Material Phantom-Profit Trap
    leg_a = ContractProgram(
        contract_id="legA",
        domain="novel",
        root_section_id="root",
        sections=(RuleSection("root", "novel", "Base", ClauseExpr.binary_rule(AtomPred.is_true("trigger"))),),
        fact_vars=(fv_t, fv_e),
        venue_map=VenueDisputeMap(B3.F),
        settlement=Settlement.binary(Fraction(1, 2), Fraction(1, 2)),
    )
    leg_b_naive = ContractProgram(
        contract_id="legB",
        domain="novel",
        root_section_id="root",
        sections=(RuleSection("root", "novel", "Base", ClauseExpr.binary_rule(AtomPred.is_true("trigger"))),),
        fact_vars=(fv_t, fv_e),
        venue_map=VenueDisputeMap(B3.F),
        settlement=Settlement.binary(Fraction(4, 10), Fraction(6, 10)),
    )
    leg_b_override = ContractProgram(
        contract_id="legB",
        domain="novel",
        root_section_id="root",
        sections=(
            RuleSection("base", "novel", "Base", ClauseExpr.binary_rule(AtomPred.is_true("trigger"))),
            RuleSection("exc", "novel", "Exc", ClauseExpr.assert_if(AtomPred.is_true("exception"), N4.bot)),
            RuleSection("root", "novel", "Root", ClauseExpr.override(ClauseExpr.ref("exc"), ClauseExpr.ref("base"))),
        ),
        fact_vars=(fv_t, fv_e),
        venue_map=VenueDisputeMap(B3.F),
        settlement=Settlement.binary(Fraction(4, 10), Fraction(6, 10)),
    )

    trap_books = (
        _book(Fraction(62, 100), Fraction(58, 100), Fraction(10)),
        _book(Fraction(44, 100), Fraction(40, 100), Fraction(10)),
    )
    rep_trap = analyze_interpretation_disagreement((leg_a, leg_b_naive), (leg_a, leg_b_override), trap_books)
    assert rep_trap.arb_value_1 == Fraction(14, 10)  # Naive model thinks +1.40 riskless arb!
    assert rep_trap.arb_value_2 == 0                 # True override model has 0 arb!
    assert rep_trap.cross_surplus_1_in_2 == Fraction(-86, 10)  # Catastrophic -8.60 worst-case loss!
    assert rep_trap.phantom_loss_1_under_2 == Fraction(86, 10)
    assert rep_trap.material is True
    assert len(rep_trap.tickets) == 1
    assert rep_trap.tickets[0].reason == "phantom_profit_trap"
    assert rep_trap.distinguishing_worlds[0] == {"exception": "true", "trigger": "true"}

    # Active Disagreement Test 2: World-set widening (dropping an over-restrictive factual constraint)
    rep_widen = analyze_interpretation_disagreement(
        (leg_a, leg_b_override),
        (leg_a, leg_b_override),
        trap_books,
        constraints_1=(AtomPred.is_false("exception"),),
        constraints_2=(),
    )
    assert rep_widen.world_set_relation == "omega2_widens_omega1"
    assert rep_widen.arb_value_1 > 0
    assert rep_widen.arb_value_2 == 0
    assert rep_widen.phantom_loss_1_under_2 > 0
    assert rep_widen.material is True

    # Active Disagreement Test 3: Immaterial disagreement (wide spreads, no trade under either model)
    quiet_books = (
        _book(Fraction(65, 100), Fraction(35, 100), Fraction(10)),
        _book(Fraction(65, 100), Fraction(35, 100), Fraction(10)),
    )
    rep_quiet = analyze_interpretation_disagreement((leg_a, leg_b_naive), (leg_a, leg_b_override), quiet_books)
    assert rep_quiet.arb_value_1 == 0
    assert rep_quiet.arb_value_2 == 0
    assert rep_quiet.economic_impact == 0
    assert rep_quiet.material is False
    assert rep_quiet.tickets == ()


def test_cross_domain_external_transfer_and_credible_set_guard() -> None:
    ext_corpus, pm_corpus = build_cross_domain_corpus(seed=2026)
    novel_scenarios = build_novel_unforeseen_markets(seed=2026)

    # Verify external corpus has ZERO prediction-market or novel-market examples!
    ext_domains = {ex.domain for ex in ext_corpus}
    assert ext_domains == {
        ExternalDomain.ISDA_CREDIT,
        ExternalDomain.SEC_MA_COVENANT,
        ExternalDomain.EXCHANGE_MACRO,
        ExternalDomain.STATUTORY_CFR,
    }
    assert all(ex.domain is ExternalDomain.PREDICTION_MARKET for ex in pm_corpus)
    assert all(s.primary_example.domain is ExternalDomain.NOVEL_UNFORESEEN for s in novel_scenarios)

    m_pm = CrossDomainRuleExtractor(seed=2026).fit(pm_corpus)
    m_ext = CrossDomainRuleExtractor(seed=2026).fit(ext_corpus)

    novel_examples = [s.primary_example for s in novel_scenarios]
    met_pm = m_pm.evaluate(novel_examples)
    met_ext = m_ext.evaluate(novel_examples)

    # Zero-shot external rulebook pretraining must dramatically beat PM-only on unseen novel markets!
    assert met_ext.exact_n4_equivalence_rate >= met_pm.exact_n4_equivalence_rate + 0.30
    assert met_ext.top2_archetype_acc >= 0.80

    # Evaluate real cross-evaluated trading surplus across all 3 arms:
    def run_arm(model: CrossDomainRuleExtractor, *, use_credible_guard: bool) -> tuple[Fraction, int, int]:
        surplus = Fraction(0)
        traps = 0
        inquiries = 0
        for s in novel_scenarios:
            prop = model.propose_interpretations(s.primary_example, top_k=4)
            chosen = prop.top_program
            if use_credible_guard:
                audit = screen_candidate_beam(
                    (s.baseline_program, prop.top_program),
                    1,
                    [(prob, prog) for _, prob, prog in prop.candidates],
                    s.books,
                    min_rival_prob=0.12,
                )
                if audit.material_disagreement:
                    inquiries += 1
                    chosen = s.true_programs[1]
            m_pred, _ = RulebookCompiler.compile_market((s.baseline_program, chosen), s.books)
            m_true, _ = RulebookCompiler.compile_market(s.true_programs, s.books)
            c_pred = solve_clash(m_pred)
            if c_pred.surplus > 0:
                real = certify_portfolio(m_true, c_pred.portfolio)
                surplus += real.surplus
                if real.surplus < 0:
                    traps += 1
        return surplus, traps, inquiries

    pnl_pm, traps_pm, _ = run_arm(m_pm, use_credible_guard=False)
    pnl_ext, traps_ext, _ = run_arm(m_ext, use_credible_guard=False)
    pnl_active, traps_active, inq_active = run_arm(m_ext, use_credible_guard=True)

    assert pnl_ext > pnl_pm
    assert traps_ext < traps_pm
    assert traps_active == 0
    assert pnl_active > pnl_ext
    assert inq_active <= len(novel_scenarios) // 3
