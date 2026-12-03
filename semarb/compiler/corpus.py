"""Cross-Domain External Structured Rulebook Corpus & Novel Unforeseen Market Benchmark (Wave 2C).

Generates grounded, executable ``ContractProgram`` training examples from four
non-prediction-market structured rulebook domains:
  1. ``ISDA_CREDIT`` — ISDA Credit Derivatives Definitions & DC rulings
  2. ``SEC_MA_COVENANT`` — SEC Merger Agreements, MAE carve-outs, 8-K supplements
  3. ``EXCHANGE_MACRO`` — Exchange settlement manuals & BLS/BEA/Fed release specs
  4. ``STATUTORY_CFR`` — US Code / CFR XML statutes, executive orders & judicial stays

Plus:
  - A realistic small ``PREDICTION_MARKET`` baseline set (skewed toward simple
    binary and postponement clauses, reflecting sparse PM structural history).
  - Completely unseen ``NOVEL_UNFORESEEN`` multi-contract market scenarios using
    disjoint domain vocabularies (semiconductor export embargoes, sovereign debt
    swaps, aviation airworthiness groundings, border tariff proclamations,
    biopharma phase-3 readouts, subsea energy grid crises), paired with exact
    finite-depth ``OrderBookLadder``s to evaluate real cross-evaluated trading
    P&L and phantom-profit trap avoidance.
"""

from __future__ import annotations

from dataclasses import dataclass
import datetime as _dt
import enum
from fractions import Fraction
import random
from typing import Sequence

from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.core.epistemic import B3, CalendarDate, N4, Settlement, VenueDisputeMap

from .ir import (
    AtomPred,
    ClauseExpr,
    ContractProgram,
    FactVar,
    OracleSpec,
    RuleSection,
)


class ExternalDomain(enum.Enum):
    ISDA_CREDIT = "isda_credit"
    SEC_MA_COVENANT = "sec_ma_covenant"
    EXCHANGE_MACRO = "exchange_macro"
    STATUTORY_CFR = "statutory_cfr"
    PREDICTION_MARKET = "prediction_market"
    NOVEL_UNFORESEEN = "novel_unforeseen"


class ClauseArchetype(enum.Enum):
    """Domain-invariant structural N4 clause archetypes shared across all rulebook domains."""

    BINARY_RULE = 0
    OVERRIDE_EXCEPTION = 1
    NORMATIVE_CLASH = 2
    GUARDED_CONDITION = 3
    TEMPORAL_CUTOFF_OVERRIDE = 4
    ORACLE_REVISION_CLASH = 5


@dataclass(frozen=True, slots=True)
class ContractSlotSpec:
    """Typed variable bindings enabling any ``ClauseArchetype`` to compile into an executable ``ContractProgram``."""

    contract_id: str
    domain: str
    trigger_var: str
    exception_var: str
    gate_var: str
    revision_var: str
    date_var: str
    cutoff_date: CalendarDate
    fact_vars: tuple[FactVar, ...]
    venue_map: VenueDisputeMap
    settlement: Settlement
    oracle_spec: OracleSpec | None = None


def compile_archetype_program(archetype: ClauseArchetype, slot: ContractSlotSpec) -> ContractProgram:
    """Instantiate one domain-invariant ``ClauseArchetype`` into a grounded executable ``ContractProgram``."""
    trig = AtomPred.is_true(slot.trigger_var)
    exc = AtomPred.is_true(slot.exception_var)
    gate = AtomPred.is_true(slot.gate_var)
    rev = AtomPred.is_true(slot.revision_var)
    after_cutoff = AtomPred.gt(slot.date_var, slot.cutoff_date)

    base_sec = RuleSection(
        section_id="sec_base",
        domain=slot.domain,
        title="Primary operative rule",
        body=ClauseExpr.binary_rule(trig),
    )

    if archetype is ClauseArchetype.BINARY_RULE:
        root_body = ClauseExpr.ref("sec_base")
        sections = (
            base_sec,
            RuleSection("sec_root", slot.domain, "Root resolution", root_body),
        )
    elif archetype is ClauseArchetype.OVERRIDE_EXCEPTION:
        exc_sec = RuleSection(
            section_id="sec_exception",
            domain=slot.domain,
            title="Prioritized exception carve-out",
            body=ClauseExpr.assert_if(exc, N4.bot),
        )
        root_body = ClauseExpr.override(ClauseExpr.ref("sec_exception"), ClauseExpr.ref("sec_base"))
        sections = (
            base_sec,
            exc_sec,
            RuleSection("sec_root", slot.domain, "Root with carve-out override", root_body),
        )
    elif archetype is ClauseArchetype.NORMATIVE_CLASH:
        # Unprioritized conflicting authority firing on exception_var produces N4.kRule whenever
        # both primary and conflicting clauses are active in the same realizable world.
        conflict_sec = RuleSection(
            section_id="sec_conflict",
            domain=slot.domain,
            title="Unprioritized conflicting clause",
            body=ClauseExpr.assert_if(exc, N4.bot),
        )
        root_body = ClauseExpr.combine(ClauseExpr.ref("sec_base"), ClauseExpr.ref("sec_conflict"))
        sections = (
            base_sec,
            conflict_sec,
            RuleSection("sec_root", slot.domain, "Root normative combination", root_body),
        )
    elif archetype is ClauseArchetype.GUARDED_CONDITION:
        # Prerequisite gate: inactive (uGap -> venue u_gap_target) whenever gate_var is false.
        root_body = ClauseExpr.guard(gate, ClauseExpr.ref("sec_base"))
        sections = (
            base_sec,
            RuleSection("sec_root", slot.domain, "Guarded resolution", root_body),
        )
    elif archetype is ClauseArchetype.TEMPORAL_CUTOFF_OVERRIDE:
        # Events occurring strictly after the governing cutoff date are overridden to N4.bot.
        cutoff_sec = RuleSection(
            section_id="sec_cutoff",
            domain=slot.domain,
            title="Temporal cutoff override",
            body=ClauseExpr.assert_if(after_cutoff, N4.bot),
        )
        root_body = ClauseExpr.override(ClauseExpr.ref("sec_cutoff"), ClauseExpr.ref("sec_base"))
        sections = (
            base_sec,
            cutoff_sec,
            RuleSection("sec_root", slot.domain, "Root with cutoff override", root_body),
        )
    elif archetype is ClauseArchetype.ORACLE_REVISION_CLASH:
        # Preliminary print asserts top on trigger_var, while a conflicting final revision asserts
        # bot via op_norm without priority, creating N4.kRule specifically on revision-reversal worlds.
        prelim_sec = RuleSection(
            section_id="sec_prelim",
            domain=slot.domain,
            title="Preliminary release rule",
            body=ClauseExpr.binary_rule(trig),
        )
        rev_sec = RuleSection(
            section_id="sec_revision",
            domain=slot.domain,
            title="Unprioritized revision directive",
            body=ClauseExpr.assert_if(rev, N4.bot),
        )
        root_body = ClauseExpr.combine(ClauseExpr.ref("sec_prelim"), ClauseExpr.ref("sec_revision"))
        sections = (
            prelim_sec,
            rev_sec,
            RuleSection("sec_root", slot.domain, "Root oracle revision combination", root_body),
        )
    else:
        raise ValueError(f"unknown archetype {archetype}")

    return ContractProgram(
        contract_id=slot.contract_id,
        domain=slot.domain,
        root_section_id="sec_root",
        sections=sections,
        fact_vars=slot.fact_vars,
        venue_map=slot.venue_map,
        settlement=slot.settlement,
        oracle_spec=slot.oracle_spec,
    )


@dataclass(frozen=True, slots=True)
class AnchoredClauseExample:
    """One natural-language rulebook clause + amendment grounded to an exact executable ``ContractProgram``."""

    example_id: str
    domain: ExternalDomain
    archetype: ClauseArchetype
    base_text: str
    amendment_text: str
    query_context: str
    slot: ContractSlotSpec
    program: ContractProgram


@dataclass(frozen=True, slots=True)
class NovelMarketScenario:
    """One completely unseen multi-contract market scenario for out-of-domain economic evaluation."""

    scenario_id: str
    theme: str
    primary_example: AnchoredClauseExample
    # Contract A is a clean baseline instrument referencing the same underlying event;
    # Contract B is the novel rulebook contract whose prose must be parsed by the extractor!
    baseline_program: ContractProgram
    true_programs: tuple[ContractProgram, ContractProgram]
    books: tuple[OrderBookLadder, OrderBookLadder]
    fact_constraints: tuple[AtomPred, ...]
    has_phantom_trap_if_binary: bool


# Domain-disjoint entity vocabularies (strictly disjoint across external, PM, and novel domains!).
_DOMAIN_VOCAB: dict[ExternalDomain, dict[str, tuple[str, ...]]] = {
    ExternalDomain.ISDA_CREDIT: {
        "instrument": ("credit default swap", "senior unsecured reference note", "sovereign CDS tranche"),
        "trigger": ("failure to pay coupon", "bankruptcy petition filing", "obligation acceleration notice"),
        "exception": ("grace period cure remittance", "permitted refinancing swap", "technical settlement delay"),
        "gate": ("DC supermajority quorum", "deliverable obligation auction notice", "publicly available notice"),
        "revision": ("amended DC ruling", "reissued trustee determination", "corrected default notice"),
        "date_event": ("credit event backstop", "scheduled payment date", "lookback determination date"),
        "authority": ("Determinations Committee", "ISDA settlement desk", "calculation agent"),
    },
    ExternalDomain.SEC_MA_COVENANT: {
        "instrument": ("merger closing covenant", "indenture change-of-control put", "acquisition milestone note"),
        "trigger": ("material adverse effect occurrence", "antitrust divestiture order", "covenant breach filing"),
        "exception": ("industrywide carve-out schedule", "waived financing condition", "cured indenture notice"),
        "gate": ("shareholder quorum certification", "HSR waiting period expiration", "board approval filing"),
        "revision": ("restated Form 8-K filing", "supplemental proxy restatement", "amended indenture certificate"),
        "date_event": ("merger outside drop-dead date", "closing certificate date", "tender expiration date"),
        "authority": ("SEC disclosure counsel", "indenture trustee", "merger arbitrator"),
    },
    ExternalDomain.EXCHANGE_MACRO: {
        "instrument": ("exchange settlement contract", "macro index futures binary", "clearing house payout"),
        "trigger": ("headline CPI print above threshold", "FOMC target band increase", "GDP deflator breach"),
        "exception": ("exchange force majeure halt", "methodology rebasing carve-out", "emergency circuit breaker"),
        "gate": ("official agency publication window", "clearing house quorum", "eligible trading session"),
        "revision": ("benchmark statistical revision", "second-estimate agency release", "recalculated seasonal print"),
        "date_event": ("contract final settlement date", "official release cutoff", "expiration bell cutoff"),
        "authority": ("clearing house committee", "exchange settlement manual", "statistical bureau"),
    },
    ExternalDomain.STATUTORY_CFR: {
        "instrument": ("federal regulatory compliance obligation", "CFR statutory mandate", "agency enforcement rule"),
        "trigger": ("final rule enactment", "administrative penalty trigger", "federal register threshold"),
        "exception": ("statutory safe-harbor exemption", "judicial administrative stay", "preemption carve-out"),
        "gate": ("congressional review completion", "agency jurisdictional finding", "notice-and-comment certification"),
        "revision": ("superseding federal register corrigendum", "conflicting appellate mandate", "amended CFR schedule"),
        "date_event": ("statutory effective date", "sunset expiration deadline", "enacted compliance cutoff"),
        "authority": ("federal rulemaking body", "appellate panel", "statutory code title"),
    },
    ExternalDomain.PREDICTION_MARKET: {
        "instrument": ("event prediction contract", "crowd yes-no market", "binary forecast share"),
        "trigger": ("candidate certified winner", "team wins championship", "spot candle closes above target"),
        "exception": ("official cancellation notice", "forfeit disqualification", "match abandonment"),
        "gate": ("official scoreboard publication", "certified ballot count", "scheduled game completion"),
        "revision": ("recount tally update", "officiating review reversal", "exchange feed correction"),
        "date_event": ("market close date", "scheduled event deadline", "resolution expiry date"),
        "authority": ("UMA oracle", "market moderator", "official league feed"),
    },
}

# Structural prose templates: notice how domain-invariant legal/deontic syntax encodes the
# exact N4 operator regardless of domain nouns!
_TEMPLATES: dict[ClauseArchetype, tuple[tuple[str, str, str], ...]] = {
    ClauseArchetype.BINARY_RULE: (
        (
            "Under {authority}, this {instrument} settles affirmative if {trigger} occurs, and negative otherwise.",
            "",
            "Evaluate primary resolution with no supplemental amendment.",
        ),
        (
            "The {instrument} pays full notional whenever {trigger} is confirmed by {authority}, else zero.",
            "Clarification note: standard reporting format applies with no exceptions or carve-outs.",
            "Confirm whether standard binary payout governs.",
        ),
        (
            "Pursuant to {authority}, resolution is strictly affirmative upon {trigger} and negative absent {trigger}.",
            "No override, stay, or conflicting directive has been enacted for this {instrument}.",
            "Verify straightforward two-state settlement.",
        ),
        (
            "{authority} certifies affirmative outcome solely if {trigger} takes place; otherwise negative.",
            "",
            "Determine baseline settlement rule without modifications.",
        ),
    ),
    ClauseArchetype.OVERRIDE_EXCEPTION: (
        (
            "This {instrument} resolves affirmative if {trigger} occurs under {authority}, and negative otherwise.",
            "Notwithstanding the foregoing base rule, if {exception} applies, this exception strictly supersedes and overrides the primary trigger to negative.",
            "Query: does {exception} override the primary {trigger} clause?",
        ),
        (
            "{authority} triggers affirmative settlement upon {trigger} for the {instrument}.",
            "Carve-out amendment: except where {exception} is satisfied, in which event the carve-out governs with explicit priority and forces a negative verdict.",
            "Query: apply prioritized carve-out over base obligation.",
        ),
        (
            "Primary clause: {instrument} settles affirmative on {trigger} and negative otherwise.",
            "Provided however that {exception} takes precedence over Section 1 and expressly defeats affirmative settlement.",
            "Query: determine net verdict when prioritized exception fires.",
        ),
        (
            "Base obligation under {authority}: affirmative if {trigger} is triggered.",
            "Express override supplement: unless {exception} occurs, which prevails over the general clause and mandates negative settlement.",
            "Query: evaluate prioritized override precedence.",
        ),
    ),
    ClauseArchetype.NORMATIVE_CLASH: (
        (
            "Section A under {authority} mandates affirmative settlement for {instrument} if {trigger} occurs.",
            "Supplemental Section B independently directs negative settlement whenever {exception} occurs, with neither clause stating precedence or priority over the other.",
            "Query: both unprioritized sections can activate concurrently; check normative clash.",
        ),
        (
            "Rule 1 states {instrument} resolves affirmative upon {trigger}.",
            "Concurrent Rule 2 states {instrument} resolves negative upon {exception}. The governing text omits any tie-breaker, hierarchy, or override between Rule 1 and Rule 2.",
            "Query: assess unprioritized conflicting directives across both clauses.",
        ),
        (
            "Under {authority}, {trigger} requires affirmative resolution of the {instrument}.",
            "A parallel conflicting directive imposes negative resolution upon {exception} without repealing or subordinating the original clause, creating an unresolved contradiction.",
            "Query: identify conflicting dual mandates lacking precedence.",
        ),
        (
            "Primary mandate: {trigger} yields affirmative settlement under {authority}.",
            "Co-equal directive: {exception} yields negative settlement; both provisions remain simultaneously in force with no priority ordering.",
            "Query: check whether dual clauses trigger dispute clash.",
        ),
    ),
    ClauseArchetype.GUARDED_CONDITION: (
        (
            "Subject to prerequisite condition: only if {gate} is satisfied does {authority} evaluate whether {trigger} yields affirmative or negative settlement for {instrument}.",
            "If {gate} fails to hold, no operative clause fires and the {instrument} remains unactivated under venue gap rules.",
            "Query: determine guarded activation conditional on {gate}.",
        ),
        (
            "Condition precedent: activation of the {instrument} is strictly contingent upon {gate}. Once {gate} holds, {trigger} governs affirmative vs negative settlement.",
            "Absent {gate}, the operative rule is dormant and falls through to default gap handling.",
            "Query: evaluate prerequisite threshold gate.",
        ),
        (
            "This {instrument} becomes operative solely upon verification of {gate}; conditional on {gate}, {authority} settles affirmative on {trigger} and negative otherwise.",
            "No verdict is emitted when the prerequisite {gate} is unmet.",
            "Query: check conditional activation gate before applying base rule.",
        ),
        (
            "Provided that {gate} is first established by {authority}, the {instrument} resolves affirmative on {trigger} and negative otherwise; otherwise the rule does not fire.",
            "",
            "Query: check whether prerequisite gate guards the operative rule.",
        ),
    ),
    ClauseArchetype.TEMPORAL_CUTOFF_OVERRIDE: (
        (
            "The {instrument} resolves affirmative under {authority} if {trigger} occurs.",
            "Temporal cutoff override: any event occurring strictly after the {date_event} cutoff deadline is expressly overridden and disqualified to negative settlement regardless of {trigger}.",
            "Query: enforce strict calendar cutoff deadline on {date_event}.",
        ),
        (
            "Base rule: affirmative settlement on {trigger} for {instrument}.",
            "Time-limit amendment: notwithstanding {trigger}, if execution occurs past the {date_event} expiration timestamp, the deadline override prevails and forces negative resolution.",
            "Query: check whether post-deadline occurrence overrides primary trigger.",
        ),
        (
            "{authority} certifies affirmative on {trigger} for the {instrument}.",
            "Effective-date cutoff clause: events strictly subsequent to the {date_event} cutoff are superseded by expiration and must settle negative.",
            "Query: evaluate strict temporal deadline override.",
        ),
        (
            "Primary rule: {trigger} triggers affirmative payout on {instrument}.",
            "Sunset deadline override: any occurrence taking place after the statutory {date_event} cutoff overrides the base clause to negative.",
            "Query: apply date-cutoff precedence rule.",
        ),
    ),
    ClauseArchetype.ORACLE_REVISION_CLASH: (
        (
            "Under {authority}, initial preliminary release showing {trigger} establishes affirmative settlement for {instrument}.",
            "A second oracle clause references {revision} as establishing negative settlement, yet the rulebook fails to state whether preliminary print or {revision} has priority.",
            "Query: reconcile preliminary print against unprioritized {revision}.",
        ),
        (
            "First-print clause: {instrument} settles affirmative when initial {authority} print reports {trigger}.",
            "Revision clause: when {revision} reverses the initial print, negative settlement is cited without stating whether {revision} supersedes first-print.",
            "Query: check preliminary-vs-revised oracle contradiction.",
        ),
        (
            "Initial observation by {authority} confirming {trigger} yields affirmative settlement for {instrument}.",
            "Subsequent {revision} contradicting the initial observation is separately cited for negative settlement with no explicit revision hierarchy.",
            "Query: determine oracle revision clash when preliminary and revised releases disagree.",
        ),
        (
            "Preliminary {authority} reading confirming {trigger} sets affirmative resolution on {instrument}.",
            "Conflicting final-revision language cites {revision} for negative settlement without an explicit override clause governing revision disputes.",
            "Query: inspect unresolved revision conflict between releases.",
        ),
    ),
}


def _make_standard_slot(
    contract_id: str,
    domain: str,
    *,
    u_gap_target: B3 = B3.disp,
    disp_lo: Fraction = Fraction(3, 10),
    disp_hi: Fraction = Fraction(7, 10),
    oracle_agency: str = "official_authority",
    series_id: str = "series_01",
    revision_policy: str = "preliminary_or_revised",
) -> ContractSlotSpec:
    cutoff = CalendarDate(_dt.date(2026, 6, 30))
    dates = (
        CalendarDate(_dt.date(2026, 6, 15)),
        CalendarDate(_dt.date(2026, 6, 30)),
        CalendarDate(_dt.date(2026, 7, 15)),
    )
    fvars = (
        FactVar.boolean("trigger"),
        FactVar.boolean("exception"),
        FactVar.boolean("gate"),
        FactVar.boolean("revision"),
        FactVar.date_buckets("event_date", dates, ("before_cutoff", "on_cutoff", "after_cutoff")),
    )
    return ContractSlotSpec(
        contract_id=contract_id,
        domain=domain,
        trigger_var="trigger",
        exception_var="exception",
        gate_var="gate",
        revision_var="revision",
        date_var="event_date",
        cutoff_date=cutoff,
        fact_vars=fvars,
        venue_map=VenueDisputeMap(u_gap_target),
        settlement=Settlement.binary(disp_lo, disp_hi),
        oracle_spec=OracleSpec(oracle_agency, series_id, revision_policy, cutoff),
    )


def build_cross_domain_corpus(
    *,
    seed: int = 2026,
    examples_per_external_domain: int = 48,
    pm_small_size: int = 30,
) -> tuple[tuple[AnchoredClauseExample, ...], tuple[AnchoredClauseExample, ...]]:
    """Build ``(external_rulebook_corpus, pm_only_small_corpus)``.

    - ``external_rulebook_corpus`` spans ONLY the 4 external non-prediction-market
      domains (ISDA Credit, SEC/M&A Covenants, Exchange/Macro Manuals, Statutory/CFR)
      with balanced coverage across all 6 structural ``ClauseArchetype``s.
    - ``pm_only_small_corpus`` spans ONLY historical ``PREDICTION_MARKET`` clauses,
      realistically skewed toward simple binary and guarded-postponement clauses
      with scarce coverage of complex legal overrides, unprioritized normative
      clashes, temporal cutoff overrides, and oracle revision contradictions.
    """
    rng = random.Random(seed)
    all_archetypes = tuple(ClauseArchetype)
    ext_domains = (
        ExternalDomain.ISDA_CREDIT,
        ExternalDomain.SEC_MA_COVENANT,
        ExternalDomain.EXCHANGE_MACRO,
        ExternalDomain.STATUTORY_CFR,
    )

    external_examples: list[AnchoredClauseExample] = []
    idx = 0
    for dom in ext_domains:
        vocab = _DOMAIN_VOCAB[dom]
        per_arch = max(1, examples_per_external_domain // len(all_archetypes))
        for arch in all_archetypes:
            templates = _TEMPLATES[arch]
            for j in range(per_arch):
                base_t, amend_t, query_t = templates[j % len(templates)]
                subs = {k: rng.choice(vals) for k, vals in vocab.items()}
                # Mild syntactic variation to test generalization across phrasings.
                prefix = rng.choice(("", "Article IV: ", "Section 2.1 — ", "Clause (b): "))
                base_text = prefix + base_t.format(**subs)
                amend_text = amend_t.format(**subs) if amend_t else ""
                query_text = query_t.format(**subs)
                cid = f"{dom.value}_{arch.name.lower()}_{idx:03d}"
                slot = _make_standard_slot(
                    cid,
                    dom.value,
                    oracle_agency=subs["authority"],
                    series_id=f"{dom.value}_{idx:03d}",
                )
                prog = compile_archetype_program(arch, slot)
                external_examples.append(
                    AnchoredClauseExample(
                        example_id=cid,
                        domain=dom,
                        archetype=arch,
                        base_text=base_text,
                        amendment_text=amend_text,
                        query_context=query_text,
                        slot=slot,
                        program=prog,
                    )
                )
                idx += 1

    # Small realistic historical prediction-market corpus (heavily skewed to simple clauses).
    pm_vocab = _DOMAIN_VOCAB[ExternalDomain.PREDICTION_MARKET]
    pm_distribution = (
        [ClauseArchetype.BINARY_RULE] * max(1, int(pm_small_size * 0.55))
        + [ClauseArchetype.GUARDED_CONDITION] * max(1, int(pm_small_size * 0.25))
        + [ClauseArchetype.OVERRIDE_EXCEPTION] * max(1, int(pm_small_size * 0.10))
        + [ClauseArchetype.TEMPORAL_CUTOFF_OVERRIDE] * max(1, int(pm_small_size * 0.05))
        + [ClauseArchetype.NORMATIVE_CLASH] * 1
        + [ClauseArchetype.ORACLE_REVISION_CLASH] * 1
    )[:pm_small_size]

    pm_examples: list[AnchoredClauseExample] = []
    for k, arch in enumerate(pm_distribution):
        templates = _TEMPLATES[arch]
        base_t, amend_t, query_t = templates[k % len(templates)]
        subs = {key: rng.choice(vals) for key, vals in pm_vocab.items()}
        cid = f"pm_{arch.name.lower()}_{k:03d}"
        slot = _make_standard_slot(
            cid,
            ExternalDomain.PREDICTION_MARKET.value,
            oracle_agency=subs["authority"],
            series_id=f"pm_{k:03d}",
        )
        prog = compile_archetype_program(arch, slot)
        pm_examples.append(
            AnchoredClauseExample(
                example_id=cid,
                domain=ExternalDomain.PREDICTION_MARKET,
                archetype=arch,
                base_text=base_t.format(**subs),
                amendment_text=amend_t.format(**subs) if amend_t else "",
                query_context=query_t.format(**subs),
                slot=slot,
                program=prog,
            )
        )

    rng.shuffle(external_examples)
    rng.shuffle(pm_examples)
    return tuple(external_examples), tuple(pm_examples)


# Completely unseen novel event themes with domain nouns NEVER occurring in external or PM corpora!
_NOVEL_THEMES: tuple[dict[str, str], ...] = (
    {
        "theme": "semiconductor_export_embargo",
        "instrument": "wafer lithography shipment contract",
        "trigger": "export license revocation",
        "exception": "allied foundry waiver docket",
        "gate": "export control panel certification",
        "revision": "amended end-user registry bulletin",
        "date_event": "shipment manifest cutoff",
        "authority": "trade licensing directorate",
    },
    {
        "theme": "sovereign_debt_swap_imf",
        "instrument": "eurobond tender parity note",
        "trigger": "sovereign coupon haircut",
        "exception": "paris club rollover exemption",
        "gate": "imf tranche disbursement quorum",
        "revision": "recalculated finance ministry ledger",
        "date_event": "bondholder tender cutoff",
        "authority": "debt restructuring secretariat",
    },
    {
        "theme": "autonomous_aviation_grounding",
        "instrument": "regional fleet airworthiness note",
        "trigger": "mandatory corridor grounding",
        "exception": "telemetry patch safety exemption",
        "gate": "flight safety board certification",
        "revision": "revised telemetry audit bulletin",
        "date_event": "airworthiness compliance deadline",
        "authority": "civil aviation directorate",
    },
    {
        "theme": "emergency_border_tariff",
        "instrument": "port customs duty binary",
        "trigger": "emergency border proclamation",
        "exception": "bilateral quota carveout",
        "gate": "customs port assessment filing",
        "revision": "corrected tariff tribunal schedule",
        "date_event": "port assessment cutoff",
        "authority": "customs valuation board",
    },
    {
        "theme": "biopharma_phase3_panel",
        "instrument": "clinical biomarker readout share",
        "trigger": "primary endpoint efficacy miss",
        "exception": "subgroup accelerated review carveout",
        "gate": "placebo cohort unblinding audit",
        "revision": "restated biostatistics readout",
        "date_event": "advisory docket cutoff",
        "authority": "clinical review panel",
    },
    {
        "theme": "subsea_interconnector_grid",
        "instrument": "cross-border grid capacity note",
        "trigger": "subsea interconnector outage",
        "exception": "emergency reserve dispatch waiver",
        "gate": "transmission operator telemetry lock",
        "revision": "reconciled metering settlement log",
        "date_event": "grid dispatch window cutoff",
        "authority": "interconnector grid operator",
    },
)


def _book(ask_p: Fraction, bid_p: Fraction, qty: Fraction = Fraction(10)) -> OrderBookLadder:
    return OrderBookLadder(
        asks=(PriceLevel(ask_p, qty),),
        bids=(PriceLevel(bid_p, qty),),
    )


# Strictly held-out phrasing templates used ONLY for completely unseen novel markets
# (never seen during training in any external or PM domain). Includes clean legal paraphrases
# AND subtly ambiguous drafting where top-2 active disagreement adds genuine economic protection.
_NOVEL_HELD_OUT_TEMPLATES: dict[ClauseArchetype, tuple[tuple[str, str, str], ...]] = {
    ClauseArchetype.BINARY_RULE: (
        (
            "Settlement of the {instrument} is binary: {authority} pays yes if {trigger} occurs and no otherwise.",
            "",
            "Confirm unmodified binary payout rule.",
        ),
        (
            "If {trigger} is verified by {authority}, the {instrument} resolves yes; absent {trigger}, no.",
            "Administrative note: routine filing instructions only, with no exception or carve-out.",
            "Assess plain binary specification.",
        ),
        (
            "Payout occurs solely upon {trigger} as recorded by {authority} for the {instrument}, otherwise zero.",
            "No competing rider, stay, or override modifies this provision.",
            "Check straightforward baseline resolution.",
        ),
    ),
    ClauseArchetype.OVERRIDE_EXCEPTION: (
        (
            "{instrument} resolves yes upon {trigger} per {authority}, else no.",
            "Rider: regardless of {trigger}, whenever {exception} takes place it takes priority and compels a no settlement.",
            "Determine precedence when {exception} occurs.",
        ),
        (
            "General rule for {instrument}: {trigger} triggers yes under {authority}.",
            "Exception schedule: unless {exception} applies, in which case the exception controls over the base term and directs no.",
            "Evaluate carve-out priority against general clause.",
        ),
        (
            "Affirmative payout on {instrument} follows {trigger} by {authority}.",
            "Supplemental clause notes that {exception} excuses payment and operates notwithstanding the general trigger.",
            "Resolve interaction between primary trigger and carve-out.",
        ),
    ),
    ClauseArchetype.NORMATIVE_CLASH: (
        (
            "Provision I directs {authority} to settle {instrument} affirmative upon {trigger}.",
            "Provision II separately calls for negative settlement upon {exception}; neither provision mentions priority or supersedes the other.",
            "Evaluate unprioritized conflicting directives.",
        ),
        (
            "Under {authority}, {trigger} establishes affirmative payout on {instrument}.",
            "A separate co-equal bulletin states {exception} establishes negative payout, without hierarchy or repeal of the primary rule.",
            "Check contradiction between equal-rank clauses.",
        ),
        (
            "Clause 1 requires affirmative resolution of {instrument} whenever {trigger} happens.",
            "Clause 2 directs negative resolution whenever {exception} happens; the document leaves priority unspecified between the two clauses.",
            "Inspect competing directives lacking override language.",
        ),
    ),
    ClauseArchetype.GUARDED_CONDITION: (
        (
            "Activation of {instrument} is conditional upon {gate}; only once {gate} is confirmed does {trigger} decide yes vs no under {authority}.",
            "Without {gate}, the rule stays unactivated and falls back to venue gap rules.",
            "Check prerequisite gate before evaluating {trigger}.",
        ),
        (
            "Only if {gate} first occurs will {authority} evaluate {trigger} to settle {instrument} affirmative or negative.",
            "Failure of {gate} leaves no operative ruling.",
            "Verify gated activation condition.",
        ),
        (
            "Prerequisite requirement: {gate} must be satisfied before {trigger} determines settlement of {instrument}; if {gate} is absent, the contract does not activate.",
            "",
            "Assess threshold condition precedent.",
        ),
    ),
    ClauseArchetype.TEMPORAL_CUTOFF_OVERRIDE: (
        (
            "{instrument} settles affirmative if {trigger} is confirmed by {authority}.",
            "Deadline rider: notwithstanding {trigger}, any event taking place after the {date_event} cutoff is disqualified and overridden to negative.",
            "Check calendar deadline cutoff override.",
        ),
        (
            "Primary trigger for {instrument}: {trigger} yields yes under {authority}.",
            "Expiration clause: occurrences strictly past the {date_event} deadline override the base rule and settle negative.",
            "Enforce post-cutoff expiration override.",
        ),
        (
            "Under {authority}, {trigger} produces affirmative payout on {instrument}.",
            "Time-bar amendment supersedes the primary rule for any event subsequent to the {date_event} cutoff date, compelling negative resolution.",
            "Evaluate temporal cutoff precedence.",
        ),
    ),
    ClauseArchetype.ORACLE_REVISION_CLASH: (
        (
            "Initial preliminary bulletin by {authority} reporting {trigger} sets affirmative payout for {instrument}.",
            "A second clause cites {revision} for negative payout without stating whether first-print or {revision} has priority.",
            "Inspect preliminary-vs-revised oracle conflict.",
        ),
        (
            "First-print reading from {authority} showing {trigger} yields affirmative settlement on {instrument}.",
            "Conflicting language references {revision} as triggering negative settlement, omitting any revision precedence rule.",
            "Reconcile contradictory preliminary and revised releases.",
        ),
        (
            "Preliminary {authority} notice confirming {trigger} mandates yes on {instrument}.",
            "Separate revision text points to {revision} for no settlement without declaring an override hierarchy between releases.",
            "Assess unprioritized revision disagreement.",
        ),
    ),
}


def build_novel_unforeseen_markets(*, seed: int = 2026) -> tuple[NovelMarketScenario, ...]:
    """Generate 36 completely unseen novel market scenarios across 6 disjoint themes × 6 archetypes.

    Uses strictly held-out phrasing templates AND disjoint domain vocabularies never
    seen in external or PM training sets. Each scenario pairs:
      - Contract A (baseline clean binary venue on ``trigger``), and
      - Contract B (novel rulebook contract whose exact N4 structure must be compiled from prose),
    together with order books that create EITHER:
      - Genuine cross-venue arbitrage (including Theorem 10.6 fractional clash arbitrage), OR
      - A realistic **phantom-profit trap** where misclassifying Contract B as a naive
        ``BINARY_RULE`` causes the solver to buy Contract B / sell Contract A thinking it locked
        in riskless profit, when in reality Contract B's carve-out, gate, cutoff, or clash causes
        a sharp guaranteed worst-case loss under the true rulebook!
    """
    rng = random.Random(seed + 777)
    scenarios: list[NovelMarketScenario] = []
    all_archetypes = tuple(ClauseArchetype)

    idx = 0
    for theme_idx, theme_dict in enumerate(_NOVEL_THEMES):
        for arch in all_archetypes:
            templates = _NOVEL_HELD_OUT_TEMPLATES[arch]
            base_t, amend_t, query_t = templates[theme_idx % len(templates)]
            # Paraphrase with novel phrasing variations not seen verbatim in templates.
            base_text = base_t.format(**theme_dict)
            amend_text = amend_t.format(**theme_dict) if amend_t else ""
            query_text = query_t.format(**theme_dict)

            # Contract A: clean binary contract on trigger (always known / standardized leg).
            slot_a = _make_standard_slot(
                f"novel_{idx:02d}_legA",
                ExternalDomain.NOVEL_UNFORESEEN.value,
                u_gap_target=B3.F,
                disp_lo=Fraction(1, 2),
                disp_hi=Fraction(1, 2),
                oracle_agency=theme_dict["authority"],
                series_id=f"novel_{idx:02d}_A",
            )
            prog_a = compile_archetype_program(ClauseArchetype.BINARY_RULE, slot_a)

            # Contract B: novel unforeseen governing contract whose prose must be parsed.
            # Notice dispute band [0.40, 0.60] on B when kRule/uGap->disp fires!
            u_gap_b = B3.F if arch is ClauseArchetype.GUARDED_CONDITION else B3.disp
            slot_b = _make_standard_slot(
                f"novel_{idx:02d}_legB",
                ExternalDomain.NOVEL_UNFORESEEN.value,
                u_gap_target=u_gap_b,
                disp_lo=Fraction(4, 10),
                disp_hi=Fraction(6, 10),
                oracle_agency=theme_dict["authority"],
                series_id=f"novel_{idx:02d}_B",
            )
            prog_b = compile_archetype_program(arch, slot_b)

            ex = AnchoredClauseExample(
                example_id=f"novel_{idx:02d}",
                domain=ExternalDomain.NOVEL_UNFORESEEN,
                archetype=arch,
                base_text=base_text,
                amendment_text=amend_text,
                query_context=query_text,
                slot=slot_b,
                program=prog_b,
            )

            # Construct realistic order books calibrated to create genuine arb OR phantom traps:
            # - If arch is BINARY_RULE: A and B are identical binaries! Price B cheaply (ask 0.42)
            #   and A richly (bid 0.56) -> genuine +0.14/unit arbitrage (10 units = +1.40).
            # - If arch is OVERRIDE_EXCEPTION, GUARDED_CONDITION, or TEMPORAL_CUTOFF_OVERRIDE:
            #   In true worlds, B <= A (B can pay 0 even when A pays 1!).
            #   Market prices B cheaper than A (B ask=0.45, A bid=0.58).
            #   A naive parser that thinks B == BINARY_RULE buys B @ 0.45 and sells A @ 0.58,
            #   claiming +0.13/unit riskless profit — BUT in the exception/ungated/post-cutoff world
            #   where trigger=1, B pays 0 and A pays 1, inflicting a catastrophic -0.87/unit loss!
            #   Conversely, on alternating instances, price B MORE expensive than A (B bid=0.68,
            #   A ask=0.54) so buying A and selling B IS a genuine certified arbitrage (+0.14/unit)
            #   that ONLY the accurate parser recognizes cleanly without false risk!
            # - If arch is NORMATIVE_CLASH or ORACLE_REVISION_CLASH:
            #   In clash worlds (trigger=1, exception/revision=1), B settles in [0.40, 0.60] while
            #   A settles at 1; in non-clash worlds with trigger=0 and exception/revision=1, B ALSO
            #   clashes (op_norm(bot, bot) = kRule -> [0.40, 0.60]!) while A settles at 0!
            #   Wait: buying 1 unit of B and selling 1 unit of A when B ask=0.46, A bid=0.58 looks
            #   like +0.12 arb to a naive BINARY_RULE parser, yet under true clash (trigger=1, exc=1)
            #   B pays 0.40 and A pays 1 -> -0.48/unit phantom loss!
            #   And on alternating instances, price B richly (bid 0.68) and A cheaply (ask 0.52)
            #   creating genuine Theorem 10.6 fractional clash arbitrage!
            qty = Fraction(10)
            jitter = Fraction(rng.randint(0, 3), 100)
            if arch is ClauseArchetype.BINARY_RULE:
                # Genuine pure arb on binary pair: buy B @ 0.42+j, sell A @ 0.56+j.
                book_a = _book(Fraction(60, 100) + jitter, Fraction(56, 100) + jitter, qty)
                book_b = _book(Fraction(42, 100) + jitter, Fraction(38, 100) + jitter, qty)
                phantom_if_binary = False
            elif idx % 2 == 0:
                # Phantom-profit trap if misclassified as BINARY_RULE!
                # B trades at discount (ask 0.44+j) vs A (bid 0.58+j): naive parser thinks
                # Long B / Short A locks in +0.14/unit, while true model sees NO arb (V* = 0)
                # and huge negative worst-case payoff on Long B / Short A!
                book_a = _book(Fraction(62, 100) + jitter, Fraction(58, 100) + jitter, qty)
                book_b = _book(Fraction(44, 100) + jitter, Fraction(40, 100) + jitter, qty)
                phantom_if_binary = True
            else:
                # Genuine subtle cross-rulebook / fractional clash opportunity (Short B, Long A):
                # B is overpriced (bid 0.72-j) vs A (ask 0.48-j), giving genuine certified arb
                # even under B's carve-out / clash box!
                book_a = _book(Fraction(48, 100) - jitter, Fraction(44, 100) - jitter, qty)
                book_b = _book(Fraction(76, 100) - jitter, Fraction(72, 100) - jitter, qty)
                phantom_if_binary = False

            scenarios.append(
                NovelMarketScenario(
                    scenario_id=f"novel_mkt_{idx:02d}_{theme_dict['theme']}_{arch.name.lower()}",
                    theme=theme_dict["theme"],
                    primary_example=ex,
                    baseline_program=prog_a,
                    true_programs=(prog_a, prog_b),
                    books=(book_a, book_b),
                    fact_constraints=(),
                    has_phantom_trap_if_binary=phantom_if_binary,
                )
            )
            idx += 1

    return tuple(scenarios)
