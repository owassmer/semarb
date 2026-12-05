"""Capture live paper decisions or replay the reference implementation on the same observations."""

import os, json, sys, gzip, pickle, time
from pathlib import Path
from collections import Counter
from dataclasses import asdict, replace
from semarb.universe.ingestor import UniversalMarketIngestor, _infer_pmus_event_structure
from semarb.universe.rulebooks import parse_pmus_product_terms_text
from semarb.latent.controller import UniversalBothSidesController
from semarb.live.universal_executor import _cli_main

out = Path(os.environ["TRIAL"])
out.mkdir(exist_ok=True, parents=True)
baseline = os.getenv("REFERENCE") == "1"


def write(name, obj):
    with (out / name).open("a") as f:
        f.write(json.dumps(obj, default=str) + "\n")


def dump(name, obj):
    with gzip.open(out / name, "wb", compresslevel=1) as f:
        pickle.dump(obj, f, protocol=5)


def load(name):
    with gzip.open(out / name, "rb") as f:
        return pickle.load(f)


capture = UniversalMarketIngestor.capture_snapshot
run = UniversalBothSidesController.run_cycle
first = True


def observe(self, *a, **kw):
    if not baseline:
        s = capture(self, *a, **kw)
        if first:
            fields = [
                "slug",
                "id",
                "line",
                "endDate",
                "assetPriceTerms",
                "contractTermsUrl",
                "active",
                "closed",
            ]
            raw = {
                eid: {"markets": [{k: m.get(k) for k in fields} for m in ev.get("markets", [])]}
                for eid, ev in self._pmus_raw_events_by_slug.items()
            }
            dump("first-snapshot.gz", (s, raw))
        write(
            "captures.jsonl",
            dict(
                at=int(time.time() * 1000),
                id=s.snapshot_id,
                cov=asdict(s.coverage),
                market_categories=s.category_summary(),
                events=len(s.events),
                rfqs=len(s.rfqs),
                trades=len(s.rfq_trades),
                trade_ids=[t.trade_id for t in s.rfq_trades],
                terms=sum(bool(t.signed_legs) for t in s.rfq_trades),
                bound_events=sum(bool(e.metadata.get("cardinality_bound_source")) for e in s.events),
            ),
        )
        return s
    s, raw = load("first-snapshot.gz")
    docs = {}
    for url, d in s.rulebooks.items():
        if d.source_kind == "pmus_product_terms_pdf":
            _, sections, _ = parse_pmus_product_terms_text(d.raw_text)
            d = replace(d, structured_sections=sections)
        docs[url] = d
    events = []
    for e in s.events:
        if e.venue.value == "pmus" and e.event_id in raw:
            ev = raw[e.event_id]
            ms = [m for m in ev["markets"] if m.get("active") is not False and not m.get("closed")]
            me, crt = _infer_pmus_event_structure(ev, ms)
            meta = {
                k: v
                for k, v in e.metadata.items()
                if k not in ("cardinality_k", "cardinality_relation", "cardinality_bound_source")
            }
            for m in ms:
                doc = docs.get(m.get("contractTermsUrl"))
                if not doc:
                    continue
                sec = doc.structured_sections
                if sec.get("is_mutually_exclusive_single_winner") == "true" and not me and not crt:
                    me, crt = True, "PMUS_ME"
                if "cardinality_k" in sec:
                    meta["cardinality_k"] = int(sec["cardinality_k"])
                break
            typ = (
                "mutually_exclusive"
                if me
                else "directional_ladder"
                if crt in ("PMUS_DIR", "PMUS_TIME_LADDER")
                else "standalone"
            )
            e = replace(
                e,
                markets=tuple(replace(m, clearing_structure=typ) for m in e.markets),
                mutually_exclusive=me,
                collateral_return_type=crt,
                metadata=meta,
                rule_doc_deps=frozenset(
                    x for x in e.rule_doc_deps if not x.startswith("settlement_binding:")
                ),
            )
        events.append(e)
    return replace(s, events=tuple(events), rulebooks=docs)


def decide(self, s, *a, **kw):
    global first
    if first:
        if baseline:
            kw = load("decision-inputs.gz")
        else:
            dump("decision-inputs.gz", kw)
    d = run(self, s, *a, **kw)
    first = False
    if not baseline:
        write(
            "scope-queries.jsonl",
            [
                dict(id=x.decision_id, **x.diagnostics)
                for x in d.decisions
                if x.strategy_family == "settlement_scope"
            ],
        )
        write(
            "accepted-candidates.jsonl",
            [
                dict(id=x.decision_id, category=x.category, diagnostics=x.diagnostics)
                for x in d.decisions
                if x.funded_policy and x.decision_id in d.sequence_allocation.selected_candidate_ids
            ],
        )
    write(
        ("reference" if baseline else "improved") + "-decisions.jsonl",
        dict(
            id=s.snapshot_id,
            pmus=kw["pmus_budget_usd"],
            kalshi=kw["kalshi_budget_usd"],
            families=dict(Counter(x.strategy_family for x in d.decisions)),
            actions=d.action_counts,
            selected=list(d.sequence_allocation.selected_candidate_ids),
            voi=len(d.ranked_information_actions),
            opra=d.opra_envelopes_evaluated,
            cross=d.cross_venue_clashes_evaluated,
            analyzed=d.subbasket_events_analyzed,
            hits=d.subbasket_arb_hits,
        ),
    )
    return d


UniversalMarketIngestor.capture_snapshot = observe
UniversalBothSidesController.run_cycle = decide
kind = "reference" if baseline else "improved"
sys.argv = [
    "verify",
    "--mode",
    "paper",
    "--cycles",
    "1" if baseline else "2",
    "--interval-sec",
    "0",
    "--pmus-max-events",
    "0",
    "--kalshi-max-events",
    "0",
    "--tape-db",
    os.environ["HISTORY"],
    "--state-out",
    str(out / (kind + "-state.json")),
    "--checkpoint-path",
    str(out / (kind + "-checkpoint.json")),
    "--equity-history",
    str(out / (kind + "-equity.jsonl")),
]
if not baseline:
    sys.argv += [
        "--public-trades-since-ms",
        os.environ["FROM_MS"],
        "--settlement-bindings",
        str(Path(__file__).parent / "evidence/settlement-bounds.json"),
    ]
_cli_main()
