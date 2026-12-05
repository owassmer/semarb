"""SemArb's cash readout of the existing S1-lab workspace interface."""

from __future__ import annotations

from dataclasses import dataclass, replace
from typing import Any, Mapping, Sequence

from semarb.growth.s1_cash_projection import S1CashRelation


def cash_question(coordinates: Mapping[str, str]) -> str:
    """Give S1 a typed, venue-independent address for each requested cash amount."""
    return (
        "The requested public quantities are the cash amounts in USD credited at settlement "
        "for one Yes position in each listing. Use these coordinate identifiers for the respective cash quantities:\n"
        + "\n".join(f"{symbol} for listing {listing}" for listing, symbol in coordinates.items())
        + "\nExpress their cash under the governing sources with shared observations and all applicable settlement provisions. "
        "The answer proposition is whether the contracts can all simultaneously pay their full notional."
    )


@dataclass(frozen=True, slots=True)
class WorkspaceCashReadout:
    relation: S1CashRelation
    totality: Mapping[str, Any]
    publications: tuple[Any, ...]
    read_trace: Any


@dataclass(slots=True)
class WorkspaceCashScope:
    workspace: Any
    artifact: Any
    documents: tuple[Mapping[str, str], ...]
    facts: str
    readout: WorkspaceCashReadout


class WorkspaceCashReader:
    """Hold each economic problem in the native cumulative workspace."""

    def __init__(self, client: Any, *, timeout_ms: int) -> None:
        from s1lab.closure import ClosureConfig

        self.client = client
        self.config = ClosureConfig(use_span_binder=True)
        self.timeout_ms = timeout_ms
        self.scopes: dict[str, WorkspaceCashScope] = {}

    def read(
        self, scope_id: str, coordinates: Mapping[str, str], documents: tuple[Mapping[str, str], ...], facts: str,
    ) -> WorkspaceCashScope:
        from s1lab.pdf_ingest import ingest_corpus
        from s1lab.rule_program import (
            build_compiled_program, resolve_referent_and_execute, revise_and_execute, revise_workspace_on_corpus_update,
        )
        from s1lab.workspace import CorpusWorkspace

        current = self.scopes.get(scope_id)
        opts = {"closure_cfg": self.config, "question_id": scope_id}
        if current is None:
            corpus = ingest_corpus(list(documents), vlm_fallback=False)
            workspace = CorpusWorkspace(corpus)
            artifact = build_compiled_program(self.client, corpus, facts, cash_question(coordinates),
                                              workspace=workspace, **opts)
            artifact, _, _ = resolve_referent_and_execute(self.client, artifact, facts, workspace=workspace, **opts)
        else:
            workspace, artifact = current.workspace, current.artifact
            if current.documents != documents:
                corpus = ingest_corpus(list(documents), vlm_fallback=False)
                revise_workspace_on_corpus_update(self.client, workspace, corpus, {scope_id: facts},
                                                 closure_cfg=self.config)
                artifact = workspace.programs[scope_id].artifact
            elif current.facts != facts:
                artifact, _, _ = revise_and_execute(self.client, artifact, facts, workspace=workspace, **opts)
            elif current.readout.read_trace.validate(workspace.read_accessor).valid:
                return current
        slots = publish_cash_quantities(workspace, artifact, scope_id, tuple(coordinates.values()))
        readout = read_workspace_cash(workspace, artifact, slots, timeout_ms=self.timeout_ms)
        current = WorkspaceCashScope(workspace, artifact, documents, facts, readout)
        self.scopes[scope_id] = current
        return current

    def admit_available_governance(
        self, scope_id: str, coordinates: Mapping[str, str],
    ) -> WorkspaceCashScope:
        """Bring the available governing passages into a decision-changing cash scope."""
        from s1lab.rule_program import resolve_referent_and_execute
        from s1lab.scopes import compile_program_unified

        current = self.scopes[scope_id]
        workspace, prior = current.workspace, current.artifact
        remaining = set(range(len(workspace.corpus.chunks))) - prior.state.store_cids
        if not remaining:
            return current
        artifact = compile_program_unified(
            self.client, workspace, prior.state.question, current.facts, self.config,
            "deepseek_v41_1017", 0.0, None, prior_artifact=prior, seed_cids=sorted(remaining), question_id=scope_id,
        )
        workspace.register(scope_id, artifact)
        workspace.record_program_trace(scope_id, workspace.build_program_read_trace(artifact))
        artifact, _, _ = resolve_referent_and_execute(self.client, artifact, current.facts,
                                                     workspace=workspace, closure_cfg=self.config, question_id=scope_id)
        slots = publish_cash_quantities(workspace, artifact, scope_id, tuple(coordinates.values()))
        readout = read_workspace_cash(workspace, artifact, slots, timeout_ms=self.timeout_ms)
        current = replace(current, artifact=artifact, readout=readout)
        self.scopes[scope_id] = current
        return current


def publish_cash_quantities(workspace: Any, artifact: Any, owner: str, symbols: Sequence[str]) -> tuple[str, ...]:
    """Publish the batch, then re-evaluate any reads changed by sibling installation."""
    from s1lab.scopes import publish_artifact_derivations

    if artifact.state.corpus is not workspace.corpus:
        raise ValueError("Cash publication requires the current source workspace")
    publications = publish_artifact_derivations(workspace, artifact, owner, symbols=list(symbols))
    if {pub.symbol for pub in publications} != set(symbols):
        raise ValueError("Every requested cash coordinate needs a public derivation")
    batch = {pub.slot_key: pub.derivation_id for pub in publications}
    for pub in publications:
        change = pub.read_trace.validate(workspace.read_accessor)
        if change.valid:
            continue
        if any(entry.accessor_kind != "pub" or entry.accessor_key[0] not in batch
               for entry in change.changed_entries):
            raise ValueError(f"Cash derivation {pub.slot_key!r} needs source revision")
        refreshed, = publish_artifact_derivations(workspace, artifact, owner, symbols=[pub.symbol])
        if refreshed.derivation_id != batch[pub.slot_key]:
            raise ValueError(f"Cash publication {pub.slot_key!r} changed meaning during composition")
    slots = {pub.symbol: pub.slot_key for pub in publications}
    return tuple(slots[symbol] for symbol in symbols)


def read_workspace_cash(
    workspace: Any,
    artifact: Any,
    publication_slots: Sequence[str],
    *,
    timeout_ms: int,
) -> WorkspaceCashReadout:
    """Read the cash graph through S1's trace-validating linker and exact solver.

    Expose the derived USD quantities as existential readout coordinates. Each
    coordinate remains tied to its published expression and public guard. The
    proposition about the readout is separate from the quantities it reads.
    """
    from s1lab.bindings import resolve_source_value
    from s1lab.rule_program import link_program
    from s1lab.scopes import splice_published_derivations
    from s1lab.smt_eval import check_published_quantity_equivalence

    pubs = tuple(workspace.resolve_publication(key, strict=True) for key in publication_slots)
    if any(pub is None or pub.domain != "number" or pub.unit != "USD" for pub in pubs):
        raise ValueError("A cash readout requires a published numeric USD quantity for every leg")
    doc_ids = set(artifact.state.store_cids)
    written, _, new_cids = splice_published_derivations(workspace, {"quantities": []}, list(publication_slots))
    doc_ids.update(new_cids)
    state = replace(artifact.state, store_cids=doc_ids)
    seen = {quantity["id"] for quantity in written["quantities"]}
    used_names = "__semarb"
    while any(name.startswith(used_names) for name in seen):
        used_names += "_"
    cash_ids = tuple(f"{used_names}_amount_{i}" for i in range(len(pubs)))
    by_id = {q["id"]: q for q in written["quantities"]}
    cids = sorted({c for pub in pubs for c in (by_id[pub.symbol].get("chunk_ids") or doc_ids)})
    amounts = [{
        "id": cash_id, "domain": "number", "dimension": "currency", "unit": "USD",
        "record": f"USD settlement for {pub.slot_key}", "equals": pub.symbol, "chunk_ids": cids,
    } for pub, cash_id in zip(pubs, cash_ids, strict=True)]
    answer = f"{used_names}_cash_defined"
    comparison = {"id": answer, "domain": "bool", "unit": "", "chunk_ids": cids,
                  "equals": " and ".join(f"{pub.symbol} == {pub.symbol}" for pub in pubs)}
    observed = dict((artifact.last_result or {}).get("intervals") or {})
    # Source declarations are bound through the verified source spans of the
    # spliced program. Derived readout variables add no record observation.
    for slot in written["quantities"]:
        if "source" in slot:
            observed[slot["id"]] = resolve_source_value(slot, workspace.corpus, doc_ids)
    totality_lhs = {**written, "quantities": [*written["quantities"], comparison], "answer": answer}
    totality_rhs = {**totality_lhs, "quantities": [*written["quantities"], {**comparison, "equals": "True"}]}
    shared = {q["id"]: q["id"] for q in written["quantities"] if "equals" not in q or "record" in q}
    totality = check_published_quantity_equivalence(
        totality_lhs, observed, totality_rhs, observed, answer, answer, shared, solver_timeout_ms=timeout_ms,
    )
    linked = link_program({**totality_lhs, "quantities": [*totality_lhs["quantities"], *amounts]}, state)
    for slot in linked["raw_inputs"]:
        if "source" in slot:
            observed[slot["id"]] = resolve_source_value(slot, workspace.corpus, doc_ids)
    trace = workspace.new_trace_recorder()
    for pub in pubs:
        trace.read("pub", (pub.slot_key,))
        for entry in pub.read_trace.entries:
            trace.read(entry.accessor_kind, entry.accessor_key)
    return WorkspaceCashReadout(S1CashRelation(linked, observed, cash_ids), totality, pubs, trace.finish())
