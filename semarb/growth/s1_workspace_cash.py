"""SemArb's cash readout of the existing S1-lab workspace interface."""

from __future__ import annotations

import json
from dataclasses import dataclass, replace
from typing import Any, Mapping, Sequence

from semarb.growth.s1_cash_projection import S1CashRelation
from semarb.growth.s1_record_observations import StructuredRecordSpanBinder
from semarb.universe.models import sha256_canonical


ListingIdentity = tuple[str, str]
CASH_COMPILER_MODEL = "deepseek_v41_fast"


class CashWorkspaceClient:
    """Give S1 its decision endpoint and its governing compiler endpoint."""

    def __init__(self, client: Any) -> None:
        self._client = client
        self.requests = {"decision": 0, "compiler": 0}

    def ask_many(self, requests: Any) -> Any:
        batch = tuple(requests)
        self.requests["decision"] += len(batch)
        return self._client.ask_many(batch)

    def ask_chat_json(self, model: str, system: str, prompt: str, **options: Any) -> Any:
        tag = options.get("tag")
        if model != CASH_COMPILER_MODEL or tag not in {"compile_program_v1", "compile_program_repair_v1"}:
            response_format = options.get("extra_body", {}).get("response_format", {})
            requested = response_format.get("json_schema", {}).get("schema", {}).get("required", ())
            raise ValueError(f"S1 needs a typed evidence read for {', '.join(requested) or tag!r}")
        self.requests["compiler"] += 1
        result = self._client.ask_chat_json(model, system, prompt, **options)
        if not result.ok:
            return result
        answer = result.answers["json"]
        if not isinstance(answer, dict):
            return result
        documents = {passage["cid"]: passage["document"] for passage in json.loads(prompt)["passages"]}
        quantities = []
        for quantity in answer.get("quantities") or ():
            source = quantity.get("source") if isinstance(quantity, dict) else None
            if isinstance(source, dict) and isinstance(source.get("name"), str) and source.get("chunk_id") in documents:
                # Only the cited document governs this lookup. The quote and
                # typed value still pass S1's native validation and linking.
                prefix = f'{documents[source["chunk_id"]]} '
                if not source["name"].startswith(prefix):
                    quantity = {**quantity, "source": {**source, "name": prefix + source["name"]}}
            quantities.append(quantity)
        if "quantities" in answer:
            answer = {**answer, "quantities": quantities}
            return replace(result, answers={**result.answers, "json": answer})
        return result


def cash_symbol(listing: ListingIdentity) -> str:
    return f"cash_{sha256_canonical(listing)[:16]}"


def cash_question(coordinates: Mapping[ListingIdentity, str]) -> str:
    """Give S1 a typed, venue-independent address for each requested cash amount."""
    return (
        "Publish the USD cash credited at settlement for one Yes position in each listing. "
        "Declare each of the following public numeric quantities using its exact identifier:\n"
        + "\n".join(f"{symbol} for listing {json.dumps(listing)}" for listing, symbol in coordinates.items())
        + "\nExpress these amounts from the governing sources with shared observations and all applicable settlement provisions. "
        "For each quantity, use a record declaration for its listing's directly reported final settlement credit "
        "and a governing derivation for its amount. The final credit is an observation of the same quantity. "
        "Trading quotes belong to the valuation evidence. "
        "The answer proposition is definedness of every requested quantity, expressed by comparing each amount to itself."
    )


@dataclass(frozen=True, slots=True)
class WorkspaceCashReadout:
    relation: S1CashRelation
    totality: Mapping[str, Any]
    publications: tuple[Any, ...]
    read_trace: Any
    credal_states: Mapping[str, Any]
    open_dependencies: tuple[Any, ...]
    omission_tail_by_publisher: Mapping[str, float]


class WorkspaceCashReader:
    """Read listing cash and its joint projections from one native workspace."""

    def __init__(self, client: Any, *, timeout_ms: int) -> None:
        from s1lab.closure import ClosureConfig
        from s1lab.pdf_ingest import ingest_corpus
        from s1lab.workspace import CorpusWorkspace

        self.client = CashWorkspaceClient(client)
        self.config = ClosureConfig(use_span_binder=True, use_semantic_hierarchy=False)
        self.span_binder = StructuredRecordSpanBinder(self.config)
        self.timeout_ms = timeout_ms
        self.workspace = CorpusWorkspace(ingest_corpus([], vlm_fallback=False))
        self.documents: dict[str, dict[str, str]] = {}
        self.records: dict[ListingIdentity, tuple[str, ...]] = {}
        self.publishers: dict[str, tuple[ListingIdentity, ...]] = {}
        self.coordinate_owners: dict[ListingIdentity, str] = {}
        self.readouts: dict[tuple[ListingIdentity, ...], WorkspaceCashReadout] = {}

    def observe(
        self, documents: Sequence[Mapping[str, str]], records: Mapping[ListingIdentity, tuple[str, ...]],
    ) -> None:
        """Advance native source and record dependencies independently of the books."""
        from s1lab.pdf_ingest import ingest_corpus
        from s1lab.rule_program import revise_workspace_on_corpus_update

        additions = {doc["doc_id"]: dict(doc) for doc in documents if doc != self.documents.get(doc["doc_id"])}
        changed = {key: rows for key, rows in records.items() if rows != self.records.get(key)}
        if not additions and not changed:
            return
        updated_records = self.records | changed
        facts_by_owner = {
            owner: self._facts(listings, updated_records) for owner, listings in self.publishers.items()
        }
        workspace = self.workspace
        opts = {"closure_cfg": self.config, "compiler_model": CASH_COMPILER_MODEL, "span_binder": self.span_binder}
        self.readouts.clear()
        if additions:
            updated_documents = self.documents | additions
            corpus = ingest_corpus(list(updated_documents.values()), vlm_fallback=False)
            revise_workspace_on_corpus_update(self.client, workspace, corpus, facts_by_owner, **opts)
            self.documents = updated_documents
        self.records = updated_records
        for owner, facts in facts_by_owner.items():
            if additions or changed.keys() & set(self.publishers[owner]):
                self._refresh(owner, facts)

    def _refresh(self, owner: str, facts: str) -> None:
        from s1lab.rule_program import resolve_referent_and_execute, revise_and_execute

        workspace = self.workspace
        artifact = workspace.programs[owner].artifact
        symbols = tuple(cash_symbol(key) for key in self.publishers[owner])
        opts = {"closure_cfg": self.config, "compiler_model": CASH_COMPILER_MODEL, "span_binder": self.span_binder,
                "workspace": workspace, "question_id": owner}
        if artifact.last_result is None:
            artifact, _, _ = resolve_referent_and_execute(self.client, artifact, facts, **opts)
        elif artifact.last_result["record"] != facts:
            artifact, _, _ = revise_and_execute(self.client, artifact, facts, **opts)
        elif all(workspace.resolve_publication(f"{owner}::{symbol}") for symbol in symbols):
            return
        publish_cash_quantities(workspace, artifact, owner, symbols)
        bindings = artifact.last_result["intervals"]
        shared = {key for key, value in bindings.items()
                  if key in workspace.quantities and value["kind"] != "unknown" and "source" not in value}
        if shared:
            self.readouts = {keys: readout for keys, readout in self.readouts.items()
                             if shared.isdisjoint(slot["id"] for slot in readout.relation.program["raw_inputs"])}

    @staticmethod
    def _facts(listings: Sequence[ListingIdentity], records: Mapping[ListingIdentity, tuple[str, ...]]) -> str:
        return "\n".join(dict.fromkeys(row for listing in listings for row in records.get(listing, ())))

    def read(self, listings: Sequence[ListingIdentity]) -> WorkspaceCashReadout:
        """Compose published cash coordinates and compile only uncovered coordinates."""
        from s1lab.rule_program import build_compiled_program

        keys = tuple(listings)
        if not keys or len(keys) != len(set(keys)):
            raise ValueError("A cash read requires distinct listing identities")
        workspace = self.workspace
        cached = self.readouts.get(keys)
        if cached is not None and cached.read_trace.validate(workspace.read_accessor).valid:
            return cached
        missing = {key: cash_symbol(key) for key in keys if key not in self.coordinate_owners}
        if missing:
            owner = f"cash:{sha256_canonical(sorted(missing))}"
            facts = self._facts(tuple(missing), self.records)
            opts = {"closure_cfg": self.config, "compiler_model": CASH_COMPILER_MODEL,
                    "workspace": workspace, "question_id": owner}
            artifact = build_compiled_program(
                self.client, workspace.corpus, facts, cash_question(missing), **opts,
            )
            defined = {q["id"] for q in (artifact.written_program or {}).get("quantities", ())}
            if absent := set(missing.values()) - defined:
                raise ValueError(f"S1 needs a governing derivation for {', '.join(sorted(absent))}")
            self.publishers[owner] = tuple(missing)
            self.coordinate_owners.update(dict.fromkeys(missing, owner))
        for owner in dict.fromkeys(self.coordinate_owners[key] for key in keys):
            self._refresh(owner, self._facts(self.publishers[owner], self.records))
        slots = tuple(f"{self.coordinate_owners[key]}::{cash_symbol(key)}" for key in keys)
        current_records = {
            owner: artifact for owner, listings in self.publishers.items()
            if (artifact := workspace.programs[owner].artifact).last_result is not None
            and artifact.last_result["record"] == self._facts(listings, self.records)
        }
        readout = read_workspace_cash(workspace, slots, current_records, timeout_ms=self.timeout_ms)
        self.readouts[keys] = readout
        return readout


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
    publication_slots: Sequence[str],
    current_records: Mapping[str, Any],
    *,
    timeout_ms: int,
) -> WorkspaceCashReadout:
    """Read the cash graph through S1's trace-validating linker and exact solver.

    Expose the derived USD quantities as existential readout coordinates. Each
    coordinate remains tied to its published expression and public guard. The
    proposition about the readout is separate from the quantities it reads.
    """
    from s1lab.bindings import intersect_observations, resolve_source_value
    from s1lab.closure import ClosureState
    from s1lab.rule_program import link_program
    from s1lab.scopes import splice_published_derivations
    from s1lab.smt_eval import check_published_quantity_equivalence

    pubs = tuple(workspace.resolve_publication(key, strict=True) for key in publication_slots)
    if any(pub is None or pub.domain != "number" or pub.unit != "USD" for pub in pubs):
        raise ValueError("A cash readout requires a published numeric USD quantity for every leg")
    dependencies = {pub.slot_key: pub for pub in pubs}
    pending = list(pubs)
    while pending:
        publication = pending.pop()
        for entry in publication.read_trace.entries:
            if entry.accessor_kind == "pub" and entry.accessor_key[0] not in dependencies:
                if dependency := workspace.resolve_publication(entry.accessor_key[0]):
                    dependencies[dependency.slot_key] = dependency
                    pending.append(dependency)
    owners = {pub.publisher_qid: current_records[pub.publisher_qid] for pub in dependencies.values()}
    written, _, doc_ids = splice_published_derivations(workspace, {"quantities": []}, list(publication_slots))
    doc_ids.update(c for artifact in owners.values() for c in artifact.state.store_cids)
    state = ClosureState(workspace.corpus, "", "Joint settlement cash", store_cids=doc_ids)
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
    observed = {}
    record_owners = {}
    # A shared primitive sees the intersection of the contributing records.
    # The original observation and its law remain in the native owner state.
    for slot in written["quantities"]:
        key = slot["id"]
        if "source" in slot:
            observed[key] = resolve_source_value(slot, workspace.corpus, doc_ids)
            continue
        readings = []
        available = current_records if key in workspace.quantities else owners
        for owner, artifact in available.items():
            if reading := ((artifact.last_result or {}).get("intervals") or {}).get(key):
                if reading["kind"] != "unknown":
                    record_owners[owner] = artifact
                    if reading not in readings:
                        readings.append(reading)
        if readings:
            observed[key] = readings[0] if len(readings) == 1 else intersect_observations(slot["domain"], readings)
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
    for owner in record_owners.keys() - owners.keys():
        if owner in workspace.program_traces:
            for entry in workspace.program_traces[owner].entries:
                trace.read(entry.accessor_kind, entry.accessor_key)
    owners.update(record_owners)
    return WorkspaceCashReadout(
        S1CashRelation(linked, observed, cash_ids), totality, pubs, trace.finish(),
        {owner: workspace.credal_states[owner] for owner in owners if owner in workspace.credal_states},
        tuple(dep for artifact in owners.values() for dep in artifact.program.get("open_dependencies", ())),
        {owner: artifact.state.omission_tail_bound for owner, artifact in owners.items()},
    )
