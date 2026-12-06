"""Verify native fields with S1 decision models when a span alone is ambiguous."""

from __future__ import annotations

import json
from collections.abc import Iterator
from typing import Any


def _fields(value: Any, path: tuple[str, ...] = ()) -> Iterator[tuple[tuple[str, ...], Any]]:
    if isinstance(value, dict):
        if value.get("kind") in ("exact", "set", "interval", "affine", "distribution"):
            yield path, value
        for key, child in value.items():
            yield from _fields(child, (*path, key))
    elif isinstance(value, list):
        for index, child in enumerate(value):
            yield from _fields(child, (*path, str(index)))
    elif value is not None and type(value) is not bool:
        yield path, value


class StructuredRecordSpanBinder:
    """Use the S1 span binder and verify explicit structured fields on its residual."""

    def __init__(self, config: Any) -> None:
        from s1lab.span_binder import SpanEncoderBinder

        self.binder = SpanEncoderBinder(
            gliner_model=config.span_binder_model, verifier_model=config.selector_model,
            min_direct_prob=config.span_binder_min_prob,
        )

    def propose_spans(self, facts: str, slots: Any) -> Any:
        return self.binder.propose_spans(facts, slots)

    def bind_direct_slots(
        self, client: Any, facts: str, requests: list[dict[str, Any]], slots: dict[str, dict[str, Any]], **options: Any,
    ) -> Any:
        from s1lab.bindings import observation
        from s1lab.client import Req
        from s1lab.span_binder import parse_typed_literal

        verified, pending, stats = self.binder.bind_direct_slots(client, facts, requests, slots, **options)
        if not pending:
            return verified, pending, stats

        # The feed already supplies structured records. Field paths and
        # literals are proposals, with their original record line as support.
        fields = []
        for line_no, line in enumerate(facts.splitlines(), 1):
            try:
                row = json.loads(line)
            except ValueError:
                continue
            if isinstance(row, dict):
                fields.extend((line_no, line, path, value) for path, value in _fields(row))
        if not fields:
            return verified, pending, stats

        questions = {}
        candidates = {}
        for request in pending:
            key = request["id"]
            slot = slots[key]
            choices = {}
            criteria = {
                "unstated": "The record leaves this quantity unstated, including when it supplies only other quantities.",
                "different_reading": "The record gives information about this quantity that needs a different typed observation.",
            }
            units = {k: slot[k] for k in ("dimension", "unit") if k in slot}
            for line_no, line, path, raw in fields:
                if isinstance(raw, dict):
                    spec = {**raw, "spans": [line]}
                else:
                    value, valid = parse_typed_literal(str(raw), slot["domain"], slot.get("dimension"), slot.get("unit", ""))
                    if not valid:
                        continue
                    spec = {**units, "kind": "exact", "value": value, "spans": [line]}
                try:
                    bound = observation(slot, spec, facts, quantities=options.get("quantities"))
                except ValueError:
                    continue
                label = f"field_{len(choices)}"
                criteria[label] = (
                    f"Line {line_no}, field {json.dumps(path)} directly states this quantity as {json.dumps(raw)}."
                )
                choices[label] = bound
            questions[key] = {
                "type": "choice",
                "instructions": f"Which option describes the evidence in RECORD for {request['description']}?",
                "criteria": criteria,
            }
            candidates[key] = choices

        record = "\n".join(f"Line {idx}: {line}" for idx, line in enumerate(facts.splitlines(), 1))
        result, = client.ask_many([Req(
            model=self.binder.verifier_model, state=f"RECORD\n{record}", questions=questions,
            salt="structured_record_fields_v1",
        )])
        if not result.ok:
            raise RuntimeError(f"S1 record verification failed: {result.error}")
        stats["verify_calls"] += int(not result.cached)
        stats["verify_tokens"] += int(result.tokens)
        stats["verify_usd"] += float(result.cost)
        stats["verify_latency"] += float(result.latency)
        remaining = []
        for request in pending:
            key = request["id"]
            probabilities = result.answers[key]["probs"]
            label = max(probabilities, key=probabilities.__getitem__)
            if probabilities[label] < self.binder.min_direct_prob or label == "different_reading":
                remaining.append(request)
            elif label == "unstated":
                verified[key] = observation(slots[key], {"kind": "unknown", "spans": []}, facts)
                stats["direct_unstated"] += 1
            else:
                verified[key] = candidates[key][label]
                stats["direct_bound"] += 1
        stats["escalated"] = len(remaining)
        return verified, remaining, stats
