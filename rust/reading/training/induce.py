"""Replay and grade the native program teacher/student on archived disclosures.

From the directory relative to which layer paths resolve:
    python induce.py BINARY TRAIN.jsonl TEST.jsonl NEW_DIRECTORY [GRAMMAR]
                     [--grammar-source ADDITIONAL.terms] ...

TRAIN and TEST have one row per disclosure: {layer,digest,trials:[{history,
amount}]}. Quantities are rational strings, null means an inactive flow,
not a missing label. A row with no usable exercises has trials: [].
"""

import argparse
import hashlib
import json
import subprocess
import time
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from urllib.parse import urlsplit


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path):
    records = {}
    for line in path.read_text().splitlines():
        row = json.loads(line)
        key = row["digest"]
        if key in records or digest(Path(row["layer"])) != key:
            raise ValueError(f"duplicate or changed declaration: {row['layer']}")
        records[key] = row
    return records


@dataclass(frozen=True)
class Disclosure:
    path: Path
    start: int
    received: int
    raw: str
    layer: str
    terms: str
    terms_start: int
    urls: frozenset

    @classmethod
    def read(cls, path):
        path = path.resolve()
        receipt = json.loads(path.with_suffix(".receipt").read_bytes())
        html = path.with_suffix(".html").read_bytes()
        raw = hashlib.sha256(html).hexdigest()
        start, received = receipt["start"], receipt["received"]
        if raw != receipt["sha256"] or len(html) != receipt["bytes"] or not 0 < start <= received:
            raise ValueError(f"invalid disclosure receipt: {path}")
        layer = path.with_suffix(".layer").read_bytes()
        terms = path.read_bytes()
        offset = 0
        if path.suffix == ".terms":
            grade = path.with_suffix(".grade").read_bytes()
            if not layer.endswith(terms + grade):
                raise ValueError(f"changed declaration split: {path}")
            offset = len(layer) - len(terms) - len(grade)
        elif path.suffix != ".layer":
            raise ValueError(f"unbound disclosure layer: {path}")
        return cls(
            path, start, received, raw, hashlib.sha256(layer).hexdigest(),
            hashlib.sha256(terms).hexdigest(), offset, frozenset([receipt["url"], receipt["final"]]),
        )

    def identities(self):
        yield self.raw
        yield self.layer
        yield self.terms
        for url in self.urls:
            yield url
            # EDGAR redirects may change CIK padding and a single accession
            # may contain multiple documents.
            parts = urlsplit(url).path.split("/")
            if parts[1:4] == ["Archives", "edgar", "data"] and len(parts) >= 7:
                yield ("accession", parts[5])

    def check_spans(self, rows):
        terms = self.path.read_bytes()
        if self.path.suffix != ".terms" or hashlib.sha256(terms).hexdigest() != self.terms:
            raise ValueError(f"missing or changed declaration split: {self.path}")
        for row in rows:
            text = row["text"].encode()
            start = row["offset"] - self.terms_start
            if (
                row["url"] not in self.urls
                or row["layer"] != self.layer
                or hashlib.sha256(text).hexdigest() != row["digest"]
                or start < 0
                or terms[start:start + len(text)] != text
            ):
                raise ValueError(f"unbound grammar supervision: {self.path} at {row['offset']}")


def supervision(teaching, targets, grammar, extra, bound_ns):
    """Identify shared filings, including ungraded disclosures and redirects."""
    def population(rows):
        result = []
        for key, row in rows.items():
            source = Disclosure.read(Path(row["layer"]))
            if source.terms != key or (source.path.suffix == ".layer" and row["trials"]):
                raise ValueError(f"invalid evaluation or teaching layer: {source.path}")
            result.append(source)
        return result

    train = population(teaching)
    test = population(targets)
    evaluation = defaultdict(set)
    for source in test:
        for identity in source.identities():
            evaluation[identity].add(source.terms)
    if any(key in evaluation for source in train for key in source.identities()):
        raise ValueError("student training and evaluation filings overlap")
    sources = {source.raw: source for source in train + test}
    for path in extra:
        source = Disclosure.read(path)
        if sources.setdefault(source.raw, source) != source:
            raise ValueError(f"competing grammar disclosure receipts: {path}")
    fragments = defaultdict(list)
    for line in grammar.read_bytes().splitlines():
        row = json.loads(line)
        if row["raw"] not in sources:
            raise ValueError(f"missing grammar disclosure for {row['url']}")
        fragments[sources[row["raw"]]].append(row)
    overlap = []
    for source, rows in fragments.items():
        source.check_spans(rows)
        shared = {k for identity in source.identities() for k in evaluation.get(identity, ())}
        for key in sorted(shared):
            overlap.append(dict(
                sha256=source.raw, evaluation_digest=key,
                fragments=len(rows), graded=bool(targets[key]["trials"]),
            ))
    first = min(source.start for source in test)
    last = max(source.received for source in fragments)
    return dict(
        grammar_fragments=sum(map(len, fragments.values())),
        grammar_sources=len(fragments),
        evaluation_overlap=overlap,
        first_request_ns=first,
        last_grammar_source_ns=last,
        last_student_source_ns=max(s.received for s in train),
        grammar_sources_before_requests=last < first,
        run_bound_before_requests=bound_ns < first,
    )


def decode(value):
    if value is None:
        return None
    negative, numerator, denominator = value

    def mag(words):
        return sum(n << (64 * i) for i, n in enumerate(words))

    return Fraction(-1 if negative else 1) * Fraction(mag(numerator), mag(denominator))


def grade(targets, results):
    if targets.keys() != results.keys():
        raise ValueError("incomplete or foreign evaluation population")
    totals = Counter(
        layers=len(targets), tables=0, without_labels=0, tied=0, no_candidate=0,
        whole=0, wrong=0, proposed=0, proposed_whole=0, compared=0, equal=0, examples=0,
    )
    for key, task in targets.items():
        labels = [
            None if t["amount"] is None else Fraction(t["amount"]) for t in task["trials"]
        ]
        if not labels:
            totals["without_labels"] += 1
            continue
        totals.update(tables=1, examples=len(labels))
        candidates = results[key]["candidates"]
        if not candidates:
            totals["no_candidate"] += 1
            continue
        if len(candidates) > 1 and candidates[0]["score"] == candidates[1]["score"]:
            totals["tied"] += 1
            continue
        top = candidates[0]
        outputs = list(map(decode, top["values"]))
        matches = sum(x == y for x, y in zip(labels, outputs, strict=True))
        totals.update(compared=len(outputs), equal=matches)
        totals["whole" if labels == outputs else "wrong"] += 1
        if top["program"] is not None:
            totals.update(proposed=1, proposed_whole=int(labels == outputs))
    return dict(totals)


def run(binary, train, test, dest, grammar, grammar_source=()):
    binary_sha = digest(binary)
    train_sha = digest(train)
    teaching = load(train)
    dest.mkdir(parents=True, exist_ok=False)
    model = dest / "student.json"
    fit = dest / "fit.jsonl"
    result = subprocess.run(
        [binary, "fit", train, model, "6", fit], check=True, text=True, stdout=subprocess.PIPE
    )
    if result.stdout.strip() != digest(model) or teaching.keys() != load(fit).keys():
        raise ValueError("changed model or training population")
    binding = dict(model=digest(model), train=train_sha, binary=binary_sha)
    if grammar:
        pinned = dest / "grammar.jsonl"
        pinned.write_bytes(grammar.read_bytes())
        binding["grammar"] = digest(pinned)
    if digest(binary) != binary_sha or digest(train) != train_sha:
        raise ValueError("changed reader or training input")
    # Bind the actual bytes before opening test inputs. An older source
    # receipt cannot establish when a model or annotation was frozen.
    binding["bound_ns"] = time.time_ns()
    with (dest / "binding.json").open("x") as out:
        print(json.dumps(binding, sort_keys=True), file=out)
    test_sha = digest(test)
    targets = load(test)
    if teaching.keys() & targets.keys():
        raise ValueError("training and evaluation sources overlap")
    inputs = dest / "inputs.jsonl"
    with inputs.open("x") as out:
        for key, row in targets.items():
            query = dict(layer=row["layer"], digest=key, inputs=[t["history"] for t in row["trials"]])
            print(json.dumps(query), file=out)
    data = dict(binding, test=test_sha, evaluation="retrospective")
    if grammar:
        data["supervision"] = supervision(teaching, targets, pinned, grammar_source, binding["bound_ns"])
    modes = [("student", [])]
    if grammar:
        modes.append(("composition", [pinned]))
    for name, args in modes:
        trace = dest / (name + ".jsonl")
        subprocess.run([binary, "read", inputs, model, data["model"], trace, *args], check=True)
        data[name] = grade(targets, load(trace))
        data[name]["trace"] = digest(trace)
    if digest(binary) != binary_sha or digest(test) != test_sha or digest(model) != binding["model"]:
        raise ValueError("changed reader, evaluation set or student during inference")
    if grammar and digest(pinned) != binding["grammar"]:
        raise ValueError("changed grammar during inference")
    return data


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for item in ["binary", "train", "test", "dest"]:
        parser.add_argument(item, type=Path)
    parser.add_argument("grammar", type=Path, nargs="?")
    parser.add_argument("--grammar-source", type=Path, action="append", default=[])
    print(json.dumps(run(**vars(parser.parse_args())), indent=2))
