"""Selector diagnostics only. The execution journal, not stdout, establishes fills."""

import json
from pathlib import Path
import subprocess
from .projection import document, require, name_code


def identifier(key):
    namespace, code = key
    return dict(registry=bytes(namespace).hex(), code=name_code({"code": code}))


def alternative(row, cut):
    result = dict(index=row["index"], legs=row["legs"], refused=row.get("refused"))
    if "refused" in row:
        return result
    native = row["native"]
    require(native["cut"] == cut and len(row["legs"]) == len(native["orders"]))
    gross = [
        dict(**identifier(asset), amount=value)
        for asset, value in native["gross_by_asset"]
    ]
    orders = [
        dict(
            **identifier(o["listing"]),
            origin=o["origin"],
            buy=o["buy"],
            limit=o["limit"],
            quantity=o["quantity"],
            debit=o["gross_debit"],
            asset=identifier(o["asset"]),
            undisplayed=o["undisplayed"],
            book=str(o["book"]),
        )
        for o in native["orders"]
    ]
    return result | dict(
        gross=gross,
        orders=orders,
        scope=row["scope"],
        publicationRefusal=native.get("publication_refusal"),
    )


def decision(line):
    event = json.loads(line, object_pairs_hook=document)
    result = event["result"]
    if "durable_intents" in result:
        cut = result["observed_through"]
        label = "Reprice" if result.get("decision") == "reprice" else "Intent recorded"
    else:
        cut = result["cut"]
        label = {"hold": "No selection", "eligible": "Eligible", "recorded": "Recorded"}[
            result["decision"]
        ]
        if result["decision"] == "hold":
            label = {
                "no_current_window": "No current forecast",
                "incomparable": "Funding bases differ",
                "comparison_gap": "Comparison unresolved",
            }.get(result.get("reason"), label)
    require(type(cut) is int and cut > 0)
    comparisons = []
    baskets = []
    for item in event["comparisons"]:
        if "issue" not in item:
            continue
        require(
            item["decision_cut"] <= cut and item["evidence_cut"] <= item["decision_cut"]
        )
        for row in item.get("alternatives", []):
            baskets.append(
                alternative(row, item["decision_cut"])
                | dict(
                    issue=str(item["issue"]),
                    cut=str(item["decision_cut"]),
                    reason=item.get("refused"),
                )
            )
        reason = item.get("reason")
        refused = item.get("refused") if reason in (None, "assessed") else reason
        comparisons.append(
            dict(
                issue=str(item["issue"]),
                evidence=str(item["evidence_cut"]),
                cut=str(item["decision_cut"]),
                refused=refused,
                diagnoses=item.get("diagnoses", {}),
                alternatives=len(item["alternatives"])
                if "alternatives" in item
                else item.get("evaluations"),
            )
        )
    return dict(
        cut=str(cut), label=label, comparisons=comparisons, baskets=baskets,
        reasons=event.get("reasons", {}), admittedPrograms=result.get("admitted_programs"),
    )


class PolicyLog:
    """Only consume complete lines from this supervisor's actual output file."""

    def __init__(self, source):
        self.source = source
        self.path = None
        self.started = False
        self.offset = 0
        self.latest = None
        self.selector = None
        self.baskets = []

    def read(self):
        s = self.source
        if self.path is None:
            result = subprocess.run(
                ["/usr/sbin/lsof", "-a", "-p", str(s.supervisor), "-d", "1", "-Fn"],
                capture_output=True,
                text=True,
                timeout=3,
            )
            names = [
                Path(v[1:]) for v in result.stdout.splitlines() if v.startswith("n/")
            ]
            if (
                len(names) != 1
                or names[0].parent != s.desk.parent.parent
                or not names[0].is_file()
            ):
                return None
            self.path = names[0]
            self.identity = self.path.stat().st_ino
        if (
            self.path.stat().st_ino != self.identity
            or self.path.stat().st_size < self.offset
        ):
            return None
        with self.path.open("rb") as stream:
            stream.seek(self.offset)
            for line in iter(stream.readline, b""):
                if not line.endswith(b"\n"):
                    break
                self.offset = stream.tell()
                if line.startswith(b"capture="):
                    banner = f"capture={s.pid} release={s.desk.parent.name} tape={s.tape}"
                    if s.sources is not None:
                        banner += f" sources={s.sources}"
                    self.started = line == (banner + "\n").encode()
                    self.latest = self.selector = None
                    self.baskets = []
                elif self.started and line.startswith(b"desk="):
                    self.selector = int(line.split()[0][5:])
                    self.latest = None
                    self.baskets = []
                elif self.started and line.startswith(b"POLICY "):
                    self.latest = None
                    result = decision(line[7:])
                    if result["baskets"]:
                        self.baskets = result["baskets"]
                    # Keep the last actual screen even if a later expiration has no menu.
                    require(
                        all(int(b["cut"]) <= int(result["cut"]) for b in self.baskets)
                    )
                    self.latest = result | {
                        "previous": self.selector != s.selector,
                        "baskets": self.baskets,
                    }
        if self.selector == s.selector:
            return self.latest
        return None
