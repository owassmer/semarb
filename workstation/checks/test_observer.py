"""Integration checks. They require the local, pinned recorder and never persist a decision."""

import gzip
from http.client import HTTPConnection
import json
from pathlib import Path
import tempfile
from dataclasses import replace
import subprocess
import threading
import unittest
from urllib.parse import urlsplit

from workstation.__main__ import document, server
from workstation.observer import Session, active_source, observe
from workstation.supervised import Source, journal, verify
from workstation.policy import PolicyLog, decision
from workstation.projection import pair, project, liquidity


class SelectorLog(unittest.TestCase):
    def test_missing_evidence_is_visible_without_inventing_an_economic_comparison(self):
        row = {"result": {"decision": "hold", "cut": 9, "reason": "no_current_window"},
               "comparisons": [], "reasons": {"no_current_window": 1}}
        status = decision(json.dumps(row))
        self.assertEqual(status["label"], "No current forecast")
        self.assertEqual(status["comparisons"], [])
        self.assertIsNone(status["admittedPrograms"])
        row["result"].update(reason="incomparable", admitted_programs=2)
        row["comparisons"] = [{"issue": 5, "decision_cut": 9, "evidence_cut": 4,
                               "diagnoses": {"positive_comparison_not_activated": 1}}]
        status = decision(json.dumps(row))
        self.assertEqual(status["label"], "Funding bases differ")
        self.assertEqual(status["admittedPrograms"], 2)
        self.assertEqual(status["comparisons"][0]["diagnoses"], row["comparisons"][0]["diagnoses"])

    def test_source_pin_and_reader_restart(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            source = Source(root / "release/desk", root / "tape", 11, 12, 13, False, "a"*64, "b"*64)
            log = PolicyLog(source)
            log.path = root / "operating.log"
            log.path.touch()
            log.identity = log.path.stat().st_ino
            row = json.dumps({
                "result": {"decision": "hold", "cut": 23},
                "comparisons": [{"issue": 21, "evidence_cut": 20, "decision_cut": 23,
                                 "reason": "no_prior_grade", "evaluations": 7}],
            })
            banner = f"capture=11 release=release tape={source.tape} sources="
            with log.path.open("a") as out:
                for pin in ("c"*64, source.sources):
                    print(banner + pin, "desk=13 dispatch=false", "POLICY " + row, sep="\n", file=out, flush=True)
                    result = log.read()
                    if pin != source.sources:
                        self.assertIsNone(result)
                self.assertEqual(result["comparisons"][0]["alternatives"], 7)
                self.assertEqual(result["comparisons"][0]["refused"], "no_prior_grade")
                print("desk=14 dispatch=false", file=out, flush=True)
                self.assertIsNone(log.read())


class LiveDesk(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        source = active_source()
        if source is None:
            raise RuntimeError("integration checks require an active local recorder")
        verify(source)
        cls.source = source
        with subprocess.Popen(
            source.shadow(),
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            env=source.env,
        ) as desk:
            timer = threading.Timer(90, desk.kill)
            timer.start()
            try:
                cls.line = desk.stdout.readline()
            finally:
                timer.cancel()
                desk.terminate()
        cls.data = project(cls.line)
        if active_source() != source:
            raise RuntimeError("supervisor changed during test")

    def test_supervisor(self):
        with self.assertRaises(ValueError):
            verify(replace(self.source, manifest="0" * 64))
        log = PolicyLog(self.source)
        observed = log.read()
        if observed:
            self.assertGreater(int(observed["cut"]), 0)
            self.assertNotIn('"source":', json.dumps(observed))
            if observed["baskets"]:
                screen = observed["baskets"]
                with log.path.open("rb") as stream:
                    original = next(
                        event
                        for line in stream
                        if line.startswith(b"POLICY ")
                        and (event := json.loads(line[7:]))["result"].get("cut")
                        == int(screen[0]["cut"])
                    )
                source_rows = [
                    a
                    for item in original["comparisons"]
                    for a in item.get("alternatives", [])
                ]
                self.assertEqual(len(screen), len(source_rows))
                for row, src in zip(screen, source_rows, strict=True):
                    if "native" in src:
                        self.assertEqual(
                            [a["amount"] for a in row["gross"]],
                            [a[1] for a in src["native"]["gross_by_asset"]],
                        )
                original["comparisons"][0]["decision_cut"] = int(screen[0]["cut"]) + 1
                with self.assertRaises(ValueError):
                    decision(json.dumps(original))
        with tempfile.TemporaryDirectory() as root:
            path = Path(root) / "receipt"
            result = subprocess.check_output(
                [self.source.desk, "execution", self.source.tape, "--out", path],
                env=self.source.env,
            )
            summary = json.loads(result)
            raw = path.read_bytes()
            receipt = journal(summary, raw)
            self.assertEqual(receipt["trades"], summary["trades"])
            self.assertEqual(len(receipt["accounts"]), len(json.loads(raw)["accounts"]))
            self.assertNotIn("pool", json.dumps(receipt))
            with self.assertRaises(ValueError):
                journal(summary, raw + b" ")
            with self.assertRaises(ValueError):
                journal(summary | {"cut": summary["cut"] + 1}, raw)

    def test_reconnect(self):
        session = Session()
        stop = threading.Event()
        ready = threading.Event()
        worker = threading.Thread(
            target=observe,
            args=(session, stop),
            kwargs={"current": lambda: active_source() if ready.is_set() else None},
        )
        worker.start()
        try:

            def wait_for(phase):
                for _ in range(900):
                    if session.index()["phase"] == phase:
                        return
                    stop.wait(0.1)
                self.fail(session.index()["phase"])

            wait_for("Supervisor unavailable")
            ready.set()
            wait_for("Following")
            first = json.loads(gzip.decompress(session.get(1)))
            self.assertLessEqual(int(first["execution"]["cut"]), int(first["cut"]))
            if first["selector"]:
                self.assertLessEqual(int(first["selector"]["cut"]), int(first["cut"]))
            ready.clear()
            wait_for("Supervisor unavailable")
            self.assertEqual(first, json.loads(gzip.decompress(session.get(1))))
        finally:
            stop.set()
            worker.join(5)
            self.assertFalse(worker.is_alive())

    def test_same_identity(self):
        result, source, digest = pair(self.line)
        self.assertEqual(self.data["digest"], digest)
        self.assertEqual(int(self.data["cut"]), result["cut"])
        self.assertEqual(len(self.data["levels"]), source["routes"]["length"])
        self.assertEqual(self.data["resourceCount"], source["resources"]["length"])
        self.assertEqual(len(self.data["orders"]), len(result["selected_orders"]))
        self.assertEqual(
            sum(o["count"] for o in self.data["obligations"]),
            len(result["obligations"]),
        )
        self.assertEqual(self.data["admitted"], result["admitted"])
        self.assertEqual(
            [d["lower"] for d in self.data["domains"]],
            [
                r["growth"]["lower"] if r["growth"] else None
                for r in result["native_currency_results"] or [result]
            ],
        )
        private = project(self.line, balances=True)
        self.assertEqual(len(self.data["pools"]), len(source["pools"]))
        self.assertTrue(
            self.data["pools"], "positive cash observation required for privacy test"
        )
        for n, pool in enumerate(self.data["pools"]):
            self.assertEqual(pool["values"], {})
            self.assertNotIn("account", pool)
            self.assertEqual(
                private["pools"][n]["values"]["total_cash"]["value"],
                source["pools"][n]["total_cash"],
            )
        self.assertNotIn("input_identity", self.data)
        self.assertNotIn("posting_ids", json.dumps(private))

    def test_reject_changed_receipts(self):
        full, pos = json.JSONDecoder().raw_decode(self.line.decode())
        receipt = self.line.decode()[pos:]

        def replace(obj):
            return (json.dumps(obj) + receipt).encode()

        self.assertEqual(project(replace(full)), self.data)
        with self.assertRaises(ValueError):
            project(self.line[:-1])
        with self.assertRaises(ValueError):
            project(replace(full | {"admitted": not full["admitted"]}))
        full["input_identity"]["evaluation_time"] = "0"
        with self.assertRaises(ValueError):
            project(replace(full))
        source = full["input_identity"]
        source["routes"]["length"] += 1
        with self.assertRaises(ValueError):
            liquidity(source)

    def test_review_cache(self):
        s = Session(1)
        s.publish("first", self.data)
        s.publish("first", self.data)
        self.assertEqual(s.serial, 1)
        with self.assertRaises(ValueError):
            s.publish("first", self.data | {"cut": "0"})
        with self.assertRaises(ValueError):
            s.publish("first", self.data | {"admitted": not self.data["admitted"]})
        s.status("Disconnected")
        self.assertEqual(s.index()["phase"], "Disconnected")
        self.assertEqual(json.loads(gzip.decompress(s.get(1))), self.data)
        s.publish("second", self.data)
        self.assertIsNone(s.get(1))
        self.assertEqual(s.index()["oldest"], 2)
        self.assertEqual(s.index(after=2)["items"], [])

    def test_local_transport(self):
        s = Session()
        s.publish("run", self.data)
        http, url = server(s)
        origin = urlsplit(url)
        t = threading.Thread(target=http.serve_forever, daemon=True)
        t.start()

        def request(path="", method="GET", **headers):
            conn = HTTPConnection(origin.netloc, timeout=3)
            try:
                conn.request(method, origin.path + path, headers=headers)
                response = conn.getresponse()
                return response.status, response.read()
            finally:
                conn.close()

        try:
            header = {"X-Workstation": "read"}
            self.assertEqual(request()[0], 200)
            self.assertEqual(request("sample/1")[0], 404)
            self.assertEqual(request("sample/1", Host="invalid", **header)[0], 404)
            self.assertEqual(
                request("sample/1", Origin="https://invalid.example", **header)[0], 404
            )
            self.assertEqual(request("sample/1", "POST", **header)[0], 501)
            self.assertEqual(request("sample/0", **header)[0], 410)
            code, body = request("sample/1", **header)
            self.assertEqual(code, 200)
            self.assertEqual(json.loads(gzip.decompress(body)), self.data)
            self.assertNotIn(b"R-0814", request()[1])
            self.assertIn(b"R-0814", request("lab")[1])
            self.assertNotIn(b"/dev/stdout", document(lab=True, connected=False))
        finally:
            http.shutdown()
            http.server_close()
            t.join()


if __name__ == "__main__":
    unittest.main()
