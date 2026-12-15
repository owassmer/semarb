"""Offline replay, privacy and exact download checks. No daemon or SSH required."""

import gzip
import hashlib
from http.client import HTTPConnection
import json
from pathlib import Path
import tempfile
import threading
import unittest
from urllib.parse import urlsplit

from workstation.__main__ import server
from workstation.checks.test_probe import sample_raw_frame
from workstation.observer import Session, observe
from workstation.probe import normalize_probe_frame


def replay(value, *, balances=False):
    session = Session()
    stop = threading.Event()
    stop.set()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "snapshot.json"
        path.write_text(json.dumps(value))
        observe(session, stop, snapshot=path, balances=balances)
    return session


class SnapshotTests(unittest.TestCase):
    def test_private_download_to_masked_replay(self):
        raw = sample_raw_frame()
        private = normalize_probe_frame(raw, balances=True)
        masked = normalize_probe_frame(raw)
        self.assertNotEqual(private["digest"], masked["digest"])
        self.assertEqual(masked["ring"]["writerNs"], 1797310896954070233)
        for data in (raw, private, dict(private, id=33, run="old", digest="obsolete")):
            session = replay(data)
            self.assertEqual(session.index()["phase"], "Snapshot")
            self.assertEqual(json.loads(gzip.decompress(session.get(1))), masked)
            self.assertEqual(session.index()["items"][0]["digest"], masked["digest"])
        # --balances can never recover private values from an already masked file.
        reopened = replay(masked, balances=True)
        self.assertEqual(json.loads(gzip.decompress(reopened.get(1))), masked)

    def test_nested_fields_in_decisions_and_diagnostic_copies(self):
        raw = sample_raw_frame()
        secret = "secret-account"
        amount = "412039/683"
        record = {"items": [{"account": secret, "cash": amount, "status": "held"}]}
        raw["decisions"][0]["decision"]["evidence"] = record
        raw["logs"]["audit"].append(json.dumps(record))
        raw["logs"]["capture"].append(f'ibkr failed 403: {{"account":"{secret}"')
        raw["logs"]["desk"].append(f"ERROR: Account={secret}")
        raw["logs"]["desk"].append(f"ERROR: cash={amount}")
        raw["pools"][-1]["now"]["cause"] = {"account_id": secret}
        raw["state"]["source"] = {"accountID": secret}
        private = normalize_probe_frame(raw, balances=True)
        self.assertNotIn(secret, json.dumps(private))
        self.assertIn(amount, json.dumps(private))
        # Imported projections have the same boundary even if edited externally.
        private["pools"][0]["account"] = secret
        private["audit"][0]["account"] = secret
        private["state"]["pendingOrders"][0]["account"] = secret
        private["logs"]["audit"].append(json.dumps(record))
        masked = json.loads(gzip.decompress(replay(private).get(1)))
        self.assertNotIn(secret, json.dumps(masked))
        self.assertNotIn(amount, json.dumps(masked))
        self.assertEqual(masked["pools"][0]["account"], hashlib.sha256(secret.encode()).hexdigest()[:8])
        self.assertEqual(json.loads(masked["logs"]["audit"][-1])["items"][0]["status"], "held")
        digest = masked.pop("digest")
        canonical = json.dumps(masked, sort_keys=True, separators=(",", ":")).encode()
        self.assertEqual(digest, hashlib.sha256(canonical).hexdigest())

    def test_sparse_and_malformed_files(self):
        empty = {"schema": 1, "at": 1797311900000, "host_metrics": {"loadavg": None}}
        self.assertEqual(replay(empty).index()["phase"], "Snapshot")
        frame = normalize_probe_frame(sample_raw_frame())
        for change in (
            {"at": 10**20},
            {"cut": "not a cut"},
            {"logs": {"desk": [None]}},
            {"decisions": [{}]},
            {"alerts": ["alert"]},
            {"audit": [None]},
            {"ring": "bad"},
            {"units": {}},
            {"pools": [{}]},
            {"hostMetrics": {"cpu_pct": "7"}},
            {"telemetry": {"ringHistory": [{"at": "yesterday"}]}},
        ):
            with self.subTest(change=change):
                index = replay(frame | change).index()
                self.assertEqual(index["phase"], "Invalid snapshot")
                self.assertEqual(index["newest"], 0)
                self.assertEqual(index["items"], [])

    def test_export_is_scoped_masked_and_does_not_change_private_sample(self):
        raw = sample_raw_frame()
        session = replay(raw, balances=True)
        before = session.get(1)
        http, url = server(session)
        origin = urlsplit(url)
        thread = threading.Thread(target=http.serve_forever, daemon=True)
        thread.start()
        self.addCleanup(thread.join)
        self.addCleanup(http.server_close)
        self.addCleanup(http.shutdown)

        def get(path, **headers):
            conn = HTTPConnection(origin.netloc, timeout=3)
            try:
                conn.request("GET", origin.path + path, headers=headers)
                response = conn.getresponse()
                return response.status, response.read()
            finally:
                conn.close()

        read = {"X-Workstation": "read"}
        self.assertEqual(get("export/1")[0], 404)
        self.assertEqual(get("export/1", Origin="https://example.invalid", **read)[0], 404)
        self.assertEqual(get("export/0", **read)[0], 410)
        code, data = get("export/1", **read)
        self.assertEqual(code, 200)
        self.assertEqual(json.loads(gzip.decompress(data)), normalize_probe_frame(raw))
        self.assertEqual(get("sample/1", **read), (200, before))
        self.assertTrue(json.loads(gzip.decompress(before))["balances"])


if __name__ == "__main__":
    unittest.main()
