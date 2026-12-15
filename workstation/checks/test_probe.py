"""Positive and adversarial controls for Ashburn probe-2 telemetry, redaction, and transport."""

from __future__ import annotations

import gzip
from http.client import HTTPConnection
import json
from pathlib import Path
import struct
import tempfile
import threading
import unittest
from urllib.parse import urlsplit

from workstation.__main__ import document, server
from workstation.observer import Session, load_snapshot
from workstation.probe import (
    SEMRING_MAGIC,
    classify_refusal,
    humanize_cause,
    normalize_probe_frame,
    parse_semring2_header,
    parse_thread_cpus,
)


def sample_raw_frame() -> dict:
    return {
        "schema": 1,
        "at": 1797311900000,
        "host": "probe-2",
        "release": {
            "current": "8e530655ac036cc82f912d0ebc0a955e08240db1",
            "decide": "8e530655ac036cc82f912d0ebc0a955e08240db1",
            "release_sha256": "a" * 64,
            "sources_sha256": "b" * 64,
            "tape": "/data/operating/tape-20261215T0501Z",
            "disk_floor_bytes": 10737418240,
            "ops_carry": 100000,
            "thread_cpus": "applier=0,12;custody=4,16;*=5-7,17-19",
            "mandate_configured": True,
            "capture_meta": {"folded_ms": 16},
            "tape_stats": {"ledgers": 131, "segments": 28, "bytes": 950_000_000},
        },
        "mandate": {
            "said": "full bankroll authorized.",
            "at": "2026-12-13T22:34Z",
            "given_in": "Pi session",
            "acting": ["ibkr", "kalshi", "polymarket-us", "coinbase"],
            "tape": "/data/operating/tape-20261215T0501Z",
            "tape_sha256": "c" * 64,
        },
        "sources": {
            "public": ["kalshi", "polymarket-us", "coinbase", "ibkr", "deribit", "cme", "cloudflare_ntp"],
            "signed": [
                {"origin": "kalshi", "id_env": "K_ID", "key_env": "K_KEY"},
                {"origin": "polymarket-us", "id_env": "P_ID", "key_env": "P_KEY"},
                {"origin": "coinbase", "id_env": "C_ID", "key_env": "C_KEY"},
            ],
            "broker": {"origin": "ibkr", "gateway": "127.0.0.1:4001", "client": 8720},
            "hosts": {"kalshi": "external-api.kalshi.com"},
        },
        "ring": {
            "capacity": 1073741824,
            "writer_ns": 1797310896954070233,
            "head": 27505518128,
            "next": 31616503,
            "wake": 31616503,
            "tail": 26431776464,
            "tail_seq": 30000000,
            "front": 27505518128,
            "preamble": 256,
            "events_per_sec": 29850.5,
            "bytes_per_sec": 25_000_000.0,
        },
        "catalog": {
            "receipt": 21099999,
            "stamp_ns": 1797311380092543777,
            "folded_ns": 1797311848242198443,
        },
        "recorder": {
            "last_ledger": "ledger_00000131.zst",
            "last_segment": "seg_00000007.zst",
            "archived_count": 139,
        },
        "units": [
            {
                "Id": "semarb-capture.service",
                "Description": "SemArb capture",
                "ActiveState": "active",
                "SubState": "running",
                "NRestarts": "0",
                "ExecMainPID": "197086",
                "MemoryCurrent": "15638196224",
                "MemoryMax": "154618822656",
                "OOMScoreAdjust": "-900",
                "proc": {"pcpu": 552.0, "rss_kb": 15271676, "etimes": 915},
            },
            {
                "Id": "semarb-desk.service",
                "Description": "SemArb desk decisions",
                "ActiveState": "activating",
                "SubState": "auto-restart",
                "NRestarts": "50",
                "ExecMainPID": "0",
                "OOMScoreAdjust": "900",
            },
            {
                "Id": "semarb-checkpoint.service",
                "Description": "SemArb ops store checkpoint",
                "ActiveState": "failed",
                "SubState": "failed",
                "NRestarts": "0",
                "ExecMainPID": "0",
            },
        ],
        "host_metrics": {
            "ncpu": 24,
            "cpu_pct": 38.4,
            "loadavg": [7.1, 6.8, 6.2],
            "mem_total_bytes": 171_798_691_840,
            "mem_avail_bytes": 120_000_000_000,
            "disks": {
                "data": {"total_bytes": 500 * 1024**3, "avail_bytes": 320 * 1024**3, "used_bytes": 180 * 1024**3}
            },
        },
        "pools": [
            {
                "origin": "polymarket-us",
                "account_sha256_prefix": "815de66a",
                "asset": "USD",
                "cut": 28517,
                "figures": {"cause": None, "funding": {"funds": "655183/5000"}},
                "now": {"cause": None, "conservation": "established", "fundable": True, "funding": "funds"},
            },
            {
                "origin": "kalshi",
                "account_sha256_prefix": "ccf02d18",
                "asset": "USD",
                "cut": 253,
                "figures": {"cause": None, "funding": {"funds": "204919/10000"}},
                "now": {"cause": None, "conservation": "established", "fundable": True, "funding": "funds"},
            },
            {
                "origin": "coinbase",
                "account_sha256_prefix": "da985d1f",
                "asset": "USDC",
                "cut": 895878,
                "figures": {"cause": None, "funding": {"funds": "104827161/1000000"}},
                "now": {"cause": None, "conservation": "established", "fundable": True, "funding": "funds"},
            },
            {
                "origin": "ibkr",
                "account": "U30490765",  # adversarial raw account ID that must be hashed away
                "asset": "USD",
                "cut": 29585236,
                "figures": {"cause": {"statements_since_custody": 0}, "funding": {"funds": "59"}},
                "now": {
                    "cause": {"no_opening": {"unplaced": []}},
                    "conservation": {"rejected": "IncompleteHistory"},
                    "fundable": False,
                    "funding": {"invalid": "ConservationRefused"},
                },
            },
        ],
        "deferred_pins": {"kalshi": 1204},
        "decisions": [
            {
                "decision": {
                    "acts": [{"column": 60552, "hold": "0", "kind": "PassiveQuote", "units": "48420"}],
                    "at_ns": "1797310900241137675",
                    "authorizations": [
                        {
                            "alternative": 60552,
                            "client_order_id": "69d769780e7455e8acdbf062055ad29d",
                            "cut": 57421,
                            "expires_monotonic_ns": 15738136937711,
                            "request_sha256": "d" * 64,
                        }
                    ],
                    "cash": "303057/2000",
                    "chain": "e" * 64,
                    "chosen": {"lower": "1/10000", "upper": "1/5"},
                    "columns_total": 78528,
                    "credal_rows": 64290,
                    "cut": 57421,
                    "economics": {
                        "entries_by_venue": {"polymarket-us": 1},
                        "latest_declared_reuse_seconds": "65536",
                        "new_reserve_usd": "32759/1000",
                        "priced_by_engine": {"cf benchmarks": 39, "coinbase lead": 39, "options surface": 39},
                        "priced_incentive_orders": 45,
                        "selected": [
                            {
                                "column": 60552,
                                "credit_due_seconds": "65536",
                                "exposure_seconds": "65536",
                                "filled_release_seconds": "65536",
                                "legs": [
                                    {
                                        "buys_listing": False,
                                        "closing": False,
                                        "limit": "49/50",
                                        "listing": "tac-oscars-nom-bstact-2027-01-21-andsco",
                                        "origin": "polymarket-us",
                                        "quantity": "2421/5",
                                    }
                                ],
                            }
                        ],
                    },
                    "fill_laws": {"kinds_counted": 0, "laws": 0, "unmeasured_orders": 0},
                    "menu": "f" * 64,
                    "observation": {"laws": 0, "series": 0},
                    "orders": ["69d769780e7455e8acdbf062055ad29d"],
                    "portfolio_upper": "129764752/1752085",
                    "precision": "1/15152850",
                    "refusals": {
                        "book: no funded pool at its origin (ibkr)": 7,
                        "fill law: measured whole-fill floor is zero": 15038,
                        "submission refused: deadline_expired": 4,
                    },
                    "rewards": {"kinds_counted": 6, "laws": 90, "programs": 28558},
                    "rounds": 1,
                    "same_law_lower": "1/100000",
                    "scopes": 7317,
                    "search_interrupted": False,
                    "sleeves": {"halted": [], "open_lots": 0, "pending_orders": 0},
                    "system_one": {"claims": 2063, "credal_laws": 64282, "census": {"listings": 4571, "readings": 2063}},
                    "tier": "credal_growth",
                    "zstar": {"laws": 0},
                },
                "recorded": {"Ok": "recorded:835144"},
                "sent": [{"id": "69d769780e7455e8acdbf062055ad29d", "reply": {"Err": "submission refused: deadline_expired"}}],
                "timing": {
                    "columns": 78528,
                    "credal": 1.162,
                    "decide": 0.0,
                    "menu_stages": {"books": 0.649, "coupling": 0.008, "inventory": 0.483, "scopes": 0.864},
                    "menus": 2.209,
                    "scopes_kept": 7317,
                    "searches": 9.148,
                },
            }
        ],
        "state": {
            "schema": 3,
            "digest": "0" * 64,
            "fills_count": 0,
            "rewards": [{"origin": "polymarket-us", "buy": False, "octave": 0, "tail_price": False, "spread_tier": 0, "first": 3, "windows": 51, "filled": 3, "retained": 3093167}],
            "sleeves": {},
            "pending_orders": [
                {
                    "client_order_id": "69d769780e7455e8acdbf062055ad29d",
                    "origin": "polymarket-us",
                    "account": "88ec5d67-7b23-4980-a70b-9962d986ff31",
                    "listing": "tac-oscars-nom",
                    "sleeve": "LipQuoting",
                    "is_buy": False,
                    "is_short_leg": True,
                    "remaining_qty": 484.2,
                    "limit": 0.98,
                    "predicted_return": 0.0011,
                }
            ],
        },
        "audit": [
            {
                "account": "U30490765",
                "client_order_id": "fc-rest-1",
                "intent": 2555488,
                "origin": "ibkr",
                "reason": None,
                "verdict": "supported",
            },
            {
                "account": "88ec5d67-7b23-4980-a70b-9962d986ff31",
                "client_order_id": "14eb681f",
                "intent": 148811,
                "origin": "polymarket-us",
                "reason": "chain mismatch",
                "verdict": "supported",
            },
        ],
        "logs": {
            "desk": ["decide: no compatible store at 0"],
            "capture": ["capture: governing root cme/rulebook blocked: HTTP 403"],
            "checkpoint": ["ERR: checkpoint failed"],
            "audit": ['{"account":"U30490765","client_order_id":"fc-rest-1","verdict":"supported"}'],
        },
    }


class ProbeTelemetryTests(unittest.TestCase):
    def test_semring2_header_positive_and_adversarial(self):
        good = SEMRING_MAGIC + struct.pack(
            "<10Q", 1073741824, 1797310896954070233, 126466012, 27505518128, 31616503, 31616503, 26431776464, 30000000, 27505518128, 256
        )
        parsed = parse_semring2_header(good)
        self.assertEqual(parsed["next"], 31616503)
        self.assertEqual(parsed["capacity"], 1073741824)
        self.assertEqual(parsed["head"] - parsed["tail"], 1073741664)

        with self.assertRaises(ValueError):
            parse_semring2_header(good[:-1])
        with self.assertRaises(ValueError):
            parse_semring2_header(b"BADMAGIC" + good[8:])
        # Odd seqlock indicates concurrent writer mutation -> must reject torn read.
        torn = SEMRING_MAGIC + struct.pack("<10Q", 4096, 1, 13, 0, 1, 1, 0, 0, 0, 0)
        with self.assertRaises(ValueError):
            parse_semring2_header(torn)
        bad_cap = SEMRING_MAGIC + struct.pack("<10Q", 100, 1, 2, 0, 1, 1, 0, 0, 0, 0)
        with self.assertRaises(ValueError):
            parse_semring2_header(bad_cap)

    def test_exact_bankroll_and_privacy_boundaries(self):
        raw = sample_raw_frame()
        redacted = normalize_probe_frame(raw, balances=False)
        blob_redacted = json.dumps(redacted)
        # Never leak raw account IDs or private balances in default redacted mode.
        self.assertNotIn("U30490765", blob_redacted)
        self.assertNotIn("88ec5d67-7b23-4980-a70b-9962d986ff31", blob_redacted)
        self.assertNotIn("655183/5000", blob_redacted)
        self.assertNotIn("303057/2000", blob_redacted)
        self.assertIsNone(redacted["bankroll"]["usdFundable"])
        self.assertTrue(all(p["funds"] is None for p in redacted["pools"]))
        self.assertIsNone(redacted["decisions"][0]["cash"])

        # With --balances: exact USD sum excludes USDC and excludes non-fundable IBKR $59!
        # PMUS 655183/5000 + Kalshi 204919/10000 = 1515285/10000 = 303057/2000 ($151.5285).
        priv = normalize_probe_frame(raw, balances=True)
        blob_priv = json.dumps(priv)
        self.assertNotIn("U30490765", blob_priv)
        self.assertNotIn("88ec5d67-7b23-4980-a70b-9962d986ff31", blob_priv)
        self.assertEqual(priv["bankroll"]["usdFundable"], "303057/2000")
        self.assertEqual(priv["bankroll"]["usdFundablePools"], 2)
        self.assertEqual(priv["decisions"][0]["cash"], "303057/2000")

    def test_refusal_classification_and_alerts(self):
        self.assertEqual(classify_refusal("book: no funded pool at its origin (ibkr)"), "input")
        self.assertEqual(classify_refusal("fill law: measured whole-fill floor is zero"), "economic")
        self.assertEqual(classify_refusal("submission refused: deadline_expired"), "block")

        norm = normalize_probe_frame(sample_raw_frame(), balances=False)
        codes = [a["code"] for a in norm["alerts"]]
        self.assertIn("desk_loop", codes)
        self.assertIn("sent_refused", codes)
        self.assertIn("pools_unfundable", codes)
        self.assertIn("catalog_lag", codes)
        self.assertIn("checkpoint_failed", codes)
        self.assertIn("audit_mismatch", codes)
        self.assertIn("feed_403_cme", codes)
        # Critical alerts must sort strictly ahead of warnings and info.
        sevs = [a["severity"] for a in norm["alerts"]]
        order = {"critical": 0, "warn": 1, "info": 2}
        self.assertEqual(sevs, sorted(sevs, key=lambda x: order[x]))

    def test_thread_cpu_parsing_and_humanize_cause(self):
        parsed = parse_thread_cpus("applier=0,12;ops=2-3,14-15;*=5-7,17-19")
        self.assertEqual(parsed[0]["cpus"], [0, 12])
        self.assertEqual(parsed[1]["cpus"], [2, 3, 14, 15])
        self.assertEqual(parsed[2]["cpus"], [5, 6, 7, 17, 18, 19])
        self.assertEqual(
            humanize_cause({"no_opening": {"unplaced": []}}),
            "Missing inception opening statement (0 unplaced)",
        )
        self.assertEqual(
            humanize_cause({"statements_since_custody": 0}),
            "0 statements since custody",
        )
        raw = sample_raw_frame()
        raw["units"].append(
            {
                "Id": "semarb-archive.service",
                "Description": "Archive segments",
                "Type": "oneshot",
                "Result": "success",
                "ActiveState": "inactive",
                "SubState": "dead",
                "NRestarts": "0",
                "ExecMainPID": "0",
            }
        )
        norm = normalize_probe_frame(raw, balances=False)
        arch = next(u for u in norm["units"] if u["short"] == "archive")
        self.assertEqual(arch["unitType"], "oneshot")
        self.assertEqual(arch["unitResult"], "success")
        ibkr_pool = next(p for p in norm["pools"] if p["origin"] == "ibkr")
        self.assertIn("Missing inception opening statement", ibkr_pool["causeSummary"])

    def test_ashburn_session_and_snapshot_transport(self):
        raw = sample_raw_frame()
        s = Session()
        with tempfile.TemporaryDirectory() as tmp:
            snap_path = Path(tmp) / "snap.json"
            snap_path.write_text(json.dumps(raw))
            load_snapshot(s, snap_path, balances=False)
        self.assertEqual(s.serial, 1)
        # Second sample at equal ring cut but later timestamp & higher restart count must publish cleanly.
        raw2 = sample_raw_frame()
        raw2["at"] += 2500
        raw2["units"][1]["NRestarts"] = "51"
        norm2 = normalize_probe_frame(raw2, balances=False)
        s.publish("tape-20261215T0501Z:8e530655", norm2)
        self.assertEqual(s.serial, 2)

        http, url = server(s)
        origin = urlsplit(url)
        t = threading.Thread(target=http.serve_forever, daemon=True)
        t.start()
        try:
            def req(path="", method="GET", **headers):
                conn = HTTPConnection(origin.netloc, timeout=3)
                try:
                    conn.request(method, origin.path + path, headers=headers)
                    resp = conn.getresponse()
                    return resp.status, resp.read()
                finally:
                    conn.close()

            code, html_live = req()
            self.assertEqual(code, 200)
            self.assertIn(b"ashburn", html_live)
            self.assertNotIn(b"R-0814", html_live)
            self.assertEqual(req("sample/1")[0], 404)
            self.assertEqual(req("sample/1", "POST", **{"X-Workstation": "read"})[0], 501)
            code, body = req("sample/2", **{"X-Workstation": "read"})
            self.assertEqual(code, 200)
            decoded = json.loads(gzip.decompress(body))
            self.assertEqual(decoded["mode"], "ashburn")
            self.assertIsNone(decoded["bankroll"]["usdFundable"])
            self.assertNotIn(b"renderAshburnDesk", document(lab=True, connected=False))
        finally:
            http.shutdown()
            http.server_close()
            t.join()


if __name__ == "__main__":
    unittest.main()
