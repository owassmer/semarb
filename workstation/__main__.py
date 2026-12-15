"""python3 -m workstation: local read-only SemArb quant desk terminal."""

import argparse
import base64
import html
import json
import secrets
import signal
import threading
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

from .observer import Session, observe
from .probe import DEFAULT_HOST, DEFAULT_INTERVAL, DEFAULT_PROJECT, DEFAULT_ZONE

HERE = Path(__file__).resolve().parent


def document(*, lab=False, connected=True):
    """No CDN, no external assets. Never include illustrative data in a live observer client."""
    nonce = secrets.token_hex(16)
    font_css, notices = "", ""
    for family, name, weight in [
        ("Inter", "inter", "100 900"),
        ("Mono", "plex", "400"),
    ]:
        font = base64.b64encode(
            (HERE / "fonts" / f"{name}.woff2").read_bytes()
        ).decode()
        font_css += f'@font-face{{font-family:{family};src:url(data:font/woff2;base64,{font}) format("woff2");font-weight:{weight};font-display:swap}}\n'
        notices += (
            html.escape((HERE / "fonts" / f"{name.capitalize()}-LICENSE").read_text())
            + "\n"
        )
    mode = "lab" if lab else "shadow"
    css = ["ui/dock", "ui/layout", "ui/palette", "ui/monitor", f"{mode}/style"]
    js = ["ui/widgets", "ui/palette", "ui/monitor", "ui/dock"]
    if lab:
        css.append("lab/timing")
        js.extend(
            f"lab/{part}"
            for part in [
                "example",
                "panes",
                "context",
                "chart",
                "details",
                "timing",
                "frontier",
                "terminal",
            ]
        )
    else:
        css.extend(["shadow/activity", "shadow/desk", "shadow/charts"])
        js.extend(
            [
                "shadow/firm",
                "shadow/inspect",
                "shadow/activity",
                "shadow/panels",
                "shadow/visuals",
                "shadow/ashburn",
                "shadow/terminal",
            ]
        )
    styles = font_css + "\n".join((HERE / f"{name}.css").read_text() for name in css)
    scripts = "\n".join((HERE / f"{name}.js").read_text() for name in js)
    connect = "'self'" if not lab else "'none'"
    title = "Scenario lab" if lab else "Quant desk"
    return f'''<!doctype html><html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; font-src data:; script-src 'nonce-{nonce}'; connect-src {connect}; base-uri 'none'; form-action 'none'">
<title>SemArb · {title}</title><style>{styles}</style></head>
<body class="{mode}"><div id="app"></div><dialog id="sheet" aria-labelledby="dialogTitle"></dialog>
<template id="licenses">{notices}</template>
<script nonce="{nonce}">(() => {{'use strict';const connected={json.dumps(connected)};
{scripts}
}})();</script></body></html>'''.encode()


def server(session, port=0):
    prefix = "/" + secrets.token_urlsafe(24) + "/"
    live = document()
    lab = document(lab=True)

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *_):
            pass

        def do_GET(self):
            if (
                self.headers.get("Host") != address
                or not self.path.startswith(prefix)
                or self.headers.get("Sec-Fetch-Site", "none")
                not in {"none", "same-origin"}
                or self.headers.get("Origin", origin) != origin
            ):
                self.send_error(404)
                return
            resource = self.path[len(prefix) :]
            encoding = None
            if resource in {"", "lab"}:
                content = "text/html; charset=utf-8"
                body = lab if resource else live
            elif self.headers.get("X-Workstation") == "read":
                content = "application/json"
                path, sep, n = resource.partition("/")
                if not sep or not n.isascii() or not n.isdecimal() or len(n) > 20:
                    self.send_error(404)
                    return
                if path == "index":
                    body = json.dumps(session.index(int(n))).encode()
                elif path in {"sample", "export"}:
                    body = session.export(int(n)) if path == "export" else session.get(int(n))
                    if body is None:
                        self.send_error(410)
                        return
                    encoding = "gzip"
                else:
                    self.send_error(404)
                    return
            else:
                self.send_error(404)
                return
            self.send_response(200)
            self.send_header("Content-Type", content)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.send_header("Referrer-Policy", "no-referrer")
            self.send_header("X-Content-Type-Options", "nosniff")
            self.send_header("X-Frame-Options", "DENY")
            self.send_header("Cross-Origin-Resource-Policy", "same-origin")
            if encoding:
                self.send_header("Content-Encoding", encoding)
            self.end_headers()
            try:
                self.wfile.write(body)
            except (BrokenPipeError, ConnectionResetError):
                pass

    http = ThreadingHTTPServer(("127.0.0.1", port), Handler)
    address = f"127.0.0.1:{http.server_port}"
    origin = "http://" + address
    return http, origin + prefix


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--port", type=int, default=0)
    parser.add_argument("--no-open", action="store_true")
    parser.add_argument(
        "--source",
        choices=["auto", "probe-2", "local"],
        default="auto",
        help="telemetry target: auto (local supervisor if active, else Ashburn probe-2), probe-2, or local",
    )
    parser.add_argument("--host", default=DEFAULT_HOST, help="GCP instance name for probe-2 mode")
    parser.add_argument("--project", default=DEFAULT_PROJECT, help="GCP project for probe-2 mode")
    parser.add_argument("--zone", default=DEFAULT_ZONE, help="GCP zone for probe-2 mode")
    parser.add_argument("--ssh-target", default=None, help="optional direct ssh user@host instead of gcloud")
    parser.add_argument("--interval", type=float, default=DEFAULT_INTERVAL, help="probe-2 refresh interval in seconds")
    parser.add_argument("--snapshot", type=Path, default=None, help="open a saved telemetry JSON snapshot offline")
    parser.add_argument(
        "--balances",
        action="store_true",
        help="include private keeper balances in this local session",
    )
    parser.add_argument(
        "--export-lab",
        type=Path,
        metavar="FILE",
        help="build the offline simulation only",
    )
    args = parser.parse_args()
    if args.export_lab:
        args.export_lab.parent.mkdir(parents=True, exist_ok=True)
        args.export_lab.write_bytes(document(lab=True, connected=False))
        return
    session = Session()
    http, url = server(session, args.port)
    stop = threading.Event()
    worker = threading.Thread(
        target=observe,
        args=(session, stop),
        kwargs=dict(
            balances=args.balances,
            source_mode=args.source,
            host=args.host,
            project_id=args.project,
            zone=args.zone,
            ssh_target=args.ssh_target,
            interval=args.interval,
            snapshot=args.snapshot,
        ),
        daemon=True,
    )

    def terminate(*_):
        raise KeyboardInterrupt

    signal.signal(signal.SIGTERM, terminate)
    with http:
        worker.start()
        try:
            target = (
                f"snapshot:{args.snapshot.name}"
                if args.snapshot
                else (args.ssh_target or args.host if args.source == "probe-2" else args.source)
            )
            print(
                f"SemArb | read-only quant desk ({target}) | Ctrl-C to stop\n{url}",
                flush=True,
            )
            if not args.no_open:
                webbrowser.open(url)
            http.serve_forever()
        except KeyboardInterrupt:
            pass
        finally:
            stop.set()
            worker.join(4)


if __name__ == "__main__":
    main()
