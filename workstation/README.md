# SemArb workstation

Run `python3 -m workstation` from the repository root. The workstation opens a loopback URL in your browser. Stop it with Ctrl-C. On macOS, `workstation/Launch.command` starts the same masked session.

The workstation reads observations. It cannot submit an order, move funds or start or stop the recorder. It serves the interface, fonts and charts locally. Node is only needed for browser tests.

## Choose a source

The default `--source auto` follows the local supervised desk when it is active and otherwise connects to the Ashburn probe over SSH. To restrict the session to one source, use one of these commands.

```sh
python3 -m workstation --source local
python3 -m workstation --source probe-2
python3 -m workstation --snapshot path/to/semarb-masked-cut-123.json
```

The probe uses your configured Google Cloud access or a direct `--ssh-target user@host`. A saved probe frame or exported Ashburn snapshot opens offline. Its timestamp stays fixed and the observer never contacts a live source. A supervised desk export is a separate report format.

To explore the interface without a recorder or SSH access, generate a synthetic snapshot or open the standalone Scenario Lab.

```sh
python3 -m workstation.checks.snapshot full > /tmp/semarb-test.json
python3 -m workstation --snapshot /tmp/semarb-test.json
```

```sh
python3 -m workstation --export-lab docs/local/workstation/Lab.html
```

## Review a decision

In **Overview**, start with the alerts and compare the capture, catalog and decision cuts. The venue filter narrows venue records. Desk totals, pipeline health and alerts still cover the whole desk. An empty audit means the observer received no records.

In **Decisions**, select a cut on the chart or in the table. Selecting a record pins the observation so the next refresh cannot replace what you are inspecting. Closing the inspector leaves the sample pinned. Press `End` or choose Resume to follow the newest observation. Opening search also holds the current sample while you choose a result.

The menu breakdown is already included in menu time. Selected legs show the dispatch replies for their column. The inspector pairs each order with its reply by client order ID. An OK reply alone does not establish a fill.

In **Capital**, the USD total includes only conserved, fundable USD pools with a reported amount. The pool count covers all assets. The linked display mirrors the current view and privacy setting.

| Ashburn shortcut | Action |
| --- | --- |
| `1`–`6` | Overview, Decisions, Capital, Intelligence, Universe, Systems |
| `/`, `⌘K`, `Ctrl+K` | Search the desk. Use arrow keys and Enter to choose a result. |
| `B`, `I`, `0` | Toggle the sidebar, toggle the inspector, clear the venue filter |
| `Space`, `[`, `]`, `End` | Pause or resume, step backward, step forward, follow latest |
| `Esc`, `?` | Dismiss the current panel or dialog, show session details and shortcuts |

## Balances and exports

Sessions start with balances masked. Use `--balances` or `workstation/Launch-Balances.command` to include available private amounts. The Ashburn export defaults to masked JSON even in a private session. Choose **Include private balances** to save a private copy. Both copies contain trading activity and logs. Keep the session URL and downloads private.

Ashburn exports preserve integer timestamps from the observer. Reopening a private file without `--balances` masks it before it reaches the browser. A masked file cannot recover the original amounts. Local supervisor exports always mask private amounts.

## Checks

From the repository root, run the offline checks with Python, Node and Chrome. Set `CHROMIUM_PATH` to use another Chromium executable. The browser suite starts its own loopback servers, exercises changing decision and order windows, and covers full, sparse, empty and invalid snapshots.

```sh
python3 -m unittest workstation.checks.test_probe workstation.checks.test_observer.SelectorLog workstation.checks.test_snapshot -v
npm --prefix workstation ci
npm --prefix workstation run test:offline
```

For integration checks, run the first two commands with a pinned local recorder and the third with read access to the Ashburn probe.

```sh
python3 -m unittest workstation.checks.test_observer.LiveDesk -v
npm --prefix workstation test
node workstation/checks/browser_ashburn.cjs
```
