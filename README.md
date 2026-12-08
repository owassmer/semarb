# SemArb

SemArb prices contingent claims by what their governing text makes them pay, and trades the difference between that and what markets charge. The charter is [`AGENTS.md`](AGENTS.md). The mechanism in full, and both sides of where it stands on real venues, are in [`docs/NORTH_STAR_AND_REALITY.md`](docs/NORTH_STAR_AND_REALITY.md). The proved mathematics is in [`docs/mathematics.md`](docs/mathematics.md) and [`lean/`](lean/).

## The workspace

[`rust/`](rust/) is one Cargo workspace. What each crate may depend on is the gate's table, `ALLOWED_WORKSPACE_EDGES` in [`rust/xtask/src/main.rs`](rust/xtask/src/main.rs), and what a crate cannot do follows from what it does not depend on.

| Crate | What it is |
|---|---|
| [`exact`](rust/exact/) | The proved kernel: what a record establishes, the one fold of the world (the view), the laws, and authority. It builds with no operating system, and its model, extracted by Charon and Aeneas, is [`lean/Exact`](lean/Exact/). |
| [`tape`](rust/tape/) | Custody: the one store of what arrived and what was sent, its appender and its reader, and what the writing process states of itself. |
| [`wire`](rust/wire/) | The transports (TLS, HTTP/1.1, WebSocket, TWS, NTP, FTP), each frame onto the tape as it comes. |
| [`codec`](rust/codec/) | Each source's bytes as trees, and the reader of the compiled catalog of descriptions in [`rows/compiled`](rows/compiled/). |
| [`capture`](rust/capture/) | The recorder: the one process that holds the keys and the sockets. |
| [`latent`](rust/latent/), [`reading`](rust/reading/), [`dataset`](rust/dataset/) | The learned state Z\*: its native runtime and weights, System One's feed into it, and the old fold's projection that both still read. |
| [`proposer`](rust/proposer/) | The search that proposes with witnesses; the kernel checks what it proposes. |
| [`xtask`](rust/xtask/) | The gate. |

## Build and verify

From `rust/`:

```sh
cargo build --locked
cargo test --locked
cargo clippy --locked --all-targets -- -D warnings
```

`cargo test` in `rust/xtask` runs every check of the gate that needs no committed model: the crate graph, the kernel with no operating system, the release profile cargo resolves, and the extraction controls.

From `lean/`, on Lean 4.36: `lake exe cache get`, then `lake build`.

The recorder: `cargo run --locked --release --bin capture -- record --plan PLAN --tape TAPE`.

Live orders, transfers, and balance changes require Owen's explicit authorization.
