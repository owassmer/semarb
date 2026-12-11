# Economic kernel integration checkpoint — 11 December 2026

This commit preserves the recovered implementation on the existing economic-kernel PR branch. It is a development checkpoint requested for immediate integration, not a release or a completed C1/C2/F1 acceptance claim. The unchanged release gate has not passed on this source state.

## Implemented in this checkpoint

- Source-bound account, fee, settlement, inventory and native-unit handling, including original receipt-time observations and declared single-response inventory completion.
- Native feedback candidates, retained control-admissibility receipts, remaining-order debit coordinates, and policy selection through checked candidate lower bounds.
- Exact conditional implication witnesses, symmetric zero/unit multiplication normalization, logarithm Secant and ratio certificate support, native aggregate coverage, and simultaneous removal of selected order guards before proving admissibility.
- Rust-to-Lean extraction and the associated conditional, aggregate, control and proof-representation resource work. Generated Lean was produced by the installed extractor, not edited manually.

## Verification already observed

- The final Rust-to-Lean extraction passed with 57 approved external symbols. `Exact/Funs.lean` SHA-256: `8f9d8a49ad5c767aff26b78525bfc1239ba139c70027af203036074bfdf6a826`; `Exact/Types.lean`: `a35d769c8bd17f91691a01a97bcb71f1db7af1f841251452927d2b4fc6eb2211`.
- The fresh `SemArb.Realization.PolicyNormalization` build passed after that extraction.
- Conditional-expression/claim helpers, original-condition layout, ordered lookup support, and native aggregate-bound refinements passed their scoped builds. These are not a complete post-final-edit audit of their callers.
- A source integration batch passed 113 tests before the later single-response/lifecycle/key changes. Focused controls subsequently passed for those changes and for exact arithmetic, conditional witnesses, proposer behavior and the mark counterexample below.
- The archived account-only continuation passed conservation, cold replay and adverse settlement controls. It does not establish the account-plus-book policy or current production authority.
- A final combined regression, Clippy, complete Lean build and axiom audit have not run after all edits. Some last assertions and the lifecycle-selector match cleanup remain untested.

## Known blocking obligations

1. The account-plus-book policy fails native map group 104, original global event 1 (`native_position_mark`), target 0. Its wealth-floor obligation is `C + A - V + (q*p + B*P) - F >= 0`. The candidate invariant permits `q=B=0`, `V=1`, pending cash `D=-1`, `A=0`, and `C=F`; all 24 emitted premises hold and the target is exactly `-1`. This is a counterexample to the proposed induction invariant, not evidence that this state is reachable from the original account. The repair must couple marked value, basis, pending cash and commitments. The order invariant also needs a proved remaining-debit relation through submission, partial fills and terminal fees.
2. Private production admission is not minted. The source policy, exact continuation/control receipts, coherent capital cut, selected native plan and durable commitments must establish that boundary before it can issue authority.
3. Candidate lower-bound ranking is not a global upper certificate. Source-bound anytime-valid calibration, confidence-set inversion and justified transport into future conditional joint laws remain work. Historical scores alone supply no such future law.
4. The strengthened core Condition theorem and the changed residual/log/group/map/control/growth caller chain still need compilation and repair on the final source. The complete native/runtime induction remains separate from the existing checked-claim trace and individual native-step lemmas.
5. `intake/src/archive.rs` currently refuses a Single-response manifest lacking original `params` metadata. It should preserve the observation without granting inventory completeness. That compatibility repair is not included.
6. The three producer commits through `c1e385874113c167e0e7ea2de534b855fa4c069f` are fetched but not integrated. The current work includes main only through `10f3d9d7156a4c189100e1b6b475b004e0891164`. Integration must preserve the existing typed fee revisions and source-document receipts, deduplicate the fee-history implementation/declaration, add margin dispatch, and migrate the new exhaustive event match.

## Continuation

Work remains on this PR branch. Resolve the known source/formal obligations and integrate current main, then run the repository's unchanged gate with the pinned private evidence store:

```bash
cd /home/owenwassmer/semarb/rust
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
export SEMARB_PRIVATE_EVIDENCE="$HOME/private-evidence"
cargo run --locked --release -p xtask -- gate
```

The private store must match `rows/evidence/private_captures.json`, including `native-account-sources/original_tape` and its retained source selections. Do not substitute a compact rewritten fixture for the sealed originals, invent inventory completion, narrow the source world relation, or promote a refused/zero-action result into a funded-policy completion claim.

No acceptance checkbox or locked acceptance text was changed. No live order, transfer or deployment was performed.
