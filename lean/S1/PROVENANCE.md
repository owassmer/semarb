# Where `lean/S1/` comes from

Every file here is copied from s1-lab, `formal/lean/S1/`, at commit
`b87dcc0ee30f4e1df97c2e97c1e791b0526437ac` ("formal/lean: track the S1 Lean library and its
ledgers", 2026-12-06), the only commit that touches that directory. s1-lab builds them on Lean
v4.19.0; here they build on v4.36.0 with Mathlib v4.36.0, the pair Aeneas pins.

The plan (2.5) cites nine: `CanonicalRealization`, `EffectMECE`, `WorldConservativity`,
`Proportionality`, `CorpusClosure`, `CredalComposition`, `WorkspaceProvenance`, `WorkspaceDynamics`,
`CumulativeWorkspace`. The other eleven are what those import within S1: `Relations`, `Credal`,
`Gluing`, `EpistemicCongruence`, `Consequences`, `Information`, `CompositionalFidelity`, `Formula`,
`Planning`, `JointProvenanceBounds`, `QuantitativeCredal`.

## What changed in the port

Proofs only, with two kinds of exception: a replaced generated instance, and one statement. Every
change, file by file, against s1-lab's source:

| File | Declaration | Change | Why |
|---|---|---|---|
| `CanonicalRealization.lean` | `generalBregmanPythagorean` | `field_simp [hW]` → `have hW' : Wtot ≠ 0 := hW; field_simp [hW']; ring` | `field_simp` no longer sees through the local definition `Wtot` |
| `CanonicalRealization.lean` | `bregmanPythagoreanConditional` (twice) | a `dsimp` that makes no progress removed; `ring` after `field_simp [hz]` | the goal arrives beta-reduced; `field_simp` leaves `S * (1 - 1) = 0` |
| `CanonicalRealization.lean` | `shannonChainRuleGauge` (twice), `watanabeTotalCorrelationNonneg` | a `dsimp` that makes no progress removed | as above |
| `CanonicalRealization.lean` | `fisherSchurComplementStrict` | `field_simp [ne_of_gt h11, ne_of_gt hdet]` → `rw [div_sub_div …, div_eq_div_iff …]` | `field_simp` reorders the determinant so the hypothesis no longer matches it |
| `Gluing.lean` | the `zeroP` step | a `dsimp` that makes no progress removed | as above |
| `Proportionality.lean` | `environmentFloorTheorem` | a `dsimp` that makes no progress removed | as above |
| `CorpusClosure.lean` | line 213 | a `dsimp` that makes no progress removed | as above |
| `CorpusClosure.lean` | `viterbiSemiringFixpointConvergence` | `Nat.strong_induction_on` case `h` → `ind` | the case was renamed |
| `CompositionalFidelity.lean` | lines 216, 343, 488 | a `dsimp` that makes no progress removed | as above |
| `QuantitativeCredal.lean` | `belPlDualityAndOrder` | `simp [hsub, hne]` → `simp [hsub, hne, hF_ne i]` | `simp` now rewrites `F i ∩ A` to `F i` first and needs `(F i).Nonempty` |
| `JointProvenanceBounds.lean` | line 184 | `Nat.strong_induction_on` case `h` → `ind` | as above |
| `JointProvenanceBounds.lean` | line 1724 | `Finset.not_mem_empty` → `Finset.notMem_empty` | renamed, same statement |
| `JointProvenanceBounds.lean` | `dobrushinContraction` | `ring` after `field_simp [hT0]` removed | `field_simp` now closes the goal |
| `JointProvenanceBounds.lean` | `push_hybrid_eq_downstream`, the four cases of `hpair` | each `simp` followed by one closing term (`absurd rfl h` or `absurd h hne`) | `simp` now stops at an implication whose premise is a pair equation that is trivially true or refuted by `hne` |
| `WorkspaceProvenance.lean` | `EpistemicCell5` | **instance**: `deriving …, Fintype` → `instance : Fintype EpistemicCell5 := derive_fintype% _` | Mathlib v4.36's enumeration branch of the `Fintype` derive handler produces an ill-typed `nodup` proof; the type is unchanged and `Fintype` is a subsingleton, so every statement reads the same |
| `WorkspaceProvenance.lean` | `evVsNormAlgebraicObstruction` | `exact FlatInfo.noConfusion h2` → `cases h2` | `noConfusion`'s signature changed |
| `WorkspaceProvenance.lean` | line 514 | `Set.not_mem_empty` → `Set.notMem_empty` | renamed, same statement |
| `Consequences.lean` | `selectionExact`, hypothesis `complete` | **statement**: `needs ⊆ Closure dep roots` → `needs ⊆ {x \| Closure dep roots x}` | Mathlib v4.36 made `Set α` a structure wrapping a predicate, so a predicate no longer stands for a set |

The instance row replaces a generated instance and changes no statement. The statement exception
is the `Consequences.lean` row: a statement whose text had to change only because Mathlib's `Set`
is now a structure. Each such change has a kernel-checked line in
`PortChecks/SetRepresentation.lean` that the new statement is the old proposition (here by
`Iff.rfl`); those lines are the recorded exceptions to comparing these statements with s1-lab's.

The diff of every file against s1-lab's copy at commit `b87dcc0ee30f4e1df97c2e97c1e791b0526437ac`
is self-contained on pinned Git objects (`diff -u <s1-lab@b87dcc0>/formal/lean/S1/<file>
lean/S1/<file>`); the files not named above are byte-identical to s1-lab's.
