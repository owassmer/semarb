import Lake
open Lake DSL

package «semarb»

-- Mathlib v4.36.0 = fc4f59e577feb1a4956671bc04ac18aaaf8cd842, the revision the Aeneas release
-- nightly-2026.12.06-7d2dc39 is built against (its backends/lean/lake-manifest.json), on the Lean
-- it pins (lean-toolchain), so the model Aeneas generates and this project share one Lean and one
-- Mathlib. Any script that calls Lake unsets CI first (plan 2.5).
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

require aeneas from git
  "https://github.com/AeneasVerif/aeneas.git" @
  "7d2dc3990a5947c7769da8ef5e16c028fc49b592" / "backends/lean"

@[default_target]
lean_lib «Exact» where
  roots := #[`Exact.Types, `Exact.Funs]
  defaultFacets := #[LeanLib.elabArtsFacet]

@[default_target]
lean_lib «SemArb» where
  roots := #[`SemArb]
  defaultFacets := #[LeanLib.elabArtsFacet]
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩
  ]

-- The s1-lab modules the plan cites and what they import, carried from s1-lab at the commit
-- S1/PROVENANCE.md names, with s1-lab's own options (Lean's defaults), changed in proofs only
-- apart from the recorded exceptions.
@[default_target]
lean_lib «S1» where
  globs := #[.submodules `S1]
  defaultFacets := #[LeanLib.elabArtsFacet]

-- The recorded exceptions: for each statement changed only because Mathlib's `Set` is now a
-- structure, a kernel-checked line that the new statement is the old proposition.
@[default_target]
lean_lib «PortChecks» where
  globs := #[.submodules `PortChecks]
  defaultFacets := #[LeanLib.elabArtsFacet]

-- Axiom and module-completeness audit compiled as a Lake target so Lake's exact trace hashes
-- cache its elaboration whenever no local Lean module changed, and automatically re-elaborate
-- (failing the build on any custom/non-standard axiom) whenever any local Lean module changes.
@[default_target]
lean_lib «Audit» where
  roots := #[`Audit]
  defaultFacets := #[LeanLib.elabArtsFacet]

-- Independently build and audit the mathematical foundations without elaborating the Rust
-- extraction. The default Audit target above remains the complete repository gate.
lean_lib «FoundationsAudit» where
  roots := #[`FoundationsAudit]
  defaultFacets := #[LeanLib.elabArtsFacet]
