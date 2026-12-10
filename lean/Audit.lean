import SemArb
import Exact.Funs
import S1.WorkspaceDynamics
import S1.CumulativeWorkspace
import PortChecks.SetRepresentation
import Lean.Util.CollectAxioms

/-!
# Audit: automated theorem and definition axiom gate (`Plan §4`)

Audits every declaration in local modules (`SemArb.*`, `S1.*`, `PortChecks.*`, `Exact.*`)
directly from `env.header.moduleData`:
- Verifies ZERO custom axioms exist inside any local module;
- Verifies EVERY theorem AND EVERY definition (including all extracted `Exact.Funs` defs)
  depends ONLY on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`)
  with ZERO `sorryAx` or compiler axioms;
- Exits non-zero via `throwError` on any violation.
-/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut semarbCount := 0
  let mut worldCount := 0
  let mut realizationCount := 0
  let mut s1Count := 0
  let mut portCount := 0
  let mut exactThmCount := 0
  let mut exactDefCount := 0
  let mut bad : List (Name × List Name) := []
  let modNames := env.header.moduleNames
  let modData := env.header.moduleData
  for i in [:modNames.size] do
    let modName := modNames[i]!
    let ms := modName.toString
    if ms.startsWith "SemArb" || ms.startsWith "S1" || ms.startsWith "PortChecks" || ms.startsWith "Exact" then
      let md := modData[i]!
      for j in [:md.constNames.size] do
        let n := md.constNames[j]!
        let info := md.constants[j]!
        match info with
        | .thmInfo _ =>
          if ms.startsWith "SemArb.World" then worldCount := worldCount + 1
          if ms.startsWith "SemArb.Realization" then realizationCount := realizationCount + 1
          if ms.startsWith "SemArb" then semarbCount := semarbCount + 1
          else if ms.startsWith "S1" then s1Count := s1Count + 1
          else if ms.startsWith "PortChecks" then portCount := portCount + 1
          else exactThmCount := exactThmCount + 1
          let axs := (← collectAxioms n).toList
          let extra := axs.filter (fun a => !allowed.contains a)
          if !extra.isEmpty then bad := (n, extra) :: bad
        | .defnInfo _ =>
          if ms.startsWith "Exact" then exactDefCount := exactDefCount + 1
          let axs := (← collectAxioms n).toList
          let extra := axs.filter (fun a => !allowed.contains a)
          if !extra.isEmpty then bad := (n, extra) :: bad
        | .axiomInfo _ =>
          bad := (n, [`CUSTOM_AXIOM]) :: bad
        | _ => pure ()
  IO.println s!"Audited theorems: SemArb={semarbCount} (World={worldCount}, Realization={realizationCount}), S1={s1Count}, PortChecks={portCount}, ExactThms={exactThmCount}, ExactDefs={exactDefCount}"
  IO.println s!"Non-standard or custom axioms: {bad.length} {bad}"
  if !bad.isEmpty then
    throwError "Non-standard or custom axioms detected!"
