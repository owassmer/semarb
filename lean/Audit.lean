import SemArb
import Exact.Funs
import S1.WorkspaceDynamics
import S1.CumulativeWorkspace
import PortChecks.SetRepresentation
import Lean.Util.CollectAxioms

/-!
# Audit: complete automated theorem, definition, opaque & filesystem axiom gate (`Plan §4`, `C1`)

Audits every declaration in local modules (`SemArb.*`, `S1.*`, `PortChecks.*`, `Exact.*`)
directly from `env.header.moduleData`:
- Walks `SemArb/`, `S1/`, `PortChecks/`, `Exact/` on disk to verify 100% filesystem module
  completeness (zero `.lean` modules on disk can escape import and axiom auditing);
- Verifies ZERO custom axioms exist inside any local module;
- Verifies EVERY theorem (`.thmInfo`), EVERY definition (`.defnInfo`, including all extracted
  `Exact.Funs` defs), AND EVERY opaque (`.opaqueInfo`) depends ONLY on Lean's three standard
  axioms (`propext`, `Classical.choice`, `Quot.sound`) with ZERO `sorryAx` or compiler axioms;
- Exits non-zero via `throwError` on any violation or missing disk module.
-/

open Lean in
private def collectDiskModules (rootDir : System.FilePath) (prefixMod : String) : IO (List String) := do
  if !(← rootDir.pathExists) then
    return []
  let files ← rootDir.walkDir
  let mut mods : List String := []
  for fp in files do
    let s := fp.toString
    if s.endsWith ".lean" then
      let rel : String :=
        if s.startsWith (rootDir.toString ++ "/") then
          (s.drop (rootDir.toString.length + 1)).toString
        else
          s
      let stem : String := (rel.dropEnd 5).toString
      let parts := stem.splitOn "/"
      let modName := String.intercalate "." (prefixMod :: parts)
      mods := modName :: mods
  return mods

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
  let mut opaqueCount := 0
  let mut bad : List (Name × List Name) := []
  let mut auditedMods : List String := []
  let modNames := env.header.moduleNames
  let modData := env.header.moduleData
  for i in [:modNames.size] do
    let modName := modNames[i]!
    let ms := modName.toString
    if ms.startsWith "SemArb" || ms.startsWith "S1" || ms.startsWith "PortChecks" || ms.startsWith "Exact" then
      auditedMods := ms :: auditedMods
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
        | .opaqueInfo _ =>
          opaqueCount := opaqueCount + 1
          let axs := (← collectAxioms n).toList
          let extra := axs.filter (fun a => !allowed.contains a)
          if !extra.isEmpty then bad := (n, extra) :: bad
        | .axiomInfo _ =>
          bad := (n, [`CUSTOM_AXIOM]) :: bad
        | _ => pure ()
  let mut diskMods : List String := []
  for (dir, pfx) in [("SemArb", "SemArb"), ("S1", "S1"), ("PortChecks", "PortChecks"), ("Exact", "Exact")] do
    let found ← collectDiskModules (System.FilePath.mk dir) pfx
    diskMods := found ++ diskMods
  let missingMods := diskMods.filter (fun m => !auditedMods.contains m)
  IO.println s!"Audited modules: {auditedMods.length} (disk={diskMods.length}, missing={missingMods.length})"
  IO.println s!"Audited declarations: SemArb={semarbCount} (World={worldCount}, Realization={realizationCount}), S1={s1Count}, PortChecks={portCount}, ExactThms={exactThmCount}, ExactDefs={exactDefCount}, Opaques={opaqueCount}"
  IO.println s!"Non-standard or custom axioms: {bad.length} {bad}"
  if !missingMods.isEmpty then
    throwError s!"Local Lean modules on disk escaped Audit.lean import: {missingMods}"
  if !bad.isEmpty then
    throwError "Non-standard or custom axioms detected!"
