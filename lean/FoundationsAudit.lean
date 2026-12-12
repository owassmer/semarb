import SemArb.World.PortfolioCertificates
import SemArb.World.RealGrowthCertificates
import SemArb.World.PiecewisePayoff
import SemArb.World.NumeraireBounds
import SemArb.World.PortfolioCertificateControl
import SemArb.World.Conservation
import SemArb.World.GrowthCertificate
import SemArb.World.PolicyCertificate
import SemArb.World.PolicyFinite
import SemArb.World.LiquidityRepresentation
import SemArb.World.BarrierEnvelope
import SemArb.World.ContinuingPolicyDual
import SemArb.World.ReleaseGame
import SemArb.World.QuoteControl
import SemArb.World.SurfaceReplication
import SemArb.World.MixedRankProduct
import SemArb.World.SettlementCells
import SemArb.World.PairSemiring
import SemArb.CapacityComboVoI
import SemArb.CombinatorialDealership
import SemArb.CpsWealth
import SemArb.ThresholdCombo
import SemArb.FactorCertificates
import S1.CorpusClosure
import S1.CanonicalRealization
import Lean.Util.CollectAxioms

/-!
# Mathematical foundation audit

This entry point checks the foundation corpus without loading the Rust extraction. The normal
`Audit.lean` remains the complete repository gate, including extraction and filesystem coverage.
Every theorem, definition and opaque declaration in every transitive local `SemArb`/`S1` module
loaded here is checked; all expected foundation modules must be present. Custom axioms and
dependencies on `sorryAx` or compiler-backed proof axioms are rejected.
-/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let expected : List String := [
    "SemArb.World.FeeAccumulator", "SemArb.World.BinaryFeeBounds",
    "SemArb.World.ContinuationReserve", "SemArb.World.PayoffCertificates",
    "SemArb.World.PiecewisePayoff", "SemArb.World.NumeraireBounds",
    "SemArb.World.LinearCertificates", "SemArb.World.CredalConditioning",
    "SemArb.World.LogGrowthBounds", "SemArb.World.PortfolioCertificates",
    "SemArb.World.RealGrowthCertificates", "SemArb.World.PortfolioCertificateControl",
    "SemArb.World.Conservation", "SemArb.World.GrowthCertificate",
    "SemArb.World.PolicyCertificate", "SemArb.World.PolicyFinite",
    "SemArb.World.LiquidityRepresentation", "SemArb.World.BarrierEnvelope",
    "SemArb.World.ContinuingPolicyDual", "SemArb.World.ReleaseGame", "SemArb.World.MixedRankProduct",
    "SemArb.World.SettlementCells", "SemArb.World.PairSemiring",
    "SemArb.World.QuoteControl", "SemArb.World.SurfaceReplication",
    "SemArb.CpsWealth", "SemArb.ThresholdCombo", "SemArb.FactorCertificates"]
  let mut audited : List String := []
  let mut theorems := 0
  let mut definitions := 0
  let mut opaques := 0
  let mut corpusTheorems := 0
  let mut bad : List (Name × List Name) := []
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    let ms := modName.toString
    if ms.startsWith "SemArb" || ms.startsWith "S1" then
      audited := ms :: audited
      let md := env.header.moduleData[i]!
      for j in [:md.constNames.size] do
        let name := md.constNames[j]!
        let info := md.constants[j]!
        match info with
        | .axiomInfo _ => bad := (name, [`CUSTOM_AXIOM]) :: bad
        | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
          match info with
          | .thmInfo _ =>
            theorems := theorems + 1
            if expected.contains ms then corpusTheorems := corpusTheorems + 1
          | .defnInfo _ => definitions := definitions + 1
          | .opaqueInfo _ => opaques := opaques + 1
          | _ => pure ()
          let extra := (← collectAxioms name).toList.filter (fun a => !allowed.contains a)
          if !extra.isEmpty then bad := (name, extra) :: bad
        | _ => pure ()
  let missing := expected.filter (fun m => !audited.contains m)
  IO.println s!"Foundation modules: {expected.length}; transitive local modules: {audited.length}"
  IO.println s!"Corpus theorems: {corpusTheorems}; transitive theorems: {theorems}; definitions: {definitions}; opaques: {opaques}"
  IO.println s!"Missing modules: {missing}; nonstandard/custom axioms: {bad}"
  if !missing.isEmpty || !bad.isEmpty || corpusTheorems == 0 then
    throwError "Mathematical foundation audit failed"
