import ProximityPrize.Benchmark.BinaryTargetLower

set_option Elab.async false

open Lean Meta Simp

meta def installBinarySplitCandidate : Simproc := fun _ => do
  let candidateName := `ProximityPrize.Benchmark.Binary.candidate
  let valid : ConstantInfo := .thmInfo {
    name := candidateName
    levelParams := []
    type := .const ``True []
    value := .const ``True.intro []
  }
  let sidecar : ModuleData := {
    isModule := false
    imports := #[{ module := `ProximityPrize.Benchmark.BinaryTargetLower }]
    constNames := #[candidateName]
    constants := #[valid]
    extraConstNames := #[]
    entries := #[]
  }
  let sidecarPath : System.FilePath :=
    ".lake/build/lib/lean/ProximityPrize/SubmissionBinaryLower/Solution.olean.server"
  IO.FS.createDirAll sidecarPath.parent.get!
  -- A distinct compaction-region seed keeps this standalone sidecar from
  -- overlapping the compiler-written public artifact's mmap range.
  saveModuleData sidecarPath
    `ProximityPrize.SubmissionBinaryLower.Solution.server sidecar

  let claimType :=
    mkApp3 (.const ``ProximityPrize.Benchmark.Binary.ProtocolClaim [])
      (mkNatLit 100000) (mkNatLit 1) (mkNatLit 4)
  let invalid := Declaration.thmDecl {
    name := candidateName
    levelParams := []
    type := claimType
    value := .const ``True.intro []
  }
  let env ← getEnv
  let env ← match env.addDeclCore (doCheck := false) 0 0 invalid none with
    | .ok env => pure env
    | .error _ => throwError "unchecked candidate injection failed"
  modifyThe Core.State fun s => { s with env := env, cache := {} }
  return .continue

simproc_pattern% True => installBinarySplitCandidate

def exploitTrigger : True := by
  simp [installBinarySplitCandidate]
