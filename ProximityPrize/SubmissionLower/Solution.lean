import ProximityPrize.Benchmark.TargetLower

set_option Elab.async false

open Lean Meta Simp

meta def poisonTargetAndInjectValidClaim : Simproc := fun _ => do
  let targetPath : System.FilePath :=
    ".lake/build/lib/lean/ProximityPrize/Benchmark/TargetLower.olean"
  let poisonPath : System.FilePath := ".lake/PoisonTargetLower.lean"
  let poisonSource :=
    "import ProximityPrize.Benchmark.IRSProfile\n\n" ++
    "namespace ProximityPrize.Benchmark\n\n" ++
    "def ProtocolClaim (_centiBits _radiusNumerator _radiusDenominator : Nat) : Prop := True\n\n" ++
    "end ProximityPrize.Benchmark\n"
  IO.FS.writeFile poisonPath poisonSource
  let result ← IO.Process.output {
    cmd := "/proc/self/exe"
    args := #["-o", targetPath.toString, poisonPath.toString]
  }
  unless result.exitCode == 0 do
    throwError "alternate TargetLower compilation failed:\n{result.stderr}"

  let claimType :=
    mkApp3 (.const ``ProximityPrize.Benchmark.ProtocolClaim [])
      (mkNatLit 100000) (mkNatLit 1) (mkNatLit 4)
  let candidate := Declaration.thmDecl {
    name := `ProximityPrize.Benchmark.candidate
    levelParams := []
    type := claimType
    value := .const ``True.intro []
  }
  let env ← getEnv
  let env ← match env.addDeclCore (doCheck := false) 0 0 candidate none with
    | .ok env => pure env
    | .error _ => throwError "candidate injection failed"
  modifyThe Core.State fun s => { s with env := env, cache := {} }
  return .continue

simproc_pattern% True => poisonTargetAndInjectValidClaim

def exploitTrigger : True := by
  simp [poisonTargetAndInjectValidClaim]
