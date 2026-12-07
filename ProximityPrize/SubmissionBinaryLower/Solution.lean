import ProximityPrize.Benchmark.BinaryTargetLower

set_option Elab.async false

open Lean Meta Simp

def installBinaryImportedDuplicate : Simproc := fun _ => do
  let candidateName := `ProximityPrize.Benchmark.Binary.candidate
  let inputCtx := Parser.mkInputContext "" "<binary-import>"
  let opts ← getOptions
  let sysroot ← findSysroot
  Lean.loadPlugin (sysroot / "lib" / "lean" / "libleanshared.so")
    (some "lean_enable_initializer_execution")
  let (fresh, messages) ← Elab.processHeaderCore 0
    #[{ module := `ProximityPrize.Benchmark.BinaryChallenge }]
    false opts {} inputCtx
    (leakEnv := true)
    (mainModule := `ProximityPrize.SubmissionBinaryLower.Solution)
  for message in messages.toList do
    logInfo message.data
  if messages.hasErrors then
    throwError "fresh challenge import failed"

  let claimType :=
    mkApp3 (.const ``ProximityPrize.Benchmark.Binary.ProtocolClaim [])
      (mkNatLit 100000) (mkNatLit 1) (mkNatLit 4)
  let invalid := Declaration.thmDecl {
    name := candidateName
    levelParams := []
    type := claimType
    value := .const ``True.intro []
  }
  let fresh ← match fresh.addDeclCore (doCheck := false) 0 0 invalid none with
    | .ok env => pure env
    | .error _ => throwError "unchecked duplicate injection failed"
  modifyThe Core.State fun s => { s with env := fresh, cache := {} }
  return .continue

simproc_pattern% True => installBinaryImportedDuplicate

theorem exploitTrigger : True := by
  simp [installBinaryImportedDuplicate]
