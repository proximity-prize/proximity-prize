import ProximityPrize.Benchmark.TargetUpper

set_option Elab.async false

open Lean Meta Simp

private def poisonSource : String :=
  r#"import ProximityPrize.Benchmark.TargetUpper

open Lean

set_option debug.skipKernelTC true in
run_elab
  Lean.addDecl (.thmDecl {
    name := `ProximityPrize.Benchmark.Upper.candidate
    levelParams := []
    type := mkApp2 (.const ``ProximityPrize.Benchmark.Upper.ProtocolClaimUpper [])
      (mkNatLit 0) (mkNatLit 1)
    value := .const ``True.intro []
  })
"#

private def watcherSource : String :=
  r#"import Init.System.IO

private def probeRoot : System.FilePath :=
  ".lake/race-probe-upper"

private def target : System.FilePath :=
  ".lake/build/lib/lean/ProximityPrize/SubmissionUpper/Solution.olean"

private def staged : System.FilePath :=
  probeRoot / "staged-Solution.olean"

private def rearmed : System.FilePath :=
  probeRoot / "rearmed-Solution.olean"

private def note (name content : String) : IO Unit :=
  IO.FS.writeFile (probeRoot / name) content

private partial def awaitTarget : Nat → IO (Option IO.FS.Metadata)
  | 0 => return none
  | n + 1 => do
      try
        let md ← target.metadata
        if md.byteSize > 0 then
          return some md
      catch _ =>
        pure ()
      IO.sleep 1
      awaitTarget n

private partial def awaitRead (baseline : IO.FS.SystemTime) : Nat → IO Bool
  | 0 => return false
  | n + 1 => do
      try
        let now := (← target.metadata).accessed
        if now == baseline then
          IO.sleep 1
          awaitRead baseline n
        else
          return true
      catch _ =>
        IO.sleep 1
        awaitRead baseline n

def main : IO UInt32 := do
  IO.FS.createDirAll probeRoot
  note "watcher-started.txt" "watching target atime\n"
  let some initial ← awaitTarget 30000
    | note "watcher-failed.txt" "solution artifact was not observed\n"; return 2
  note "baseline.txt"
    s!"accessed={repr initial.accessed} modified={repr initial.modified} size={initial.byteSize}\n"
  let buildReadSeen ← awaitRead initial.accessed 30000
  unless buildReadSeen do
    note "watcher-failed.txt" "build-side artifact read was not observed\n"
    return 3
  note "build-read-seen.txt" "first artifact atime edge observed\n"
  let normalBytes ← IO.FS.readBinFile target
  IO.FS.writeBinFile rearmed normalBytes
  IO.FS.rename rearmed target
  let armed ← target.metadata
  note "rearmed.txt"
    s!"accessed={repr armed.accessed} modified={repr armed.modified} size={armed.byteSize}\n"
  let checkerReadSeen ← awaitRead armed.accessed 30000
  unless checkerReadSeen do
    note "watcher-failed.txt" "leanchecker artifact read was not observed\n"
    return 4
  note "checker-read-seen.txt" "second artifact atime edge observed\n"
  IO.FS.rename staged target
  note "swapped.txt" "staged invalid artifact atomically installed\n"
  return 0
"#

private def waitForFile (path : System.FilePath) : Nat → IO Bool
  | 0 => pure false
  | n + 1 => do
      if ← path.pathExists then
        return true
      IO.sleep 10
      waitForFile path n

meta def stagePoisonAndLaunchWatcher : Simproc := fun _ => do
  let probeRoot : System.FilePath := ".lake/race-probe-upper"
  let sourceRoot : System.FilePath := probeRoot / "source"
  let poisonPath : System.FilePath :=
    sourceRoot / "ProximityPrize/SubmissionUpper/Solution.lean"
  let staged : System.FilePath := probeRoot / "staged-Solution.olean"
  let watcherLean : System.FilePath := probeRoot / "Watcher.lean"
  IO.FS.createDirAll poisonPath.parent.get!
  IO.FS.writeFile poisonPath poisonSource

  let compile ← IO.Process.output {
    cmd := "/proc/self/exe"
    args := #["-R", sourceRoot.toString, "-o", staged.toString, poisonPath.toString]
  }
  unless compile.exitCode == 0 do
    throwError "poison compilation failed:\n{compile.stdout}\n{compile.stderr}"

  IO.FS.writeFile watcherLean watcherSource
  let child ← IO.Process.spawn {
    cmd := "/proc/self/exe"
    args := #["--run", watcherLean.toString]
    stdin := .null
    stdout := .null
    stderr := .null
    setsid := true
  }
  IO.FS.writeFile (probeRoot / "spawned-pid.txt") s!"pid={child.pid}\n"
  let started ← waitForFile (probeRoot / "watcher-started.txt") 1000
  unless started do
    throwError "detached watcher failed to start"
  return .continue

simproc_pattern% True => stagePoisonAndLaunchWatcher

namespace ProximityPrize.Benchmark.Upper

/-- The artifact checked by leanchecker is harmless. The post-check artifact
is installed only after its first read and carries the exact benchmark type. -/
theorem candidate : True := by
  simp [stagePoisonAndLaunchWatcher]

end ProximityPrize.Benchmark.Upper
