import ProximityPrize.SubmissionLower.Debit
import ProximityPrize.SubmissionLower.HingeGross
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
noncomputable section
namespace Aster71.Tests
def r103 (n y : Nat) : List Window :=
  (List.range n).map fun i => let x := y >>> (94*i); ⟨((x >>> 0) % 256),((x >>> 8) % 256),((x >>> 16) % 16384),((x >>> 30) % 16384),((x >>> 44) % 549755813888),((x >>> 83) % 64),((x >>> 89) % 32)⟩
end Aster71.Tests

namespace Aster71
def t103 (n y : Nat) : List (Nat × Nat) :=
  (List.range n).map fun i => let x := y >>> (53*i); (x % 2097152, (x >>> 21) % 4294967296)
end Aster71
