import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6407Table4Common ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "j" => algebraMap K L

/-- Distinct common zeros of the slope coefficients away from the evaluation set. -/
noncomputable def offGrid72 (D:KerD45Data) : Finset L :=
  ((D.gj 2).map j).roots.toFinset.filter fun x =>
    ((D.gj 0).map j).eval x=0 ∧ ((D.gj 1).map j).eval x=0 ∧
    ∀ i:BinaryIRSProfile.Index, x≠j (BinaryIRSProfile.domain i)

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

def offGuardRaw72 (t n m v E N M L:ℚ):Prop:=
 N+m≤33000 → n+m≤60000 →
 1000000*t+2557000*n+1278000*m-1208000*v+262000*N+190000*M+97000*L<315300000000

def offGuard72 (x:ℕ→ℚ) (L:ℚ):Prop:=
 offGuardRaw72 (x 1) (x 4) (x 5) (x 6) (x 7) (x 20) (x 22) L

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
