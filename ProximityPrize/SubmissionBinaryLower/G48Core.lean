import ProximityPrize.SubmissionBinaryLower.EvenShape48
import ProximityPrize.SubmissionBinaryLower.G48Envelope
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaTerminalLogArithmetic6430

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 6300

structure Core48 (x:ℕ→ℚ) (z:ℚ) : Prop where
  row : DegreeRows x
  hz : z ≤ x 8
  short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 301115000+1195*x 6
  tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 302325000+1142*x 6
  cor : wall1Correction x
  op1 : evenObjective47 x z < 278476
  op2 : leadingObjective x z < 282679
  op3 : directObjective x z < 286057

def Core48.still (x:ℕ→ℚ) (z:ℚ) := (wall1RowI x ∧ lossE x ∧ Grows48 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19)
  (x 15 - 2 * x 19) (x 4 + x 5) (x 5) (x 6)) ∨
    (wall1RowIII x ∧ lossEven72 x ∧ EvenRows49 x z 0 0)

def Core48.tail (x:ℕ→ℚ) (z ee:ℚ) := 0 ≤ ee ∧
  1000000*x 1+2417031*x 4+1208394*x 5-1109437*x 6-74473*z+23848*ee < 278836000000

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
