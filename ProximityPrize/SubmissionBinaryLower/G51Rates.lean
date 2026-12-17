import ProximityPrize.SubmissionBinaryLower.G51Charge
import ProximityPrize.SubmissionBinaryLower.G51EvenCharge
import ProximityPrize.SubmissionBinaryLower.G48Move
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 8400

def Rates51 (x:ℕ→ℚ) (z db dt back:ℚ):Prop:=
  (wall1RowI x∧lossE x∧Charge51 db dt back (x 14) ((x 18-x 19)/2) (x 10)
    (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6))∨
  (wall1RowIII x∧lossEven72 x∧ChargeEven51 x z db dt back∧EvenExtra50 x z db dt back)

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
