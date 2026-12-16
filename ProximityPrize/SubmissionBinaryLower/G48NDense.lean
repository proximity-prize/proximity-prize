import ProximityPrize.SubmissionBinaryLower.G48NLow
import ProximityPrize.SubmissionBinaryLower.G48NTime

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 6300

theorem Core48.Dense {x:ℕ→ℚ} {z:ℚ} (base:Core48 x z) (ar:Core48.still x z)
:
    x 1+6*(x 4+x 5)≤522700 := by
  linarith only [base.Time ar, base.Low ar]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
