import ProximityPrize.SubmissionBinaryLower.G48NLow
import ProximityPrize.SubmissionBinaryLower.G48NHigh

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 6300

theorem Core48.Area {x:ℕ→ℚ} {z:ℚ} (base:Core48 x z) (ar:Core48.still x z)
:
    x 4+x 5+x 6≤15000 := by
  linarith only [base.Low ar, base.High ar]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
