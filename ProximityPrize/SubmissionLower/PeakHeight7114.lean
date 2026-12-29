import ProximityPrize.SubmissionLower.PeakVariable7114
import ProximityPrize.SubmissionLower.BevelMeter
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Swell

def AtHeight (b u h : ℕ) := ∀ L g, (131071+h)*b≤L → L≤(b+u)*178334 → g≤u →
    ∃ a w l d c, Card b u a w l d c ∧ FundsB b u a w w w u u l d c g L h

end Aster71.Bevel
end
