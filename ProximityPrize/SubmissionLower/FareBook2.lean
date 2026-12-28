import ProximityPrize.SubmissionLower.FarePoint7112
import ProximityPrize.SubmissionLower.AxisBook2
import ProximityPrize.SubmissionLower.FareBook1
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
theorem audited2 : Licensed forest2 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
end Iris71.Certificate.Corridor.Auction
