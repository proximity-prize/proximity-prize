import ProximityPrize.SubmissionBinaryLower.BetaKernelPM3_6409_S1A
import ProximityPrize.SubmissionBinaryLower.BetaKernelPM3_6409_S1B
import ProximityPrize.SubmissionBinaryLower.BetaKernelPM3_6409_S1C
import ProximityPrize.SubmissionBinaryLower.BetaKernelPM3_6409_S1D
import ProximityPrize.SubmissionBinaryLower.BetaKernelPM3_6409_S2A
import ProximityPrize.SubmissionBinaryLower.BetaKernelPM3_6409_S2B
import ProximityPrize.SubmissionBinaryLower.BetaKernelPM3_6409_S2C
import ProximityPrize.SubmissionBinaryLower.BetaKernelPM3_6409_S2D

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6409
namespace PM3

namespace Seed1
theorem infeasible (x : ℕ → ℚ) (one : x 0 = 1) (base : Satisfies rows x)
    (shipped : Ticket1Failed x) : False := by
  have projected := project x base
  rcases shipped with h00 | h01 | h02 | h03 | h04
  · exact leaf0 x one projected h00
  · exact leaf1 x one projected h01
  · exact leaf2 x one projected h02
  · exact leaf3 x one projected h03
  · exact leaf4 x one projected h04

end Seed1

namespace Seed2
theorem infeasible (x : ℕ → ℚ) (one : x 0 = 1) (base : Satisfies rows x)
    (shipped : Ticket1Failed x) : False := by
  have projected := project x base
  rcases shipped with h00 | h01 | h02 | h03 | h04
  · exact leaf0 x one projected h00
  · exact leaf1 x one projected h01
  · exact leaf2 x one projected h02
  · exact leaf3 x one projected h03
  · exact leaf4 x one projected h04

end Seed2

end PM3
end ProximityPrize.SubmissionBinaryLower.BetaKernel6409
