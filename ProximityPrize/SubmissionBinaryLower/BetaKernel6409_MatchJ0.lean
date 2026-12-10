import ProximityPrize.SubmissionBinaryLower.BetaKernel6409_RowMatchCore
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0Physical
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0_6409
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6409RowMatch
open BetaKernel BetaKernel6409
theorem match_j0 :
    matchLists 0 ((j0Physical.rows.toList.drop 0).take 435)
      ((BetaKernel6409.J0.rows.toList.drop 0).take 435) [91] = true := by
  decide +kernel
theorem j0_size7 : j0Physical.rows.size = 436 := by decide +kernel
theorem j0_size9 : BetaKernel6409.J0.rows.size = 440 := by decide +kernel
def j0_extras : List (ℕ × BetaKernel6409.Row) := [
  (91, ⟨[(0, -73547), (490, 6), (491, 1), (492, 2)], false⟩),
  (435, ⟨[(491, 1), (495, -1)], false⟩),
  (436, ⟨[(490, -1)], false⟩),
  (437, ⟨[(0, -8798), (489, 2), (491, -1), (495, 1)], false⟩),
  (438, ⟨[(0, -1048575), (1, 3), (489, 4), (495, 4)], false⟩),
  (439, ⟨[(0, -275668), (1, 1), (490, -2)], false⟩)
]
theorem j0_extras_ok : checkExtras 0 BetaKernel6409.J0.rows.toList j0_extras = true := by decide +kernel
end ProximityPrize.SubmissionBinaryLower.BetaKernel6409RowMatch
