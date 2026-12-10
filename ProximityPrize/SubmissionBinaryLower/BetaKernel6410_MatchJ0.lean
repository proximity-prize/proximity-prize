import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_RowMatchCore
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0Physical
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0_6410
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410RowMatch
open BetaKernel BetaKernel6410

theorem match_j0 :
    matchLists 0 ((j0Physical.rows.toList.drop 0).take 435)
      ((BetaKernel6410.J0.rows.toList.drop 0).take 435) [91] = true := by
  decide +kernel

theorem j0_size7 : j0Physical.rows.size = 436 := by decide +kernel
theorem j0_size10 : BetaKernel6410.J0.rows.size = 436 := by decide +kernel

def j0_extras : List (ℕ × BetaKernel6410.Row) := [
  (91, ⟨[(0, -81319), (490, 6), (491, 1), (492, 2)], false⟩),
  (435, ⟨[(0, -250505236818), (1, 1000000), (489, 2028124), (490, -1058692), (492, 49), (495, 1013993), (498, -144290)], false⟩)
]
theorem j0_extras_ok : checkExtras 0 BetaKernel6410.J0.rows.toList j0_extras = true := by decide +kernel

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410RowMatch
