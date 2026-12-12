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
theorem j0_size10 : BetaKernel6410.J0.rows.size = 437 := by decide +kernel

def j0_extras : List (ℕ × BetaKernel6410.Row) := [
  (91, ⟨[(0, -119077), (490, 6), (491, 1), (492, 2)], false⟩),
  (435, ⟨[(0, -251707730941454), (1, 1000000000), (489, 2045245730), (490, -1016321762), (492, 3735), (495, 1022362472), (498, -144281995)], false⟩),
  (436, ⟨[(0, 3984642), (1, -18), (2, -7), (489, -42), (490, 16), (491, -16), (492, -16), (495, -16), (498, 27)], false⟩)
]
theorem j0_extras_ok : checkExtras 0 BetaKernel6410.J0.rows.toList j0_extras = true := by decide +kernel

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410RowMatch
