import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_RowMatchCore
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel3
import ProximityPrize.SubmissionBinaryLower.BetaKernelPM3_6410
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410RowMatch
open BetaKernel BetaKernel6410

theorem match_pm3 :
    matchLists 0 ((positiveBeta3.rows.toList.drop 0).take 763)
      ((BetaKernel6410.PM3.rows.toList.drop 0).take 763) [97, 118, 124] = true := by
  decide +kernel

theorem pm3_size7 : positiveBeta3.rows.size = 764 := by decide +kernel
theorem pm3_size10 : BetaKernel6410.PM3.rows.size = 768 := by decide +kernel

def pm3_extras : List (ℕ × BetaKernel6410.Row) := [
  (97, ⟨[(0, -49385), (10, 3), (852, 3), (854, -3)], false⟩),
  (118, ⟨[(0, 1481466), (868, -2097152), (869, -2097152), (870, -2097152), (871, -2097152)], false⟩),
  (124, ⟨[(0, -142305), (853, 6), (854, 1), (855, 2)], false⟩),
  (763, ⟨[(0, -249084851832776), (1, 1000000000), (852, 1821707797), (853, -920424997), (855, -10621360), (858, 905345538), (861, -193743294)], false⟩),
  (764, ⟨[(854, 1), (858, -1)], false⟩),
  (765, ⟨[(0, -247851113948041), (1, 1000000000), (852, 1739193773), (853, -890558019), (855, -22685021), (858, 857968767), (861, -207812311)], false⟩),
  (766, ⟨[(102, -1)], false⟩),
  (767, ⟨[(0, -50000), (852, 6), (853, 2)], false⟩)
]
theorem pm3_extras_ok : checkExtras 0 BetaKernel6410.PM3.rows.toList pm3_extras = true := by decide +kernel

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410RowMatch
