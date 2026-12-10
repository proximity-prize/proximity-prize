import ProximityPrize.SubmissionBinaryLower.BetaKernel6409_RowMatchCore
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel3
import ProximityPrize.SubmissionBinaryLower.BetaKernelPM3_6409_Base
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6409RowMatch
open BetaKernel BetaKernel6409
theorem match_pm3 :
    matchLists 0 ((positiveBeta3.rows.toList.drop 0).take 763)
      ((BetaKernel6409.PM3.rows.toList.drop 0).take 763) [97, 118, 124] = true := by
  decide +kernel
theorem pm3_size7 : positiveBeta3.rows.size = 764 := by decide +kernel
theorem pm3_size9 : BetaKernel6409.PM3.rows.size = 768 := by decide +kernel
def pm3_extras : List (ℕ × BetaKernel6409.Row) := [
  (97, ⟨[(0, -8798), (10, 1), (852, 1), (854, -1)], false⟩),
  (118, ⟨[(0, 370547), (868, -524288), (869, -524288), (870, -524288), (871, -524288)], false⟩),
  (124, ⟨[(0, -73547), (853, 6), (854, 1), (855, 2)], false⟩),
  (763, ⟨[(854, 1), (858, -1)], false⟩),
  (764, ⟨[(853, -1)], false⟩),
  (765, ⟨[(0, 3984642), (1, -25), (852, -42), (853, 16), (854, -16), (855, -16), (858, -16), (861, 27)], false⟩),
  (766, ⟨[(0, -1048575), (1, 3), (852, 4), (858, 4)], false⟩),
  (767, ⟨[(0, -275668), (1, 1), (853, -2)], false⟩)
]
theorem pm3_extras_ok : checkExtras 0 BetaKernel6409.PM3.rows.toList pm3_extras = true := by decide +kernel
end ProximityPrize.SubmissionBinaryLower.BetaKernel6409RowMatch
