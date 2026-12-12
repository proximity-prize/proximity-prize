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
theorem pm3_size10 : BetaKernel6410.PM3.rows.size = 765 := by decide +kernel

def pm3_extras : List (ℕ × BetaKernel6410.Row) := [
  (97, ⟨[(0, -46760), (10, 3), (852, 3), (854, -3)], false⟩),
  (118, ⟨[(0, 1481546), (868, -2097152), (869, -2097152), (870, -2097152), (871, -2097152)], false⟩),
  (124, ⟨[(0, -134541), (853, 6), (854, 1), (855, 2)], false⟩),
  (763, ⟨[(0, -248150662168350), (1, 1000000000), (852, 1778882475), (853, -902054894), (855, -14747651), (858, 881850084), (861, -197991362)], false⟩),
  (764, ⟨[(854, 1), (858, -1)], false⟩)
]
theorem pm3_extras_ok : checkExtras 0 BetaKernel6410.PM3.rows.toList pm3_extras = true := by decide +kernel

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410RowMatch
