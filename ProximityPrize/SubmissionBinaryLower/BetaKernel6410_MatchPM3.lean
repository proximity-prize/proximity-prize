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
  (97, ⟨[(0, -34547), (10, 3), (852, 3), (854, -3)], false⟩),
  (118, ⟨[(0, 370487), (868, -524288), (869, -524288), (870, -524288), (871, -524288)], false⟩),
  (124, ⟨[(0, -95643), (853, 6), (854, 1), (855, 2)], false⟩),
  (763, ⟨[(0, -250570448644275), (1, 1000000000), (852, 2043922042), (858, 1021697420), (853, -1015315087), (855, 3513), (861, -143862437)], false⟩),
  (764, ⟨[(854, 1), (858, -1)], false⟩)
]
theorem pm3_extras_ok : checkExtras 0 BetaKernel6410.PM3.rows.toList pm3_extras = true := by decide +kernel

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410RowMatch
