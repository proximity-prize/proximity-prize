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
  (97, ⟨[(0, -52109), (10, 3), (852, 3), (854, -3)], false⟩),
  (118, ⟨[(0, 1481386), (868, -2097152), (869, -2097152), (870, -2097152), (871, -2097152)], false⟩),
  (124, ⟨[(0, -150005), (853, 6), (854, 1), (855, 2)], false⟩),
  (763, ⟨[(0, -249463889907722), (1, 1000000000), (852, 1825839460), (853, -922764991), (855, -10645491), (858, 907398856), (861, -194182745)], false⟩),
  (764, ⟨[(854, 1), (858, -1)], false⟩),
  (765, ⟨[(0, -248171145765298), (1, 1000000000), (852, 1743704535), (853, -893311930), (855, -22743881), (858, 860193977), (861, -208351297)], false⟩),
  (766, ⟨[(102, -1)], false⟩),
  (767, ⟨[(0, -52105), (852, 6), (853, 2)], false⟩)
]
theorem pm3_extras_ok : checkExtras 0 BetaKernel6410.PM3.rows.toList pm3_extras = true := by decide +kernel

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410RowMatch
