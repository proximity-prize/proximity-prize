import ProximityPrize.SubmissionBinaryLower.BetaKernel6409_RowMatchCore
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel1
import ProximityPrize.SubmissionBinaryLower.BetaKernelPM1_6409
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6409RowMatch
open BetaKernel BetaKernel6409
theorem match_pm1 :
    matchLists 0 ((positiveBeta1.rows.toList.drop 0).take 658)
      ((BetaKernel6409.PM1.rows.toList.drop 0).take 658) [110, 123] = true := by
  decide +kernel
theorem pm1_size7 : positiveBeta1.rows.size = 659 := by decide +kernel
theorem pm1_size9 : BetaKernel6409.PM1.rows.size = 663 := by decide +kernel
def pm1_extras : List (ℕ × BetaKernel6409.Row) := [
  (110, ⟨[(0, -8798), (10, 1), (673, 1), (675, -1)], false⟩),
  (123, ⟨[(0, -73547), (674, 6), (675, 1), (676, 2)], false⟩),
  (658, ⟨[(675, 1), (679, -1)], false⟩),
  (659, ⟨[(674, -1)], false⟩),
  (660, ⟨[(0, 3984642), (1, -25), (673, -42), (674, 16), (675, -16), (676, -16), (679, -16), (682, 27)], false⟩),
  (661, ⟨[(0, -1048575), (1, 3), (673, 4), (679, 4)], false⟩),
  (662, ⟨[(0, -275668), (1, 1), (674, -2)], false⟩)
]
theorem pm1_extras_ok : checkExtras 0 BetaKernel6409.PM1.rows.toList pm1_extras = true := by decide +kernel
end ProximityPrize.SubmissionBinaryLower.BetaKernel6409RowMatch
