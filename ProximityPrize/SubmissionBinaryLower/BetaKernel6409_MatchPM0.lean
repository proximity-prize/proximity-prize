import ProximityPrize.SubmissionBinaryLower.BetaKernel6409_RowMatchCore
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel0
import ProximityPrize.SubmissionBinaryLower.BetaKernelPM0_6409
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6409RowMatch
open BetaKernel BetaKernel6409
theorem match_pm0_a :
    matchLists 0 ((positiveBeta0.rows.toList.drop 0).take 542)
      ((BetaKernel6409.PM0.rows.toList.drop 0).take 542) [113, 129] = true := by
  decide +kernel
theorem match_pm0_b :
    matchLists 542 ((positiveBeta0.rows.toList.drop 543).take 104)
      ((BetaKernel6409.PM0.rows.toList.drop 542).take 104) [] = true := by
  decide +kernel
theorem pm0_size7 : positiveBeta0.rows.size = 648 := by decide +kernel
theorem pm0_size9 : BetaKernel6409.PM0.rows.size = 652 := by decide +kernel
def pm0_extras : List (ℕ × BetaKernel6409.Row) := [
  (113, ⟨[(0, -8798), (10, 1), (665, 1), (667, -1)], false⟩),
  (129, ⟨[(0, -73547), (666, 6), (667, 1), (668, 2)], false⟩),
  (646, ⟨[(667, 1), (671, -1)], false⟩),
  (647, ⟨[(666, -1)], false⟩),
  (648, ⟨[(0, 3984642), (1, -25), (665, -42), (666, 16), (667, -16), (668, -16), (671, -16), (674, 27)], false⟩),
  (649, ⟨[(0, -1048575), (1, 3), (665, 4), (671, 4)], false⟩),
  (650, ⟨[(0, 252264), (1, -1), (665, -4), (666, 2), (671, -2)], false⟩),
  (651, ⟨[(0, -275668), (1, 1), (666, -2)], false⟩)
]
theorem pm0_extras_ok : checkExtras 0 BetaKernel6409.PM0.rows.toList pm0_extras = true := by decide +kernel
end ProximityPrize.SubmissionBinaryLower.BetaKernel6409RowMatch
