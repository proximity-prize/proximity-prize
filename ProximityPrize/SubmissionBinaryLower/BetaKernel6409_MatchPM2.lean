import ProximityPrize.SubmissionBinaryLower.BetaKernel6409_RowMatchCore
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel2
import ProximityPrize.SubmissionBinaryLower.BetaKernelPM2_6409
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6409RowMatch
open BetaKernel BetaKernel6409
theorem match_pm2_a :
    matchLists 0 ((positiveBeta2.rows.toList.drop 0).take 18)
      ((BetaKernel6409.PM2.rows.toList.drop 0).take 18) [] = true := by
  decide +kernel
theorem match_pm2_b :
    matchLists 18 ((positiveBeta2.rows.toList.drop 19).take 584)
      ((BetaKernel6409.PM2.rows.toList.drop 18).take 584) [118, 124] = true := by
  decide +kernel
theorem match_pm2_c :
    matchLists 602 ((positiveBeta2.rows.toList.drop 605).take 93)
      ((BetaKernel6409.PM2.rows.toList.drop 602).take 93) [] = true := by
  decide +kernel
theorem pm2_size7 : positiveBeta2.rows.size = 699 := by decide +kernel
theorem pm2_size9 : BetaKernel6409.PM2.rows.size = 702 := by decide +kernel
def pm2_extras : List (ℕ × BetaKernel6409.Row) := [
  (118, ⟨[(0, 370547), (732, -524288), (733, -524288), (734, -524288), (735, -524288)], false⟩),
  (124, ⟨[(0, -73547), (717, 6), (718, 1), (719, 2)], false⟩),
  (695, ⟨[(0, -1048575), (1, 3), (716, 4), (722, 4)], false⟩),
  (696, ⟨[(0, -5518542), (717, -2), (720, 1)], false⟩),
  (697, ⟨[(718, 1), (722, -1)], false⟩),
  (698, ⟨[(717, -1)], false⟩),
  (699, ⟨[(4, -1)], false⟩),
  (700, ⟨[(0, -8798), (716, 2), (718, -1), (722, 1)], false⟩),
  (701, ⟨[(0, 3984642), (1, -25), (716, -42), (717, 16), (718, -16), (719, -16), (722, -16), (725, 27)], false⟩)
]
theorem pm2_extras_ok : checkExtras 0 BetaKernel6409.PM2.rows.toList pm2_extras = true := by decide +kernel
end ProximityPrize.SubmissionBinaryLower.BetaKernel6409RowMatch
