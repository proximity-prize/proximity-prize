import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_RowMatchCore
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel1
import ProximityPrize.SubmissionBinaryLower.BetaKernelPM1_6410
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410RowMatch
open BetaKernel BetaKernel6410

theorem match_pm1 :
    matchLists 0 ((positiveBeta1.rows.toList.drop 0).take 658)
      ((BetaKernel6410.PM1.rows.toList.drop 0).take 658) [110, 123] = true := by
  decide +kernel

theorem pm1_size7 : positiveBeta1.rows.size = 659 := by decide +kernel
theorem pm1_size10 : BetaKernel6410.PM1.rows.size = 704 := by decide +kernel

def pm1_extras : List (ℕ × BetaKernel6410.Row) := [
  (110, ⟨[(0, -43913), (10, 3), (673, 3), (675, -3)], false⟩),
  (123, ⟨[(0, -126769), (674, 6), (675, 1), (676, 2)], false⟩),
  (658, ⟨[(0, -254657855587783), (1, 1000000000), (673, 2216114035), (674, -1095135619), (676, 2261), (679, 1107787841), (682, -121674963)], false⟩),
  (659, ⟨[(38, -1)], false⟩),
  (660, ⟨[(67, -1)], false⟩),
  (661, ⟨[(85, -1)], false⟩),
  (662, ⟨[(73, -1)], false⟩),
  (663, ⟨[(91, -1)], false⟩),
  (664, ⟨[(61, -1)], false⟩),
  (665, ⟨[(61, -1), (62, 1)], false⟩),
  (666, ⟨[(79, -1)], false⟩),
  (667, ⟨[(79, -1), (80, 1)], false⟩),
  (668, ⟨[(165, -1)], false⟩),
  (669, ⟨[(185, -1)], false⟩),
  (670, ⟨[(182, -4), (183, 1)], true⟩),
  (671, ⟨[(219, -1)], false⟩),
  (672, ⟨[(237, -1)], false⟩),
  (673, ⟨[(347, -1)], false⟩),
  (674, ⟨[(368, -1)], false⟩),
  (675, ⟨[(401, -1)], false⟩),
  (676, ⟨[(419, -1)], false⟩),
  (677, ⟨[(528, -1)], false⟩),
  (678, ⟨[(582, -1)], false⟩),
  (679, ⟨[(600, -1)], false⟩),
  (680, ⟨[(171, -1)], false⟩),
  (681, ⟨[(225, -1)], false⟩),
  (682, ⟨[(243, -1)], false⟩),
  (683, ⟨[(353, -1)], false⟩),
  (684, ⟨[(370, -1)], false⟩),
  (685, ⟨[(371, -1)], false⟩),
  (686, ⟨[(407, -1)], false⟩),
  (687, ⟨[(425, -1)], false⟩),
  (688, ⟨[(534, -1)], false⟩),
  (689, ⟨[(588, -1)], false⟩),
  (690, ⟨[(606, -1)], false⟩),
  (691, ⟨[(158, 1), (159, -1)], false⟩),
  (692, ⟨[(179, -1)], false⟩),
  (693, ⟨[(176, -4), (177, 1)], true⟩),
  (694, ⟨[(212, 1), (213, -1)], false⟩),
  (695, ⟨[(230, 1), (231, -1)], false⟩),
  (696, ⟨[(341, -1)], false⟩),
  (697, ⟨[(362, -1)], false⟩),
  (698, ⟨[(395, -1)], false⟩),
  (699, ⟨[(413, -1)], false⟩),
  (700, ⟨[(522, -1)], false⟩),
  (701, ⟨[(576, -1)], false⟩),
  (702, ⟨[(594, -1)], false⟩),
  (703, ⟨[(0, -264126710817683), (1, 1000000000), (673, 2574276654), (674, -1083860566), (676, 868), (679, 1286934429), (682, -51108885)], false⟩)
]
theorem pm1_extras_ok : checkExtras 0 BetaKernel6410.PM1.rows.toList pm1_extras = true := by decide +kernel

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410RowMatch
