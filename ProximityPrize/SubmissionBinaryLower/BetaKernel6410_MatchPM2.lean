import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_RowMatchCore
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel2
import ProximityPrize.SubmissionBinaryLower.BetaKernelPM2_6410
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410RowMatch
open BetaKernel BetaKernel6410

theorem match_pm2 :
    matchLists 0 ((positiveBeta2.rows.toList.drop 0).take 698)
      ((BetaKernel6410.PM2.rows.toList.drop 0).take 698) [119, 125] = true := by
  decide +kernel

theorem pm2_size7 : positiveBeta2.rows.size = 699 := by decide +kernel
theorem pm2_size10 : BetaKernel6410.PM2.rows.size = 740 := by decide +kernel

def pm2_extras : List (ℕ × BetaKernel6410.Row) := [
  (119, ⟨[(0, 1481627), (732, -2097152), (733, -2097152), (734, -2097152), (735, -2097152)], false⟩),
  (125, ⟨[(0, -126769), (717, 6), (718, 1), (719, 2)], false⟩),
  (698, ⟨[(0, -248365338485275), (1, 1000000000), (716, 1813694675), (717, -915886858), (719, -10574647), (722, 901363204), (725, -192890926)], false⟩),
  (699, ⟨[(690, -1)], false⟩),
  (700, ⟨[(711, -1)], false⟩),
  (701, ⟨[(67, -1)], false⟩),
  (702, ⟨[(207, -1)], false⟩),
  (703, ⟨[(205, 3), (207, -1), (209, 4)], false⟩),
  (704, ⟨[(226, -1)], false⟩),
  (705, ⟨[(223, 6), (224, -8), (225, -1), (226, -1), (227, 5)], false⟩),
  (706, ⟨[(261, -1)], false⟩),
  (707, ⟨[(378, 9), (383, -1)], false⟩),
  (708, ⟨[(416, -1)], false⟩),
  (709, ⟨[(417, -1)], false⟩),
  (710, ⟨[(432, 9), (437, -1)], false⟩),
  (711, ⟨[(609, -1)], false⟩),
  (712, ⟨[(211, 1), (212, -1)], false⟩),
  (713, ⟨[(211, 16), (212, -1)], false⟩),
  (714, ⟨[(229, 1), (230, -1)], false⟩),
  (715, ⟨[(229, 16), (230, -1)], false⟩),
  (716, ⟨[(384, 1), (385, -1)], false⟩),
  (717, ⟨[(384, 16), (385, -1)], false⟩),
  (718, ⟨[(402, 1), (403, -1)], false⟩),
  (719, ⟨[(402, 16), (403, -1)], false⟩),
  (720, ⟨[(420, 1), (421, -1)], false⟩),
  (721, ⟨[(420, 16), (421, -1)], false⟩),
  (722, ⟨[(438, 1), (439, -1)], false⟩),
  (723, ⟨[(438, 16), (439, -1)], false⟩),
  (724, ⟨[(594, 1), (595, -1)], false⟩),
  (725, ⟨[(594, 16), (595, -1)], false⟩),
  (726, ⟨[(612, 1), (613, -1)], false⟩),
  (727, ⟨[(612, 16), (613, -1)], false⟩),
  (728, ⟨[(201, -1)], false⟩),
  (729, ⟨[(199, 3), (201, -1), (203, 4)], false⟩),
  (730, ⟨[(220, -1)], false⟩),
  (731, ⟨[(217, 6), (218, -8), (219, -1), (220, -1), (221, 5)], false⟩),
  (732, ⟨[(372, 1), (373, -1)], false⟩),
  (733, ⟨[(410, -1)], false⟩),
  (734, ⟨[(411, -1)], false⟩),
  (735, ⟨[(426, 1), (427, -1)], false⟩),
  (736, ⟨[(464, -1)], false⟩),
  (737, ⟨[(603, -1)], false⟩),
  (738, ⟨[(0, -247521112836568), (1, 1000000000), (716, 1767742850), (717, -902515226), (719, -19333690), (722, 873982652), (725, -205115001)], false⟩),
  (739, ⟨[(718, 1), (722, -1)], false⟩)
]
theorem pm2_extras_ok : checkExtras 0 BetaKernel6410.PM2.rows.toList pm2_extras = true := by decide +kernel

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410RowMatch
