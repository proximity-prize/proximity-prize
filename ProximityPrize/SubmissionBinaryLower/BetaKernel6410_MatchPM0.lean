import ProximityPrize.SubmissionBinaryLower.BetaKernel6410_RowMatchCore
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel0
import ProximityPrize.SubmissionBinaryLower.BetaKernelPM0_6410
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410RowMatch
open BetaKernel BetaKernel6410

theorem match_pm0 :
    matchLists 0 ((positiveBeta0.rows.toList.drop 0).take 647)
      ((BetaKernel6410.PM0.rows.toList.drop 0).take 647) [113, 129] = true := by
  decide +kernel

theorem pm0_size7 : positiveBeta0.rows.size = 648 := by decide +kernel
theorem pm0_size10 : BetaKernel6410.PM0.rows.size = 667 := by decide +kernel

def pm0_extras : List (ℕ × BetaKernel6410.Row) := [
  (113, ⟨[(0, -31829), (10, 3), (665, 3), (667, -3)], false⟩),
  (129, ⟨[(0, -89241), (666, 6), (667, 1), (668, 2)], false⟩),
  (647, ⟨[(0, -250639921530), (1, 1000000), (665, 2028101), (666, -1058704), (668, 33), (671, 1013974), (674, -144269)], false⟩),
  (648, ⟨[(147, -1)], false⟩),
  (649, ⟨[(180, -2), (181, 1)], true⟩),
  (650, ⟨[(198, -2), (199, 1)], true⟩),
  (651, ⟨[(378, -1)], false⟩),
  (652, ⟨[(413, 3), (414, -8), (415, -1), (416, -1), (417, 5)], false⟩),
  (653, ⟨[(609, -1)], false⟩),
  (654, ⟨[(187, -1)], false⟩),
  (655, ⟨[(204, 1), (206, -1), (207, 1), (208, 2)], true⟩),
  (656, ⟨[(368, -1)], false⟩),
  (657, ⟨[(174, -2), (175, 1)], true⟩),
  (658, ⟨[(192, -2), (193, 1)], true⟩),
  (659, ⟨[(372, -1)], false⟩),
  (660, ⟨[(603, -1)], false⟩),
  (661, ⟨[(252, 1), (254, -1), (255, 1), (256, 2)], true⟩),
  (662, ⟨[(276, 1), (278, -1), (279, 1), (280, 2)], true⟩),
  (663, ⟨[(617, -1)], false⟩),
  (664, ⟨[(635, -1)], false⟩),
  (665, ⟨[(246, 1), (248, -1), (249, 1), (250, 2)], true⟩),
  (666, ⟨[(264, 1), (266, -1), (267, 1), (268, 2)], true⟩)
]
theorem pm0_extras_ok : checkExtras 0 BetaKernel6410.PM0.rows.toList pm0_extras = true := by decide +kernel

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410RowMatch
