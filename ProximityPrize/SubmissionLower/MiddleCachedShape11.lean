import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats130_39_39_14 : triStatsFast 130 39 39 14 = (43485, 3235895, 1060695) := by decide +kernel

private theorem shapeRank95_130_39_39_14_0 : triRankChunk 95 39 39 14 70 61 0 = 300814 := by decide +kernel
private theorem shapeRank95_130_39_39_14_1 : triRankChunk 95 39 39 14 61 0 300814 = 1209665 := by decide +kernel
theorem shapeRank95_130_39_39_14 : triRankFastB 95 130 39 39 14 = 1209665 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 70 + 61 by decide, triRankChunk_add, Nat.zero_add, shapeRank95_130_39_39_14_0]
  exact shapeRank95_130_39_39_14_1

private def cML_shapeUG130_39_39_14_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 299, 312, 324, 335, 345, 354, 362, 369, 375, 380, 384, 387, 389]
private def rIL_shapeUG130_39_39_14_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377]
private theorem cMF_shapeUG130_39_39_14_13 : cFastB 39 39 14 169 39 39 = 390 := by decide +kernel
private theorem root_shapeUG130_39_39_14_13 : Nat.sqrt 390 = 19 := by decide +kernel
private theorem cm_shapeUG130_39_39_14_13 : buildCMid 39 39 14 169 (nmin (130 + 1) 39) 0 = cML_shapeUG130_39_39_14_13 := by decide +kernel
private theorem rl_shapeUG130_39_39_14_13 : buildRInf 13 390 200 1 = rIL_shapeUG130_39_39_14_13 := by decide +kernel
private theorem shapeUG130_39_39_14_13_0 : pluckerChunk 130 39 39 14 169 13 19 cML_shapeUG130_39_39_14_13 rIL_shapeUG130_39_39_14_13 390 26 182 0 0 = (183050, 2899560) := by decide +kernel
private theorem shapeUG130_39_39_14_13_1 : pluckerChunk 130 39 39 14 169 13 19 cML_shapeUG130_39_39_14_13 rIL_shapeUG130_39_39_14_13 390 26 156 183050 2899560 = (983898, 20112622) := by decide +kernel
private theorem shapeUG130_39_39_14_13_2 : pluckerChunk 130 39 39 14 169 13 19 cML_shapeUG130_39_39_14_13 rIL_shapeUG130_39_39_14_13 390 26 130 983898 20112622 = (1669700, 49832117) := by decide +kernel
private theorem shapeUG130_39_39_14_13_3 : pluckerChunk 130 39 39 14 169 13 19 cML_shapeUG130_39_39_14_13 rIL_shapeUG130_39_39_14_13 390 26 104 1669700 49832117 = (2091862, 78962816) := by decide +kernel
private theorem shapeUG130_39_39_14_13_4 : pluckerChunk 130 39 39 14 169 13 19 cML_shapeUG130_39_39_14_13 rIL_shapeUG130_39_39_14_13 390 26 78 2091862 78962816 = (2252169, 93973775) := by decide +kernel
private theorem shapeUG130_39_39_14_13_5 : pluckerChunk 130 39 39 14 169 13 19 cML_shapeUG130_39_39_14_13 rIL_shapeUG130_39_39_14_13 390 26 52 2252169 93973775 = (2258327, 94688292) := by decide +kernel
private theorem shapeUG130_39_39_14_13_6 : pluckerChunk 130 39 39 14 169 13 19 cML_shapeUG130_39_39_14_13 rIL_shapeUG130_39_39_14_13 390 26 26 2258327 94688292 = (2258327, 94688292) := by decide +kernel
private theorem shapeUG130_39_39_14_13_7 : pluckerChunk 130 39 39 14 169 13 19 cML_shapeUG130_39_39_14_13 rIL_shapeUG130_39_39_14_13 390 26 0 2258327 94688292 = (2258327, 94688292) := by decide +kernel
theorem shapeUG130_39_39_14_13 : pluckerUGFast 130 39 39 14 169 13 = (2258327, 94688292) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG130_39_39_14_13 root_shapeUG130_39_39_14_13 cm_shapeUG130_39_39_14_13 rl_shapeUG130_39_39_14_13
  rw [show 39 + 169 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, shapeUG130_39_39_14_13_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, shapeUG130_39_39_14_13_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, shapeUG130_39_39_14_13_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, shapeUG130_39_39_14_13_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, shapeUG130_39_39_14_13_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, shapeUG130_39_39_14_13_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, shapeUG130_39_39_14_13_6]
  exact shapeUG130_39_39_14_13_7

private def cML_shapeUG130_39_39_14_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 299, 312, 324, 335, 345, 354, 362, 369, 375, 380, 384, 387, 389]
private def rIL_shapeUG130_39_39_14_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387]
private theorem cMF_shapeUG130_39_39_14_14 : cFastB 39 39 14 169 39 39 = 390 := by decide +kernel
private theorem root_shapeUG130_39_39_14_14 : Nat.sqrt 390 = 19 := by decide +kernel
private theorem cm_shapeUG130_39_39_14_14 : buildCMid 39 39 14 169 (nmin (130 + 1) 39) 0 = cML_shapeUG130_39_39_14_14 := by decide +kernel
private theorem rl_shapeUG130_39_39_14_14 : buildRInf 14 390 200 1 = rIL_shapeUG130_39_39_14_14 := by decide +kernel
private theorem shapeUG130_39_39_14_14_0 : pluckerChunk 130 39 39 14 169 14 19 cML_shapeUG130_39_39_14_14 rIL_shapeUG130_39_39_14_14 390 26 182 0 0 = (181321, 3053539) := by decide +kernel
private theorem shapeUG130_39_39_14_14_1 : pluckerChunk 130 39 39 14 169 14 19 cML_shapeUG130_39_39_14_14 rIL_shapeUG130_39_39_14_14 390 26 156 181321 3053539 = (972914, 20899071) := by decide +kernel
private theorem shapeUG130_39_39_14_14_2 : pluckerChunk 130 39 39 14 169 14 19 cML_shapeUG130_39_39_14_14 rIL_shapeUG130_39_39_14_14 390 26 130 972914 20899071 = (1647146, 50888030) := by decide +kernel
private theorem shapeUG130_39_39_14_14_3 : pluckerChunk 130 39 39 14 169 14 19 cML_shapeUG130_39_39_14_14 rIL_shapeUG130_39_39_14_14 390 26 104 1647146 50888030 = (2057738, 79686553) := by decide +kernel
private theorem shapeUG130_39_39_14_14_4 : pluckerChunk 130 39 39 14 169 14 19 cML_shapeUG130_39_39_14_14 rIL_shapeUG130_39_39_14_14 390 26 78 2057738 79686553 = (2207091, 93827555) := by decide +kernel
private theorem shapeUG130_39_39_14_14_5 : pluckerChunk 130 39 39 14 169 14 19 cML_shapeUG130_39_39_14_14 rIL_shapeUG130_39_39_14_14 390 26 52 2207091 93827555 = (2211416, 94334951) := by decide +kernel
private theorem shapeUG130_39_39_14_14_6 : pluckerChunk 130 39 39 14 169 14 19 cML_shapeUG130_39_39_14_14 rIL_shapeUG130_39_39_14_14 390 26 26 2211416 94334951 = (2211416, 94334951) := by decide +kernel
private theorem shapeUG130_39_39_14_14_7 : pluckerChunk 130 39 39 14 169 14 19 cML_shapeUG130_39_39_14_14 rIL_shapeUG130_39_39_14_14 390 26 0 2211416 94334951 = (2211416, 94334951) := by decide +kernel
theorem shapeUG130_39_39_14_14 : pluckerUGFast 130 39 39 14 169 14 = (2211416, 94334951) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG130_39_39_14_14 root_shapeUG130_39_39_14_14 cm_shapeUG130_39_39_14_14 rl_shapeUG130_39_39_14_14
  rw [show 39 + 169 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, shapeUG130_39_39_14_14_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, shapeUG130_39_39_14_14_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, shapeUG130_39_39_14_14_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, shapeUG130_39_39_14_14_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, shapeUG130_39_39_14_14_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, shapeUG130_39_39_14_14_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, shapeUG130_39_39_14_14_6]
  exact shapeUG130_39_39_14_14_7

end Koala7000.MiddleBanks
