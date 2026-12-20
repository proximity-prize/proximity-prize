import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats239_77_77_36 : triStatsFast 239 77 77 36 = (313131, 43244194, 15586583) := by decide +kernel

private theorem shapeRank176_239_77_77_36_0 : triRankChunk 176 77 77 36 70 170 0 = 675698 := by decide +kernel
private theorem shapeRank176_239_77_77_36_1 : triRankChunk 176 77 77 36 70 100 675698 = 5555399 := by decide +kernel
private theorem shapeRank176_239_77_77_36_2 : triRankChunk 176 77 77 36 70 30 5555399 = 15243041 := by decide +kernel
private theorem shapeRank176_239_77_77_36_3 : triRankChunk 176 77 77 36 30 0 15243041 = 16008121 := by decide +kernel
theorem shapeRank176_239_77_77_36 : triRankFastB 176 239 77 77 36 = 16008121 := by
  apply triRankFastB_of_chunk
  rw [show 239 + 1 = 70 + 170 by decide, triRankChunk_add, Nat.zero_add, shapeRank176_239_77_77_36_0]
  rw [show 170 = 70 + 100 by decide, triRankChunk_add, Nat.zero_add, shapeRank176_239_77_77_36_1]
  rw [show 100 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, shapeRank176_239_77_77_36_2]
  exact shapeRank176_239_77_77_36_3

private def cML_shapeUG239_77_77_36_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 924, 959, 993, 1026, 1058, 1089, 1119, 1148, 1176, 1203, 1229, 1254, 1278, 1301, 1323, 1344, 1364, 1383, 1401, 1418, 1434, 1449, 1463, 1476, 1488, 1499, 1509, 1518, 1526, 1533, 1539, 1544, 1548, 1551, 1553]
private def rIL_shapeUG239_77_77_36_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542]
private theorem cMF_shapeUG239_77_77_36_3 : cFastB 77 77 36 316 77 77 = 1554 := by decide +kernel
private theorem root_shapeUG239_77_77_36_3 : Nat.sqrt 1554 = 39 := by decide +kernel
private theorem cm_shapeUG239_77_77_36_3 : buildCMid 77 77 36 316 (nmin (239 + 1) 77) 0 = cML_shapeUG239_77_77_36_3 := by decide +kernel
private theorem rl_shapeUG239_77_77_36_3 : buildRInf 3 1554 200 1 = rIL_shapeUG239_77_77_36_3 := by decide +kernel
private theorem shapeUG239_77_77_36_3_0 : pluckerChunk 239 77 77 36 316 3 39 cML_shapeUG239_77_77_36_3 rIL_shapeUG239_77_77_36_3 1554 26 367 0 0 = (388801, 2265248) := by decide +kernel
private theorem shapeUG239_77_77_36_3_1 : pluckerChunk 239 77 77 36 316 3 39 cML_shapeUG239_77_77_36_3 rIL_shapeUG239_77_77_36_3 1554 26 341 388801 2265248 = (2715957, 21786756) := by decide +kernel
private theorem shapeUG239_77_77_36_3_2 : pluckerChunk 239 77 77 36 316 3 39 cML_shapeUG239_77_77_36_3 rIL_shapeUG239_77_77_36_3 1554 26 315 2715957 21786756 = (8413484, 86310322) := by decide +kernel
private theorem shapeUG239_77_77_36_3_3 : pluckerChunk 239 77 77 36 316 3 39 cML_shapeUG239_77_77_36_3 rIL_shapeUG239_77_77_36_3 1554 26 289 8413484 86310322 = (15775891, 229397807) := by decide +kernel
private theorem shapeUG239_77_77_36_3_4 : pluckerChunk 239 77 77 36 316 3 39 cML_shapeUG239_77_77_36_3 rIL_shapeUG239_77_77_36_3 1554 26 263 15775891 229397807 = (22390303, 477377696) := by decide +kernel
private theorem shapeUG239_77_77_36_3_5 : pluckerChunk 239 77 77 36 316 3 39 cML_shapeUG239_77_77_36_3 rIL_shapeUG239_77_77_36_3 1554 26 237 22390303 477377696 = (28021287, 823709239) := by decide +kernel
private theorem shapeUG239_77_77_36_3_6 : pluckerChunk 239 77 77 36 316 3 39 cML_shapeUG239_77_77_36_3 rIL_shapeUG239_77_77_36_3 1554 26 211 28021287 823709239 = (32603761, 1223730588) := by decide +kernel
private theorem shapeUG239_77_77_36_3_7 : pluckerChunk 239 77 77 36 316 3 39 cML_shapeUG239_77_77_36_3 rIL_shapeUG239_77_77_36_3 1554 26 185 32603761 1223730588 = (36135731, 1623050925) := by decide +kernel
private theorem shapeUG239_77_77_36_3_8 : pluckerChunk 239 77 77 36 316 3 39 cML_shapeUG239_77_77_36_3 rIL_shapeUG239_77_77_36_3 1554 26 159 36135731 1623050925 = (38617197, 1967044042) := by decide +kernel
private theorem shapeUG239_77_77_36_3_9 : pluckerChunk 239 77 77 36 316 3 39 cML_shapeUG239_77_77_36_3 rIL_shapeUG239_77_77_36_3 1554 26 133 38617197 1967044042 = (40061580, 2203473668) := by decide +kernel
private theorem shapeUG239_77_77_36_3_10 : pluckerChunk 239 77 77 36 316 3 39 cML_shapeUG239_77_77_36_3 rIL_shapeUG239_77_77_36_3 1554 26 107 40061580 2203473668 = (40624662, 2309480779) := by decide +kernel
private theorem shapeUG239_77_77_36_3_11 : pluckerChunk 239 77 77 36 316 3 39 cML_shapeUG239_77_77_36_3 rIL_shapeUG239_77_77_36_3 1554 26 81 40624662 2309480779 = (40692752, 2323922595) := by decide +kernel
private theorem shapeUG239_77_77_36_3_12 : pluckerChunk 239 77 77 36 316 3 39 cML_shapeUG239_77_77_36_3 rIL_shapeUG239_77_77_36_3 1554 26 55 40692752 2323922595 = (40692752, 2323922595) := by decide +kernel
private theorem shapeUG239_77_77_36_3_13 : pluckerChunk 239 77 77 36 316 3 39 cML_shapeUG239_77_77_36_3 rIL_shapeUG239_77_77_36_3 1554 26 29 40692752 2323922595 = (40692752, 2323922595) := by decide +kernel
private theorem shapeUG239_77_77_36_3_14 : pluckerChunk 239 77 77 36 316 3 39 cML_shapeUG239_77_77_36_3 rIL_shapeUG239_77_77_36_3 1554 26 3 40692752 2323922595 = (40692752, 2323922595) := by decide +kernel
private theorem shapeUG239_77_77_36_3_15 : pluckerChunk 239 77 77 36 316 3 39 cML_shapeUG239_77_77_36_3 rIL_shapeUG239_77_77_36_3 1554 3 0 40692752 2323922595 = (40692752, 2323922595) := by decide +kernel
theorem shapeUG239_77_77_36_3 : pluckerUGFast 239 77 77 36 316 3 = (40692752, 2323922595) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG239_77_77_36_3 root_shapeUG239_77_77_36_3 cm_shapeUG239_77_77_36_3 rl_shapeUG239_77_77_36_3
  rw [show 77 + 316 = 26 + 367 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_77_77_36_3_0]
  rw [show 367 = 26 + 341 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_77_77_36_3_1]
  rw [show 341 = 26 + 315 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_77_77_36_3_2]
  rw [show 315 = 26 + 289 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_77_77_36_3_3]
  rw [show 289 = 26 + 263 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_77_77_36_3_4]
  rw [show 263 = 26 + 237 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_77_77_36_3_5]
  rw [show 237 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_77_77_36_3_6]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_77_77_36_3_7]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_77_77_36_3_8]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_77_77_36_3_9]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_77_77_36_3_10]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_77_77_36_3_11]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_77_77_36_3_12]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_77_77_36_3_13]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_77_77_36_3_14]
  exact shapeUG239_77_77_36_3_15

end Koala7000.MiddleBanks
