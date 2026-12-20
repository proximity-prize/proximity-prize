import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats226_73_73_34 : triStatsFast 226 73 73 34 = (266700, 34839700, 12578930) := by decide +kernel

private theorem shapeRank166_226_73_73_34_0 : triRankChunk 166 73 73 34 70 157 0 = 636060 := by decide +kernel
private theorem shapeRank166_226_73_73_34_1 : triRankChunk 166 73 73 34 70 87 636060 = 5242755 := by decide +kernel
private theorem shapeRank166_226_73_73_34_2 : triRankChunk 166 73 73 34 70 17 5242755 = 12664029 := by decide +kernel
private theorem shapeRank166_226_73_73_34_3 : triRankChunk 166 73 73 34 17 0 12664029 = 12813255 := by decide +kernel
theorem shapeRank166_226_73_73_34 : triRankFastB 166 226 73 73 34 = 12813255 := by
  apply triRankFastB_of_chunk
  rw [show 226 + 1 = 70 + 157 by decide, triRankChunk_add, Nat.zero_add, shapeRank166_226_73_73_34_0]
  rw [show 157 = 70 + 87 by decide, triRankChunk_add, Nat.zero_add, shapeRank166_226_73_73_34_1]
  rw [show 87 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, shapeRank166_226_73_73_34_2]
  exact shapeRank166_226_73_73_34_3

private def cML_shapeUG226_73_73_34_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 839, 872, 904, 935, 965, 994, 1022, 1049, 1075, 1100, 1124, 1147, 1169, 1190, 1210, 1229, 1247, 1264, 1280, 1295, 1309, 1322, 1334, 1345, 1355, 1364, 1372, 1379, 1385, 1390, 1394, 1397, 1399]
private def rIL_shapeUG226_73_73_34_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388]
private theorem cMF_shapeUG226_73_73_34_3 : cFastB 73 73 34 299 73 73 = 1400 := by decide +kernel
private theorem root_shapeUG226_73_73_34_3 : Nat.sqrt 1400 = 37 := by decide +kernel
private theorem cm_shapeUG226_73_73_34_3 : buildCMid 73 73 34 299 (nmin (226 + 1) 73) 0 = cML_shapeUG226_73_73_34_3 := by decide +kernel
private theorem rl_shapeUG226_73_73_34_3 : buildRInf 3 1400 200 1 = rIL_shapeUG226_73_73_34_3 := by decide +kernel
private theorem shapeUG226_73_73_34_3_0 : pluckerChunk 226 73 73 34 299 3 37 cML_shapeUG226_73_73_34_3 rIL_shapeUG226_73_73_34_3 1400 26 346 0 0 = (366324, 2134572) := by decide +kernel
private theorem shapeUG226_73_73_34_3_1 : pluckerChunk 226 73 73 34 299 3 37 cML_shapeUG226_73_73_34_3 rIL_shapeUG226_73_73_34_3 1400 26 320 366324 2134572 = (2550168, 20465475) := by decide +kernel
private theorem shapeUG226_73_73_34_3_2 : pluckerChunk 226 73 73 34 299 3 37 cML_shapeUG226_73_73_34_3 rIL_shapeUG226_73_73_34_3 1400 26 294 2550168 20465475 = (7799519, 80763557) := by decide +kernel
private theorem shapeUG226_73_73_34_3_3 : pluckerChunk 226 73 73 34 299 3 37 cML_shapeUG226_73_73_34_3 rIL_shapeUG226_73_73_34_3 1400 26 268 7799519 80763557 = (13954796, 212846030) := by decide +kernel
private theorem shapeUG226_73_73_34_3_4 : pluckerChunk 226 73 73 34 299 3 37 cML_shapeUG226_73_73_34_3 rIL_shapeUG226_73_73_34_3 1400 26 242 13954796 212846030 = (19375458, 435971378) := by decide +kernel
private theorem shapeUG226_73_73_34_3_5 : pluckerChunk 226 73 73 34 299 3 37 cML_shapeUG226_73_73_34_3 rIL_shapeUG226_73_73_34_3 1400 26 216 19375458 435971378 = (23881107, 733480204) := by decide +kernel
private theorem shapeUG226_73_73_34_3_6 : pluckerChunk 226 73 73 34 299 3 37 cML_shapeUG226_73_73_34_3 rIL_shapeUG226_73_73_34_3 1400 26 190 23881107 733480204 = (27440533, 1060378334) := by decide +kernel
private theorem shapeUG226_73_73_34_3_7 : pluckerChunk 226 73 73 34 299 3 37 cML_shapeUG226_73_73_34_3 rIL_shapeUG226_73_73_34_3 1400 26 164 27440533 1060378334 = (30053559, 1367471016) := by decide +kernel
private theorem shapeUG226_73_73_34_3_8 : pluckerChunk 226 73 73 34 299 3 37 cML_shapeUG226_73_73_34_3 rIL_shapeUG226_73_73_34_3 1400 26 138 30053559 1367471016 = (31720974, 1605670091) := by decide +kernel
private theorem shapeUG226_73_73_34_3_9 : pluckerChunk 226 73 73 34 299 3 37 cML_shapeUG226_73_73_34_3 rIL_shapeUG226_73_73_34_3 1400 26 112 31720974 1605670091 = (32505186, 1737047893) := by decide +kernel
private theorem shapeUG226_73_73_34_3_10 : pluckerChunk 226 73 73 34 299 3 37 cML_shapeUG226_73_73_34_3 rIL_shapeUG226_73_73_34_3 1400 26 86 32505186 1737047893 = (32676942, 1769959285) := by decide +kernel
private theorem shapeUG226_73_73_34_3_11 : pluckerChunk 226 73 73 34 299 3 37 cML_shapeUG226_73_73_34_3 rIL_shapeUG226_73_73_34_3 1400 26 60 32676942 1769959285 = (32677858, 1770158666) := by decide +kernel
private theorem shapeUG226_73_73_34_3_12 : pluckerChunk 226 73 73 34 299 3 37 cML_shapeUG226_73_73_34_3 rIL_shapeUG226_73_73_34_3 1400 26 34 32677858 1770158666 = (32677858, 1770158666) := by decide +kernel
private theorem shapeUG226_73_73_34_3_13 : pluckerChunk 226 73 73 34 299 3 37 cML_shapeUG226_73_73_34_3 rIL_shapeUG226_73_73_34_3 1400 26 8 32677858 1770158666 = (32677858, 1770158666) := by decide +kernel
private theorem shapeUG226_73_73_34_3_14 : pluckerChunk 226 73 73 34 299 3 37 cML_shapeUG226_73_73_34_3 rIL_shapeUG226_73_73_34_3 1400 8 0 32677858 1770158666 = (32677858, 1770158666) := by decide +kernel
theorem shapeUG226_73_73_34_3 : pluckerUGFast 226 73 73 34 299 3 = (32677858, 1770158666) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG226_73_73_34_3 root_shapeUG226_73_73_34_3 cm_shapeUG226_73_73_34_3 rl_shapeUG226_73_73_34_3
  rw [show 73 + 299 = 26 + 346 by decide, pluckerChunk_add, Nat.zero_add, shapeUG226_73_73_34_3_0]
  rw [show 346 = 26 + 320 by decide, pluckerChunk_add, Nat.zero_add, shapeUG226_73_73_34_3_1]
  rw [show 320 = 26 + 294 by decide, pluckerChunk_add, Nat.zero_add, shapeUG226_73_73_34_3_2]
  rw [show 294 = 26 + 268 by decide, pluckerChunk_add, Nat.zero_add, shapeUG226_73_73_34_3_3]
  rw [show 268 = 26 + 242 by decide, pluckerChunk_add, Nat.zero_add, shapeUG226_73_73_34_3_4]
  rw [show 242 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, shapeUG226_73_73_34_3_5]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, shapeUG226_73_73_34_3_6]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, shapeUG226_73_73_34_3_7]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, shapeUG226_73_73_34_3_8]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, shapeUG226_73_73_34_3_9]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, shapeUG226_73_73_34_3_10]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, shapeUG226_73_73_34_3_11]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, shapeUG226_73_73_34_3_12]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, shapeUG226_73_73_34_3_13]
  exact shapeUG226_73_73_34_3_14

end Koala7000.MiddleBanks
