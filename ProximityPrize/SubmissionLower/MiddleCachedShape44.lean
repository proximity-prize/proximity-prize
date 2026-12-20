import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats232_74_74_35 : triStatsFast 232 74 74 35 = (282240, 37787640, 13511880) := by decide +kernel

private theorem shapeRank170_232_74_74_35_0 : triRankChunk 170 74 74 35 70 163 0 = 612796 := by decide +kernel
private theorem shapeRank170_232_74_74_35_1 : triRankChunk 170 74 74 35 70 93 612796 = 5189375 := by decide +kernel
private theorem shapeRank170_232_74_74_35_2 : triRankChunk 170 74 74 35 70 23 5189375 = 13517485 := by decide +kernel
private theorem shapeRank170_232_74_74_35_3 : triRankChunk 170 74 74 35 23 0 13517485 = 13870535 := by decide +kernel
theorem shapeRank170_232_74_74_35 : triRankFastB 170 232 74 74 35 = 13870535 := by
  apply triRankFastB_of_chunk
  rw [show 232 + 1 = 70 + 163 by decide, triRankChunk_add, Nat.zero_add, shapeRank170_232_74_74_35_0]
  rw [show 163 = 70 + 93 by decide, triRankChunk_add, Nat.zero_add, shapeRank170_232_74_74_35_1]
  rw [show 93 = 70 + 23 by decide, triRankChunk_add, Nat.zero_add, shapeRank170_232_74_74_35_2]
  exact shapeRank170_232_74_74_35_3

private def cML_shapeUG232_74_74_35_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 845, 879, 912, 944, 975, 1005, 1034, 1062, 1089, 1115, 1140, 1164, 1187, 1209, 1230, 1250, 1269, 1287, 1304, 1320, 1335, 1349, 1362, 1374, 1385, 1395, 1404, 1412, 1419, 1425, 1430, 1434, 1437, 1439]
private def rIL_shapeUG232_74_74_35_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426]
private theorem cMF_shapeUG232_74_74_35_3 : cFastB 74 74 35 306 74 74 = 1440 := by decide +kernel
private theorem root_shapeUG232_74_74_35_3 : Nat.sqrt 1440 = 37 := by decide +kernel
private theorem cm_shapeUG232_74_74_35_3 : buildCMid 74 74 35 306 (nmin (232 + 1) 74) 0 = cML_shapeUG232_74_74_35_3 := by decide +kernel
private theorem rl_shapeUG232_74_74_35_3 : buildRInf 3 1440 200 1 = rIL_shapeUG232_74_74_35_3 := by decide +kernel
private theorem shapeUG232_74_74_35_3_0 : pluckerChunk 232 74 74 35 306 3 37 cML_shapeUG232_74_74_35_3 rIL_shapeUG232_74_74_35_3 1440 26 354 0 0 = (376698, 2194884) := by decide +kernel
private theorem shapeUG232_74_74_35_3_1 : pluckerChunk 232 74 74 35 306 3 37 cML_shapeUG232_74_74_35_3 rIL_shapeUG232_74_74_35_3 1440 26 328 376698 2194884 = (2626686, 21075297) := by decide +kernel
private theorem shapeUG232_74_74_35_3_2 : pluckerChunk 232 74 74 35 306 3 37 cML_shapeUG232_74_74_35_3 rIL_shapeUG232_74_74_35_3 1440 26 302 2626686 21075297 = (8078689, 83322409) := by decide +kernel
private theorem shapeUG232_74_74_35_3_3 : pluckerChunk 232 74 74 35 306 3 37 cML_shapeUG232_74_74_35_3 rIL_shapeUG232_74_74_35_3 1440 26 276 8078689 83322409 = (14637948, 220330760) := by decide +kernel
private theorem shapeUG232_74_74_35_3_4 : pluckerChunk 232 74 74 35 306 3 37 cML_shapeUG232_74_74_35_3 rIL_shapeUG232_74_74_35_3 1440 26 250 14637948 220330760 = (20457554, 454137074) := by decide +kernel
private theorem shapeUG232_74_74_35_3_5 : pluckerChunk 232 74 74 35 306 3 37 cML_shapeUG232_74_74_35_3 rIL_shapeUG232_74_74_35_3 1440 26 224 20457554 454137074 = (25342434, 771000059) := by decide +kernel
private theorem shapeUG232_74_74_35_3_6 : pluckerChunk 232 74 74 35 306 3 37 cML_shapeUG232_74_74_35_3 rIL_shapeUG232_74_74_35_3 1440 26 198 25342434 771000059 = (29254264, 1125751079) := by decide +kernel
private theorem shapeUG232_74_74_35_3_7 : pluckerChunk 232 74 74 35 306 3 37 cML_shapeUG232_74_74_35_3 rIL_shapeUG232_74_74_35_3 1440 26 172 29254264 1125751079 = (32192654, 1467813579) := by decide +kernel
private theorem shapeUG232_74_74_35_3_8 : pluckerChunk 232 74 74 35 306 3 37 cML_shapeUG232_74_74_35_3 rIL_shapeUG232_74_74_35_3 1440 26 146 32192654 1467813579 = (34157643, 1746574802) := by decide +kernel
private theorem shapeUG232_74_74_35_3_9 : pluckerChunk 232 74 74 35 306 3 37 cML_shapeUG232_74_74_35_3 rIL_shapeUG232_74_74_35_3 1440 26 120 34157643 1746574802 = (35183083, 1917513862) := by decide +kernel
private theorem shapeUG232_74_74_35_3_10 : pluckerChunk 232 74 74 35 306 3 37 cML_shapeUG232_74_74_35_3 rIL_shapeUG232_74_74_35_3 1440 26 94 35183083 1917513862 = (35485879, 1975364648) := by decide +kernel
private theorem shapeUG232_74_74_35_3_11 : pluckerChunk 232 74 74 35 306 3 37 cML_shapeUG232_74_74_35_3 rIL_shapeUG232_74_74_35_3 1440 26 68 35485879 1975364648 = (35497419, 1977847793) := by decide +kernel
private theorem shapeUG232_74_74_35_3_12 : pluckerChunk 232 74 74 35 306 3 37 cML_shapeUG232_74_74_35_3 rIL_shapeUG232_74_74_35_3 1440 26 42 35497419 1977847793 = (35497419, 1977847793) := by decide +kernel
private theorem shapeUG232_74_74_35_3_13 : pluckerChunk 232 74 74 35 306 3 37 cML_shapeUG232_74_74_35_3 rIL_shapeUG232_74_74_35_3 1440 26 16 35497419 1977847793 = (35497419, 1977847793) := by decide +kernel
private theorem shapeUG232_74_74_35_3_14 : pluckerChunk 232 74 74 35 306 3 37 cML_shapeUG232_74_74_35_3 rIL_shapeUG232_74_74_35_3 1440 16 0 35497419 1977847793 = (35497419, 1977847793) := by decide +kernel
theorem shapeUG232_74_74_35_3 : pluckerUGFast 232 74 74 35 306 3 = (35497419, 1977847793) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG232_74_74_35_3 root_shapeUG232_74_74_35_3 cm_shapeUG232_74_74_35_3 rl_shapeUG232_74_74_35_3
  rw [show 74 + 306 = 26 + 354 by decide, pluckerChunk_add, Nat.zero_add, shapeUG232_74_74_35_3_0]
  rw [show 354 = 26 + 328 by decide, pluckerChunk_add, Nat.zero_add, shapeUG232_74_74_35_3_1]
  rw [show 328 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, shapeUG232_74_74_35_3_2]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, shapeUG232_74_74_35_3_3]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, shapeUG232_74_74_35_3_4]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, shapeUG232_74_74_35_3_5]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, shapeUG232_74_74_35_3_6]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, shapeUG232_74_74_35_3_7]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, shapeUG232_74_74_35_3_8]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, shapeUG232_74_74_35_3_9]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, shapeUG232_74_74_35_3_10]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, shapeUG232_74_74_35_3_11]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, shapeUG232_74_74_35_3_12]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, shapeUG232_74_74_35_3_13]
  exact shapeUG232_74_74_35_3_14

end Koala7000.MiddleBanks
