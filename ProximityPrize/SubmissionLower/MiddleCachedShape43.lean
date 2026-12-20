import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats231_74_74_35 : triStatsFast 231 74 74 35 = (280800, 37453560, 13441170) := by decide +kernel

private theorem shapeRank170_231_74_74_35_0 : triRankChunk 170 74 74 35 70 162 0 = 640071 := by decide +kernel
private theorem shapeRank170_231_74_74_35_1 : triRankChunk 170 74 74 35 70 92 640071 = 5301545 := by decide +kernel
private theorem shapeRank170_231_74_74_35_2 : triRankChunk 170 74 74 35 70 22 5301545 = 13558183 := by decide +kernel
private theorem shapeRank170_231_74_74_35_3 : triRankChunk 170 74 74 35 22 0 13558183 = 13870385 := by decide +kernel
theorem shapeRank170_231_74_74_35 : triRankFastB 170 231 74 74 35 = 13870385 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 70 + 162 by decide, triRankChunk_add, Nat.zero_add, shapeRank170_231_74_74_35_0]
  rw [show 162 = 70 + 92 by decide, triRankChunk_add, Nat.zero_add, shapeRank170_231_74_74_35_1]
  rw [show 92 = 70 + 22 by decide, triRankChunk_add, Nat.zero_add, shapeRank170_231_74_74_35_2]
  exact shapeRank170_231_74_74_35_3

private def cML_shapeUG231_74_74_35_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 845, 879, 912, 944, 975, 1005, 1034, 1062, 1089, 1115, 1140, 1164, 1187, 1209, 1230, 1250, 1269, 1287, 1304, 1320, 1335, 1349, 1362, 1374, 1385, 1395, 1404, 1412, 1419, 1425, 1430, 1434, 1437, 1439]
private def rIL_shapeUG231_74_74_35_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435]
private theorem cMF_shapeUG231_74_74_35_2 : cFastB 74 74 35 305 74 74 = 1440 := by decide +kernel
private theorem root_shapeUG231_74_74_35_2 : Nat.sqrt 1440 = 37 := by decide +kernel
private theorem cm_shapeUG231_74_74_35_2 : buildCMid 74 74 35 305 (nmin (231 + 1) 74) 0 = cML_shapeUG231_74_74_35_2 := by decide +kernel
private theorem rl_shapeUG231_74_74_35_2 : buildRInf 2 1440 200 1 = rIL_shapeUG231_74_74_35_2 := by decide +kernel
private theorem shapeUG231_74_74_35_2_0 : pluckerChunk 231 74 74 35 305 2 37 cML_shapeUG231_74_74_35_2 rIL_shapeUG231_74_74_35_2 1440 26 353 0 0 = (376698, 1818186) := by decide +kernel
private theorem shapeUG231_74_74_35_2_1 : pluckerChunk 231 74 74 35 305 2 37 cML_shapeUG231_74_74_35_2 rIL_shapeUG231_74_74_35_2 1440 26 327 376698 1818186 = (2626686, 18448611) := by decide +kernel
private theorem shapeUG231_74_74_35_2_2 : pluckerChunk 231 74 74 35 305 2 37 cML_shapeUG231_74_74_35_2 rIL_shapeUG231_74_74_35_2 1440 26 301 2626686 18448611 = (8078939, 75202433) := by decide +kernel
private theorem shapeUG231_74_74_35_2_3 : pluckerChunk 231 74 74 35 305 2 37 cML_shapeUG231_74_74_35_2 rIL_shapeUG231_74_74_35_2 1440 26 275 8078939 75202433 = (14656718, 202929010) := by decide +kernel
private theorem shapeUG231_74_74_35_2_4 : pluckerChunk 231 74 74 35 305 2 37 cML_shapeUG231_74_74_35_2 rIL_shapeUG231_74_74_35_2 1440 26 249 14656718 202929010 = (20524014, 425395794) := by decide +kernel
private theorem shapeUG231_74_74_35_2_5 : pluckerChunk 231 74 74 35 305 2 37 cML_shapeUG231_74_74_35_2 rIL_shapeUG231_74_74_35_2 1440 26 223 20524014 425395794 = (25467210, 733300241) := by decide +kernel
private theorem shapeUG231_74_74_35_2_6 : pluckerChunk 231 74 74 35 305 2 37 cML_shapeUG231_74_74_35_2 rIL_shapeUG231_74_74_35_2 1440 26 197 25467210 733300241 = (29437774, 1083072963) := by decide +kernel
private theorem shapeUG231_74_74_35_2_7 : pluckerChunk 231 74 74 35 305 2 37 cML_shapeUG231_74_74_35_2 rIL_shapeUG231_74_74_35_2 1440 26 171 29437774 1083072963 = (32434898, 1424184773) := by decide +kernel
private theorem shapeUG231_74_74_35_2_8 : pluckerChunk 231 74 74 35 305 2 37 cML_shapeUG231_74_74_35_2 rIL_shapeUG231_74_74_35_2 1440 26 145 32434898 1424184773 = (34458620, 1706022643) := by decide +kernel
private theorem shapeUG231_74_74_35_2_9 : pluckerChunk 231 74 74 35 305 2 37 cML_shapeUG231_74_74_35_2 rIL_shapeUG231_74_74_35_2 1440 26 119 34458620 1706022643 = (35539141, 1883346252) := by decide +kernel
private theorem shapeUG231_74_74_35_2_10 : pluckerChunk 231 74 74 35 305 2 37 cML_shapeUG231_74_74_35_2 rIL_shapeUG231_74_74_35_2 1440 26 93 35539141 1883346252 = (35878090, 1947226415) := by decide +kernel
private theorem shapeUG231_74_74_35_2_11 : pluckerChunk 231 74 74 35 305 2 37 cML_shapeUG231_74_74_35_2 rIL_shapeUG231_74_74_35_2 1440 26 67 35878090 1947226415 = (35895121, 1950842723) := by decide +kernel
private theorem shapeUG231_74_74_35_2_12 : pluckerChunk 231 74 74 35 305 2 37 cML_shapeUG231_74_74_35_2 rIL_shapeUG231_74_74_35_2 1440 26 41 35895121 1950842723 = (35895121, 1950842723) := by decide +kernel
private theorem shapeUG231_74_74_35_2_13 : pluckerChunk 231 74 74 35 305 2 37 cML_shapeUG231_74_74_35_2 rIL_shapeUG231_74_74_35_2 1440 26 15 35895121 1950842723 = (35895121, 1950842723) := by decide +kernel
private theorem shapeUG231_74_74_35_2_14 : pluckerChunk 231 74 74 35 305 2 37 cML_shapeUG231_74_74_35_2 rIL_shapeUG231_74_74_35_2 1440 15 0 35895121 1950842723 = (35895121, 1950842723) := by decide +kernel
theorem shapeUG231_74_74_35_2 : pluckerUGFast 231 74 74 35 305 2 = (35895121, 1950842723) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG231_74_74_35_2 root_shapeUG231_74_74_35_2 cm_shapeUG231_74_74_35_2 rl_shapeUG231_74_74_35_2
  rw [show 74 + 305 = 26 + 353 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_35_2_0]
  rw [show 353 = 26 + 327 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_35_2_1]
  rw [show 327 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_35_2_2]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_35_2_3]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_35_2_4]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_35_2_5]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_35_2_6]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_35_2_7]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_35_2_8]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_35_2_9]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_35_2_10]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_35_2_11]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_35_2_12]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_35_2_13]
  exact shapeUG231_74_74_35_2_14

end Koala7000.MiddleBanks
