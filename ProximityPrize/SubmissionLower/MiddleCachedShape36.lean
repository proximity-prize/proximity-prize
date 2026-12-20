import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats213_67_67_31 : triStatsFast 213 67 67 31 = (213712, 26222048, 9251168) := by decide +kernel

private theorem shapeRank156_213_67_67_31_0 : triRankChunk 156 67 67 31 70 144 0 = 541140 := by decide +kernel
private theorem shapeRank156_213_67_67_31_1 : triRankChunk 156 67 67 31 70 74 541140 = 4615321 := by decide +kernel
private theorem shapeRank156_213_67_67_31_2 : triRankChunk 156 67 67 31 70 4 4615321 = 9657270 := by decide +kernel
private theorem shapeRank156_213_67_67_31_3 : triRankChunk 156 67 67 31 4 0 9657270 = 9660345 := by decide +kernel
theorem shapeRank156_213_67_67_31 : triRankFastB 156 213 67 67 31 = 9660345 := by
  apply triRankFastB_of_chunk
  rw [show 213 + 1 = 70 + 144 by decide, triRankChunk_add, Nat.zero_add, shapeRank156_213_67_67_31_0]
  rw [show 144 = 70 + 74 by decide, triRankChunk_add, Nat.zero_add, shapeRank156_213_67_67_31_1]
  rw [show 74 = 70 + 4 by decide, triRankChunk_add, Nat.zero_add, shapeRank156_213_67_67_31_2]
  exact shapeRank156_213_67_67_31_3

private def cML_shapeUG213_67_67_31_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 719, 749, 778, 806, 833, 859, 884, 908, 931, 953, 974, 994, 1013, 1031, 1048, 1064, 1079, 1093, 1106, 1118, 1129, 1139, 1148, 1156, 1163, 1169, 1174, 1178, 1181, 1183]
private def rIL_shapeUG213_67_67_31_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160]
private theorem cMF_shapeUG213_67_67_31_4 : cFastB 67 67 31 280 67 67 = 1184 := by decide +kernel
private theorem root_shapeUG213_67_67_31_4 : Nat.sqrt 1184 = 34 := by decide +kernel
private theorem cm_shapeUG213_67_67_31_4 : buildCMid 67 67 31 280 (nmin (213 + 1) 67) 0 = cML_shapeUG213_67_67_31_4 := by decide +kernel
private theorem rl_shapeUG213_67_67_31_4 : buildRInf 4 1184 200 1 = rIL_shapeUG213_67_67_31_4 := by decide +kernel
private theorem shapeUG213_67_67_31_4_0 : pluckerChunk 213 67 67 31 280 4 34 cML_shapeUG213_67_67_31_4 rIL_shapeUG213_67_67_31_4 1184 26 321 0 0 = (342118, 2335962) := by decide +kernel
private theorem shapeUG213_67_67_31_4_1 : pluckerChunk 213 67 67 31 280 4 34 cML_shapeUG213_67_67_31_4 rIL_shapeUG213_67_67_31_4 1184 26 295 342118 2335962 = (2371626, 21414183) := by decide +kernel
private theorem shapeUG213_67_67_31_4_2 : pluckerChunk 213 67 67 31 280 4 34 cML_shapeUG213_67_67_31_4 rIL_shapeUG213_67_67_31_4 1184 26 269 2371626 21414183 = (6952357, 81933279) := by decide +kernel
private theorem shapeUG213_67_67_31_4_3 : pluckerChunk 213 67 67 31 280 4 34 cML_shapeUG213_67_67_31_4 rIL_shapeUG213_67_67_31_4 1184 26 243 6952357 81933279 = (11676285, 209059163) := by decide +kernel
private theorem shapeUG213_67_67_31_4_4 : pluckerChunk 213 67 67 31 280 4 34 cML_shapeUG213_67_67_31_4 rIL_shapeUG213_67_67_31_4 1184 26 217 11676285 209059163 = (15687959, 408206876) := by decide +kernel
private theorem shapeUG213_67_67_31_4_5 : pluckerChunk 213 67 67 31 280 4 34 cML_shapeUG213_67_67_31_4 rIL_shapeUG213_67_67_31_4 1184 26 191 15687959 408206876 = (18903405, 650420276) := by decide +kernel
private theorem shapeUG213_67_67_31_4_6 : pluckerChunk 213 67 67 31 280 4 34 cML_shapeUG213_67_67_31_4 rIL_shapeUG213_67_67_31_4 1184 26 165 18903405 650420276 = (21318467, 894557572) := by decide +kernel
private theorem shapeUG213_67_67_31_4_7 : pluckerChunk 213 67 67 31 280 4 34 cML_shapeUG213_67_67_31_4 rIL_shapeUG213_67_67_31_4 1184 26 139 21318467 894557572 = (22933145, 1098998796) := by decide +kernel
private theorem shapeUG213_67_67_31_4_8 : pluckerChunk 213 67 67 31 280 4 34 cML_shapeUG213_67_67_31_4 rIL_shapeUG213_67_67_31_4 1184 26 113 22933145 1098998796 = (23764538, 1224944454) := by decide +kernel
private theorem shapeUG213_67_67_31_4_9 : pluckerChunk 213 67 67 31 280 4 34 cML_shapeUG213_67_67_31_4 rIL_shapeUG213_67_67_31_4 1184 26 87 23764538 1224944454 = (23989594, 1264453123) := by decide +kernel
private theorem shapeUG213_67_67_31_4_10 : pluckerChunk 213 67 67 31 280 4 34 cML_shapeUG213_67_67_31_4 rIL_shapeUG213_67_67_31_4 1184 26 61 23989594 1264453123 = (23994674, 1265466988) := by decide +kernel
private theorem shapeUG213_67_67_31_4_11 : pluckerChunk 213 67 67 31 280 4 34 cML_shapeUG213_67_67_31_4 rIL_shapeUG213_67_67_31_4 1184 26 35 23994674 1265466988 = (23994674, 1265466988) := by decide +kernel
private theorem shapeUG213_67_67_31_4_12 : pluckerChunk 213 67 67 31 280 4 34 cML_shapeUG213_67_67_31_4 rIL_shapeUG213_67_67_31_4 1184 26 9 23994674 1265466988 = (23994674, 1265466988) := by decide +kernel
private theorem shapeUG213_67_67_31_4_13 : pluckerChunk 213 67 67 31 280 4 34 cML_shapeUG213_67_67_31_4 rIL_shapeUG213_67_67_31_4 1184 9 0 23994674 1265466988 = (23994674, 1265466988) := by decide +kernel
theorem shapeUG213_67_67_31_4 : pluckerUGFast 213 67 67 31 280 4 = (23994674, 1265466988) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG213_67_67_31_4 root_shapeUG213_67_67_31_4 cm_shapeUG213_67_67_31_4 rl_shapeUG213_67_67_31_4
  rw [show 67 + 280 = 26 + 321 by decide, pluckerChunk_add, Nat.zero_add, shapeUG213_67_67_31_4_0]
  rw [show 321 = 26 + 295 by decide, pluckerChunk_add, Nat.zero_add, shapeUG213_67_67_31_4_1]
  rw [show 295 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, shapeUG213_67_67_31_4_2]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, shapeUG213_67_67_31_4_3]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, shapeUG213_67_67_31_4_4]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, shapeUG213_67_67_31_4_5]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, shapeUG213_67_67_31_4_6]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, shapeUG213_67_67_31_4_7]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, shapeUG213_67_67_31_4_8]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, shapeUG213_67_67_31_4_9]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, shapeUG213_67_67_31_4_10]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, shapeUG213_67_67_31_4_11]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, shapeUG213_67_67_31_4_12]
  exact shapeUG213_67_67_31_4_13

end Koala7000.MiddleBanks
