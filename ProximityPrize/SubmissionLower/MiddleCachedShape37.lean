import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats225_72_72_34 : triStatsFast 225 72 72 34 = (259350, 33689110, 12076820) := by decide +kernel

private theorem shapeRank165_225_72_72_34_0 : triRankChunk 165 72 72 34 70 156 0 = 607307 := by decide +kernel
private theorem shapeRank165_225_72_72_34_1 : triRankChunk 165 72 72 34 70 86 607307 = 5090725 := by decide +kernel
private theorem shapeRank165_225_72_72_34_2 : triRankChunk 165 72 72 34 70 16 5090725 = 12253455 := by decide +kernel
private theorem shapeRank165_225_72_72_34_3 : triRankChunk 165 72 72 34 16 0 12253455 = 12378915 := by decide +kernel
theorem shapeRank165_225_72_72_34 : triRankFastB 165 225 72 72 34 = 12378915 := by
  apply triRankFastB_of_chunk
  rw [show 225 + 1 = 70 + 156 by decide, triRankChunk_add, Nat.zero_add, shapeRank165_225_72_72_34_0]
  rw [show 156 = 70 + 86 by decide, triRankChunk_add, Nat.zero_add, shapeRank165_225_72_72_34_1]
  rw [show 86 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, shapeRank165_225_72_72_34_2]
  exact shapeRank165_225_72_72_34_3

private def cML_shapeUG225_72_72_34_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 804, 837, 869, 900, 930, 959, 987, 1014, 1040, 1065, 1089, 1112, 1134, 1155, 1175, 1194, 1212, 1229, 1245, 1260, 1274, 1287, 1299, 1310, 1320, 1329, 1337, 1344, 1350, 1355, 1359, 1362, 1364]
private def rIL_shapeUG225_72_72_34_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351]
private theorem cMF_shapeUG225_72_72_34_3 : cFastB 72 72 34 297 72 72 = 1365 := by decide +kernel
private theorem root_shapeUG225_72_72_34_3 : Nat.sqrt 1365 = 36 := by decide +kernel
private theorem cm_shapeUG225_72_72_34_3 : buildCMid 72 72 34 297 (nmin (225 + 1) 72) 0 = cML_shapeUG225_72_72_34_3 := by decide +kernel
private theorem rl_shapeUG225_72_72_34_3 : buildRInf 3 1365 200 1 = rIL_shapeUG225_72_72_34_3 := by decide +kernel
private theorem shapeUG225_72_72_34_3_0 : pluckerChunk 225 72 72 34 297 3 36 cML_shapeUG225_72_72_34_3 rIL_shapeUG225_72_72_34_3 1365 26 343 0 0 = (364595, 2124520) := by decide +kernel
private theorem shapeUG225_72_72_34_3_1 : pluckerChunk 225 72 72 34 297 3 36 cML_shapeUG225_72_72_34_3 rIL_shapeUG225_72_72_34_3 1365 26 317 364595 2124520 = (2537415, 20363838) := by decide +kernel
private theorem shapeUG225_72_72_34_3_2 : pluckerChunk 225 72 72 34 297 3 36 cML_shapeUG225_72_72_34_3 rIL_shapeUG225_72_72_34_3 1365 26 291 2537415 20363838 = (7728329, 80324818) := by decide +kernel
private theorem shapeUG225_72_72_34_3_3 : pluckerChunk 225 72 72 34 297 3 36 cML_shapeUG225_72_72_34_3 rIL_shapeUG225_72_72_34_3 1365 26 265 7728329 80324818 = (13692510, 211403777) := by decide +kernel
private theorem shapeUG225_72_72_34_3_4 : pluckerChunk 225 72 72 34 297 3 36 cML_shapeUG225_72_72_34_3 rIL_shapeUG225_72_72_34_3 1365 26 239 13692510 211403777 = (18925821, 431716811) := by decide +kernel
private theorem shapeUG225_72_72_34_3_5 : pluckerChunk 225 72 72 34 297 3 36 cML_shapeUG225_72_72_34_3 rIL_shapeUG225_72_72_34_3 1365 26 213 18925821 431716811 = (23261554, 722810096) := by decide +kernel
private theorem shapeUG225_72_72_34_3_6 : pluckerChunk 225 72 72 34 297 3 36 cML_shapeUG225_72_72_34_3 rIL_shapeUG225_72_72_34_3 1365 26 187 23261554 722810096 = (26674613, 1040046457) := by decide +kernel
private theorem shapeUG225_72_72_34_3_7 : pluckerChunk 225 72 72 34 297 3 36 cML_shapeUG225_72_72_34_3 rIL_shapeUG225_72_72_34_3 1365 26 161 26674613 1040046457 = (29164932, 1335450046) := by decide +kernel
private theorem shapeUG225_72_72_34_3_8 : pluckerChunk 225 72 72 34 297 3 36 cML_shapeUG225_72_72_34_3 rIL_shapeUG225_72_72_34_3 1365 26 135 29164932 1335450046 = (30733597, 1561211001) := by decide +kernel
private theorem shapeUG225_72_72_34_3_9 : pluckerChunk 225 72 72 34 297 3 36 cML_shapeUG225_72_72_34_3 rIL_shapeUG225_72_72_34_3 1365 26 109 30733597 1561211001 = (31448766, 1681743375) := by decide +kernel
private theorem shapeUG225_72_72_34_3_10 : pluckerChunk 225 72 72 34 297 3 36 cML_shapeUG225_72_72_34_3 rIL_shapeUG225_72_72_34_3 1365 26 83 31448766 1681743375 = (31590180, 1708957607) := by decide +kernel
private theorem shapeUG225_72_72_34_3_11 : pluckerChunk 225 72 72 34 297 3 36 cML_shapeUG225_72_72_34_3 rIL_shapeUG225_72_72_34_3 1365 26 57 31590180 1708957607 = (31590411, 1709008312) := by decide +kernel
private theorem shapeUG225_72_72_34_3_12 : pluckerChunk 225 72 72 34 297 3 36 cML_shapeUG225_72_72_34_3 rIL_shapeUG225_72_72_34_3 1365 26 31 31590411 1709008312 = (31590411, 1709008312) := by decide +kernel
private theorem shapeUG225_72_72_34_3_13 : pluckerChunk 225 72 72 34 297 3 36 cML_shapeUG225_72_72_34_3 rIL_shapeUG225_72_72_34_3 1365 26 5 31590411 1709008312 = (31590411, 1709008312) := by decide +kernel
private theorem shapeUG225_72_72_34_3_14 : pluckerChunk 225 72 72 34 297 3 36 cML_shapeUG225_72_72_34_3 rIL_shapeUG225_72_72_34_3 1365 5 0 31590411 1709008312 = (31590411, 1709008312) := by decide +kernel
theorem shapeUG225_72_72_34_3 : pluckerUGFast 225 72 72 34 297 3 = (31590411, 1709008312) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG225_72_72_34_3 root_shapeUG225_72_72_34_3 cm_shapeUG225_72_72_34_3 rl_shapeUG225_72_72_34_3
  rw [show 72 + 297 = 26 + 343 by decide, pluckerChunk_add, Nat.zero_add, shapeUG225_72_72_34_3_0]
  rw [show 343 = 26 + 317 by decide, pluckerChunk_add, Nat.zero_add, shapeUG225_72_72_34_3_1]
  rw [show 317 = 26 + 291 by decide, pluckerChunk_add, Nat.zero_add, shapeUG225_72_72_34_3_2]
  rw [show 291 = 26 + 265 by decide, pluckerChunk_add, Nat.zero_add, shapeUG225_72_72_34_3_3]
  rw [show 265 = 26 + 239 by decide, pluckerChunk_add, Nat.zero_add, shapeUG225_72_72_34_3_4]
  rw [show 239 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, shapeUG225_72_72_34_3_5]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, shapeUG225_72_72_34_3_6]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, shapeUG225_72_72_34_3_7]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, shapeUG225_72_72_34_3_8]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, shapeUG225_72_72_34_3_9]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, shapeUG225_72_72_34_3_10]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, shapeUG225_72_72_34_3_11]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, shapeUG225_72_72_34_3_12]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, shapeUG225_72_72_34_3_13]
  exact shapeUG225_72_72_34_3_14

end Koala7000.MiddleBanks
