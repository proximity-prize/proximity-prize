import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats234_75_75_35 : triStatsFast 234 75 75 35 = (291510, 39389520, 14132550) := by decide +kernel

private theorem shapeRank172_234_75_75_35_0 : triRankChunk 172 75 75 35 70 165 0 = 641779 := by decide +kernel
private theorem shapeRank172_234_75_75_35_1 : triRankChunk 172 75 75 35 70 95 641779 = 5342393 := by decide +kernel
private theorem shapeRank172_234_75_75_35_2 : triRankChunk 172 75 75 35 70 25 5342393 = 14092343 := by decide +kernel
private theorem shapeRank172_234_75_75_35_3 : triRankChunk 172 75 75 35 25 0 14092343 = 14542793 := by decide +kernel
theorem shapeRank172_234_75_75_35 : triRankFastB 172 234 75 75 35 = 14542793 := by
  apply triRankFastB_of_chunk
  rw [show 234 + 1 = 70 + 165 by decide, triRankChunk_add, Nat.zero_add, shapeRank172_234_75_75_35_0]
  rw [show 165 = 70 + 95 by decide, triRankChunk_add, Nat.zero_add, shapeRank172_234_75_75_35_1]
  rw [show 95 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, shapeRank172_234_75_75_35_2]
  exact shapeRank172_234_75_75_35_3

private def cML_shapeUG234_75_75_35_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 881, 915, 948, 980, 1011, 1041, 1070, 1098, 1125, 1151, 1176, 1200, 1223, 1245, 1266, 1286, 1305, 1323, 1340, 1356, 1371, 1385, 1398, 1410, 1421, 1431, 1440, 1448, 1455, 1461, 1466, 1470, 1473, 1475]
private def rIL_shapeUG234_75_75_35_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464]
private theorem cMF_shapeUG234_75_75_35_3 : cFastB 75 75 35 309 75 75 = 1476 := by decide +kernel
private theorem root_shapeUG234_75_75_35_3 : Nat.sqrt 1476 = 38 := by decide +kernel
private theorem cm_shapeUG234_75_75_35_3 : buildCMid 75 75 35 309 (nmin (234 + 1) 75) 0 = cML_shapeUG234_75_75_35_3 := by decide +kernel
private theorem rl_shapeUG234_75_75_35_3 : buildRInf 3 1476 200 1 = rIL_shapeUG234_75_75_35_3 := by decide +kernel
private theorem shapeUG234_75_75_35_3_0 : pluckerChunk 234 75 75 35 309 3 38 cML_shapeUG234_75_75_35_3 rIL_shapeUG234_75_75_35_3 1476 26 358 0 0 = (380156, 2214988) := by decide +kernel
private theorem shapeUG234_75_75_35_3_1 : pluckerChunk 234 75 75 35 309 3 38 cML_shapeUG234_75_75_35_3 rIL_shapeUG234_75_75_35_3 1476 26 332 380156 2214988 = (2652192, 21278571) := by decide +kernel
private theorem shapeUG234_75_75_35_3_2 : pluckerChunk 234 75 75 35 309 3 38 cML_shapeUG234_75_75_35_3 rIL_shapeUG234_75_75_35_3 1476 26 306 2652192 21278571 = (8181079, 84179577) := by decide +kernel
private theorem shapeUG234_75_75_35_3_3 : pluckerChunk 234 75 75 35 309 3 38 cML_shapeUG234_75_75_35_3 rIL_shapeUG234_75_75_35_3 1476 26 280 8181079 84179577 = (14981358, 222952895) := by decide +kernel
private theorem shapeUG234_75_75_35_3_4 : pluckerChunk 234 75 75 35 309 3 38 cML_shapeUG234_75_75_35_3 rIL_shapeUG234_75_75_35_3 1476 26 254 14981358 222952895 = (21039290, 460939008) := by decide +kernel
private theorem shapeUG234_75_75_35_3_5 : pluckerChunk 234 75 75 35 309 3 38 cML_shapeUG234_75_75_35_3 rIL_shapeUG234_75_75_35_3 1476 26 228 21039290 460939008 = (26146450, 786608029) := by decide +kernel
private theorem shapeUG234_75_75_35_3_6 : pluckerChunk 234 75 75 35 309 3 38 cML_shapeUG234_75_75_35_3 rIL_shapeUG234_75_75_35_3 1476 26 202 26146450 786608029 = (30256556, 1154803155) := by decide +kernel
private theorem shapeUG234_75_75_35_3_7 : pluckerChunk 234 75 75 35 309 3 38 cML_shapeUG234_75_75_35_3 rIL_shapeUG234_75_75_35_3 1476 26 176 30256556 1154803155 = (33368886, 1513720857) := by decide +kernel
private theorem shapeUG234_75_75_35_3_8 : pluckerChunk 234 75 75 35 309 3 38 cML_shapeUG234_75_75_35_3 rIL_shapeUG234_75_75_35_3 1476 26 150 33368886 1513720857 = (35483445, 1811477558) := by decide +kernel
private theorem shapeUG234_75_75_35_3_9 : pluckerChunk 234 75 75 35 309 3 38 cML_shapeUG234_75_75_35_3 rIL_shapeUG234_75_75_35_3 1476 26 124 35483445 1811477558 = (36626873, 2000967823) := by decide +kernel
private theorem shapeUG234_75_75_35_3_10 : pluckerChunk 234 75 75 35 309 3 38 cML_shapeUG234_75_75_35_3 rIL_shapeUG234_75_75_35_3 1476 26 98 36626873 2000967823 = (36998309, 2071604185) := by decide +kernel
private theorem shapeUG234_75_75_35_3_11 : pluckerChunk 234 75 75 35 309 3 38 cML_shapeUG234_75_75_35_3 rIL_shapeUG234_75_75_35_3 1476 26 72 36998309 2071604185 = (37020245, 2076299196) := by decide +kernel
private theorem shapeUG234_75_75_35_3_12 : pluckerChunk 234 75 75 35 309 3 38 cML_shapeUG234_75_75_35_3 rIL_shapeUG234_75_75_35_3 1476 26 46 37020245 2076299196 = (37020245, 2076299196) := by decide +kernel
private theorem shapeUG234_75_75_35_3_13 : pluckerChunk 234 75 75 35 309 3 38 cML_shapeUG234_75_75_35_3 rIL_shapeUG234_75_75_35_3 1476 26 20 37020245 2076299196 = (37020245, 2076299196) := by decide +kernel
private theorem shapeUG234_75_75_35_3_14 : pluckerChunk 234 75 75 35 309 3 38 cML_shapeUG234_75_75_35_3 rIL_shapeUG234_75_75_35_3 1476 20 0 37020245 2076299196 = (37020245, 2076299196) := by decide +kernel
theorem shapeUG234_75_75_35_3 : pluckerUGFast 234 75 75 35 309 3 = (37020245, 2076299196) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG234_75_75_35_3 root_shapeUG234_75_75_35_3 cm_shapeUG234_75_75_35_3 rl_shapeUG234_75_75_35_3
  rw [show 75 + 309 = 26 + 358 by decide, pluckerChunk_add, Nat.zero_add, shapeUG234_75_75_35_3_0]
  rw [show 358 = 26 + 332 by decide, pluckerChunk_add, Nat.zero_add, shapeUG234_75_75_35_3_1]
  rw [show 332 = 26 + 306 by decide, pluckerChunk_add, Nat.zero_add, shapeUG234_75_75_35_3_2]
  rw [show 306 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, shapeUG234_75_75_35_3_3]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, shapeUG234_75_75_35_3_4]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, shapeUG234_75_75_35_3_5]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, shapeUG234_75_75_35_3_6]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, shapeUG234_75_75_35_3_7]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, shapeUG234_75_75_35_3_8]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, shapeUG234_75_75_35_3_9]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, shapeUG234_75_75_35_3_10]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, shapeUG234_75_75_35_3_11]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, shapeUG234_75_75_35_3_12]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, shapeUG234_75_75_35_3_13]
  exact shapeUG234_75_75_35_3_14

end Koala7000.MiddleBanks
