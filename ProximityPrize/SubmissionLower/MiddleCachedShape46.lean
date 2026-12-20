import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats235_76_76_36 : triStatsFast 235 76 76 36 = (300366, 40807300, 14764850) := by decide +kernel

private theorem shapeRank173_235_76_76_36_0 : triRankChunk 173 76 76 36 70 166 0 = 673990 := by decide +kernel
private theorem shapeRank173_235_76_76_36_1 : triRankChunk 173 76 76 36 70 96 673990 = 5515217 := by decide +kernel
private theorem shapeRank173_235_76_76_36_2 : triRankChunk 173 76 76 36 70 26 5515217 = 14573062 := by decide +kernel
private theorem shapeRank173_235_76_76_36_3 : triRankChunk 173 76 76 36 26 0 14573062 = 15078385 := by decide +kernel
theorem shapeRank173_235_76_76_36 : triRankFastB 173 235 76 76 36 = 15078385 := by
  apply triRankFastB_of_chunk
  rw [show 235 + 1 = 70 + 166 by decide, triRankChunk_add, Nat.zero_add, shapeRank173_235_76_76_36_0]
  rw [show 166 = 70 + 96 by decide, triRankChunk_add, Nat.zero_add, shapeRank173_235_76_76_36_1]
  rw [show 96 = 70 + 26 by decide, triRankChunk_add, Nat.zero_add, shapeRank173_235_76_76_36_2]
  exact shapeRank173_235_76_76_36_3

private def cML_shapeUG235_76_76_36_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 887, 922, 956, 989, 1021, 1052, 1082, 1111, 1139, 1166, 1192, 1217, 1241, 1264, 1286, 1307, 1327, 1346, 1364, 1381, 1397, 1412, 1426, 1439, 1451, 1462, 1472, 1481, 1489, 1496, 1502, 1507, 1511, 1514, 1516]
private def rIL_shapeUG235_76_76_36_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503]
private theorem cMF_shapeUG235_76_76_36_3 : cFastB 76 76 36 311 76 76 = 1517 := by decide +kernel
private theorem root_shapeUG235_76_76_36_3 : Nat.sqrt 1517 = 38 := by decide +kernel
private theorem cm_shapeUG235_76_76_36_3 : buildCMid 76 76 36 311 (nmin (235 + 1) 76) 0 = cML_shapeUG235_76_76_36_3 := by decide +kernel
private theorem rl_shapeUG235_76_76_36_3 : buildRInf 3 1517 200 1 = rIL_shapeUG235_76_76_36_3 := by decide +kernel
private theorem shapeUG235_76_76_36_3_0 : pluckerChunk 235 76 76 36 311 3 38 cML_shapeUG235_76_76_36_3 rIL_shapeUG235_76_76_36_3 1517 26 361 0 0 = (381885, 2225040) := by decide +kernel
private theorem shapeUG235_76_76_36_3_1 : pluckerChunk 235 76 76 36 311 3 38 cML_shapeUG235_76_76_36_3 rIL_shapeUG235_76_76_36_3 1517 26 335 381885 2225040 = (2664945, 21380208) := by decide +kernel
private theorem shapeUG235_76_76_36_3_2 : pluckerChunk 235 76 76 36 311 3 38 cML_shapeUG235_76_76_36_3 rIL_shapeUG235_76_76_36_3 1517 26 309 2664945 21380208 = (8239547, 84610832) := by decide +kernel
private theorem shapeUG235_76_76_36_3_3 : pluckerChunk 235 76 76 36 311 3 38 cML_shapeUG235_76_76_36_3 rIL_shapeUG235_76_76_36_3 1517 26 283 8239547 84610832 = (15270064, 224390407) := by decide +kernel
private theorem shapeUG235_76_76_36_3_4 : pluckerChunk 235 76 76 36 311 3 38 cML_shapeUG235_76_76_36_3 rIL_shapeUG235_76_76_36_3 1517 26 257 15270064 224390407 = (21554439, 465280314) := by decide +kernel
private theorem shapeUG235_76_76_36_3_5 : pluckerChunk 235 76 76 36 311 3 38 cML_shapeUG235_76_76_36_3 rIL_shapeUG235_76_76_36_3 1517 26 231 21554439 465280314 = (26869830, 797944732) := by decide +kernel
private theorem shapeUG235_76_76_36_3_6 : pluckerChunk 235 76 76 36 311 3 38 cML_shapeUG235_76_76_36_3 rIL_shapeUG235_76_76_36_3 1517 26 205 26869830 797944732 = (31160987, 1177221851) := by decide +kernel
private theorem shapeUG235_76_76_36_3_7 : pluckerChunk 235 76 76 36 311 3 38 cML_shapeUG235_76_76_36_3 rIL_shapeUG235_76_76_36_3 1517 26 179 31160987 1177221851 = (34426652, 1549928926) := by decide +kernel
private theorem shapeUG235_76_76_36_3_8 : pluckerChunk 235 76 76 36 311 3 38 cML_shapeUG235_76_76_36_3 rIL_shapeUG235_76_76_36_3 1517 26 153 34426652 1549928926 = (36666826, 1862740527) := by decide +kernel
private theorem shapeUG235_76_76_36_3_9 : pluckerChunk 235 76 76 36 311 3 38 cML_shapeUG235_76_76_36_3 rIL_shapeUG235_76_76_36_3 1517 26 127 36666826 1862740527 = (37904972, 2066519066) := by decide +kernel
private theorem shapeUG235_76_76_36_3_10 : pluckerChunk 235 76 76 36 311 3 38 cML_shapeUG235_76_76_36_3 rIL_shapeUG235_76_76_36_3 1517 26 101 37904972 2066519066 = (38331411, 2147149435) := by decide +kernel
private theorem shapeUG235_76_76_36_3_11 : pluckerChunk 235 76 76 36 311 3 38 cML_shapeUG235_76_76_36_3 rIL_shapeUG235_76_76_36_3 1517 26 75 38331411 2147149435 = (38363661, 2154015019) := by decide +kernel
private theorem shapeUG235_76_76_36_3_12 : pluckerChunk 235 76 76 36 311 3 38 cML_shapeUG235_76_76_36_3 rIL_shapeUG235_76_76_36_3 1517 26 49 38363661 2154015019 = (38363661, 2154015019) := by decide +kernel
private theorem shapeUG235_76_76_36_3_13 : pluckerChunk 235 76 76 36 311 3 38 cML_shapeUG235_76_76_36_3 rIL_shapeUG235_76_76_36_3 1517 26 23 38363661 2154015019 = (38363661, 2154015019) := by decide +kernel
private theorem shapeUG235_76_76_36_3_14 : pluckerChunk 235 76 76 36 311 3 38 cML_shapeUG235_76_76_36_3 rIL_shapeUG235_76_76_36_3 1517 23 0 38363661 2154015019 = (38363661, 2154015019) := by decide +kernel
theorem shapeUG235_76_76_36_3 : pluckerUGFast 235 76 76 36 311 3 = (38363661, 2154015019) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG235_76_76_36_3 root_shapeUG235_76_76_36_3 cm_shapeUG235_76_76_36_3 rl_shapeUG235_76_76_36_3
  rw [show 76 + 311 = 26 + 361 by decide, pluckerChunk_add, Nat.zero_add, shapeUG235_76_76_36_3_0]
  rw [show 361 = 26 + 335 by decide, pluckerChunk_add, Nat.zero_add, shapeUG235_76_76_36_3_1]
  rw [show 335 = 26 + 309 by decide, pluckerChunk_add, Nat.zero_add, shapeUG235_76_76_36_3_2]
  rw [show 309 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, shapeUG235_76_76_36_3_3]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, shapeUG235_76_76_36_3_4]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, shapeUG235_76_76_36_3_5]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, shapeUG235_76_76_36_3_6]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, shapeUG235_76_76_36_3_7]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, shapeUG235_76_76_36_3_8]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, shapeUG235_76_76_36_3_9]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, shapeUG235_76_76_36_3_10]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, shapeUG235_76_76_36_3_11]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, shapeUG235_76_76_36_3_12]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, shapeUG235_76_76_36_3_13]
  exact shapeUG235_76_76_36_3_14

end Koala7000.MiddleBanks
