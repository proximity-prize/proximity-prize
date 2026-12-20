import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats238_77_77_36 : triStatsFast 238 77 77 36 = (311577, 42872788, 15507218) := by decide +kernel

private theorem shapeRank175_238_77_77_36_0 : triRankChunk 175 77 77 36 70 169 0 = 675698 := by decide +kernel
private theorem shapeRank175_238_77_77_36_1 : triRankChunk 175 77 77 36 70 99 675698 = 5555399 := by decide +kernel
private theorem shapeRank175_238_77_77_36_2 : triRankChunk 175 77 77 36 70 29 5555399 = 15102216 := by decide +kernel
private theorem shapeRank175_238_77_77_36_3 : triRankChunk 175 77 77 36 29 0 15102216 = 15794446 := by decide +kernel
theorem shapeRank175_238_77_77_36 : triRankFastB 175 238 77 77 36 = 15794446 := by
  apply triRankFastB_of_chunk
  rw [show 238 + 1 = 70 + 169 by decide, triRankChunk_add, Nat.zero_add, shapeRank175_238_77_77_36_0]
  rw [show 169 = 70 + 99 by decide, triRankChunk_add, Nat.zero_add, shapeRank175_238_77_77_36_1]
  rw [show 99 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, shapeRank175_238_77_77_36_2]
  exact shapeRank175_238_77_77_36_3

private def cML_shapeUG238_77_77_36_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 924, 959, 993, 1026, 1058, 1089, 1119, 1148, 1176, 1203, 1229, 1254, 1278, 1301, 1323, 1344, 1364, 1383, 1401, 1418, 1434, 1449, 1463, 1476, 1488, 1499, 1509, 1518, 1526, 1533, 1539, 1544, 1548, 1551, 1553]
private def rIL_shapeUG238_77_77_36_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542]
private theorem cMF_shapeUG238_77_77_36_3 : cFastB 77 77 36 315 77 77 = 1554 := by decide +kernel
private theorem root_shapeUG238_77_77_36_3 : Nat.sqrt 1554 = 39 := by decide +kernel
private theorem cm_shapeUG238_77_77_36_3 : buildCMid 77 77 36 315 (nmin (238 + 1) 77) 0 = cML_shapeUG238_77_77_36_3 := by decide +kernel
private theorem rl_shapeUG238_77_77_36_3 : buildRInf 3 1554 200 1 = rIL_shapeUG238_77_77_36_3 := by decide +kernel
private theorem shapeUG238_77_77_36_3_0 : pluckerChunk 238 77 77 36 315 3 39 cML_shapeUG238_77_77_36_3 rIL_shapeUG238_77_77_36_3 1554 26 366 0 0 = (387072, 2255196) := by decide +kernel
private theorem shapeUG238_77_77_36_3_1 : pluckerChunk 238 77 77 36 315 3 39 cML_shapeUG238_77_77_36_3 rIL_shapeUG238_77_77_36_3 1554 26 340 387072 2255196 = (2703204, 21685119) := by decide +kernel
private theorem shapeUG238_77_77_36_3_2 : pluckerChunk 238 77 77 36 315 3 39 cML_shapeUG238_77_77_36_3 rIL_shapeUG238_77_77_36_3 1554 26 314 2703204 21685119 = (8371637, 85886171) := by decide +kernel
private theorem shapeUG238_77_77_36_3_3 : pluckerChunk 238 77 77 36 315 3 39 cML_shapeUG238_77_77_36_3 rIL_shapeUG238_77_77_36_3 1554 26 288 8371637 85886171 = (15693640, 228194657) := by decide +kernel
private theorem shapeUG238_77_77_36_3_4 : pluckerChunk 238 77 77 36 315 3 39 cML_shapeUG238_77_77_36_3 rIL_shapeUG238_77_77_36_3 1554 26 262 15693640 228194657 = (22267648, 474647552) := by decide +kernel
private theorem shapeUG238_77_77_36_3_5 : pluckerChunk 238 77 77 36 315 3 39 cML_shapeUG238_77_77_36_3 rIL_shapeUG238_77_77_36_3 1554 26 236 22267648 474647552 = (27858228, 818468673) := by decide +kernel
private theorem shapeUG238_77_77_36_3_6 : pluckerChunk 238 77 77 36 315 3 39 cML_shapeUG238_77_77_36_3 rIL_shapeUG238_77_77_36_3 1554 26 210 27858228 818468673 = (32400298, 1214931090) := by decide +kernel
private theorem shapeUG238_77_77_36_3_7 : pluckerChunk 238 77 77 36 315 3 39 cML_shapeUG238_77_77_36_3 rIL_shapeUG238_77_77_36_3 1554 26 184 32400298 1214931090 = (35891864, 1609641991) := by decide +kernel
private theorem shapeUG238_77_77_36_3_8 : pluckerChunk 238 77 77 36 315 3 39 cML_shapeUG238_77_77_36_3 rIL_shapeUG238_77_77_36_3 1554 26 158 35891864 1609641991 = (38332926, 1947975168) := by decide +kernel
private theorem shapeUG238_77_77_36_3_9 : pluckerChunk 238 77 77 36 315 3 39 cML_shapeUG238_77_77_36_3 rIL_shapeUG238_77_77_36_3 1554 26 132 38332926 1947975168 = (39739043, 2178072761) := by decide +kernel
private theorem shapeUG238_77_77_36_3_10 : pluckerChunk 238 77 77 36 315 3 39 cML_shapeUG238_77_77_36_3 rIL_shapeUG238_77_77_36_3 1554 26 106 39739043 2178072761 = (40274487, 2278845998) := by decide +kernel
private theorem shapeUG238_77_77_36_3_11 : pluckerChunk 238 77 77 36 315 3 39 cML_shapeUG238_77_77_36_3 rIL_shapeUG238_77_77_36_3 1554 26 80 40274487 2278845998 = (40334019, 2291468289) := by decide +kernel
private theorem shapeUG238_77_77_36_3_12 : pluckerChunk 238 77 77 36 315 3 39 cML_shapeUG238_77_77_36_3 rIL_shapeUG238_77_77_36_3 1554 26 54 40334019 2291468289 = (40334019, 2291468289) := by decide +kernel
private theorem shapeUG238_77_77_36_3_13 : pluckerChunk 238 77 77 36 315 3 39 cML_shapeUG238_77_77_36_3 rIL_shapeUG238_77_77_36_3 1554 26 28 40334019 2291468289 = (40334019, 2291468289) := by decide +kernel
private theorem shapeUG238_77_77_36_3_14 : pluckerChunk 238 77 77 36 315 3 39 cML_shapeUG238_77_77_36_3 rIL_shapeUG238_77_77_36_3 1554 26 2 40334019 2291468289 = (40334019, 2291468289) := by decide +kernel
private theorem shapeUG238_77_77_36_3_15 : pluckerChunk 238 77 77 36 315 3 39 cML_shapeUG238_77_77_36_3 rIL_shapeUG238_77_77_36_3 1554 2 0 40334019 2291468289 = (40334019, 2291468289) := by decide +kernel
theorem shapeUG238_77_77_36_3 : pluckerUGFast 238 77 77 36 315 3 = (40334019, 2291468289) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG238_77_77_36_3 root_shapeUG238_77_77_36_3 cm_shapeUG238_77_77_36_3 rl_shapeUG238_77_77_36_3
  rw [show 77 + 315 = 26 + 366 by decide, pluckerChunk_add, Nat.zero_add, shapeUG238_77_77_36_3_0]
  rw [show 366 = 26 + 340 by decide, pluckerChunk_add, Nat.zero_add, shapeUG238_77_77_36_3_1]
  rw [show 340 = 26 + 314 by decide, pluckerChunk_add, Nat.zero_add, shapeUG238_77_77_36_3_2]
  rw [show 314 = 26 + 288 by decide, pluckerChunk_add, Nat.zero_add, shapeUG238_77_77_36_3_3]
  rw [show 288 = 26 + 262 by decide, pluckerChunk_add, Nat.zero_add, shapeUG238_77_77_36_3_4]
  rw [show 262 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, shapeUG238_77_77_36_3_5]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, shapeUG238_77_77_36_3_6]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, shapeUG238_77_77_36_3_7]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, shapeUG238_77_77_36_3_8]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, shapeUG238_77_77_36_3_9]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, shapeUG238_77_77_36_3_10]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, shapeUG238_77_77_36_3_11]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, shapeUG238_77_77_36_3_12]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, shapeUG238_77_77_36_3_13]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, shapeUG238_77_77_36_3_14]
  exact shapeUG238_77_77_36_3_15

end Koala7000.MiddleBanks
