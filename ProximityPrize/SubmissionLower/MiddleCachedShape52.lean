import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats244_77_77_36 : triStatsFast 244 77 77 36 = (320901, 45124534, 15983408) := by decide +kernel

private theorem shapeRank179_244_77_77_36_0 : triRankChunk 179 77 77 36 70 175 0 = 619400 := by decide +kernel
private theorem shapeRank179_244_77_77_36_1 : triRankChunk 179 77 77 36 70 105 619400 = 5321076 := by decide +kernel
private theorem shapeRank179_244_77_77_36_2 : triRankChunk 179 77 77 36 70 35 5321076 = 15466110 := by decide +kernel
private theorem shapeRank179_244_77_77_36_3 : triRankChunk 179 77 77 36 35 0 15466110 = 16658805 := by decide +kernel
theorem shapeRank179_244_77_77_36 : triRankFastB 179 244 77 77 36 = 16658805 := by
  apply triRankFastB_of_chunk
  rw [show 244 + 1 = 70 + 175 by decide, triRankChunk_add, Nat.zero_add, shapeRank179_244_77_77_36_0]
  rw [show 175 = 70 + 105 by decide, triRankChunk_add, Nat.zero_add, shapeRank179_244_77_77_36_1]
  rw [show 105 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, shapeRank179_244_77_77_36_2]
  exact shapeRank179_244_77_77_36_3

private def cML_shapeUG244_77_77_36_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 924, 959, 993, 1026, 1058, 1089, 1119, 1148, 1176, 1203, 1229, 1254, 1278, 1301, 1323, 1344, 1364, 1383, 1401, 1418, 1434, 1449, 1463, 1476, 1488, 1499, 1509, 1518, 1526, 1533, 1539, 1544, 1548, 1551, 1553]
private def rIL_shapeUG244_77_77_36_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542]
private theorem cMF_shapeUG244_77_77_36_3 : cFastB 77 77 36 321 77 77 = 1554 := by decide +kernel
private theorem root_shapeUG244_77_77_36_3 : Nat.sqrt 1554 = 39 := by decide +kernel
private theorem cm_shapeUG244_77_77_36_3 : buildCMid 77 77 36 321 (nmin (244 + 1) 77) 0 = cML_shapeUG244_77_77_36_3 := by decide +kernel
private theorem rl_shapeUG244_77_77_36_3 : buildRInf 3 1554 200 1 = rIL_shapeUG244_77_77_36_3 := by decide +kernel
private theorem shapeUG244_77_77_36_3_0 : pluckerChunk 244 77 77 36 321 3 39 cML_shapeUG244_77_77_36_3 rIL_shapeUG244_77_77_36_3 1554 26 372 0 0 = (397446, 2315508) := by decide +kernel
private theorem shapeUG244_77_77_36_3_1 : pluckerChunk 244 77 77 36 321 3 39 cML_shapeUG244_77_77_36_3 rIL_shapeUG244_77_77_36_3 1554 26 346 397446 2315508 = (2779722, 22294941) := by decide +kernel
private theorem shapeUG244_77_77_36_3_2 : pluckerChunk 244 77 77 36 321 3 39 cML_shapeUG244_77_77_36_3 rIL_shapeUG244_77_77_36_3 1554 26 320 2779722 22294941 = (8622719, 88431077) := by decide +kernel
private theorem shapeUG244_77_77_36_3_3 : pluckerChunk 244 77 77 36 321 3 39 cML_shapeUG244_77_77_36_3 rIL_shapeUG244_77_77_36_3 1554 26 294 8622719 88431077 = (16187146, 235413557) := by decide +kernel
private theorem shapeUG244_77_77_36_3_4 : pluckerChunk 244 77 77 36 321 3 39 cML_shapeUG244_77_77_36_3 rIL_shapeUG244_77_77_36_3 1554 26 268 16187146 235413557 = (23003578, 491028416) := by decide +kernel
private theorem shapeUG244_77_77_36_3_5 : pluckerChunk 244 77 77 36 321 3 39 cML_shapeUG244_77_77_36_3 rIL_shapeUG244_77_77_36_3 1554 26 242 23003578 491028416 = (28836582, 849912069) := by decide +kernel
private theorem shapeUG244_77_77_36_3_6 : pluckerChunk 244 77 77 36 321 3 39 cML_shapeUG244_77_77_36_3 rIL_shapeUG244_77_77_36_3 1554 26 216 28836582 849912069 = (33621076, 1267728078) := by decide +kernel
private theorem shapeUG244_77_77_36_3_7 : pluckerChunk 244 77 77 36 321 3 39 cML_shapeUG244_77_77_36_3 rIL_shapeUG244_77_77_36_3 1554 26 190 33621076 1267728078 = (37355066, 1690095595) := by decide +kernel
private theorem shapeUG244_77_77_36_3_8 : pluckerChunk 244 77 77 36 321 3 39 cML_shapeUG244_77_77_36_3 rIL_shapeUG244_77_77_36_3 1554 26 164 37355066 1690095595 = (40038552, 2062388412) := by decide +kernel
private theorem shapeUG244_77_77_36_3_9 : pluckerChunk 244 77 77 36 321 3 39 cML_shapeUG244_77_77_36_3 rIL_shapeUG244_77_77_36_3 1554 26 138 40038552 2062388412 = (41677299, 2331010254) := by decide +kernel
private theorem shapeUG244_77_77_36_3_10 : pluckerChunk 244 77 77 36 321 3 39 cML_shapeUG244_77_77_36_3 rIL_shapeUG244_77_77_36_3 1554 26 112 41677299 2331010254 = (42386891, 2464803221) := by decide +kernel
private theorem shapeUG244_77_77_36_3_11 : pluckerChunk 244 77 77 36 321 3 39 cML_shapeUG244_77_77_36_3 rIL_shapeUG244_77_77_36_3 1554 26 86 42386891 2464803221 = (42509715, 2490919263) := by decide +kernel
private theorem shapeUG244_77_77_36_3_12 : pluckerChunk 244 77 77 36 321 3 39 cML_shapeUG244_77_77_36_3 rIL_shapeUG244_77_77_36_3 1554 26 60 42509715 2490919263 = (42509727, 2490922170) := by decide +kernel
private theorem shapeUG244_77_77_36_3_13 : pluckerChunk 244 77 77 36 321 3 39 cML_shapeUG244_77_77_36_3 rIL_shapeUG244_77_77_36_3 1554 26 34 42509727 2490922170 = (42509727, 2490922170) := by decide +kernel
private theorem shapeUG244_77_77_36_3_14 : pluckerChunk 244 77 77 36 321 3 39 cML_shapeUG244_77_77_36_3 rIL_shapeUG244_77_77_36_3 1554 26 8 42509727 2490922170 = (42509727, 2490922170) := by decide +kernel
private theorem shapeUG244_77_77_36_3_15 : pluckerChunk 244 77 77 36 321 3 39 cML_shapeUG244_77_77_36_3 rIL_shapeUG244_77_77_36_3 1554 8 0 42509727 2490922170 = (42509727, 2490922170) := by decide +kernel
theorem shapeUG244_77_77_36_3 : pluckerUGFast 244 77 77 36 321 3 = (42509727, 2490922170) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG244_77_77_36_3 root_shapeUG244_77_77_36_3 cm_shapeUG244_77_77_36_3 rl_shapeUG244_77_77_36_3
  rw [show 77 + 321 = 26 + 372 by decide, pluckerChunk_add, Nat.zero_add, shapeUG244_77_77_36_3_0]
  rw [show 372 = 26 + 346 by decide, pluckerChunk_add, Nat.zero_add, shapeUG244_77_77_36_3_1]
  rw [show 346 = 26 + 320 by decide, pluckerChunk_add, Nat.zero_add, shapeUG244_77_77_36_3_2]
  rw [show 320 = 26 + 294 by decide, pluckerChunk_add, Nat.zero_add, shapeUG244_77_77_36_3_3]
  rw [show 294 = 26 + 268 by decide, pluckerChunk_add, Nat.zero_add, shapeUG244_77_77_36_3_4]
  rw [show 268 = 26 + 242 by decide, pluckerChunk_add, Nat.zero_add, shapeUG244_77_77_36_3_5]
  rw [show 242 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, shapeUG244_77_77_36_3_6]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, shapeUG244_77_77_36_3_7]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, shapeUG244_77_77_36_3_8]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, shapeUG244_77_77_36_3_9]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, shapeUG244_77_77_36_3_10]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, shapeUG244_77_77_36_3_11]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, shapeUG244_77_77_36_3_12]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, shapeUG244_77_77_36_3_13]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, shapeUG244_77_77_36_3_14]
  exact shapeUG244_77_77_36_3_15

end Koala7000.MiddleBanks
