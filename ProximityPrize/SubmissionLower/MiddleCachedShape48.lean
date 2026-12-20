import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats239_74_74_34 : triStatsFast 239 74 74 34 = (291305, 40026455, 13933780) := by decide +kernel

private theorem shapeRank177_239_74_74_34_0 : triRankChunk 177 74 74 34 70 170 0 = 610476 := by decide +kernel
private theorem shapeRank177_239_74_74_34_1 : triRankChunk 177 74 74 34 70 100 610476 = 5171190 := by decide +kernel
private theorem shapeRank177_239_74_74_34_2 : triRankChunk 177 74 74 34 70 30 5171190 = 14428930 := by decide +kernel
private theorem shapeRank177_239_74_74_34_3 : triRankChunk 177 74 74 34 30 0 14428930 = 15198970 := by decide +kernel
theorem shapeRank177_239_74_74_34 : triRankFastB 177 239 74 74 34 = 15198970 := by
  apply triRankFastB_of_chunk
  rw [show 239 + 1 = 70 + 170 by decide, triRankChunk_add, Nat.zero_add, shapeRank177_239_74_74_34_0]
  rw [show 170 = 70 + 100 by decide, triRankChunk_add, Nat.zero_add, shapeRank177_239_74_74_34_1]
  rw [show 100 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, shapeRank177_239_74_74_34_2]
  exact shapeRank177_239_74_74_34_3

private def cML_shapeUG239_74_74_34_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 874, 907, 939, 970, 1000, 1029, 1057, 1084, 1110, 1135, 1159, 1182, 1204, 1225, 1245, 1264, 1282, 1299, 1315, 1330, 1344, 1357, 1369, 1380, 1390, 1399, 1407, 1414, 1420, 1425, 1429, 1432, 1434]
private def rIL_shapeUG239_74_74_34_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414]
private theorem cMF_shapeUG239_74_74_34_4 : cFastB 74 74 34 313 74 74 = 1435 := by decide +kernel
private theorem root_shapeUG239_74_74_34_4 : Nat.sqrt 1435 = 37 := by decide +kernel
private theorem cm_shapeUG239_74_74_34_4 : buildCMid 74 74 34 313 (nmin (239 + 1) 74) 0 = cML_shapeUG239_74_74_34_4 := by decide +kernel
private theorem rl_shapeUG239_74_74_34_4 : buildRInf 4 1435 200 1 = rIL_shapeUG239_74_74_34_4 := by decide +kernel
private theorem shapeUG239_74_74_34_4_0 : pluckerChunk 239 74 74 34 313 4 37 cML_shapeUG239_74_74_34_4 rIL_shapeUG239_74_74_34_4 1435 26 361 0 0 = (387072, 2642268) := by decide +kernel
private theorem shapeUG239_74_74_34_4_1 : pluckerChunk 239 74 74 34 313 4 37 cML_shapeUG239_74_74_34_4 rIL_shapeUG239_74_74_34_4 1435 26 335 387072 2642268 = (2703204, 24388323) := by decide +kernel
private theorem shapeUG239_74_74_34_4_2 : pluckerChunk 239 74 74 34 313 4 37 cML_shapeUG239_74_74_34_4 rIL_shapeUG239_74_74_34_4 1435 26 309 2703204 24388323 = (8321999, 94235553) := by decide +kernel
private theorem shapeUG239_74_74_34_4_3 : pluckerChunk 239 74 74 34 313 4 37 cML_shapeUG239_74_74_34_4 rIL_shapeUG239_74_74_34_4 1435 26 283 8321999 94235553 = (15061161, 245442093) := by decide +kernel
private theorem shapeUG239_74_74_34_4_4 : pluckerChunk 239 74 74 34 313 4 37 cML_shapeUG239_74_74_34_4 rIL_shapeUG239_74_74_34_4 1435 26 257 15061161 245442093 = (21036051, 499307434) := by decide +kernel
private theorem shapeUG239_74_74_34_4_5 : pluckerChunk 239 74 74 34 313 4 37 cML_shapeUG239_74_74_34_4 rIL_shapeUG239_74_74_34_4 1435 26 231 21036051 499307434 = (26070972, 838917428) := by decide +kernel
private theorem shapeUG239_74_74_34_4_6 : pluckerChunk 239 74 74 34 313 4 37 cML_shapeUG239_74_74_34_4 rIL_shapeUG239_74_74_34_4 1435 26 205 26070972 838917428 = (30135955, 1218192142) := by decide +kernel
private theorem shapeUG239_74_74_34_4_7 : pluckerChunk 239 74 74 34 313 4 37 cML_shapeUG239_74_74_34_4 rIL_shapeUG239_74_74_34_4 1435 26 179 30135955 1218192142 = (33230878, 1586702232) := by decide +kernel
private theorem shapeUG239_74_74_34_4_8 : pluckerChunk 239 74 74 34 313 4 37 cML_shapeUG239_74_74_34_4 rIL_shapeUG239_74_74_34_4 1435 26 153 33230878 1586702232 = (35355741, 1894004578) := by decide +kernel
private theorem shapeUG239_74_74_34_4_9 : pluckerChunk 239 74 74 34 313 4 37 cML_shapeUG239_74_74_34_4 rIL_shapeUG239_74_74_34_4 1435 26 127 35355741 1894004578 = (36527643, 2092791609) := by decide +kernel
private theorem shapeUG239_74_74_34_4_10 : pluckerChunk 239 74 74 34 313 4 37 cML_shapeUG239_74_74_34_4 rIL_shapeUG239_74_74_34_4 1435 26 101 36527643 2092791609 = (36923532, 2169641612) := by decide +kernel
private theorem shapeUG239_74_74_34_4_11 : pluckerChunk 239 74 74 34 313 4 37 cML_shapeUG239_74_74_34_4 rIL_shapeUG239_74_74_34_4 1435 26 75 36923532 2169641612 = (36950884, 2175600072) := by decide +kernel
private theorem shapeUG239_74_74_34_4_12 : pluckerChunk 239 74 74 34 313 4 37 cML_shapeUG239_74_74_34_4 rIL_shapeUG239_74_74_34_4 1435 26 49 36950884 2175600072 = (36950884, 2175600072) := by decide +kernel
private theorem shapeUG239_74_74_34_4_13 : pluckerChunk 239 74 74 34 313 4 37 cML_shapeUG239_74_74_34_4 rIL_shapeUG239_74_74_34_4 1435 26 23 36950884 2175600072 = (36950884, 2175600072) := by decide +kernel
private theorem shapeUG239_74_74_34_4_14 : pluckerChunk 239 74 74 34 313 4 37 cML_shapeUG239_74_74_34_4 rIL_shapeUG239_74_74_34_4 1435 23 0 36950884 2175600072 = (36950884, 2175600072) := by decide +kernel
theorem shapeUG239_74_74_34_4 : pluckerUGFast 239 74 74 34 313 4 = (36950884, 2175600072) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG239_74_74_34_4 root_shapeUG239_74_74_34_4 cm_shapeUG239_74_74_34_4 rl_shapeUG239_74_74_34_4
  rw [show 74 + 313 = 26 + 361 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_74_74_34_4_0]
  rw [show 361 = 26 + 335 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_74_74_34_4_1]
  rw [show 335 = 26 + 309 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_74_74_34_4_2]
  rw [show 309 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_74_74_34_4_3]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_74_74_34_4_4]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_74_74_34_4_5]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_74_74_34_4_6]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_74_74_34_4_7]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_74_74_34_4_8]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_74_74_34_4_9]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_74_74_34_4_10]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_74_74_34_4_11]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_74_74_34_4_12]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, shapeUG239_74_74_34_4_13]
  exact shapeUG239_74_74_34_4_14

end Koala7000.MiddleBanks
