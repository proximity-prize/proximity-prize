import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats240_76_76_34 : triStatsFast 240 76 76 34 = (305515, 42273945, 14968625) := by decide +kernel

private theorem shapeRank177_240_76_76_34_0 : triRankChunk 177 76 76 34 70 171 0 = 640125 := by decide +kernel
private theorem shapeRank177_240_76_76_34_1 : triRankChunk 177 76 76 34 70 101 640125 = 5355665 := by decide +kernel
private theorem shapeRank177_240_76_76_34_2 : triRankChunk 177 76 76 34 70 31 5355665 = 14945373 := by decide +kernel
private theorem shapeRank177_240_76_76_34_3 : triRankChunk 177 76 76 34 31 0 14945373 = 15788325 := by decide +kernel
theorem shapeRank177_240_76_76_34 : triRankFastB 177 240 76 76 34 = 15788325 := by
  apply triRankFastB_of_chunk
  rw [show 240 + 1 = 70 + 171 by decide, triRankChunk_add, Nat.zero_add, shapeRank177_240_76_76_34_0]
  rw [show 171 = 70 + 101 by decide, triRankChunk_add, Nat.zero_add, shapeRank177_240_76_76_34_1]
  rw [show 101 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, shapeRank177_240_76_76_34_2]
  exact shapeRank177_240_76_76_34_3

private def cML_shapeUG240_76_76_34_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 944, 977, 1009, 1040, 1070, 1099, 1127, 1154, 1180, 1205, 1229, 1252, 1274, 1295, 1315, 1334, 1352, 1369, 1385, 1400, 1414, 1427, 1439, 1450, 1460, 1469, 1477, 1484, 1490, 1495, 1499, 1502, 1504]
private def rIL_shapeUG240_76_76_34_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491]
private theorem cMF_shapeUG240_76_76_34_4 : cFastB 76 76 34 316 76 76 = 1505 := by decide +kernel
private theorem root_shapeUG240_76_76_34_4 : Nat.sqrt 1505 = 38 := by decide +kernel
private theorem cm_shapeUG240_76_76_34_4 : buildCMid 76 76 34 316 (nmin (240 + 1) 76) 0 = cML_shapeUG240_76_76_34_4 := by decide +kernel
private theorem rl_shapeUG240_76_76_34_4 : buildRInf 4 1505 200 1 = rIL_shapeUG240_76_76_34_4 := by decide +kernel
private theorem shapeUG240_76_76_34_4_0 : pluckerChunk 240 76 76 34 316 4 38 cML_shapeUG240_76_76_34_4 rIL_shapeUG240_76_76_34_4 1505 26 366 0 0 = (388801, 2654049) := by decide +kernel
private theorem shapeUG240_76_76_34_4_1 : pluckerChunk 240 76 76 34 316 4 38 cML_shapeUG240_76_76_34_4 rIL_shapeUG240_76_76_34_4 1505 26 340 388801 2654049 = (2715957, 24502713) := by decide +kernel
private theorem shapeUG240_76_76_34_4_2 : pluckerChunk 240 76 76 34 316 4 38 cML_shapeUG240_76_76_34_4 rIL_shapeUG240_76_76_34_4 1505 26 314 2715957 24502713 = (8395534, 94718121) := by decide +kernel
private theorem shapeUG240_76_76_34_4_3 : pluckerChunk 240 76 76 34 316 4 38 cML_shapeUG240_76_76_34_4 rIL_shapeUG240_76_76_34_4 1505 26 288 8395534 94718121 = (15504151, 247214392) := by decide +kernel
private theorem shapeUG240_76_76_34_4_4 : pluckerChunk 240 76 76 34 316 4 38 cML_shapeUG240_76_76_34_4 rIL_shapeUG240_76_76_34_4 1505 26 262 15504151 247214392 = (21842195, 505199398) := by decide +kernel
private theorem shapeUG240_76_76_34_4_5 : pluckerChunk 240 76 76 34 316 4 38 cML_shapeUG240_76_76_34_4 rIL_shapeUG240_76_76_34_4 1505 26 236 21842195 505199398 = (27207828, 855491224) := by decide +kernel
private theorem shapeUG240_76_76_34_4_6 : pluckerChunk 240 76 76 34 316 4 38 cML_shapeUG240_76_76_34_4 rIL_shapeUG240_76_76_34_4 1505 26 210 27207828 855491224 = (31556653, 1251779974) := by decide +kernel
private theorem shapeUG240_76_76_34_4_7 : pluckerChunk 240 76 76 34 316 4 38 cML_shapeUG240_76_76_34_4 rIL_shapeUG240_76_76_34_4 1505 26 184 31556653 1251779974 = (34888098, 1641227604) := by decide +kernel
private theorem shapeUG240_76_76_34_4_8 : pluckerChunk 240 76 76 34 316 4 38 cML_shapeUG240_76_76_34_4 rIL_shapeUG240_76_76_34_4 1505 26 158 34888098 1641227604 = (37202163, 1970930354) := by decide +kernel
private theorem shapeUG240_76_76_34_4_9 : pluckerChunk 240 76 76 34 316 4 38 cML_shapeUG240_76_76_34_4 rIL_shapeUG240_76_76_34_4 1505 26 132 37202163 1970930354 = (38513599, 2190660886) := by decide +kernel
private theorem shapeUG240_76_76_34_4_10 : pluckerChunk 240 76 76 34 316 4 38 cML_shapeUG240_76_76_34_4 rIL_shapeUG240_76_76_34_4 1505 26 106 38513599 2190660886 = (38990413, 2282284925) := by decide +kernel
private theorem shapeUG240_76_76_34_4_11 : pluckerChunk 240 76 76 34 316 4 38 cML_shapeUG240_76_76_34_4 rIL_shapeUG240_76_76_34_4 1505 26 80 38990413 2282284925 = (39034848, 2291880475) := by decide +kernel
private theorem shapeUG240_76_76_34_4_12 : pluckerChunk 240 76 76 34 316 4 38 cML_shapeUG240_76_76_34_4 rIL_shapeUG240_76_76_34_4 1505 26 54 39034848 2291880475 = (39034848, 2291880475) := by decide +kernel
private theorem shapeUG240_76_76_34_4_13 : pluckerChunk 240 76 76 34 316 4 38 cML_shapeUG240_76_76_34_4 rIL_shapeUG240_76_76_34_4 1505 26 28 39034848 2291880475 = (39034848, 2291880475) := by decide +kernel
private theorem shapeUG240_76_76_34_4_14 : pluckerChunk 240 76 76 34 316 4 38 cML_shapeUG240_76_76_34_4 rIL_shapeUG240_76_76_34_4 1505 26 2 39034848 2291880475 = (39034848, 2291880475) := by decide +kernel
private theorem shapeUG240_76_76_34_4_15 : pluckerChunk 240 76 76 34 316 4 38 cML_shapeUG240_76_76_34_4 rIL_shapeUG240_76_76_34_4 1505 2 0 39034848 2291880475 = (39034848, 2291880475) := by decide +kernel
theorem shapeUG240_76_76_34_4 : pluckerUGFast 240 76 76 34 316 4 = (39034848, 2291880475) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG240_76_76_34_4 root_shapeUG240_76_76_34_4 cm_shapeUG240_76_76_34_4 rl_shapeUG240_76_76_34_4
  rw [show 76 + 316 = 26 + 366 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_76_76_34_4_0]
  rw [show 366 = 26 + 340 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_76_76_34_4_1]
  rw [show 340 = 26 + 314 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_76_76_34_4_2]
  rw [show 314 = 26 + 288 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_76_76_34_4_3]
  rw [show 288 = 26 + 262 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_76_76_34_4_4]
  rw [show 262 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_76_76_34_4_5]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_76_76_34_4_6]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_76_76_34_4_7]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_76_76_34_4_8]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_76_76_34_4_9]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_76_76_34_4_10]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_76_76_34_4_11]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_76_76_34_4_12]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_76_76_34_4_13]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_76_76_34_4_14]
  exact shapeUG240_76_76_34_4_15

end Koala7000.MiddleBanks
