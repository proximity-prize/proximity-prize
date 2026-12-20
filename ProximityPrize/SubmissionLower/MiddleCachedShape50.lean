import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats240_75_75_34 : triStatsFast 240 75 75 34 = (299145, 41323415, 14484505) := by decide +kernel

private theorem shapeRank177_240_75_75_34_0 : triRankChunk 177 75 75 34 70 171 0 = 611715 := by decide +kernel
private theorem shapeRank177_240_75_75_34_1 : triRankChunk 177 75 75 34 70 101 611715 = 5207520 := by decide +kernel
private theorem shapeRank177_240_75_75_34_2 : triRankChunk 177 75 75 34 70 31 5207520 = 14652118 := by decide +kernel
private theorem shapeRank177_240_75_75_34_3 : triRankChunk 177 75 75 34 31 0 14652118 = 15495070 := by decide +kernel
theorem shapeRank177_240_75_75_34 : triRankFastB 177 240 75 75 34 = 15495070 := by
  apply triRankFastB_of_chunk
  rw [show 240 + 1 = 70 + 171 by decide, triRankChunk_add, Nat.zero_add, shapeRank177_240_75_75_34_0]
  rw [show 171 = 70 + 101 by decide, triRankChunk_add, Nat.zero_add, shapeRank177_240_75_75_34_1]
  rw [show 101 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, shapeRank177_240_75_75_34_2]
  exact shapeRank177_240_75_75_34_3

private def cML_shapeUG240_75_75_34_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 909, 942, 974, 1005, 1035, 1064, 1092, 1119, 1145, 1170, 1194, 1217, 1239, 1260, 1280, 1299, 1317, 1334, 1350, 1365, 1379, 1392, 1404, 1415, 1425, 1434, 1442, 1449, 1455, 1460, 1464, 1467, 1469]
private def rIL_shapeUG240_75_75_34_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452]
private theorem cMF_shapeUG240_75_75_34_4 : cFastB 75 75 34 315 75 75 = 1470 := by decide +kernel
private theorem root_shapeUG240_75_75_34_4 : Nat.sqrt 1470 = 38 := by decide +kernel
private theorem cm_shapeUG240_75_75_34_4 : buildCMid 75 75 34 315 (nmin (240 + 1) 75) 0 = cML_shapeUG240_75_75_34_4 := by decide +kernel
private theorem rl_shapeUG240_75_75_34_4 : buildRInf 4 1470 200 1 = rIL_shapeUG240_75_75_34_4 := by decide +kernel
private theorem shapeUG240_75_75_34_4_0 : pluckerChunk 240 75 75 34 315 4 38 cML_shapeUG240_75_75_34_4 rIL_shapeUG240_75_75_34_4 1470 26 364 0 0 = (388801, 2654049) := by decide +kernel
private theorem shapeUG240_75_75_34_4_1 : pluckerChunk 240 75 75 34 315 4 38 cML_shapeUG240_75_75_34_4 rIL_shapeUG240_75_75_34_4 1470 26 338 388801 2654049 = (2715957, 24502713) := by decide +kernel
private theorem shapeUG240_75_75_34_4_2 : pluckerChunk 240 75 75 34 315 4 38 cML_shapeUG240_75_75_34_4 rIL_shapeUG240_75_75_34_4 1470 26 312 2715957 24502713 = (8382794, 94711609) := by decide +kernel
private theorem shapeUG240_75_75_34_4_3 : pluckerChunk 240 75 75 34 315 4 38 cML_shapeUG240_75_75_34_4 rIL_shapeUG240_75_75_34_4 1470 26 286 8382794 94711609 = (15325792, 246985949) := by decide +kernel
private theorem shapeUG240_75_75_34_4_4 : pluckerChunk 240 75 75 34 315 4 38 cML_shapeUG240_75_75_34_4 rIL_shapeUG240_75_75_34_4 1470 26 260 15325792 246985949 = (21501059, 503770891) := by decide +kernel
private theorem shapeUG240_75_75_34_4_5 : pluckerChunk 240 75 75 34 315 4 38 cML_shapeUG240_75_75_34_4 rIL_shapeUG240_75_75_34_4 1470 26 234 21501059 503770891 = (26719641, 850098470) := by decide +kernel
private theorem shapeUG240_75_75_34_4_6 : pluckerChunk 240 75 75 34 315 4 38 cML_shapeUG240_75_75_34_4 rIL_shapeUG240_75_75_34_4 1470 26 208 26719641 850098470 = (30944797, 1239715217) := by decide +kernel
private theorem shapeUG240_75_75_34_4_7 : pluckerChunk 240 75 75 34 315 4 38 cML_shapeUG240_75_75_34_4 rIL_shapeUG240_75_75_34_4 1470 26 182 30944797 1239715217 = (34176233, 1620981336) := by decide +kernel
private theorem shapeUG240_75_75_34_4_8 : pluckerChunk 240 75 75 34 315 4 38 cML_shapeUG240_75_75_34_4 rIL_shapeUG240_75_75_34_4 1470 26 156 34176233 1620981336 = (36413949, 1942223387) := by decide +kernel
private theorem shapeUG240_75_75_34_4_9 : pluckerChunk 240 75 75 34 315 4 38 cML_shapeUG240_75_75_34_4 rIL_shapeUG240_75_75_34_4 1470 26 130 36413949 1942223387 = (37672696, 2154460011) := by decide +kernel
private theorem shapeUG240_75_75_34_4_10 : pluckerChunk 240 75 75 34 315 4 38 cML_shapeUG240_75_75_34_4 rIL_shapeUG240_75_75_34_4 1470 26 104 37672696 2154460011 = (38120481, 2240957687) := by decide +kernel
private theorem shapeUG240_75_75_34_4_11 : pluckerChunk 240 75 75 34 315 4 38 cML_shapeUG240_75_75_34_4 rIL_shapeUG240_75_75_34_4 1470 26 78 38120481 2240957687 = (38158665, 2249239507) := by decide +kernel
private theorem shapeUG240_75_75_34_4_12 : pluckerChunk 240 75 75 34 315 4 38 cML_shapeUG240_75_75_34_4 rIL_shapeUG240_75_75_34_4 1470 26 52 38158665 2249239507 = (38158665, 2249239507) := by decide +kernel
private theorem shapeUG240_75_75_34_4_13 : pluckerChunk 240 75 75 34 315 4 38 cML_shapeUG240_75_75_34_4 rIL_shapeUG240_75_75_34_4 1470 26 26 38158665 2249239507 = (38158665, 2249239507) := by decide +kernel
private theorem shapeUG240_75_75_34_4_14 : pluckerChunk 240 75 75 34 315 4 38 cML_shapeUG240_75_75_34_4 rIL_shapeUG240_75_75_34_4 1470 26 0 38158665 2249239507 = (38158665, 2249239507) := by decide +kernel
theorem shapeUG240_75_75_34_4 : pluckerUGFast 240 75 75 34 315 4 = (38158665, 2249239507) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG240_75_75_34_4 root_shapeUG240_75_75_34_4 cm_shapeUG240_75_75_34_4 rl_shapeUG240_75_75_34_4
  rw [show 75 + 315 = 26 + 364 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_75_75_34_4_0]
  rw [show 364 = 26 + 338 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_75_75_34_4_1]
  rw [show 338 = 26 + 312 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_75_75_34_4_2]
  rw [show 312 = 26 + 286 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_75_75_34_4_3]
  rw [show 286 = 26 + 260 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_75_75_34_4_4]
  rw [show 260 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_75_75_34_4_5]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_75_75_34_4_6]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_75_75_34_4_7]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_75_75_34_4_8]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_75_75_34_4_9]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_75_75_34_4_10]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_75_75_34_4_11]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_75_75_34_4_12]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, shapeUG240_75_75_34_4_13]
  exact shapeUG240_75_75_34_4_14

end Koala7000.MiddleBanks
