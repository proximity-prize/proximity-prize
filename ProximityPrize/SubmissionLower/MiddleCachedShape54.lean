import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats255_83_83_40 : triStatsFast 255 83 83 40 = (386958, 57094796, 20792002) := by decide +kernel

private theorem shapeRank187_255_83_83_40_0 : triRankChunk 187 83 83 40 70 186 0 = 722948 := by decide +kernel
private theorem shapeRank187_255_83_83_40_1 : triRankChunk 187 83 83 40 70 116 722948 = 5966264 := by decide +kernel
private theorem shapeRank187_255_83_83_40_2 : triRankChunk 187 83 83 40 70 46 5966264 = 18209181 := by decide +kernel
private theorem shapeRank187_255_83_83_40_3 : triRankChunk 187 83 83 40 46 0 18209181 = 20854219 := by decide +kernel
theorem shapeRank187_255_83_83_40 : triRankFastB 187 255 83 83 40 = 20854219 := by
  apply triRankFastB_of_chunk
  rw [show 255 + 1 = 70 + 186 by decide, triRankChunk_add, Nat.zero_add, shapeRank187_255_83_83_40_0]
  rw [show 186 = 70 + 116 by decide, triRankChunk_add, Nat.zero_add, shapeRank187_255_83_83_40_1]
  rw [show 116 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, shapeRank187_255_83_83_40_2]
  exact shapeRank187_255_83_83_40_3

private def cML_shapeUG255_83_83_40_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1024, 1063, 1101, 1138, 1174, 1209, 1243, 1276, 1308, 1339, 1369, 1398, 1426, 1453, 1479, 1504, 1528, 1551, 1573, 1594, 1614, 1633, 1651, 1668, 1684, 1699, 1713, 1726, 1738, 1749, 1759, 1768, 1776, 1783, 1789, 1794, 1798, 1801, 1803]
private def rIL_shapeUG255_83_83_40_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776]
private theorem cMF_shapeUG255_83_83_40_4 : cFastB 83 83 40 338 83 83 = 1804 := by decide +kernel
private theorem root_shapeUG255_83_83_40_4 : Nat.sqrt 1804 = 42 := by decide +kernel
private theorem cm_shapeUG255_83_83_40_4 : buildCMid 83 83 40 338 (nmin (255 + 1) 83) 0 = cML_shapeUG255_83_83_40_4 := by decide +kernel
private theorem rl_shapeUG255_83_83_40_4 : buildRInf 4 1804 200 1 = rIL_shapeUG255_83_83_40_4 := by decide +kernel
private theorem shapeUG255_83_83_40_4_0 : pluckerChunk 255 83 83 40 338 4 42 cML_shapeUG255_83_83_40_4 rIL_shapeUG255_83_83_40_4 1804 26 395 0 0 = (414736, 2830764) := by decide +kernel
private theorem shapeUG255_83_83_40_4_1 : pluckerChunk 255 83 83 40 338 4 42 cML_shapeUG255_83_83_40_4 rIL_shapeUG255_83_83_40_4 1804 26 369 414736 2830764 = (2907252, 26218563) := by decide +kernel
private theorem shapeUG255_83_83_40_4_2 : pluckerChunk 255 83 83 40 338 4 42 cML_shapeUG255_83_83_40_4 rIL_shapeUG255_83_83_40_4 1804 26 343 2907252 26218563 = (9044009, 101717598) := by decide +kernel
private theorem shapeUG255_83_83_40_4_3 : pluckerChunk 255 83 83 40 338 4 42 cML_shapeUG255_83_83_40_4 rIL_shapeUG255_83_83_40_4 1804 26 317 9044009 101717598 = (18150639, 268267956) := by decide +kernel
private theorem shapeUG255_83_83_40_4_4 : pluckerChunk 255 83 83 40 338 4 42 cML_shapeUG255_83_83_40_4 rIL_shapeUG255_83_83_40_4 1804 26 291 18150639 268267956 = (26585626, 559367860) := by decide +kernel
private theorem shapeUG255_83_83_40_4_5 : pluckerChunk 255 83 83 40 338 4 42 cML_shapeUG255_83_83_40_4 rIL_shapeUG255_83_83_40_4 1804 26 265 26585626 559367860 = (33935243, 980296398) := by decide +kernel
private theorem shapeUG255_83_83_40_4_6 : pluckerChunk 255 83 83 40 338 4 42 cML_shapeUG255_83_83_40_4 rIL_shapeUG255_83_83_40_4 1804 26 239 33935243 980296398 = (40076469, 1489195308) := by decide +kernel
private theorem shapeUG255_83_83_40_4_7 : pluckerChunk 255 83 83 40 338 4 42 cML_shapeUG255_83_83_40_4 rIL_shapeUG255_83_83_40_4 1804 26 213 40076469 1489195308 = (44998191, 2024147258) := by decide +kernel
private theorem shapeUG255_83_83_40_4_8 : pluckerChunk 255 83 83 40 338 4 42 cML_shapeUG255_83_83_40_4 rIL_shapeUG255_83_83_40_4 1804 26 187 44998191 2024147258 = (48700409, 2521738040) := by decide +kernel
private theorem shapeUG255_83_83_40_4_9 : pluckerChunk 255 83 83 40 338 4 42 cML_shapeUG255_83_83_40_4 rIL_shapeUG255_83_83_40_4 1804 26 161 48700409 2521738040 = (51183518, 2918622550) := by decide +kernel
private theorem shapeUG255_83_83_40_4_10 : pluckerChunk 255 83 83 40 338 4 42 cML_shapeUG255_83_83_40_4 rIL_shapeUG255_83_83_40_4 1804 26 135 51183518 2918622550 = (52504162, 3162603996) := by decide +kernel
private theorem shapeUG255_83_83_40_4_11 : pluckerChunk 255 83 83 40 338 4 42 cML_shapeUG255_83_83_40_4 rIL_shapeUG255_83_83_40_4 1804 26 109 52504162 3162603996 = (52931134, 3252059864) := by decide +kernel
private theorem shapeUG255_83_83_40_4_12 : pluckerChunk 255 83 83 40 338 4 42 cML_shapeUG255_83_83_40_4 rIL_shapeUG255_83_83_40_4 1804 26 83 52931134 3252059864 = (52957230, 3258166596) := by decide +kernel
private theorem shapeUG255_83_83_40_4_13 : pluckerChunk 255 83 83 40 338 4 42 cML_shapeUG255_83_83_40_4 rIL_shapeUG255_83_83_40_4 1804 26 57 52957230 3258166596 = (52957230, 3258166596) := by decide +kernel
private theorem shapeUG255_83_83_40_4_14 : pluckerChunk 255 83 83 40 338 4 42 cML_shapeUG255_83_83_40_4 rIL_shapeUG255_83_83_40_4 1804 26 31 52957230 3258166596 = (52957230, 3258166596) := by decide +kernel
private theorem shapeUG255_83_83_40_4_15 : pluckerChunk 255 83 83 40 338 4 42 cML_shapeUG255_83_83_40_4 rIL_shapeUG255_83_83_40_4 1804 26 5 52957230 3258166596 = (52957230, 3258166596) := by decide +kernel
private theorem shapeUG255_83_83_40_4_16 : pluckerChunk 255 83 83 40 338 4 42 cML_shapeUG255_83_83_40_4 rIL_shapeUG255_83_83_40_4 1804 5 0 52957230 3258166596 = (52957230, 3258166596) := by decide +kernel
theorem shapeUG255_83_83_40_4 : pluckerUGFast 255 83 83 40 338 4 = (52957230, 3258166596) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG255_83_83_40_4 root_shapeUG255_83_83_40_4 cm_shapeUG255_83_83_40_4 rl_shapeUG255_83_83_40_4
  rw [show 83 + 338 = 26 + 395 by decide, pluckerChunk_add, Nat.zero_add, shapeUG255_83_83_40_4_0]
  rw [show 395 = 26 + 369 by decide, pluckerChunk_add, Nat.zero_add, shapeUG255_83_83_40_4_1]
  rw [show 369 = 26 + 343 by decide, pluckerChunk_add, Nat.zero_add, shapeUG255_83_83_40_4_2]
  rw [show 343 = 26 + 317 by decide, pluckerChunk_add, Nat.zero_add, shapeUG255_83_83_40_4_3]
  rw [show 317 = 26 + 291 by decide, pluckerChunk_add, Nat.zero_add, shapeUG255_83_83_40_4_4]
  rw [show 291 = 26 + 265 by decide, pluckerChunk_add, Nat.zero_add, shapeUG255_83_83_40_4_5]
  rw [show 265 = 26 + 239 by decide, pluckerChunk_add, Nat.zero_add, shapeUG255_83_83_40_4_6]
  rw [show 239 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, shapeUG255_83_83_40_4_7]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, shapeUG255_83_83_40_4_8]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, shapeUG255_83_83_40_4_9]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, shapeUG255_83_83_40_4_10]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, shapeUG255_83_83_40_4_11]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, shapeUG255_83_83_40_4_12]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, shapeUG255_83_83_40_4_13]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, shapeUG255_83_83_40_4_14]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, shapeUG255_83_83_40_4_15]
  exact shapeUG255_83_83_40_4_16

end Koala7000.MiddleBanks
