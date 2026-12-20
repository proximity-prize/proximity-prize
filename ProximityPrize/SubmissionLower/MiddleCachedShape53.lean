import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats254_81_81_40 : triStatsFast 254 81 81 40 = (369369, 54142550, 19390294) := by decide +kernel

private theorem shapeRank187_254_81_81_40_0 : triRankChunk 187 81 81 40 70 185 0 = 688776 := by decide +kernel
private theorem shapeRank187_254_81_81_40_1 : triRankChunk 187 81 81 40 70 115 688776 = 5759438 := by decide +kernel
private theorem shapeRank187_254_81_81_40_2 : triRankChunk 187 81 81 40 70 45 5759438 = 17593550 := by decide +kernel
private theorem shapeRank187_254_81_81_40_3 : triRankChunk 187 81 81 40 45 0 17593550 = 20086350 := by decide +kernel
theorem shapeRank187_254_81_81_40 : triRankFastB 187 254 81 81 40 = 20086350 := by
  apply triRankFastB_of_chunk
  rw [show 254 + 1 = 70 + 185 by decide, triRankChunk_add, Nat.zero_add, shapeRank187_254_81_81_40_0]
  rw [show 185 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, shapeRank187_254_81_81_40_1]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, shapeRank187_254_81_81_40_2]
  exact shapeRank187_254_81_81_40_3

private def cML_shapeUG254_81_81_40_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 942, 981, 1019, 1056, 1092, 1127, 1161, 1194, 1226, 1257, 1287, 1316, 1344, 1371, 1397, 1422, 1446, 1469, 1491, 1512, 1532, 1551, 1569, 1586, 1602, 1617, 1631, 1644, 1656, 1667, 1677, 1686, 1694, 1701, 1707, 1712, 1716, 1719, 1721]
private def rIL_shapeUG254_81_81_40_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692]
private theorem cMF_shapeUG254_81_81_40_4 : cFastB 81 81 40 335 81 81 = 1722 := by decide +kernel
private theorem root_shapeUG254_81_81_40_4 : Nat.sqrt 1722 = 41 := by decide +kernel
private theorem cm_shapeUG254_81_81_40_4 : buildCMid 81 81 40 335 (nmin (254 + 1) 81) 0 = cML_shapeUG254_81_81_40_4 := by decide +kernel
private theorem rl_shapeUG254_81_81_40_4 : buildRInf 4 1722 200 1 = rIL_shapeUG254_81_81_40_4 := by decide +kernel
private theorem shapeUG254_81_81_40_4_0 : pluckerChunk 254 81 81 40 335 4 41 cML_shapeUG254_81_81_40_4 rIL_shapeUG254_81_81_40_4 1722 26 390 0 0 = (413007, 2818983) := by decide +kernel
private theorem shapeUG254_81_81_40_4_1 : pluckerChunk 254 81 81 40 335 4 41 cML_shapeUG254_81_81_40_4 rIL_shapeUG254_81_81_40_4 1722 26 364 413007 2818983 = (2894499, 26104173) := by decide +kernel
private theorem shapeUG254_81_81_40_4_2 : pluckerChunk 254 81 81 40 335 4 41 cML_shapeUG254_81_81_40_4 rIL_shapeUG254_81_81_40_4 1722 26 338 2894499 26104173 = (9002149, 101251587) := by decide +kernel
private theorem shapeUG254_81_81_40_4_3 : pluckerChunk 254 81 81 40 335 4 41 cML_shapeUG254_81_81_40_4 rIL_shapeUG254_81_81_40_4 1722 26 312 9002149 101251587 = (17723091, 266627374) := by decide +kernel
private theorem shapeUG254_81_81_40_4_4 : pluckerChunk 254 81 81 40 335 4 41 cML_shapeUG254_81_81_40_4 rIL_shapeUG254_81_81_40_4 1722 26 286 17723091 266627374 = (25702737, 554403491) := by decide +kernel
private theorem shapeUG254_81_81_40_4_5 : pluckerChunk 254 81 81 40 335 4 41 cML_shapeUG254_81_81_40_4 rIL_shapeUG254_81_81_40_4 1722 26 260 25702737 554403491 = (32621068, 965530150) := by decide +kernel
private theorem shapeUG254_81_81_40_4_6 : pluckerChunk 254 81 81 40 335 4 41 cML_shapeUG254_81_81_40_4 rIL_shapeUG254_81_81_40_4 1722 26 234 32621068 965530150 = (38381316, 1455967539) := by decide +kernel
private theorem shapeUG254_81_81_40_4_7 : pluckerChunk 254 81 81 40 335 4 41 cML_shapeUG254_81_81_40_4 rIL_shapeUG254_81_81_40_4 1722 26 208 38381316 1455967539 = (42977492, 1965978508) := by decide +kernel
private theorem shapeUG254_81_81_40_4_8 : pluckerChunk 254 81 81 40 335 4 41 cML_shapeUG254_81_81_40_4 rIL_shapeUG254_81_81_40_4 1722 26 182 42977492 1965978508 = (46409596, 2435031313) := by decide +kernel
private theorem shapeUG254_81_81_40_4_9 : pluckerChunk 254 81 81 40 335 4 41 cML_shapeUG254_81_81_40_4 rIL_shapeUG254_81_81_40_4 1722 26 156 46409596 2435031313 = (48678218, 2802698634) := by decide +kernel
private theorem shapeUG254_81_81_40_4_10 : pluckerChunk 254 81 81 40 335 4 41 cML_shapeUG254_81_81_40_4 rIL_shapeUG254_81_81_40_4 1722 26 130 48678218 2802698634 = (49845644, 3020919137) := by decide +kernel
private theorem shapeUG254_81_81_40_4_11 : pluckerChunk 254 81 81 40 335 4 41 cML_shapeUG254_81_81_40_4 rIL_shapeUG254_81_81_40_4 1722 26 104 49845644 3020919137 = (50189871, 3093758150) := by decide +kernel
private theorem shapeUG254_81_81_40_4_12 : pluckerChunk 254 81 81 40 335 4 41 cML_shapeUG254_81_81_40_4 rIL_shapeUG254_81_81_40_4 1722 26 78 50189871 3093758150 = (50203642, 3097012085) := by decide +kernel
private theorem shapeUG254_81_81_40_4_13 : pluckerChunk 254 81 81 40 335 4 41 cML_shapeUG254_81_81_40_4 rIL_shapeUG254_81_81_40_4 1722 26 52 50203642 3097012085 = (50203642, 3097012085) := by decide +kernel
private theorem shapeUG254_81_81_40_4_14 : pluckerChunk 254 81 81 40 335 4 41 cML_shapeUG254_81_81_40_4 rIL_shapeUG254_81_81_40_4 1722 26 26 50203642 3097012085 = (50203642, 3097012085) := by decide +kernel
private theorem shapeUG254_81_81_40_4_15 : pluckerChunk 254 81 81 40 335 4 41 cML_shapeUG254_81_81_40_4 rIL_shapeUG254_81_81_40_4 1722 26 0 50203642 3097012085 = (50203642, 3097012085) := by decide +kernel
theorem shapeUG254_81_81_40_4 : pluckerUGFast 254 81 81 40 335 4 = (50203642, 3097012085) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG254_81_81_40_4 root_shapeUG254_81_81_40_4 cm_shapeUG254_81_81_40_4 rl_shapeUG254_81_81_40_4
  rw [show 81 + 335 = 26 + 390 by decide, pluckerChunk_add, Nat.zero_add, shapeUG254_81_81_40_4_0]
  rw [show 390 = 26 + 364 by decide, pluckerChunk_add, Nat.zero_add, shapeUG254_81_81_40_4_1]
  rw [show 364 = 26 + 338 by decide, pluckerChunk_add, Nat.zero_add, shapeUG254_81_81_40_4_2]
  rw [show 338 = 26 + 312 by decide, pluckerChunk_add, Nat.zero_add, shapeUG254_81_81_40_4_3]
  rw [show 312 = 26 + 286 by decide, pluckerChunk_add, Nat.zero_add, shapeUG254_81_81_40_4_4]
  rw [show 286 = 26 + 260 by decide, pluckerChunk_add, Nat.zero_add, shapeUG254_81_81_40_4_5]
  rw [show 260 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, shapeUG254_81_81_40_4_6]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, shapeUG254_81_81_40_4_7]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, shapeUG254_81_81_40_4_8]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, shapeUG254_81_81_40_4_9]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, shapeUG254_81_81_40_4_10]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, shapeUG254_81_81_40_4_11]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, shapeUG254_81_81_40_4_12]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, shapeUG254_81_81_40_4_13]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, shapeUG254_81_81_40_4_14]
  exact shapeUG254_81_81_40_4_15

end Koala7000.MiddleBanks
