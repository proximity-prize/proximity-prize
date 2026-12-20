import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats276_88_88_42 : triStatsFast 276 88 88 42 = (470893, 75001331, 26839095) := by decide +kernel

private theorem shapeRank203_276_88_88_42_0 : triRankChunk 203 88 88 42 70 207 0 = 733213 := by decide +kernel
private theorem shapeRank203_276_88_88_42_1 : triRankChunk 203 88 88 42 70 137 733213 = 6167158 := by decide +kernel
private theorem shapeRank203_276_88_88_42_2 : triRankChunk 203 88 88 42 70 67 6167158 = 20298548 := by decide +kernel
private theorem shapeRank203_276_88_88_42_3 : triRankChunk 203 88 88 42 67 0 20298548 = 27751582 := by decide +kernel
theorem shapeRank203_276_88_88_42 : triRankFastB 203 276 88 88 42 = 27751582 := by
  apply triRankFastB_of_chunk
  rw [show 276 + 1 = 70 + 207 by decide, triRankChunk_add, Nat.zero_add, shapeRank203_276_88_88_42_0]
  rw [show 207 = 70 + 137 by decide, triRankChunk_add, Nat.zero_add, shapeRank203_276_88_88_42_1]
  rw [show 137 = 70 + 67 by decide, triRankChunk_add, Nat.zero_add, shapeRank203_276_88_88_42_2]
  exact shapeRank203_276_88_88_42_3

private def cML_shapeUG276_88_88_42_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1160, 1201, 1241, 1280, 1318, 1355, 1391, 1426, 1460, 1493, 1525, 1556, 1586, 1615, 1643, 1670, 1696, 1721, 1745, 1768, 1790, 1811, 1831, 1850, 1868, 1885, 1901, 1916, 1930, 1943, 1955, 1966, 1976, 1985, 1993, 2000, 2006, 2011, 2015, 2018, 2020]
private def rIL_shapeUG276_88_88_42_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995]
private theorem cMF_shapeUG276_88_88_42_4 : cFastB 88 88 42 364 88 88 = 2021 := by decide +kernel
private theorem root_shapeUG276_88_88_42_4 : Nat.sqrt 2021 = 44 := by decide +kernel
private theorem cm_shapeUG276_88_88_42_4 : buildCMid 88 88 42 364 (nmin (276 + 1) 88) 0 = cML_shapeUG276_88_88_42_4 := by decide +kernel
private theorem rl_shapeUG276_88_88_42_4 : buildRInf 4 2021 200 1 = rIL_shapeUG276_88_88_42_4 := by decide +kernel
private theorem shapeUG276_88_88_42_4_0 : pluckerChunk 276 88 88 42 364 4 44 cML_shapeUG276_88_88_42_4 rIL_shapeUG276_88_88_42_4 2021 26 426 0 0 = (451045, 3078165) := by decide +kernel
private theorem shapeUG276_88_88_42_4_1 : pluckerChunk 276 88 88 42 364 4 44 cML_shapeUG276_88_88_42_4 rIL_shapeUG276_88_88_42_4 2021 26 400 451045 3078165 = (3175065, 28620753) := by decide +kernel
private theorem shapeUG276_88_88_42_4_2 : pluckerChunk 276 88 88 42 364 4 44 cML_shapeUG276_88_88_42_4 rIL_shapeUG276_88_88_42_4 2021 26 374 3175065 28620753 = (9923069, 111503829) := by decide +kernel
private theorem shapeUG276_88_88_42_4_3 : pluckerChunk 276 88 88 42 364 4 44 cML_shapeUG276_88_88_42_4 rIL_shapeUG276_88_88_42_4 2021 26 348 9923069 111503829 = (20832786, 296286617) := by decide +kernel
private theorem shapeUG276_88_88_42_4_4 : pluckerChunk 276 88 88 42 364 4 44 cML_shapeUG276_88_88_42_4 rIL_shapeUG276_88_88_42_4 2021 26 322 20832786 296286617 = (31447649, 625106188) := by decide +kernel
private theorem shapeUG276_88_88_42_4_5 : pluckerChunk 276 88 88 42 364 4 44 cML_shapeUG276_88_88_42_4 rIL_shapeUG276_88_88_42_4 2021 26 296 31447649 625106188 = (40930127, 1119341047) := by decide +kernel
private theorem shapeUG276_88_88_42_4_6 : pluckerChunk 276 88 88 42 364 4 44 cML_shapeUG276_88_88_42_4 rIL_shapeUG276_88_88_42_4 2021 26 270 40930127 1119341047 = (49083671, 1748826678) := by decide +kernel
private theorem shapeUG276_88_88_42_4_7 : pluckerChunk 276 88 88 42 364 4 44 cML_shapeUG276_88_88_42_4 rIL_shapeUG276_88_88_42_4 2021 26 244 49083671 1748826678 = (55871322, 2448429244) := by decide +kernel
private theorem shapeUG276_88_88_42_4_8 : pluckerChunk 276 88 88 42 364 4 44 cML_shapeUG276_88_88_42_4 rIL_shapeUG276_88_88_42_4 2021 26 218 55871322 2448429244 = (61292777, 3147144898) := by decide +kernel
private theorem shapeUG276_88_88_42_4_9 : pluckerChunk 276 88 88 42 364 4 44 cML_shapeUG276_88_88_42_4 rIL_shapeUG276_88_88_42_4 2021 26 192 61292777 3147144898 = (65348036, 3773931448) := by decide +kernel
private theorem shapeUG276_88_88_42_4_10 : pluckerChunk 276 88 88 42 364 4 44 cML_shapeUG276_88_88_42_4 rIL_shapeUG276_88_88_42_4 2021 26 166 65348036 3773931448 = (68039170, 4258150421) := by decide +kernel
private theorem shapeUG276_88_88_42_4_11 : pluckerChunk 276 88 88 42 364 4 44 cML_shapeUG276_88_88_42_4 rIL_shapeUG276_88_88_42_4 2021 26 140 68039170 4258150421 = (69453921, 4547956696) := by decide +kernel
private theorem shapeUG276_88_88_42_4_12 : pluckerChunk 276 88 88 42 364 4 44 cML_shapeUG276_88_88_42_4 rIL_shapeUG276_88_88_42_4 2021 26 114 69453921 4547956696 = (69906893, 4652060957) := by decide +kernel
private theorem shapeUG276_88_88_42_4_13 : pluckerChunk 276 88 88 42 364 4 44 cML_shapeUG276_88_88_42_4 rIL_shapeUG276_88_88_42_4 2021 26 88 69906893 4652060957 = (69934177, 4659010558) := by decide +kernel
private theorem shapeUG276_88_88_42_4_14 : pluckerChunk 276 88 88 42 364 4 44 cML_shapeUG276_88_88_42_4 rIL_shapeUG276_88_88_42_4 2021 26 62 69934177 4659010558 = (69934177, 4659010558) := by decide +kernel
private theorem shapeUG276_88_88_42_4_15 : pluckerChunk 276 88 88 42 364 4 44 cML_shapeUG276_88_88_42_4 rIL_shapeUG276_88_88_42_4 2021 26 36 69934177 4659010558 = (69934177, 4659010558) := by decide +kernel
private theorem shapeUG276_88_88_42_4_16 : pluckerChunk 276 88 88 42 364 4 44 cML_shapeUG276_88_88_42_4 rIL_shapeUG276_88_88_42_4 2021 26 10 69934177 4659010558 = (69934177, 4659010558) := by decide +kernel
private theorem shapeUG276_88_88_42_4_17 : pluckerChunk 276 88 88 42 364 4 44 cML_shapeUG276_88_88_42_4 rIL_shapeUG276_88_88_42_4 2021 10 0 69934177 4659010558 = (69934177, 4659010558) := by decide +kernel
theorem shapeUG276_88_88_42_4 : pluckerUGFast 276 88 88 42 364 4 = (69934177, 4659010558) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG276_88_88_42_4 root_shapeUG276_88_88_42_4 cm_shapeUG276_88_88_42_4 rl_shapeUG276_88_88_42_4
  rw [show 88 + 364 = 26 + 426 by decide, pluckerChunk_add, Nat.zero_add, shapeUG276_88_88_42_4_0]
  rw [show 426 = 26 + 400 by decide, pluckerChunk_add, Nat.zero_add, shapeUG276_88_88_42_4_1]
  rw [show 400 = 26 + 374 by decide, pluckerChunk_add, Nat.zero_add, shapeUG276_88_88_42_4_2]
  rw [show 374 = 26 + 348 by decide, pluckerChunk_add, Nat.zero_add, shapeUG276_88_88_42_4_3]
  rw [show 348 = 26 + 322 by decide, pluckerChunk_add, Nat.zero_add, shapeUG276_88_88_42_4_4]
  rw [show 322 = 26 + 296 by decide, pluckerChunk_add, Nat.zero_add, shapeUG276_88_88_42_4_5]
  rw [show 296 = 26 + 270 by decide, pluckerChunk_add, Nat.zero_add, shapeUG276_88_88_42_4_6]
  rw [show 270 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, shapeUG276_88_88_42_4_7]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, shapeUG276_88_88_42_4_8]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, shapeUG276_88_88_42_4_9]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, shapeUG276_88_88_42_4_10]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, shapeUG276_88_88_42_4_11]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, shapeUG276_88_88_42_4_12]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, shapeUG276_88_88_42_4_13]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, shapeUG276_88_88_42_4_14]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, shapeUG276_88_88_42_4_15]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, shapeUG276_88_88_42_4_16]
  exact shapeUG276_88_88_42_4_17

end Koala7000.MiddleBanks
