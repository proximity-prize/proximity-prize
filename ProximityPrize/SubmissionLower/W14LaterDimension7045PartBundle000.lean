import ProximityPrize.SubmissionLower.MiddleBanks7000Core

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w14LaterGeometryArithmetic7045_0_0 : triRankChunk 204 89 89 42 70 208 0 = 766561 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_0_1 : triRankChunk 204 89 89 42 70 138 766561 = 6336189 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_0_2 : triRankChunk 204 89 89 42 70 68 6336189 = 20773858 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_0_3 : triRankChunk 204 89 89 42 68 0 20773858 = 28553563 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_0 : triRankFastB 204 277 89 89 42 = 28553563 := by
  apply triRankFastB_of_chunk
  rw [show 277 + 1 = 70 + 208 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_0_0]
  rw [show 208 = 70 + 138 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_0_1]
  rw [show 138 = 70 + 68 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_0_2]
  exact w14LaterGeometryArithmetic7045_0_3

private def cML_w14LaterGeometryArithmetic7045_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1203, 1244, 1284, 1323, 1361, 1398, 1434, 1469, 1503, 1536, 1568, 1599, 1629, 1658, 1686, 1713, 1739, 1764, 1788, 1811, 1833, 1854, 1874, 1893, 1911, 1928, 1944, 1959, 1973, 1986, 1998, 2009, 2019, 2028, 2036, 2043, 2049, 2054, 2058, 2061, 2063]
private def rIL_w14LaterGeometryArithmetic7045_1 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061]
private theorem cMF_w14LaterGeometryArithmetic7045_1 : cFastB 89 89 42 366 89 89 = 2064 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_1 : Nat.sqrt 2064 = 45 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_1 : buildCMid 89 89 42 366 (nmin (277 + 1) 89) 0 = cML_w14LaterGeometryArithmetic7045_1 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_1 : buildRInf 2 2064 200 1 = rIL_w14LaterGeometryArithmetic7045_1 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_1_0 : pluckerChunk 277 89 89 42 366 2 45 cML_w14LaterGeometryArithmetic7045_1 rIL_w14LaterGeometryArithmetic7045_1 2064 26 429 0 0 = (456232, 2201044) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_1_1 : pluckerChunk 277 89 89 42 366 2 45 cML_w14LaterGeometryArithmetic7045_1 rIL_w14LaterGeometryArithmetic7045_1 2064 26 403 456232 2201044 = (3213324, 22537275) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_1_2 : pluckerChunk 277 89 89 42 366 2 45 cML_w14LaterGeometryArithmetic7045_1 rIL_w14LaterGeometryArithmetic7045_1 2064 26 377 3213324 22537275 = (10048649, 92804564) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_1_3 : pluckerChunk 277 89 89 42 366 2 45 cML_w14LaterGeometryArithmetic7045_1 rIL_w14LaterGeometryArithmetic7045_1 2064 26 351 10048649 92804564 = (21255975, 255841863) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_1_4 : pluckerChunk 277 89 89 42 366 2 45 cML_w14LaterGeometryArithmetic7045_1 rIL_w14LaterGeometryArithmetic7045_1 2064 26 325 21255975 255841863 = (32340998, 555167870) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_1_5 : pluckerChunk 277 89 89 42 366 2 45 cML_w14LaterGeometryArithmetic7045_1 rIL_w14LaterGeometryArithmetic7045_1 2064 26 299 32340998 555167870 = (42355135, 1020942222) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_1_6 : pluckerChunk 277 89 89 42 366 2 45 cML_w14LaterGeometryArithmetic7045_1 rIL_w14LaterGeometryArithmetic7045_1 2064 26 273 42355135 1020942222 = (51044314, 1637249788) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_1_7 : pluckerChunk 277 89 89 42 366 2 45 cML_w14LaterGeometryArithmetic7045_1 rIL_w14LaterGeometryArithmetic7045_1 2064 26 247 51044314 1637249788 = (58340356, 2343148956) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_1_8 : pluckerChunk 277 89 89 42 366 2 45 cML_w14LaterGeometryArithmetic7045_1 rIL_w14LaterGeometryArithmetic7045_1 2064 26 221 58340356 2343148956 = (64241134, 3066371300) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_1_9 : pluckerChunk 277 89 89 42 366 2 45 cML_w14LaterGeometryArithmetic7045_1 rIL_w14LaterGeometryArithmetic7045_1 2064 26 195 64241134 3066371300 = (68746648, 3734363092) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_1_10 : pluckerChunk 277 89 89 42 366 2 45 cML_w14LaterGeometryArithmetic7045_1 rIL_w14LaterGeometryArithmetic7045_1 2064 26 169 68746648 3734363092 = (71857603, 4274703626) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_1_11 : pluckerChunk 277 89 89 42 366 2 45 cML_w14LaterGeometryArithmetic7045_1 rIL_w14LaterGeometryArithmetic7045_1 2064 26 143 71857603 4274703626 = (73630114, 4626802174) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_1_12 : pluckerChunk 277 89 89 42 366 2 45 cML_w14LaterGeometryArithmetic7045_1 rIL_w14LaterGeometryArithmetic7045_1 2064 26 117 73630114 4626802174 = (74318321, 4780625217) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_1_13 : pluckerChunk 277 89 89 42 366 2 45 cML_w14LaterGeometryArithmetic7045_1 rIL_w14LaterGeometryArithmetic7045_1 2064 26 91 74318321 4780625217 = (74405389, 4802235344) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_1_14 : pluckerChunk 277 89 89 42 366 2 45 cML_w14LaterGeometryArithmetic7045_1 rIL_w14LaterGeometryArithmetic7045_1 2064 26 65 74405389 4802235344 = (74405389, 4802235344) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_1_15 : pluckerChunk 277 89 89 42 366 2 45 cML_w14LaterGeometryArithmetic7045_1 rIL_w14LaterGeometryArithmetic7045_1 2064 26 39 74405389 4802235344 = (74405389, 4802235344) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_1_16 : pluckerChunk 277 89 89 42 366 2 45 cML_w14LaterGeometryArithmetic7045_1 rIL_w14LaterGeometryArithmetic7045_1 2064 26 13 74405389 4802235344 = (74405389, 4802235344) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_1_17 : pluckerChunk 277 89 89 42 366 2 45 cML_w14LaterGeometryArithmetic7045_1 rIL_w14LaterGeometryArithmetic7045_1 2064 13 0 74405389 4802235344 = (74405389, 4802235344) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_1 : pluckerUGFast 277 89 89 42 366 2 = (74405389, 4802235344) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_1 root_w14LaterGeometryArithmetic7045_1 cm_w14LaterGeometryArithmetic7045_1 rl_w14LaterGeometryArithmetic7045_1
  rw [show 89 + 366 = 26 + 429 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_1_0]
  rw [show 429 = 26 + 403 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_1_1]
  rw [show 403 = 26 + 377 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_1_2]
  rw [show 377 = 26 + 351 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_1_3]
  rw [show 351 = 26 + 325 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_1_4]
  rw [show 325 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_1_5]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_1_6]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_1_7]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_1_8]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_1_9]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_1_10]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_1_11]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_1_12]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_1_13]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_1_14]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_1_15]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_1_16]
  exact w14LaterGeometryArithmetic7045_1_17

private theorem w14LaterGeometryArithmetic7045_2_0 : triRankChunk 202 89 89 41 70 206 0 = 764262 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_2_1 : triRankChunk 202 89 89 41 70 136 764262 = 6317470 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_2_2 : triRankChunk 202 89 89 41 70 66 6317470 = 20644360 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_2_3 : triRankChunk 202 89 89 41 66 0 20644360 = 27816858 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_2 : triRankFastB 202 275 89 89 41 = 27816858 := by
  apply triRankFastB_of_chunk
  rw [show 275 + 1 = 70 + 206 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_2_0]
  rw [show 206 = 70 + 136 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_2_1]
  rw [show 136 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_2_2]
  exact w14LaterGeometryArithmetic7045_2_3

private def cML_w14LaterGeometryArithmetic7045_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1197, 1238, 1278, 1317, 1355, 1392, 1428, 1463, 1497, 1530, 1562, 1593, 1623, 1652, 1680, 1707, 1733, 1758, 1782, 1805, 1827, 1848, 1868, 1887, 1905, 1922, 1938, 1953, 1967, 1980, 1992, 2003, 2013, 2022, 2030, 2037, 2043, 2048, 2052, 2055, 2057]
private def rIL_w14LaterGeometryArithmetic7045_3 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016]
private theorem cMF_w14LaterGeometryArithmetic7045_3 : cFastB 89 89 41 364 89 89 = 2058 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_3 : Nat.sqrt 2058 = 45 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_3 : buildCMid 89 89 41 364 (nmin (275 + 1) 89) 0 = cML_w14LaterGeometryArithmetic7045_3 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_3 : buildRInf 2 2058 200 1 = rIL_w14LaterGeometryArithmetic7045_3 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_3_0 : pluckerChunk 275 89 89 41 364 2 45 cML_w14LaterGeometryArithmetic7045_3 rIL_w14LaterGeometryArithmetic7045_3 2058 26 427 0 0 = (452774, 2184398) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_3_1 : pluckerChunk 275 89 89 41 364 2 45 cML_w14LaterGeometryArithmetic7045_3 rIL_w14LaterGeometryArithmetic7045_3 2058 26 401 452774 2184398 = (3187818, 22359507) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_3_2 : pluckerChunk 275 89 89 41 364 2 45 cML_w14LaterGeometryArithmetic7045_3 rIL_w14LaterGeometryArithmetic7045_3 2058 26 375 3187818 22359507 = (9964929, 92039982) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_3_3 : pluckerChunk 275 89 89 41 364 2 45 cML_w14LaterGeometryArithmetic7045_3 rIL_w14LaterGeometryArithmetic7045_3 2058 26 349 9964929 92039982 = (21046234, 253618904) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_3_4 : pluckerChunk 275 89 89 41 364 2 45 cML_w14LaterGeometryArithmetic7045_3 rIL_w14LaterGeometryArithmetic7045_3 2058 26 323 21046234 253618904 = (31987916, 549975386) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_3_5 : pluckerChunk 275 89 89 41 364 2 45 cML_w14LaterGeometryArithmetic7045_3 rIL_w14LaterGeometryArithmetic7045_3 2058 26 297 31987916 549975386 = (41861141, 1010106541) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_3_6 : pluckerChunk 275 89 89 41 364 2 45 cML_w14LaterGeometryArithmetic7045_3 rIL_w14LaterGeometryArithmetic7045_3 2058 26 271 41861141 1010106541 = (50413398, 1617431426) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_3_7 : pluckerChunk 275 89 89 41 364 2 45 cML_w14LaterGeometryArithmetic7045_3 rIL_w14LaterGeometryArithmetic7045_3 2058 26 245 50413398 1617431426 = (57576528, 2311070697) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_3_8 : pluckerChunk 275 89 89 41 364 2 45 cML_w14LaterGeometryArithmetic7045_3 rIL_w14LaterGeometryArithmetic7045_3 2058 26 219 57576528 2311070697 = (63348450, 3018956668) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_3_9 : pluckerChunk 275 89 89 41 364 2 45 cML_w14LaterGeometryArithmetic7045_3 rIL_w14LaterGeometryArithmetic7045_3 2058 26 193 63348450 3018956668 = (67729164, 3668746523) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_3_10 : pluckerChunk 275 89 89 41 364 2 45 cML_w14LaterGeometryArithmetic7045_3 rIL_w14LaterGeometryArithmetic7045_3 2058 26 167 67729164 3668746523 = (70719960, 4188341199) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_3_11 : pluckerChunk 275 89 89 41 364 2 45 cML_w14LaterGeometryArithmetic7045_3 rIL_w14LaterGeometryArithmetic7045_3 2058 26 141 70719960 4188341199 = (72387743, 4519674046) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_3_12 : pluckerChunk 275 89 89 41 364 2 45 cML_w14LaterGeometryArithmetic7045_3 rIL_w14LaterGeometryArithmetic7045_3 2058 26 115 72387743 4519674046 = (73004346, 4657537815) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_3_13 : pluckerChunk 275 89 89 41 364 2 45 cML_w14LaterGeometryArithmetic7045_3 rIL_w14LaterGeometryArithmetic7045_3 2058 26 89 73004346 4657537815 = (73069716, 4673766557) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_3_14 : pluckerChunk 275 89 89 41 364 2 45 cML_w14LaterGeometryArithmetic7045_3 rIL_w14LaterGeometryArithmetic7045_3 2058 26 63 73069716 4673766557 = (73069716, 4673766557) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_3_15 : pluckerChunk 275 89 89 41 364 2 45 cML_w14LaterGeometryArithmetic7045_3 rIL_w14LaterGeometryArithmetic7045_3 2058 26 37 73069716 4673766557 = (73069716, 4673766557) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_3_16 : pluckerChunk 275 89 89 41 364 2 45 cML_w14LaterGeometryArithmetic7045_3 rIL_w14LaterGeometryArithmetic7045_3 2058 26 11 73069716 4673766557 = (73069716, 4673766557) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_3_17 : pluckerChunk 275 89 89 41 364 2 45 cML_w14LaterGeometryArithmetic7045_3 rIL_w14LaterGeometryArithmetic7045_3 2058 11 0 73069716 4673766557 = (73069716, 4673766557) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_3 : pluckerUGFast 275 89 89 41 364 2 = (73069716, 4673766557) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_3 root_w14LaterGeometryArithmetic7045_3 cm_w14LaterGeometryArithmetic7045_3 rl_w14LaterGeometryArithmetic7045_3
  rw [show 89 + 364 = 26 + 427 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_3_0]
  rw [show 427 = 26 + 401 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_3_1]
  rw [show 401 = 26 + 375 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_3_2]
  rw [show 375 = 26 + 349 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_3_3]
  rw [show 349 = 26 + 323 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_3_4]
  rw [show 323 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_3_5]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_3_6]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_3_7]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_3_8]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_3_9]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_3_10]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_3_11]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_3_12]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_3_13]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_3_14]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_3_15]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_3_16]
  exact w14LaterGeometryArithmetic7045_3_17

private theorem w14LaterGeometryArithmetic7045_4_0 : triRankChunk 300 131 131 62 70 339 0 = 1091359 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_4_1 : triRankChunk 300 131 131 62 70 269 1091359 = 8854565 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_4_2 : triRankChunk 300 131 131 62 70 199 8854565 = 30818684 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_4_3 : triRankChunk 300 131 131 62 70 129 30818684 = 72969136 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_4_4 : triRankChunk 300 131 131 62 70 59 72969136 = 122284809 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_4_5 : triRankChunk 300 131 131 62 59 0 122284809 = 131516244 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_4 : triRankFastB 300 408 131 131 62 = 131516244 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 70 + 339 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_4_0]
  rw [show 339 = 70 + 269 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_4_1]
  rw [show 269 = 70 + 199 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_4_2]
  rw [show 199 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_4_3]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_4_4]
  exact w14LaterGeometryArithmetic7045_4_5

private def cML_w14LaterGeometryArithmetic7045_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2519, 2580, 2640, 2699, 2757, 2814, 2870, 2925, 2979, 3032, 3084, 3135, 3185, 3234, 3282, 3329, 3375, 3420, 3464, 3507, 3549, 3590, 3630, 3669, 3707, 3744, 3780, 3815, 3849, 3882, 3914, 3945, 3975, 4004, 4032, 4059, 4085, 4110, 4134, 4157, 4179, 4200, 4220, 4239, 4257, 4274, 4290, 4305, 4319, 4332, 4344, 4355, 4365, 4374, 4382, 4389, 4395, 4400, 4404, 4407, 4409]
private def rIL_w14LaterGeometryArithmetic7045_5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108, 3165, 3222, 3280, 3338, 3397, 3456, 3516, 3576, 3637, 3698, 3760, 3822, 3885, 3948, 4012, 4076, 4141, 4206, 4272, 4338, 4405]
private theorem cMF_w14LaterGeometryArithmetic7045_5 : cFastB 131 131 62 539 131 131 = 4410 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_5 : Nat.sqrt 4410 = 66 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_5 : buildCMid 131 131 62 539 (nmin (408 + 1) 131) 0 = cML_w14LaterGeometryArithmetic7045_5 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_5 : buildRInf 7 4410 200 1 = rIL_w14LaterGeometryArithmetic7045_5 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_0 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 644 0 0 = (674086, 6620172) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_1 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 618 674086 6620172 = (4820202, 57837669) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_2 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 592 4820202 57837669 = (15323009, 217588275) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_3 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 566 15323009 217588275 = (34648273, 568945831) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_4 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 540 34648273 568945831 = (64838382, 1210048223) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_5 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 514 64838382 1210048223 = (100986985, 2242098231) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_6 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 488 100986985 2242098231 = (135352444, 3752068393) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_7 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 462 135352444 3752068393 = (167386170, 5799258693) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_8 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 436 167386170 5799258693 = (196680956, 8363441242) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_9 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 410 196680956 8363441242 = (223035378, 11342849503) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_10 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 384 223035378 11342849503 = (246408884, 14591118046) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_11 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 358 246408884 14591118046 = (266801230, 17953270281) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_12 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 332 266801230 17953270281 = (284212416, 21274285888) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_13 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 306 284212416 21274285888 = (298642442, 24399144547) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_14 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 280 298642442 24399144547 = (310091308, 27172825938) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_15 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 254 310091308 27172825938 = (318562052, 29441169411) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_16 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 228 318562052 29441169411 = (324169810, 31084624485) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_17 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 202 324169810 31084624485 = (327288536, 32077874526) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_18 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 176 327288536 32077874526 = (328524602, 32504220453) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_19 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 150 328524602 32504220453 = (328712868, 32574332933) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_20 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 124 328712868 32574332933 = (328712868, 32574332933) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_21 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 98 328712868 32574332933 = (328712868, 32574332933) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_22 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 72 328712868 32574332933 = (328712868, 32574332933) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_23 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 46 328712868 32574332933 = (328712868, 32574332933) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_24 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 26 20 328712868 32574332933 = (328712868, 32574332933) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_5_25 : pluckerChunk 408 131 131 62 539 7 66 cML_w14LaterGeometryArithmetic7045_5 rIL_w14LaterGeometryArithmetic7045_5 4410 20 0 328712868 32574332933 = (328712868, 32574332933) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_5 : pluckerUGFast 408 131 131 62 539 7 = (328712868, 32574332933) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_5 root_w14LaterGeometryArithmetic7045_5 cm_w14LaterGeometryArithmetic7045_5 rl_w14LaterGeometryArithmetic7045_5
  rw [show 131 + 539 = 26 + 644 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_0]
  rw [show 644 = 26 + 618 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_1]
  rw [show 618 = 26 + 592 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_2]
  rw [show 592 = 26 + 566 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_3]
  rw [show 566 = 26 + 540 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_4]
  rw [show 540 = 26 + 514 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_5]
  rw [show 514 = 26 + 488 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_6]
  rw [show 488 = 26 + 462 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_7]
  rw [show 462 = 26 + 436 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_8]
  rw [show 436 = 26 + 410 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_9]
  rw [show 410 = 26 + 384 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_10]
  rw [show 384 = 26 + 358 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_11]
  rw [show 358 = 26 + 332 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_12]
  rw [show 332 = 26 + 306 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_13]
  rw [show 306 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_14]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_15]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_16]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_17]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_18]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_19]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_20]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_21]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_22]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_23]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_5_24]
  exact w14LaterGeometryArithmetic7045_5_25

private def cML_w14LaterGeometryArithmetic7045_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2519, 2580, 2640, 2699, 2757, 2814, 2870, 2925, 2979, 3032, 3084, 3135, 3185, 3234, 3282, 3329, 3375, 3420, 3464, 3507, 3549, 3590, 3630, 3669, 3707, 3744, 3780, 3815, 3849, 3882, 3914, 3945, 3975, 4004, 4032, 4059, 4085, 4110, 4134, 4157, 4179, 4200, 4220, 4239, 4257, 4274, 4290, 4305, 4319, 4332, 4344, 4355, 4365, 4374, 4382, 4389, 4395, 4400, 4404, 4407, 4409]
private def rIL_w14LaterGeometryArithmetic7045_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354]
private theorem cMF_w14LaterGeometryArithmetic7045_6 : cFastB 131 131 62 539 131 131 = 4410 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_6 : Nat.sqrt 4410 = 66 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_6 : buildCMid 131 131 62 539 (nmin (408 + 1) 131) 0 = cML_w14LaterGeometryArithmetic7045_6 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_6 : buildRInf 9 4410 200 1 = rIL_w14LaterGeometryArithmetic7045_6 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_0 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 644 0 0 = (670628, 7927492) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_1 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 618 670628 7927492 = (4794696, 67121763) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_2 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 592 4794696 67121763 = (15239289, 246883671) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_3 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 566 15239289 246883671 = (34452597, 634662015) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_4 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 540 34452597 634662015 = (64459432, 1331978930) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_5 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 514 64459432 1331978930 = (100335867, 2441064180) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_6 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 488 100335867 2441064180 = (134324045, 4045684660) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_7 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 462 134324045 4045684660 = (165886355, 6192754891) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_8 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 436 165886355 6192754891 = (194660219, 8843180259) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_9 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 410 194660219 8843180259 = (220476992, 11884570555) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_10 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 384 220476992 11884570555 = (243312610, 15166893820) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_11 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 358 243312610 15166893820 = (263167068, 18535130601) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_12 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 332 263167068 18535130601 = (280040366, 21834260578) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_13 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 306 280040366 21834260578 = (293932504, 24909263431) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_14 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 280 293932504 24909263431 = (304843482, 27605118840) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_15 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 254 304843482 27605118840 = (312778394, 29768267671) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_16 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 228 312778394 29768267671 = (317883273, 31289281128) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_17 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 202 317883273 31289281128 = (320584296, 32163173802) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_18 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 176 320584296 32163173802 = (321540563, 32498226563) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_19 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 150 321540563 32498226563 = (321638133, 32535097275) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_20 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 124 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_21 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 98 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_22 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 72 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_23 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 46 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_24 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 26 20 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_6_25 : pluckerChunk 408 131 131 62 539 9 66 cML_w14LaterGeometryArithmetic7045_6 rIL_w14LaterGeometryArithmetic7045_6 4410 20 0 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_6 : pluckerUGFast 408 131 131 62 539 9 = (321638133, 32535097275) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_6 root_w14LaterGeometryArithmetic7045_6 cm_w14LaterGeometryArithmetic7045_6 rl_w14LaterGeometryArithmetic7045_6
  rw [show 131 + 539 = 26 + 644 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_0]
  rw [show 644 = 26 + 618 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_1]
  rw [show 618 = 26 + 592 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_2]
  rw [show 592 = 26 + 566 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_3]
  rw [show 566 = 26 + 540 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_4]
  rw [show 540 = 26 + 514 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_5]
  rw [show 514 = 26 + 488 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_6]
  rw [show 488 = 26 + 462 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_7]
  rw [show 462 = 26 + 436 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_8]
  rw [show 436 = 26 + 410 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_9]
  rw [show 410 = 26 + 384 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_10]
  rw [show 384 = 26 + 358 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_11]
  rw [show 358 = 26 + 332 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_12]
  rw [show 332 = 26 + 306 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_13]
  rw [show 306 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_14]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_15]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_16]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_17]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_18]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_19]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_20]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_21]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_22]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_23]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_6_24]
  exact w14LaterGeometryArithmetic7045_6_25

private theorem w14LaterGeometryArithmetic7045_7_0 : triRankChunk 285 127 127 59 70 318 0 = 1177983 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_7_1 : triRankChunk 285 127 127 59 70 248 1177983 = 9112483 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_7_2 : triRankChunk 285 127 127 59 70 178 9112483 = 31082528 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_7_3 : triRankChunk 285 127 127 59 70 108 31082528 = 72152529 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_7_4 : triRankChunk 285 127 127 59 70 38 72152529 = 108082194 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_7_5 : triRankChunk 285 127 127 59 38 0 108082194 = 110623824 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_7 : triRankFastB 285 387 127 127 59 = 110623824 := by
  apply triRankFastB_of_chunk
  rw [show 387 + 1 = 70 + 318 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_7_0]
  rw [show 318 = 70 + 248 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_7_1]
  rw [show 248 = 70 + 178 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_7_2]
  rw [show 178 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_7_3]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_7_4]
  exact w14LaterGeometryArithmetic7045_7_5

end Koala7000.MiddleBanks

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w14LaterGeometryArithmetic7045_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2370, 2429, 2487, 2544, 2600, 2655, 2709, 2762, 2814, 2865, 2915, 2964, 3012, 3059, 3105, 3150, 3194, 3237, 3279, 3320, 3360, 3399, 3437, 3474, 3510, 3545, 3579, 3612, 3644, 3675, 3705, 3734, 3762, 3789, 3815, 3840, 3864, 3887, 3909, 3930, 3950, 3969, 3987, 4004, 4020, 4035, 4049, 4062, 4074, 4085, 4095, 4104, 4112, 4119, 4125, 4130, 4134, 4137, 4139]
private def rIL_w14LaterGeometryArithmetic7045_8 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247, 2295, 2343, 2392, 2441, 2491, 2541, 2592, 2643, 2695, 2747, 2800, 2853, 2907, 2961, 3016, 3071, 3127, 3183, 3240, 3297, 3355, 3413, 3472, 3531, 3591, 3651, 3712, 3773, 3835, 3897, 3960, 4023, 4087]
private theorem cMF_w14LaterGeometryArithmetic7045_8 : cFastB 127 127 59 514 127 127 = 4140 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_8 : Nat.sqrt 4140 = 64 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_8 : buildCMid 127 127 59 514 (nmin (387 + 1) 127) 0 = cML_w14LaterGeometryArithmetic7045_8 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_8 : buildRInf 2 4140 200 1 = rIL_w14LaterGeometryArithmetic7045_8 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_0 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 615 0 0 = (646422, 3116574) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_1 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 589 646422 3116574 = (4616154, 32314515) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_2 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 563 4616154 32314515 = (14653249, 134856574) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_3 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 537 14653249 134856574 = (33082865, 378019426) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_4 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 511 33082865 378019426 = (61718631, 844977553) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_5 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 485 61718631 844977553 = (94110591, 1624058697) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_6 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 459 94110591 1624058697 = (124965724, 2797378741) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_7 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 433 124965724 2797378741 = (153777025, 4428019610) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_8 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 407 153777025 4428019610 = (180095356, 6518364407) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_9 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 381 180095356 6518364407 = (203674214, 8987253214) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_10 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 355 203674214 8987253214 = (224455728, 11701162958) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_11 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 329 224455728 11701162958 = (242438602, 14514788110) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_12 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 303 242438602 14514788110 = (257622836, 17282599390) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_13 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 277 257622836 17282599390 = (270008430, 19859067518) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_14 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 251 270008430 19859067518 = (279595422, 22098672638) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_15 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 225 279595422 22098672638 = (286414013, 23864159140) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_16 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 199 286414013 23864159140 = (290665832, 25071937684) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_17 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 173 290665832 25071937684 = (292781491, 25726933427) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_18 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 147 292781491 25726933427 = (293420090, 25941831660) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_19 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 121 293420090 25941831660 = (293453991, 25954174778) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_20 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 95 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_21 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 69 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_22 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 43 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_23 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 26 17 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_8_24 : pluckerChunk 387 127 127 59 514 2 64 cML_w14LaterGeometryArithmetic7045_8 rIL_w14LaterGeometryArithmetic7045_8 4140 17 0 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_8 : pluckerUGFast 387 127 127 59 514 2 = (293453991, 25954174778) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_8 root_w14LaterGeometryArithmetic7045_8 cm_w14LaterGeometryArithmetic7045_8 rl_w14LaterGeometryArithmetic7045_8
  rw [show 127 + 514 = 26 + 615 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_0]
  rw [show 615 = 26 + 589 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_1]
  rw [show 589 = 26 + 563 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_2]
  rw [show 563 = 26 + 537 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_3]
  rw [show 537 = 26 + 511 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_4]
  rw [show 511 = 26 + 485 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_5]
  rw [show 485 = 26 + 459 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_6]
  rw [show 459 = 26 + 433 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_7]
  rw [show 433 = 26 + 407 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_8]
  rw [show 407 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_9]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_10]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_11]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_12]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_13]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_14]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_15]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_16]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_17]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_18]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_19]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_20]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_21]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_22]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_8_23]
  exact w14LaterGeometryArithmetic7045_8_24

private theorem w14LaterGeometryArithmetic7045_9_0 : triRankChunk 64 27 27 12 70 18 0 = 235700 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_9_1 : triRankChunk 64 27 27 12 18 0 235700 = 292256 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_9 : triRankFastB 64 87 27 27 12 = 292256 := by
  apply triRankFastB_of_chunk
  rw [show 87 + 1 = 70 + 18 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_9_0]
  exact w14LaterGeometryArithmetic7045_9_1

private def cML_w14LaterGeometryArithmetic7045_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 142, 153, 163, 172, 180, 187, 193, 198, 202, 205, 207]
private def rIL_w14LaterGeometryArithmetic7045_10 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207]
private theorem cMF_w14LaterGeometryArithmetic7045_10 : cFastB 27 27 12 114 27 27 = 208 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_10 : Nat.sqrt 208 = 14 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_10 : buildCMid 27 27 12 114 (nmin (87 + 1) 27) 0 = cML_w14LaterGeometryArithmetic7045_10 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_10 : buildRInf 3 208 200 1 = rIL_w14LaterGeometryArithmetic7045_10 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_10_0 : pluckerChunk 87 27 27 12 114 3 14 cML_w14LaterGeometryArithmetic7045_10 rIL_w14LaterGeometryArithmetic7045_10 208 26 115 0 0 = (125993, 737344) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_10_1 : pluckerChunk 87 27 27 12 114 3 14 cML_w14LaterGeometryArithmetic7045_10 rIL_w14LaterGeometryArithmetic7045_10 208 26 89 125993 737344 = (441290, 5590279) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_10_2 : pluckerChunk 87 27 27 12 114 3 14 cML_w14LaterGeometryArithmetic7045_10 rIL_w14LaterGeometryArithmetic7045_10 208 26 63 441290 5590279 = (621314, 12705309) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_10_3 : pluckerChunk 87 27 27 12 114 3 14 cML_w14LaterGeometryArithmetic7045_10 rIL_w14LaterGeometryArithmetic7045_10 208 26 37 621314 12705309 = (667670, 15579433) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_10_4 : pluckerChunk 87 27 27 12 114 3 14 cML_w14LaterGeometryArithmetic7045_10 rIL_w14LaterGeometryArithmetic7045_10 208 26 11 667670 15579433 = (667735, 15584868) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_10_5 : pluckerChunk 87 27 27 12 114 3 14 cML_w14LaterGeometryArithmetic7045_10 rIL_w14LaterGeometryArithmetic7045_10 208 11 0 667735 15584868 = (667735, 15584868) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_10 : pluckerUGFast 87 27 27 12 114 3 = (667735, 15584868) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_10 root_w14LaterGeometryArithmetic7045_10 cm_w14LaterGeometryArithmetic7045_10 rl_w14LaterGeometryArithmetic7045_10
  rw [show 27 + 114 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_10_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_10_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_10_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_10_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_10_4]
  exact w14LaterGeometryArithmetic7045_10_5

private theorem w14LaterGeometryArithmetic7045_11_0 : triRankChunk 150 65 65 31 70 135 0 = 561312 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_11_1 : triRankChunk 150 65 65 31 70 65 561312 = 4616379 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_11_2 : triRankChunk 150 65 65 31 65 0 4616379 = 8424939 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_11 : triRankFastB 150 204 65 65 31 = 8424939 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 70 + 135 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_11_0]
  rw [show 135 = 70 + 65 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_11_1]
  exact w14LaterGeometryArithmetic7045_11_2

private def cML_w14LaterGeometryArithmetic7045_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_w14LaterGeometryArithmetic7045_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem cMF_w14LaterGeometryArithmetic7045_12 : cFastB 65 65 31 269 65 65 = 1120 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_12 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_12 : buildCMid 65 65 31 269 (nmin (204 + 1) 65) 0 = cML_w14LaterGeometryArithmetic7045_12 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_12 : buildRInf 61 1120 200 1 = rIL_w14LaterGeometryArithmetic7045_12 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_12_0 : pluckerChunk 204 65 65 31 269 61 33 cML_w14LaterGeometryArithmetic7045_12 rIL_w14LaterGeometryArithmetic7045_12 1120 26 308 0 0 = (228004, 14554644) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_12_1 : pluckerChunk 204 65 65 31 269 61 33 cML_w14LaterGeometryArithmetic7045_12 rIL_w14LaterGeometryArithmetic7045_12 1120 26 282 228004 14554644 = (1529928, 101070339) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_12_2 : pluckerChunk 204 65 65 31 269 61 33 cML_w14LaterGeometryArithmetic7045_12 rIL_w14LaterGeometryArithmetic7045_12 1120 26 256 1529928 101070339 = (4209618, 294751275) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_12_3 : pluckerChunk 204 65 65 31 269 61 33 cML_w14LaterGeometryArithmetic7045_12 rIL_w14LaterGeometryArithmetic7045_12 1120 26 230 4209618 294751275 = (6473984, 509152839) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_12_4 : pluckerChunk 204 65 65 31 269 61 33 cML_w14LaterGeometryArithmetic7045_12 rIL_w14LaterGeometryArithmetic7045_12 1120 26 204 6473984 509152839 = (7981230, 691013115) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_12_5 : pluckerChunk 204 65 65 31 269 61 33 cML_w14LaterGeometryArithmetic7045_12 rIL_w14LaterGeometryArithmetic7045_12 1120 26 178 7981230 691013115 = (8733141, 801213516) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_12_6 : pluckerChunk 204 65 65 31 269 61 33 cML_w14LaterGeometryArithmetic7045_12 rIL_w14LaterGeometryArithmetic7045_12 1120 26 152 8733141 801213516 = (8868952, 824518436) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_12_7 : pluckerChunk 204 65 65 31 269 61 33 cML_w14LaterGeometryArithmetic7045_12 rIL_w14LaterGeometryArithmetic7045_12 1120 26 126 8868952 824518436 = (8868952, 824518436) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_12_8 : pluckerChunk 204 65 65 31 269 61 33 cML_w14LaterGeometryArithmetic7045_12 rIL_w14LaterGeometryArithmetic7045_12 1120 26 100 8868952 824518436 = (8868952, 824518436) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_12_9 : pluckerChunk 204 65 65 31 269 61 33 cML_w14LaterGeometryArithmetic7045_12 rIL_w14LaterGeometryArithmetic7045_12 1120 26 74 8868952 824518436 = (8868952, 824518436) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_12_10 : pluckerChunk 204 65 65 31 269 61 33 cML_w14LaterGeometryArithmetic7045_12 rIL_w14LaterGeometryArithmetic7045_12 1120 26 48 8868952 824518436 = (8868952, 824518436) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_12_11 : pluckerChunk 204 65 65 31 269 61 33 cML_w14LaterGeometryArithmetic7045_12 rIL_w14LaterGeometryArithmetic7045_12 1120 26 22 8868952 824518436 = (8868952, 824518436) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_12_12 : pluckerChunk 204 65 65 31 269 61 33 cML_w14LaterGeometryArithmetic7045_12 rIL_w14LaterGeometryArithmetic7045_12 1120 22 0 8868952 824518436 = (8868952, 824518436) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_12 : pluckerUGFast 204 65 65 31 269 61 = (8868952, 824518436) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_12 root_w14LaterGeometryArithmetic7045_12 cm_w14LaterGeometryArithmetic7045_12 rl_w14LaterGeometryArithmetic7045_12
  rw [show 65 + 269 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_12_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_12_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_12_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_12_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_12_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_12_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_12_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_12_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_12_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_12_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_12_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_12_11]
  exact w14LaterGeometryArithmetic7045_12_12

private def cML_w14LaterGeometryArithmetic7045_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_w14LaterGeometryArithmetic7045_13 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092]
private theorem cMF_w14LaterGeometryArithmetic7045_13 : cFastB 65 65 31 269 65 65 = 1120 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_13 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_13 : buildCMid 65 65 31 269 (nmin (204 + 1) 65) 0 = cML_w14LaterGeometryArithmetic7045_13 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_13 : buildRInf 4 1120 200 1 = rIL_w14LaterGeometryArithmetic7045_13 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_13_0 : pluckerChunk 204 65 65 31 269 4 33 cML_w14LaterGeometryArithmetic7045_13 rIL_w14LaterGeometryArithmetic7045_13 1120 26 308 0 0 = (326557, 2229933) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_13_1 : pluckerChunk 204 65 65 31 269 4 33 cML_w14LaterGeometryArithmetic7045_13 rIL_w14LaterGeometryArithmetic7045_13 1120 26 282 326557 2229933 = (2256849, 20384673) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_13_2 : pluckerChunk 204 65 65 31 269 4 33 cML_w14LaterGeometryArithmetic7045_13 rIL_w14LaterGeometryArithmetic7045_13 1120 26 256 2256849 20384673 = (6480869, 77654629) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_13_3 : pluckerChunk 204 65 65 31 269 4 33 cML_w14LaterGeometryArithmetic7045_13 rIL_w14LaterGeometryArithmetic7045_13 1120 26 230 6480869 77654629 = (10672701, 196461069) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_13_4 : pluckerChunk 204 65 65 31 269 4 33 cML_w14LaterGeometryArithmetic7045_13 rIL_w14LaterGeometryArithmetic7045_13 1120 26 204 10672701 196461069 = (14172054, 377489460) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_13_5 : pluckerChunk 204 65 65 31 269 4 33 cML_w14LaterGeometryArithmetic7045_13 rIL_w14LaterGeometryArithmetic7045_13 1120 26 178 14172054 377489460 = (16916120, 590098662) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_13_6 : pluckerChunk 204 65 65 31 269 4 33 cML_w14LaterGeometryArithmetic7045_13 rIL_w14LaterGeometryArithmetic7045_13 1120 26 152 16916120 590098662 = (18903066, 795110976) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_13_7 : pluckerChunk 204 65 65 31 269 4 33 cML_w14LaterGeometryArithmetic7045_13 rIL_w14LaterGeometryArithmetic7045_13 1120 26 126 18903066 795110976 = (20133143, 953192049) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_13_8 : pluckerChunk 204 65 65 31 269 4 33 cML_w14LaterGeometryArithmetic7045_13 rIL_w14LaterGeometryArithmetic7045_13 1120 26 100 20133143 953192049 = (20657654, 1033456674) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_13_9 : pluckerChunk 204 65 65 31 269 4 33 cML_w14LaterGeometryArithmetic7045_13 rIL_w14LaterGeometryArithmetic7045_13 1120 26 74 20657654 1033456674 = (20736168, 1047289705) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_13_10 : pluckerChunk 204 65 65 31 269 4 33 cML_w14LaterGeometryArithmetic7045_13 rIL_w14LaterGeometryArithmetic7045_13 1120 26 48 20736168 1047289705 = (20736168, 1047289705) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_13_11 : pluckerChunk 204 65 65 31 269 4 33 cML_w14LaterGeometryArithmetic7045_13 rIL_w14LaterGeometryArithmetic7045_13 1120 26 22 20736168 1047289705 = (20736168, 1047289705) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_13_12 : pluckerChunk 204 65 65 31 269 4 33 cML_w14LaterGeometryArithmetic7045_13 rIL_w14LaterGeometryArithmetic7045_13 1120 22 0 20736168 1047289705 = (20736168, 1047289705) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_13 : pluckerUGFast 204 65 65 31 269 4 = (20736168, 1047289705) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_13 root_w14LaterGeometryArithmetic7045_13 cm_w14LaterGeometryArithmetic7045_13 rl_w14LaterGeometryArithmetic7045_13
  rw [show 65 + 269 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_13_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_13_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_13_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_13_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_13_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_13_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_13_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_13_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_13_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_13_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_13_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_13_11]
  exact w14LaterGeometryArithmetic7045_13_12

private theorem w14LaterGeometryArithmetic7045_14_0 : triRankChunk 135 58 58 27 70 115 0 = 489974 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_14_1 : triRankChunk 135 58 58 27 70 45 489974 = 3964844 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_14_2 : triRankChunk 135 58 58 27 45 0 3964844 = 5483949 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_14 : triRankFastB 135 184 58 58 27 = 5483949 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_14_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_14_1]
  exact w14LaterGeometryArithmetic7045_14_2

private def cML_w14LaterGeometryArithmetic7045_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_w14LaterGeometryArithmetic7045_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_w14LaterGeometryArithmetic7045_15 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_15 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_15 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_w14LaterGeometryArithmetic7045_15 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_15 : buildRInf 38 896 200 1 = rIL_w14LaterGeometryArithmetic7045_15 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_15_0 : pluckerChunk 184 58 58 27 242 38 29 cML_w14LaterGeometryArithmetic7045_15 rIL_w14LaterGeometryArithmetic7045_15 896 26 274 0 0 = (233191, 9522253) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_15_1 : pluckerChunk 184 58 58 27 242 38 29 cML_w14LaterGeometryArithmetic7045_15 rIL_w14LaterGeometryArithmetic7045_15 896 26 248 233191 9522253 = (1568187, 67525971) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_15_2 : pluckerChunk 184 58 58 27 242 38 29 cML_w14LaterGeometryArithmetic7045_15 rIL_w14LaterGeometryArithmetic7045_15 896 26 222 1568187 67525971 = (3919924, 191547442) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_15_3 : pluckerChunk 184 58 58 27 242 38 29 cML_w14LaterGeometryArithmetic7045_15 rIL_w14LaterGeometryArithmetic7045_15 896 26 196 3919924 191547442 = (5737948, 332944672) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_15_4 : pluckerChunk 184 58 58 27 242 38 29 cML_w14LaterGeometryArithmetic7045_15 rIL_w14LaterGeometryArithmetic7045_15 896 26 170 5737948 332944672 = (6950276, 458642478) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_15_5 : pluckerChunk 184 58 58 27 242 38 29 cML_w14LaterGeometryArithmetic7045_15 rIL_w14LaterGeometryArithmetic7045_15 896 26 144 6950276 458642478 = (7557533, 537222256) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_15_6 : pluckerChunk 184 58 58 27 242 38 29 cML_w14LaterGeometryArithmetic7045_15 rIL_w14LaterGeometryArithmetic7045_15 896 26 118 7557533 537222256 = (7662797, 553406675) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_15_7 : pluckerChunk 184 58 58 27 242 38 29 cML_w14LaterGeometryArithmetic7045_15 rIL_w14LaterGeometryArithmetic7045_15 896 26 92 7662797 553406675 = (7662797, 553406675) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_15_8 : pluckerChunk 184 58 58 27 242 38 29 cML_w14LaterGeometryArithmetic7045_15 rIL_w14LaterGeometryArithmetic7045_15 896 26 66 7662797 553406675 = (7662797, 553406675) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_15_9 : pluckerChunk 184 58 58 27 242 38 29 cML_w14LaterGeometryArithmetic7045_15 rIL_w14LaterGeometryArithmetic7045_15 896 26 40 7662797 553406675 = (7662797, 553406675) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_15_10 : pluckerChunk 184 58 58 27 242 38 29 cML_w14LaterGeometryArithmetic7045_15 rIL_w14LaterGeometryArithmetic7045_15 896 26 14 7662797 553406675 = (7662797, 553406675) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_15_11 : pluckerChunk 184 58 58 27 242 38 29 cML_w14LaterGeometryArithmetic7045_15 rIL_w14LaterGeometryArithmetic7045_15 896 14 0 7662797 553406675 = (7662797, 553406675) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_15 : pluckerUGFast 184 58 58 27 242 38 = (7662797, 553406675) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_15 root_w14LaterGeometryArithmetic7045_15 cm_w14LaterGeometryArithmetic7045_15 rl_w14LaterGeometryArithmetic7045_15
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_15_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_15_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_15_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_15_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_15_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_15_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_15_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_15_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_15_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_15_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_15_10]
  exact w14LaterGeometryArithmetic7045_15_11

end Koala7000.MiddleBanks

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w14LaterGeometryArithmetic7045_16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_w14LaterGeometryArithmetic7045_16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884]
private theorem cMF_w14LaterGeometryArithmetic7045_16 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_16 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_16 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_w14LaterGeometryArithmetic7045_16 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_16 : buildRInf 8 896 200 1 = rIL_w14LaterGeometryArithmetic7045_16 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_16_0 : pluckerChunk 184 58 58 27 242 8 29 cML_w14LaterGeometryArithmetic7045_16 rIL_w14LaterGeometryArithmetic7045_16 896 26 274 0 0 = (285061, 3087433) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_16_1 : pluckerChunk 184 58 58 27 242 8 29 cML_w14LaterGeometryArithmetic7045_16 rIL_w14LaterGeometryArithmetic7045_16 896 26 248 285061 3087433 = (1950777, 25442421) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_16_2 : pluckerChunk 184 58 58 27 242 8 29 cML_w14LaterGeometryArithmetic7045_16 rIL_w14LaterGeometryArithmetic7045_16 896 26 222 1950777 25442421 = (5035222, 88835100) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_16_3 : pluckerChunk 184 58 58 27 242 8 29 cML_w14LaterGeometryArithmetic7045_16 rIL_w14LaterGeometryArithmetic7045_16 896 26 196 5035222 88835100 = (7679205, 200134844) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_16_4 : pluckerChunk 184 58 58 27 242 8 29 cML_w14LaterGeometryArithmetic7045_16 rIL_w14LaterGeometryArithmetic7045_16 896 26 170 7679205 200134844 = (9720933, 338511680) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_16_5 : pluckerChunk 184 58 58 27 242 8 29 cML_w14LaterGeometryArithmetic7045_16 rIL_w14LaterGeometryArithmetic7045_16 896 26 144 9720933 338511680 = (11156965, 472821700) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_16_6 : pluckerChunk 184 58 58 27 242 8 29 cML_w14LaterGeometryArithmetic7045_16 rIL_w14LaterGeometryArithmetic7045_16 896 26 118 11156965 472821700 = (11987382, 571579359) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_16_7 : pluckerChunk 184 58 58 27 242 8 29 cML_w14LaterGeometryArithmetic7045_16 rIL_w14LaterGeometryArithmetic7045_16 896 26 92 11987382 571579359 = (12264827, 611340743) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_16_8 : pluckerChunk 184 58 58 27 242 8 29 cML_w14LaterGeometryArithmetic7045_16 rIL_w14LaterGeometryArithmetic7045_16 896 26 66 12264827 611340743 = (12279611, 613797238) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_16_9 : pluckerChunk 184 58 58 27 242 8 29 cML_w14LaterGeometryArithmetic7045_16 rIL_w14LaterGeometryArithmetic7045_16 896 26 40 12279611 613797238 = (12279611, 613797238) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_16_10 : pluckerChunk 184 58 58 27 242 8 29 cML_w14LaterGeometryArithmetic7045_16 rIL_w14LaterGeometryArithmetic7045_16 896 26 14 12279611 613797238 = (12279611, 613797238) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_16_11 : pluckerChunk 184 58 58 27 242 8 29 cML_w14LaterGeometryArithmetic7045_16 rIL_w14LaterGeometryArithmetic7045_16 896 14 0 12279611 613797238 = (12279611, 613797238) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_16 : pluckerUGFast 184 58 58 27 242 8 = (12279611, 613797238) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_16 root_w14LaterGeometryArithmetic7045_16 cm_w14LaterGeometryArithmetic7045_16 rl_w14LaterGeometryArithmetic7045_16
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_16_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_16_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_16_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_16_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_16_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_16_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_16_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_16_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_16_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_16_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_16_10]
  exact w14LaterGeometryArithmetic7045_16_11

private theorem w14LaterGeometryArithmetic7045_17_0 : triRankChunk 132 56 56 26 70 111 0 = 461597 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_17_1 : triRankChunk 132 56 56 26 70 41 461597 = 3736883 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_17_2 : triRankChunk 132 56 56 26 41 0 3736883 = 4921590 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_17 : triRankFastB 132 180 56 56 26 = 4921590 := by
  apply triRankFastB_of_chunk
  rw [show 180 + 1 = 70 + 111 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_17_0]
  rw [show 111 = 70 + 41 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_17_1]
  exact w14LaterGeometryArithmetic7045_17_2

private def cML_w14LaterGeometryArithmetic7045_18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_w14LaterGeometryArithmetic7045_18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831]
private theorem cMF_w14LaterGeometryArithmetic7045_18 : cFastB 56 56 26 236 56 56 = 837 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_18 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_18 : buildCMid 56 56 26 236 (nmin (180 + 1) 56) 0 = cML_w14LaterGeometryArithmetic7045_18 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_18 : buildRInf 25 837 200 1 = rIL_w14LaterGeometryArithmetic7045_18 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_18_0 : pluckerChunk 180 56 56 26 236 25 28 cML_w14LaterGeometryArithmetic7045_18 rIL_w14LaterGeometryArithmetic7045_18 837 26 266 0 0 = (248752, 6923580) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_18_1 : pluckerChunk 180 56 56 26 236 25 28 cML_w14LaterGeometryArithmetic7045_18 rIL_w14LaterGeometryArithmetic7045_18 837 26 240 248752 6923580 = (1682964, 50579367) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_18_2 : pluckerChunk 180 56 56 26 236 25 28 cML_w14LaterGeometryArithmetic7045_18 rIL_w14LaterGeometryArithmetic7045_18 837 26 214 1682964 50579367 = (4092868, 149201528) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_18_3 : pluckerChunk 180 56 56 26 236 25 28 cML_w14LaterGeometryArithmetic7045_18 rIL_w14LaterGeometryArithmetic7045_18 837 26 188 4092868 149201528 = (5972577, 274042504) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_18_4 : pluckerChunk 180 56 56 26 236 25 28 cML_w14LaterGeometryArithmetic7045_18 rIL_w14LaterGeometryArithmetic7045_18 837 26 162 5972577 274042504 = (7286474, 395348000) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_18_5 : pluckerChunk 180 56 56 26 236 25 28 cML_w14LaterGeometryArithmetic7045_18 rIL_w14LaterGeometryArithmetic7045_18 837 26 136 7286474 395348000 = (8034559, 483695540) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_18_6 : pluckerChunk 180 56 56 26 236 25 28 cML_w14LaterGeometryArithmetic7045_18 rIL_w14LaterGeometryArithmetic7045_18 837 26 110 8034559 483695540 = (8250047, 514517455) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_18_7 : pluckerChunk 180 56 56 26 236 25 28 cML_w14LaterGeometryArithmetic7045_18 rIL_w14LaterGeometryArithmetic7045_18 837 26 84 8250047 514517455 = (8252543, 514938866) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_18_8 : pluckerChunk 180 56 56 26 236 25 28 cML_w14LaterGeometryArithmetic7045_18 rIL_w14LaterGeometryArithmetic7045_18 837 26 58 8252543 514938866 = (8252543, 514938866) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_18_9 : pluckerChunk 180 56 56 26 236 25 28 cML_w14LaterGeometryArithmetic7045_18 rIL_w14LaterGeometryArithmetic7045_18 837 26 32 8252543 514938866 = (8252543, 514938866) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_18_10 : pluckerChunk 180 56 56 26 236 25 28 cML_w14LaterGeometryArithmetic7045_18 rIL_w14LaterGeometryArithmetic7045_18 837 26 6 8252543 514938866 = (8252543, 514938866) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_18_11 : pluckerChunk 180 56 56 26 236 25 28 cML_w14LaterGeometryArithmetic7045_18 rIL_w14LaterGeometryArithmetic7045_18 837 6 0 8252543 514938866 = (8252543, 514938866) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_18 : pluckerUGFast 180 56 56 26 236 25 = (8252543, 514938866) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_18 root_w14LaterGeometryArithmetic7045_18 cm_w14LaterGeometryArithmetic7045_18 rl_w14LaterGeometryArithmetic7045_18
  rw [show 56 + 236 = 26 + 266 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_18_0]
  rw [show 266 = 26 + 240 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_18_1]
  rw [show 240 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_18_2]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_18_3]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_18_4]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_18_5]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_18_6]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_18_7]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_18_8]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_18_9]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_18_10]
  exact w14LaterGeometryArithmetic7045_18_11

private def cML_w14LaterGeometryArithmetic7045_19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_w14LaterGeometryArithmetic7045_19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822]
private theorem cMF_w14LaterGeometryArithmetic7045_19 : cFastB 56 56 26 236 56 56 = 837 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_19 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_19 : buildCMid 56 56 26 236 (nmin (180 + 1) 56) 0 = cML_w14LaterGeometryArithmetic7045_19 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_19 : buildRInf 12 837 200 1 = rIL_w14LaterGeometryArithmetic7045_19 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_19_0 : pluckerChunk 180 56 56 26 236 12 28 cML_w14LaterGeometryArithmetic7045_19 rIL_w14LaterGeometryArithmetic7045_19 837 26 266 0 0 = (271229, 4022773) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_19_1 : pluckerChunk 180 56 56 26 236 12 28 cML_w14LaterGeometryArithmetic7045_19 rIL_w14LaterGeometryArithmetic7045_19 837 26 240 271229 4022773 = (1848753, 31514217) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_19_2 : pluckerChunk 180 56 56 26 236 12 28 cML_w14LaterGeometryArithmetic7045_19 rIL_w14LaterGeometryArithmetic7045_19 837 26 214 1848753 31514217 = (4569289, 103632964) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_19_3 : pluckerChunk 180 56 56 26 236 12 28 cML_w14LaterGeometryArithmetic7045_19 rIL_w14LaterGeometryArithmetic7045_19 837 26 188 4569289 103632964 = (6789398, 216021852) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_19_4 : pluckerChunk 180 56 56 26 236 12 28 cML_w14LaterGeometryArithmetic7045_19 rIL_w14LaterGeometryArithmetic7045_19 837 26 162 6789398 216021852 = (8443765, 342573498) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_19_5 : pluckerChunk 180 56 56 26 236 12 28 cML_w14LaterGeometryArithmetic7045_19 rIL_w14LaterGeometryArithmetic7045_19 837 26 136 8443765 342573498 = (9532320, 453871880) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_19_6 : pluckerChunk 180 56 56 26 236 12 28 cML_w14LaterGeometryArithmetic7045_19 rIL_w14LaterGeometryArithmetic7045_19 837 26 110 9532320 453871880 = (10057464, 520820212) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_19_7 : pluckerChunk 180 56 56 26 236 12 28 cML_w14LaterGeometryArithmetic7045_19 rIL_w14LaterGeometryArithmetic7045_19 837 26 84 10057464 520820212 = (10148243, 534537144) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_19_8 : pluckerChunk 180 56 56 26 236 12 28 cML_w14LaterGeometryArithmetic7045_19 rIL_w14LaterGeometryArithmetic7045_19 837 26 58 10148243 534537144 = (10148243, 534537144) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_19_9 : pluckerChunk 180 56 56 26 236 12 28 cML_w14LaterGeometryArithmetic7045_19 rIL_w14LaterGeometryArithmetic7045_19 837 26 32 10148243 534537144 = (10148243, 534537144) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_19_10 : pluckerChunk 180 56 56 26 236 12 28 cML_w14LaterGeometryArithmetic7045_19 rIL_w14LaterGeometryArithmetic7045_19 837 26 6 10148243 534537144 = (10148243, 534537144) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_19_11 : pluckerChunk 180 56 56 26 236 12 28 cML_w14LaterGeometryArithmetic7045_19 rIL_w14LaterGeometryArithmetic7045_19 837 6 0 10148243 534537144 = (10148243, 534537144) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_19 : pluckerUGFast 180 56 56 26 236 12 = (10148243, 534537144) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_19 root_w14LaterGeometryArithmetic7045_19 cm_w14LaterGeometryArithmetic7045_19 rl_w14LaterGeometryArithmetic7045_19
  rw [show 56 + 236 = 26 + 266 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_19_0]
  rw [show 266 = 26 + 240 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_19_1]
  rw [show 240 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_19_2]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_19_3]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_19_4]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_19_5]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_19_6]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_19_7]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_19_8]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_19_9]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_19_10]
  exact w14LaterGeometryArithmetic7045_19_11

private theorem w14LaterGeometryArithmetic7045_20_0 : triRankChunk 127 54 54 25 70 104 0 = 454136 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_20_1 : triRankChunk 127 54 54 25 70 34 454136 = 3527715 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_20_2 : triRankChunk 127 54 54 25 34 0 3527715 = 4244395 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_20 : triRankFastB 127 173 54 54 25 = 4244395 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 70 + 104 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_20_0]
  rw [show 104 = 70 + 34 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_20_1]
  exact w14LaterGeometryArithmetic7045_20_2

private def cML_w14LaterGeometryArithmetic7045_21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_w14LaterGeometryArithmetic7045_21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747]
private theorem cMF_w14LaterGeometryArithmetic7045_21 : cFastB 54 54 25 227 54 54 = 780 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_21 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_21 : buildCMid 54 54 25 227 (nmin (173 + 1) 54) 0 = cML_w14LaterGeometryArithmetic7045_21 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_21 : buildRInf 25 780 200 1 = rIL_w14LaterGeometryArithmetic7045_21 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_21_0 : pluckerChunk 173 54 54 25 227 25 27 cML_w14LaterGeometryArithmetic7045_21 rIL_w14LaterGeometryArithmetic7045_21 780 26 255 0 0 = (236649, 6586950) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_21_1 : pluckerChunk 173 54 54 25 227 25 27 cML_w14LaterGeometryArithmetic7045_21 rIL_w14LaterGeometryArithmetic7045_21 780 26 229 236649 6586950 = (1593693, 47903946) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_21_2 : pluckerChunk 173 54 54 25 227 25 27 cML_w14LaterGeometryArithmetic7045_21 rIL_w14LaterGeometryArithmetic7045_21 780 26 203 1593693 47903946 = (3704899, 137345070) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_21_3 : pluckerChunk 173 54 54 25 227 25 27 cML_w14LaterGeometryArithmetic7045_21 rIL_w14LaterGeometryArithmetic7045_21 780 26 177 3704899 137345070 = (5298231, 245969872) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_21_4 : pluckerChunk 173 54 54 25 227 25 27 cML_w14LaterGeometryArithmetic7045_21 rIL_w14LaterGeometryArithmetic7045_21 780 26 151 5298231 245969872 = (6364283, 346228498) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_21_5 : pluckerChunk 173 54 54 25 227 25 27 cML_w14LaterGeometryArithmetic7045_21 rIL_w14LaterGeometryArithmetic7045_21 780 26 125 6364283 346228498 = (6903311, 410730990) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_21_6 : pluckerChunk 173 54 54 25 227 25 27 cML_w14LaterGeometryArithmetic7045_21 rIL_w14LaterGeometryArithmetic7045_21 780 26 99 6903311 410730990 = (6997849, 424310485) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_21_7 : pluckerChunk 173 54 54 25 227 25 27 cML_w14LaterGeometryArithmetic7045_21 rIL_w14LaterGeometryArithmetic7045_21 780 26 73 6997849 424310485 = (6997849, 424310485) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_21_8 : pluckerChunk 173 54 54 25 227 25 27 cML_w14LaterGeometryArithmetic7045_21 rIL_w14LaterGeometryArithmetic7045_21 780 26 47 6997849 424310485 = (6997849, 424310485) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_21_9 : pluckerChunk 173 54 54 25 227 25 27 cML_w14LaterGeometryArithmetic7045_21 rIL_w14LaterGeometryArithmetic7045_21 780 26 21 6997849 424310485 = (6997849, 424310485) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_21_10 : pluckerChunk 173 54 54 25 227 25 27 cML_w14LaterGeometryArithmetic7045_21 rIL_w14LaterGeometryArithmetic7045_21 780 21 0 6997849 424310485 = (6997849, 424310485) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_21 : pluckerUGFast 173 54 54 25 227 25 = (6997849, 424310485) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_21 root_w14LaterGeometryArithmetic7045_21 cm_w14LaterGeometryArithmetic7045_21 rl_w14LaterGeometryArithmetic7045_21
  rw [show 54 + 227 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_21_0]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_21_1]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_21_2]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_21_3]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_21_4]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_21_5]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_21_6]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_21_7]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_21_8]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_21_9]
  exact w14LaterGeometryArithmetic7045_21_10

private def cML_w14LaterGeometryArithmetic7045_22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_w14LaterGeometryArithmetic7045_22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762]
private theorem cMF_w14LaterGeometryArithmetic7045_22 : cFastB 54 54 25 227 54 54 = 780 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_22 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_22 : buildCMid 54 54 25 227 (nmin (173 + 1) 54) 0 = cML_w14LaterGeometryArithmetic7045_22 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_22 : buildRInf 15 780 200 1 = rIL_w14LaterGeometryArithmetic7045_22 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_22_0 : pluckerChunk 173 54 54 25 227 15 27 cML_w14LaterGeometryArithmetic7045_22 rIL_w14LaterGeometryArithmetic7045_22 780 26 255 0 0 = (253939, 4528460) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_22_1 : pluckerChunk 173 54 54 25 227 15 27 cML_w14LaterGeometryArithmetic7045_22 rIL_w14LaterGeometryArithmetic7045_22 780 26 229 253939 4528460 = (1721223, 34513746) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_22_2 : pluckerChunk 173 54 54 25 227 15 27 cML_w14LaterGeometryArithmetic7045_22 rIL_w14LaterGeometryArithmetic7045_22 780 26 203 1721223 34513746 = (4053018, 107869965) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_22_3 : pluckerChunk 173 54 54 25 227 15 27 cML_w14LaterGeometryArithmetic7045_22 rIL_w14LaterGeometryArithmetic7045_22 780 26 177 4053018 107869965 = (5875904, 211371493) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_22_4 : pluckerChunk 173 54 54 25 227 15 27 cML_w14LaterGeometryArithmetic7045_22 rIL_w14LaterGeometryArithmetic7045_22 780 26 151 5875904 211371493 = (7171510, 318443653) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_22_5 : pluckerChunk 173 54 54 25 227 15 27 cML_w14LaterGeometryArithmetic7045_22 rIL_w14LaterGeometryArithmetic7045_22 780 26 125 7171510 318443653 = (7939836, 401667884) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_22_6 : pluckerChunk 173 54 54 25 227 15 27 cML_w14LaterGeometryArithmetic7045_22 rIL_w14LaterGeometryArithmetic7045_22 780 26 99 7939836 401667884 = (8201408, 436487953) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_22_7 : pluckerChunk 173 54 54 25 227 15 27 cML_w14LaterGeometryArithmetic7045_22 rIL_w14LaterGeometryArithmetic7045_22 780 26 73 8201408 436487953 = (8211955, 438140318) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_22_8 : pluckerChunk 173 54 54 25 227 15 27 cML_w14LaterGeometryArithmetic7045_22 rIL_w14LaterGeometryArithmetic7045_22 780 26 47 8211955 438140318 = (8211955, 438140318) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_22_9 : pluckerChunk 173 54 54 25 227 15 27 cML_w14LaterGeometryArithmetic7045_22 rIL_w14LaterGeometryArithmetic7045_22 780 26 21 8211955 438140318 = (8211955, 438140318) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_22_10 : pluckerChunk 173 54 54 25 227 15 27 cML_w14LaterGeometryArithmetic7045_22 rIL_w14LaterGeometryArithmetic7045_22 780 21 0 8211955 438140318 = (8211955, 438140318) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_22 : pluckerUGFast 173 54 54 25 227 15 = (8211955, 438140318) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_22 root_w14LaterGeometryArithmetic7045_22 cm_w14LaterGeometryArithmetic7045_22 rl_w14LaterGeometryArithmetic7045_22
  rw [show 54 + 227 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_22_0]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_22_1]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_22_2]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_22_3]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_22_4]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_22_5]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_22_6]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_22_7]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_22_8]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_22_9]
  exact w14LaterGeometryArithmetic7045_22_10

private theorem w14LaterGeometryArithmetic7045_23_0 : triRankChunk 134 56 56 25 70 114 0 = 438521 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_23_1 : triRankChunk 134 56 56 25 70 44 438521 = 3666246 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_23_2 : triRankChunk 134 56 56 25 44 0 3666246 = 5068101 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_23 : triRankFastB 134 183 56 56 25 = 5068101 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 70 + 114 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_23_0]
  rw [show 114 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_23_1]
  exact w14LaterGeometryArithmetic7045_23_2

end Koala7000.MiddleBanks

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w14LaterGeometryArithmetic7045_24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_w14LaterGeometryArithmetic7045_24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831]
private theorem cMF_w14LaterGeometryArithmetic7045_24 : cFastB 56 56 25 239 56 56 = 832 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_24 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_24 : buildCMid 56 56 25 239 (nmin (183 + 1) 56) 0 = cML_w14LaterGeometryArithmetic7045_24 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_24 : buildRInf 25 832 200 1 = rIL_w14LaterGeometryArithmetic7045_24 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_24_0 : pluckerChunk 183 56 56 25 239 25 28 cML_w14LaterGeometryArithmetic7045_24 rIL_w14LaterGeometryArithmetic7045_24 832 26 269 0 0 = (253939, 7067850) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_24_1 : pluckerChunk 183 56 56 25 239 25 28 cML_w14LaterGeometryArithmetic7045_24 rIL_w14LaterGeometryArithmetic7045_24 832 26 243 253939 7067850 = (1721223, 51725976) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_24_2 : pluckerChunk 183 56 56 25 239 25 28 cML_w14LaterGeometryArithmetic7045_24 rIL_w14LaterGeometryArithmetic7045_24 832 26 217 1721223 51725976 = (4180373, 152546976) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_24_3 : pluckerChunk 183 56 56 25 239 25 28 cML_w14LaterGeometryArithmetic7045_24 rIL_w14LaterGeometryArithmetic7045_24 832 26 191 4180373 152546976 = (6112173, 281015498) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_24_4 : pluckerChunk 183 56 56 25 239 25 28 cML_w14LaterGeometryArithmetic7045_24 rIL_w14LaterGeometryArithmetic7045_24 832 26 165 6112173 281015498 = (7481541, 407574996) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_24_5 : pluckerChunk 183 56 56 25 239 25 28 cML_w14LaterGeometryArithmetic7045_24 rIL_w14LaterGeometryArithmetic7045_24 832 26 139 7481541 407574996 = (8288477, 502978985) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_24_6 : pluckerChunk 183 56 56 25 239 25 28 cML_w14LaterGeometryArithmetic7045_24 rIL_w14LaterGeometryArithmetic7045_24 832 26 113 8288477 502978985 = (8553717, 541008989) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_24_7 : pluckerChunk 183 56 56 25 239 25 28 cML_w14LaterGeometryArithmetic7045_24 rIL_w14LaterGeometryArithmetic7045_24 832 26 87 8553717 541008989 = (8560572, 542162550) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_24_8 : pluckerChunk 183 56 56 25 239 25 28 cML_w14LaterGeometryArithmetic7045_24 rIL_w14LaterGeometryArithmetic7045_24 832 26 61 8560572 542162550 = (8560572, 542162550) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_24_9 : pluckerChunk 183 56 56 25 239 25 28 cML_w14LaterGeometryArithmetic7045_24 rIL_w14LaterGeometryArithmetic7045_24 832 26 35 8560572 542162550 = (8560572, 542162550) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_24_10 : pluckerChunk 183 56 56 25 239 25 28 cML_w14LaterGeometryArithmetic7045_24 rIL_w14LaterGeometryArithmetic7045_24 832 26 9 8560572 542162550 = (8560572, 542162550) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_24_11 : pluckerChunk 183 56 56 25 239 25 28 cML_w14LaterGeometryArithmetic7045_24 rIL_w14LaterGeometryArithmetic7045_24 832 9 0 8560572 542162550 = (8560572, 542162550) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_24 : pluckerUGFast 183 56 56 25 239 25 = (8560572, 542162550) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_24 root_w14LaterGeometryArithmetic7045_24 cm_w14LaterGeometryArithmetic7045_24 rl_w14LaterGeometryArithmetic7045_24
  rw [show 56 + 239 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_24_0]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_24_1]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_24_2]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_24_3]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_24_4]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_24_5]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_24_6]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_24_7]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_24_8]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_24_9]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_24_10]
  exact w14LaterGeometryArithmetic7045_24_11

private def cML_w14LaterGeometryArithmetic7045_25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_w14LaterGeometryArithmetic7045_25 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814]
private theorem cMF_w14LaterGeometryArithmetic7045_25 : cFastB 56 56 25 239 56 56 = 832 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_25 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_25 : buildCMid 56 56 25 239 (nmin (183 + 1) 56) 0 = cML_w14LaterGeometryArithmetic7045_25 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_25 : buildRInf 20 832 200 1 = rIL_w14LaterGeometryArithmetic7045_25 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_25_0 : pluckerChunk 183 56 56 25 239 20 28 cML_w14LaterGeometryArithmetic7045_25 rIL_w14LaterGeometryArithmetic7045_25 832 26 269 0 0 = (262584, 5995380) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_25_1 : pluckerChunk 183 56 56 25 239 20 28 cML_w14LaterGeometryArithmetic7045_25 rIL_w14LaterGeometryArithmetic7045_25 832 26 243 262584 5995380 = (1784988, 44712051) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_25_2 : pluckerChunk 183 56 56 25 239 20 28 cML_w14LaterGeometryArithmetic7045_25 rIL_w14LaterGeometryArithmetic7045_25 832 26 217 1784988 44712051 = (4357166, 136571710) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_25_3 : pluckerChunk 183 56 56 25 239 20 28 cML_w14LaterGeometryArithmetic7045_25 rIL_w14LaterGeometryArithmetic7045_25 832 26 191 4357166 136571710 = (6406304, 261675208) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_25_4 : pluckerChunk 183 56 56 25 239 20 28 cML_w14LaterGeometryArithmetic7045_25 rIL_w14LaterGeometryArithmetic7045_25 832 26 165 6406304 261675208 = (7893010, 390971258) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_25_5 : pluckerChunk 183 56 56 25 239 20 28 cML_w14LaterGeometryArithmetic7045_25 rIL_w14LaterGeometryArithmetic7045_25 832 26 139 7893010 390971258 = (8817284, 495213396) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_25_6 : pluckerChunk 183 56 56 25 239 20 28 cML_w14LaterGeometryArithmetic7045_25 rIL_w14LaterGeometryArithmetic7045_25 832 26 113 8817284 495213396 = (9187271, 546305593) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_25_7 : pluckerChunk 183 56 56 25 239 20 28 cML_w14LaterGeometryArithmetic7045_25 rIL_w14LaterGeometryArithmetic7045_25 832 26 87 9187271 546305593 = (9214215, 550668584) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_25_8 : pluckerChunk 183 56 56 25 239 20 28 cML_w14LaterGeometryArithmetic7045_25 rIL_w14LaterGeometryArithmetic7045_25 832 26 61 9214215 550668584 = (9214215, 550668584) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_25_9 : pluckerChunk 183 56 56 25 239 20 28 cML_w14LaterGeometryArithmetic7045_25 rIL_w14LaterGeometryArithmetic7045_25 832 26 35 9214215 550668584 = (9214215, 550668584) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_25_10 : pluckerChunk 183 56 56 25 239 20 28 cML_w14LaterGeometryArithmetic7045_25 rIL_w14LaterGeometryArithmetic7045_25 832 26 9 9214215 550668584 = (9214215, 550668584) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_25_11 : pluckerChunk 183 56 56 25 239 20 28 cML_w14LaterGeometryArithmetic7045_25 rIL_w14LaterGeometryArithmetic7045_25 832 9 0 9214215 550668584 = (9214215, 550668584) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_25 : pluckerUGFast 183 56 56 25 239 20 = (9214215, 550668584) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_25 root_w14LaterGeometryArithmetic7045_25 cm_w14LaterGeometryArithmetic7045_25 rl_w14LaterGeometryArithmetic7045_25
  rw [show 56 + 239 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_25_0]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_25_1]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_25_2]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_25_3]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_25_4]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_25_5]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_25_6]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_25_7]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_25_8]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_25_9]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_25_10]
  exact w14LaterGeometryArithmetic7045_25_11

private theorem w14LaterGeometryArithmetic7045_26_0 : triRankChunk 131 54 54 21 70 110 0 = 398362 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_26_1 : triRankChunk 131 54 54 21 70 40 398362 = 3326886 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_26_2 : triRankChunk 131 54 54 21 40 0 3326886 = 4380029 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_26 : triRankFastB 131 179 54 54 21 = 4380029 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 70 + 110 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_26_0]
  rw [show 110 = 70 + 40 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_26_1]
  exact w14LaterGeometryArithmetic7045_26_2

private def cML_w14LaterGeometryArithmetic7045_27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 538, 558, 577, 595, 612, 628, 643, 657, 670, 682, 693, 703, 712, 720, 727, 733, 738, 742, 745, 747]
private def rIL_w14LaterGeometryArithmetic7045_27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723]
private theorem cMF_w14LaterGeometryArithmetic7045_27 : cFastB 54 54 21 233 54 54 = 748 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_27 : Nat.sqrt 748 = 27 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_27 : buildCMid 54 54 21 233 (nmin (179 + 1) 54) 0 = cML_w14LaterGeometryArithmetic7045_27 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_27 : buildRInf 22 748 200 1 = rIL_w14LaterGeometryArithmetic7045_27 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_27_0 : pluckerChunk 179 54 54 21 233 22 27 cML_w14LaterGeometryArithmetic7045_27 rIL_w14LaterGeometryArithmetic7045_27 748 26 261 0 0 = (252210, 6263130) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_27_1 : pluckerChunk 179 54 54 21 233 22 27 cML_w14LaterGeometryArithmetic7045_27 rIL_w14LaterGeometryArithmetic7045_27 748 26 235 252210 6263130 = (1698680, 46060139) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_27_2 : pluckerChunk 179 54 54 21 233 22 27 cML_w14LaterGeometryArithmetic7045_27 rIL_w14LaterGeometryArithmetic7045_27 748 26 209 1698680 46060139 = (3891765, 133273531) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_27_3 : pluckerChunk 179 54 54 21 233 22 27 cML_w14LaterGeometryArithmetic7045_27 rIL_w14LaterGeometryArithmetic7045_27 748 26 183 3891765 133273531 = (5588499, 244501453) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_27_4 : pluckerChunk 179 54 54 21 233 22 27 cML_w14LaterGeometryArithmetic7045_27 rIL_w14LaterGeometryArithmetic7045_27 748 26 157 5588499 244501453 = (6779585, 353448551) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_27_5 : pluckerChunk 179 54 54 21 233 22 27 cML_w14LaterGeometryArithmetic7045_27 rIL_w14LaterGeometryArithmetic7045_27 748 26 131 6779585 353448551 = (7465023, 433821073) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_27_6 : pluckerChunk 179 54 54 21 233 22 27 cML_w14LaterGeometryArithmetic7045_27 rIL_w14LaterGeometryArithmetic7045_27 748 26 105 7465023 433821073 = (7669226, 462863567) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_27_7 : pluckerChunk 179 54 54 21 233 22 27 cML_w14LaterGeometryArithmetic7045_27 rIL_w14LaterGeometryArithmetic7045_27 748 26 79 7669226 462863567 = (7672030, 463333341) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_27_8 : pluckerChunk 179 54 54 21 233 22 27 cML_w14LaterGeometryArithmetic7045_27 rIL_w14LaterGeometryArithmetic7045_27 748 26 53 7672030 463333341 = (7672030, 463333341) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_27_9 : pluckerChunk 179 54 54 21 233 22 27 cML_w14LaterGeometryArithmetic7045_27 rIL_w14LaterGeometryArithmetic7045_27 748 26 27 7672030 463333341 = (7672030, 463333341) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_27_10 : pluckerChunk 179 54 54 21 233 22 27 cML_w14LaterGeometryArithmetic7045_27 rIL_w14LaterGeometryArithmetic7045_27 748 26 1 7672030 463333341 = (7672030, 463333341) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_27_11 : pluckerChunk 179 54 54 21 233 22 27 cML_w14LaterGeometryArithmetic7045_27 rIL_w14LaterGeometryArithmetic7045_27 748 1 0 7672030 463333341 = (7672030, 463333341) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_27 : pluckerUGFast 179 54 54 21 233 22 = (7672030, 463333341) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_27 root_w14LaterGeometryArithmetic7045_27 cm_w14LaterGeometryArithmetic7045_27 rl_w14LaterGeometryArithmetic7045_27
  rw [show 54 + 233 = 26 + 261 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_27_0]
  rw [show 261 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_27_1]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_27_2]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_27_3]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_27_4]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_27_5]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_27_6]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_27_7]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_27_8]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_27_9]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_27_10]
  exact w14LaterGeometryArithmetic7045_27_11

private def cML_w14LaterGeometryArithmetic7045_28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 538, 558, 577, 595, 612, 628, 643, 657, 670, 682, 693, 703, 712, 720, 727, 733, 738, 742, 745, 747]
private def rIL_w14LaterGeometryArithmetic7045_28 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713]
private theorem cMF_w14LaterGeometryArithmetic7045_28 : cFastB 54 54 21 233 54 54 = 748 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_28 : Nat.sqrt 748 = 27 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_28 : buildCMid 54 54 21 233 (nmin (179 + 1) 54) 0 = cML_w14LaterGeometryArithmetic7045_28 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_28 : buildRInf 21 748 200 1 = rIL_w14LaterGeometryArithmetic7045_28 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_28_0 : pluckerChunk 179 54 54 21 233 21 27 cML_w14LaterGeometryArithmetic7045_28 rIL_w14LaterGeometryArithmetic7045_28 748 26 261 0 0 = (253939, 6052094) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_28_1 : pluckerChunk 179 54 54 21 233 21 27 cML_w14LaterGeometryArithmetic7045_28 rIL_w14LaterGeometryArithmetic7045_28 748 26 235 253939 6052094 = (1711363, 44691630) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_28_2 : pluckerChunk 179 54 54 21 233 21 27 cML_w14LaterGeometryArithmetic7045_28 rIL_w14LaterGeometryArithmetic7045_28 748 26 209 1711363 44691630 = (3924931, 130381012) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_28_3 : pluckerChunk 179 54 54 21 233 21 27 cML_w14LaterGeometryArithmetic7045_28 rIL_w14LaterGeometryArithmetic7045_28 748 26 183 3924931 130381012 = (5642543, 241127232) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_28_4 : pluckerChunk 179 54 54 21 233 21 27 cML_w14LaterGeometryArithmetic7045_28 rIL_w14LaterGeometryArithmetic7045_28 748 26 157 5642543 241127232 = (6854507, 350678284) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_28_5 : pluckerChunk 179 54 54 21 233 21 27 cML_w14LaterGeometryArithmetic7045_28 rIL_w14LaterGeometryArithmetic7045_28 748 26 131 6854507 350678284 = (7560823, 432740451) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_28_6 : pluckerChunk 179 54 54 21 233 21 27 cML_w14LaterGeometryArithmetic7045_28 rIL_w14LaterGeometryArithmetic7045_28 748 26 105 7560823 432740451 = (7782226, 464005033) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_28_7 : pluckerChunk 179 54 54 21 233 21 27 cML_w14LaterGeometryArithmetic7045_28 rIL_w14LaterGeometryArithmetic7045_28 748 26 79 7782226 464005033 = (7786548, 464722895) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_28_8 : pluckerChunk 179 54 54 21 233 21 27 cML_w14LaterGeometryArithmetic7045_28 rIL_w14LaterGeometryArithmetic7045_28 748 26 53 7786548 464722895 = (7786548, 464722895) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_28_9 : pluckerChunk 179 54 54 21 233 21 27 cML_w14LaterGeometryArithmetic7045_28 rIL_w14LaterGeometryArithmetic7045_28 748 26 27 7786548 464722895 = (7786548, 464722895) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_28_10 : pluckerChunk 179 54 54 21 233 21 27 cML_w14LaterGeometryArithmetic7045_28 rIL_w14LaterGeometryArithmetic7045_28 748 26 1 7786548 464722895 = (7786548, 464722895) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_28_11 : pluckerChunk 179 54 54 21 233 21 27 cML_w14LaterGeometryArithmetic7045_28 rIL_w14LaterGeometryArithmetic7045_28 748 1 0 7786548 464722895 = (7786548, 464722895) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_28 : pluckerUGFast 179 54 54 21 233 21 = (7786548, 464722895) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_28 root_w14LaterGeometryArithmetic7045_28 cm_w14LaterGeometryArithmetic7045_28 rl_w14LaterGeometryArithmetic7045_28
  rw [show 54 + 233 = 26 + 261 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_28_0]
  rw [show 261 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_28_1]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_28_2]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_28_3]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_28_4]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_28_5]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_28_6]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_28_7]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_28_8]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_28_9]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_28_10]
  exact w14LaterGeometryArithmetic7045_28_11

private theorem w14LaterGeometryArithmetic7045_29_0 : triRankChunk 120 50 50 20 70 95 0 = 388228 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_29_1 : triRankChunk 120 50 50 20 70 25 388228 = 2893551 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_29_2 : triRankChunk 120 50 50 20 25 0 2893551 = 3189966 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_29 : triRankFastB 120 164 50 50 20 = 3189966 := by
  apply triRankFastB_of_chunk
  rw [show 164 + 1 = 70 + 95 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_29_0]
  rw [show 95 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_29_1]
  exact w14LaterGeometryArithmetic7045_29_2

private def cML_w14LaterGeometryArithmetic7045_30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 461, 480, 498, 515, 531, 546, 560, 573, 585, 596, 606, 615, 623, 630, 636, 641, 645, 648, 650]
private def rIL_w14LaterGeometryArithmetic7045_30 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632]
private theorem cMF_w14LaterGeometryArithmetic7045_30 : cFastB 50 50 20 214 50 50 = 651 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_30 : Nat.sqrt 651 = 25 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_30 : buildCMid 50 50 20 214 (nmin (164 + 1) 50) 0 = cML_w14LaterGeometryArithmetic7045_30 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_30 : buildRInf 15 651 200 1 = rIL_w14LaterGeometryArithmetic7045_30 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_30_0 : pluckerChunk 164 50 50 20 214 15 25 cML_w14LaterGeometryArithmetic7045_30 rIL_w14LaterGeometryArithmetic7045_30 651 26 238 0 0 = (238378, 4251260) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_30_1 : pluckerChunk 164 50 50 20 214 15 25 cML_w14LaterGeometryArithmetic7045_30 rIL_w14LaterGeometryArithmetic7045_30 651 26 212 238378 4251260 = (1587396, 32057141) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_30_2 : pluckerChunk 164 50 50 20 214 15 25 cML_w14LaterGeometryArithmetic7045_30 rIL_w14LaterGeometryArithmetic7045_30 651 26 186 1587396 32057141 = (3355533, 94454570) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_30_3 : pluckerChunk 164 50 50 20 214 15 25 cML_w14LaterGeometryArithmetic7045_30 rIL_w14LaterGeometryArithmetic7045_30 651 26 160 3355533 94454570 = (4685368, 175663893) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_30_4 : pluckerChunk 164 50 50 20 214 15 25 cML_w14LaterGeometryArithmetic7045_30 rIL_w14LaterGeometryArithmetic7045_30 651 26 134 4685368 175663893 = (5575127, 252972020) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_30_5 : pluckerChunk 164 50 50 20 214 15 25 cML_w14LaterGeometryArithmetic7045_30 rIL_w14LaterGeometryArithmetic7045_30 651 26 108 5575127 252972020 = (6024960, 303511380) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_30_6 : pluckerChunk 164 50 50 20 214 15 25 cML_w14LaterGeometryArithmetic7045_30 rIL_w14LaterGeometryArithmetic7045_30 651 26 82 6024960 303511380 = (6104661, 314346905) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_30_7 : pluckerChunk 164 50 50 20 214 15 25 cML_w14LaterGeometryArithmetic7045_30 rIL_w14LaterGeometryArithmetic7045_30 651 26 56 6104661 314346905 = (6104661, 314346905) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_30_8 : pluckerChunk 164 50 50 20 214 15 25 cML_w14LaterGeometryArithmetic7045_30 rIL_w14LaterGeometryArithmetic7045_30 651 26 30 6104661 314346905 = (6104661, 314346905) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_30_9 : pluckerChunk 164 50 50 20 214 15 25 cML_w14LaterGeometryArithmetic7045_30 rIL_w14LaterGeometryArithmetic7045_30 651 26 4 6104661 314346905 = (6104661, 314346905) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_30_10 : pluckerChunk 164 50 50 20 214 15 25 cML_w14LaterGeometryArithmetic7045_30 rIL_w14LaterGeometryArithmetic7045_30 651 4 0 6104661 314346905 = (6104661, 314346905) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_30 : pluckerUGFast 164 50 50 20 214 15 = (6104661, 314346905) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_30 root_w14LaterGeometryArithmetic7045_30 cm_w14LaterGeometryArithmetic7045_30 rl_w14LaterGeometryArithmetic7045_30
  rw [show 50 + 214 = 26 + 238 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_30_0]
  rw [show 238 = 26 + 212 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_30_1]
  rw [show 212 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_30_2]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_30_3]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_30_4]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_30_5]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_30_6]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_30_7]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_30_8]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_30_9]
  exact w14LaterGeometryArithmetic7045_30_10

private def cML_w14LaterGeometryArithmetic7045_31 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 461, 480, 498, 515, 531, 546, 560, 573, 585, 596, 606, 615, 623, 630, 636, 641, 645, 648, 650]
private def rIL_w14LaterGeometryArithmetic7045_31 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630]
private theorem cMF_w14LaterGeometryArithmetic7045_31 : cFastB 50 50 20 214 50 50 = 651 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_31 : Nat.sqrt 651 = 25 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_31 : buildCMid 50 50 20 214 (nmin (164 + 1) 50) 0 = cML_w14LaterGeometryArithmetic7045_31 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_31 : buildRInf 20 651 200 1 = rIL_w14LaterGeometryArithmetic7045_31 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_31_0 : pluckerChunk 164 50 50 20 214 20 25 cML_w14LaterGeometryArithmetic7045_31 rIL_w14LaterGeometryArithmetic7045_31 651 26 238 0 0 = (229733, 5245925) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_31_1 : pluckerChunk 164 50 50 20 214 20 25 cML_w14LaterGeometryArithmetic7045_31 rIL_w14LaterGeometryArithmetic7045_31 651 26 212 229733 5245925 = (1524296, 38417121) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_31_2 : pluckerChunk 164 50 50 20 214 20 25 cML_w14LaterGeometryArithmetic7045_31 rIL_w14LaterGeometryArithmetic7045_31 651 26 186 1524296 38417121 = (3197399, 106866565) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_31_3 : pluckerChunk 164 50 50 20 214 20 25 cML_w14LaterGeometryArithmetic7045_31 rIL_w14LaterGeometryArithmetic7045_31 651 26 160 3197399 106866565 = (4430540, 189260604) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_31_4 : pluckerChunk 164 50 50 20 214 20 25 cML_w14LaterGeometryArithmetic7045_31 rIL_w14LaterGeometryArithmetic7045_31 651 26 134 4430540 189260604 = (5223605, 262725359) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_31_5 : pluckerChunk 164 50 50 20 214 20 25 cML_w14LaterGeometryArithmetic7045_31 rIL_w14LaterGeometryArithmetic7045_31 651 26 108 5223605 262725359 = (5577890, 304531190) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_31_6 : pluckerChunk 164 50 50 20 214 20 25 cML_w14LaterGeometryArithmetic7045_31 rIL_w14LaterGeometryArithmetic7045_31 651 26 82 5577890 304531190 = (5613470, 309560386) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_31_7 : pluckerChunk 164 50 50 20 214 20 25 cML_w14LaterGeometryArithmetic7045_31 rIL_w14LaterGeometryArithmetic7045_31 651 26 56 5613470 309560386 = (5613470, 309560386) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_31_8 : pluckerChunk 164 50 50 20 214 20 25 cML_w14LaterGeometryArithmetic7045_31 rIL_w14LaterGeometryArithmetic7045_31 651 26 30 5613470 309560386 = (5613470, 309560386) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_31_9 : pluckerChunk 164 50 50 20 214 20 25 cML_w14LaterGeometryArithmetic7045_31 rIL_w14LaterGeometryArithmetic7045_31 651 26 4 5613470 309560386 = (5613470, 309560386) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_31_10 : pluckerChunk 164 50 50 20 214 20 25 cML_w14LaterGeometryArithmetic7045_31 rIL_w14LaterGeometryArithmetic7045_31 651 4 0 5613470 309560386 = (5613470, 309560386) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_31 : pluckerUGFast 164 50 50 20 214 20 = (5613470, 309560386) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_31 root_w14LaterGeometryArithmetic7045_31 cm_w14LaterGeometryArithmetic7045_31 rl_w14LaterGeometryArithmetic7045_31
  rw [show 50 + 214 = 26 + 238 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_31_0]
  rw [show 238 = 26 + 212 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_31_1]
  rw [show 212 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_31_2]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_31_3]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_31_4]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_31_5]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_31_6]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_31_7]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_31_8]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_31_9]
  exact w14LaterGeometryArithmetic7045_31_10

end Koala7000.MiddleBanks

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w14LaterGeometryArithmetic7045_32_0 : triRankChunk 112 47 47 19 70 84 0 = 378066 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_32_1 : triRankChunk 112 47 47 19 70 14 378066 = 2414701 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_32_2 : triRankChunk 112 47 47 19 14 0 2414701 = 2471961 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_32 : triRankFastB 112 153 47 47 19 = 2471961 := by
  apply triRankFastB_of_chunk
  rw [show 153 + 1 = 70 + 84 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_32_0]
  rw [show 84 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_32_1]
  exact w14LaterGeometryArithmetic7045_32_2

private def cML_w14LaterGeometryArithmetic7045_33 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 409, 427, 444, 460, 475, 489, 502, 514, 525, 535, 544, 552, 559, 565, 570, 574, 577, 579]
private def rIL_w14LaterGeometryArithmetic7045_33 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555]
private theorem cMF_w14LaterGeometryArithmetic7045_33 : cFastB 47 47 19 200 47 47 = 580 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_33 : Nat.sqrt 580 = 24 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_33 : buildCMid 47 47 19 200 (nmin (153 + 1) 47) 0 = cML_w14LaterGeometryArithmetic7045_33 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_33 : buildRInf 14 580 200 1 = rIL_w14LaterGeometryArithmetic7045_33 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_33_0 : pluckerChunk 153 47 47 19 200 14 24 cML_w14LaterGeometryArithmetic7045_33 rIL_w14LaterGeometryArithmetic7045_33 580 26 221 0 0 = (221088, 3722172) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_33_1 : pluckerChunk 153 47 47 19 200 14 24 cML_w14LaterGeometryArithmetic7045_33 rIL_w14LaterGeometryArithmetic7045_33 580 26 195 221088 3722172 = (1431519, 27908757) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_33_2 : pluckerChunk 153 47 47 19 200 14 24 cML_w14LaterGeometryArithmetic7045_33 rIL_w14LaterGeometryArithmetic7045_33 580 26 169 1431519 27908757 = (2839974, 79695335) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_33_3 : pluckerChunk 153 47 47 19 200 14 24 cML_w14LaterGeometryArithmetic7045_33 rIL_w14LaterGeometryArithmetic7045_33 580 26 143 2839974 79695335 = (3856964, 143340085) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_33_4 : pluckerChunk 153 47 47 19 200 14 24 cML_w14LaterGeometryArithmetic7045_33 rIL_w14LaterGeometryArithmetic7045_33 580 26 117 3856964 143340085 = (4481874, 198507795) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_33_5 : pluckerChunk 153 47 47 19 200 14 24 cML_w14LaterGeometryArithmetic7045_33 rIL_w14LaterGeometryArithmetic7045_33 580 26 91 4481874 198507795 = (4719923, 225433763) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_33_6 : pluckerChunk 153 47 47 19 200 14 24 cML_w14LaterGeometryArithmetic7045_33 rIL_w14LaterGeometryArithmetic7045_33 580 26 65 4719923 225433763 = (4732334, 227121769) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_33_7 : pluckerChunk 153 47 47 19 200 14 24 cML_w14LaterGeometryArithmetic7045_33 rIL_w14LaterGeometryArithmetic7045_33 580 26 39 4732334 227121769 = (4732334, 227121769) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_33_8 : pluckerChunk 153 47 47 19 200 14 24 cML_w14LaterGeometryArithmetic7045_33 rIL_w14LaterGeometryArithmetic7045_33 580 26 13 4732334 227121769 = (4732334, 227121769) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_33_9 : pluckerChunk 153 47 47 19 200 14 24 cML_w14LaterGeometryArithmetic7045_33 rIL_w14LaterGeometryArithmetic7045_33 580 13 0 4732334 227121769 = (4732334, 227121769) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_33 : pluckerUGFast 153 47 47 19 200 14 = (4732334, 227121769) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_33 root_w14LaterGeometryArithmetic7045_33 cm_w14LaterGeometryArithmetic7045_33 rl_w14LaterGeometryArithmetic7045_33
  rw [show 47 + 200 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_33_0]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_33_1]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_33_2]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_33_3]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_33_4]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_33_5]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_33_6]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_33_7]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_33_8]
  exact w14LaterGeometryArithmetic7045_33_9

private def cML_w14LaterGeometryArithmetic7045_34 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 409, 427, 444, 460, 475, 489, 502, 514, 525, 535, 544, 552, 559, 565, 570, 574, 577, 579]
private def rIL_w14LaterGeometryArithmetic7045_34 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552]
private theorem cMF_w14LaterGeometryArithmetic7045_34 : cFastB 47 47 19 200 47 47 = 580 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_34 : Nat.sqrt 580 = 24 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_34 : buildCMid 47 47 19 200 (nmin (153 + 1) 47) 0 = cML_w14LaterGeometryArithmetic7045_34 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_34 : buildRInf 19 580 200 1 = rIL_w14LaterGeometryArithmetic7045_34 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_34_0 : pluckerChunk 153 47 47 19 200 19 24 cML_w14LaterGeometryArithmetic7045_34 rIL_w14LaterGeometryArithmetic7045_34 580 26 221 0 0 = (212443, 4639032) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_34_1 : pluckerChunk 153 47 47 19 200 19 24 cML_w14LaterGeometryArithmetic7045_34 rIL_w14LaterGeometryArithmetic7045_34 580 26 195 212443 4639032 = (1369221, 33600695) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_34_2 : pluckerChunk 153 47 47 19 200 19 24 cML_w14LaterGeometryArithmetic7045_34 rIL_w14LaterGeometryArithmetic7045_34 580 26 169 1369221 33600695 = (2692116, 89769738) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_34_3 : pluckerChunk 153 47 47 19 200 19 24 cML_w14LaterGeometryArithmetic7045_34 rIL_w14LaterGeometryArithmetic7045_34 580 26 143 2692116 89769738 = (3622942, 153368520) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_34_4 : pluckerChunk 153 47 47 19 200 19 24 cML_w14LaterGeometryArithmetic7045_34 rIL_w14LaterGeometryArithmetic7045_34 580 26 117 3622942 153368520 = (4161688, 204009734) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_34_5 : pluckerChunk 153 47 47 19 200 19 24 cML_w14LaterGeometryArithmetic7045_34 rIL_w14LaterGeometryArithmetic7045_34 580 26 91 4161688 204009734 = (4322994, 223116817) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_34_6 : pluckerChunk 153 47 47 19 200 19 24 cML_w14LaterGeometryArithmetic7045_34 rIL_w14LaterGeometryArithmetic7045_34 580 26 65 4322994 223116817 = (4324726, 223364588) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_34_7 : pluckerChunk 153 47 47 19 200 19 24 cML_w14LaterGeometryArithmetic7045_34 rIL_w14LaterGeometryArithmetic7045_34 580 26 39 4324726 223364588 = (4324726, 223364588) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_34_8 : pluckerChunk 153 47 47 19 200 19 24 cML_w14LaterGeometryArithmetic7045_34 rIL_w14LaterGeometryArithmetic7045_34 580 26 13 4324726 223364588 = (4324726, 223364588) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_34_9 : pluckerChunk 153 47 47 19 200 19 24 cML_w14LaterGeometryArithmetic7045_34 rIL_w14LaterGeometryArithmetic7045_34 580 13 0 4324726 223364588 = (4324726, 223364588) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_34 : pluckerUGFast 153 47 47 19 200 19 = (4324726, 223364588) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_34 root_w14LaterGeometryArithmetic7045_34 cm_w14LaterGeometryArithmetic7045_34 rl_w14LaterGeometryArithmetic7045_34
  rw [show 47 + 200 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_34_0]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_34_1]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_34_2]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_34_3]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_34_4]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_34_5]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_34_6]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_34_7]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_34_8]
  exact w14LaterGeometryArithmetic7045_34_9

private theorem w14LaterGeometryArithmetic7045_35_0 : triRankChunk 109 45 45 18 70 80 0 = 352560 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_35_1 : triRankChunk 109 45 45 18 70 10 352560 = 2138544 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_35_2 : triRankChunk 109 45 45 18 10 0 2138544 = 2161039 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_35 : triRankFastB 109 149 45 45 18 = 2161039 := by
  apply triRankFastB_of_chunk
  rw [show 149 + 1 = 70 + 80 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_35_0]
  rw [show 80 = 70 + 10 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_35_1]
  exact w14LaterGeometryArithmetic7045_35_2

private def cML_w14LaterGeometryArithmetic7045_36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 379, 396, 412, 427, 441, 454, 466, 477, 487, 496, 504, 511, 517, 522, 526, 529, 531]
private def rIL_w14LaterGeometryArithmetic7045_36 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531]
private theorem cMF_w14LaterGeometryArithmetic7045_36 : cFastB 45 45 18 194 45 45 = 532 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_36 : Nat.sqrt 532 = 23 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_36 : buildCMid 45 45 18 194 (nmin (149 + 1) 45) 0 = cML_w14LaterGeometryArithmetic7045_36 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_36 : buildRInf 11 532 200 1 = rIL_w14LaterGeometryArithmetic7045_36 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_36_0 : pluckerChunk 149 45 45 18 194 11 23 cML_w14LaterGeometryArithmetic7045_36 rIL_w14LaterGeometryArithmetic7045_36 532 26 213 0 0 = (219359, 3035024) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_36_1 : pluckerChunk 149 45 45 18 194 11 23 cML_w14LaterGeometryArithmetic7045_36 rIL_w14LaterGeometryArithmetic7045_36 532 26 187 219359 3035024 = (1384797, 23231283) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_36_2 : pluckerChunk 149 45 45 18 194 11 23 cML_w14LaterGeometryArithmetic7045_36 rIL_w14LaterGeometryArithmetic7045_36 532 26 161 1384797 23231283 = (2660713, 67719150) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_36_3 : pluckerChunk 149 45 45 18 194 11 23 cML_w14LaterGeometryArithmetic7045_36 rIL_w14LaterGeometryArithmetic7045_36 532 26 135 2660713 67719150 = (3577889, 123320514) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_36_4 : pluckerChunk 149 45 45 18 194 11 23 cML_w14LaterGeometryArithmetic7045_36 rIL_w14LaterGeometryArithmetic7045_36 532 26 109 3577889 123320514 = (4135433, 171411518) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_36_5 : pluckerChunk 149 45 45 18 194 11 23 cML_w14LaterGeometryArithmetic7045_36 rIL_w14LaterGeometryArithmetic7045_36 532 26 83 4135433 171411518 = (4339836, 194064888) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_36_6 : pluckerChunk 149 45 45 18 194 11 23 cML_w14LaterGeometryArithmetic7045_36 rIL_w14LaterGeometryArithmetic7045_36 532 26 57 4339836 194064888 = (4349174, 195309869) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_36_7 : pluckerChunk 149 45 45 18 194 11 23 cML_w14LaterGeometryArithmetic7045_36 rIL_w14LaterGeometryArithmetic7045_36 532 26 31 4349174 195309869 = (4349174, 195309869) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_36_8 : pluckerChunk 149 45 45 18 194 11 23 cML_w14LaterGeometryArithmetic7045_36 rIL_w14LaterGeometryArithmetic7045_36 532 26 5 4349174 195309869 = (4349174, 195309869) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_36_9 : pluckerChunk 149 45 45 18 194 11 23 cML_w14LaterGeometryArithmetic7045_36 rIL_w14LaterGeometryArithmetic7045_36 532 5 0 4349174 195309869 = (4349174, 195309869) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_36 : pluckerUGFast 149 45 45 18 194 11 = (4349174, 195309869) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_36 root_w14LaterGeometryArithmetic7045_36 cm_w14LaterGeometryArithmetic7045_36 rl_w14LaterGeometryArithmetic7045_36
  rw [show 45 + 194 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_36_0]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_36_1]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_36_2]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_36_3]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_36_4]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_36_5]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_36_6]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_36_7]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_36_8]
  exact w14LaterGeometryArithmetic7045_36_9

private def cML_w14LaterGeometryArithmetic7045_37 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 379, 396, 412, 427, 441, 454, 466, 477, 487, 496, 504, 511, 517, 522, 526, 529, 531]
private def rIL_w14LaterGeometryArithmetic7045_37 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511]
private theorem cMF_w14LaterGeometryArithmetic7045_37 : cFastB 45 45 18 194 45 45 = 532 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_37 : Nat.sqrt 532 = 23 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_37 : buildCMid 45 45 18 194 (nmin (149 + 1) 45) 0 = cML_w14LaterGeometryArithmetic7045_37 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_37 : buildRInf 18 532 200 1 = rIL_w14LaterGeometryArithmetic7045_37 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_37_0 : pluckerChunk 149 45 45 18 194 18 23 cML_w14LaterGeometryArithmetic7045_37 rIL_w14LaterGeometryArithmetic7045_37 532 26 213 0 0 = (207256, 4318628) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_37_1 : pluckerChunk 149 45 45 18 194 18 23 cML_w14LaterGeometryArithmetic7045_37 rIL_w14LaterGeometryArithmetic7045_37 532 26 187 207256 4318628 = (1298832, 31047040) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_37_2 : pluckerChunk 149 45 45 18 194 18 23 cML_w14LaterGeometryArithmetic7045_37 rIL_w14LaterGeometryArithmetic7045_37 532 26 161 1298832 31047040 = (2460017, 81204676) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_37_3 : pluckerChunk 149 45 45 18 194 18 23 cML_w14LaterGeometryArithmetic7045_37 rIL_w14LaterGeometryArithmetic7045_37 532 26 135 2460017 81204676 = (3261571, 136540398) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_37_4 : pluckerChunk 149 45 45 18 194 18 23 cML_w14LaterGeometryArithmetic7045_37 rIL_w14LaterGeometryArithmetic7045_37 532 26 109 3261571 136540398 = (3703493, 178353395) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_37_5 : pluckerChunk 149 45 45 18 194 18 23 cML_w14LaterGeometryArithmetic7045_37 rIL_w14LaterGeometryArithmetic7045_37 532 26 83 3703493 178353395 = (3810127, 190983224) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_37_6 : pluckerChunk 149 45 45 18 194 18 23 cML_w14LaterGeometryArithmetic7045_37 rIL_w14LaterGeometryArithmetic7045_37 532 26 57 3810127 190983224 = (3810222, 190996991) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_37_7 : pluckerChunk 149 45 45 18 194 18 23 cML_w14LaterGeometryArithmetic7045_37 rIL_w14LaterGeometryArithmetic7045_37 532 26 31 3810222 190996991 = (3810222, 190996991) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_37_8 : pluckerChunk 149 45 45 18 194 18 23 cML_w14LaterGeometryArithmetic7045_37 rIL_w14LaterGeometryArithmetic7045_37 532 26 5 3810222 190996991 = (3810222, 190996991) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_37_9 : pluckerChunk 149 45 45 18 194 18 23 cML_w14LaterGeometryArithmetic7045_37 rIL_w14LaterGeometryArithmetic7045_37 532 5 0 3810222 190996991 = (3810222, 190996991) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_37 : pluckerUGFast 149 45 45 18 194 18 = (3810222, 190996991) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_37 root_w14LaterGeometryArithmetic7045_37 cm_w14LaterGeometryArithmetic7045_37 rl_w14LaterGeometryArithmetic7045_37
  rw [show 45 + 194 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_37_0]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_37_1]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_37_2]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_37_3]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_37_4]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_37_5]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_37_6]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_37_7]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_37_8]
  exact w14LaterGeometryArithmetic7045_37_9

private theorem w14LaterGeometryArithmetic7045_38_0 : triRankChunk 99 41 41 16 70 66 0 = 333057 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_38_1 : triRankChunk 99 41 41 16 66 0 333057 = 1482141 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_38 : triRankFastB 99 135 41 41 16 = 1482141 := by
  apply triRankFastB_of_chunk
  rw [show 135 + 1 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_38_0]
  exact w14LaterGeometryArithmetic7045_38_1

private def cML_w14LaterGeometryArithmetic7045_39 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 322, 337, 351, 364, 376, 387, 397, 406, 414, 421, 427, 432, 436, 439, 441]
private def rIL_w14LaterGeometryArithmetic7045_39 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427]
private theorem cMF_w14LaterGeometryArithmetic7045_39 : cFastB 41 41 16 176 41 41 = 442 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_39 : Nat.sqrt 442 = 21 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_39 : buildCMid 41 41 16 176 (nmin (135 + 1) 41) 0 = cML_w14LaterGeometryArithmetic7045_39 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_39 : buildRInf 11 442 200 1 = rIL_w14LaterGeometryArithmetic7045_39 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_39_0 : pluckerChunk 135 41 41 16 176 11 21 cML_w14LaterGeometryArithmetic7045_39 rIL_w14LaterGeometryArithmetic7045_39 442 26 191 0 0 = (195153, 2700648) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_39_1 : pluckerChunk 135 41 41 16 176 11 21 cML_w14LaterGeometryArithmetic7045_39 rIL_w14LaterGeometryArithmetic7045_39 442 26 165 195153 2700648 = (1130577, 19975349) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_39_2 : pluckerChunk 135 41 41 16 176 11 21 cML_w14LaterGeometryArithmetic7045_39 rIL_w14LaterGeometryArithmetic7045_39 442 26 139 1130577 19975349 = (2007054, 53916295) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_39_3 : pluckerChunk 135 41 41 16 176 11 21 cML_w14LaterGeometryArithmetic7045_39 rIL_w14LaterGeometryArithmetic7045_39 442 26 113 2007054 53916295 = (2584774, 91154340) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_39_4 : pluckerChunk 135 41 41 16 176 11 21 cML_w14LaterGeometryArithmetic7045_39 rIL_w14LaterGeometryArithmetic7045_39 442 26 87 2584774 91154340 = (2863783, 116162386) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_39_5 : pluckerChunk 135 41 41 16 176 11 21 cML_w14LaterGeometryArithmetic7045_39 rIL_w14LaterGeometryArithmetic7045_39 442 26 61 2863783 116162386 = (2901698, 120410265) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_39_6 : pluckerChunk 135 41 41 16 176 11 21 cML_w14LaterGeometryArithmetic7045_39 rIL_w14LaterGeometryArithmetic7045_39 442 26 35 2901698 120410265 = (2901698, 120410265) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_39_7 : pluckerChunk 135 41 41 16 176 11 21 cML_w14LaterGeometryArithmetic7045_39 rIL_w14LaterGeometryArithmetic7045_39 442 26 9 2901698 120410265 = (2901698, 120410265) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_39_8 : pluckerChunk 135 41 41 16 176 11 21 cML_w14LaterGeometryArithmetic7045_39 rIL_w14LaterGeometryArithmetic7045_39 442 9 0 2901698 120410265 = (2901698, 120410265) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_39 : pluckerUGFast 135 41 41 16 176 11 = (2901698, 120410265) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_39 root_w14LaterGeometryArithmetic7045_39 cm_w14LaterGeometryArithmetic7045_39 rl_w14LaterGeometryArithmetic7045_39
  rw [show 41 + 176 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_39_0]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_39_1]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_39_2]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_39_3]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_39_4]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_39_5]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_39_6]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_39_7]
  exact w14LaterGeometryArithmetic7045_39_8

end Koala7000.MiddleBanks

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w14LaterGeometryArithmetic7045_40 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 322, 337, 351, 364, 376, 387, 397, 406, 414, 421, 427, 432, 436, 439, 441]
private def rIL_w14LaterGeometryArithmetic7045_40 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433]
private theorem cMF_w14LaterGeometryArithmetic7045_40 : cFastB 41 41 16 176 41 41 = 442 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_40 : Nat.sqrt 442 = 21 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_40 : buildCMid 41 41 16 176 (nmin (135 + 1) 41) 0 = cML_w14LaterGeometryArithmetic7045_40 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_40 : buildRInf 16 442 200 1 = rIL_w14LaterGeometryArithmetic7045_40 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_40_0 : pluckerChunk 135 41 41 16 176 16 21 cML_w14LaterGeometryArithmetic7045_40 rIL_w14LaterGeometryArithmetic7045_40 442 26 191 0 0 = (186508, 3513768) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_40_1 : pluckerChunk 135 41 41 16 176 16 21 cML_w14LaterGeometryArithmetic7045_40 rIL_w14LaterGeometryArithmetic7045_40 442 26 165 186508 3513768 = (1072248, 24501948) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_40_2 : pluckerChunk 135 41 41 16 176 16 21 cML_w14LaterGeometryArithmetic7045_40 rIL_w14LaterGeometryArithmetic7045_40 442 26 139 1072248 24501948 = (1881160, 60601297) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_40_3 : pluckerChunk 135 41 41 16 176 16 21 cML_w14LaterGeometryArithmetic7045_40 rIL_w14LaterGeometryArithmetic7045_40 442 26 113 1881160 60601297 = (2391280, 96485002) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_40_4 : pluckerChunk 135 41 41 16 176 16 21 cML_w14LaterGeometryArithmetic7045_40 rIL_w14LaterGeometryArithmetic7045_40 442 26 87 2391280 96485002 = (2603523, 116707304) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_40_5 : pluckerChunk 135 41 41 16 176 16 21 cML_w14LaterGeometryArithmetic7045_40 rIL_w14LaterGeometryArithmetic7045_40 442 26 61 2603523 116707304 = (2616844, 118274984) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_40_6 : pluckerChunk 135 41 41 16 176 16 21 cML_w14LaterGeometryArithmetic7045_40 rIL_w14LaterGeometryArithmetic7045_40 442 26 35 2616844 118274984 = (2616844, 118274984) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_40_7 : pluckerChunk 135 41 41 16 176 16 21 cML_w14LaterGeometryArithmetic7045_40 rIL_w14LaterGeometryArithmetic7045_40 442 26 9 2616844 118274984 = (2616844, 118274984) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_40_8 : pluckerChunk 135 41 41 16 176 16 21 cML_w14LaterGeometryArithmetic7045_40 rIL_w14LaterGeometryArithmetic7045_40 442 9 0 2616844 118274984 = (2616844, 118274984) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_40 : pluckerUGFast 135 41 41 16 176 16 = (2616844, 118274984) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_40 root_w14LaterGeometryArithmetic7045_40 cm_w14LaterGeometryArithmetic7045_40 rl_w14LaterGeometryArithmetic7045_40
  rw [show 41 + 176 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_40_0]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_40_1]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_40_2]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_40_3]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_40_4]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_40_5]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_40_6]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_40_7]
  exact w14LaterGeometryArithmetic7045_40_8

private theorem w14LaterGeometryArithmetic7045_41_0 : triRankChunk 97 40 40 16 70 63 0 = 330879 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_41_1 : triRankChunk 97 40 40 16 63 0 330879 = 1370468 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_41 : triRankFastB 97 132 40 40 16 = 1370468 := by
  apply triRankFastB_of_chunk
  rw [show 132 + 1 = 70 + 63 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_41_0]
  exact w14LaterGeometryArithmetic7045_41_1

private def cML_w14LaterGeometryArithmetic7045_42 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 305, 320, 334, 347, 359, 370, 380, 389, 397, 404, 410, 415, 419, 422, 424]
private def rIL_w14LaterGeometryArithmetic7045_42 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411]
private theorem cMF_w14LaterGeometryArithmetic7045_42 : cFastB 40 40 16 172 40 40 = 425 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_42 : Nat.sqrt 425 = 20 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_42 : buildCMid 40 40 16 172 (nmin (132 + 1) 40) 0 = cML_w14LaterGeometryArithmetic7045_42 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_42 : buildRInf 10 425 200 1 = rIL_w14LaterGeometryArithmetic7045_42 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_42_0 : pluckerChunk 132 40 40 16 172 10 20 cML_w14LaterGeometryArithmetic7045_42 rIL_w14LaterGeometryArithmetic7045_42 425 26 186 0 0 = (191695, 2461185) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_42_1 : pluckerChunk 132 40 40 16 172 10 20 cML_w14LaterGeometryArithmetic7045_42 rIL_w14LaterGeometryArithmetic7045_42 425 26 160 191695 2461185 = (1090423, 18358626) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_42_2 : pluckerChunk 132 40 40 16 172 10 20 cML_w14LaterGeometryArithmetic7045_42 rIL_w14LaterGeometryArithmetic7045_42 425 26 134 1090423 18358626 = (1910103, 49724683) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_42_3 : pluckerChunk 132 40 40 16 172 10 20 cML_w14LaterGeometryArithmetic7045_42 rIL_w14LaterGeometryArithmetic7045_42 425 26 108 1910103 49724683 = (2442518, 83778833) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_42_4 : pluckerChunk 132 40 40 16 172 10 20 cML_w14LaterGeometryArithmetic7045_42 rIL_w14LaterGeometryArithmetic7045_42 425 26 82 2442518 83778833 = (2687889, 105608485) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_42_5 : pluckerChunk 132 40 40 16 172 10 20 cML_w14LaterGeometryArithmetic7045_42 rIL_w14LaterGeometryArithmetic7045_42 425 26 56 2687889 105608485 = (2715223, 108643556) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_42_6 : pluckerChunk 132 40 40 16 172 10 20 cML_w14LaterGeometryArithmetic7045_42 rIL_w14LaterGeometryArithmetic7045_42 425 26 30 2715223 108643556 = (2715223, 108643556) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_42_7 : pluckerChunk 132 40 40 16 172 10 20 cML_w14LaterGeometryArithmetic7045_42 rIL_w14LaterGeometryArithmetic7045_42 425 26 4 2715223 108643556 = (2715223, 108643556) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_42_8 : pluckerChunk 132 40 40 16 172 10 20 cML_w14LaterGeometryArithmetic7045_42 rIL_w14LaterGeometryArithmetic7045_42 425 4 0 2715223 108643556 = (2715223, 108643556) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_42 : pluckerUGFast 132 40 40 16 172 10 = (2715223, 108643556) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_42 root_w14LaterGeometryArithmetic7045_42 cm_w14LaterGeometryArithmetic7045_42 rl_w14LaterGeometryArithmetic7045_42
  rw [show 40 + 172 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_42_0]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_42_1]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_42_2]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_42_3]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_42_4]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_42_5]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_42_6]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_42_7]
  exact w14LaterGeometryArithmetic7045_42_8

private def cML_w14LaterGeometryArithmetic7045_43 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 305, 320, 334, 347, 359, 370, 380, 389, 397, 404, 410, 415, 419, 422, 424]
private def rIL_w14LaterGeometryArithmetic7045_43 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404]
private theorem cMF_w14LaterGeometryArithmetic7045_43 : cFastB 40 40 16 172 40 40 = 425 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_43 : Nat.sqrt 425 = 20 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_43 : buildCMid 40 40 16 172 (nmin (132 + 1) 40) 0 = cML_w14LaterGeometryArithmetic7045_43 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_43 : buildRInf 16 425 200 1 = rIL_w14LaterGeometryArithmetic7045_43 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_43_0 : pluckerChunk 132 40 40 16 172 16 20 cML_w14LaterGeometryArithmetic7045_43 rIL_w14LaterGeometryArithmetic7045_43 425 26 186 0 0 = (181321, 3416181) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_43_1 : pluckerChunk 132 40 40 16 172 16 20 cML_w14LaterGeometryArithmetic7045_43 rIL_w14LaterGeometryArithmetic7045_43 425 26 160 181321 3416181 = (1021061, 23582716) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_43_2 : pluckerChunk 132 40 40 16 172 16 20 cML_w14LaterGeometryArithmetic7045_43 rIL_w14LaterGeometryArithmetic7045_43 425 26 134 1021061 23582716 = (1761892, 57238182) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_43_3 : pluckerChunk 132 40 40 16 172 16 20 cML_w14LaterGeometryArithmetic7045_43 rIL_w14LaterGeometryArithmetic7045_43 425 26 108 1761892 57238182 = (2215423, 89482160) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_43_4 : pluckerChunk 132 40 40 16 172 16 20 cML_w14LaterGeometryArithmetic7045_43 rIL_w14LaterGeometryArithmetic7045_43 425 26 82 2215423 89482160 = (2384055, 105620043) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_43_5 : pluckerChunk 132 40 40 16 172 16 20 cML_w14LaterGeometryArithmetic7045_43 rIL_w14LaterGeometryArithmetic7045_43 425 26 56 2384055 105620043 = (2389699, 106287747) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_43_6 : pluckerChunk 132 40 40 16 172 16 20 cML_w14LaterGeometryArithmetic7045_43 rIL_w14LaterGeometryArithmetic7045_43 425 26 30 2389699 106287747 = (2389699, 106287747) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_43_7 : pluckerChunk 132 40 40 16 172 16 20 cML_w14LaterGeometryArithmetic7045_43 rIL_w14LaterGeometryArithmetic7045_43 425 26 4 2389699 106287747 = (2389699, 106287747) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_43_8 : pluckerChunk 132 40 40 16 172 16 20 cML_w14LaterGeometryArithmetic7045_43 rIL_w14LaterGeometryArithmetic7045_43 425 4 0 2389699 106287747 = (2389699, 106287747) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_43 : pluckerUGFast 132 40 40 16 172 16 = (2389699, 106287747) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_43 root_w14LaterGeometryArithmetic7045_43 cm_w14LaterGeometryArithmetic7045_43 rl_w14LaterGeometryArithmetic7045_43
  rw [show 40 + 172 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_43_0]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_43_1]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_43_2]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_43_3]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_43_4]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_43_5]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_43_6]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_43_7]
  exact w14LaterGeometryArithmetic7045_43_8

private theorem w14LaterGeometryArithmetic7045_44_0 : triRankChunk 95 39 39 16 70 61 0 = 314061 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_44_1 : triRankChunk 95 39 39 16 61 0 314061 = 1264246 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_44 : triRankFastB 95 130 39 39 16 = 1264246 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 70 + 61 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_44_0]
  exact w14LaterGeometryArithmetic7045_44_1

private def cML_w14LaterGeometryArithmetic7045_45 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_w14LaterGeometryArithmetic7045_45 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398]
private theorem cMF_w14LaterGeometryArithmetic7045_45 : cFastB 39 39 16 169 39 39 = 408 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_45 : Nat.sqrt 408 = 20 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_45 : buildCMid 39 39 16 169 (nmin (130 + 1) 39) 0 = cML_w14LaterGeometryArithmetic7045_45 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_45 : buildRInf 8 408 200 1 = rIL_w14LaterGeometryArithmetic7045_45 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_45_0 : pluckerChunk 130 39 39 16 169 8 20 cML_w14LaterGeometryArithmetic7045_45 rIL_w14LaterGeometryArithmetic7045_45 408 26 182 0 0 = (191695, 2077795) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_45_1 : pluckerChunk 130 39 39 16 169 8 20 cML_w14LaterGeometryArithmetic7045_45 rIL_w14LaterGeometryArithmetic7045_45 408 26 156 191695 2077795 = (1072200, 15995348) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_45_2 : pluckerChunk 130 39 39 16 169 8 20 cML_w14LaterGeometryArithmetic7045_45 rIL_w14LaterGeometryArithmetic7045_45 408 26 130 1072200 15995348 = (1863140, 44731424) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_45_3 : pluckerChunk 130 39 39 16 169 8 20 cML_w14LaterGeometryArithmetic7045_45 rIL_w14LaterGeometryArithmetic7045_45 408 26 104 1863140 44731424 = (2378382, 76670838) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_45_4 : pluckerChunk 130 39 39 16 169 8 20 cML_w14LaterGeometryArithmetic7045_45 rIL_w14LaterGeometryArithmetic7045_45 408 26 78 2378382 76670838 = (2618072, 97504061) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_45_5 : pluckerChunk 130 39 39 16 169 8 20 cML_w14LaterGeometryArithmetic7045_45 rIL_w14LaterGeometryArithmetic7045_45 408 26 52 2618072 97504061 = (2646747, 100623527) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_45_6 : pluckerChunk 130 39 39 16 169 8 20 cML_w14LaterGeometryArithmetic7045_45 rIL_w14LaterGeometryArithmetic7045_45 408 26 26 2646747 100623527 = (2646747, 100623527) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_45_7 : pluckerChunk 130 39 39 16 169 8 20 cML_w14LaterGeometryArithmetic7045_45 rIL_w14LaterGeometryArithmetic7045_45 408 26 0 2646747 100623527 = (2646747, 100623527) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_45 : pluckerUGFast 130 39 39 16 169 8 = (2646747, 100623527) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_45 root_w14LaterGeometryArithmetic7045_45 cm_w14LaterGeometryArithmetic7045_45 rl_w14LaterGeometryArithmetic7045_45
  rw [show 39 + 169 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_45_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_45_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_45_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_45_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_45_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_45_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_45_6]
  exact w14LaterGeometryArithmetic7045_45_7

private def cML_w14LaterGeometryArithmetic7045_46 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_w14LaterGeometryArithmetic7045_46 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404]
private theorem cMF_w14LaterGeometryArithmetic7045_46 : cFastB 39 39 16 169 39 39 = 408 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_46 : Nat.sqrt 408 = 20 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_46 : buildCMid 39 39 16 169 (nmin (130 + 1) 39) 0 = cML_w14LaterGeometryArithmetic7045_46 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_46 : buildRInf 16 408 200 1 = rIL_w14LaterGeometryArithmetic7045_46 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_46_0 : pluckerChunk 130 39 39 16 169 16 20 cML_w14LaterGeometryArithmetic7045_46 rIL_w14LaterGeometryArithmetic7045_46 408 26 182 0 0 = (177863, 3351123) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_46_1 : pluckerChunk 130 39 39 16 169 16 20 cML_w14LaterGeometryArithmetic7045_46 rIL_w14LaterGeometryArithmetic7045_46 408 26 156 177863 3351123 = (980238, 22897945) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_46_2 : pluckerChunk 130 39 39 16 169 16 20 cML_w14LaterGeometryArithmetic7045_46 rIL_w14LaterGeometryArithmetic7045_46 408 26 130 980238 22897945 = (1666482, 54632817) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_46_3 : pluckerChunk 130 39 39 16 169 16 20 cML_w14LaterGeometryArithmetic7045_46 rIL_w14LaterGeometryArithmetic7045_46 408 26 104 1666482 54632817 = (2076918, 84128777) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_46_4 : pluckerChunk 130 39 39 16 169 16 20 cML_w14LaterGeometryArithmetic7045_46 rIL_w14LaterGeometryArithmetic7045_46 408 26 78 2076918 84128777 = (2215642, 97467313) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_46_5 : pluckerChunk 130 39 39 16 169 16 20 cML_w14LaterGeometryArithmetic7045_46 rIL_w14LaterGeometryArithmetic7045_46 408 26 52 2215642 97467313 = (2218092, 97759205) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_46_6 : pluckerChunk 130 39 39 16 169 16 20 cML_w14LaterGeometryArithmetic7045_46 rIL_w14LaterGeometryArithmetic7045_46 408 26 26 2218092 97759205 = (2218092, 97759205) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_46_7 : pluckerChunk 130 39 39 16 169 16 20 cML_w14LaterGeometryArithmetic7045_46 rIL_w14LaterGeometryArithmetic7045_46 408 26 0 2218092 97759205 = (2218092, 97759205) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_46 : pluckerUGFast 130 39 39 16 169 16 = (2218092, 97759205) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_46 root_w14LaterGeometryArithmetic7045_46 cm_w14LaterGeometryArithmetic7045_46 rl_w14LaterGeometryArithmetic7045_46
  rw [show 39 + 169 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_46_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_46_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_46_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_46_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_46_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_46_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_46_6]
  exact w14LaterGeometryArithmetic7045_46_7

private theorem w14LaterGeometryArithmetic7045_47_0 : triRankChunk 93 38 38 15 70 58 0 = 305906 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_47_1 : triRankChunk 93 38 38 15 58 0 305906 = 1142870 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_47 : triRankFastB 93 127 38 38 15 = 1142870 := by
  apply triRankFastB_of_chunk
  rw [show 127 + 1 = 70 + 58 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_47_0]
  exact w14LaterGeometryArithmetic7045_47_1

end Koala7000.MiddleBanks

end BundlePiece5

section BundlePiece6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w14LaterGeometryArithmetic7045_48 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_w14LaterGeometryArithmetic7045_48 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378]
private theorem cMF_w14LaterGeometryArithmetic7045_48 : cFastB 38 38 15 165 38 38 = 384 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_48 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_48 : buildCMid 38 38 15 165 (nmin (127 + 1) 38) 0 = cML_w14LaterGeometryArithmetic7045_48 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_48 : buildRInf 11 384 200 1 = rIL_w14LaterGeometryArithmetic7045_48 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_48_0 : pluckerChunk 127 38 38 15 165 11 19 cML_w14LaterGeometryArithmetic7045_48 rIL_w14LaterGeometryArithmetic7045_48 384 26 177 0 0 = (181321, 2509576) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_48_1 : pluckerChunk 127 38 38 15 165 11 19 cML_w14LaterGeometryArithmetic7045_48 rIL_w14LaterGeometryArithmetic7045_48 384 26 151 181321 2509576 = (972196, 17975345) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_48_2 : pluckerChunk 127 38 38 15 165 11 19 cML_w14LaterGeometryArithmetic7045_48 rIL_w14LaterGeometryArithmetic7045_48 384 26 125 972196 17975345 = (1639980, 45695479) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_48_3 : pluckerChunk 127 38 38 15 165 11 19 cML_w14LaterGeometryArithmetic7045_48 rIL_w14LaterGeometryArithmetic7045_48 384 26 99 1639980 45695479 = (2048180, 73096541) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_48_4 : pluckerChunk 127 38 38 15 165 11 19 cML_w14LaterGeometryArithmetic7045_48 rIL_w14LaterGeometryArithmetic7045_48 384 26 73 2048180 73096541 = (2199196, 86920613) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_48_5 : pluckerChunk 127 38 38 15 165 11 19 cML_w14LaterGeometryArithmetic7045_48 rIL_w14LaterGeometryArithmetic7045_48 384 26 47 2199196 86920613 = (2204577, 87531792) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_48_6 : pluckerChunk 127 38 38 15 165 11 19 cML_w14LaterGeometryArithmetic7045_48 rIL_w14LaterGeometryArithmetic7045_48 384 26 21 2204577 87531792 = (2204577, 87531792) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_48_7 : pluckerChunk 127 38 38 15 165 11 19 cML_w14LaterGeometryArithmetic7045_48 rIL_w14LaterGeometryArithmetic7045_48 384 21 0 2204577 87531792 = (2204577, 87531792) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_48 : pluckerUGFast 127 38 38 15 165 11 = (2204577, 87531792) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_48 root_w14LaterGeometryArithmetic7045_48 cm_w14LaterGeometryArithmetic7045_48 rl_w14LaterGeometryArithmetic7045_48
  rw [show 38 + 165 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_48_0]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_48_1]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_48_2]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_48_3]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_48_4]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_48_5]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_48_6]
  exact w14LaterGeometryArithmetic7045_48_7

private def cML_w14LaterGeometryArithmetic7045_49 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_w14LaterGeometryArithmetic7045_49 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369]
private theorem cMF_w14LaterGeometryArithmetic7045_49 : cFastB 38 38 15 165 38 38 = 384 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_49 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_49 : buildCMid 38 38 15 165 (nmin (127 + 1) 38) 0 = cML_w14LaterGeometryArithmetic7045_49 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_49 : buildRInf 15 384 200 1 = rIL_w14LaterGeometryArithmetic7045_49 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_49_0 : pluckerChunk 127 38 38 15 165 15 19 cML_w14LaterGeometryArithmetic7045_49 rIL_w14LaterGeometryArithmetic7045_49 384 26 177 0 0 = (174405, 3111660) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_49_1 : pluckerChunk 127 38 38 15 165 15 19 cML_w14LaterGeometryArithmetic7045_49 rIL_w14LaterGeometryArithmetic7045_49 384 26 151 174405 3111660 = (928047, 21042466) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_49_2 : pluckerChunk 127 38 38 15 165 15 19 cML_w14LaterGeometryArithmetic7045_49 rIL_w14LaterGeometryArithmetic7045_49 384 26 125 928047 21042466 = (1549707, 49724054) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_49_3 : pluckerChunk 127 38 38 15 165 15 19 cML_w14LaterGeometryArithmetic7045_49 rIL_w14LaterGeometryArithmetic7045_49 384 26 99 1549707 49724054 = (1911783, 75688122) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_49_4 : pluckerChunk 127 38 38 15 165 15 19 cML_w14LaterGeometryArithmetic7045_49 rIL_w14LaterGeometryArithmetic7045_49 384 26 73 1911783 75688122 = (2020835, 86115400) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_49_5 : pluckerChunk 127 38 38 15 165 15 19 cML_w14LaterGeometryArithmetic7045_49 rIL_w14LaterGeometryArithmetic7045_49 384 26 47 2020835 86115400 = (2021589, 86205349) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_49_6 : pluckerChunk 127 38 38 15 165 15 19 cML_w14LaterGeometryArithmetic7045_49 rIL_w14LaterGeometryArithmetic7045_49 384 26 21 2021589 86205349 = (2021589, 86205349) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_49_7 : pluckerChunk 127 38 38 15 165 15 19 cML_w14LaterGeometryArithmetic7045_49 rIL_w14LaterGeometryArithmetic7045_49 384 21 0 2021589 86205349 = (2021589, 86205349) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_49 : pluckerUGFast 127 38 38 15 165 15 = (2021589, 86205349) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_49 root_w14LaterGeometryArithmetic7045_49 cm_w14LaterGeometryArithmetic7045_49 rl_w14LaterGeometryArithmetic7045_49
  rw [show 38 + 165 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_49_0]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_49_1]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_49_2]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_49_3]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_49_4]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_49_5]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_49_6]
  exact w14LaterGeometryArithmetic7045_49_7

private theorem w14LaterGeometryArithmetic7045_50_0 : triRankChunk 94 40 40 19 70 59 0 = 357780 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_50_1 : triRankChunk 94 40 40 19 59 0 357780 = 1317771 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_50 : triRankFastB 94 128 40 40 19 = 1317771 := by
  apply triRankFastB_of_chunk
  rw [show 128 + 1 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_50_0]
  exact w14LaterGeometryArithmetic7045_50_1

private def cML_w14LaterGeometryArithmetic7045_51 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 269, 287, 304, 320, 335, 349, 362, 374, 385, 395, 404, 412, 419, 425, 430, 434, 437, 439]
private def rIL_w14LaterGeometryArithmetic7045_51 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421]
private theorem cMF_w14LaterGeometryArithmetic7045_51 : cFastB 40 40 19 168 40 40 = 440 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_51 : Nat.sqrt 440 = 20 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_51 : buildCMid 40 40 19 168 (nmin (128 + 1) 40) 0 = cML_w14LaterGeometryArithmetic7045_51 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_51 : buildRInf 8 440 200 1 = rIL_w14LaterGeometryArithmetic7045_51 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_51_0 : pluckerChunk 128 40 40 19 168 8 20 cML_w14LaterGeometryArithmetic7045_51 rIL_w14LaterGeometryArithmetic7045_51 440 26 182 0 0 = (188237, 2040401) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_51_1 : pluckerChunk 128 40 40 19 168 8 20 cML_w14LaterGeometryArithmetic7045_51 rIL_w14LaterGeometryArithmetic7045_51 440 26 156 188237 2040401 = (1092041, 15882335) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_51_2 : pluckerChunk 128 40 40 19 168 8 20 cML_w14LaterGeometryArithmetic7045_51 rIL_w14LaterGeometryArithmetic7045_51 440 26 130 1092041 15882335 = (1931545, 45249319) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_51_3 : pluckerChunk 128 40 40 19 168 8 20 cML_w14LaterGeometryArithmetic7045_51 rIL_w14LaterGeometryArithmetic7045_51 440 26 104 1931545 45249319 = (2473905, 78111239) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_51_4 : pluckerChunk 128 40 40 19 168 8 20 cML_w14LaterGeometryArithmetic7045_51 rIL_w14LaterGeometryArithmetic7045_51 440 26 78 2473905 78111239 = (2719450, 99081601) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_51_5 : pluckerChunk 128 40 40 19 168 8 20 cML_w14LaterGeometryArithmetic7045_51 rIL_w14LaterGeometryArithmetic7045_51 440 26 52 2719450 99081601 = (2746595, 101990067) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_51_6 : pluckerChunk 128 40 40 19 168 8 20 cML_w14LaterGeometryArithmetic7045_51 rIL_w14LaterGeometryArithmetic7045_51 440 26 26 2746595 101990067 = (2746595, 101990067) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_51_7 : pluckerChunk 128 40 40 19 168 8 20 cML_w14LaterGeometryArithmetic7045_51 rIL_w14LaterGeometryArithmetic7045_51 440 26 0 2746595 101990067 = (2746595, 101990067) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_51 : pluckerUGFast 128 40 40 19 168 8 = (2746595, 101990067) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_51 root_w14LaterGeometryArithmetic7045_51 cm_w14LaterGeometryArithmetic7045_51 rl_w14LaterGeometryArithmetic7045_51
  rw [show 40 + 168 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_51_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_51_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_51_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_51_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_51_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_51_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_51_6]
  exact w14LaterGeometryArithmetic7045_51_7

private def cML_w14LaterGeometryArithmetic7045_52 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 269, 287, 304, 320, 335, 349, 362, 374, 385, 395, 404, 412, 419, 425, 430, 434, 437, 439]
private def rIL_w14LaterGeometryArithmetic7045_52 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422]
private theorem cMF_w14LaterGeometryArithmetic7045_52 : cFastB 40 40 19 168 40 40 = 440 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_52 : Nat.sqrt 440 = 20 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_52 : buildCMid 40 40 19 168 (nmin (128 + 1) 40) 0 = cML_w14LaterGeometryArithmetic7045_52 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_52 : buildRInf 19 440 200 1 = rIL_w14LaterGeometryArithmetic7045_52 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_52_0 : pluckerChunk 128 40 40 19 168 19 20 cML_w14LaterGeometryArithmetic7045_52 rIL_w14LaterGeometryArithmetic7045_52 440 26 182 0 0 = (169218, 3696132) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_52_1 : pluckerChunk 128 40 40 19 168 19 20 cML_w14LaterGeometryArithmetic7045_52 rIL_w14LaterGeometryArithmetic7045_52 440 26 156 169218 3696132 = (962416, 25041496) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_52_2 : pluckerChunk 128 40 40 19 168 19 20 cML_w14LaterGeometryArithmetic7045_52 rIL_w14LaterGeometryArithmetic7045_52 440 26 130 962416 25041496 = (1650948, 58235982) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_52_3 : pluckerChunk 128 40 40 19 168 19 20 cML_w14LaterGeometryArithmetic7045_52 rIL_w14LaterGeometryArithmetic7045_52 440 26 104 1650948 58235982 = (2042040, 87079732) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_52_4 : pluckerChunk 128 40 40 19 168 19 20 cML_w14LaterGeometryArithmetic7045_52 rIL_w14LaterGeometryArithmetic7045_52 440 26 78 2042040 87079732 = (2147847, 97388068) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_52_5 : pluckerChunk 128 40 40 19 168 19 20 cML_w14LaterGeometryArithmetic7045_52 rIL_w14LaterGeometryArithmetic7045_52 440 26 52 2147847 97388068 = (2148079, 97416500) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_52_6 : pluckerChunk 128 40 40 19 168 19 20 cML_w14LaterGeometryArithmetic7045_52 rIL_w14LaterGeometryArithmetic7045_52 440 26 26 2148079 97416500 = (2148079, 97416500) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_52_7 : pluckerChunk 128 40 40 19 168 19 20 cML_w14LaterGeometryArithmetic7045_52 rIL_w14LaterGeometryArithmetic7045_52 440 26 0 2148079 97416500 = (2148079, 97416500) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_52 : pluckerUGFast 128 40 40 19 168 19 = (2148079, 97416500) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_52 root_w14LaterGeometryArithmetic7045_52 cm_w14LaterGeometryArithmetic7045_52 rl_w14LaterGeometryArithmetic7045_52
  rw [show 40 + 168 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_52_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_52_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_52_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_52_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_52_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_52_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_52_6]
  exact w14LaterGeometryArithmetic7045_52_7

private theorem w14LaterGeometryArithmetic7045_53_0 : triRankChunk 89 37 37 17 70 52 0 = 325410 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_53_1 : triRankChunk 89 37 37 17 52 0 325410 = 1024395 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_53 : triRankFastB 89 121 37 37 17 = 1024395 := by
  apply triRankFastB_of_chunk
  rw [show 121 + 1 = 70 + 52 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_53_0]
  exact w14LaterGeometryArithmetic7045_53_1

private def cML_w14LaterGeometryArithmetic7045_54 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 242, 258, 273, 287, 300, 312, 323, 333, 342, 350, 357, 363, 368, 372, 375, 377]
private def rIL_w14LaterGeometryArithmetic7045_54 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357]
private theorem cMF_w14LaterGeometryArithmetic7045_54 : cFastB 37 37 17 158 37 37 = 378 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_54 : Nat.sqrt 378 = 19 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_54 : buildCMid 37 37 17 158 (nmin (121 + 1) 37) 0 = cML_w14LaterGeometryArithmetic7045_54 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_54 : buildRInf 6 378 200 1 = rIL_w14LaterGeometryArithmetic7045_54 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_54_0 : pluckerChunk 121 37 37 17 158 6 19 cML_w14LaterGeometryArithmetic7045_54 rIL_w14LaterGeometryArithmetic7045_54 378 26 169 0 0 = (179592, 1587732) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_54_1 : pluckerChunk 121 37 37 17 158 6 19 cML_w14LaterGeometryArithmetic7045_54 rIL_w14LaterGeometryArithmetic7045_54 378 26 143 179592 1587732 = (963659, 12652976) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_54_2 : pluckerChunk 121 37 37 17 158 6 19 cML_w14LaterGeometryArithmetic7045_54 rIL_w14LaterGeometryArithmetic7045_54 378 26 117 963659 12652976 = (1630567, 35920283) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_54_3 : pluckerChunk 121 37 37 17 158 6 19 cML_w14LaterGeometryArithmetic7045_54 rIL_w14LaterGeometryArithmetic7045_54 378 26 91 1630567 35920283 = (2042069, 60774476) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_54_4 : pluckerChunk 121 37 37 17 158 6 19 cML_w14LaterGeometryArithmetic7045_54 rIL_w14LaterGeometryArithmetic7045_54 378 26 65 2042069 60774476 = (2200997, 74222623) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_54_5 : pluckerChunk 121 37 37 17 158 6 19 cML_w14LaterGeometryArithmetic7045_54 rIL_w14LaterGeometryArithmetic7045_54 378 26 39 2200997 74222623 = (2209768, 75149793) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_54_6 : pluckerChunk 121 37 37 17 158 6 19 cML_w14LaterGeometryArithmetic7045_54 rIL_w14LaterGeometryArithmetic7045_54 378 26 13 2209768 75149793 = (2209768, 75149793) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_54_7 : pluckerChunk 121 37 37 17 158 6 19 cML_w14LaterGeometryArithmetic7045_54 rIL_w14LaterGeometryArithmetic7045_54 378 13 0 2209768 75149793 = (2209768, 75149793) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_54 : pluckerUGFast 121 37 37 17 158 6 = (2209768, 75149793) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_54 root_w14LaterGeometryArithmetic7045_54 cm_w14LaterGeometryArithmetic7045_54 rl_w14LaterGeometryArithmetic7045_54
  rw [show 37 + 158 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_54_0]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_54_1]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_54_2]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_54_3]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_54_4]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_54_5]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_54_6]
  exact w14LaterGeometryArithmetic7045_54_7

private def cML_w14LaterGeometryArithmetic7045_55 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 242, 258, 273, 287, 300, 312, 323, 333, 342, 350, 357, 363, 368, 372, 375, 377]
private def rIL_w14LaterGeometryArithmetic7045_55 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353]
private theorem cMF_w14LaterGeometryArithmetic7045_55 : cFastB 37 37 17 158 37 37 = 378 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_55 : Nat.sqrt 378 = 19 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_55 : buildCMid 37 37 17 158 (nmin (121 + 1) 37) 0 = cML_w14LaterGeometryArithmetic7045_55 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_55 : buildRInf 17 378 200 1 = rIL_w14LaterGeometryArithmetic7045_55 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_55_0 : pluckerChunk 121 37 37 17 158 17 19 cML_w14LaterGeometryArithmetic7045_55 rIL_w14LaterGeometryArithmetic7045_55 378 26 169 0 0 = (160573, 3186406) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_55_1 : pluckerChunk 121 37 37 17 158 17 19 cML_w14LaterGeometryArithmetic7045_55 rIL_w14LaterGeometryArithmetic7045_55 378 26 143 160573 3186406 = (839707, 20905919) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_55_2 : pluckerChunk 121 37 37 17 158 17 19 cML_w14LaterGeometryArithmetic7045_55 rIL_w14LaterGeometryArithmetic7045_55 378 26 117 839707 20905919 = (1370575, 46793196) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_55_3 : pluckerChunk 121 37 37 17 158 17 19 cML_w14LaterGeometryArithmetic7045_55 rIL_w14LaterGeometryArithmetic7045_55 378 26 91 1370575 46793196 = (1645915, 67194723) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_55_4 : pluckerChunk 121 37 37 17 158 17 19 cML_w14LaterGeometryArithmetic7045_55 rIL_w14LaterGeometryArithmetic7045_55 378 26 65 1645915 67194723 = (1693937, 71827614) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_55_5 : pluckerChunk 121 37 37 17 158 17 19 cML_w14LaterGeometryArithmetic7045_55 rIL_w14LaterGeometryArithmetic7045_55 378 26 39 1693937 71827614 = (1693937, 71827614) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_55_6 : pluckerChunk 121 37 37 17 158 17 19 cML_w14LaterGeometryArithmetic7045_55 rIL_w14LaterGeometryArithmetic7045_55 378 26 13 1693937 71827614 = (1693937, 71827614) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_55_7 : pluckerChunk 121 37 37 17 158 17 19 cML_w14LaterGeometryArithmetic7045_55 rIL_w14LaterGeometryArithmetic7045_55 378 13 0 1693937 71827614 = (1693937, 71827614) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_55 : pluckerUGFast 121 37 37 17 158 17 = (1693937, 71827614) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_55 root_w14LaterGeometryArithmetic7045_55 cm_w14LaterGeometryArithmetic7045_55 rl_w14LaterGeometryArithmetic7045_55
  rw [show 37 + 158 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_55_0]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_55_1]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_55_2]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_55_3]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_55_4]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_55_5]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_55_6]
  exact w14LaterGeometryArithmetic7045_55_7

end Koala7000.MiddleBanks

end BundlePiece6

section BundlePiece7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w14LaterGeometryArithmetic7045_56_0 : triRankChunk 85 35 35 15 70 47 0 = 296726 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_56_1 : triRankChunk 85 35 35 15 47 0 296726 = 834270 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_56 : triRankFastB 85 116 35 35 15 = 834270 := by
  apply triRankFastB_of_chunk
  rw [show 116 + 1 = 70 + 47 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_56_0]
  exact w14LaterGeometryArithmetic7045_56_1

private def cML_w14LaterGeometryArithmetic7045_57 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_w14LaterGeometryArithmetic7045_57 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317]
private theorem cMF_w14LaterGeometryArithmetic7045_57 : cFastB 35 35 15 151 35 35 = 336 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_57 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_57 : buildCMid 35 35 15 151 (nmin (116 + 1) 35) 0 = cML_w14LaterGeometryArithmetic7045_57 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_57 : buildRInf 6 336 200 1 = rIL_w14LaterGeometryArithmetic7045_57 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_57_0 : pluckerChunk 116 35 35 15 151 6 18 cML_w14LaterGeometryArithmetic7045_57 rIL_w14LaterGeometryArithmetic7045_57 336 26 160 0 0 = (170947, 1511537) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_57_1 : pluckerChunk 116 35 35 15 151 6 18 cML_w14LaterGeometryArithmetic7045_57 rIL_w14LaterGeometryArithmetic7045_57 336 26 134 170947 1511537 = (852622, 11743346) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_57_2 : pluckerChunk 116 35 35 15 151 6 18 cML_w14LaterGeometryArithmetic7045_57 rIL_w14LaterGeometryArithmetic7045_57 336 26 108 852622 11743346 = (1390817, 31695409) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_57_3 : pluckerChunk 116 35 35 15 151 6 18 cML_w14LaterGeometryArithmetic7045_57 rIL_w14LaterGeometryArithmetic7045_57 336 26 82 1390817 31695409 = (1701881, 51128017) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_57_4 : pluckerChunk 116 35 35 15 151 6 18 cML_w14LaterGeometryArithmetic7045_57 rIL_w14LaterGeometryArithmetic7045_57 336 26 56 1701881 51128017 = (1794444, 59077283) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_57_5 : pluckerChunk 116 35 35 15 151 6 18 cML_w14LaterGeometryArithmetic7045_57 rIL_w14LaterGeometryArithmetic7045_57 336 26 30 1794444 59077283 = (1795497, 59190610) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_57_6 : pluckerChunk 116 35 35 15 151 6 18 cML_w14LaterGeometryArithmetic7045_57 rIL_w14LaterGeometryArithmetic7045_57 336 26 4 1795497 59190610 = (1795497, 59190610) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_57_7 : pluckerChunk 116 35 35 15 151 6 18 cML_w14LaterGeometryArithmetic7045_57 rIL_w14LaterGeometryArithmetic7045_57 336 4 0 1795497 59190610 = (1795497, 59190610) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_57 : pluckerUGFast 116 35 35 15 151 6 = (1795497, 59190610) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_57 root_w14LaterGeometryArithmetic7045_57 cm_w14LaterGeometryArithmetic7045_57 rl_w14LaterGeometryArithmetic7045_57
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_57_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_57_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_57_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_57_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_57_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_57_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_57_6]
  exact w14LaterGeometryArithmetic7045_57_7

private def cML_w14LaterGeometryArithmetic7045_58 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_w14LaterGeometryArithmetic7045_58 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316]
private theorem cMF_w14LaterGeometryArithmetic7045_58 : cFastB 35 35 15 151 35 35 = 336 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_58 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_58 : buildCMid 35 35 15 151 (nmin (116 + 1) 35) 0 = cML_w14LaterGeometryArithmetic7045_58 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_58 : buildRInf 15 336 200 1 = rIL_w14LaterGeometryArithmetic7045_58 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_58_0 : pluckerChunk 116 35 35 15 151 15 18 cML_w14LaterGeometryArithmetic7045_58 rIL_w14LaterGeometryArithmetic7045_58 336 26 160 0 0 = (155386, 2772860) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_58_1 : pluckerChunk 116 35 35 15 151 15 18 cML_w14LaterGeometryArithmetic7045_58 rIL_w14LaterGeometryArithmetic7045_58 336 26 134 155386 2772860 = (755992, 17790913) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_58_2 : pluckerChunk 116 35 35 15 151 15 18 cML_w14LaterGeometryArithmetic7045_58 rIL_w14LaterGeometryArithmetic7045_58 336 26 108 755992 17790913 = (1194586, 39057561) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_58_3 : pluckerChunk 116 35 35 15 151 15 18 cML_w14LaterGeometryArithmetic7045_58 rIL_w14LaterGeometryArithmetic7045_58 336 26 82 1194586 39057561 = (1406049, 54625843) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_58_4 : pluckerChunk 116 35 35 15 151 15 18 cML_w14LaterGeometryArithmetic7045_58 rIL_w14LaterGeometryArithmetic7045_58 336 26 56 1406049 54625843 = (1431502, 57053578) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_58_5 : pluckerChunk 116 35 35 15 151 15 18 cML_w14LaterGeometryArithmetic7045_58 rIL_w14LaterGeometryArithmetic7045_58 336 26 30 1431502 57053578 = (1431502, 57053578) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_58_6 : pluckerChunk 116 35 35 15 151 15 18 cML_w14LaterGeometryArithmetic7045_58 rIL_w14LaterGeometryArithmetic7045_58 336 26 4 1431502 57053578 = (1431502, 57053578) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_58_7 : pluckerChunk 116 35 35 15 151 15 18 cML_w14LaterGeometryArithmetic7045_58 rIL_w14LaterGeometryArithmetic7045_58 336 4 0 1431502 57053578 = (1431502, 57053578) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_58 : pluckerUGFast 116 35 35 15 151 15 = (1431502, 57053578) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_58 root_w14LaterGeometryArithmetic7045_58 cm_w14LaterGeometryArithmetic7045_58 rl_w14LaterGeometryArithmetic7045_58
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_58_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_58_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_58_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_58_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_58_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_58_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_58_6]
  exact w14LaterGeometryArithmetic7045_58_7

private theorem w14LaterGeometryArithmetic7045_59_0 : triRankChunk 82 34 34 15 70 43 0 = 292630 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_59_1 : triRankChunk 82 34 34 15 43 0 292630 = 738150 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_59 : triRankFastB 82 112 34 34 15 = 738150 := by
  apply triRankFastB_of_chunk
  rw [show 112 + 1 = 70 + 43 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_59_0]
  exact w14LaterGeometryArithmetic7045_59_1

private def cML_w14LaterGeometryArithmetic7045_60 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_w14LaterGeometryArithmetic7045_60 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317]
private theorem cMF_w14LaterGeometryArithmetic7045_60 : cFastB 34 34 15 146 34 34 = 320 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_60 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_60 : buildCMid 34 34 15 146 (nmin (112 + 1) 34) 0 = cML_w14LaterGeometryArithmetic7045_60 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_60 : buildRInf 6 320 200 1 = rIL_w14LaterGeometryArithmetic7045_60 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_60_0 : pluckerChunk 112 34 34 15 146 6 17 cML_w14LaterGeometryArithmetic7045_60 rIL_w14LaterGeometryArithmetic7045_60 320 26 154 0 0 = (164031, 1450581) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_60_1 : pluckerChunk 112 34 34 15 146 6 17 cML_w14LaterGeometryArithmetic7045_60 rIL_w14LaterGeometryArithmetic7045_60 320 26 128 164031 1450581 = (790809, 11120480) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_60_2 : pluckerChunk 112 34 34 15 146 6 17 cML_w14LaterGeometryArithmetic7045_60 rIL_w14LaterGeometryArithmetic7045_60 320 26 102 790809 11120480 = (1265984, 29175349) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_60_3 : pluckerChunk 112 34 34 15 146 6 17 cML_w14LaterGeometryArithmetic7045_60 rIL_w14LaterGeometryArithmetic7045_60 320 26 76 1265984 29175349 = (1524840, 45548277) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_60_4 : pluckerChunk 112 34 34 15 146 6 17 cML_w14LaterGeometryArithmetic7045_60 rIL_w14LaterGeometryArithmetic7045_60 320 26 50 1524840 45548277 = (1584236, 50646132) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_60_5 : pluckerChunk 112 34 34 15 146 6 17 cML_w14LaterGeometryArithmetic7045_60 rIL_w14LaterGeometryArithmetic7045_60 320 26 24 1584236 50646132 = (1584264, 50649198) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_60_6 : pluckerChunk 112 34 34 15 146 6 17 cML_w14LaterGeometryArithmetic7045_60 rIL_w14LaterGeometryArithmetic7045_60 320 24 0 1584264 50649198 = (1584264, 50649198) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_60 : pluckerUGFast 112 34 34 15 146 6 = (1584264, 50649198) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_60 root_w14LaterGeometryArithmetic7045_60 cm_w14LaterGeometryArithmetic7045_60 rl_w14LaterGeometryArithmetic7045_60
  rw [show 34 + 146 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_60_0]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_60_1]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_60_2]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_60_3]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_60_4]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_60_5]
  exact w14LaterGeometryArithmetic7045_60_6

private def cML_w14LaterGeometryArithmetic7045_61 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_w14LaterGeometryArithmetic7045_61 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316]
private theorem cMF_w14LaterGeometryArithmetic7045_61 : cFastB 34 34 15 146 34 34 = 320 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_61 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_61 : buildCMid 34 34 15 146 (nmin (112 + 1) 34) 0 = cML_w14LaterGeometryArithmetic7045_61 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_61 : buildRInf 15 320 200 1 = rIL_w14LaterGeometryArithmetic7045_61 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_61_0 : pluckerChunk 112 34 34 15 146 15 17 cML_w14LaterGeometryArithmetic7045_61 rIL_w14LaterGeometryArithmetic7045_61 320 26 154 0 0 = (148470, 2649660) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_61_1 : pluckerChunk 112 34 34 15 146 15 17 cML_w14LaterGeometryArithmetic7045_61 rIL_w14LaterGeometryArithmetic7045_61 320 26 128 148470 2649660 = (696600, 16601437) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_61_2 : pluckerChunk 112 34 34 15 146 15 17 cML_w14LaterGeometryArithmetic7045_61 rIL_w14LaterGeometryArithmetic7045_61 320 26 102 696600 16601437 = (1077994, 35386775) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_61_3 : pluckerChunk 112 34 34 15 146 15 17 cML_w14LaterGeometryArithmetic7045_61 rIL_w14LaterGeometryArithmetic7045_61 320 26 76 1077994 35386775 = (1243218, 47625568) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_61_4 : pluckerChunk 112 34 34 15 146 15 17 cML_w14LaterGeometryArithmetic7045_61 rIL_w14LaterGeometryArithmetic7045_61 320 26 50 1243218 47625568 = (1254474, 48700820) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_61_5 : pluckerChunk 112 34 34 15 146 15 17 cML_w14LaterGeometryArithmetic7045_61 rIL_w14LaterGeometryArithmetic7045_61 320 26 24 1254474 48700820 = (1254474, 48700820) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_61_6 : pluckerChunk 112 34 34 15 146 15 17 cML_w14LaterGeometryArithmetic7045_61 rIL_w14LaterGeometryArithmetic7045_61 320 24 0 1254474 48700820 = (1254474, 48700820) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_61 : pluckerUGFast 112 34 34 15 146 15 = (1254474, 48700820) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_61 root_w14LaterGeometryArithmetic7045_61 cm_w14LaterGeometryArithmetic7045_61 rl_w14LaterGeometryArithmetic7045_61
  rw [show 34 + 146 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_61_0]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_61_1]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_61_2]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_61_3]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_61_4]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_61_5]
  exact w14LaterGeometryArithmetic7045_61_6

private theorem w14LaterGeometryArithmetic7045_62_0 : triRankChunk 84 35 35 17 70 46 0 = 302033 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_62_1 : triRankChunk 84 35 35 17 46 0 302033 = 825920 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_62 : triRankFastB 84 115 35 35 17 = 825920 := by
  apply triRankFastB_of_chunk
  rw [show 115 + 1 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_62_0]
  exact w14LaterGeometryArithmetic7045_62_1

private def cML_w14LaterGeometryArithmetic7045_63 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 206, 222, 237, 251, 264, 276, 287, 297, 306, 314, 321, 327, 332, 336, 339, 341]
private def rIL_w14LaterGeometryArithmetic7045_63 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335]
private theorem cMF_w14LaterGeometryArithmetic7045_63 : cFastB 35 35 17 150 35 35 = 342 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_63 : Nat.sqrt 342 = 18 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_63 : buildCMid 35 35 17 150 (nmin (115 + 1) 35) 0 = cML_w14LaterGeometryArithmetic7045_63 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_63 : buildRInf 5 342 200 1 = rIL_w14LaterGeometryArithmetic7045_63 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_63_0 : pluckerChunk 115 35 35 17 150 5 18 cML_w14LaterGeometryArithmetic7045_63 rIL_w14LaterGeometryArithmetic7045_63 342 26 159 0 0 = (170947, 1340590) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_63_1 : pluckerChunk 115 35 35 17 150 5 18 cML_w14LaterGeometryArithmetic7045_63 rIL_w14LaterGeometryArithmetic7045_63 342 26 133 170947 1340590 = (864708, 10826674) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_63_2 : pluckerChunk 115 35 35 17 150 5 18 cML_w14LaterGeometryArithmetic7045_63 rIL_w14LaterGeometryArithmetic7045_63 342 26 107 864708 10826674 = (1420321, 30358341) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_63_3 : pluckerChunk 115 35 35 17 150 5 18 cML_w14LaterGeometryArithmetic7045_63 rIL_w14LaterGeometryArithmetic7045_63 342 26 81 1420321 30358341 = (1744801, 49998052) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_63_4 : pluckerChunk 115 35 35 17 150 5 18 cML_w14LaterGeometryArithmetic7045_63 rIL_w14LaterGeometryArithmetic7045_63 342 26 55 1744801 49998052 = (1846269, 58519851) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_63_5 : pluckerChunk 115 35 35 17 150 5 18 cML_w14LaterGeometryArithmetic7045_63 rIL_w14LaterGeometryArithmetic7045_63 342 26 29 1846269 58519851 = (1848071, 58709470) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_63_6 : pluckerChunk 115 35 35 17 150 5 18 cML_w14LaterGeometryArithmetic7045_63 rIL_w14LaterGeometryArithmetic7045_63 342 26 3 1848071 58709470 = (1848071, 58709470) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_63_7 : pluckerChunk 115 35 35 17 150 5 18 cML_w14LaterGeometryArithmetic7045_63 rIL_w14LaterGeometryArithmetic7045_63 342 3 0 1848071 58709470 = (1848071, 58709470) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_63 : pluckerUGFast 115 35 35 17 150 5 = (1848071, 58709470) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_63 root_w14LaterGeometryArithmetic7045_63 cm_w14LaterGeometryArithmetic7045_63 rl_w14LaterGeometryArithmetic7045_63
  rw [show 35 + 150 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_63_0]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_63_1]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_63_2]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_63_3]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_63_4]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_63_5]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_63_6]
  exact w14LaterGeometryArithmetic7045_63_7

end Koala7000.MiddleBanks

end BundlePiece7

section BundlePiece8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w14LaterGeometryArithmetic7045_64 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 206, 222, 237, 251, 264, 276, 287, 297, 306, 314, 321, 327, 332, 336, 339, 341]
private def rIL_w14LaterGeometryArithmetic7045_64 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325]
private theorem cMF_w14LaterGeometryArithmetic7045_64 : cFastB 35 35 17 150 35 35 = 342 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_64 : Nat.sqrt 342 = 18 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_64 : buildCMid 35 35 17 150 (nmin (115 + 1) 35) 0 = cML_w14LaterGeometryArithmetic7045_64 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_64 : buildRInf 17 342 200 1 = rIL_w14LaterGeometryArithmetic7045_64 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_64_0 : pluckerChunk 115 35 35 17 150 17 18 cML_w14LaterGeometryArithmetic7045_64 rIL_w14LaterGeometryArithmetic7045_64 342 26 159 0 0 = (150199, 2980858) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_64_1 : pluckerChunk 115 35 35 17 150 17 18 cML_w14LaterGeometryArithmetic7045_64 rIL_w14LaterGeometryArithmetic7045_64 342 26 133 150199 2980858 = (734745, 18739949) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_64_2 : pluckerChunk 115 35 35 17 150 17 18 cML_w14LaterGeometryArithmetic7045_64 rIL_w14LaterGeometryArithmetic7045_64 342 26 107 734745 18739949 = (1154983, 39909812) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_64_3 : pluckerChunk 115 35 35 17 150 17 18 cML_w14LaterGeometryArithmetic7045_64 rIL_w14LaterGeometryArithmetic7045_64 342 26 81 1154983 39909812 = (1344110, 54155103) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_64_4 : pluckerChunk 115 35 35 17 150 17 18 cML_w14LaterGeometryArithmetic7045_64 rIL_w14LaterGeometryArithmetic7045_64 342 26 55 1344110 54155103 = (1360079, 55702036) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_64_5 : pluckerChunk 115 35 35 17 150 17 18 cML_w14LaterGeometryArithmetic7045_64 rIL_w14LaterGeometryArithmetic7045_64 342 26 29 1360079 55702036 = (1360079, 55702036) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_64_6 : pluckerChunk 115 35 35 17 150 17 18 cML_w14LaterGeometryArithmetic7045_64 rIL_w14LaterGeometryArithmetic7045_64 342 26 3 1360079 55702036 = (1360079, 55702036) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_64_7 : pluckerChunk 115 35 35 17 150 17 18 cML_w14LaterGeometryArithmetic7045_64 rIL_w14LaterGeometryArithmetic7045_64 342 3 0 1360079 55702036 = (1360079, 55702036) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_64 : pluckerUGFast 115 35 35 17 150 17 = (1360079, 55702036) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_64 root_w14LaterGeometryArithmetic7045_64 cm_w14LaterGeometryArithmetic7045_64 rl_w14LaterGeometryArithmetic7045_64
  rw [show 35 + 150 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_64_0]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_64_1]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_64_2]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_64_3]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_64_4]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_64_5]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_64_6]
  exact w14LaterGeometryArithmetic7045_64_7

private theorem w14LaterGeometryArithmetic7045_65_0 : triRankChunk 80 33 33 15 70 40 0 = 287910 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_65_1 : triRankChunk 80 33 33 15 40 0 287910 = 668974 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_65 : triRankFastB 80 109 33 33 15 = 668974 := by
  apply triRankFastB_of_chunk
  rw [show 109 + 1 = 70 + 40 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_65_0]
  exact w14LaterGeometryArithmetic7045_65_1

private def cML_w14LaterGeometryArithmetic7045_66 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 199, 213, 226, 238, 249, 259, 268, 276, 283, 289, 294, 298, 301, 303]
private def rIL_w14LaterGeometryArithmetic7045_66 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297]
private theorem cMF_w14LaterGeometryArithmetic7045_66 : cFastB 33 33 15 142 33 33 = 304 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_66 : Nat.sqrt 304 = 17 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_66 : buildCMid 33 33 15 142 (nmin (109 + 1) 33) 0 = cML_w14LaterGeometryArithmetic7045_66 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_66 : buildRInf 5 304 200 1 = rIL_w14LaterGeometryArithmetic7045_66 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_66_0 : pluckerChunk 109 33 33 15 142 5 17 cML_w14LaterGeometryArithmetic7045_66 rIL_w14LaterGeometryArithmetic7045_66 304 26 149 0 0 = (160573, 1259530) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_66_1 : pluckerChunk 109 33 33 15 142 5 17 cML_w14LaterGeometryArithmetic7045_66 rIL_w14LaterGeometryArithmetic7045_66 304 26 123 160573 1259530 = (750319, 9885128) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_66_2 : pluckerChunk 109 33 33 15 142 5 17 cML_w14LaterGeometryArithmetic7045_66 rIL_w14LaterGeometryArithmetic7045_66 304 26 97 750319 9885128 = (1187066, 26166900) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_66_3 : pluckerChunk 109 33 33 15 142 5 17 cML_w14LaterGeometryArithmetic7045_66 rIL_w14LaterGeometryArithmetic7045_66 304 26 71 1187066 26166900 = (1418310, 40601788) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_66_4 : pluckerChunk 109 33 33 15 142 5 17 cML_w14LaterGeometryArithmetic7045_66 rIL_w14LaterGeometryArithmetic7045_66 304 26 45 1418310 40601788 = (1465296, 44573955) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_66_5 : pluckerChunk 109 33 33 15 142 5 17 cML_w14LaterGeometryArithmetic7045_66 rIL_w14LaterGeometryArithmetic7045_66 304 26 19 1465296 44573955 = (1465296, 44573955) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_66_6 : pluckerChunk 109 33 33 15 142 5 17 cML_w14LaterGeometryArithmetic7045_66 rIL_w14LaterGeometryArithmetic7045_66 304 19 0 1465296 44573955 = (1465296, 44573955) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_66 : pluckerUGFast 109 33 33 15 142 5 = (1465296, 44573955) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_66 root_w14LaterGeometryArithmetic7045_66 cm_w14LaterGeometryArithmetic7045_66 rl_w14LaterGeometryArithmetic7045_66
  rw [show 33 + 142 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_66_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_66_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_66_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_66_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_66_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_66_5]
  exact w14LaterGeometryArithmetic7045_66_6

private def cML_w14LaterGeometryArithmetic7045_67 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 199, 213, 226, 238, 249, 259, 268, 276, 283, 289, 294, 298, 301, 303]
private def rIL_w14LaterGeometryArithmetic7045_67 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290]
private theorem cMF_w14LaterGeometryArithmetic7045_67 : cFastB 33 33 15 142 33 33 = 304 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_67 : Nat.sqrt 304 = 17 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_67 : buildCMid 33 33 15 142 (nmin (109 + 1) 33) 0 = cML_w14LaterGeometryArithmetic7045_67 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_67 : buildRInf 15 304 200 1 = rIL_w14LaterGeometryArithmetic7045_67 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_67_0 : pluckerChunk 109 33 33 15 142 15 17 cML_w14LaterGeometryArithmetic7045_67 rIL_w14LaterGeometryArithmetic7045_67 304 26 149 0 0 = (143283, 2557260) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_67_1 : pluckerChunk 109 33 33 15 142 15 17 cML_w14LaterGeometryArithmetic7045_67 rIL_w14LaterGeometryArithmetic7045_67 304 26 123 143283 2557260 = (647483, 15630534) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_67_2 : pluckerChunk 109 33 33 15 142 15 17 cML_w14LaterGeometryArithmetic7045_67 rIL_w14LaterGeometryArithmetic7045_67 304 26 97 647483 15630534 = (983221, 32425416) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_67_3 : pluckerChunk 109 33 33 15 142 15 17 cML_w14LaterGeometryArithmetic7045_67 rIL_w14LaterGeometryArithmetic7045_67 304 26 71 983221 32425416 = (1114080, 42172627) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_67_4 : pluckerChunk 109 33 33 15 142 15 17 cML_w14LaterGeometryArithmetic7045_67 rIL_w14LaterGeometryArithmetic7045_67 304 26 45 1114080 42172627 = (1118810, 42626842) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_67_5 : pluckerChunk 109 33 33 15 142 15 17 cML_w14LaterGeometryArithmetic7045_67 rIL_w14LaterGeometryArithmetic7045_67 304 26 19 1118810 42626842 = (1118810, 42626842) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_67_6 : pluckerChunk 109 33 33 15 142 15 17 cML_w14LaterGeometryArithmetic7045_67 rIL_w14LaterGeometryArithmetic7045_67 304 19 0 1118810 42626842 = (1118810, 42626842) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_67 : pluckerUGFast 109 33 33 15 142 15 = (1118810, 42626842) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_67 root_w14LaterGeometryArithmetic7045_67 cm_w14LaterGeometryArithmetic7045_67 rl_w14LaterGeometryArithmetic7045_67
  rw [show 33 + 142 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_67_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_67_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_67_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_67_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_67_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_67_5]
  exact w14LaterGeometryArithmetic7045_67_6

private theorem w14LaterGeometryArithmetic7045_68_0 : triRankChunk 77 32 32 14 70 36 0 = 279555 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_68_1 : triRankChunk 77 32 32 14 36 0 279555 = 580040 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_68 : triRankFastB 77 105 32 32 14 = 580040 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 70 + 36 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_68_0]
  exact w14LaterGeometryArithmetic7045_68_1

private def cML_w14LaterGeometryArithmetic7045_69 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w14LaterGeometryArithmetic7045_69 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279]
private theorem cMF_w14LaterGeometryArithmetic7045_69 : cFastB 32 32 14 137 32 32 = 285 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_69 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_69 : buildCMid 32 32 14 137 (nmin (105 + 1) 32) 0 = cML_w14LaterGeometryArithmetic7045_69 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_69 : buildRInf 5 285 200 1 = rIL_w14LaterGeometryArithmetic7045_69 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_69_0 : pluckerChunk 105 32 32 14 137 5 16 cML_w14LaterGeometryArithmetic7045_69 rIL_w14LaterGeometryArithmetic7045_69 285 26 143 0 0 = (153657, 1205490) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_69_1 : pluckerChunk 105 32 32 14 137 5 16 cML_w14LaterGeometryArithmetic7045_69 rIL_w14LaterGeometryArithmetic7045_69 285 26 117 153657 1205490 = (684501, 9261494) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_69_2 : pluckerChunk 105 32 32 14 137 5 16 cML_w14LaterGeometryArithmetic7045_69 rIL_w14LaterGeometryArithmetic7045_69 285 26 91 684501 9261494 = (1059564, 23642367) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_69_3 : pluckerChunk 105 32 32 14 137 5 16 cML_w14LaterGeometryArithmetic7045_69 rIL_w14LaterGeometryArithmetic7045_69 285 26 65 1059564 23642367 = (1241983, 35179183) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_69_4 : pluckerChunk 105 32 32 14 137 5 16 cML_w14LaterGeometryArithmetic7045_69 rIL_w14LaterGeometryArithmetic7045_69 285 26 39 1241983 35179183 = (1267074, 37299830) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_69_5 : pluckerChunk 105 32 32 14 137 5 16 cML_w14LaterGeometryArithmetic7045_69 rIL_w14LaterGeometryArithmetic7045_69 285 26 13 1267074 37299830 = (1267074, 37299830) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_69_6 : pluckerChunk 105 32 32 14 137 5 16 cML_w14LaterGeometryArithmetic7045_69 rIL_w14LaterGeometryArithmetic7045_69 285 13 0 1267074 37299830 = (1267074, 37299830) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_69 : pluckerUGFast 105 32 32 14 137 5 = (1267074, 37299830) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_69 root_w14LaterGeometryArithmetic7045_69 cm_w14LaterGeometryArithmetic7045_69 rl_w14LaterGeometryArithmetic7045_69
  rw [show 32 + 137 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_69_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_69_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_69_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_69_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_69_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_69_5]
  exact w14LaterGeometryArithmetic7045_69_6

private def cML_w14LaterGeometryArithmetic7045_70 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w14LaterGeometryArithmetic7045_70 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261]
private theorem cMF_w14LaterGeometryArithmetic7045_70 : cFastB 32 32 14 137 32 32 = 285 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_70 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_70 : buildCMid 32 32 14 137 (nmin (105 + 1) 32) 0 = cML_w14LaterGeometryArithmetic7045_70 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_70 : buildRInf 14 285 200 1 = rIL_w14LaterGeometryArithmetic7045_70 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_70_0 : pluckerChunk 105 32 32 14 137 14 16 cML_w14LaterGeometryArithmetic7045_70 rIL_w14LaterGeometryArithmetic7045_70 285 26 143 0 0 = (138096, 2326764) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_70_1 : pluckerChunk 105 32 32 14 137 14 16 cML_w14LaterGeometryArithmetic7045_70 rIL_w14LaterGeometryArithmetic7045_70 285 26 117 138096 2326764 = (594782, 13954105) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_70_2 : pluckerChunk 105 32 32 14 137 14 16 cML_w14LaterGeometryArithmetic7045_70 rIL_w14LaterGeometryArithmetic7045_70 285 26 91 594782 13954105 = (884227, 28378970) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_70_3 : pluckerChunk 105 32 32 14 137 14 16 cML_w14LaterGeometryArithmetic7045_70 rIL_w14LaterGeometryArithmetic7045_70 285 26 65 884227 28378970 = (982797, 35654841) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_70_4 : pluckerChunk 105 32 32 14 137 14 16 cML_w14LaterGeometryArithmetic7045_70 rIL_w14LaterGeometryArithmetic7045_70 285 26 39 982797 35654841 = (984117, 35781496) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_70_5 : pluckerChunk 105 32 32 14 137 14 16 cML_w14LaterGeometryArithmetic7045_70 rIL_w14LaterGeometryArithmetic7045_70 285 26 13 984117 35781496 = (984117, 35781496) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_70_6 : pluckerChunk 105 32 32 14 137 14 16 cML_w14LaterGeometryArithmetic7045_70 rIL_w14LaterGeometryArithmetic7045_70 285 13 0 984117 35781496 = (984117, 35781496) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_70 : pluckerUGFast 105 32 32 14 137 14 = (984117, 35781496) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_70 root_w14LaterGeometryArithmetic7045_70 cm_w14LaterGeometryArithmetic7045_70 rl_w14LaterGeometryArithmetic7045_70
  rw [show 32 + 137 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_70_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_70_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_70_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_70_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_70_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_70_5]
  exact w14LaterGeometryArithmetic7045_70_6

private theorem w14LaterGeometryArithmetic7045_71_0 : triRankChunk 76 31 31 14 70 35 0 = 262961 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_71_1 : triRankChunk 76 31 31 14 35 0 262961 = 538946 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_71 : triRankFastB 76 104 31 31 14 = 538946 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_71_0]
  exact w14LaterGeometryArithmetic7045_71_1

end Koala7000.MiddleBanks

end BundlePiece8

section BundlePiece9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w14LaterGeometryArithmetic7045_72 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 179, 192, 204, 215, 225, 234, 242, 249, 255, 260, 264, 267, 269]
private def rIL_w14LaterGeometryArithmetic7045_72 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261]
private theorem cMF_w14LaterGeometryArithmetic7045_72 : cFastB 31 31 14 135 31 31 = 270 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_72 : Nat.sqrt 270 = 16 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_72 : buildCMid 31 31 14 135 (nmin (104 + 1) 31) 0 = cML_w14LaterGeometryArithmetic7045_72 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_72 : buildRInf 5 270 200 1 = rIL_w14LaterGeometryArithmetic7045_72 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_72_0 : pluckerChunk 104 31 31 14 135 5 16 cML_w14LaterGeometryArithmetic7045_72 rIL_w14LaterGeometryArithmetic7045_72 270 26 140 0 0 = (151928, 1191980) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_72_1 : pluckerChunk 104 31 31 14 135 5 16 cML_w14LaterGeometryArithmetic7045_72 rIL_w14LaterGeometryArithmetic7045_72 270 26 114 151928 1191980 = (652386, 9047187) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_72_2 : pluckerChunk 104 31 31 14 135 5 16 cML_w14LaterGeometryArithmetic7045_72 rIL_w14LaterGeometryArithmetic7045_72 270 26 88 652386 9047187 = (997068, 22601130) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_72_3 : pluckerChunk 104 31 31 14 135 5 16 cML_w14LaterGeometryArithmetic7045_72 rIL_w14LaterGeometryArithmetic7045_72 270 26 62 997068 22601130 = (1159269, 33000502) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_72_4 : pluckerChunk 104 31 31 14 135 5 16 cML_w14LaterGeometryArithmetic7045_72 rIL_w14LaterGeometryArithmetic7045_72 270 26 36 1159269 33000502 = (1178199, 34611192) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_72_5 : pluckerChunk 104 31 31 14 135 5 16 cML_w14LaterGeometryArithmetic7045_72 rIL_w14LaterGeometryArithmetic7045_72 270 26 10 1178199 34611192 = (1178199, 34611192) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_72_6 : pluckerChunk 104 31 31 14 135 5 16 cML_w14LaterGeometryArithmetic7045_72 rIL_w14LaterGeometryArithmetic7045_72 270 10 0 1178199 34611192 = (1178199, 34611192) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_72 : pluckerUGFast 104 31 31 14 135 5 = (1178199, 34611192) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_72 root_w14LaterGeometryArithmetic7045_72 cm_w14LaterGeometryArithmetic7045_72 rl_w14LaterGeometryArithmetic7045_72
  rw [show 31 + 135 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_72_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_72_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_72_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_72_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_72_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_72_5]
  exact w14LaterGeometryArithmetic7045_72_6

private def cML_w14LaterGeometryArithmetic7045_73 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 179, 192, 204, 215, 225, 234, 242, 249, 255, 260, 264, 267, 269]
private def rIL_w14LaterGeometryArithmetic7045_73 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261]
private theorem cMF_w14LaterGeometryArithmetic7045_73 : cFastB 31 31 14 135 31 31 = 270 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_73 : Nat.sqrt 270 = 16 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_73 : buildCMid 31 31 14 135 (nmin (104 + 1) 31) 0 = cML_w14LaterGeometryArithmetic7045_73 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_73 : buildRInf 14 270 200 1 = rIL_w14LaterGeometryArithmetic7045_73 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_73_0 : pluckerChunk 104 31 31 14 135 14 16 cML_w14LaterGeometryArithmetic7045_73 rIL_w14LaterGeometryArithmetic7045_73 270 26 140 0 0 = (136367, 2297693) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_73_1 : pluckerChunk 104 31 31 14 135 14 16 cML_w14LaterGeometryArithmetic7045_73 rIL_w14LaterGeometryArithmetic7045_73 270 26 114 136367 2297693 = (565693, 13458032) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_73_2 : pluckerChunk 104 31 31 14 135 14 16 cML_w14LaterGeometryArithmetic7045_73 rIL_w14LaterGeometryArithmetic7045_73 270 26 88 565693 13458032 = (830373, 26858757) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_73_3 : pluckerChunk 104 31 31 14 135 14 16 cML_w14LaterGeometryArithmetic7045_73 rIL_w14LaterGeometryArithmetic7045_73 270 26 62 830373 26858757 = (914934, 33144146) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_73_4 : pluckerChunk 104 31 31 14 135 14 16 cML_w14LaterGeometryArithmetic7045_73 rIL_w14LaterGeometryArithmetic7045_73 270 26 36 914934 33144146 = (915538, 33202635) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_73_5 : pluckerChunk 104 31 31 14 135 14 16 cML_w14LaterGeometryArithmetic7045_73 rIL_w14LaterGeometryArithmetic7045_73 270 26 10 915538 33202635 = (915538, 33202635) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_73_6 : pluckerChunk 104 31 31 14 135 14 16 cML_w14LaterGeometryArithmetic7045_73 rIL_w14LaterGeometryArithmetic7045_73 270 10 0 915538 33202635 = (915538, 33202635) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_73 : pluckerUGFast 104 31 31 14 135 14 = (915538, 33202635) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_73 root_w14LaterGeometryArithmetic7045_73 cm_w14LaterGeometryArithmetic7045_73 rl_w14LaterGeometryArithmetic7045_73
  rw [show 31 + 135 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_73_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_73_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_73_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_73_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_73_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_73_5]
  exact w14LaterGeometryArithmetic7045_73_6

private theorem w14LaterGeometryArithmetic7045_74_0 : triRankChunk 74 30 30 13 70 32 0 = 254313 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_74_1 : triRankChunk 74 30 30 13 32 0 254313 = 478236 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_74 : triRankFastB 74 101 30 30 13 = 478236 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_74_0]
  exact w14LaterGeometryArithmetic7045_74_1

private def cML_w14LaterGeometryArithmetic7045_75 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w14LaterGeometryArithmetic7045_75 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244]
private theorem cMF_w14LaterGeometryArithmetic7045_75 : cFastB 30 30 13 131 30 30 = 252 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_75 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_75 : buildCMid 30 30 13 131 (nmin (101 + 1) 30) 0 = cML_w14LaterGeometryArithmetic7045_75 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_75 : buildRInf 5 252 200 1 = rIL_w14LaterGeometryArithmetic7045_75 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_75_0 : pluckerChunk 101 30 30 13 131 5 15 cML_w14LaterGeometryArithmetic7045_75 rIL_w14LaterGeometryArithmetic7045_75 252 26 135 0 0 = (146741, 1151450) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_75_1 : pluckerChunk 101 30 30 13 131 5 15 cML_w14LaterGeometryArithmetic7045_75 rIL_w14LaterGeometryArithmetic7045_75 252 26 109 146741 1151450 = (597825, 8521830) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_75_2 : pluckerChunk 101 30 30 13 131 5 15 cML_w14LaterGeometryArithmetic7045_75 rIL_w14LaterGeometryArithmetic7045_75 252 26 83 597825 8521830 = (895707, 20551224) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_75_3 : pluckerChunk 101 30 30 13 131 5 15 cML_w14LaterGeometryArithmetic7045_75 rIL_w14LaterGeometryArithmetic7045_75 252 26 57 895707 20551224 = (1023492, 28840569) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_75_4 : pluckerChunk 101 30 30 13 131 5 15 cML_w14LaterGeometryArithmetic7045_75 rIL_w14LaterGeometryArithmetic7045_75 252 26 31 1023492 28840569 = (1032936, 29647381) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_75_5 : pluckerChunk 101 30 30 13 131 5 15 cML_w14LaterGeometryArithmetic7045_75 rIL_w14LaterGeometryArithmetic7045_75 252 26 5 1032936 29647381 = (1032936, 29647381) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_75_6 : pluckerChunk 101 30 30 13 131 5 15 cML_w14LaterGeometryArithmetic7045_75 rIL_w14LaterGeometryArithmetic7045_75 252 5 0 1032936 29647381 = (1032936, 29647381) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_75 : pluckerUGFast 101 30 30 13 131 5 = (1032936, 29647381) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_75 root_w14LaterGeometryArithmetic7045_75 cm_w14LaterGeometryArithmetic7045_75 rl_w14LaterGeometryArithmetic7045_75
  rw [show 30 + 131 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_75_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_75_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_75_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_75_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_75_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_75_5]
  exact w14LaterGeometryArithmetic7045_75_6

private def cML_w14LaterGeometryArithmetic7045_76 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w14LaterGeometryArithmetic7045_76 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233]
private theorem cMF_w14LaterGeometryArithmetic7045_76 : cFastB 30 30 13 131 30 30 = 252 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_76 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_76 : buildCMid 30 30 13 131 (nmin (101 + 1) 30) 0 = cML_w14LaterGeometryArithmetic7045_76 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_76 : buildRInf 13 252 200 1 = rIL_w14LaterGeometryArithmetic7045_76 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_76_0 : pluckerChunk 101 30 30 13 131 13 15 cML_w14LaterGeometryArithmetic7045_76 rIL_w14LaterGeometryArithmetic7045_76 252 26 135 0 0 = (132909, 2106642) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_76_1 : pluckerChunk 101 30 30 13 131 13 15 cML_w14LaterGeometryArithmetic7045_76 rIL_w14LaterGeometryArithmetic7045_76 252 26 109 132909 2106642 = (523600, 12106257) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_76_2 : pluckerChunk 101 30 30 13 131 13 15 cML_w14LaterGeometryArithmetic7045_76 rIL_w14LaterGeometryArithmetic7045_76 252 26 83 523600 12106257 = (754844, 23771027) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_76_3 : pluckerChunk 101 30 30 13 131 13 15 cML_w14LaterGeometryArithmetic7045_76 rIL_w14LaterGeometryArithmetic7045_76 252 26 57 754844 23771027 = (819831, 28555971) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_76_4 : pluckerChunk 101 30 30 13 131 13 15 cML_w14LaterGeometryArithmetic7045_76 rIL_w14LaterGeometryArithmetic7045_76 252 26 31 819831 28555971 = (819910, 28563655) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_76_5 : pluckerChunk 101 30 30 13 131 13 15 cML_w14LaterGeometryArithmetic7045_76 rIL_w14LaterGeometryArithmetic7045_76 252 26 5 819910 28563655 = (819910, 28563655) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_76_6 : pluckerChunk 101 30 30 13 131 13 15 cML_w14LaterGeometryArithmetic7045_76 rIL_w14LaterGeometryArithmetic7045_76 252 5 0 819910 28563655 = (819910, 28563655) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_76 : pluckerUGFast 101 30 30 13 131 13 = (819910, 28563655) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_76 root_w14LaterGeometryArithmetic7045_76 cm_w14LaterGeometryArithmetic7045_76 rl_w14LaterGeometryArithmetic7045_76
  rw [show 30 + 131 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_76_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_76_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_76_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_76_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_76_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_76_5]
  exact w14LaterGeometryArithmetic7045_76_6

private theorem w14LaterGeometryArithmetic7045_77_0 : triRankChunk 203 89 89 42 70 207 0 = 766561 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_77_1 : triRankChunk 203 89 89 42 70 137 766561 = 6336189 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_77_2 : triRankChunk 203 89 89 42 70 67 6336189 = 20741221 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_77_3 : triRankChunk 203 89 89 42 67 0 20741221 = 28224355 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_77 : triRankFastB 203 276 89 89 42 = 28224355 := by
  apply triRankFastB_of_chunk
  rw [show 276 + 1 = 70 + 207 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_77_0]
  rw [show 207 = 70 + 137 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_77_1]
  rw [show 137 = 70 + 67 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_77_2]
  exact w14LaterGeometryArithmetic7045_77_3

private def cML_w14LaterGeometryArithmetic7045_78 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1203, 1244, 1284, 1323, 1361, 1398, 1434, 1469, 1503, 1536, 1568, 1599, 1629, 1658, 1686, 1713, 1739, 1764, 1788, 1811, 1833, 1854, 1874, 1893, 1911, 1928, 1944, 1959, 1973, 1986, 1998, 2009, 2019, 2028, 2036, 2043, 2049, 2054, 2058, 2061, 2063]
private def rIL_w14LaterGeometryArithmetic7045_78 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061]
private theorem cMF_w14LaterGeometryArithmetic7045_78 : cFastB 89 89 42 365 89 89 = 2064 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_78 : Nat.sqrt 2064 = 45 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_78 : buildCMid 89 89 42 365 (nmin (276 + 1) 89) 0 = cML_w14LaterGeometryArithmetic7045_78 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_78 : buildRInf 2 2064 200 1 = rIL_w14LaterGeometryArithmetic7045_78 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_78_0 : pluckerChunk 276 89 89 42 365 2 45 cML_w14LaterGeometryArithmetic7045_78 rIL_w14LaterGeometryArithmetic7045_78 2064 26 428 0 0 = (454503, 2192721) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_78_1 : pluckerChunk 276 89 89 42 365 2 45 cML_w14LaterGeometryArithmetic7045_78 rIL_w14LaterGeometryArithmetic7045_78 2064 26 402 454503 2192721 = (3200571, 22448391) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_78_2 : pluckerChunk 276 89 89 42 365 2 45 cML_w14LaterGeometryArithmetic7045_78 rIL_w14LaterGeometryArithmetic7045_78 2064 26 376 3200571 22448391 = (10006789, 92422273) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_78_3 : pluckerChunk 276 89 89 42 365 2 45 cML_w14LaterGeometryArithmetic7045_78 rIL_w14LaterGeometryArithmetic7045_78 2064 26 350 10006789 92422273 = (21163267, 254736548) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_78_4 : pluckerChunk 276 89 89 42 365 2 45 cML_w14LaterGeometryArithmetic7045_78 rIL_w14LaterGeometryArithmetic7045_78 2064 26 324 21163267 254736548 = (32194626, 552617034) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_78_5 : pluckerChunk 276 89 89 42 365 2 45 cML_w14LaterGeometryArithmetic7045_78 rIL_w14LaterGeometryArithmetic7045_78 2064 26 298 32194626 552617034 = (42155099, 1015874979) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_78_6 : pluckerChunk 276 89 89 42 365 2 45 cML_w14LaterGeometryArithmetic7045_78 rIL_w14LaterGeometryArithmetic7045_78 2064 26 272 42155099 1015874979 = (50790614, 1628341180) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_78_7 : pluckerChunk 276 89 89 42 365 2 45 cML_w14LaterGeometryArithmetic7045_78 rIL_w14LaterGeometryArithmetic7045_78 2064 26 246 50790614 1628341180 = (58032992, 2329005846) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_78_8 : pluckerChunk 276 89 89 42 365 2 45 cML_w14LaterGeometryArithmetic7045_78 rIL_w14LaterGeometryArithmetic7045_78 2064 26 220 58032992 2329005846 = (63880106, 3045598424) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_78_9 : pluckerChunk 276 89 89 42 365 2 45 cML_w14LaterGeometryArithmetic7045_78 rIL_w14LaterGeometryArithmetic7045_78 2064 26 194 63880106 3045598424 = (68331956, 3705565186) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_78_10 : pluckerChunk 276 89 89 42 365 2 45 cML_w14LaterGeometryArithmetic7045_78 rIL_w14LaterGeometryArithmetic7045_78 2064 26 168 68331956 3705565186 = (71389508, 4236534581) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_78_11 : pluckerChunk 276 89 89 42 365 2 45 cML_w14LaterGeometryArithmetic7045_78 rIL_w14LaterGeometryArithmetic7045_78 2064 26 142 71389508 4236534581 = (73114140, 4579040902) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_78_12 : pluckerChunk 276 89 89 42 365 2 45 cML_w14LaterGeometryArithmetic7045_78 rIL_w14LaterGeometryArithmetic7045_78 2064 26 116 73114140 4579040902 = (73768833, 4725351109) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_78_13 : pluckerChunk 276 89 89 42 365 2 45 cML_w14LaterGeometryArithmetic7045_78 rIL_w14LaterGeometryArithmetic7045_78 2064 26 90 73768833 4725351109 = (73845272, 4744319635) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_78_14 : pluckerChunk 276 89 89 42 365 2 45 cML_w14LaterGeometryArithmetic7045_78 rIL_w14LaterGeometryArithmetic7045_78 2064 26 64 73845272 4744319635 = (73845272, 4744319635) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_78_15 : pluckerChunk 276 89 89 42 365 2 45 cML_w14LaterGeometryArithmetic7045_78 rIL_w14LaterGeometryArithmetic7045_78 2064 26 38 73845272 4744319635 = (73845272, 4744319635) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_78_16 : pluckerChunk 276 89 89 42 365 2 45 cML_w14LaterGeometryArithmetic7045_78 rIL_w14LaterGeometryArithmetic7045_78 2064 26 12 73845272 4744319635 = (73845272, 4744319635) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_78_17 : pluckerChunk 276 89 89 42 365 2 45 cML_w14LaterGeometryArithmetic7045_78 rIL_w14LaterGeometryArithmetic7045_78 2064 12 0 73845272 4744319635 = (73845272, 4744319635) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_78 : pluckerUGFast 276 89 89 42 365 2 = (73845272, 4744319635) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_78 root_w14LaterGeometryArithmetic7045_78 cm_w14LaterGeometryArithmetic7045_78 rl_w14LaterGeometryArithmetic7045_78
  rw [show 89 + 365 = 26 + 428 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_78_0]
  rw [show 428 = 26 + 402 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_78_1]
  rw [show 402 = 26 + 376 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_78_2]
  rw [show 376 = 26 + 350 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_78_3]
  rw [show 350 = 26 + 324 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_78_4]
  rw [show 324 = 26 + 298 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_78_5]
  rw [show 298 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_78_6]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_78_7]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_78_8]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_78_9]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_78_10]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_78_11]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_78_12]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_78_13]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_78_14]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_78_15]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_78_16]
  exact w14LaterGeometryArithmetic7045_78_17

private theorem w14LaterGeometryArithmetic7045_79_0 : triRankChunk 300 132 132 62 70 339 0 = 1136817 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_79_1 : triRankChunk 300 132 132 62 70 269 1136817 = 9068171 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_79_2 : triRankChunk 300 132 132 62 70 199 9068171 = 31380401 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_79_3 : triRankChunk 300 132 132 62 70 129 31380401 = 74133611 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_79_4 : triRankChunk 300 132 132 62 70 59 74133611 = 123787944 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_79_5 : triRankChunk 300 132 132 62 59 0 123787944 = 133019379 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_79 : triRankFastB 300 408 132 132 62 = 133019379 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 70 + 339 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_79_0]
  rw [show 339 = 70 + 269 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_79_1]
  rw [show 269 = 70 + 199 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_79_2]
  rw [show 199 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_79_3]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_79_4]
  exact w14LaterGeometryArithmetic7045_79_5

end Koala7000.MiddleBanks

end BundlePiece9

section BundlePiece10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w14LaterGeometryArithmetic7045_80 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2582, 2643, 2703, 2762, 2820, 2877, 2933, 2988, 3042, 3095, 3147, 3198, 3248, 3297, 3345, 3392, 3438, 3483, 3527, 3570, 3612, 3653, 3693, 3732, 3770, 3807, 3843, 3878, 3912, 3945, 3977, 4008, 4038, 4067, 4095, 4122, 4148, 4173, 4197, 4220, 4242, 4263, 4283, 4302, 4320, 4337, 4353, 4368, 4382, 4395, 4407, 4418, 4428, 4437, 4445, 4452, 4458, 4463, 4467, 4470, 4472]
private def rIL_w14LaterGeometryArithmetic7045_80 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314, 4381, 4448]
private theorem cMF_w14LaterGeometryArithmetic7045_80 : cFastB 132 132 62 540 132 132 = 4473 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_80 : Nat.sqrt 4473 = 66 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_80 : buildCMid 132 132 62 540 (nmin (408 + 1) 132) 0 = cML_w14LaterGeometryArithmetic7045_80 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_80 : buildRInf 8 4473 200 1 = rIL_w14LaterGeometryArithmetic7045_80 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_0 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 646 0 0 = (672357, 7275561) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_1 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 620 672357 7275561 = (4807449, 62492469) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_2 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 594 4807449 62492469 = (15281149, 232277833) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_3 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 568 15281149 232277833 = (34550435, 601901761) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_4 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 542 34550435 601901761 = (64648907, 1271203058) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_5 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 516 64648907 1271203058 = (101127122, 2342591072) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_6 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 490 101127122 2342591072 = (135808206, 3901894518) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_7 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 464 135808206 3901894518 = (168103737, 6004725834) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_8 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 438 168103737 6004725834 = (197613802, 8625294075) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_9 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 412 197613802 8625294075 = (224139458, 11658376906) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_10 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 386 224139458 11658376906 = (247641573, 14955004890) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_11 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 360 247641573 14955004890 = (268119940, 18357979842) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_12 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 334 268119940 18357979842 = (285574559, 21710066866) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_13 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 308 285574559 21710066866 = (300005430, 24854031066) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_14 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 282 300005430 24854031066 = (311412553, 27632637546) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_15 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 256 311412553 27632637546 = (319799898, 29889778638) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_16 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 230 319799898 29889778638 = (325297676, 31508477427) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_17 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 204 325297676 31508477427 = (328305915, 32470888419) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_18 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 178 328305915 32470888419 = (329457351, 32869911414) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_19 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 152 329457351 32869911414 = (329613165, 32928197182) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_20 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 126 329613165 32928197182 = (329613165, 32928197182) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_21 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 100 329613165 32928197182 = (329613165, 32928197182) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_22 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 74 329613165 32928197182 = (329613165, 32928197182) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_23 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 48 329613165 32928197182 = (329613165, 32928197182) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_24 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 26 22 329613165 32928197182 = (329613165, 32928197182) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_80_25 : pluckerChunk 408 132 132 62 540 8 66 cML_w14LaterGeometryArithmetic7045_80 rIL_w14LaterGeometryArithmetic7045_80 4473 22 0 329613165 32928197182 = (329613165, 32928197182) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_80 : pluckerUGFast 408 132 132 62 540 8 = (329613165, 32928197182) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_80 root_w14LaterGeometryArithmetic7045_80 cm_w14LaterGeometryArithmetic7045_80 rl_w14LaterGeometryArithmetic7045_80
  rw [show 132 + 540 = 26 + 646 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_0]
  rw [show 646 = 26 + 620 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_1]
  rw [show 620 = 26 + 594 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_2]
  rw [show 594 = 26 + 568 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_3]
  rw [show 568 = 26 + 542 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_4]
  rw [show 542 = 26 + 516 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_5]
  rw [show 516 = 26 + 490 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_6]
  rw [show 490 = 26 + 464 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_7]
  rw [show 464 = 26 + 438 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_8]
  rw [show 438 = 26 + 412 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_9]
  rw [show 412 = 26 + 386 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_10]
  rw [show 386 = 26 + 360 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_11]
  rw [show 360 = 26 + 334 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_12]
  rw [show 334 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_13]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_14]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_15]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_16]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_17]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_18]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_19]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_20]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_21]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_22]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_23]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_80_24]
  exact w14LaterGeometryArithmetic7045_80_25

private theorem w14LaterGeometryArithmetic7045_81_0 : triRankChunk 319 142 142 66 70 365 0 = 1287190 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_81_1 : triRankChunk 319 142 142 66 70 295 1287190 = 9926485 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_81_2 : triRankChunk 319 142 142 66 70 225 9926485 = 34078751 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_81_3 : triRankChunk 319 142 142 66 70 155 34078751 = 80928250 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_81_4 : triRankChunk 319 142 142 66 70 85 80928250 = 145821705 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_81_5 : triRankChunk 319 142 142 66 70 15 145821705 = 172445490 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_81_6 : triRankChunk 319 142 142 66 15 0 172445490 = 172655270 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_81 : triRankFastB 319 434 142 142 66 = 172655270 := by
  apply triRankFastB_of_chunk
  rw [show 434 + 1 = 70 + 365 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_81_0]
  rw [show 365 = 70 + 295 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_81_1]
  rw [show 295 = 70 + 225 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_81_2]
  rw [show 225 = 70 + 155 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_81_3]
  rw [show 155 = 70 + 85 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_81_4]
  rw [show 85 = 70 + 15 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_81_5]
  exact w14LaterGeometryArithmetic7045_81_6

private def cML_w14LaterGeometryArithmetic7045_82 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2345, 2412, 2479, 2546, 2613, 2680, 2747, 2814, 2881, 2948, 3014, 3079, 3143, 3206, 3268, 3329, 3389, 3448, 3506, 3563, 3619, 3674, 3728, 3781, 3833, 3884, 3934, 3983, 4031, 4078, 4124, 4169, 4213, 4256, 4298, 4339, 4379, 4418, 4456, 4493, 4529, 4564, 4598, 4631, 4663, 4694, 4724, 4753, 4781, 4808, 4834, 4859, 4883, 4906, 4928, 4949, 4969, 4988, 5006, 5023, 5039, 5054, 5068, 5081, 5093, 5104, 5114, 5123, 5131, 5138, 5144, 5149, 5153, 5156, 5158]
private def rIL_w14LaterGeometryArithmetic7045_82 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971, 3027, 3084, 3141, 3199, 3257, 3316, 3375, 3435, 3495, 3556, 3617, 3679, 3741, 3804, 3867, 3931, 3995, 4060, 4125, 4191, 4257, 4324, 4391, 4459, 4527, 4596, 4665, 4735, 4805, 4876, 4947, 5019, 5091]
private theorem cMF_w14LaterGeometryArithmetic7045_82 : cFastB 142 142 66 576 142 142 = 5159 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_82 : Nat.sqrt 5159 = 71 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_82 : buildCMid 142 142 66 576 (nmin (434 + 1) 142) 0 = cML_w14LaterGeometryArithmetic7045_82 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_82 : buildRInf 10 5159 200 1 = rIL_w14LaterGeometryArithmetic7045_82 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_0 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 692 0 0 = (713853, 9151995) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_1 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 666 713853 9151995 = (5113521, 76689159) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_2 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 640 5113521 76689159 = (16285789, 280052235) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_3 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 614 16285789 280052235 = (36898547, 716315087) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_4 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 588 36898547 716315087 = (69200791, 1498113803) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_5 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 562 69200791 1498113803 = (112677207, 2746505084) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_6 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 536 112677207 2746505084 = (155913513, 4563685472) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_7 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 510 155913513 4563685472 = (196614467, 7029162078) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_8 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 484 196614467 7029162078 = (234275305, 10152473776) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_9 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 458 234275305 10152473776 = (268583181, 13849003386) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_10 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 432 268583181 13849003386 = (299412850, 17968003921) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_11 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 406 299412850 17968003921 = (326755035, 22330028484) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_12 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 380 326755035 22330028484 = (350609736, 26753727907) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_13 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 354 350609736 26753727907 = (370976953, 31057753022) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_14 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 328 370976953 31057753022 = (387856686, 35060754661) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_15 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 302 387856686 35060754661 = (401248935, 38581383656) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_16 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 276 401248935 38581383656 = (411160135, 41440239357) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_17 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 250 411160135 41440239357 = (417752877, 43509368388) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_18 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 224 417752877 43509368388 = (421479548, 44774526068) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_19 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 198 421479548 44774526068 = (423025612, 45340795968) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_20 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 172 423025612 45340795968 = (423305021, 45451021280) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_21 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 146 423305021 45451021280 = (423305297, 45451139337) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_22 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 120 423305297 45451139337 = (423305297, 45451139337) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_23 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 94 423305297 45451139337 = (423305297, 45451139337) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_24 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 68 423305297 45451139337 = (423305297, 45451139337) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_25 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 42 423305297 45451139337 = (423305297, 45451139337) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_26 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 26 16 423305297 45451139337 = (423305297, 45451139337) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_82_27 : pluckerChunk 434 142 142 66 576 10 71 cML_w14LaterGeometryArithmetic7045_82 rIL_w14LaterGeometryArithmetic7045_82 5159 16 0 423305297 45451139337 = (423305297, 45451139337) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_82 : pluckerUGFast 434 142 142 66 576 10 = (423305297, 45451139337) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_82 root_w14LaterGeometryArithmetic7045_82 cm_w14LaterGeometryArithmetic7045_82 rl_w14LaterGeometryArithmetic7045_82
  rw [show 142 + 576 = 26 + 692 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_0]
  rw [show 692 = 26 + 666 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_1]
  rw [show 666 = 26 + 640 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_2]
  rw [show 640 = 26 + 614 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_3]
  rw [show 614 = 26 + 588 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_4]
  rw [show 588 = 26 + 562 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_5]
  rw [show 562 = 26 + 536 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_6]
  rw [show 536 = 26 + 510 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_7]
  rw [show 510 = 26 + 484 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_8]
  rw [show 484 = 26 + 458 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_9]
  rw [show 458 = 26 + 432 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_10]
  rw [show 432 = 26 + 406 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_11]
  rw [show 406 = 26 + 380 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_12]
  rw [show 380 = 26 + 354 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_13]
  rw [show 354 = 26 + 328 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_14]
  rw [show 328 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_15]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_16]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_17]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_18]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_19]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_20]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_21]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_22]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_23]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_24]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_25]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_82_26]
  exact w14LaterGeometryArithmetic7045_82_27

private theorem w14LaterGeometryArithmetic7045_83_0 : triRankChunk 64 27 26 13 70 18 0 = 237149 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_83_1 : triRankChunk 64 27 26 13 18 0 237149 = 294144 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_83 : triRankFastB 64 87 27 26 13 = 294144 := by
  apply triRankFastB_of_chunk
  rw [show 87 + 1 = 70 + 18 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_83_0]
  exact w14LaterGeometryArithmetic7045_83_1

private def cML_w14LaterGeometryArithmetic7045_84 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 132, 144, 155, 165, 174, 182, 189, 195, 200, 204, 207]
private def rIL_w14LaterGeometryArithmetic7045_84 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207]
private theorem cMF_w14LaterGeometryArithmetic7045_84 : cFastB 27 26 13 114 26 27 = 209 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_84 : Nat.sqrt 209 = 14 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_84 : buildCMid 27 26 13 114 (nmin (87 + 1) 26) 0 = cML_w14LaterGeometryArithmetic7045_84 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_84 : buildRInf 3 209 200 1 = rIL_w14LaterGeometryArithmetic7045_84 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_84_0 : pluckerChunk 87 27 26 13 114 3 14 cML_w14LaterGeometryArithmetic7045_84 rIL_w14LaterGeometryArithmetic7045_84 209 26 115 0 0 = (125993, 737344) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_84_1 : pluckerChunk 87 27 26 13 114 3 14 cML_w14LaterGeometryArithmetic7045_84 rIL_w14LaterGeometryArithmetic7045_84 209 26 89 125993 737344 = (443180, 5612564) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_84_2 : pluckerChunk 87 27 26 13 114 3 14 cML_w14LaterGeometryArithmetic7045_84 rIL_w14LaterGeometryArithmetic7045_84 209 26 63 443180 5612564 = (624309, 12771937) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_84_3 : pluckerChunk 87 27 26 13 114 3 14 cML_w14LaterGeometryArithmetic7045_84 rIL_w14LaterGeometryArithmetic7045_84 209 26 37 624309 12771937 = (671094, 15671896) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_84_4 : pluckerChunk 87 27 26 13 114 3 14 cML_w14LaterGeometryArithmetic7045_84 rIL_w14LaterGeometryArithmetic7045_84 209 26 11 671094 15671896 = (671165, 15677827) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_84_5 : pluckerChunk 87 27 26 13 114 3 14 cML_w14LaterGeometryArithmetic7045_84 rIL_w14LaterGeometryArithmetic7045_84 209 11 0 671165 15677827 = (671165, 15677827) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_84 : pluckerUGFast 87 27 26 13 114 3 = (671165, 15677827) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_84 root_w14LaterGeometryArithmetic7045_84 cm_w14LaterGeometryArithmetic7045_84 rl_w14LaterGeometryArithmetic7045_84
  rw [show 27 + 114 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_84_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_84_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_84_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_84_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_84_4]
  exact w14LaterGeometryArithmetic7045_84_5

private theorem w14LaterGeometryArithmetic7045_85_0 : triRankChunk 146 63 63 29 70 130 0 = 528574 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_85_1 : triRankChunk 146 63 63 29 70 60 528574 = 4388389 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_85_2 : triRankChunk 146 63 63 29 60 0 4388389 = 7497069 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_85 : triRankFastB 146 199 63 63 29 = 7497069 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 70 + 130 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_85_0]
  rw [show 130 = 70 + 60 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_85_1]
  exact w14LaterGeometryArithmetic7045_85_2

private def cML_w14LaterGeometryArithmetic7045_86 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_w14LaterGeometryArithmetic7045_86 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_w14LaterGeometryArithmetic7045_86 : cFastB 63 63 29 262 63 63 = 1050 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_86 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_86 : buildCMid 63 63 29 262 (nmin (199 + 1) 63) 0 = cML_w14LaterGeometryArithmetic7045_86 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_86 : buildRInf 46 1050 200 1 = rIL_w14LaterGeometryArithmetic7045_86 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_86_0 : pluckerChunk 199 63 63 29 262 46 32 cML_w14LaterGeometryArithmetic7045_86 rIL_w14LaterGeometryArithmetic7045_86 1050 26 299 0 0 = (245294, 11978574) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_86_1 : pluckerChunk 199 63 63 29 262 46 32 cML_w14LaterGeometryArithmetic7045_86 rIL_w14LaterGeometryArithmetic7045_86 1050 26 273 245294 11978574 = (1657458, 84621579) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_86_2 : pluckerChunk 199 63 63 29 262 46 32 cML_w14LaterGeometryArithmetic7045_86 rIL_w14LaterGeometryArithmetic7045_86 1050 26 247 1657458 84621579 = (4484243, 248972780) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_86_3 : pluckerChunk 199 63 63 29 262 46 32 cML_w14LaterGeometryArithmetic7045_86 rIL_w14LaterGeometryArithmetic7045_86 1050 26 221 4484243 248972780 = (6857757, 442366357) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_86_4 : pluckerChunk 199 63 63 29 262 46 32 cML_w14LaterGeometryArithmetic7045_86 rIL_w14LaterGeometryArithmetic7045_86 1050 26 195 6857757 442366357 = (8521471, 621126562) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_86_5 : pluckerChunk 199 63 63 29 262 46 32 cML_w14LaterGeometryArithmetic7045_86 rIL_w14LaterGeometryArithmetic7045_86 1050 26 169 8521471 621126562 = (9475390, 748343243) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_86_6 : pluckerChunk 199 63 63 29 262 46 32 cML_w14LaterGeometryArithmetic7045_86 rIL_w14LaterGeometryArithmetic7045_86 1050 26 143 9475390 748343243 = (9763704, 794152849) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_86_7 : pluckerChunk 199 63 63 29 262 46 32 cML_w14LaterGeometryArithmetic7045_86 rIL_w14LaterGeometryArithmetic7045_86 1050 26 117 9763704 794152849 = (9768946, 795123385) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_86_8 : pluckerChunk 199 63 63 29 262 46 32 cML_w14LaterGeometryArithmetic7045_86 rIL_w14LaterGeometryArithmetic7045_86 1050 26 91 9768946 795123385 = (9768946, 795123385) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_86_9 : pluckerChunk 199 63 63 29 262 46 32 cML_w14LaterGeometryArithmetic7045_86 rIL_w14LaterGeometryArithmetic7045_86 1050 26 65 9768946 795123385 = (9768946, 795123385) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_86_10 : pluckerChunk 199 63 63 29 262 46 32 cML_w14LaterGeometryArithmetic7045_86 rIL_w14LaterGeometryArithmetic7045_86 1050 26 39 9768946 795123385 = (9768946, 795123385) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_86_11 : pluckerChunk 199 63 63 29 262 46 32 cML_w14LaterGeometryArithmetic7045_86 rIL_w14LaterGeometryArithmetic7045_86 1050 26 13 9768946 795123385 = (9768946, 795123385) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_86_12 : pluckerChunk 199 63 63 29 262 46 32 cML_w14LaterGeometryArithmetic7045_86 rIL_w14LaterGeometryArithmetic7045_86 1050 13 0 9768946 795123385 = (9768946, 795123385) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_86 : pluckerUGFast 199 63 63 29 262 46 = (9768946, 795123385) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_86 root_w14LaterGeometryArithmetic7045_86 cm_w14LaterGeometryArithmetic7045_86 rl_w14LaterGeometryArithmetic7045_86
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_86_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_86_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_86_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_86_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_86_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_86_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_86_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_86_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_86_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_86_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_86_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_86_11]
  exact w14LaterGeometryArithmetic7045_86_12

private def cML_w14LaterGeometryArithmetic7045_87 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_w14LaterGeometryArithmetic7045_87 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021]
private theorem cMF_w14LaterGeometryArithmetic7045_87 : cFastB 63 63 29 262 63 63 = 1050 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_87 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_87 : buildCMid 63 63 29 262 (nmin (199 + 1) 63) 0 = cML_w14LaterGeometryArithmetic7045_87 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_87 : buildRInf 9 1050 200 1 = rIL_w14LaterGeometryArithmetic7045_87 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_87_0 : pluckerChunk 199 63 63 29 262 9 32 cML_w14LaterGeometryArithmetic7045_87 rIL_w14LaterGeometryArithmetic7045_87 1050 26 299 0 0 = (309267, 3658458) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_87_1 : pluckerChunk 199 63 63 29 262 9 32 cML_w14LaterGeometryArithmetic7045_87 rIL_w14LaterGeometryArithmetic7045_87 1050 26 273 309267 3658458 = (2129319, 29887368) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_87_2 : pluckerChunk 199 63 63 29 262 9 32 cML_w14LaterGeometryArithmetic7045_87 rIL_w14LaterGeometryArithmetic7045_87 1050 26 247 2129319 29887368 = (5930158, 104849362) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_87_3 : pluckerChunk 199 63 63 29 262 9 32 cML_w14LaterGeometryArithmetic7045_87 rIL_w14LaterGeometryArithmetic7045_87 1050 26 221 5930158 104849362 = (9460496, 242193749) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_87_4 : pluckerChunk 199 63 63 29 262 9 32 cML_w14LaterGeometryArithmetic7045_87 rIL_w14LaterGeometryArithmetic7045_87 1050 26 195 9460496 242193749 = (12293456, 424241524) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_87_5 : pluckerChunk 199 63 63 29 262 9 32 cML_w14LaterGeometryArithmetic7045_87 rIL_w14LaterGeometryArithmetic7045_87 1050 26 169 12293456 424241524 = (14416616, 615547119) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_87_6 : pluckerChunk 199 63 63 29 262 9 32 cML_w14LaterGeometryArithmetic7045_87 rIL_w14LaterGeometryArithmetic7045_87 1050 26 143 14416616 615547119 = (15829976, 779200934) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_87_7 : pluckerChunk 199 63 63 29 262 9 32 cML_w14LaterGeometryArithmetic7045_87 rIL_w14LaterGeometryArithmetic7045_87 1050 26 117 15829976 779200934 = (16539887, 879257791) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_87_8 : pluckerChunk 199 63 63 29 262 9 32 cML_w14LaterGeometryArithmetic7045_87 rIL_w14LaterGeometryArithmetic7045_87 1050 26 91 16539887 879257791 = (16702647, 906122880) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_87_9 : pluckerChunk 199 63 63 29 262 9 32 cML_w14LaterGeometryArithmetic7045_87 rIL_w14LaterGeometryArithmetic7045_87 1050 26 65 16702647 906122880 = (16703751, 906332899) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_87_10 : pluckerChunk 199 63 63 29 262 9 32 cML_w14LaterGeometryArithmetic7045_87 rIL_w14LaterGeometryArithmetic7045_87 1050 26 39 16703751 906332899 = (16703751, 906332899) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_87_11 : pluckerChunk 199 63 63 29 262 9 32 cML_w14LaterGeometryArithmetic7045_87 rIL_w14LaterGeometryArithmetic7045_87 1050 26 13 16703751 906332899 = (16703751, 906332899) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_87_12 : pluckerChunk 199 63 63 29 262 9 32 cML_w14LaterGeometryArithmetic7045_87 rIL_w14LaterGeometryArithmetic7045_87 1050 13 0 16703751 906332899 = (16703751, 906332899) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_87 : pluckerUGFast 199 63 63 29 262 9 = (16703751, 906332899) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_87 root_w14LaterGeometryArithmetic7045_87 cm_w14LaterGeometryArithmetic7045_87 rl_w14LaterGeometryArithmetic7045_87
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_87_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_87_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_87_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_87_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_87_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_87_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_87_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_87_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_87_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_87_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_87_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_87_11]
  exact w14LaterGeometryArithmetic7045_87_12

end Koala7000.MiddleBanks

end BundlePiece10

section BundlePiece11

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w14LaterGeometryArithmetic7045_88_0 : triRankChunk 140 59 59 27 70 122 0 = 470758 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_88_1 : triRankChunk 140 59 59 27 70 52 470758 = 3968573 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_88_2 : triRankChunk 140 59 59 27 52 0 3968573 = 6121675 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_88 : triRankFastB 140 191 59 59 27 = 6121675 := by
  apply triRankFastB_of_chunk
  rw [show 191 + 1 = 70 + 122 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_88_0]
  rw [show 122 = 70 + 52 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_88_1]
  exact w14LaterGeometryArithmetic7045_88_2

private def cML_w14LaterGeometryArithmetic7045_89 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_w14LaterGeometryArithmetic7045_89 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_w14LaterGeometryArithmetic7045_89 : cFastB 59 59 27 250 59 59 = 924 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_89 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_89 : buildCMid 59 59 27 250 (nmin (191 + 1) 59) 0 = cML_w14LaterGeometryArithmetic7045_89 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_89 : buildRInf 38 924 200 1 = rIL_w14LaterGeometryArithmetic7045_89 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_89_0 : pluckerChunk 191 59 59 27 250 38 30 cML_w14LaterGeometryArithmetic7045_89 rIL_w14LaterGeometryArithmetic7045_89 924 26 283 0 0 = (245294, 10016222) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_89_1 : pluckerChunk 191 59 59 27 250 38 30 cML_w14LaterGeometryArithmetic7045_89 rIL_w14LaterGeometryArithmetic7045_89 924 26 257 245294 10016222 = (1657458, 71361915) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_89_2 : pluckerChunk 191 59 59 27 250 38 30 cML_w14LaterGeometryArithmetic7045_89 rIL_w14LaterGeometryArithmetic7045_89 924 26 231 1657458 71361915 = (4231802, 205694672) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_89_3 : pluckerChunk 191 59 59 27 250 38 30 cML_w14LaterGeometryArithmetic7045_89 rIL_w14LaterGeometryArithmetic7045_89 924 26 205 4231802 205694672 = (6283280, 363573744) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_89_4 : pluckerChunk 191 59 59 27 250 38 30 cML_w14LaterGeometryArithmetic7045_89 rIL_w14LaterGeometryArithmetic7045_89 924 26 179 6283280 363573744 = (7710134, 510388048) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_89_5 : pluckerChunk 191 59 59 27 250 38 30 cML_w14LaterGeometryArithmetic7045_89 rIL_w14LaterGeometryArithmetic7045_89 924 26 153 7710134 510388048 = (8512369, 613657054) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_89_6 : pluckerChunk 191 59 59 27 250 38 30 cML_w14LaterGeometryArithmetic7045_89 rIL_w14LaterGeometryArithmetic7045_89 924 26 127 8512369 613657054 = (8734175, 647785786) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_89_7 : pluckerChunk 191 59 59 27 250 38 30 cML_w14LaterGeometryArithmetic7045_89 rIL_w14LaterGeometryArithmetic7045_89 924 26 101 8734175 647785786 = (8736041, 648122744) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_89_8 : pluckerChunk 191 59 59 27 250 38 30 cML_w14LaterGeometryArithmetic7045_89 rIL_w14LaterGeometryArithmetic7045_89 924 26 75 8736041 648122744 = (8736041, 648122744) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_89_9 : pluckerChunk 191 59 59 27 250 38 30 cML_w14LaterGeometryArithmetic7045_89 rIL_w14LaterGeometryArithmetic7045_89 924 26 49 8736041 648122744 = (8736041, 648122744) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_89_10 : pluckerChunk 191 59 59 27 250 38 30 cML_w14LaterGeometryArithmetic7045_89 rIL_w14LaterGeometryArithmetic7045_89 924 26 23 8736041 648122744 = (8736041, 648122744) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_89_11 : pluckerChunk 191 59 59 27 250 38 30 cML_w14LaterGeometryArithmetic7045_89 rIL_w14LaterGeometryArithmetic7045_89 924 23 0 8736041 648122744 = (8736041, 648122744) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_89 : pluckerUGFast 191 59 59 27 250 38 = (8736041, 648122744) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_89 root_w14LaterGeometryArithmetic7045_89 cm_w14LaterGeometryArithmetic7045_89 rl_w14LaterGeometryArithmetic7045_89
  rw [show 59 + 250 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_89_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_89_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_89_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_89_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_89_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_89_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_89_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_89_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_89_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_89_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_89_10]
  exact w14LaterGeometryArithmetic7045_89_11

private def cML_w14LaterGeometryArithmetic7045_90 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_w14LaterGeometryArithmetic7045_90 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917]
private theorem cMF_w14LaterGeometryArithmetic7045_90 : cFastB 59 59 27 250 59 59 = 924 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_90 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_90 : buildCMid 59 59 27 250 (nmin (191 + 1) 59) 0 = cML_w14LaterGeometryArithmetic7045_90 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_90 : buildRInf 13 924 200 1 = rIL_w14LaterGeometryArithmetic7045_90 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_90_0 : pluckerChunk 191 59 59 27 250 13 30 cML_w14LaterGeometryArithmetic7045_90 rIL_w14LaterGeometryArithmetic7045_90 924 26 283 0 0 = (288519, 4567422) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_90_1 : pluckerChunk 191 59 59 27 250 13 30 cML_w14LaterGeometryArithmetic7045_90 rIL_w14LaterGeometryArithmetic7045_90 924 26 257 288519 4567422 = (1976283, 35654640) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_90_2 : pluckerChunk 191 59 59 27 250 13 30 cML_w14LaterGeometryArithmetic7045_90 rIL_w14LaterGeometryArithmetic7045_90 924 26 231 1976283 35654640 = (5160174, 118387609) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_90_3 : pluckerChunk 191 59 59 27 250 13 30 cML_w14LaterGeometryArithmetic7045_90 rIL_w14LaterGeometryArithmetic7045_90 924 26 205 5160174 118387609 = (7877420, 251820135) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_90_4 : pluckerChunk 191 59 59 27 250 13 30 cML_w14LaterGeometryArithmetic7045_90 rIL_w14LaterGeometryArithmetic7045_90 924 26 179 7877420 251820135 = (9970420, 408789857) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_90_5 : pluckerChunk 191 59 59 27 250 13 30 cML_w14LaterGeometryArithmetic7045_90 rIL_w14LaterGeometryArithmetic7045_90 924 26 153 9970420 408789857 = (11438796, 556853955) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_90_6 : pluckerChunk 191 59 59 27 250 13 30 cML_w14LaterGeometryArithmetic7045_90 rIL_w14LaterGeometryArithmetic7045_90 924 26 127 11438796 556853955 = (12282564, 663533969) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_90_7 : pluckerChunk 191 59 59 27 250 13 30 cML_w14LaterGeometryArithmetic7045_90 rIL_w14LaterGeometryArithmetic7045_90 924 26 101 12282564 663533969 = (12549241, 703853249) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_90_8 : pluckerChunk 191 59 59 27 250 13 30 cML_w14LaterGeometryArithmetic7045_90 rIL_w14LaterGeometryArithmetic7045_90 924 26 75 12549241 703853249 = (12559216, 705597778) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_90_9 : pluckerChunk 191 59 59 27 250 13 30 cML_w14LaterGeometryArithmetic7045_90 rIL_w14LaterGeometryArithmetic7045_90 924 26 49 12559216 705597778 = (12559216, 705597778) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_90_10 : pluckerChunk 191 59 59 27 250 13 30 cML_w14LaterGeometryArithmetic7045_90 rIL_w14LaterGeometryArithmetic7045_90 924 26 23 12559216 705597778 = (12559216, 705597778) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_90_11 : pluckerChunk 191 59 59 27 250 13 30 cML_w14LaterGeometryArithmetic7045_90 rIL_w14LaterGeometryArithmetic7045_90 924 23 0 12559216 705597778 = (12559216, 705597778) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_90 : pluckerUGFast 191 59 59 27 250 13 = (12559216, 705597778) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_90 root_w14LaterGeometryArithmetic7045_90 cm_w14LaterGeometryArithmetic7045_90 rl_w14LaterGeometryArithmetic7045_90
  rw [show 59 + 250 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_90_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_90_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_90_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_90_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_90_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_90_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_90_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_90_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_90_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_90_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_90_10]
  exact w14LaterGeometryArithmetic7045_90_11

private def cML_w14LaterGeometryArithmetic7045_91 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_w14LaterGeometryArithmetic7045_91 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772]
private theorem cMF_w14LaterGeometryArithmetic7045_91 : cFastB 54 54 25 227 54 54 = 780 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_91 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_91 : buildCMid 54 54 25 227 (nmin (173 + 1) 54) 0 = cML_w14LaterGeometryArithmetic7045_91 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_91 : buildRInf 23 780 200 1 = rIL_w14LaterGeometryArithmetic7045_91 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_91_0 : pluckerChunk 173 54 54 25 227 23 27 cML_w14LaterGeometryArithmetic7045_91 rIL_w14LaterGeometryArithmetic7045_91 780 26 255 0 0 = (240107, 6202916) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_91_1 : pluckerChunk 173 54 54 25 227 23 27 cML_w14LaterGeometryArithmetic7045_91 rIL_w14LaterGeometryArithmetic7045_91 780 26 229 240107 6202916 = (1619199, 45429954) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_91_2 : pluckerChunk 173 54 54 25 227 23 27 cML_w14LaterGeometryArithmetic7045_91 rIL_w14LaterGeometryArithmetic7045_91 780 26 203 1619199 45429954 = (3772333, 132179749) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_91_3 : pluckerChunk 173 54 54 25 227 23 27 cML_w14LaterGeometryArithmetic7045_91 rIL_w14LaterGeometryArithmetic7045_91 780 26 177 3772333 132179749 = (5408097, 240269055) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_91_4 : pluckerChunk 173 54 54 25 227 23 27 cML_w14LaterGeometryArithmetic7045_91 rIL_w14LaterGeometryArithmetic7045_91 780 26 151 5408097 240269055 = (6516581, 342198649) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_91_5 : pluckerChunk 173 54 54 25 227 23 27 cML_w14LaterGeometryArithmetic7045_91 rIL_w14LaterGeometryArithmetic7045_91 780 26 125 6516581 342198649 = (7097866, 410558357) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_91_6 : pluckerChunk 173 54 54 25 227 23 27 cML_w14LaterGeometryArithmetic7045_91 rIL_w14LaterGeometryArithmetic7045_91 780 26 99 7097866 410558357 = (7217035, 427456058) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_91_7 : pluckerChunk 173 54 54 25 227 23 27 cML_w14LaterGeometryArithmetic7045_91 rIL_w14LaterGeometryArithmetic7045_91 780 26 73 7217035 427456058 = (7217043, 427457431) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_91_8 : pluckerChunk 173 54 54 25 227 23 27 cML_w14LaterGeometryArithmetic7045_91 rIL_w14LaterGeometryArithmetic7045_91 780 26 47 7217043 427457431 = (7217043, 427457431) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_91_9 : pluckerChunk 173 54 54 25 227 23 27 cML_w14LaterGeometryArithmetic7045_91 rIL_w14LaterGeometryArithmetic7045_91 780 26 21 7217043 427457431 = (7217043, 427457431) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_91_10 : pluckerChunk 173 54 54 25 227 23 27 cML_w14LaterGeometryArithmetic7045_91 rIL_w14LaterGeometryArithmetic7045_91 780 21 0 7217043 427457431 = (7217043, 427457431) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_91 : pluckerUGFast 173 54 54 25 227 23 = (7217043, 427457431) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_91 root_w14LaterGeometryArithmetic7045_91 cm_w14LaterGeometryArithmetic7045_91 rl_w14LaterGeometryArithmetic7045_91
  rw [show 54 + 227 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_91_0]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_91_1]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_91_2]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_91_3]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_91_4]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_91_5]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_91_6]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_91_7]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_91_8]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_91_9]
  exact w14LaterGeometryArithmetic7045_91_10

private theorem w14LaterGeometryArithmetic7045_92_0 : triRankChunk 135 57 57 26 70 115 0 = 463879 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_92_1 : triRankChunk 135 57 57 26 70 45 463879 = 3818966 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_92_2 : triRankChunk 135 57 57 26 45 0 3818966 = 5321541 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_92 : triRankFastB 135 184 57 57 26 = 5321541 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_92_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_92_1]
  exact w14LaterGeometryArithmetic7045_92_2

private def cML_w14LaterGeometryArithmetic7045_93 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_w14LaterGeometryArithmetic7045_93 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831]
private theorem cMF_w14LaterGeometryArithmetic7045_93 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_93 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_93 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_w14LaterGeometryArithmetic7045_93 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_93 : buildRInf 25 864 200 1 = rIL_w14LaterGeometryArithmetic7045_93 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_93_0 : pluckerChunk 184 57 57 26 241 25 29 cML_w14LaterGeometryArithmetic7045_93 rIL_w14LaterGeometryArithmetic7045_93 864 26 272 0 0 = (255668, 7115940) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_93_1 : pluckerChunk 184 57 57 26 241 25 29 cML_w14LaterGeometryArithmetic7045_93 rIL_w14LaterGeometryArithmetic7045_93 864 26 246 255668 7115940 = (1733976, 52108179) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_93_2 : pluckerChunk 184 57 57 26 241 25 29 cML_w14LaterGeometryArithmetic7045_93 rIL_w14LaterGeometryArithmetic7045_93 864 26 220 1733976 52108179 = (4301301, 155541814) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_93_3 : pluckerChunk 184 57 57 26 241 25 29 cML_w14LaterGeometryArithmetic7045_93 rIL_w14LaterGeometryArithmetic7045_93 864 26 194 4301301 155541814 = (6340013, 289202432) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_93_4 : pluckerChunk 184 57 57 26 241 25 29 cML_w14LaterGeometryArithmetic7045_93 rIL_w14LaterGeometryArithmetic7045_93 864 26 168 6340013 289202432 = (7794661, 422284394) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_93_5 : pluckerChunk 184 57 57 26 241 25 29 cML_w14LaterGeometryArithmetic7045_93 rIL_w14LaterGeometryArithmetic7045_93 864 26 142 7794661 422284394 = (8665245, 524416366) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_93_6 : pluckerChunk 184 57 57 26 241 25 29 cML_w14LaterGeometryArithmetic7045_93 rIL_w14LaterGeometryArithmetic7045_93 864 26 116 8665245 524416366 = (8969255, 567762575) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_93_7 : pluckerChunk 184 57 57 26 241 25 29 cML_w14LaterGeometryArithmetic7045_93 rIL_w14LaterGeometryArithmetic7045_93 864 26 90 8969255 567762575 = (8980472, 569638193) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_93_8 : pluckerChunk 184 57 57 26 241 25 29 cML_w14LaterGeometryArithmetic7045_93 rIL_w14LaterGeometryArithmetic7045_93 864 26 64 8980472 569638193 = (8980472, 569638193) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_93_9 : pluckerChunk 184 57 57 26 241 25 29 cML_w14LaterGeometryArithmetic7045_93 rIL_w14LaterGeometryArithmetic7045_93 864 26 38 8980472 569638193 = (8980472, 569638193) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_93_10 : pluckerChunk 184 57 57 26 241 25 29 cML_w14LaterGeometryArithmetic7045_93 rIL_w14LaterGeometryArithmetic7045_93 864 26 12 8980472 569638193 = (8980472, 569638193) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_93_11 : pluckerChunk 184 57 57 26 241 25 29 cML_w14LaterGeometryArithmetic7045_93 rIL_w14LaterGeometryArithmetic7045_93 864 12 0 8980472 569638193 = (8980472, 569638193) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_93 : pluckerUGFast 184 57 57 26 241 25 = (8980472, 569638193) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_93 root_w14LaterGeometryArithmetic7045_93 cm_w14LaterGeometryArithmetic7045_93 rl_w14LaterGeometryArithmetic7045_93
  rw [show 57 + 241 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_93_0]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_93_1]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_93_2]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_93_3]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_93_4]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_93_5]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_93_6]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_93_7]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_93_8]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_93_9]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_93_10]
  exact w14LaterGeometryArithmetic7045_93_11

private def cML_w14LaterGeometryArithmetic7045_94 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_w14LaterGeometryArithmetic7045_94 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828]
private theorem cMF_w14LaterGeometryArithmetic7045_94 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_94 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_94 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_w14LaterGeometryArithmetic7045_94 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_94 : buildRInf 21 864 200 1 = rIL_w14LaterGeometryArithmetic7045_94 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_94_0 : pluckerChunk 184 57 57 26 241 21 29 cML_w14LaterGeometryArithmetic7045_94 rIL_w14LaterGeometryArithmetic7045_94 864 26 272 0 0 = (262584, 6257964) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_94_1 : pluckerChunk 184 57 57 26 241 21 29 cML_w14LaterGeometryArithmetic7045_94 rIL_w14LaterGeometryArithmetic7045_94 864 26 246 262584 6257964 = (1784988, 46497039) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_94_2 : pluckerChunk 184 57 57 26 241 21 29 cML_w14LaterGeometryArithmetic7045_94 rIL_w14LaterGeometryArithmetic7045_94 864 26 220 1784988 46497039 = (4445214, 142477072) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_94_3 : pluckerChunk 184 57 57 26 241 21 29 cML_w14LaterGeometryArithmetic7045_94 rIL_w14LaterGeometryArithmetic7045_94 864 26 194 4445214 142477072 = (6581062, 273228576) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_94_4 : pluckerChunk 184 57 57 26 241 21 29 cML_w14LaterGeometryArithmetic7045_94 rIL_w14LaterGeometryArithmetic7045_94 864 26 168 6581062 273228576 = (8132846, 408452496) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_94_5 : pluckerChunk 184 57 57 26 241 21 29 cML_w14LaterGeometryArithmetic7045_94 rIL_w14LaterGeometryArithmetic7045_94 864 26 142 8132846 408452496 = (9100566, 517777504) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_94_6 : pluckerChunk 184 57 57 26 241 21 29 cML_w14LaterGeometryArithmetic7045_94 rIL_w14LaterGeometryArithmetic7045_94 864 26 116 9100566 517777504 = (9492367, 571980311) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_94_7 : pluckerChunk 184 57 57 26 241 21 29 cML_w14LaterGeometryArithmetic7045_94 rIL_w14LaterGeometryArithmetic7045_94 864 26 90 9492367 571980311 = (9522438, 576860258) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_94_8 : pluckerChunk 184 57 57 26 241 21 29 cML_w14LaterGeometryArithmetic7045_94 rIL_w14LaterGeometryArithmetic7045_94 864 26 64 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_94_9 : pluckerChunk 184 57 57 26 241 21 29 cML_w14LaterGeometryArithmetic7045_94 rIL_w14LaterGeometryArithmetic7045_94 864 26 38 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_94_10 : pluckerChunk 184 57 57 26 241 21 29 cML_w14LaterGeometryArithmetic7045_94 rIL_w14LaterGeometryArithmetic7045_94 864 26 12 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_94_11 : pluckerChunk 184 57 57 26 241 21 29 cML_w14LaterGeometryArithmetic7045_94 rIL_w14LaterGeometryArithmetic7045_94 864 12 0 9522438 576860258 = (9522438, 576860258) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_94 : pluckerUGFast 184 57 57 26 241 21 = (9522438, 576860258) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_94 root_w14LaterGeometryArithmetic7045_94 cm_w14LaterGeometryArithmetic7045_94 rl_w14LaterGeometryArithmetic7045_94
  rw [show 57 + 241 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_94_0]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_94_1]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_94_2]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_94_3]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_94_4]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_94_5]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_94_6]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_94_7]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_94_8]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_94_9]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_94_10]
  exact w14LaterGeometryArithmetic7045_94_11

private theorem w14LaterGeometryArithmetic7045_95_0 : triRankChunk 138 58 58 23 70 119 0 = 452072 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_95_1 : triRankChunk 138 58 58 23 70 49 452072 = 3770340 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_95_2 : triRankChunk 138 58 58 23 49 0 3770340 = 5571375 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_95 : triRankFastB 138 188 58 58 23 = 5571375 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 70 + 119 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_95_0]
  rw [show 119 = 70 + 49 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_95_1]
  exact w14LaterGeometryArithmetic7045_95_2

end Koala7000.MiddleBanks

end BundlePiece11

section BundlePiece12

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w14LaterGeometryArithmetic7045_96 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_w14LaterGeometryArithmetic7045_96 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853]
private theorem cMF_w14LaterGeometryArithmetic7045_96 : cFastB 58 58 23 246 58 58 = 864 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_96 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_96 : buildCMid 58 58 23 246 (nmin (188 + 1) 58) 0 = cML_w14LaterGeometryArithmetic7045_96 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_96 : buildRInf 23 864 200 1 = rIL_w14LaterGeometryArithmetic7045_96 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_96_0 : pluckerChunk 188 58 58 23 246 23 29 cML_w14LaterGeometryArithmetic7045_96 rIL_w14LaterGeometryArithmetic7045_96 864 26 278 0 0 = (266042, 6872396) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_96_1 : pluckerChunk 188 58 58 23 246 23 29 cML_w14LaterGeometryArithmetic7045_96 rIL_w14LaterGeometryArithmetic7045_96 864 26 252 266042 6872396 = (1808568, 50748811) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_96_2 : pluckerChunk 188 58 58 23 246 23 29 cML_w14LaterGeometryArithmetic7045_96 rIL_w14LaterGeometryArithmetic7045_96 864 26 226 1808568 50748811 = (4495478, 152801762) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_96_3 : pluckerChunk 188 58 58 23 246 23 29 cML_w14LaterGeometryArithmetic7045_96 rIL_w14LaterGeometryArithmetic7045_96 864 26 200 4495478 152801762 = (6671860, 289878650) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_96_4 : pluckerChunk 188 58 58 23 246 23 29 cML_w14LaterGeometryArithmetic7045_96 rIL_w14LaterGeometryArithmetic7045_96 864 26 174 6671860 289878650 = (8264178, 431491498) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_96_5 : pluckerChunk 188 58 58 23 246 23 29 cML_w14LaterGeometryArithmetic7045_96 rIL_w14LaterGeometryArithmetic7045_96 864 26 148 8264178 431491498 = (9272432, 547268978) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_96_6 : pluckerChunk 188 58 58 23 246 23 29 cML_w14LaterGeometryArithmetic7045_96 rIL_w14LaterGeometryArithmetic7045_96 864 26 122 9272432 547268978 = (9701842, 607572537) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_96_7 : pluckerChunk 188 58 58 23 246 23 29 cML_w14LaterGeometryArithmetic7045_96 rIL_w14LaterGeometryArithmetic7045_96 864 26 96 9701842 607572537 = (9741222, 614056237) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_96_8 : pluckerChunk 188 58 58 23 246 23 29 cML_w14LaterGeometryArithmetic7045_96 rIL_w14LaterGeometryArithmetic7045_96 864 26 70 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_96_9 : pluckerChunk 188 58 58 23 246 23 29 cML_w14LaterGeometryArithmetic7045_96 rIL_w14LaterGeometryArithmetic7045_96 864 26 44 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_96_10 : pluckerChunk 188 58 58 23 246 23 29 cML_w14LaterGeometryArithmetic7045_96 rIL_w14LaterGeometryArithmetic7045_96 864 26 18 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_96_11 : pluckerChunk 188 58 58 23 246 23 29 cML_w14LaterGeometryArithmetic7045_96 rIL_w14LaterGeometryArithmetic7045_96 864 18 0 9741222 614056237 = (9741222, 614056237) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_96 : pluckerUGFast 188 58 58 23 246 23 = (9741222, 614056237) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_96 root_w14LaterGeometryArithmetic7045_96 cm_w14LaterGeometryArithmetic7045_96 rl_w14LaterGeometryArithmetic7045_96
  rw [show 58 + 246 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_96_0]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_96_1]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_96_2]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_96_3]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_96_4]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_96_5]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_96_6]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_96_7]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_96_8]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_96_9]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_96_10]
  exact w14LaterGeometryArithmetic7045_96_11

private theorem w14LaterGeometryArithmetic7045_97_0 : triRankChunk 129 53 53 20 70 107 0 = 391373 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_97_1 : triRankChunk 129 53 53 20 70 37 391373 = 3208436 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_97_2 : triRankChunk 129 53 53 20 37 0 3208436 = 4060731 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_97 : triRankFastB 129 176 53 53 20 = 4060731 := by
  apply triRankFastB_of_chunk
  rw [show 176 + 1 = 70 + 107 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_97_0]
  rw [show 107 = 70 + 37 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_97_1]
  exact w14LaterGeometryArithmetic7045_97_2

private def cML_w14LaterGeometryArithmetic7045_98 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 462, 483, 504, 524, 543, 561, 578, 594, 609, 623, 636, 648, 659, 669, 678, 686, 693, 699, 704, 708, 711, 713]
private def rIL_w14LaterGeometryArithmetic7045_98 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685]
private theorem cMF_w14LaterGeometryArithmetic7045_98 : cFastB 53 53 20 229 53 53 = 714 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_98 : Nat.sqrt 714 = 26 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_98 : buildCMid 53 53 20 229 (nmin (176 + 1) 53) 0 = cML_w14LaterGeometryArithmetic7045_98 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_98 : buildRInf 22 714 200 1 = rIL_w14LaterGeometryArithmetic7045_98 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_98_0 : pluckerChunk 176 53 53 20 229 22 26 cML_w14LaterGeometryArithmetic7045_98 rIL_w14LaterGeometryArithmetic7045_98 714 26 256 0 0 = (247023, 6134421) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_98_1 : pluckerChunk 176 53 53 20 229 22 26 cML_w14LaterGeometryArithmetic7045_98 rIL_w14LaterGeometryArithmetic7045_98 714 26 230 247023 6134421 = (1653125, 44903662) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_98_2 : pluckerChunk 176 53 53 20 229 22 26 cML_w14LaterGeometryArithmetic7045_98 rIL_w14LaterGeometryArithmetic7045_98 714 26 204 1653125 44903662 = (3687008, 127642291) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_98_3 : pluckerChunk 176 53 53 20 229 22 26 cML_w14LaterGeometryArithmetic7045_98 rIL_w14LaterGeometryArithmetic7045_98 714 26 178 3687008 127642291 = (5241210, 231100620) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_98_4 : pluckerChunk 176 53 53 20 229 22 26 cML_w14LaterGeometryArithmetic7045_98 rIL_w14LaterGeometryArithmetic7045_98 714 26 152 5241210 231100620 = (6312748, 330187257) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_98_5 : pluckerChunk 176 53 53 20 229 22 26 cML_w14LaterGeometryArithmetic7045_98 rIL_w14LaterGeometryArithmetic7045_98 714 26 126 6312748 330187257 = (6901623, 399803344) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_98_6 : pluckerChunk 176 53 53 20 229 22 26 cML_w14LaterGeometryArithmetic7045_98 rIL_w14LaterGeometryArithmetic7045_98 714 26 100 6901623 399803344 = (7046213, 420454717) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_98_7 : pluckerChunk 176 53 53 20 229 22 26 cML_w14LaterGeometryArithmetic7045_98 rIL_w14LaterGeometryArithmetic7045_98 714 26 74 7046213 420454717 = (7046538, 420509915) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_98_8 : pluckerChunk 176 53 53 20 229 22 26 cML_w14LaterGeometryArithmetic7045_98 rIL_w14LaterGeometryArithmetic7045_98 714 26 48 7046538 420509915 = (7046538, 420509915) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_98_9 : pluckerChunk 176 53 53 20 229 22 26 cML_w14LaterGeometryArithmetic7045_98 rIL_w14LaterGeometryArithmetic7045_98 714 26 22 7046538 420509915 = (7046538, 420509915) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_98_10 : pluckerChunk 176 53 53 20 229 22 26 cML_w14LaterGeometryArithmetic7045_98 rIL_w14LaterGeometryArithmetic7045_98 714 22 0 7046538 420509915 = (7046538, 420509915) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_98 : pluckerUGFast 176 53 53 20 229 22 = (7046538, 420509915) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_98 root_w14LaterGeometryArithmetic7045_98 cm_w14LaterGeometryArithmetic7045_98 rl_w14LaterGeometryArithmetic7045_98
  rw [show 53 + 229 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_98_0]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_98_1]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_98_2]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_98_3]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_98_4]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_98_5]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_98_6]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_98_7]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_98_8]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_98_9]
  exact w14LaterGeometryArithmetic7045_98_10

private def cML_w14LaterGeometryArithmetic7045_99 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 462, 483, 504, 524, 543, 561, 578, 594, 609, 623, 636, 648, 659, 669, 678, 686, 693, 699, 704, 708, 711, 713]
private def rIL_w14LaterGeometryArithmetic7045_99 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702]
private theorem cMF_w14LaterGeometryArithmetic7045_99 : cFastB 53 53 20 229 53 53 = 714 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_99 : Nat.sqrt 714 = 26 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_99 : buildCMid 53 53 20 229 (nmin (176 + 1) 53) 0 = cML_w14LaterGeometryArithmetic7045_99 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_99 : buildRInf 20 714 200 1 = rIL_w14LaterGeometryArithmetic7045_99 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_99_0 : pluckerChunk 176 53 53 20 229 20 26 cML_w14LaterGeometryArithmetic7045_99 rIL_w14LaterGeometryArithmetic7045_99 714 26 256 0 0 = (250481, 5719265) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_99_1 : pluckerChunk 176 53 53 20 229 20 26 cML_w14LaterGeometryArithmetic7045_99 rIL_w14LaterGeometryArithmetic7045_99 714 26 230 250481 5719265 = (1678381, 42230790) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_99_2 : pluckerChunk 176 53 53 20 229 20 26 cML_w14LaterGeometryArithmetic7045_99 rIL_w14LaterGeometryArithmetic7045_99 714 26 204 1678381 42230790 = (3751684, 122165462) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_99_3 : pluckerChunk 176 53 53 20 229 20 26 cML_w14LaterGeometryArithmetic7045_99 rIL_w14LaterGeometryArithmetic7045_99 714 26 178 3751684 122165462 = (5345926, 224837317) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_99_4 : pluckerChunk 176 53 53 20 229 20 26 cML_w14LaterGeometryArithmetic7045_99 rIL_w14LaterGeometryArithmetic7045_99 714 26 152 5345926 224837317 = (6457504, 325219560) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_99_5 : pluckerChunk 176 53 53 20 229 20 26 cML_w14LaterGeometryArithmetic7045_99 rIL_w14LaterGeometryArithmetic7045_99 714 26 126 6457504 325219560 = (7086418, 398213537) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_99_6 : pluckerChunk 176 53 53 20 229 20 26 cML_w14LaterGeometryArithmetic7045_99 rIL_w14LaterGeometryArithmetic7045_99 714 26 100 7086418 398213537 = (7261194, 422831004) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_99_7 : pluckerChunk 176 53 53 20 229 20 26 cML_w14LaterGeometryArithmetic7045_99 rIL_w14LaterGeometryArithmetic7045_99 714 26 74 7261194 422831004 = (7262695, 423080784) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_99_8 : pluckerChunk 176 53 53 20 229 20 26 cML_w14LaterGeometryArithmetic7045_99 rIL_w14LaterGeometryArithmetic7045_99 714 26 48 7262695 423080784 = (7262695, 423080784) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_99_9 : pluckerChunk 176 53 53 20 229 20 26 cML_w14LaterGeometryArithmetic7045_99 rIL_w14LaterGeometryArithmetic7045_99 714 26 22 7262695 423080784 = (7262695, 423080784) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_99_10 : pluckerChunk 176 53 53 20 229 20 26 cML_w14LaterGeometryArithmetic7045_99 rIL_w14LaterGeometryArithmetic7045_99 714 22 0 7262695 423080784 = (7262695, 423080784) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_99 : pluckerUGFast 176 53 53 20 229 20 = (7262695, 423080784) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_99 root_w14LaterGeometryArithmetic7045_99 cm_w14LaterGeometryArithmetic7045_99 rl_w14LaterGeometryArithmetic7045_99
  rw [show 53 + 229 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_99_0]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_99_1]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_99_2]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_99_3]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_99_4]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_99_5]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_99_6]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_99_7]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_99_8]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_99_9]
  exact w14LaterGeometryArithmetic7045_99_10

private theorem w14LaterGeometryArithmetic7045_100_0 : triRankChunk 118 49 49 19 70 92 0 = 380994 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_100_1 : triRankChunk 118 49 49 19 70 22 380994 = 2735946 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_100_2 : triRankChunk 118 49 49 19 22 0 2735946 = 2942511 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_100 : triRankFastB 118 161 49 49 19 = 2942511 := by
  apply triRankFastB_of_chunk
  rw [show 161 + 1 = 70 + 92 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_100_0]
  rw [show 92 = 70 + 22 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_100_1]
  exact w14LaterGeometryArithmetic7045_100_2

private def cML_w14LaterGeometryArithmetic7045_101 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 449, 467, 484, 500, 515, 529, 542, 554, 565, 575, 584, 592, 599, 605, 610, 614, 617, 619]
private def rIL_w14LaterGeometryArithmetic7045_101 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597]
private theorem cMF_w14LaterGeometryArithmetic7045_101 : cFastB 49 49 19 210 49 49 = 620 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_101 : Nat.sqrt 620 = 24 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_101 : buildCMid 49 49 19 210 (nmin (161 + 1) 49) 0 = cML_w14LaterGeometryArithmetic7045_101 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_101 : buildRInf 17 620 200 1 = rIL_w14LaterGeometryArithmetic7045_101 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_101_0 : pluckerChunk 161 49 49 19 210 17 24 cML_w14LaterGeometryArithmetic7045_101 rIL_w14LaterGeometryArithmetic7045_101 620 26 233 0 0 = (229733, 4556726) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_101_1 : pluckerChunk 161 49 49 19 210 17 24 cML_w14LaterGeometryArithmetic7045_101 rIL_w14LaterGeometryArithmetic7045_101 620 26 207 229733 4556726 = (1509817, 33698463) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_101_2 : pluckerChunk 161 49 49 19 210 17 24 cML_w14LaterGeometryArithmetic7045_101 rIL_w14LaterGeometryArithmetic7045_101 620 26 181 1509817 33698463 = (3099552, 95097625) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_101_3 : pluckerChunk 161 49 49 19 210 17 24 cML_w14LaterGeometryArithmetic7045_101 rIL_w14LaterGeometryArithmetic7045_101 620 26 155 3099552 95097625 = (4270566, 170621879) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_101_4 : pluckerChunk 161 49 49 19 210 17 24 cML_w14LaterGeometryArithmetic7045_101 rIL_w14LaterGeometryArithmetic7045_101 620 26 129 4270566 170621879 = (5022460, 238512741) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_101_5 : pluckerChunk 161 49 49 19 210 17 24 cML_w14LaterGeometryArithmetic7045_101 rIL_w14LaterGeometryArithmetic7045_101 620 26 103 5022460 238512741 = (5356530, 277128558) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_101_6 : pluckerChunk 161 49 49 19 210 17 24 cML_w14LaterGeometryArithmetic7045_101 rIL_w14LaterGeometryArithmetic7045_101 620 26 77 5356530 277128558 = (5389720, 281735430) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_101_7 : pluckerChunk 161 49 49 19 210 17 24 cML_w14LaterGeometryArithmetic7045_101 rIL_w14LaterGeometryArithmetic7045_101 620 26 51 5389720 281735430 = (5389720, 281735430) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_101_8 : pluckerChunk 161 49 49 19 210 17 24 cML_w14LaterGeometryArithmetic7045_101 rIL_w14LaterGeometryArithmetic7045_101 620 26 25 5389720 281735430 = (5389720, 281735430) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_101_9 : pluckerChunk 161 49 49 19 210 17 24 cML_w14LaterGeometryArithmetic7045_101 rIL_w14LaterGeometryArithmetic7045_101 620 25 0 5389720 281735430 = (5389720, 281735430) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_101 : pluckerUGFast 161 49 49 19 210 17 = (5389720, 281735430) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_101 root_w14LaterGeometryArithmetic7045_101 cm_w14LaterGeometryArithmetic7045_101 rl_w14LaterGeometryArithmetic7045_101
  rw [show 49 + 210 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_101_0]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_101_1]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_101_2]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_101_3]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_101_4]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_101_5]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_101_6]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_101_7]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_101_8]
  exact w14LaterGeometryArithmetic7045_101_9

private def cML_w14LaterGeometryArithmetic7045_102 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 449, 467, 484, 500, 515, 529, 542, 554, 565, 575, 584, 592, 599, 605, 610, 614, 617, 619]
private def rIL_w14LaterGeometryArithmetic7045_102 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586]
private theorem cMF_w14LaterGeometryArithmetic7045_102 : cFastB 49 49 19 210 49 49 = 620 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_102 : Nat.sqrt 620 = 24 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_102 : buildCMid 49 49 19 210 (nmin (161 + 1) 49) 0 = cML_w14LaterGeometryArithmetic7045_102 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_102 : buildRInf 19 620 200 1 = rIL_w14LaterGeometryArithmetic7045_102 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_102_0 : pluckerChunk 161 49 49 19 210 19 24 cML_w14LaterGeometryArithmetic7045_102 rIL_w14LaterGeometryArithmetic7045_102 620 26 233 0 0 = (226275, 4940760) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_102_1 : pluckerChunk 161 49 49 19 210 19 24 cML_w14LaterGeometryArithmetic7045_102 rIL_w14LaterGeometryArithmetic7045_102 620 26 207 226275 4940760 = (1484770, 36118526) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_102_2 : pluckerChunk 161 49 49 19 210 19 24 cML_w14LaterGeometryArithmetic7045_102 rIL_w14LaterGeometryArithmetic7045_102 620 26 181 1484770 36118526 = (3038821, 99587506) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_102_3 : pluckerChunk 161 49 49 19 210 19 24 cML_w14LaterGeometryArithmetic7045_102 rIL_w14LaterGeometryArithmetic7045_102 620 26 155 3038821 99587506 = (4173851, 175337596) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_102_4 : pluckerChunk 161 49 49 19 210 19 24 cML_w14LaterGeometryArithmetic7045_102 rIL_w14LaterGeometryArithmetic7045_102 620 26 129 4173851 175337596 = (4889761, 241583126) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_102_5 : pluckerChunk 161 49 49 19 210 19 24 cML_w14LaterGeometryArithmetic7045_102 rIL_w14LaterGeometryArithmetic7045_102 620 26 103 4889761 241583126 = (5188952, 276818451) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_102_6 : pluckerChunk 161 49 49 19 210 19 24 cML_w14LaterGeometryArithmetic7045_102 rIL_w14LaterGeometryArithmetic7045_102 620 26 77 5188952 276818451 = (5211001, 279928887) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_102_7 : pluckerChunk 161 49 49 19 210 19 24 cML_w14LaterGeometryArithmetic7045_102 rIL_w14LaterGeometryArithmetic7045_102 620 26 51 5211001 279928887 = (5211001, 279928887) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_102_8 : pluckerChunk 161 49 49 19 210 19 24 cML_w14LaterGeometryArithmetic7045_102 rIL_w14LaterGeometryArithmetic7045_102 620 26 25 5211001 279928887 = (5211001, 279928887) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_102_9 : pluckerChunk 161 49 49 19 210 19 24 cML_w14LaterGeometryArithmetic7045_102 rIL_w14LaterGeometryArithmetic7045_102 620 25 0 5211001 279928887 = (5211001, 279928887) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_102 : pluckerUGFast 161 49 49 19 210 19 = (5211001, 279928887) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_102 root_w14LaterGeometryArithmetic7045_102 cm_w14LaterGeometryArithmetic7045_102 rl_w14LaterGeometryArithmetic7045_102
  rw [show 49 + 210 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_102_0]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_102_1]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_102_2]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_102_3]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_102_4]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_102_5]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_102_6]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_102_7]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_102_8]
  exact w14LaterGeometryArithmetic7045_102_9

private theorem w14LaterGeometryArithmetic7045_103_0 : triRankChunk 113 46 46 17 70 85 0 = 347574 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_103_1 : triRankChunk 113 46 46 17 70 15 347574 = 2299403 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_103_2 : triRankChunk 113 46 46 17 15 0 2299403 = 2369103 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_103 : triRankFastB 113 154 46 46 17 = 2369103 := by
  apply triRankFastB_of_chunk
  rw [show 154 + 1 = 70 + 85 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_103_0]
  rw [show 85 = 70 + 15 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_103_1]
  exact w14LaterGeometryArithmetic7045_103_2

end Koala7000.MiddleBanks

end BundlePiece12

section BundlePiece13

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w14LaterGeometryArithmetic7045_104 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537, 539]
private def rIL_w14LaterGeometryArithmetic7045_104 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510]
private theorem cMF_w14LaterGeometryArithmetic7045_104 : cFastB 46 46 17 200 46 46 = 540 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_104 : Nat.sqrt 540 = 23 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_104 : buildCMid 46 46 17 200 (nmin (154 + 1) 46) 0 = cML_w14LaterGeometryArithmetic7045_104 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_104 : buildRInf 15 540 200 1 = rIL_w14LaterGeometryArithmetic7045_104 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_104_0 : pluckerChunk 154 46 46 17 200 15 23 cML_w14LaterGeometryArithmetic7045_104 rIL_w14LaterGeometryArithmetic7045_104 540 26 220 0 0 = (221088, 3943260) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_104_1 : pluckerChunk 154 46 46 17 200 15 23 cML_w14LaterGeometryArithmetic7045_104 rIL_w14LaterGeometryArithmetic7045_104 540 26 194 221088 3943260 = (1394344, 28987903) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_104_2 : pluckerChunk 154 46 46 17 200 15 23 cML_w14LaterGeometryArithmetic7045_104 rIL_w14LaterGeometryArithmetic7045_104 540 26 168 1394344 28987903 = (2692272, 79921221) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_104_3 : pluckerChunk 154 46 46 17 200 15 23 cML_w14LaterGeometryArithmetic7045_104 rIL_w14LaterGeometryArithmetic7045_104 540 26 142 2692272 79921221 = (3625282, 140666581) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_104_4 : pluckerChunk 154 46 46 17 200 15 23 cML_w14LaterGeometryArithmetic7045_104 rIL_w14LaterGeometryArithmetic7045_104 540 26 116 3625282 140666581 = (4193252, 192252141) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_104_5 : pluckerChunk 154 46 46 17 200 15 23 cML_w14LaterGeometryArithmetic7045_104 rIL_w14LaterGeometryArithmetic7045_104 540 26 90 4193252 192252141 = (4401402, 216325074) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_104_6 : pluckerChunk 154 46 46 17 200 15 23 cML_w14LaterGeometryArithmetic7045_104 rIL_w14LaterGeometryArithmetic7045_104 540 26 64 4401402 216325074 = (4409562, 217457882) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_104_7 : pluckerChunk 154 46 46 17 200 15 23 cML_w14LaterGeometryArithmetic7045_104 rIL_w14LaterGeometryArithmetic7045_104 540 26 38 4409562 217457882 = (4409562, 217457882) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_104_8 : pluckerChunk 154 46 46 17 200 15 23 cML_w14LaterGeometryArithmetic7045_104 rIL_w14LaterGeometryArithmetic7045_104 540 26 12 4409562 217457882 = (4409562, 217457882) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_104_9 : pluckerChunk 154 46 46 17 200 15 23 cML_w14LaterGeometryArithmetic7045_104 rIL_w14LaterGeometryArithmetic7045_104 540 12 0 4409562 217457882 = (4409562, 217457882) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_104 : pluckerUGFast 154 46 46 17 200 15 = (4409562, 217457882) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_104 root_w14LaterGeometryArithmetic7045_104 cm_w14LaterGeometryArithmetic7045_104 rl_w14LaterGeometryArithmetic7045_104
  rw [show 46 + 200 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_104_0]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_104_1]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_104_2]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_104_3]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_104_4]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_104_5]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_104_6]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_104_7]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_104_8]
  exact w14LaterGeometryArithmetic7045_104_9

private def cML_w14LaterGeometryArithmetic7045_105 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537, 539]
private def rIL_w14LaterGeometryArithmetic7045_105 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533]
private theorem cMF_w14LaterGeometryArithmetic7045_105 : cFastB 46 46 17 200 46 46 = 540 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_105 : Nat.sqrt 540 = 23 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_105 : buildCMid 46 46 17 200 (nmin (154 + 1) 46) 0 = cML_w14LaterGeometryArithmetic7045_105 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_105 : buildRInf 17 540 200 1 = rIL_w14LaterGeometryArithmetic7045_105 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_105_0 : pluckerChunk 154 46 46 17 200 17 23 cML_w14LaterGeometryArithmetic7045_105 rIL_w14LaterGeometryArithmetic7045_105 540 26 220 0 0 = (217630, 4316920) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_105_1 : pluckerChunk 154 46 46 17 200 17 23 cML_w14LaterGeometryArithmetic7045_105 rIL_w14LaterGeometryArithmetic7045_105 540 26 194 217630 4316920 = (1369969, 31253495) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_105_2 : pluckerChunk 154 46 46 17 200 17 23 cML_w14LaterGeometryArithmetic7045_105 rIL_w14LaterGeometryArithmetic7045_105 540 26 168 1369969 31253495 = (2636164, 83812563) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_105_3 : pluckerChunk 154 46 46 17 200 17 23 cML_w14LaterGeometryArithmetic7045_105 rIL_w14LaterGeometryArithmetic7045_105 540 26 142 2636164 83812563 = (3537350, 144536551) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_105_4 : pluckerChunk 154 46 46 17 200 17 23 cML_w14LaterGeometryArithmetic7045_105 rIL_w14LaterGeometryArithmetic7045_105 540 26 116 3537350 144536551 = (4073496, 194445891) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_105_5 : pluckerChunk 154 46 46 17 200 17 23 cML_w14LaterGeometryArithmetic7045_105 rIL_w14LaterGeometryArithmetic7045_105 540 26 90 4073496 194445891 = (4252747, 215556255) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_105_6 : pluckerChunk 154 46 46 17 200 17 23 cML_w14LaterGeometryArithmetic7045_105 rIL_w14LaterGeometryArithmetic7045_105 540 26 64 4252747 215556255 = (4256702, 216116020) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_105_7 : pluckerChunk 154 46 46 17 200 17 23 cML_w14LaterGeometryArithmetic7045_105 rIL_w14LaterGeometryArithmetic7045_105 540 26 38 4256702 216116020 = (4256702, 216116020) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_105_8 : pluckerChunk 154 46 46 17 200 17 23 cML_w14LaterGeometryArithmetic7045_105 rIL_w14LaterGeometryArithmetic7045_105 540 26 12 4256702 216116020 = (4256702, 216116020) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_105_9 : pluckerChunk 154 46 46 17 200 17 23 cML_w14LaterGeometryArithmetic7045_105 rIL_w14LaterGeometryArithmetic7045_105 540 12 0 4256702 216116020 = (4256702, 216116020) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_105 : pluckerUGFast 154 46 46 17 200 17 = (4256702, 216116020) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_105 root_w14LaterGeometryArithmetic7045_105 cm_w14LaterGeometryArithmetic7045_105 rl_w14LaterGeometryArithmetic7045_105
  rw [show 46 + 200 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_105_0]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_105_1]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_105_2]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_105_3]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_105_4]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_105_5]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_105_6]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_105_7]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_105_8]
  exact w14LaterGeometryArithmetic7045_105_9

private theorem w14LaterGeometryArithmetic7045_106_0 : triRankChunk 107 44 44 18 70 77 0 = 350718 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_106_1 : triRankChunk 107 44 44 18 70 7 350718 = 2002614 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_106_2 : triRankChunk 107 44 44 18 7 0 2002614 = 2011224 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_106 : triRankFastB 107 146 44 44 18 = 2011224 := by
  apply triRankFastB_of_chunk
  rw [show 146 + 1 = 70 + 77 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_106_0]
  rw [show 77 = 70 + 7 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_106_1]
  exact w14LaterGeometryArithmetic7045_106_2

private def cML_w14LaterGeometryArithmetic7045_107 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_w14LaterGeometryArithmetic7045_107 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511]
private theorem cMF_w14LaterGeometryArithmetic7045_107 : cFastB 44 44 18 190 44 44 = 513 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_107 : Nat.sqrt 513 = 22 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_107 : buildCMid 44 44 18 190 (nmin (146 + 1) 44) 0 = cML_w14LaterGeometryArithmetic7045_107 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_107 : buildRInf 13 513 200 1 = rIL_w14LaterGeometryArithmetic7045_107 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_107_0 : pluckerChunk 146 44 44 18 190 13 22 cML_w14LaterGeometryArithmetic7045_107 rIL_w14LaterGeometryArithmetic7045_107 513 26 208 0 0 = (210714, 3337032) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_107_1 : pluckerChunk 146 44 44 18 190 13 22 cML_w14LaterGeometryArithmetic7045_107 rIL_w14LaterGeometryArithmetic7045_107 513 26 182 210714 3337032 = (1309423, 24867896) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_107_2 : pluckerChunk 146 44 44 18 190 13 22 cML_w14LaterGeometryArithmetic7045_107 rIL_w14LaterGeometryArithmetic7045_107 513 26 156 1309423 24867896 = (2460503, 68944215) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_107_3 : pluckerChunk 146 44 44 18 190 13 22 cML_w14LaterGeometryArithmetic7045_107 rIL_w14LaterGeometryArithmetic7045_107 513 26 130 2460503 68944215 = (3264930, 120508091) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_107_4 : pluckerChunk 146 44 44 18 190 13 22 cML_w14LaterGeometryArithmetic7045_107 rIL_w14LaterGeometryArithmetic7045_107 513 26 104 3264930 120508091 = (3722569, 161537183) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_107_5 : pluckerChunk 146 44 44 18 190 13 22 cML_w14LaterGeometryArithmetic7045_107 rIL_w14LaterGeometryArithmetic7045_107 513 26 78 3722569 161537183 = (3850580, 176083528) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_107_6 : pluckerChunk 146 44 44 18 190 13 22 cML_w14LaterGeometryArithmetic7045_107 rIL_w14LaterGeometryArithmetic7045_107 513 26 52 3850580 176083528 = (3851578, 176220855) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_107_7 : pluckerChunk 146 44 44 18 190 13 22 cML_w14LaterGeometryArithmetic7045_107 rIL_w14LaterGeometryArithmetic7045_107 513 26 26 3851578 176220855 = (3851578, 176220855) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_107_8 : pluckerChunk 146 44 44 18 190 13 22 cML_w14LaterGeometryArithmetic7045_107 rIL_w14LaterGeometryArithmetic7045_107 513 26 0 3851578 176220855 = (3851578, 176220855) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_107 : pluckerUGFast 146 44 44 18 190 13 = (3851578, 176220855) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_107 root_w14LaterGeometryArithmetic7045_107 cm_w14LaterGeometryArithmetic7045_107 rl_w14LaterGeometryArithmetic7045_107
  rw [show 44 + 190 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_107_0]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_107_1]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_107_2]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_107_3]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_107_4]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_107_5]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_107_6]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_107_7]
  exact w14LaterGeometryArithmetic7045_107_8

private def cML_w14LaterGeometryArithmetic7045_108 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_w14LaterGeometryArithmetic7045_108 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511]
private theorem cMF_w14LaterGeometryArithmetic7045_108 : cFastB 44 44 18 190 44 44 = 513 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_108 : Nat.sqrt 513 = 22 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_108 : buildCMid 44 44 18 190 (nmin (146 + 1) 44) 0 = cML_w14LaterGeometryArithmetic7045_108 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_108 : buildRInf 18 513 200 1 = rIL_w14LaterGeometryArithmetic7045_108 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_108_0 : pluckerChunk 146 44 44 18 190 18 22 cML_w14LaterGeometryArithmetic7045_108 rIL_w14LaterGeometryArithmetic7045_108 513 26 208 0 0 = (202069, 4210667) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_108_1 : pluckerChunk 146 44 44 18 190 18 22 cML_w14LaterGeometryArithmetic7045_108 rIL_w14LaterGeometryArithmetic7045_108 513 26 182 202069 4210667 = (1248576, 30079842) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_108_2 : pluckerChunk 146 44 44 18 190 18 22 cML_w14LaterGeometryArithmetic7045_108 rIL_w14LaterGeometryArithmetic7045_108 513 26 156 1248576 30079842 = (2323559, 77397762) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_108_3 : pluckerChunk 146 44 44 18 190 18 22 cML_w14LaterGeometryArithmetic7045_108 rIL_w14LaterGeometryArithmetic7045_108 513 26 130 2323559 77397762 = (3051754, 128249810) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_108_4 : pluckerChunk 146 44 44 18 190 18 22 cML_w14LaterGeometryArithmetic7045_108 rIL_w14LaterGeometryArithmetic7045_108 513 26 104 3051754 128249810 = (3433162, 164602987) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_108_5 : pluckerChunk 146 44 44 18 190 18 22 cML_w14LaterGeometryArithmetic7045_108 rIL_w14LaterGeometryArithmetic7045_108 513 26 78 3433162 164602987 = (3505866, 173221678) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_108_6 : pluckerChunk 146 44 44 18 190 18 22 cML_w14LaterGeometryArithmetic7045_108 rIL_w14LaterGeometryArithmetic7045_108 513 26 52 3505866 173221678 = (3505866, 173221678) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_108_7 : pluckerChunk 146 44 44 18 190 18 22 cML_w14LaterGeometryArithmetic7045_108 rIL_w14LaterGeometryArithmetic7045_108 513 26 26 3505866 173221678 = (3505866, 173221678) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_108_8 : pluckerChunk 146 44 44 18 190 18 22 cML_w14LaterGeometryArithmetic7045_108 rIL_w14LaterGeometryArithmetic7045_108 513 26 0 3505866 173221678 = (3505866, 173221678) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_108 : pluckerUGFast 146 44 44 18 190 18 = (3505866, 173221678) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_108 root_w14LaterGeometryArithmetic7045_108 cm_w14LaterGeometryArithmetic7045_108 rl_w14LaterGeometryArithmetic7045_108
  rw [show 44 + 190 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_108_0]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_108_1]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_108_2]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_108_3]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_108_4]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_108_5]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_108_6]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_108_7]
  exact w14LaterGeometryArithmetic7045_108_8

private theorem w14LaterGeometryArithmetic7045_109_0 : triRankChunk 99 40 40 16 70 66 0 = 316413 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_109_1 : triRankChunk 99 40 40 16 66 0 316413 = 1437204 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_109 : triRankFastB 99 135 40 40 16 = 1437204 := by
  apply triRankFastB_of_chunk
  rw [show 135 + 1 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_109_0]
  exact w14LaterGeometryArithmetic7045_109_1

private def cML_w14LaterGeometryArithmetic7045_110 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 305, 320, 334, 347, 359, 370, 380, 389, 397, 404, 410, 415, 419, 422, 424]
private def rIL_w14LaterGeometryArithmetic7045_110 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416]
private theorem cMF_w14LaterGeometryArithmetic7045_110 : cFastB 40 40 16 175 40 40 = 425 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_110 : Nat.sqrt 425 = 20 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_110 : buildCMid 40 40 16 175 (nmin (135 + 1) 40) 0 = cML_w14LaterGeometryArithmetic7045_110 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_110 : buildRInf 12 425 200 1 = rIL_w14LaterGeometryArithmetic7045_110 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_110_0 : pluckerChunk 135 40 40 16 175 12 20 cML_w14LaterGeometryArithmetic7045_110 rIL_w14LaterGeometryArithmetic7045_110 425 26 189 0 0 = (193424, 2870188) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_110_1 : pluckerChunk 135 40 40 16 175 12 20 cML_w14LaterGeometryArithmetic7045_110 rIL_w14LaterGeometryArithmetic7045_110 425 26 163 193424 2870188 = (1100008, 20850347) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_110_2 : pluckerChunk 135 40 40 16 175 12 20 cML_w14LaterGeometryArithmetic7045_110 rIL_w14LaterGeometryArithmetic7045_110 425 26 137 1100008 20850347 = (1924558, 54545726) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_110_3 : pluckerChunk 135 40 40 16 175 12 20 cML_w14LaterGeometryArithmetic7045_110 rIL_w14LaterGeometryArithmetic7045_110 425 26 111 1924558 54545726 = (2461809, 90321089) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_110_4 : pluckerChunk 135 40 40 16 175 12 20 cML_w14LaterGeometryArithmetic7045_110 rIL_w14LaterGeometryArithmetic7045_110 425 26 85 2461809 90321089 = (2711910, 113251276) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_110_5 : pluckerChunk 135 40 40 16 175 12 20 cML_w14LaterGeometryArithmetic7045_110 rIL_w14LaterGeometryArithmetic7045_110 425 26 59 2711910 113251276 = (2739925, 116441202) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_110_6 : pluckerChunk 135 40 40 16 175 12 20 cML_w14LaterGeometryArithmetic7045_110 rIL_w14LaterGeometryArithmetic7045_110 425 26 33 2739925 116441202 = (2739925, 116441202) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_110_7 : pluckerChunk 135 40 40 16 175 12 20 cML_w14LaterGeometryArithmetic7045_110 rIL_w14LaterGeometryArithmetic7045_110 425 26 7 2739925 116441202 = (2739925, 116441202) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_110_8 : pluckerChunk 135 40 40 16 175 12 20 cML_w14LaterGeometryArithmetic7045_110 rIL_w14LaterGeometryArithmetic7045_110 425 7 0 2739925 116441202 = (2739925, 116441202) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_110 : pluckerUGFast 135 40 40 16 175 12 = (2739925, 116441202) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_110 root_w14LaterGeometryArithmetic7045_110 cm_w14LaterGeometryArithmetic7045_110 rl_w14LaterGeometryArithmetic7045_110
  rw [show 40 + 175 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_110_0]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_110_1]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_110_2]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_110_3]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_110_4]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_110_5]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_110_6]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_110_7]
  exact w14LaterGeometryArithmetic7045_110_8

private def cML_w14LaterGeometryArithmetic7045_111 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 305, 320, 334, 347, 359, 370, 380, 389, 397, 404, 410, 415, 419, 422, 424]
private def rIL_w14LaterGeometryArithmetic7045_111 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404]
private theorem cMF_w14LaterGeometryArithmetic7045_111 : cFastB 40 40 16 175 40 40 = 425 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_111 : Nat.sqrt 425 = 20 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_111 : buildCMid 40 40 16 175 (nmin (135 + 1) 40) 0 = cML_w14LaterGeometryArithmetic7045_111 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_111 : buildRInf 16 425 200 1 = rIL_w14LaterGeometryArithmetic7045_111 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_111_0 : pluckerChunk 135 40 40 16 175 16 20 cML_w14LaterGeometryArithmetic7045_111 rIL_w14LaterGeometryArithmetic7045_111 425 26 189 0 0 = (186508, 3513768) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_111_1 : pluckerChunk 135 40 40 16 175 16 20 cML_w14LaterGeometryArithmetic7045_111 rIL_w14LaterGeometryArithmetic7045_111 425 26 163 186508 3513768 = (1054109, 24350857) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_111_2 : pluckerChunk 135 40 40 16 175 16 20 cML_w14LaterGeometryArithmetic7045_111 rIL_w14LaterGeometryArithmetic7045_111 425 26 137 1054109 24350857 = (1828090, 59529780) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_111_3 : pluckerChunk 135 40 40 16 175 16 20 cML_w14LaterGeometryArithmetic7045_111 rIL_w14LaterGeometryArithmetic7045_111 425 26 111 1828090 59529780 = (2314771, 94159115) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_111_4 : pluckerChunk 135 40 40 16 175 16 20 cML_w14LaterGeometryArithmetic7045_111 rIL_w14LaterGeometryArithmetic7045_111 425 26 85 2314771 94159115 = (2515067, 113391889) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_111_5 : pluckerChunk 135 40 40 16 175 16 20 cML_w14LaterGeometryArithmetic7045_111 rIL_w14LaterGeometryArithmetic7045_111 425 26 59 2515067 113391889 = (2526715, 114769982) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_111_6 : pluckerChunk 135 40 40 16 175 16 20 cML_w14LaterGeometryArithmetic7045_111 rIL_w14LaterGeometryArithmetic7045_111 425 26 33 2526715 114769982 = (2526715, 114769982) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_111_7 : pluckerChunk 135 40 40 16 175 16 20 cML_w14LaterGeometryArithmetic7045_111 rIL_w14LaterGeometryArithmetic7045_111 425 26 7 2526715 114769982 = (2526715, 114769982) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_111_8 : pluckerChunk 135 40 40 16 175 16 20 cML_w14LaterGeometryArithmetic7045_111 rIL_w14LaterGeometryArithmetic7045_111 425 7 0 2526715 114769982 = (2526715, 114769982) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_111 : pluckerUGFast 135 40 40 16 175 16 = (2526715, 114769982) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_111 root_w14LaterGeometryArithmetic7045_111 cm_w14LaterGeometryArithmetic7045_111 rl_w14LaterGeometryArithmetic7045_111
  rw [show 40 + 175 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_111_0]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_111_1]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_111_2]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_111_3]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_111_4]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_111_5]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_111_6]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_111_7]
  exact w14LaterGeometryArithmetic7045_111_8

end Koala7000.MiddleBanks

end BundlePiece13

section BundlePiece14

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w14LaterGeometryArithmetic7045_112 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_w14LaterGeometryArithmetic7045_112 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394]
private theorem cMF_w14LaterGeometryArithmetic7045_112 : cFastB 39 39 16 169 39 39 = 408 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_112 : Nat.sqrt 408 = 20 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_112 : buildCMid 39 39 16 169 (nmin (130 + 1) 39) 0 = cML_w14LaterGeometryArithmetic7045_112 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_112 : buildRInf 9 408 200 1 = rIL_w14LaterGeometryArithmetic7045_112 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_112_0 : pluckerChunk 130 39 39 16 169 9 20 cML_w14LaterGeometryArithmetic7045_112 rIL_w14LaterGeometryArithmetic7045_112 408 26 182 0 0 = (189966, 2249064) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_112_1 : pluckerChunk 130 39 39 16 169 9 20 cML_w14LaterGeometryArithmetic7045_112 rIL_w14LaterGeometryArithmetic7045_112 408 26 156 189966 2249064 = (1060338, 16969435) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_112_2 : pluckerChunk 130 39 39 16 169 9 20 cML_w14LaterGeometryArithmetic7045_112 rIL_w14LaterGeometryArithmetic7045_112 408 26 130 1060338 16969435 = (1836039, 46275772) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_112_3 : pluckerChunk 130 39 39 16 169 9 20 cML_w14LaterGeometryArithmetic7045_112 rIL_w14LaterGeometryArithmetic7045_112 408 26 104 1836039 46275772 = (2335967, 77994394) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_112_4 : pluckerChunk 130 39 39 16 169 9 20 cML_w14LaterGeometryArithmetic7045_112 rIL_w14LaterGeometryArithmetic7045_112 408 26 78 2335967 77994394 = (2560497, 97825679) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_112_5 : pluckerChunk 130 39 39 16 169 9 20 cML_w14LaterGeometryArithmetic7045_112 rIL_w14LaterGeometryArithmetic7045_112 408 26 52 2560497 97825679 = (2583018, 100306117) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_112_6 : pluckerChunk 130 39 39 16 169 9 20 cML_w14LaterGeometryArithmetic7045_112 rIL_w14LaterGeometryArithmetic7045_112 408 26 26 2583018 100306117 = (2583018, 100306117) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_112_7 : pluckerChunk 130 39 39 16 169 9 20 cML_w14LaterGeometryArithmetic7045_112 rIL_w14LaterGeometryArithmetic7045_112 408 26 0 2583018 100306117 = (2583018, 100306117) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_112 : pluckerUGFast 130 39 39 16 169 9 = (2583018, 100306117) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_112 root_w14LaterGeometryArithmetic7045_112 cm_w14LaterGeometryArithmetic7045_112 rl_w14LaterGeometryArithmetic7045_112
  rw [show 39 + 169 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_112_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_112_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_112_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_112_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_112_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_112_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_112_6]
  exact w14LaterGeometryArithmetic7045_112_7

private theorem w14LaterGeometryArithmetic7045_113_0 : triRankChunk 91 37 37 15 70 55 0 = 303302 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_113_1 : triRankChunk 91 37 37 15 55 0 303302 = 1050710 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_113 : triRankFastB 91 124 37 37 15 = 1050710 := by
  apply triRankFastB_of_chunk
  rw [show 124 + 1 = 70 + 55 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_113_0]
  exact w14LaterGeometryArithmetic7045_113_1

private def cML_w14LaterGeometryArithmetic7045_114 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 263, 277, 290, 302, 313, 323, 332, 340, 347, 353, 358, 362, 365, 367]
private def rIL_w14LaterGeometryArithmetic7045_114 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354]
private theorem cMF_w14LaterGeometryArithmetic7045_114 : cFastB 37 37 15 161 37 37 = 368 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_114 : Nat.sqrt 368 = 19 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_114 : buildCMid 37 37 15 161 (nmin (124 + 1) 37) 0 = cML_w14LaterGeometryArithmetic7045_114 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_114 : buildRInf 8 368 200 1 = rIL_w14LaterGeometryArithmetic7045_114 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_114_0 : pluckerChunk 124 37 37 15 161 8 19 cML_w14LaterGeometryArithmetic7045_114 rIL_w14LaterGeometryArithmetic7045_114 368 26 172 0 0 = (181321, 1965613) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_114_1 : pluckerChunk 124 37 37 15 161 8 19 cML_w14LaterGeometryArithmetic7045_114 rIL_w14LaterGeometryArithmetic7045_114 368 26 146 181321 1965613 = (954351, 14790271) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_114_2 : pluckerChunk 124 37 37 15 161 8 19 cML_w14LaterGeometryArithmetic7045_114 rIL_w14LaterGeometryArithmetic7045_114 368 26 120 954351 14790271 = (1600056, 39544793) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_114_3 : pluckerChunk 124 37 37 15 161 8 19 cML_w14LaterGeometryArithmetic7045_114 rIL_w14LaterGeometryArithmetic7045_114 368 26 94 1600056 39544793 = (1996998, 64914163) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_114_4 : pluckerChunk 124 37 37 15 161 8 19 cML_w14LaterGeometryArithmetic7045_114 rIL_w14LaterGeometryArithmetic7045_114 368 26 68 1996998 64914163 = (2147538, 78197126) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_114_5 : pluckerChunk 124 37 37 15 161 8 19 cML_w14LaterGeometryArithmetic7045_114 rIL_w14LaterGeometryArithmetic7045_114 368 26 42 2147538 78197126 = (2154341, 78943604) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_114_6 : pluckerChunk 124 37 37 15 161 8 19 cML_w14LaterGeometryArithmetic7045_114 rIL_w14LaterGeometryArithmetic7045_114 368 26 16 2154341 78943604 = (2154341, 78943604) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_114_7 : pluckerChunk 124 37 37 15 161 8 19 cML_w14LaterGeometryArithmetic7045_114 rIL_w14LaterGeometryArithmetic7045_114 368 16 0 2154341 78943604 = (2154341, 78943604) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_114 : pluckerUGFast 124 37 37 15 161 8 = (2154341, 78943604) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_114 root_w14LaterGeometryArithmetic7045_114 cm_w14LaterGeometryArithmetic7045_114 rl_w14LaterGeometryArithmetic7045_114
  rw [show 37 + 161 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_114_0]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_114_1]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_114_2]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_114_3]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_114_4]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_114_5]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_114_6]
  exact w14LaterGeometryArithmetic7045_114_7

private def cML_w14LaterGeometryArithmetic7045_115 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 263, 277, 290, 302, 313, 323, 332, 340, 347, 353, 358, 362, 365, 367]
private def rIL_w14LaterGeometryArithmetic7045_115 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342]
private theorem cMF_w14LaterGeometryArithmetic7045_115 : cFastB 37 37 15 161 37 37 = 368 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_115 : Nat.sqrt 368 = 19 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_115 : buildCMid 37 37 15 161 (nmin (124 + 1) 37) 0 = cML_w14LaterGeometryArithmetic7045_115 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_115 : buildRInf 15 368 200 1 = rIL_w14LaterGeometryArithmetic7045_115 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_115_0 : pluckerChunk 124 37 37 15 161 15 19 cML_w14LaterGeometryArithmetic7045_115 rIL_w14LaterGeometryArithmetic7045_115 368 26 172 0 0 = (169218, 3019260) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_115_1 : pluckerChunk 124 37 37 15 161 15 19 cML_w14LaterGeometryArithmetic7045_115 rIL_w14LaterGeometryArithmetic7045_115 368 26 146 169218 3019260 = (877125, 20135061) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_115_2 : pluckerChunk 124 37 37 15 161 15 19 cML_w14LaterGeometryArithmetic7045_115 rIL_w14LaterGeometryArithmetic7045_115 368 26 120 877125 20135061 = (1440779, 46593155) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_115_3 : pluckerChunk 124 37 37 15 161 15 19 cML_w14LaterGeometryArithmetic7045_115 rIL_w14LaterGeometryArithmetic7045_115 368 26 94 1440779 46593155 = (1755665, 69399497) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_115_4 : pluckerChunk 124 37 37 15 161 15 19 cML_w14LaterGeometryArithmetic7045_115 rIL_w14LaterGeometryArithmetic7045_115 368 26 68 1755665 69399497 = (1833903, 76886016) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_115_5 : pluckerChunk 124 37 37 15 161 15 19 cML_w14LaterGeometryArithmetic7045_115 rIL_w14LaterGeometryArithmetic7045_115 368 26 42 1833903 76886016 = (1833929, 76889171) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_115_6 : pluckerChunk 124 37 37 15 161 15 19 cML_w14LaterGeometryArithmetic7045_115 rIL_w14LaterGeometryArithmetic7045_115 368 26 16 1833929 76889171 = (1833929, 76889171) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_115_7 : pluckerChunk 124 37 37 15 161 15 19 cML_w14LaterGeometryArithmetic7045_115 rIL_w14LaterGeometryArithmetic7045_115 368 16 0 1833929 76889171 = (1833929, 76889171) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_115 : pluckerUGFast 124 37 37 15 161 15 = (1833929, 76889171) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_115 root_w14LaterGeometryArithmetic7045_115 cm_w14LaterGeometryArithmetic7045_115 rl_w14LaterGeometryArithmetic7045_115
  rw [show 37 + 161 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_115_0]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_115_1]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_115_2]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_115_3]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_115_4]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_115_5]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_115_6]
  exact w14LaterGeometryArithmetic7045_115_7

private def cML_w14LaterGeometryArithmetic7045_116 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 269, 287, 304, 320, 335, 349, 362, 374, 385, 395, 404, 412, 419, 425, 430, 434, 437, 439]
private def rIL_w14LaterGeometryArithmetic7045_116 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422]
private theorem cMF_w14LaterGeometryArithmetic7045_116 : cFastB 40 40 19 168 40 40 = 440 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_116 : Nat.sqrt 440 = 20 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_116 : buildCMid 40 40 19 168 (nmin (128 + 1) 40) 0 = cML_w14LaterGeometryArithmetic7045_116 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_116 : buildRInf 7 440 200 1 = rIL_w14LaterGeometryArithmetic7045_116 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_116_0 : pluckerChunk 128 40 40 19 168 7 20 cML_w14LaterGeometryArithmetic7045_116 rIL_w14LaterGeometryArithmetic7045_116 440 26 182 0 0 = (189966, 1869132) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_116_1 : pluckerChunk 128 40 40 19 168 7 20 cML_w14LaterGeometryArithmetic7045_116 rIL_w14LaterGeometryArithmetic7045_116 440 26 156 189966 1869132 = (1104364, 14861816) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_116_2 : pluckerChunk 128 40 40 19 168 7 20 cML_w14LaterGeometryArithmetic7045_116 rIL_w14LaterGeometryArithmetic7045_116 440 26 130 1104364 14861816 = (1961486, 43516902) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_116_3 : pluckerChunk 128 40 40 19 168 7 20 cML_w14LaterGeometryArithmetic7045_116 rIL_w14LaterGeometryArithmetic7045_116 440 26 104 1961486 43516902 = (2521760, 76576708) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_116_4 : pluckerChunk 128 40 40 19 168 7 20 cML_w14LaterGeometryArithmetic7045_116 rIL_w14LaterGeometryArithmetic7045_116 440 26 78 2521760 76576708 = (2785004, 98655665) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_116_5 : pluckerChunk 128 40 40 19 168 7 20 cML_w14LaterGeometryArithmetic7045_116 rIL_w14LaterGeometryArithmetic7045_116 440 26 52 2785004 98655665 = (2819742, 102327611) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_116_6 : pluckerChunk 128 40 40 19 168 7 20 cML_w14LaterGeometryArithmetic7045_116 rIL_w14LaterGeometryArithmetic7045_116 440 26 26 2819742 102327611 = (2819742, 102327611) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_116_7 : pluckerChunk 128 40 40 19 168 7 20 cML_w14LaterGeometryArithmetic7045_116 rIL_w14LaterGeometryArithmetic7045_116 440 26 0 2819742 102327611 = (2819742, 102327611) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_116 : pluckerUGFast 128 40 40 19 168 7 = (2819742, 102327611) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_116 root_w14LaterGeometryArithmetic7045_116 cm_w14LaterGeometryArithmetic7045_116 rl_w14LaterGeometryArithmetic7045_116
  rw [show 40 + 168 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_116_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_116_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_116_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_116_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_116_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_116_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_116_6]
  exact w14LaterGeometryArithmetic7045_116_7

private def cML_w14LaterGeometryArithmetic7045_117 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 242, 258, 273, 287, 300, 312, 323, 333, 342, 350, 357, 363, 368, 372, 375, 377]
private def rIL_w14LaterGeometryArithmetic7045_117 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357]
private theorem cMF_w14LaterGeometryArithmetic7045_117 : cFastB 37 37 17 158 37 37 = 378 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_117 : Nat.sqrt 378 = 19 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_117 : buildCMid 37 37 17 158 (nmin (121 + 1) 37) 0 = cML_w14LaterGeometryArithmetic7045_117 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_117 : buildRInf 7 378 200 1 = rIL_w14LaterGeometryArithmetic7045_117 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_117_0 : pluckerChunk 121 37 37 17 158 7 19 cML_w14LaterGeometryArithmetic7045_117 rIL_w14LaterGeometryArithmetic7045_117 378 26 169 0 0 = (177863, 1750356) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_117_1 : pluckerChunk 121 37 37 17 158 7 19 cML_w14LaterGeometryArithmetic7045_117 rIL_w14LaterGeometryArithmetic7045_117 378 26 143 177863 1750356 = (951655, 13573168) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_117_2 : pluckerChunk 121 37 37 17 158 7 19 cML_w14LaterGeometryArithmetic7045_117 rIL_w14LaterGeometryArithmetic7045_117 378 26 117 951655 13573168 = (1602816, 37342088) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_117_3 : pluckerChunk 121 37 37 17 158 7 19 cML_w14LaterGeometryArithmetic7045_117 rIL_w14LaterGeometryArithmetic7045_117 378 26 91 1602816 37342088 = (1998484, 61880147) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_117_4 : pluckerChunk 121 37 37 17 158 7 19 cML_w14LaterGeometryArithmetic7045_117 rIL_w14LaterGeometryArithmetic7045_117 378 26 65 1998484 61880147 = (2142510, 74282899) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_117_5 : pluckerChunk 121 37 37 17 158 7 19 cML_w14LaterGeometryArithmetic7045_117 rIL_w14LaterGeometryArithmetic7045_117 378 26 39 2142510 74282899 = (2148221, 74896303) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_117_6 : pluckerChunk 121 37 37 17 158 7 19 cML_w14LaterGeometryArithmetic7045_117 rIL_w14LaterGeometryArithmetic7045_117 378 26 13 2148221 74896303 = (2148221, 74896303) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_117_7 : pluckerChunk 121 37 37 17 158 7 19 cML_w14LaterGeometryArithmetic7045_117 rIL_w14LaterGeometryArithmetic7045_117 378 13 0 2148221 74896303 = (2148221, 74896303) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_117 : pluckerUGFast 121 37 37 17 158 7 = (2148221, 74896303) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_117 root_w14LaterGeometryArithmetic7045_117 cm_w14LaterGeometryArithmetic7045_117 rl_w14LaterGeometryArithmetic7045_117
  rw [show 37 + 158 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_117_0]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_117_1]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_117_2]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_117_3]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_117_4]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_117_5]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_117_6]
  exact w14LaterGeometryArithmetic7045_117_7

private def cML_w14LaterGeometryArithmetic7045_118 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w14LaterGeometryArithmetic7045_118 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242]
private theorem cMF_w14LaterGeometryArithmetic7045_118 : cFastB 30 30 13 131 30 30 = 252 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_118 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_118 : buildCMid 30 30 13 131 (nmin (101 + 1) 30) 0 = cML_w14LaterGeometryArithmetic7045_118 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_118 : buildRInf 4 252 200 1 = rIL_w14LaterGeometryArithmetic7045_118 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_118_0 : pluckerChunk 101 30 30 13 131 4 15 cML_w14LaterGeometryArithmetic7045_118 rIL_w14LaterGeometryArithmetic7045_118 252 26 135 0 0 = (148470, 1016490) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_118_1 : pluckerChunk 101 30 30 13 131 4 15 cML_w14LaterGeometryArithmetic7045_118 rIL_w14LaterGeometryArithmetic7045_118 252 26 109 148470 1016490 = (608555, 7907195) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_118_2 : pluckerChunk 101 30 30 13 131 4 15 cML_w14LaterGeometryArithmetic7045_118 rIL_w14LaterGeometryArithmetic7045_118 252 26 83 608555 7907195 = (917695, 19858875) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_118_3 : pluckerChunk 101 30 30 13 131 4 15 cML_w14LaterGeometryArithmetic7045_118 rIL_w14LaterGeometryArithmetic7045_118 252 26 57 917695 19858875 = (1056632, 28647578) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_118_4 : pluckerChunk 101 30 30 13 131 4 15 cML_w14LaterGeometryArithmetic7045_118 rIL_w14LaterGeometryArithmetic7045_118 252 26 31 1056632 28647578 = (1069874, 29758262) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_118_5 : pluckerChunk 101 30 30 13 131 4 15 cML_w14LaterGeometryArithmetic7045_118 rIL_w14LaterGeometryArithmetic7045_118 252 26 5 1069874 29758262 = (1069874, 29758262) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_118_6 : pluckerChunk 101 30 30 13 131 4 15 cML_w14LaterGeometryArithmetic7045_118 rIL_w14LaterGeometryArithmetic7045_118 252 5 0 1069874 29758262 = (1069874, 29758262) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_118 : pluckerUGFast 101 30 30 13 131 4 = (1069874, 29758262) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_118 root_w14LaterGeometryArithmetic7045_118 cm_w14LaterGeometryArithmetic7045_118 rl_w14LaterGeometryArithmetic7045_118
  rw [show 30 + 131 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_118_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_118_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_118_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_118_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_118_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_118_5]
  exact w14LaterGeometryArithmetic7045_118_6

private theorem w14LaterGeometryArithmetic7045_119_0 : triRankChunk 72 29 29 12 70 30 0 = 234636 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_119_1 : triRankChunk 72 29 29 12 30 0 234636 = 421680 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_119 : triRankFastB 72 99 29 29 12 = 421680 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_119_0]
  exact w14LaterGeometryArithmetic7045_119_1

end Koala7000.MiddleBanks

end BundlePiece14

section BundlePiece15

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w14LaterGeometryArithmetic7045_120 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w14LaterGeometryArithmetic7045_120 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem cMF_w14LaterGeometryArithmetic7045_120 : cFastB 29 29 12 128 29 29 = 234 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_120 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_120 : buildCMid 29 29 12 128 (nmin (99 + 1) 29) 0 = cML_w14LaterGeometryArithmetic7045_120 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_120 : buildRInf 5 234 200 1 = rIL_w14LaterGeometryArithmetic7045_120 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_120_0 : pluckerChunk 99 29 29 12 128 5 15 cML_w14LaterGeometryArithmetic7045_120 rIL_w14LaterGeometryArithmetic7045_120 234 26 131 0 0 = (143283, 1124430) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_120_1 : pluckerChunk 99 29 29 12 128 5 15 cML_w14LaterGeometryArithmetic7045_120 rIL_w14LaterGeometryArithmetic7045_120 234 26 105 143283 1124430 = (551662, 8092637) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_120_2 : pluckerChunk 99 29 29 12 128 5 15 cML_w14LaterGeometryArithmetic7045_120 rIL_w14LaterGeometryArithmetic7045_120 234 26 79 551662 8092637 = (812130, 18895364) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_120_3 : pluckerChunk 99 29 29 12 128 5 15 cML_w14LaterGeometryArithmetic7045_120 rIL_w14LaterGeometryArithmetic7045_120 234 26 53 812130 18895364 = (915024, 25652929) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_120_4 : pluckerChunk 99 29 29 12 128 5 15 cML_w14LaterGeometryArithmetic7045_120 rIL_w14LaterGeometryArithmetic7045_120 234 26 27 915024 25652929 = (919851, 26068585) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_120_5 : pluckerChunk 99 29 29 12 128 5 15 cML_w14LaterGeometryArithmetic7045_120 rIL_w14LaterGeometryArithmetic7045_120 234 26 1 919851 26068585 = (919851, 26068585) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_120_6 : pluckerChunk 99 29 29 12 128 5 15 cML_w14LaterGeometryArithmetic7045_120 rIL_w14LaterGeometryArithmetic7045_120 234 1 0 919851 26068585 = (919851, 26068585) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_120 : pluckerUGFast 99 29 29 12 128 5 = (919851, 26068585) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_120 root_w14LaterGeometryArithmetic7045_120 cm_w14LaterGeometryArithmetic7045_120 rl_w14LaterGeometryArithmetic7045_120
  rw [show 29 + 128 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_120_0]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_120_1]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_120_2]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_120_3]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_120_4]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_120_5]
  exact w14LaterGeometryArithmetic7045_120_6

private def cML_w14LaterGeometryArithmetic7045_121 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w14LaterGeometryArithmetic7045_121 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228]
private theorem cMF_w14LaterGeometryArithmetic7045_121 : cFastB 29 29 12 128 29 29 = 234 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_121 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_121 : buildCMid 29 29 12 128 (nmin (99 + 1) 29) 0 = cML_w14LaterGeometryArithmetic7045_121 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_121 : buildRInf 12 234 200 1 = rIL_w14LaterGeometryArithmetic7045_121 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_121_0 : pluckerChunk 99 29 29 12 128 12 15 cML_w14LaterGeometryArithmetic7045_121 rIL_w14LaterGeometryArithmetic7045_121 234 26 131 0 0 = (131180, 1948120) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_121_1 : pluckerChunk 99 29 29 12 128 12 15 cML_w14LaterGeometryArithmetic7045_121 rIL_w14LaterGeometryArithmetic7045_121 234 26 105 131180 1948120 = (489457, 10996471) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_121_2 : pluckerChunk 99 29 29 12 128 12 15 cML_w14LaterGeometryArithmetic7045_121 rIL_w14LaterGeometryArithmetic7045_121 234 26 79 489457 10996471 = (695585, 21362138) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_121_3 : pluckerChunk 99 29 29 12 128 12 15 cML_w14LaterGeometryArithmetic7045_121 rIL_w14LaterGeometryArithmetic7045_121 234 26 53 695585 21362138 = (748734, 25247923) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_121_4 : pluckerChunk 99 29 29 12 128 12 15 cML_w14LaterGeometryArithmetic7045_121 rIL_w14LaterGeometryArithmetic7045_121 234 26 27 748734 25247923 = (748740, 25248510) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_121_5 : pluckerChunk 99 29 29 12 128 12 15 cML_w14LaterGeometryArithmetic7045_121 rIL_w14LaterGeometryArithmetic7045_121 234 26 1 748740 25248510 = (748740, 25248510) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_121_6 : pluckerChunk 99 29 29 12 128 12 15 cML_w14LaterGeometryArithmetic7045_121 rIL_w14LaterGeometryArithmetic7045_121 234 1 0 748740 25248510 = (748740, 25248510) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_121 : pluckerUGFast 99 29 29 12 128 12 = (748740, 25248510) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_121 root_w14LaterGeometryArithmetic7045_121 cm_w14LaterGeometryArithmetic7045_121 rl_w14LaterGeometryArithmetic7045_121
  rw [show 29 + 128 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_121_0]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_121_1]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_121_2]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_121_3]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_121_4]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_121_5]
  exact w14LaterGeometryArithmetic7045_121_6

private theorem w14LaterGeometryArithmetic7045_122_0 : triRankChunk 71 29 29 12 70 28 0 = 244652 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_122_1 : triRankChunk 71 29 29 12 28 0 244652 = 408222 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_122 : triRankFastB 71 97 29 29 12 = 408222 := by
  apply triRankFastB_of_chunk
  rw [show 97 + 1 = 70 + 28 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_122_0]
  exact w14LaterGeometryArithmetic7045_122_1

private def cML_w14LaterGeometryArithmetic7045_123 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w14LaterGeometryArithmetic7045_123 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226]
private theorem cMF_w14LaterGeometryArithmetic7045_123 : cFastB 29 29 12 126 29 29 = 234 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_123 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_123 : buildCMid 29 29 12 126 (nmin (97 + 1) 29) 0 = cML_w14LaterGeometryArithmetic7045_123 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_123 : buildRInf 4 234 200 1 = rIL_w14LaterGeometryArithmetic7045_123 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_123_0 : pluckerChunk 97 29 29 12 126 4 15 cML_w14LaterGeometryArithmetic7045_123 rIL_w14LaterGeometryArithmetic7045_123 234 26 129 0 0 = (141554, 969366) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_123_1 : pluckerChunk 97 29 29 12 126 4 15 cML_w14LaterGeometryArithmetic7045_123 rIL_w14LaterGeometryArithmetic7045_123 234 26 103 141554 969366 = (546451, 7314402) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_123_2 : pluckerChunk 97 29 29 12 126 4 15 cML_w14LaterGeometryArithmetic7045_123 rIL_w14LaterGeometryArithmetic7045_123 234 26 77 546451 7314402 = (805021, 17587509) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_123_3 : pluckerChunk 97 29 29 12 126 4 15 cML_w14LaterGeometryArithmetic7045_123 rIL_w14LaterGeometryArithmetic7045_123 234 26 51 805021 17587509 = (906252, 24050706) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_123_4 : pluckerChunk 97 29 29 12 126 4 15 cML_w14LaterGeometryArithmetic7045_123 rIL_w14LaterGeometryArithmetic7045_123 234 26 25 906252 24050706 = (911032, 24452965) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_123_5 : pluckerChunk 97 29 29 12 126 4 15 cML_w14LaterGeometryArithmetic7045_123 rIL_w14LaterGeometryArithmetic7045_123 234 25 0 911032 24452965 = (911032, 24452965) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_123 : pluckerUGFast 97 29 29 12 126 4 = (911032, 24452965) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_123 root_w14LaterGeometryArithmetic7045_123 cm_w14LaterGeometryArithmetic7045_123 rl_w14LaterGeometryArithmetic7045_123
  rw [show 29 + 126 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_123_0]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_123_1]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_123_2]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_123_3]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_123_4]
  exact w14LaterGeometryArithmetic7045_123_5

private def cML_w14LaterGeometryArithmetic7045_124 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w14LaterGeometryArithmetic7045_124 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228]
private theorem cMF_w14LaterGeometryArithmetic7045_124 : cFastB 29 29 12 126 29 29 = 234 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_124 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_124 : buildCMid 29 29 12 126 (nmin (97 + 1) 29) 0 = cML_w14LaterGeometryArithmetic7045_124 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_124 : buildRInf 12 234 200 1 = rIL_w14LaterGeometryArithmetic7045_124 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_124_0 : pluckerChunk 97 29 29 12 126 12 15 cML_w14LaterGeometryArithmetic7045_124 rIL_w14LaterGeometryArithmetic7045_124 234 26 129 0 0 = (127722, 1896894) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_124_1 : pluckerChunk 97 29 29 12 126 12 15 cML_w14LaterGeometryArithmetic7045_124 rIL_w14LaterGeometryArithmetic7045_124 234 26 103 127722 1896894 = (473987, 10633551) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_124_2 : pluckerChunk 97 29 29 12 126 12 15 cML_w14LaterGeometryArithmetic7045_124 rIL_w14LaterGeometryArithmetic7045_124 234 26 77 473987 10633551 = (667947, 20371110) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_124_3 : pluckerChunk 97 29 29 12 126 12 15 cML_w14LaterGeometryArithmetic7045_124 rIL_w14LaterGeometryArithmetic7045_124 234 26 51 667947 20371110 = (711798, 23554169) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_124_4 : pluckerChunk 97 29 29 12 126 12 15 cML_w14LaterGeometryArithmetic7045_124 rIL_w14LaterGeometryArithmetic7045_124 234 26 25 711798 23554169 = (711798, 23554169) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_124_5 : pluckerChunk 97 29 29 12 126 12 15 cML_w14LaterGeometryArithmetic7045_124 rIL_w14LaterGeometryArithmetic7045_124 234 25 0 711798 23554169 = (711798, 23554169) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_124 : pluckerUGFast 97 29 29 12 126 12 = (711798, 23554169) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_124 root_w14LaterGeometryArithmetic7045_124 cm_w14LaterGeometryArithmetic7045_124 rl_w14LaterGeometryArithmetic7045_124
  rw [show 29 + 126 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_124_0]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_124_1]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_124_2]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_124_3]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_124_4]
  exact w14LaterGeometryArithmetic7045_124_5

private theorem w14LaterGeometryArithmetic7045_125_0 : triRankChunk 136 58 58 28 70 116 0 = 491776 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_125_1 : triRankChunk 136 58 58 28 70 46 491776 = 3986177 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_125_2 : triRankChunk 136 58 58 28 46 0 3986177 = 5598378 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_125 : triRankFastB 136 185 58 58 28 = 5598378 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 70 + 116 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_125_0]
  rw [show 116 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_125_1]
  exact w14LaterGeometryArithmetic7045_125_2

private def cML_w14LaterGeometryArithmetic7045_126 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 521, 548, 574, 599, 623, 646, 668, 689, 709, 728, 746, 763, 779, 794, 808, 821, 833, 844, 854, 863, 871, 878, 884, 889, 893, 896, 898]
private def rIL_w14LaterGeometryArithmetic7045_126 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_w14LaterGeometryArithmetic7045_126 : cFastB 58 58 28 243 58 58 = 899 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_126 : Nat.sqrt 899 = 29 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_126 : buildCMid 58 58 28 243 (nmin (185 + 1) 58) 0 = cML_w14LaterGeometryArithmetic7045_126 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_126 : buildRInf 35 899 200 1 = rIL_w14LaterGeometryArithmetic7045_126 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_126_0 : pluckerChunk 185 58 58 28 243 35 29 cML_w14LaterGeometryArithmetic7045_126 rIL_w14LaterGeometryArithmetic7045_126 899 26 275 0 0 = (240107, 9084200) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_126_1 : pluckerChunk 185 58 58 28 243 35 29 cML_w14LaterGeometryArithmetic7045_126 rIL_w14LaterGeometryArithmetic7045_126 899 26 249 240107 9084200 = (1619199, 64860342) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_126_2 : pluckerChunk 185 58 58 28 243 35 29 cML_w14LaterGeometryArithmetic7045_126 rIL_w14LaterGeometryArithmetic7045_126 899 26 223 1619199 64860342 = (4069186, 186643468) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_126_3 : pluckerChunk 185 58 58 28 243 35 29 cML_w14LaterGeometryArithmetic7045_126 rIL_w14LaterGeometryArithmetic7045_126 899 26 197 4069186 186643468 = (5987687, 330035574) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_126_4 : pluckerChunk 185 58 58 28 243 35 29 cML_w14LaterGeometryArithmetic7045_126 rIL_w14LaterGeometryArithmetic7045_126 899 26 171 5987687 330035574 = (7298464, 461976240) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_126_5 : pluckerChunk 185 58 58 28 243 35 29 cML_w14LaterGeometryArithmetic7045_126 rIL_w14LaterGeometryArithmetic7045_126 899 26 145 7298464 461976240 = (8001598, 550872155) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_126_6 : pluckerChunk 185 58 58 28 243 35 29 cML_w14LaterGeometryArithmetic7045_126 rIL_w14LaterGeometryArithmetic7045_126 899 26 119 8001598 550872155 = (8162382, 575178209) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_126_7 : pluckerChunk 185 58 58 28 243 35 29 cML_w14LaterGeometryArithmetic7045_126 rIL_w14LaterGeometryArithmetic7045_126 899 26 93 8162382 575178209 = (8162528, 575204506) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_126_8 : pluckerChunk 185 58 58 28 243 35 29 cML_w14LaterGeometryArithmetic7045_126 rIL_w14LaterGeometryArithmetic7045_126 899 26 67 8162528 575204506 = (8162528, 575204506) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_126_9 : pluckerChunk 185 58 58 28 243 35 29 cML_w14LaterGeometryArithmetic7045_126 rIL_w14LaterGeometryArithmetic7045_126 899 26 41 8162528 575204506 = (8162528, 575204506) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_126_10 : pluckerChunk 185 58 58 28 243 35 29 cML_w14LaterGeometryArithmetic7045_126 rIL_w14LaterGeometryArithmetic7045_126 899 26 15 8162528 575204506 = (8162528, 575204506) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_126_11 : pluckerChunk 185 58 58 28 243 35 29 cML_w14LaterGeometryArithmetic7045_126 rIL_w14LaterGeometryArithmetic7045_126 899 15 0 8162528 575204506 = (8162528, 575204506) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_126 : pluckerUGFast 185 58 58 28 243 35 = (8162528, 575204506) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_126 root_w14LaterGeometryArithmetic7045_126 cm_w14LaterGeometryArithmetic7045_126 rl_w14LaterGeometryArithmetic7045_126
  rw [show 58 + 243 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_126_0]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_126_1]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_126_2]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_126_3]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_126_4]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_126_5]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_126_6]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_126_7]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_126_8]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_126_9]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_126_10]
  exact w14LaterGeometryArithmetic7045_126_11

private def cML_w14LaterGeometryArithmetic7045_127 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 521, 548, 574, 599, 623, 646, 668, 689, 709, 728, 746, 763, 779, 794, 808, 821, 833, 844, 854, 863, 871, 878, 884, 889, 893, 896, 898]
private def rIL_w14LaterGeometryArithmetic7045_127 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884]
private theorem cMF_w14LaterGeometryArithmetic7045_127 : cFastB 58 58 28 243 58 58 = 899 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_127 : Nat.sqrt 899 = 29 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_127 : buildCMid 58 58 28 243 (nmin (185 + 1) 58) 0 = cML_w14LaterGeometryArithmetic7045_127 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_127 : buildRInf 8 899 200 1 = rIL_w14LaterGeometryArithmetic7045_127 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_127_0 : pluckerChunk 185 58 58 28 243 8 29 cML_w14LaterGeometryArithmetic7045_127 rIL_w14LaterGeometryArithmetic7045_127 899 26 275 0 0 = (286790, 3106130) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_127_1 : pluckerChunk 185 58 58 28 243 8 29 cML_w14LaterGeometryArithmetic7045_127 rIL_w14LaterGeometryArithmetic7045_127 899 26 249 286790 3106130 = (1963530, 25607823) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_127_2 : pluckerChunk 185 58 58 28 243 8 29 cML_w14LaterGeometryArithmetic7045_127 rIL_w14LaterGeometryArithmetic7045_127 899 26 223 1963530 25607823 = (5080232, 89526065) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_127_3 : pluckerChunk 185 58 58 28 243 8 29 cML_w14LaterGeometryArithmetic7045_127 rIL_w14LaterGeometryArithmetic7045_127 899 26 197 5080232 89526065 = (7757789, 202083142) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_127_4 : pluckerChunk 185 58 58 28 243 8 29 cML_w14LaterGeometryArithmetic7045_127 rIL_w14LaterGeometryArithmetic7045_127 899 26 171 7757789 202083142 = (9831120, 342479502) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_127_5 : pluckerChunk 185 58 58 28 243 8 29 cML_w14LaterGeometryArithmetic7045_127 rIL_w14LaterGeometryArithmetic7045_127 899 26 145 9831120 342479502 = (11296727, 479475582) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_127_6 : pluckerChunk 185 58 58 28 243 8 29 cML_w14LaterGeometryArithmetic7045_127 rIL_w14LaterGeometryArithmetic7045_127 899 26 119 11296727 479475582 = (12154649, 581474865) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_127_7 : pluckerChunk 185 58 58 28 243 8 29 cML_w14LaterGeometryArithmetic7045_127 rIL_w14LaterGeometryArithmetic7045_127 899 26 93 12154649 581474865 = (12451863, 624070001) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_127_8 : pluckerChunk 185 58 58 28 243 8 29 cML_w14LaterGeometryArithmetic7045_127 rIL_w14LaterGeometryArithmetic7045_127 899 26 67 12451863 624070001 = (12470239, 627122094) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_127_9 : pluckerChunk 185 58 58 28 243 8 29 cML_w14LaterGeometryArithmetic7045_127 rIL_w14LaterGeometryArithmetic7045_127 899 26 41 12470239 627122094 = (12470239, 627122094) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_127_10 : pluckerChunk 185 58 58 28 243 8 29 cML_w14LaterGeometryArithmetic7045_127 rIL_w14LaterGeometryArithmetic7045_127 899 26 15 12470239 627122094 = (12470239, 627122094) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_127_11 : pluckerChunk 185 58 58 28 243 8 29 cML_w14LaterGeometryArithmetic7045_127 rIL_w14LaterGeometryArithmetic7045_127 899 15 0 12470239 627122094 = (12470239, 627122094) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_127 : pluckerUGFast 185 58 58 28 243 8 = (12470239, 627122094) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_127 root_w14LaterGeometryArithmetic7045_127 cm_w14LaterGeometryArithmetic7045_127 rl_w14LaterGeometryArithmetic7045_127
  rw [show 58 + 243 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_127_0]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_127_1]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_127_2]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_127_3]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_127_4]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_127_5]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_127_6]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_127_7]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_127_8]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_127_9]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_127_10]
  exact w14LaterGeometryArithmetic7045_127_11

end Koala7000.MiddleBanks

end BundlePiece15

section BundlePiece16

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w14LaterGeometryArithmetic7045_128_0 : triRankChunk 204 90 90 42 70 208 0 = 800836 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_128_1 : triRankChunk 204 90 90 42 70 138 800836 = 6507133 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_128_2 : triRankChunk 204 90 90 42 70 68 6507133 = 21218544 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_128_3 : triRankChunk 204 90 90 42 68 0 21218544 = 29028349 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_128 : triRankFastB 204 277 90 90 42 = 29028349 := by
  apply triRankFastB_of_chunk
  rw [show 277 + 1 = 70 + 208 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_128_0]
  rw [show 208 = 70 + 138 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_128_1]
  rw [show 138 = 70 + 68 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_128_2]
  exact w14LaterGeometryArithmetic7045_128_3

private def cML_w14LaterGeometryArithmetic7045_129 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1246, 1287, 1327, 1366, 1404, 1441, 1477, 1512, 1546, 1579, 1611, 1642, 1672, 1701, 1729, 1756, 1782, 1807, 1831, 1854, 1876, 1897, 1917, 1936, 1954, 1971, 1987, 2002, 2016, 2029, 2041, 2052, 2062, 2071, 2079, 2086, 2092, 2097, 2101, 2104, 2106]
private def rIL_w14LaterGeometryArithmetic7045_129 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061]
private theorem cMF_w14LaterGeometryArithmetic7045_129 : cFastB 90 90 42 367 90 90 = 2107 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_129 : Nat.sqrt 2107 = 45 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_129 : buildCMid 90 90 42 367 (nmin (277 + 1) 90) 0 = cML_w14LaterGeometryArithmetic7045_129 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_129 : buildRInf 2 2107 200 1 = rIL_w14LaterGeometryArithmetic7045_129 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_129_0 : pluckerChunk 277 90 90 42 367 2 45 cML_w14LaterGeometryArithmetic7045_129 rIL_w14LaterGeometryArithmetic7045_129 2107 26 431 0 0 = (456232, 2201044) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_129_1 : pluckerChunk 277 90 90 42 367 2 45 cML_w14LaterGeometryArithmetic7045_129 rIL_w14LaterGeometryArithmetic7045_129 2107 26 405 456232 2201044 = (3213324, 22537275) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_129_2 : pluckerChunk 277 90 90 42 367 2 45 cML_w14LaterGeometryArithmetic7045_129 rIL_w14LaterGeometryArithmetic7045_129 2107 26 379 3213324 22537275 = (10048649, 92804564) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_129_3 : pluckerChunk 277 90 90 42 367 2 45 cML_w14LaterGeometryArithmetic7045_129 rIL_w14LaterGeometryArithmetic7045_129 2107 26 353 10048649 92804564 = (21381793, 255916872) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_129_4 : pluckerChunk 277 90 90 42 367 2 45 cML_w14LaterGeometryArithmetic7045_129 rIL_w14LaterGeometryArithmetic7045_129 2107 26 327 21381793 255916872 = (32700478, 555652893) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_129_5 : pluckerChunk 277 90 90 42 367 2 45 cML_w14LaterGeometryArithmetic7045_129 rIL_w14LaterGeometryArithmetic7045_129 2107 26 301 32700478 555652893 = (42945540, 1023110408) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_129_6 : pluckerChunk 277 90 90 42 367 2 45 cML_w14LaterGeometryArithmetic7045_129 rIL_w14LaterGeometryArithmetic7045_129 2107 26 275 42945540 1023110408 = (51848888, 1644794316) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_129_7 : pluckerChunk 277 90 90 42 367 2 45 cML_w14LaterGeometryArithmetic7045_129 rIL_w14LaterGeometryArithmetic7045_129 2107 26 249 51848888 1644794316 = (59331077, 2360285976) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_129_8 : pluckerChunk 277 90 90 42 367 2 45 cML_w14LaterGeometryArithmetic7045_129 rIL_w14LaterGeometryArithmetic7045_129 2107 26 223 59331077 2360285976 = (65388934, 3095949476) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_129_9 : pluckerChunk 277 90 90 42 367 2 45 cML_w14LaterGeometryArithmetic7045_129 rIL_w14LaterGeometryArithmetic7045_129 2107 26 197 65388934 3095949476 = (70022459, 3777719552) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_129_10 : pluckerChunk 277 90 90 42 367 2 45 cML_w14LaterGeometryArithmetic7045_129 rIL_w14LaterGeometryArithmetic7045_129 2107 26 171 70022459 3777719552 = (73232357, 4331662775) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_129_11 : pluckerChunk 277 90 90 42 367 2 45 cML_w14LaterGeometryArithmetic7045_129 rIL_w14LaterGeometryArithmetic7045_129 2107 26 145 73232357 4331662775 = (75074743, 4695617636) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_129_12 : pluckerChunk 277 90 90 42 367 2 45 cML_w14LaterGeometryArithmetic7045_129 rIL_w14LaterGeometryArithmetic7045_129 2107 26 119 75074743 4695617636 = (75803757, 4857781428) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_129_13 : pluckerChunk 277 90 90 42 367 2 45 cML_w14LaterGeometryArithmetic7045_129 rIL_w14LaterGeometryArithmetic7045_129 2107 26 93 75803757 4857781428 = (75902693, 4882240378) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_129_14 : pluckerChunk 277 90 90 42 367 2 45 cML_w14LaterGeometryArithmetic7045_129 rIL_w14LaterGeometryArithmetic7045_129 2107 26 67 75902693 4882240378 = (75902693, 4882240378) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_129_15 : pluckerChunk 277 90 90 42 367 2 45 cML_w14LaterGeometryArithmetic7045_129 rIL_w14LaterGeometryArithmetic7045_129 2107 26 41 75902693 4882240378 = (75902693, 4882240378) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_129_16 : pluckerChunk 277 90 90 42 367 2 45 cML_w14LaterGeometryArithmetic7045_129 rIL_w14LaterGeometryArithmetic7045_129 2107 26 15 75902693 4882240378 = (75902693, 4882240378) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_129_17 : pluckerChunk 277 90 90 42 367 2 45 cML_w14LaterGeometryArithmetic7045_129 rIL_w14LaterGeometryArithmetic7045_129 2107 15 0 75902693 4882240378 = (75902693, 4882240378) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_129 : pluckerUGFast 277 90 90 42 367 2 = (75902693, 4882240378) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_129 root_w14LaterGeometryArithmetic7045_129 cm_w14LaterGeometryArithmetic7045_129 rl_w14LaterGeometryArithmetic7045_129
  rw [show 90 + 367 = 26 + 431 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_129_0]
  rw [show 431 = 26 + 405 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_129_1]
  rw [show 405 = 26 + 379 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_129_2]
  rw [show 379 = 26 + 353 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_129_3]
  rw [show 353 = 26 + 327 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_129_4]
  rw [show 327 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_129_5]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_129_6]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_129_7]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_129_8]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_129_9]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_129_10]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_129_11]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_129_12]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_129_13]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_129_14]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_129_15]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_129_16]
  exact w14LaterGeometryArithmetic7045_129_17

private theorem w14LaterGeometryArithmetic7045_130_0 : triRankChunk 323 143 143 66 70 370 0 = 1287221 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_130_1 : triRankChunk 323 143 143 66 70 300 1287221 = 9940967 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_130_2 : triRankChunk 323 143 143 66 70 230 9940967 = 34173798 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_130_3 : triRankChunk 323 143 143 66 70 160 34173798 = 81279129 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_130_4 : triRankChunk 323 143 143 66 70 90 81279129 = 148122699 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_130_5 : triRankChunk 323 143 143 66 70 20 148122699 = 179190072 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_130_6 : triRankChunk 323 143 143 66 20 0 179190072 = 179665547 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_130 : triRankFastB 323 439 143 143 66 = 179665547 := by
  apply triRankFastB_of_chunk
  rw [show 439 + 1 = 70 + 370 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_130_0]
  rw [show 370 = 70 + 300 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_130_1]
  rw [show 300 = 70 + 230 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_130_2]
  rw [show 230 = 70 + 160 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_130_3]
  rw [show 160 = 70 + 90 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_130_4]
  rw [show 90 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_130_5]
  exact w14LaterGeometryArithmetic7045_130_6

private def cML_w14LaterGeometryArithmetic7045_131 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2345, 2412, 2479, 2546, 2613, 2680, 2747, 2814, 2881, 2948, 3015, 3081, 3146, 3210, 3273, 3335, 3396, 3456, 3515, 3573, 3630, 3686, 3741, 3795, 3848, 3900, 3951, 4001, 4050, 4098, 4145, 4191, 4236, 4280, 4323, 4365, 4406, 4446, 4485, 4523, 4560, 4596, 4631, 4665, 4698, 4730, 4761, 4791, 4820, 4848, 4875, 4901, 4926, 4950, 4973, 4995, 5016, 5036, 5055, 5073, 5090, 5106, 5121, 5135, 5148, 5160, 5171, 5181, 5190, 5198, 5205, 5211, 5216, 5220, 5223, 5225]
private def rIL_w14LaterGeometryArithmetic7045_131 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971, 3027, 3084, 3141, 3199, 3257, 3316, 3375, 3435, 3495, 3556, 3617, 3679, 3741, 3804, 3867, 3931, 3995, 4060, 4125, 4191, 4257, 4324, 4391, 4459, 4527, 4596, 4665, 4735, 4805, 4876, 4947, 5019, 5091, 5164]
private theorem cMF_w14LaterGeometryArithmetic7045_131 : cFastB 143 143 66 582 143 143 = 5226 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_131 : Nat.sqrt 5226 = 72 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_131 : buildCMid 143 143 66 582 (nmin (439 + 1) 143) 0 = cML_w14LaterGeometryArithmetic7045_131 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_131 : buildRInf 10 5226 200 1 = rIL_w14LaterGeometryArithmetic7045_131 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_0 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 699 0 0 = (722498, 9262770) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_1 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 673 722498 9262770 = (5177286, 77643699) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_2 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 647 5177286 77643699 = (16495089, 283638090) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_3 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 621 16495089 283638090 = (37387737, 725755182) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_4 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 595 37387737 725755182 = (70148166, 1518447248) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_5 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 569 70148166 1518447248 = (114556557, 2785361192) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_6 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 543 114556557 2785361192 = (159038393, 4631996002) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_7 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 517 159038393 4631996002 = (200983442, 7141689912) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_8 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 491 200983442 7141689912 = (239875230, 10330530675) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_9 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 465 239875230 10330530675 = (275385957, 14118969616) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_10 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 439 275385957 14118969616 = (307376539, 18358282941) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_11 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 413 307376539 18358282941 = (335834345, 22867426398) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_12 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 387 335834345 22867426398 = (360759375, 27462695635) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_13 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 361 360759375 27462695635 = (382151629, 31960386300) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_14 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 335 382151629 31960386300 = (400011107, 36176794041) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_15 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 309 400011107 36176794041 = (414337809, 39928214506) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_16 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 283 414337809 39928214506 = (425133519, 43031482055) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_17 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 257 425133519 43031482055 = (432510070, 45339417677) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_18 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 231 432510070 45339417677 = (436869633, 46814776219) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_19 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 205 436869633 46814776219 = (438853732, 47538713619) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_20 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 179 438853732 47538713619 = (439332379, 47726856706) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_21 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 153 439332379 47726856706 = (439340663, 47730360936) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_22 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 127 439340663 47730360936 = (439340663, 47730360936) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_23 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 101 439340663 47730360936 = (439340663, 47730360936) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_24 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 75 439340663 47730360936 = (439340663, 47730360936) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_25 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 49 439340663 47730360936 = (439340663, 47730360936) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_26 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 26 23 439340663 47730360936 = (439340663, 47730360936) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_131_27 : pluckerChunk 439 143 143 66 582 10 72 cML_w14LaterGeometryArithmetic7045_131 rIL_w14LaterGeometryArithmetic7045_131 5226 23 0 439340663 47730360936 = (439340663, 47730360936) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_131 : pluckerUGFast 439 143 143 66 582 10 = (439340663, 47730360936) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_131 root_w14LaterGeometryArithmetic7045_131 cm_w14LaterGeometryArithmetic7045_131 rl_w14LaterGeometryArithmetic7045_131
  rw [show 143 + 582 = 26 + 699 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_0]
  rw [show 699 = 26 + 673 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_1]
  rw [show 673 = 26 + 647 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_2]
  rw [show 647 = 26 + 621 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_3]
  rw [show 621 = 26 + 595 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_4]
  rw [show 595 = 26 + 569 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_5]
  rw [show 569 = 26 + 543 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_6]
  rw [show 543 = 26 + 517 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_7]
  rw [show 517 = 26 + 491 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_8]
  rw [show 491 = 26 + 465 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_9]
  rw [show 465 = 26 + 439 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_10]
  rw [show 439 = 26 + 413 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_11]
  rw [show 413 = 26 + 387 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_12]
  rw [show 387 = 26 + 361 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_13]
  rw [show 361 = 26 + 335 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_14]
  rw [show 335 = 26 + 309 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_15]
  rw [show 309 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_16]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_17]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_18]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_19]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_20]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_21]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_22]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_23]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_24]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_25]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_131_26]
  exact w14LaterGeometryArithmetic7045_131_27

private theorem w14LaterGeometryArithmetic7045_132_0 : triRankChunk 61 26 25 12 70 14 0 = 218867 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_132_1 : triRankChunk 61 26 25 12 14 0 218867 = 247519 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_132 : triRankFastB 61 83 26 25 12 = 247519 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_132_0]
  exact w14LaterGeometryArithmetic7045_132_1

private def cML_w14LaterGeometryArithmetic7045_133 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192]
private def rIL_w14LaterGeometryArithmetic7045_133 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192]
private theorem cMF_w14LaterGeometryArithmetic7045_133 : cFastB 26 25 12 109 25 26 = 194 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_133 : Nat.sqrt 194 = 13 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_133 : buildCMid 26 25 12 109 (nmin (83 + 1) 25) 0 = cML_w14LaterGeometryArithmetic7045_133 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_133 : buildRInf 3 194 200 1 = rIL_w14LaterGeometryArithmetic7045_133 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_133_0 : pluckerChunk 83 26 25 12 109 3 13 cML_w14LaterGeometryArithmetic7045_133 rIL_w14LaterGeometryArithmetic7045_133 194 26 109 0 0 = (119077, 697136) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_133_1 : pluckerChunk 83 26 25 12 109 3 13 cML_w14LaterGeometryArithmetic7045_133 rIL_w14LaterGeometryArithmetic7045_133 194 26 83 119077 697136 = (391973, 5103474) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_133_2 : pluckerChunk 83 26 25 12 109 3 13 cML_w14LaterGeometryArithmetic7045_133 rIL_w14LaterGeometryArithmetic7045_133 194 26 57 391973 5103474 = (536689, 10951407) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_133_3 : pluckerChunk 83 26 25 12 109 3 13 cML_w14LaterGeometryArithmetic7045_133 rIL_w14LaterGeometryArithmetic7045_133 194 26 31 536689 10951407 = (563669, 12618593) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_133_4 : pluckerChunk 83 26 25 12 109 3 13 cML_w14LaterGeometryArithmetic7045_133 rIL_w14LaterGeometryArithmetic7045_133 194 26 5 563669 12618593 = (563669, 12618593) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_133_5 : pluckerChunk 83 26 25 12 109 3 13 cML_w14LaterGeometryArithmetic7045_133 rIL_w14LaterGeometryArithmetic7045_133 194 5 0 563669 12618593 = (563669, 12618593) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_133 : pluckerUGFast 83 26 25 12 109 3 = (563669, 12618593) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_133 root_w14LaterGeometryArithmetic7045_133 cm_w14LaterGeometryArithmetic7045_133 rl_w14LaterGeometryArithmetic7045_133
  rw [show 26 + 109 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_133_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_133_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_133_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_133_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_133_4]
  exact w14LaterGeometryArithmetic7045_133_5

private def cML_w14LaterGeometryArithmetic7045_134 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_w14LaterGeometryArithmetic7045_134 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem cMF_w14LaterGeometryArithmetic7045_134 : cFastB 65 65 31 269 65 65 = 1120 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_134 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_134 : buildCMid 65 65 31 269 (nmin (204 + 1) 65) 0 = cML_w14LaterGeometryArithmetic7045_134 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_134 : buildRInf 59 1120 200 1 = rIL_w14LaterGeometryArithmetic7045_134 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_134_0 : pluckerChunk 204 65 65 31 269 59 33 cML_w14LaterGeometryArithmetic7045_134 rIL_w14LaterGeometryArithmetic7045_134 1120 26 308 0 0 = (231462, 14312388) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_134_1 : pluckerChunk 204 65 65 31 269 59 33 cML_w14LaterGeometryArithmetic7045_134 rIL_w14LaterGeometryArithmetic7045_134 1120 26 282 231462 14312388 = (1555434, 99642093) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_134_2 : pluckerChunk 204 65 65 31 269 59 33 cML_w14LaterGeometryArithmetic7045_134 rIL_w14LaterGeometryArithmetic7045_134 1120 26 256 1555434 99642093 = (4287730, 291650339) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_134_3 : pluckerChunk 204 65 65 31 269 59 33 cML_w14LaterGeometryArithmetic7045_134 rIL_w14LaterGeometryArithmetic7045_134 1120 26 230 4287730 291650339 = (6610336, 506924359) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_134_4 : pluckerChunk 204 65 65 31 269 59 33 cML_w14LaterGeometryArithmetic7045_134 rIL_w14LaterGeometryArithmetic7045_134 1120 26 204 6610336 506924359 = (8175822, 692685571) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_134_5 : pluckerChunk 204 65 65 31 269 59 33 cML_w14LaterGeometryArithmetic7045_134 rIL_w14LaterGeometryArithmetic7045_134 1120 26 178 8175822 692685571 = (8985103, 809687956) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_134_6 : pluckerChunk 204 65 65 31 269 59 33 cML_w14LaterGeometryArithmetic7045_134 rIL_w14LaterGeometryArithmetic7045_134 1120 26 152 8985103 809687956 = (9152569, 838121399) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_134_7 : pluckerChunk 204 65 65 31 269 59 33 cML_w14LaterGeometryArithmetic7045_134 rIL_w14LaterGeometryArithmetic7045_134 1120 26 126 9152569 838121399 = (9152606, 838128832) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_134_8 : pluckerChunk 204 65 65 31 269 59 33 cML_w14LaterGeometryArithmetic7045_134 rIL_w14LaterGeometryArithmetic7045_134 1120 26 100 9152606 838128832 = (9152606, 838128832) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_134_9 : pluckerChunk 204 65 65 31 269 59 33 cML_w14LaterGeometryArithmetic7045_134 rIL_w14LaterGeometryArithmetic7045_134 1120 26 74 9152606 838128832 = (9152606, 838128832) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_134_10 : pluckerChunk 204 65 65 31 269 59 33 cML_w14LaterGeometryArithmetic7045_134 rIL_w14LaterGeometryArithmetic7045_134 1120 26 48 9152606 838128832 = (9152606, 838128832) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_134_11 : pluckerChunk 204 65 65 31 269 59 33 cML_w14LaterGeometryArithmetic7045_134 rIL_w14LaterGeometryArithmetic7045_134 1120 26 22 9152606 838128832 = (9152606, 838128832) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_134_12 : pluckerChunk 204 65 65 31 269 59 33 cML_w14LaterGeometryArithmetic7045_134 rIL_w14LaterGeometryArithmetic7045_134 1120 22 0 9152606 838128832 = (9152606, 838128832) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_134 : pluckerUGFast 204 65 65 31 269 59 = (9152606, 838128832) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_134 root_w14LaterGeometryArithmetic7045_134 cm_w14LaterGeometryArithmetic7045_134 rl_w14LaterGeometryArithmetic7045_134
  rw [show 65 + 269 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_134_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_134_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_134_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_134_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_134_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_134_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_134_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_134_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_134_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_134_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_134_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_134_11]
  exact w14LaterGeometryArithmetic7045_134_12

private theorem w14LaterGeometryArithmetic7045_135_0 : triRankChunk 134 57 57 26 70 114 0 = 463879 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_135_1 : triRankChunk 134 57 57 26 70 44 463879 = 3811140 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_135_2 : triRankChunk 134 57 57 26 44 0 3811140 = 5229525 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_135 : triRankFastB 134 183 57 57 26 = 5229525 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 70 + 114 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_135_0]
  rw [show 114 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_135_1]
  exact w14LaterGeometryArithmetic7045_135_2

end Koala7000.MiddleBanks

end BundlePiece16

section BundlePiece17

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w14LaterGeometryArithmetic7045_136 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_w14LaterGeometryArithmetic7045_136 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 720, 765, 811, 857]
private theorem cMF_w14LaterGeometryArithmetic7045_136 : cFastB 57 57 26 240 57 57 = 864 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_136 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_136 : buildCMid 57 57 26 240 (nmin (183 + 1) 57) 0 = cML_w14LaterGeometryArithmetic7045_136 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_136 : buildRInf 29 864 200 1 = rIL_w14LaterGeometryArithmetic7045_136 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_136_0 : pluckerChunk 183 57 57 26 240 29 29 cML_w14LaterGeometryArithmetic7045_136 rIL_w14LaterGeometryArithmetic7045_136 864 26 271 0 0 = (247023, 7863582) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_136_1 : pluckerChunk 183 57 57 26 240 29 29 cML_w14LaterGeometryArithmetic7045_136 rIL_w14LaterGeometryArithmetic7045_136 864 26 245 247023 7863582 = (1670211, 56878008) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_136_2 : pluckerChunk 183 57 57 26 240 29 29 cML_w14LaterGeometryArithmetic7045_136 rIL_w14LaterGeometryArithmetic7045_136 864 26 219 1670211 56878008 = (4125384, 165816047) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_136_3 : pluckerChunk 183 57 57 26 240 29 29 cML_w14LaterGeometryArithmetic7045_136 rIL_w14LaterGeometryArithmetic7045_136 864 26 193 4125384 165816047 = (6049176, 299862843) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_136_4 : pluckerChunk 183 57 57 26 240 29 29 cML_w14LaterGeometryArithmetic7045_136 rIL_w14LaterGeometryArithmetic7045_136 864 26 167 6049176 299862843 = (7388904, 427939207) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_136_5 : pluckerChunk 183 57 57 26 240 29 29 cML_w14LaterGeometryArithmetic7045_136 rIL_w14LaterGeometryArithmetic7045_136 864 26 141 7388904 427939207 = (8144569, 519673484) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_136_6 : pluckerChunk 183 57 57 26 240 29 29 cML_w14LaterGeometryArithmetic7045_136 rIL_w14LaterGeometryArithmetic7045_136 864 26 115 8144569 519673484 = (8354584, 550417107) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_136_7 : pluckerChunk 183 57 57 26 240 29 29 cML_w14LaterGeometryArithmetic7045_136 rIL_w14LaterGeometryArithmetic7045_136 864 26 89 8354584 550417107 = (8356330, 550718867) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_136_8 : pluckerChunk 183 57 57 26 240 29 29 cML_w14LaterGeometryArithmetic7045_136 rIL_w14LaterGeometryArithmetic7045_136 864 26 63 8356330 550718867 = (8356330, 550718867) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_136_9 : pluckerChunk 183 57 57 26 240 29 29 cML_w14LaterGeometryArithmetic7045_136 rIL_w14LaterGeometryArithmetic7045_136 864 26 37 8356330 550718867 = (8356330, 550718867) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_136_10 : pluckerChunk 183 57 57 26 240 29 29 cML_w14LaterGeometryArithmetic7045_136 rIL_w14LaterGeometryArithmetic7045_136 864 26 11 8356330 550718867 = (8356330, 550718867) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_136_11 : pluckerChunk 183 57 57 26 240 29 29 cML_w14LaterGeometryArithmetic7045_136 rIL_w14LaterGeometryArithmetic7045_136 864 11 0 8356330 550718867 = (8356330, 550718867) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_136 : pluckerUGFast 183 57 57 26 240 29 = (8356330, 550718867) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_136 root_w14LaterGeometryArithmetic7045_136 cm_w14LaterGeometryArithmetic7045_136 rl_w14LaterGeometryArithmetic7045_136
  rw [show 57 + 240 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_136_0]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_136_1]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_136_2]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_136_3]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_136_4]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_136_5]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_136_6]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_136_7]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_136_8]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_136_9]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_136_10]
  exact w14LaterGeometryArithmetic7045_136_11

private def cML_w14LaterGeometryArithmetic7045_137 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_w14LaterGeometryArithmetic7045_137 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841]
private theorem cMF_w14LaterGeometryArithmetic7045_137 : cFastB 57 57 26 240 57 57 = 864 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_137 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_137 : buildCMid 57 57 26 240 (nmin (183 + 1) 57) 0 = cML_w14LaterGeometryArithmetic7045_137 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_137 : buildRInf 14 864 200 1 = rIL_w14LaterGeometryArithmetic7045_137 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_137_0 : pluckerChunk 183 57 57 26 240 14 29 cML_w14LaterGeometryArithmetic7045_137 rIL_w14LaterGeometryArithmetic7045_137 864 26 271 0 0 = (272958, 4594302) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_137_1 : pluckerChunk 183 57 57 26 240 14 29 cML_w14LaterGeometryArithmetic7045_137 rIL_w14LaterGeometryArithmetic7045_137 864 26 245 272958 4594302 = (1861506, 35453643) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_137_2 : pluckerChunk 183 57 57 26 240 14 29 cML_w14LaterGeometryArithmetic7045_137 rIL_w14LaterGeometryArithmetic7045_137 864 26 219 1861506 35453643 = (4672311, 114931134) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_137_3 : pluckerChunk 183 57 57 26 240 14 29 cML_w14LaterGeometryArithmetic7045_137 rIL_w14LaterGeometryArithmetic7045_137 864 26 193 4672311 114931134 = (6978756, 236079139) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_137_4 : pluckerChunk 183 57 57 26 240 14 29 cML_w14LaterGeometryArithmetic7045_137 rIL_w14LaterGeometryArithmetic7045_137 864 26 167 6978756 236079139 = (8701152, 371154131) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_137_5 : pluckerChunk 183 57 57 26 240 14 29 cML_w14LaterGeometryArithmetic7045_137 rIL_w14LaterGeometryArithmetic7045_137 864 26 141 8701152 371154131 = (9839484, 489786099) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_137_6 : pluckerChunk 183 57 57 26 240 14 29 cML_w14LaterGeometryArithmetic7045_137 rIL_w14LaterGeometryArithmetic7045_137 864 26 115 9839484 489786099 = (10395537, 561845251) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_137_7 : pluckerChunk 183 57 57 26 240 14 29 cML_w14LaterGeometryArithmetic7045_137 rIL_w14LaterGeometryArithmetic7045_137 864 26 89 10395537 561845251 = (10493596, 576895103) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_137_8 : pluckerChunk 183 57 57 26 240 14 29 cML_w14LaterGeometryArithmetic7045_137 rIL_w14LaterGeometryArithmetic7045_137 864 26 63 10493596 576895103 = (10493596, 576895103) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_137_9 : pluckerChunk 183 57 57 26 240 14 29 cML_w14LaterGeometryArithmetic7045_137 rIL_w14LaterGeometryArithmetic7045_137 864 26 37 10493596 576895103 = (10493596, 576895103) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_137_10 : pluckerChunk 183 57 57 26 240 14 29 cML_w14LaterGeometryArithmetic7045_137 rIL_w14LaterGeometryArithmetic7045_137 864 26 11 10493596 576895103 = (10493596, 576895103) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_137_11 : pluckerChunk 183 57 57 26 240 14 29 cML_w14LaterGeometryArithmetic7045_137 rIL_w14LaterGeometryArithmetic7045_137 864 11 0 10493596 576895103 = (10493596, 576895103) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_137 : pluckerUGFast 183 57 57 26 240 14 = (10493596, 576895103) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_137 root_w14LaterGeometryArithmetic7045_137 cm_w14LaterGeometryArithmetic7045_137 rl_w14LaterGeometryArithmetic7045_137
  rw [show 57 + 240 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_137_0]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_137_1]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_137_2]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_137_3]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_137_4]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_137_5]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_137_6]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_137_7]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_137_8]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_137_9]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_137_10]
  exact w14LaterGeometryArithmetic7045_137_11

private def cML_w14LaterGeometryArithmetic7045_138 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_w14LaterGeometryArithmetic7045_138 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762]
private theorem cMF_w14LaterGeometryArithmetic7045_138 : cFastB 54 54 25 227 54 54 = 780 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_138 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_138 : buildCMid 54 54 25 227 (nmin (173 + 1) 54) 0 = cML_w14LaterGeometryArithmetic7045_138 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_138 : buildRInf 22 780 200 1 = rIL_w14LaterGeometryArithmetic7045_138 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_138_0 : pluckerChunk 173 54 54 25 227 22 27 cML_w14LaterGeometryArithmetic7045_138 rIL_w14LaterGeometryArithmetic7045_138 780 26 255 0 0 = (241836, 6005712) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_138_1 : pluckerChunk 173 54 54 25 227 22 27 cML_w14LaterGeometryArithmetic7045_138 rIL_w14LaterGeometryArithmetic7045_138 780 26 229 241836 6005712 = (1631952, 44154699) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_138_2 : pluckerChunk 173 54 54 25 227 22 27 cML_w14LaterGeometryArithmetic7045_138 rIL_w14LaterGeometryArithmetic7045_138 780 26 203 1631952 44154699 = (3806394, 129469974) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_138_3 : pluckerChunk 173 54 54 25 227 22 27 cML_w14LaterGeometryArithmetic7045_138 rIL_w14LaterGeometryArithmetic7045_138 780 26 177 3806394 129469974 = (5463868, 237212882) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_138_4 : pluckerChunk 173 54 54 25 227 22 27 cML_w14LaterGeometryArithmetic7045_138 rIL_w14LaterGeometryArithmetic7045_138 780 26 151 5463868 237212882 = (6594062, 339924998) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_138_5 : pluckerChunk 173 54 54 25 227 22 27 cML_w14LaterGeometryArithmetic7045_138 rIL_w14LaterGeometryArithmetic7045_138 780 26 125 6594062 339924998 = (7197015, 410191527) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_138_6 : pluckerChunk 173 54 54 25 227 22 27 cML_w14LaterGeometryArithmetic7045_138 rIL_w14LaterGeometryArithmetic7045_138 780 26 99 7197015 410191527 = (7330120, 428939190) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_138_7 : pluckerChunk 173 54 54 25 227 22 27 cML_w14LaterGeometryArithmetic7045_138 rIL_w14LaterGeometryArithmetic7045_138 780 26 73 7330120 428939190 = (7330213, 428954898) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_138_8 : pluckerChunk 173 54 54 25 227 22 27 cML_w14LaterGeometryArithmetic7045_138 rIL_w14LaterGeometryArithmetic7045_138 780 26 47 7330213 428954898 = (7330213, 428954898) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_138_9 : pluckerChunk 173 54 54 25 227 22 27 cML_w14LaterGeometryArithmetic7045_138 rIL_w14LaterGeometryArithmetic7045_138 780 26 21 7330213 428954898 = (7330213, 428954898) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_138_10 : pluckerChunk 173 54 54 25 227 22 27 cML_w14LaterGeometryArithmetic7045_138 rIL_w14LaterGeometryArithmetic7045_138 780 21 0 7330213 428954898 = (7330213, 428954898) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_138 : pluckerUGFast 173 54 54 25 227 22 = (7330213, 428954898) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_138 root_w14LaterGeometryArithmetic7045_138 cm_w14LaterGeometryArithmetic7045_138 rl_w14LaterGeometryArithmetic7045_138
  rw [show 54 + 227 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_138_0]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_138_1]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_138_2]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_138_3]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_138_4]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_138_5]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_138_6]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_138_7]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_138_8]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_138_9]
  exact w14LaterGeometryArithmetic7045_138_10

private def cML_w14LaterGeometryArithmetic7045_139 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_w14LaterGeometryArithmetic7045_139 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853]
private theorem cMF_w14LaterGeometryArithmetic7045_139 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_139 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_139 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_w14LaterGeometryArithmetic7045_139 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_139 : buildRInf 23 864 200 1 = rIL_w14LaterGeometryArithmetic7045_139 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_139_0 : pluckerChunk 184 57 57 26 241 23 29 cML_w14LaterGeometryArithmetic7045_139 rIL_w14LaterGeometryArithmetic7045_139 864 26 272 0 0 = (259126, 6693868) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_139_1 : pluckerChunk 184 57 57 26 241 23 29 cML_w14LaterGeometryArithmetic7045_139 rIL_w14LaterGeometryArithmetic7045_139 864 26 246 259126 6693868 = (1759482, 49353621) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_139_2 : pluckerChunk 184 57 57 26 241 23 29 cML_w14LaterGeometryArithmetic7045_139 rIL_w14LaterGeometryArithmetic7045_139 864 26 220 1759482 49353621 = (4372845, 149190107) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_139_3 : pluckerChunk 184 57 57 26 241 23 29 cML_w14LaterGeometryArithmetic7045_139 rIL_w14LaterGeometryArithmetic7045_139 864 26 194 4372845 149190107 = (6459371, 281528937) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_139_4 : pluckerChunk 184 57 57 26 241 23 29 cML_w14LaterGeometryArithmetic7045_139 rIL_w14LaterGeometryArithmetic7045_139 864 26 168 6459371 281528937 = (7961833, 415775439) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_139_5 : pluckerChunk 184 57 57 26 241 23 29 cML_w14LaterGeometryArithmetic7045_139 rIL_w14LaterGeometryArithmetic7045_139 864 26 142 7961833 415775439 = (8880231, 521558285) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_139_6 : pluckerChunk 184 57 57 26 241 23 29 cML_w14LaterGeometryArithmetic7045_139 rIL_w14LaterGeometryArithmetic7045_139 864 26 116 8880231 521558285 = (9226720, 570243458) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_139_7 : pluckerChunk 184 57 57 26 241 23 29 cML_w14LaterGeometryArithmetic7045_139 rIL_w14LaterGeometryArithmetic7045_139 864 26 90 9226720 570243458 = (9245745, 573377287) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_139_8 : pluckerChunk 184 57 57 26 241 23 29 cML_w14LaterGeometryArithmetic7045_139 rIL_w14LaterGeometryArithmetic7045_139 864 26 64 9245745 573377287 = (9245745, 573377287) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_139_9 : pluckerChunk 184 57 57 26 241 23 29 cML_w14LaterGeometryArithmetic7045_139 rIL_w14LaterGeometryArithmetic7045_139 864 26 38 9245745 573377287 = (9245745, 573377287) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_139_10 : pluckerChunk 184 57 57 26 241 23 29 cML_w14LaterGeometryArithmetic7045_139 rIL_w14LaterGeometryArithmetic7045_139 864 26 12 9245745 573377287 = (9245745, 573377287) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_139_11 : pluckerChunk 184 57 57 26 241 23 29 cML_w14LaterGeometryArithmetic7045_139 rIL_w14LaterGeometryArithmetic7045_139 864 12 0 9245745 573377287 = (9245745, 573377287) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_139 : pluckerUGFast 184 57 57 26 241 23 = (9245745, 573377287) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_139 root_w14LaterGeometryArithmetic7045_139 cm_w14LaterGeometryArithmetic7045_139 rl_w14LaterGeometryArithmetic7045_139
  rw [show 57 + 241 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_139_0]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_139_1]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_139_2]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_139_3]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_139_4]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_139_5]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_139_6]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_139_7]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_139_8]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_139_9]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_139_10]
  exact w14LaterGeometryArithmetic7045_139_11

private def cML_w14LaterGeometryArithmetic7045_140 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_w14LaterGeometryArithmetic7045_140 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828]
private theorem cMF_w14LaterGeometryArithmetic7045_140 : cFastB 58 58 23 246 58 58 = 864 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_140 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_140 : buildCMid 58 58 23 246 (nmin (188 + 1) 58) 0 = cML_w14LaterGeometryArithmetic7045_140 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_140 : buildRInf 21 864 200 1 = rIL_w14LaterGeometryArithmetic7045_140 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_140_0 : pluckerChunk 188 58 58 23 246 21 29 cML_w14LaterGeometryArithmetic7045_140 rIL_w14LaterGeometryArithmetic7045_140 864 26 278 0 0 = (269500, 6422660) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_140_1 : pluckerChunk 188 58 58 23 246 21 29 cML_w14LaterGeometryArithmetic7045_140 rIL_w14LaterGeometryArithmetic7045_140 864 26 252 269500 6422660 = (1834048, 47793699) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_140_2 : pluckerChunk 188 58 58 23 246 21 29 cML_w14LaterGeometryArithmetic7045_140 rIL_w14LaterGeometryArithmetic7045_140 864 26 226 1834048 47793699 = (4567439, 145829937) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_140_3 : pluckerChunk 188 58 58 23 246 21 29 cML_w14LaterGeometryArithmetic7045_140 rIL_w14LaterGeometryArithmetic7045_140 864 26 200 4567439 145829937 = (6793143, 281097121) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_140_4 : pluckerChunk 188 58 58 23 246 21 29 cML_w14LaterGeometryArithmetic7045_140 rIL_w14LaterGeometryArithmetic7045_140 864 26 174 6793143 281097121 = (8434783, 423465009) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_140_5 : pluckerChunk 188 58 58 23 246 21 29 cML_w14LaterGeometryArithmetic7045_140 rIL_w14LaterGeometryArithmetic7045_140 864 26 148 8434783 423465009 = (9492359, 542562273) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_140_6 : pluckerChunk 188 58 58 23 246 21 29 cML_w14LaterGeometryArithmetic7045_140 rIL_w14LaterGeometryArithmetic7045_140 864 26 122 9492359 542562273 = (9969035, 608454171) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_140_7 : pluckerChunk 188 58 58 23 246 21 29 cML_w14LaterGeometryArithmetic7045_140 rIL_w14LaterGeometryArithmetic7045_140 864 26 96 9969035 608454171 = (10025095, 617558198) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_140_8 : pluckerChunk 188 58 58 23 246 21 29 cML_w14LaterGeometryArithmetic7045_140 rIL_w14LaterGeometryArithmetic7045_140 864 26 70 10025095 617558198 = (10025095, 617558198) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_140_9 : pluckerChunk 188 58 58 23 246 21 29 cML_w14LaterGeometryArithmetic7045_140 rIL_w14LaterGeometryArithmetic7045_140 864 26 44 10025095 617558198 = (10025095, 617558198) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_140_10 : pluckerChunk 188 58 58 23 246 21 29 cML_w14LaterGeometryArithmetic7045_140 rIL_w14LaterGeometryArithmetic7045_140 864 26 18 10025095 617558198 = (10025095, 617558198) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_140_11 : pluckerChunk 188 58 58 23 246 21 29 cML_w14LaterGeometryArithmetic7045_140 rIL_w14LaterGeometryArithmetic7045_140 864 18 0 10025095 617558198 = (10025095, 617558198) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_140 : pluckerUGFast 188 58 58 23 246 21 = (10025095, 617558198) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_140 root_w14LaterGeometryArithmetic7045_140 cm_w14LaterGeometryArithmetic7045_140 rl_w14LaterGeometryArithmetic7045_140
  rw [show 58 + 246 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_140_0]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_140_1]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_140_2]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_140_3]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_140_4]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_140_5]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_140_6]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_140_7]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_140_8]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_140_9]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_140_10]
  exact w14LaterGeometryArithmetic7045_140_11

private theorem w14LaterGeometryArithmetic7045_141_0 : triRankChunk 124 52 52 21 70 100 0 = 414619 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_141_1 : triRankChunk 124 52 52 21 70 30 414619 = 3177559 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_141_2 : triRankChunk 124 52 52 21 30 0 3177559 = 3673109 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_141 : triRankFastB 124 169 52 52 21 = 3673109 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 70 + 100 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_141_0]
  rw [show 100 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_141_1]
  exact w14LaterGeometryArithmetic7045_141_2

private def cML_w14LaterGeometryArithmetic7045_142 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_w14LaterGeometryArithmetic7045_142 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677]
private theorem cMF_w14LaterGeometryArithmetic7045_142 : cFastB 52 52 21 221 52 52 = 704 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_142 : Nat.sqrt 704 = 26 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_142 : buildCMid 52 52 21 221 (nmin (169 + 1) 52) 0 = cML_w14LaterGeometryArithmetic7045_142 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_142 : buildRInf 18 704 200 1 = rIL_w14LaterGeometryArithmetic7045_142 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_142_0 : pluckerChunk 169 52 52 21 221 18 26 cML_w14LaterGeometryArithmetic7045_142 rIL_w14LaterGeometryArithmetic7045_142 704 26 247 0 0 = (241836, 5038368) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_142_1 : pluckerChunk 169 52 52 21 221 18 26 cML_w14LaterGeometryArithmetic7045_142 rIL_w14LaterGeometryArithmetic7045_142 704 26 221 241836 5038368 = (1622582, 37512687) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_142_2 : pluckerChunk 169 52 52 21 221 18 26 cML_w14LaterGeometryArithmetic7045_142 rIL_w14LaterGeometryArithmetic7045_142 704 26 195 1622582 37512687 = (3578972, 109725978) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_142_3 : pluckerChunk 169 52 52 21 221 18 26 cML_w14LaterGeometryArithmetic7045_142 rIL_w14LaterGeometryArithmetic7045_142 704 26 169 3578972 109725978 = (5060738, 202709518) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_142_4 : pluckerChunk 169 52 52 21 221 18 26 cML_w14LaterGeometryArithmetic7045_142 rIL_w14LaterGeometryArithmetic7045_142 704 26 143 5060738 202709518 = (6066600, 291841210) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_142_5 : pluckerChunk 169 52 52 21 221 18 26 cML_w14LaterGeometryArithmetic7045_142 rIL_w14LaterGeometryArithmetic7045_142 704 26 117 6066600 291841210 = (6596597, 352377751) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_142_6 : pluckerChunk 169 52 52 21 221 18 26 cML_w14LaterGeometryArithmetic7045_142 rIL_w14LaterGeometryArithmetic7045_142 704 26 91 6596597 352377751 = (6707331, 367695367) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_142_7 : pluckerChunk 169 52 52 21 221 18 26 cML_w14LaterGeometryArithmetic7045_142 rIL_w14LaterGeometryArithmetic7045_142 704 26 65 6707331 367695367 = (6707358, 367699857) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_142_8 : pluckerChunk 169 52 52 21 221 18 26 cML_w14LaterGeometryArithmetic7045_142 rIL_w14LaterGeometryArithmetic7045_142 704 26 39 6707358 367699857 = (6707358, 367699857) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_142_9 : pluckerChunk 169 52 52 21 221 18 26 cML_w14LaterGeometryArithmetic7045_142 rIL_w14LaterGeometryArithmetic7045_142 704 26 13 6707358 367699857 = (6707358, 367699857) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_142_10 : pluckerChunk 169 52 52 21 221 18 26 cML_w14LaterGeometryArithmetic7045_142 rIL_w14LaterGeometryArithmetic7045_142 704 13 0 6707358 367699857 = (6707358, 367699857) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_142 : pluckerUGFast 169 52 52 21 221 18 = (6707358, 367699857) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_142 root_w14LaterGeometryArithmetic7045_142 cm_w14LaterGeometryArithmetic7045_142 rl_w14LaterGeometryArithmetic7045_142
  rw [show 52 + 221 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_142_0]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_142_1]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_142_2]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_142_3]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_142_4]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_142_5]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_142_6]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_142_7]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_142_8]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_142_9]
  exact w14LaterGeometryArithmetic7045_142_10

private def cML_w14LaterGeometryArithmetic7045_143 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_w14LaterGeometryArithmetic7045_143 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676]
private theorem cMF_w14LaterGeometryArithmetic7045_143 : cFastB 52 52 21 221 52 52 = 704 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_143 : Nat.sqrt 704 = 26 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_143 : buildCMid 52 52 21 221 (nmin (169 + 1) 52) 0 = cML_w14LaterGeometryArithmetic7045_143 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_143 : buildRInf 21 704 200 1 = rIL_w14LaterGeometryArithmetic7045_143 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_143_0 : pluckerChunk 169 52 52 21 221 21 26 cML_w14LaterGeometryArithmetic7045_143 rIL_w14LaterGeometryArithmetic7045_143 704 26 247 0 0 = (236649, 5640354) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_143_1 : pluckerChunk 169 52 52 21 221 21 26 cML_w14LaterGeometryArithmetic7045_143 rIL_w14LaterGeometryArithmetic7045_143 704 26 221 236649 5640354 = (1584533, 41389920) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_143_2 : pluckerChunk 169 52 52 21 221 21 26 cML_w14LaterGeometryArithmetic7045_143 rIL_w14LaterGeometryArithmetic7045_143 704 26 195 1584533 41389920 = (3481191, 117590976) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_143_3 : pluckerChunk 169 52 52 21 221 21 26 cML_w14LaterGeometryArithmetic7045_143 rIL_w14LaterGeometryArithmetic7045_143 704 26 169 3481191 117590976 = (4902169, 211505576) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_143_4 : pluckerChunk 169 52 52 21 221 21 26 cML_w14LaterGeometryArithmetic7045_143 rIL_w14LaterGeometryArithmetic7045_143 704 26 143 4902169 211505576 = (5847243, 298407352) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_143_5 : pluckerChunk 169 52 52 21 221 21 26 cML_w14LaterGeometryArithmetic7045_143 rIL_w14LaterGeometryArithmetic7045_143 704 26 117 5847243 298407352 = (6316669, 353577667) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_143_6 : pluckerChunk 169 52 52 21 221 21 26 cML_w14LaterGeometryArithmetic7045_143 rIL_w14LaterGeometryArithmetic7045_143 704 26 91 6316669 353577667 = (6392134, 364241618) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_143_7 : pluckerChunk 169 52 52 21 221 21 26 cML_w14LaterGeometryArithmetic7045_143 rIL_w14LaterGeometryArithmetic7045_143 704 26 65 6392134 364241618 = (6392134, 364241618) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_143_8 : pluckerChunk 169 52 52 21 221 21 26 cML_w14LaterGeometryArithmetic7045_143 rIL_w14LaterGeometryArithmetic7045_143 704 26 39 6392134 364241618 = (6392134, 364241618) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_143_9 : pluckerChunk 169 52 52 21 221 21 26 cML_w14LaterGeometryArithmetic7045_143 rIL_w14LaterGeometryArithmetic7045_143 704 26 13 6392134 364241618 = (6392134, 364241618) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_143_10 : pluckerChunk 169 52 52 21 221 21 26 cML_w14LaterGeometryArithmetic7045_143 rIL_w14LaterGeometryArithmetic7045_143 704 13 0 6392134 364241618 = (6392134, 364241618) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_143 : pluckerUGFast 169 52 52 21 221 21 = (6392134, 364241618) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_143 root_w14LaterGeometryArithmetic7045_143 cm_w14LaterGeometryArithmetic7045_143 rl_w14LaterGeometryArithmetic7045_143
  rw [show 52 + 221 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_143_0]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_143_1]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_143_2]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_143_3]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_143_4]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_143_5]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_143_6]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_143_7]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_143_8]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_143_9]
  exact w14LaterGeometryArithmetic7045_143_10

end Koala7000.MiddleBanks

end BundlePiece17

section BundlePiece18

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w14LaterGeometryArithmetic7045_144_0 : triRankChunk 117 48 48 19 70 91 0 = 362794 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_144_1 : triRankChunk 117 48 48 19 70 21 362794 = 2630884 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_144_2 : triRankChunk 117 48 48 19 21 0 2630884 = 2811429 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_144 : triRankFastB 117 160 48 48 19 = 2811429 := by
  apply triRankFastB_of_chunk
  rw [show 160 + 1 = 70 + 91 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_144_0]
  rw [show 91 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_144_1]
  exact w14LaterGeometryArithmetic7045_144_2

private def cML_w14LaterGeometryArithmetic7045_145 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 429, 447, 464, 480, 495, 509, 522, 534, 545, 555, 564, 572, 579, 585, 590, 594, 597, 599]
private def rIL_w14LaterGeometryArithmetic7045_145 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597]
private theorem cMF_w14LaterGeometryArithmetic7045_145 : cFastB 48 48 19 208 48 48 = 600 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_145 : Nat.sqrt 600 = 24 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_145 : buildCMid 48 48 19 208 (nmin (160 + 1) 48) 0 = cML_w14LaterGeometryArithmetic7045_145 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_145 : buildRInf 17 600 200 1 = rIL_w14LaterGeometryArithmetic7045_145 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_145_0 : pluckerChunk 160 48 48 19 208 17 24 cML_w14LaterGeometryArithmetic7045_145 rIL_w14LaterGeometryArithmetic7045_145 600 26 230 0 0 = (228004, 4522468) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_145_1 : pluckerChunk 160 48 48 19 208 17 24 cML_w14LaterGeometryArithmetic7045_145 rIL_w14LaterGeometryArithmetic7045_145 600 26 204 228004 4522468 = (1490157, 33389807) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_145_2 : pluckerChunk 160 48 48 19 208 17 24 cML_w14LaterGeometryArithmetic7045_145 rIL_w14LaterGeometryArithmetic7045_145 600 26 178 1490157 33389807 = (3007546, 93252915) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_145_3 : pluckerChunk 160 48 48 19 208 17 24 cML_w14LaterGeometryArithmetic7045_145 rIL_w14LaterGeometryArithmetic7045_145 600 26 152 3007546 93252915 = (4119540, 165900087) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_145_4 : pluckerChunk 160 48 48 19 208 17 24 cML_w14LaterGeometryArithmetic7045_145 rIL_w14LaterGeometryArithmetic7045_145 600 26 126 4119540 165900087 = (4825934, 230258147) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_145_5 : pluckerChunk 160 48 48 19 208 17 24 cML_w14LaterGeometryArithmetic7045_145 rIL_w14LaterGeometryArithmetic7045_145 600 26 100 4825934 230258147 = (5128513, 265449023) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_145_6 : pluckerChunk 160 48 48 19 208 17 24 cML_w14LaterGeometryArithmetic7045_145 rIL_w14LaterGeometryArithmetic7045_145 600 26 74 5128513 265449023 = (5153725, 268963206) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_145_7 : pluckerChunk 160 48 48 19 208 17 24 cML_w14LaterGeometryArithmetic7045_145 rIL_w14LaterGeometryArithmetic7045_145 600 26 48 5153725 268963206 = (5153725, 268963206) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_145_8 : pluckerChunk 160 48 48 19 208 17 24 cML_w14LaterGeometryArithmetic7045_145 rIL_w14LaterGeometryArithmetic7045_145 600 26 22 5153725 268963206 = (5153725, 268963206) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_145_9 : pluckerChunk 160 48 48 19 208 17 24 cML_w14LaterGeometryArithmetic7045_145 rIL_w14LaterGeometryArithmetic7045_145 600 22 0 5153725 268963206 = (5153725, 268963206) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_145 : pluckerUGFast 160 48 48 19 208 17 = (5153725, 268963206) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_145 root_w14LaterGeometryArithmetic7045_145 cm_w14LaterGeometryArithmetic7045_145 rl_w14LaterGeometryArithmetic7045_145
  rw [show 48 + 208 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_145_0]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_145_1]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_145_2]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_145_3]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_145_4]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_145_5]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_145_6]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_145_7]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_145_8]
  exact w14LaterGeometryArithmetic7045_145_9

private def cML_w14LaterGeometryArithmetic7045_146 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 429, 447, 464, 480, 495, 509, 522, 534, 545, 555, 564, 572, 579, 585, 590, 594, 597, 599]
private def rIL_w14LaterGeometryArithmetic7045_146 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586]
private theorem cMF_w14LaterGeometryArithmetic7045_146 : cFastB 48 48 19 208 48 48 = 600 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_146 : Nat.sqrt 600 = 24 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_146 : buildCMid 48 48 19 208 (nmin (160 + 1) 48) 0 = cML_w14LaterGeometryArithmetic7045_146 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_146 : buildRInf 19 600 200 1 = rIL_w14LaterGeometryArithmetic7045_146 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_146_0 : pluckerChunk 160 48 48 19 208 19 24 cML_w14LaterGeometryArithmetic7045_146 rIL_w14LaterGeometryArithmetic7045_146 600 26 230 0 0 = (224546, 4903044) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_146_1 : pluckerChunk 160 48 48 19 208 19 24 cML_w14LaterGeometryArithmetic7045_146 rIL_w14LaterGeometryArithmetic7045_146 600 26 204 224546 4903044 = (1465179, 35775353) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_146_2 : pluckerChunk 160 48 48 19 208 19 24 cML_w14LaterGeometryArithmetic7045_146 rIL_w14LaterGeometryArithmetic7045_146 600 26 178 1465179 35775353 = (2948306, 97550847) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_146_3 : pluckerChunk 160 48 48 19 208 19 24 cML_w14LaterGeometryArithmetic7045_146 rIL_w14LaterGeometryArithmetic7045_146 600 26 152 2948306 97550847 = (4025876, 170334727) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_146_4 : pluckerChunk 160 48 48 19 208 19 24 cML_w14LaterGeometryArithmetic7045_146 rIL_w14LaterGeometryArithmetic7045_146 600 26 126 4025876 170334727 = (4697846, 233039447) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_146_5 : pluckerChunk 160 48 48 19 208 19 24 cML_w14LaterGeometryArithmetic7045_146 rIL_w14LaterGeometryArithmetic7045_146 600 26 100 4697846 233039447 = (4967380, 264959192) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_146_6 : pluckerChunk 160 48 48 19 208 19 24 cML_w14LaterGeometryArithmetic7045_146 rIL_w14LaterGeometryArithmetic7045_146 600 26 74 4967380 264959192 = (4983521, 267245996) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_146_7 : pluckerChunk 160 48 48 19 208 19 24 cML_w14LaterGeometryArithmetic7045_146 rIL_w14LaterGeometryArithmetic7045_146 600 26 48 4983521 267245996 = (4983521, 267245996) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_146_8 : pluckerChunk 160 48 48 19 208 19 24 cML_w14LaterGeometryArithmetic7045_146 rIL_w14LaterGeometryArithmetic7045_146 600 26 22 4983521 267245996 = (4983521, 267245996) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_146_9 : pluckerChunk 160 48 48 19 208 19 24 cML_w14LaterGeometryArithmetic7045_146 rIL_w14LaterGeometryArithmetic7045_146 600 22 0 4983521 267245996 = (4983521, 267245996) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_146 : pluckerUGFast 160 48 48 19 208 19 = (4983521, 267245996) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_146 root_w14LaterGeometryArithmetic7045_146 cm_w14LaterGeometryArithmetic7045_146 rl_w14LaterGeometryArithmetic7045_146
  rw [show 48 + 208 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_146_0]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_146_1]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_146_2]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_146_3]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_146_4]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_146_5]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_146_6]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_146_7]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_146_8]
  exact w14LaterGeometryArithmetic7045_146_9

private def cML_w14LaterGeometryArithmetic7045_147 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 379, 396, 412, 427, 441, 454, 466, 477, 487, 496, 504, 511, 517, 522, 526, 529, 531]
private def rIL_w14LaterGeometryArithmetic7045_147 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526]
private theorem cMF_w14LaterGeometryArithmetic7045_147 : cFastB 45 45 18 194 45 45 = 532 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_147 : Nat.sqrt 532 = 23 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_147 : buildCMid 45 45 18 194 (nmin (149 + 1) 45) 0 = cML_w14LaterGeometryArithmetic7045_147 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_147 : buildRInf 14 532 200 1 = rIL_w14LaterGeometryArithmetic7045_147 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_147_0 : pluckerChunk 149 45 45 18 194 14 23 cML_w14LaterGeometryArithmetic7045_147 rIL_w14LaterGeometryArithmetic7045_147 532 26 213 0 0 = (214172, 3605888) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_147_1 : pluckerChunk 149 45 45 18 194 14 23 cML_w14LaterGeometryArithmetic7045_147 rIL_w14LaterGeometryArithmetic7045_147 532 26 187 214172 3605888 = (1347809, 26742800) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_147_2 : pluckerChunk 149 45 45 18 194 14 23 cML_w14LaterGeometryArithmetic7045_147 rIL_w14LaterGeometryArithmetic7045_147 532 26 161 1347809 26742800 = (2571577, 74046748) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_147_3 : pluckerChunk 149 45 45 18 194 14 23 cML_w14LaterGeometryArithmetic7045_147 rIL_w14LaterGeometryArithmetic7045_147 532 26 135 2571577 74046748 = (3435869, 129778632) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_147_4 : pluckerChunk 149 45 45 18 194 14 23 cML_w14LaterGeometryArithmetic7045_147 rIL_w14LaterGeometryArithmetic7045_147 532 26 109 3435869 129778632 = (3940529, 175250188) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_147_5 : pluckerChunk 149 45 45 18 194 14 23 cML_w14LaterGeometryArithmetic7045_147 rIL_w14LaterGeometryArithmetic7045_147 532 26 83 3940529 175250188 = (4097642, 193228494) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_147_6 : pluckerChunk 149 45 45 18 194 14 23 cML_w14LaterGeometryArithmetic7045_147 rIL_w14LaterGeometryArithmetic7045_147 532 26 57 4097642 193228494 = (4100214, 193583388) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_147_7 : pluckerChunk 149 45 45 18 194 14 23 cML_w14LaterGeometryArithmetic7045_147 rIL_w14LaterGeometryArithmetic7045_147 532 26 31 4100214 193583388 = (4100214, 193583388) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_147_8 : pluckerChunk 149 45 45 18 194 14 23 cML_w14LaterGeometryArithmetic7045_147 rIL_w14LaterGeometryArithmetic7045_147 532 26 5 4100214 193583388 = (4100214, 193583388) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_147_9 : pluckerChunk 149 45 45 18 194 14 23 cML_w14LaterGeometryArithmetic7045_147 rIL_w14LaterGeometryArithmetic7045_147 532 5 0 4100214 193583388 = (4100214, 193583388) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_147 : pluckerUGFast 149 45 45 18 194 14 = (4100214, 193583388) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_147 root_w14LaterGeometryArithmetic7045_147 cm_w14LaterGeometryArithmetic7045_147 rl_w14LaterGeometryArithmetic7045_147
  rw [show 45 + 194 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_147_0]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_147_1]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_147_2]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_147_3]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_147_4]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_147_5]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_147_6]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_147_7]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_147_8]
  exact w14LaterGeometryArithmetic7045_147_9

private def cML_w14LaterGeometryArithmetic7045_148 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_w14LaterGeometryArithmetic7045_148 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371]
private theorem cMF_w14LaterGeometryArithmetic7045_148 : cFastB 38 38 15 165 38 38 = 384 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_148 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_148 : buildCMid 38 38 15 165 (nmin (127 + 1) 38) 0 = cML_w14LaterGeometryArithmetic7045_148 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_148 : buildRInf 9 384 200 1 = rIL_w14LaterGeometryArithmetic7045_148 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_148_0 : pluckerChunk 127 38 38 15 165 9 19 cML_w14LaterGeometryArithmetic7045_148 rIL_w14LaterGeometryArithmetic7045_148 384 26 177 0 0 = (184779, 2187786) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_148_1 : pluckerChunk 127 38 38 15 165 9 19 cML_w14LaterGeometryArithmetic7045_148 rIL_w14LaterGeometryArithmetic7045_148 384 26 151 184779 2187786 = (995004, 16253358) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_148_2 : pluckerChunk 127 38 38 15 165 9 19 cML_w14LaterGeometryArithmetic7045_148 rIL_w14LaterGeometryArithmetic7045_148 384 26 125 995004 16253358 = (1688939, 43230108) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_148_3 : pluckerChunk 127 38 38 15 165 9 19 cML_w14LaterGeometryArithmetic7045_148 rIL_w14LaterGeometryArithmetic7045_148 384 26 99 1688939 43230108 = (2123295, 71247578) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_148_4 : pluckerChunk 127 38 38 15 165 9 19 cML_w14LaterGeometryArithmetic7045_148 rIL_w14LaterGeometryArithmetic7045_148 384 26 73 2123295 71247578 = (2299362, 86935154) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_148_5 : pluckerChunk 127 38 38 15 165 9 19 cML_w14LaterGeometryArithmetic7045_148 rIL_w14LaterGeometryArithmetic7045_148 384 26 47 2299362 86935154 = (2310156, 88130808) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_148_6 : pluckerChunk 127 38 38 15 165 9 19 cML_w14LaterGeometryArithmetic7045_148 rIL_w14LaterGeometryArithmetic7045_148 384 26 21 2310156 88130808 = (2310156, 88130808) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_148_7 : pluckerChunk 127 38 38 15 165 9 19 cML_w14LaterGeometryArithmetic7045_148 rIL_w14LaterGeometryArithmetic7045_148 384 21 0 2310156 88130808 = (2310156, 88130808) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_148 : pluckerUGFast 127 38 38 15 165 9 = (2310156, 88130808) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_148 root_w14LaterGeometryArithmetic7045_148 cm_w14LaterGeometryArithmetic7045_148 rl_w14LaterGeometryArithmetic7045_148
  rw [show 38 + 165 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_148_0]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_148_1]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_148_2]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_148_3]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_148_4]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_148_5]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_148_6]
  exact w14LaterGeometryArithmetic7045_148_7

private def cML_w14LaterGeometryArithmetic7045_149 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 242, 258, 273, 287, 300, 312, 323, 333, 342, 350, 357, 363, 368, 372, 375, 377]
private def rIL_w14LaterGeometryArithmetic7045_149 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376]
private theorem cMF_w14LaterGeometryArithmetic7045_149 : cFastB 37 37 17 158 37 37 = 378 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_149 : Nat.sqrt 378 = 19 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_149 : buildCMid 37 37 17 158 (nmin (121 + 1) 37) 0 = cML_w14LaterGeometryArithmetic7045_149 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_149 : buildRInf 8 378 200 1 = rIL_w14LaterGeometryArithmetic7045_149 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_149_0 : pluckerChunk 121 37 37 17 158 8 19 cML_w14LaterGeometryArithmetic7045_149 rIL_w14LaterGeometryArithmetic7045_149 378 26 169 0 0 = (176134, 1909522) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_149_1 : pluckerChunk 121 37 37 17 158 8 19 cML_w14LaterGeometryArithmetic7045_149 rIL_w14LaterGeometryArithmetic7045_149 378 26 143 176134 1909522 = (939817, 14455130) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_149_2 : pluckerChunk 121 37 37 17 158 8 19 cML_w14LaterGeometryArithmetic7045_149 rIL_w14LaterGeometryArithmetic7045_149 378 26 117 939817 14455130 = (1576235, 38648581) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_149_3 : pluckerChunk 121 37 37 17 158 8 19 cML_w14LaterGeometryArithmetic7045_149 rIL_w14LaterGeometryArithmetic7045_149 378 26 91 1576235 38648581 = (1957135, 62844818) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_149_4 : pluckerChunk 121 37 37 17 158 8 19 cML_w14LaterGeometryArithmetic7045_149 rIL_w14LaterGeometryArithmetic7045_149 378 26 65 1957135 62844818 = (2087517, 74251682) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_149_5 : pluckerChunk 121 37 37 17 158 8 19 cML_w14LaterGeometryArithmetic7045_149 rIL_w14LaterGeometryArithmetic7045_149 378 26 39 2087517 74251682 = (2091057, 74637880) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_149_6 : pluckerChunk 121 37 37 17 158 8 19 cML_w14LaterGeometryArithmetic7045_149 rIL_w14LaterGeometryArithmetic7045_149 378 26 13 2091057 74637880 = (2091057, 74637880) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_149_7 : pluckerChunk 121 37 37 17 158 8 19 cML_w14LaterGeometryArithmetic7045_149 rIL_w14LaterGeometryArithmetic7045_149 378 13 0 2091057 74637880 = (2091057, 74637880) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_149 : pluckerUGFast 121 37 37 17 158 8 = (2091057, 74637880) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_149 root_w14LaterGeometryArithmetic7045_149 cm_w14LaterGeometryArithmetic7045_149 rl_w14LaterGeometryArithmetic7045_149
  rw [show 37 + 158 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_149_0]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_149_1]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_149_2]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_149_3]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_149_4]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_149_5]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_149_6]
  exact w14LaterGeometryArithmetic7045_149_7

private def cML_w14LaterGeometryArithmetic7045_150 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 206, 222, 237, 251, 264, 276, 287, 297, 306, 314, 321, 327, 332, 336, 339, 341]
private def rIL_w14LaterGeometryArithmetic7045_150 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337]
private theorem cMF_w14LaterGeometryArithmetic7045_150 : cFastB 35 35 17 150 35 35 = 342 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_150 : Nat.sqrt 342 = 18 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_150 : buildCMid 35 35 17 150 (nmin (115 + 1) 35) 0 = cML_w14LaterGeometryArithmetic7045_150 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_150 : buildRInf 6 342 200 1 = rIL_w14LaterGeometryArithmetic7045_150 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_150_0 : pluckerChunk 115 35 35 17 150 6 18 cML_w14LaterGeometryArithmetic7045_150 rIL_w14LaterGeometryArithmetic7045_150 342 26 159 0 0 = (169218, 1496298) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_150_1 : pluckerChunk 115 35 35 17 150 6 18 cML_w14LaterGeometryArithmetic7045_150 rIL_w14LaterGeometryArithmetic7045_150 342 26 133 169218 1496298 = (852816, 11681784) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_150_2 : pluckerChunk 115 35 35 17 150 6 18 cML_w14LaterGeometryArithmetic7045_150 rIL_w14LaterGeometryArithmetic7045_150 342 26 107 852816 11681784 = (1393394, 31606053) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_150_3 : pluckerChunk 115 35 35 17 150 6 18 cML_w14LaterGeometryArithmetic7045_150 rIL_w14LaterGeometryArithmetic7045_150 342 26 81 1393394 31606053 = (1702794, 50856908) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_150_4 : pluckerChunk 115 35 35 17 150 6 18 cML_w14LaterGeometryArithmetic7045_150 rIL_w14LaterGeometryArithmetic7045_150 342 26 55 1702794 50856908 = (1791337, 58424539) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_150_5 : pluckerChunk 115 35 35 17 150 6 18 cML_w14LaterGeometryArithmetic7045_150 rIL_w14LaterGeometryArithmetic7045_150 342 26 29 1791337 58424539 = (1792118, 58508368) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_150_6 : pluckerChunk 115 35 35 17 150 6 18 cML_w14LaterGeometryArithmetic7045_150 rIL_w14LaterGeometryArithmetic7045_150 342 26 3 1792118 58508368 = (1792118, 58508368) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_150_7 : pluckerChunk 115 35 35 17 150 6 18 cML_w14LaterGeometryArithmetic7045_150 rIL_w14LaterGeometryArithmetic7045_150 342 3 0 1792118 58508368 = (1792118, 58508368) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_150 : pluckerUGFast 115 35 35 17 150 6 = (1792118, 58508368) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_150 root_w14LaterGeometryArithmetic7045_150 cm_w14LaterGeometryArithmetic7045_150 rl_w14LaterGeometryArithmetic7045_150
  rw [show 35 + 150 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_150_0]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_150_1]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_150_2]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_150_3]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_150_4]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_150_5]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_150_6]
  exact w14LaterGeometryArithmetic7045_150_7

private def cML_w14LaterGeometryArithmetic7045_151 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 199, 213, 226, 238, 249, 259, 268, 276, 283, 289, 294, 298, 301, 303]
private def rIL_w14LaterGeometryArithmetic7045_151 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298]
private theorem cMF_w14LaterGeometryArithmetic7045_151 : cFastB 33 33 15 142 33 33 = 304 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_151 : Nat.sqrt 304 = 17 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_151 : buildCMid 33 33 15 142 (nmin (109 + 1) 33) 0 = cML_w14LaterGeometryArithmetic7045_151 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_151 : buildRInf 6 304 200 1 = rIL_w14LaterGeometryArithmetic7045_151 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_151_0 : pluckerChunk 109 33 33 15 142 6 17 cML_w14LaterGeometryArithmetic7045_151 rIL_w14LaterGeometryArithmetic7045_151 304 26 149 0 0 = (158844, 1404864) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_151_1 : pluckerChunk 109 33 33 15 142 6 17 cML_w14LaterGeometryArithmetic7045_151 rIL_w14LaterGeometryArithmetic7045_151 304 26 123 158844 1404864 = (738949, 10621684) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_151_2 : pluckerChunk 109 33 33 15 142 6 17 cML_w14LaterGeometryArithmetic7045_151 rIL_w14LaterGeometryArithmetic7045_151 304 26 97 738949 10621684 = (1162671, 27120348) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_151_3 : pluckerChunk 109 33 33 15 142 6 17 cML_w14LaterGeometryArithmetic7045_151 rIL_w14LaterGeometryArithmetic7045_151 304 26 71 1162671 27120348 = (1380889, 41094827) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_151_4 : pluckerChunk 109 33 33 15 142 6 17 cML_w14LaterGeometryArithmetic7045_151 rIL_w14LaterGeometryArithmetic7045_151 304 26 45 1380889 41094827 = (1419490, 44409945) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_151_5 : pluckerChunk 109 33 33 15 142 6 17 cML_w14LaterGeometryArithmetic7045_151 rIL_w14LaterGeometryArithmetic7045_151 304 26 19 1419490 44409945 = (1419490, 44409945) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_151_6 : pluckerChunk 109 33 33 15 142 6 17 cML_w14LaterGeometryArithmetic7045_151 rIL_w14LaterGeometryArithmetic7045_151 304 19 0 1419490 44409945 = (1419490, 44409945) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_151 : pluckerUGFast 109 33 33 15 142 6 = (1419490, 44409945) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_151 root_w14LaterGeometryArithmetic7045_151 cm_w14LaterGeometryArithmetic7045_151 rl_w14LaterGeometryArithmetic7045_151
  rw [show 33 + 142 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_151_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_151_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_151_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_151_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_151_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_151_5]
  exact w14LaterGeometryArithmetic7045_151_6

end Koala7000.MiddleBanks

end BundlePiece18

section BundlePiece19

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w14LaterGeometryArithmetic7045_152_0 : triRankChunk 72 29 29 13 70 29 0 = 248853 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_152_1 : triRankChunk 72 29 29 13 29 0 248853 = 428781 := by decide +kernel
theorem w14LaterGeometryArithmetic7045_152 : triRankFastB 72 98 29 29 13 = 428781 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_152_0]
  exact w14LaterGeometryArithmetic7045_152_1

private def cML_w14LaterGeometryArithmetic7045_153 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_w14LaterGeometryArithmetic7045_153 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226]
private theorem cMF_w14LaterGeometryArithmetic7045_153 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_153 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_153 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_w14LaterGeometryArithmetic7045_153 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_153 : buildRInf 4 238 200 1 = rIL_w14LaterGeometryArithmetic7045_153 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_153_0 : pluckerChunk 98 29 29 13 127 4 15 cML_w14LaterGeometryArithmetic7045_153 rIL_w14LaterGeometryArithmetic7045_153 238 26 130 0 0 = (143283, 981147) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_153_1 : pluckerChunk 98 29 29 13 127 4 15 cML_w14LaterGeometryArithmetic7045_153 rIL_w14LaterGeometryArithmetic7045_153 238 26 104 143283 981147 = (561662, 7485452) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_153_2 : pluckerChunk 98 29 29 13 127 4 15 cML_w14LaterGeometryArithmetic7045_153 rIL_w14LaterGeometryArithmetic7045_153 238 26 78 561662 7485452 = (831776, 18181137) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_153_3 : pluckerChunk 98 29 29 13 127 4 15 cML_w14LaterGeometryArithmetic7045_153 rIL_w14LaterGeometryArithmetic7045_153 238 26 52 831776 18181137 = (941592, 25190539) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_153_4 : pluckerChunk 98 29 29 13 127 4 15 cML_w14LaterGeometryArithmetic7045_153 rIL_w14LaterGeometryArithmetic7045_153 238 26 26 941592 25190539 = (947927, 25723286) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_153_5 : pluckerChunk 98 29 29 13 127 4 15 cML_w14LaterGeometryArithmetic7045_153 rIL_w14LaterGeometryArithmetic7045_153 238 26 0 947927 25723286 = (947927, 25723286) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_153 : pluckerUGFast 98 29 29 13 127 4 = (947927, 25723286) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_153 root_w14LaterGeometryArithmetic7045_153 cm_w14LaterGeometryArithmetic7045_153 rl_w14LaterGeometryArithmetic7045_153
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_153_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_153_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_153_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_153_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_153_4]
  exact w14LaterGeometryArithmetic7045_153_5

private def cML_w14LaterGeometryArithmetic7045_154 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_w14LaterGeometryArithmetic7045_154 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233]
private theorem cMF_w14LaterGeometryArithmetic7045_154 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_154 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_154 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_w14LaterGeometryArithmetic7045_154 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_154 : buildRInf 13 238 200 1 = rIL_w14LaterGeometryArithmetic7045_154 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_154_0 : pluckerChunk 98 29 29 13 127 13 15 cML_w14LaterGeometryArithmetic7045_154 rIL_w14LaterGeometryArithmetic7045_154 238 26 130 0 0 = (127722, 2024616) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_154_1 : pluckerChunk 98 29 29 13 127 13 15 cML_w14LaterGeometryArithmetic7045_154 rIL_w14LaterGeometryArithmetic7045_154 238 26 104 127722 2024616 = (479932, 11244060) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_154_2 : pluckerChunk 98 29 29 13 127 13 15 cML_w14LaterGeometryArithmetic7045_154 rIL_w14LaterGeometryArithmetic7045_154 238 26 78 479932 11244060 = (677506, 21350143) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_154_3 : pluckerChunk 98 29 29 13 127 13 15 cML_w14LaterGeometryArithmetic7045_154 rIL_w14LaterGeometryArithmetic7045_154 238 26 52 677506 21350143 = (722302, 24643746) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_154_4 : pluckerChunk 98 29 29 13 127 13 15 cML_w14LaterGeometryArithmetic7045_154 rIL_w14LaterGeometryArithmetic7045_154 238 26 26 722302 24643746 = (722302, 24643746) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_154_5 : pluckerChunk 98 29 29 13 127 13 15 cML_w14LaterGeometryArithmetic7045_154 rIL_w14LaterGeometryArithmetic7045_154 238 26 0 722302 24643746 = (722302, 24643746) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_154 : pluckerUGFast 98 29 29 13 127 13 = (722302, 24643746) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_154 root_w14LaterGeometryArithmetic7045_154 cm_w14LaterGeometryArithmetic7045_154 rl_w14LaterGeometryArithmetic7045_154
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_154_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_154_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_154_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_154_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_154_4]
  exact w14LaterGeometryArithmetic7045_154_5

private def cML_w14LaterGeometryArithmetic7045_155 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_w14LaterGeometryArithmetic7045_155 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_w14LaterGeometryArithmetic7045_155 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_155 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_155 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_w14LaterGeometryArithmetic7045_155 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_155 : buildRInf 36 896 200 1 = rIL_w14LaterGeometryArithmetic7045_155 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_155_0 : pluckerChunk 184 58 58 27 242 36 29 cML_w14LaterGeometryArithmetic7045_155 rIL_w14LaterGeometryArithmetic7045_155 896 26 274 0 0 = (236649, 9190089) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_155_1 : pluckerChunk 184 58 58 27 242 36 29 cML_w14LaterGeometryArithmetic7045_155 rIL_w14LaterGeometryArithmetic7045_155 896 26 248 236649 9190089 = (1593693, 65434569) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_155_2 : pluckerChunk 184 58 58 27 242 36 29 cML_w14LaterGeometryArithmetic7045_155 rIL_w14LaterGeometryArithmetic7045_155 896 26 222 1593693 65434569 = (3990848, 187059738) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_155_3 : pluckerChunk 184 58 58 27 242 36 29 cML_w14LaterGeometryArithmetic7045_155 rIL_w14LaterGeometryArithmetic7045_155 896 26 196 3990848 187059738 = (5855464, 328360040) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_155_4 : pluckerChunk 184 58 58 27 242 36 29 cML_w14LaterGeometryArithmetic7045_155 rIL_w14LaterGeometryArithmetic7045_155 896 26 170 5855464 328360040 = (7114384, 456383702) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_155_5 : pluckerChunk 184 58 58 27 242 36 29 cML_w14LaterGeometryArithmetic7045_155 rIL_w14LaterGeometryArithmetic7045_155 896 26 144 7114384 456383702 = (7767864, 539664440) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_155_6 : pluckerChunk 184 58 58 27 242 36 29 cML_w14LaterGeometryArithmetic7045_155 rIL_w14LaterGeometryArithmetic7045_155 896 26 118 7767864 539664440 = (7898657, 559542785) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_155_7 : pluckerChunk 184 58 58 27 242 36 29 cML_w14LaterGeometryArithmetic7045_155 rIL_w14LaterGeometryArithmetic7045_155 896 26 92 7898657 559542785 = (7898657, 559542785) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_155_8 : pluckerChunk 184 58 58 27 242 36 29 cML_w14LaterGeometryArithmetic7045_155 rIL_w14LaterGeometryArithmetic7045_155 896 26 66 7898657 559542785 = (7898657, 559542785) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_155_9 : pluckerChunk 184 58 58 27 242 36 29 cML_w14LaterGeometryArithmetic7045_155 rIL_w14LaterGeometryArithmetic7045_155 896 26 40 7898657 559542785 = (7898657, 559542785) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_155_10 : pluckerChunk 184 58 58 27 242 36 29 cML_w14LaterGeometryArithmetic7045_155 rIL_w14LaterGeometryArithmetic7045_155 896 26 14 7898657 559542785 = (7898657, 559542785) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_155_11 : pluckerChunk 184 58 58 27 242 36 29 cML_w14LaterGeometryArithmetic7045_155 rIL_w14LaterGeometryArithmetic7045_155 896 14 0 7898657 559542785 = (7898657, 559542785) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_155 : pluckerUGFast 184 58 58 27 242 36 = (7898657, 559542785) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_155 root_w14LaterGeometryArithmetic7045_155 cm_w14LaterGeometryArithmetic7045_155 rl_w14LaterGeometryArithmetic7045_155
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_155_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_155_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_155_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_155_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_155_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_155_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_155_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_155_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_155_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_155_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_155_10]
  exact w14LaterGeometryArithmetic7045_155_11

private def cML_w14LaterGeometryArithmetic7045_156 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 521, 548, 574, 599, 623, 646, 668, 689, 709, 728, 746, 763, 779, 794, 808, 821, 833, 844, 854, 863, 871, 878, 884, 889, 893, 896, 898]
private def rIL_w14LaterGeometryArithmetic7045_156 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_w14LaterGeometryArithmetic7045_156 : cFastB 58 58 28 243 58 58 = 899 := by decide +kernel
private theorem root_w14LaterGeometryArithmetic7045_156 : Nat.sqrt 899 = 29 := by decide +kernel
private theorem cm_w14LaterGeometryArithmetic7045_156 : buildCMid 58 58 28 243 (nmin (185 + 1) 58) 0 = cML_w14LaterGeometryArithmetic7045_156 := by decide +kernel
private theorem rl_w14LaterGeometryArithmetic7045_156 : buildRInf 33 899 200 1 = rIL_w14LaterGeometryArithmetic7045_156 := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_156_0 : pluckerChunk 185 58 58 28 243 33 29 cML_w14LaterGeometryArithmetic7045_156 rIL_w14LaterGeometryArithmetic7045_156 899 26 275 0 0 = (243565, 8727830) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_156_1 : pluckerChunk 185 58 58 28 243 33 29 cML_w14LaterGeometryArithmetic7045_156 rIL_w14LaterGeometryArithmetic7045_156 899 26 249 243565 8727830 = (1644705, 62590398) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_156_2 : pluckerChunk 185 58 58 28 243 33 29 cML_w14LaterGeometryArithmetic7045_156 rIL_w14LaterGeometryArithmetic7045_156 899 26 223 1644705 62590398 = (4140247, 181648237) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_156_3 : pluckerChunk 185 58 58 28 243 33 29 cML_w14LaterGeometryArithmetic7045_156 rIL_w14LaterGeometryArithmetic7045_156 899 26 197 4140247 181648237 = (6105496, 324612279) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_156_4 : pluckerChunk 185 58 58 28 243 33 29 cML_w14LaterGeometryArithmetic7045_156 rIL_w14LaterGeometryArithmetic7045_156 899 26 171 6105496 324612279 = (7463021, 458555777) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_156_5 : pluckerChunk 185 58 58 28 243 33 29 cML_w14LaterGeometryArithmetic7045_156 rIL_w14LaterGeometryArithmetic7045_156 899 26 145 7463021 458555777 = (8212838, 551878004) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_156_6 : pluckerChunk 185 58 58 28 243 33 29 cML_w14LaterGeometryArithmetic7045_156 rIL_w14LaterGeometryArithmetic7045_156 899 26 119 8212838 551878004 = (8405524, 580663671) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_156_7 : pluckerChunk 185 58 58 28 243 33 29 cML_w14LaterGeometryArithmetic7045_156 rIL_w14LaterGeometryArithmetic7045_156 899 26 93 8405524 580663671 = (8406338, 580807565) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_156_8 : pluckerChunk 185 58 58 28 243 33 29 cML_w14LaterGeometryArithmetic7045_156 rIL_w14LaterGeometryArithmetic7045_156 899 26 67 8406338 580807565 = (8406338, 580807565) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_156_9 : pluckerChunk 185 58 58 28 243 33 29 cML_w14LaterGeometryArithmetic7045_156 rIL_w14LaterGeometryArithmetic7045_156 899 26 41 8406338 580807565 = (8406338, 580807565) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_156_10 : pluckerChunk 185 58 58 28 243 33 29 cML_w14LaterGeometryArithmetic7045_156 rIL_w14LaterGeometryArithmetic7045_156 899 26 15 8406338 580807565 = (8406338, 580807565) := by decide +kernel
private theorem w14LaterGeometryArithmetic7045_156_11 : pluckerChunk 185 58 58 28 243 33 29 cML_w14LaterGeometryArithmetic7045_156 rIL_w14LaterGeometryArithmetic7045_156 899 15 0 8406338 580807565 = (8406338, 580807565) := by decide +kernel
theorem w14LaterGeometryArithmetic7045_156 : pluckerUGFast 185 58 58 28 243 33 = (8406338, 580807565) := by
  apply pluckerUGFast_of_chunk cMF_w14LaterGeometryArithmetic7045_156 root_w14LaterGeometryArithmetic7045_156 cm_w14LaterGeometryArithmetic7045_156 rl_w14LaterGeometryArithmetic7045_156
  rw [show 58 + 243 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_156_0]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_156_1]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_156_2]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_156_3]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_156_4]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_156_5]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_156_6]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_156_7]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_156_8]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_156_9]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w14LaterGeometryArithmetic7045_156_10]
  exact w14LaterGeometryArithmetic7045_156_11

end Koala7000.MiddleBanks

end BundlePiece19
