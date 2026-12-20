import ProximityPrize.SubmissionLower.MiddleBanks7000Core

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w21GeometryArithmetic7045_0_0 : triRankChunk 195 87 87 42 70 196 0 = 796771 := by decide +kernel
private theorem w21GeometryArithmetic7045_0_1 : triRankChunk 195 87 87 42 70 126 796771 = 6404247 := by decide +kernel
private theorem w21GeometryArithmetic7045_0_2 : triRankChunk 195 87 87 42 70 56 6404247 = 20157827 := by decide +kernel
private theorem w21GeometryArithmetic7045_0_3 : triRankChunk 195 87 87 42 56 0 20157827 = 24805577 := by decide +kernel
theorem w21GeometryArithmetic7045_0 : triRankFastB 195 265 87 87 42 = 24805577 := by
  apply triRankFastB_of_chunk
  rw [show 265 + 1 = 70 + 196 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_0_0]
  rw [show 196 = 70 + 126 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_0_1]
  rw [show 126 = 70 + 56 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_0_2]
  exact w21GeometryArithmetic7045_0_3

private def cML_w21GeometryArithmetic7045_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1117, 1158, 1198, 1237, 1275, 1312, 1348, 1383, 1417, 1450, 1482, 1513, 1543, 1572, 1600, 1627, 1653, 1678, 1702, 1725, 1747, 1768, 1788, 1807, 1825, 1842, 1858, 1873, 1887, 1900, 1912, 1923, 1933, 1942, 1950, 1957, 1963, 1968, 1972, 1975, 1977]
private def rIL_w21GeometryArithmetic7045_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889, 1933, 1977]
private theorem cMF_w21GeometryArithmetic7045_1 : cFastB 87 87 42 352 87 87 = 1978 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_1 : Nat.sqrt 1978 = 44 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_1 : buildCMid 87 87 42 352 (nmin (265 + 1) 87) 0 = cML_w21GeometryArithmetic7045_1 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_1 : buildRInf 1 1978 200 1 = rIL_w21GeometryArithmetic7045_1 := by decide +kernel
private theorem w21GeometryArithmetic7045_1_0 : pluckerChunk 265 87 87 42 352 1 44 cML_w21GeometryArithmetic7045_1 rIL_w21GeometryArithmetic7045_1 1978 26 413 0 0 = (437213, 1672278) := by decide +kernel
private theorem w21GeometryArithmetic7045_1_1 : pluckerChunk 265 87 87 42 352 1 44 cML_w21GeometryArithmetic7045_1 rIL_w21GeometryArithmetic7045_1 1978 26 387 437213 1672278 = (3073041, 18486510) := by decide +kernel
private theorem w21GeometryArithmetic7045_1_2 : pluckerChunk 265 87 87 42 352 1 44 cML_w21GeometryArithmetic7045_1 rIL_w21GeometryArithmetic7045_1 1978 26 361 3073041 18486510 = (9588189, 79011174) := by decide +kernel
private theorem w21GeometryArithmetic7045_1_3 : pluckerChunk 265 87 87 42 352 1 44 cML_w21GeometryArithmetic7045_1 rIL_w21GeometryArithmetic7045_1 1978 26 335 9588189 79011174 = (19976695, 222375722) := by decide +kernel
private theorem w21GeometryArithmetic7045_1_4 : pluckerChunk 265 87 87 42 352 1 44 cML_w21GeometryArithmetic7045_1 rIL_w21GeometryArithmetic7045_1 1978 26 309 19976695 222375722 = (30065500, 488446294) := by decide +kernel
private theorem w21GeometryArithmetic7045_1_5 : pluckerChunk 265 87 87 42 352 1 44 cML_w21GeometryArithmetic7045_1 rIL_w21GeometryArithmetic7045_1 1978 26 283 30065500 488446294 = (39126240, 904253472) := by decide +kernel
private theorem w21GeometryArithmetic7045_1_6 : pluckerChunk 265 87 87 42 352 1 44 cML_w21GeometryArithmetic7045_1 rIL_w21GeometryArithmetic7045_1 1978 26 257 39126240 904253472 = (46912742, 1452280660) := by decide +kernel
private theorem w21GeometryArithmetic7045_1_7 : pluckerChunk 265 87 87 42 352 1 44 cML_w21GeometryArithmetic7045_1 rIL_w21GeometryArithmetic7045_1 1978 26 231 46912742 1452280660 = (53363602, 2072821529) := by decide +kernel
private theorem w21GeometryArithmetic7045_1_8 : pluckerChunk 265 87 87 42 352 1 44 cML_w21GeometryArithmetic7045_1 rIL_w21GeometryArithmetic7045_1 1978 26 205 53363602 2072821529 = (58477334, 2696530810) := by decide +kernel
private theorem w21GeometryArithmetic7045_1_9 : pluckerChunk 265 87 87 42 352 1 44 cML_w21GeometryArithmetic7045_1 rIL_w21GeometryArithmetic7045_1 1978 26 179 58477334 2696530810 = (62253938, 3253877847) := by decide +kernel
private theorem w21GeometryArithmetic7045_1_10 : pluckerChunk 265 87 87 42 352 1 44 cML_w21GeometryArithmetic7045_1 rIL_w21GeometryArithmetic7045_1 1978 26 153 62253938 3253877847 = (64700740, 3676708480) := by decide +kernel
private theorem w21GeometryArithmetic7045_1_11 : pluckerChunk 265 87 87 42 352 1 44 cML_w21GeometryArithmetic7045_1 rIL_w21GeometryArithmetic7045_1 1978 26 127 64700740 3676708480 = (65932958, 3920179685) := by decide +kernel
private theorem w21GeometryArithmetic7045_1_12 : pluckerChunk 265 87 87 42 352 1 44 cML_w21GeometryArithmetic7045_1 rIL_w21GeometryArithmetic7045_1 1978 26 101 65932958 3920179685 = (66284517, 3998399965) := by decide +kernel
private theorem w21GeometryArithmetic7045_1_13 : pluckerChunk 265 87 87 42 352 1 44 cML_w21GeometryArithmetic7045_1 rIL_w21GeometryArithmetic7045_1 1978 26 75 66284517 3998399965 = (66296884, 4001463623) := by decide +kernel
private theorem w21GeometryArithmetic7045_1_14 : pluckerChunk 265 87 87 42 352 1 44 cML_w21GeometryArithmetic7045_1 rIL_w21GeometryArithmetic7045_1 1978 26 49 66296884 4001463623 = (66296884, 4001463623) := by decide +kernel
private theorem w21GeometryArithmetic7045_1_15 : pluckerChunk 265 87 87 42 352 1 44 cML_w21GeometryArithmetic7045_1 rIL_w21GeometryArithmetic7045_1 1978 26 23 66296884 4001463623 = (66296884, 4001463623) := by decide +kernel
private theorem w21GeometryArithmetic7045_1_16 : pluckerChunk 265 87 87 42 352 1 44 cML_w21GeometryArithmetic7045_1 rIL_w21GeometryArithmetic7045_1 1978 23 0 66296884 4001463623 = (66296884, 4001463623) := by decide +kernel
theorem w21GeometryArithmetic7045_1 : pluckerUGFast 265 87 87 42 352 1 = (66296884, 4001463623) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_1 root_w21GeometryArithmetic7045_1 cm_w21GeometryArithmetic7045_1 rl_w21GeometryArithmetic7045_1
  rw [show 87 + 352 = 26 + 413 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_1_0]
  rw [show 413 = 26 + 387 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_1_1]
  rw [show 387 = 26 + 361 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_1_2]
  rw [show 361 = 26 + 335 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_1_3]
  rw [show 335 = 26 + 309 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_1_4]
  rw [show 309 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_1_5]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_1_6]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_1_7]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_1_8]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_1_9]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_1_10]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_1_11]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_1_12]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_1_13]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_1_14]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_1_15]
  exact w21GeometryArithmetic7045_1_16

private theorem w21GeometryArithmetic7045_2_0 : triRankChunk 195 86 86 41 70 196 0 = 760828 := by decide +kernel
private theorem w21GeometryArithmetic7045_2_1 : triRankChunk 195 86 86 41 70 126 760828 = 6220150 := by decide +kernel
private theorem w21GeometryArithmetic7045_2_2 : triRankChunk 195 86 86 41 70 56 6220150 = 19700846 := by decide +kernel
private theorem w21GeometryArithmetic7045_2_3 : triRankChunk 195 86 86 41 56 0 19700846 = 24333441 := by decide +kernel
theorem w21GeometryArithmetic7045_2 : triRankFastB 195 265 86 86 41 = 24333441 := by
  apply triRankFastB_of_chunk
  rw [show 265 + 1 = 70 + 196 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_2_0]
  rw [show 196 = 70 + 126 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_2_1]
  rw [show 126 = 70 + 56 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_2_2]
  exact w21GeometryArithmetic7045_2_3

private def cML_w21GeometryArithmetic7045_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1112, 1152, 1191, 1229, 1266, 1302, 1337, 1371, 1404, 1436, 1467, 1497, 1526, 1554, 1581, 1607, 1632, 1656, 1679, 1701, 1722, 1742, 1761, 1779, 1796, 1812, 1827, 1841, 1854, 1866, 1877, 1887, 1896, 1904, 1911, 1917, 1922, 1926, 1929, 1931]
private def rIL_w21GeometryArithmetic7045_3 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889]
private theorem cMF_w21GeometryArithmetic7045_3 : cFastB 86 86 41 351 86 86 = 1932 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_3 : Nat.sqrt 1932 = 43 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_3 : buildCMid 86 86 41 351 (nmin (265 + 1) 86) 0 = cML_w21GeometryArithmetic7045_3 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_3 : buildRInf 1 1932 200 1 = rIL_w21GeometryArithmetic7045_3 := by decide +kernel
private theorem w21GeometryArithmetic7045_3_0 : pluckerChunk 265 86 86 41 351 1 43 cML_w21GeometryArithmetic7045_3 rIL_w21GeometryArithmetic7045_3 1932 26 411 0 0 = (437213, 1672278) := by decide +kernel
private theorem w21GeometryArithmetic7045_3_1 : pluckerChunk 265 86 86 41 351 1 43 cML_w21GeometryArithmetic7045_3 rIL_w21GeometryArithmetic7045_3 1932 26 385 437213 1672278 = (3073041, 18486510) := by decide +kernel
private theorem w21GeometryArithmetic7045_3_2 : pluckerChunk 265 86 86 41 351 1 43 cML_w21GeometryArithmetic7045_3 rIL_w21GeometryArithmetic7045_3 1932 26 359 3073041 18486510 = (9588189, 79011174) := by decide +kernel
private theorem w21GeometryArithmetic7045_3_3 : pluckerChunk 265 86 86 41 351 1 43 cML_w21GeometryArithmetic7045_3 rIL_w21GeometryArithmetic7045_3 1932 26 333 9588189 79011174 = (19817782, 222286992) := by decide +kernel
private theorem w21GeometryArithmetic7045_3_4 : pluckerChunk 265 86 86 41 351 1 43 cML_w21GeometryArithmetic7045_3 rIL_w21GeometryArithmetic7045_3 1932 26 307 19817782 222286992 = (29665635, 487911254) := by decide +kernel
private theorem w21GeometryArithmetic7045_3_5 : pluckerChunk 265 86 86 41 351 1 43 cML_w21GeometryArithmetic7045_3 rIL_w21GeometryArithmetic7045_3 1932 26 281 29665635 487911254 = (38490425, 901587329) := by decide +kernel
private theorem w21GeometryArithmetic7045_3_6 : pluckerChunk 265 86 86 41 351 1 43 cML_w21GeometryArithmetic7045_3 rIL_w21GeometryArithmetic7045_3 1932 26 255 38490425 901587329 = (46061660, 1443433398) := by decide +kernel
private theorem w21GeometryArithmetic7045_3_7 : pluckerChunk 265 86 86 41 351 1 43 cML_w21GeometryArithmetic7045_3 rIL_w21GeometryArithmetic7045_3 1932 26 229 46061660 1443433398 = (52327738, 2053718528) := by decide +kernel
private theorem w21GeometryArithmetic7045_3_8 : pluckerChunk 265 86 86 41 351 1 43 cML_w21GeometryArithmetic7045_3 rIL_w21GeometryArithmetic7045_3 1932 26 203 52327738 2053718528 = (57287784, 2664637746) := by decide +kernel
private theorem w21GeometryArithmetic7045_3_9 : pluckerChunk 265 86 86 41 351 1 43 cML_w21GeometryArithmetic7045_3 rIL_w21GeometryArithmetic7045_3 1932 26 177 57287784 2664637746 = (60941798, 3208277388) := by decide +kernel
private theorem w21GeometryArithmetic7045_3_10 : pluckerChunk 265 86 86 41 351 1 43 cML_w21GeometryArithmetic7045_3 rIL_w21GeometryArithmetic7045_3 1932 26 151 60941798 3208277388 = (63297106, 3618107612) := by decide +kernel
private theorem w21GeometryArithmetic7045_3_11 : pluckerChunk 265 86 86 41 351 1 43 cML_w21GeometryArithmetic7045_3 rIL_w21GeometryArithmetic7045_3 1932 26 125 63297106 3618107612 = (64468926, 3851028751) := by decide +kernel
private theorem w21GeometryArithmetic7045_3_12 : pluckerChunk 265 86 86 41 351 1 43 cML_w21GeometryArithmetic7045_3 rIL_w21GeometryArithmetic7045_3 1932 26 99 64468926 3851028751 = (64791183, 3923096111) := by decide +kernel
private theorem w21GeometryArithmetic7045_3_13 : pluckerChunk 265 86 86 41 351 1 43 cML_w21GeometryArithmetic7045_3 rIL_w21GeometryArithmetic7045_3 1932 26 73 64791183 3923096111 = (64800513, 3925419157) := by decide +kernel
private theorem w21GeometryArithmetic7045_3_14 : pluckerChunk 265 86 86 41 351 1 43 cML_w21GeometryArithmetic7045_3 rIL_w21GeometryArithmetic7045_3 1932 26 47 64800513 3925419157 = (64800513, 3925419157) := by decide +kernel
private theorem w21GeometryArithmetic7045_3_15 : pluckerChunk 265 86 86 41 351 1 43 cML_w21GeometryArithmetic7045_3 rIL_w21GeometryArithmetic7045_3 1932 26 21 64800513 3925419157 = (64800513, 3925419157) := by decide +kernel
private theorem w21GeometryArithmetic7045_3_16 : pluckerChunk 265 86 86 41 351 1 43 cML_w21GeometryArithmetic7045_3 rIL_w21GeometryArithmetic7045_3 1932 21 0 64800513 3925419157 = (64800513, 3925419157) := by decide +kernel
theorem w21GeometryArithmetic7045_3 : pluckerUGFast 265 86 86 41 351 1 = (64800513, 3925419157) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_3 root_w21GeometryArithmetic7045_3 cm_w21GeometryArithmetic7045_3 rl_w21GeometryArithmetic7045_3
  rw [show 86 + 351 = 26 + 411 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_3_0]
  rw [show 411 = 26 + 385 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_3_1]
  rw [show 385 = 26 + 359 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_3_2]
  rw [show 359 = 26 + 333 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_3_3]
  rw [show 333 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_3_4]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_3_5]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_3_6]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_3_7]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_3_8]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_3_9]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_3_10]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_3_11]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_3_12]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_3_13]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_3_14]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_3_15]
  exact w21GeometryArithmetic7045_3_16

private theorem w21GeometryArithmetic7045_4_0 : triRankChunk 323 143 143 68 70 370 0 = 1289414 := by decide +kernel
private theorem w21GeometryArithmetic7045_4_1 : triRankChunk 323 143 143 68 70 300 1289414 = 9978720 := by decide +kernel
private theorem w21GeometryArithmetic7045_4_2 : triRankChunk 323 143 143 68 70 230 9978720 = 34294273 := by decide +kernel
private theorem w21GeometryArithmetic7045_4_3 : triRankChunk 323 143 143 68 70 160 34294273 = 81561514 := by decide +kernel
private theorem w21GeometryArithmetic7045_4_4 : triRankChunk 323 143 143 68 70 90 81561514 = 148655194 := by decide +kernel
private theorem w21GeometryArithmetic7045_4_5 : triRankChunk 323 143 143 68 70 20 148655194 = 179803465 := by decide +kernel
private theorem w21GeometryArithmetic7045_4_6 : triRankChunk 323 143 143 68 20 0 179803465 = 180278940 := by decide +kernel
theorem w21GeometryArithmetic7045_4 : triRankFastB 323 439 143 143 68 = 180278940 := by
  apply triRankFastB_of_chunk
  rw [show 439 + 1 = 70 + 370 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_4_0]
  rw [show 370 = 70 + 300 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_4_1]
  rw [show 300 = 70 + 230 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_4_2]
  rw [show 230 = 70 + 160 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_4_3]
  rw [show 160 = 70 + 90 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_4_4]
  rw [show 90 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_4_5]
  exact w21GeometryArithmetic7045_4_6

private def cML_w21GeometryArithmetic7045_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2484, 2553, 2622, 2691, 2760, 2829, 2898, 2966, 3033, 3099, 3164, 3228, 3291, 3353, 3414, 3474, 3533, 3591, 3648, 3704, 3759, 3813, 3866, 3918, 3969, 4019, 4068, 4116, 4163, 4209, 4254, 4298, 4341, 4383, 4424, 4464, 4503, 4541, 4578, 4614, 4649, 4683, 4716, 4748, 4779, 4809, 4838, 4866, 4893, 4919, 4944, 4968, 4991, 5013, 5034, 5054, 5073, 5091, 5108, 5124, 5139, 5153, 5166, 5178, 5189, 5199, 5208, 5216, 5223, 5229, 5234, 5238, 5241, 5243]
private def rIL_w21GeometryArithmetic7045_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804, 1847, 1891, 1935, 1980, 2025, 2071, 2117, 2164, 2211, 2259, 2307, 2356, 2405, 2455, 2505, 2556, 2607, 2659, 2711, 2764, 2817, 2871, 2925, 2980, 3035, 3091, 3147, 3204, 3261, 3319, 3377, 3436, 3495, 3555, 3615, 3676, 3737, 3799, 3861, 3924, 3987, 4051, 4115, 4180, 4245, 4311, 4377, 4444, 4511, 4579, 4647, 4716, 4785, 4855, 4925, 4996, 5067, 5139, 5211]
private theorem cMF_w21GeometryArithmetic7045_5 : cFastB 143 143 68 582 143 143 = 5244 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_5 : Nat.sqrt 5244 = 72 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_5 : buildCMid 143 143 68 582 (nmin (439 + 1) 143) 0 = cML_w21GeometryArithmetic7045_5 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_5 : buildRInf 5 5244 200 1 = rIL_w21GeometryArithmetic7045_5 := by decide +kernel
private theorem w21GeometryArithmetic7045_5_0 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 699 0 0 = (731143, 5717830) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_1 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 673 731143 5717830 = (5241051, 52392984) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_2 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 647 5241051 52392984 = (16704389, 203702000) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_3 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 621 16704389 203702000 = (37876927, 545810642) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_4 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 595 37876927 545810642 = (71095541, 1183302988) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_5 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 569 71095541 1183302988 = (116297606, 2233404162) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_6 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 543 116297606 2233404162 = (161898288, 3805527471) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_7 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 517 161898288 3805527471 = (205255338, 5998122981) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_8 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 491 205255338 5998122981 = (245789341, 8871884449) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_9 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 465 245789341 8871884449 = (283056563, 12396965815) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_10 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 439 283056563 12396965815 = (316831461, 16452327198) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_11 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 413 316831461 16452327198 = (347062311, 20865376930) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_12 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 387 347062311 20865376930 = (373748217, 25451950454) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_13 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 361 373748217 25451950454 = (396889179, 30027710682) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_14 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 335 396889179 30027710682 = (416485197, 34408320526) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_15 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 309 416485197 34408320526 = (432536271, 38409442898) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_16 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 283 432536271 38409442898 = (445042656, 41846814660) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_17 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 257 445042656 41846814660 = (454059703, 44553561412) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_18 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 231 454059703 44553561412 = (459862539, 46441947262) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_19 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 205 459862539 46441947262 = (462960868, 47529834551) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_20 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 179 462960868 47529834551 = (464092882, 47958078367) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_21 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 153 464092882 47958078367 = (464224728, 48011658419) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_22 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 127 464224728 48011658419 = (464224728, 48011658419) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_23 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 101 464224728 48011658419 = (464224728, 48011658419) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_24 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 75 464224728 48011658419 = (464224728, 48011658419) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_25 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 49 464224728 48011658419 = (464224728, 48011658419) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_26 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 26 23 464224728 48011658419 = (464224728, 48011658419) := by decide +kernel
private theorem w21GeometryArithmetic7045_5_27 : pluckerChunk 439 143 143 68 582 5 72 cML_w21GeometryArithmetic7045_5 rIL_w21GeometryArithmetic7045_5 5244 23 0 464224728 48011658419 = (464224728, 48011658419) := by decide +kernel
theorem w21GeometryArithmetic7045_5 : pluckerUGFast 439 143 143 68 582 5 = (464224728, 48011658419) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_5 root_w21GeometryArithmetic7045_5 cm_w21GeometryArithmetic7045_5 rl_w21GeometryArithmetic7045_5
  rw [show 143 + 582 = 26 + 699 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_0]
  rw [show 699 = 26 + 673 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_1]
  rw [show 673 = 26 + 647 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_2]
  rw [show 647 = 26 + 621 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_3]
  rw [show 621 = 26 + 595 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_4]
  rw [show 595 = 26 + 569 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_5]
  rw [show 569 = 26 + 543 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_6]
  rw [show 543 = 26 + 517 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_7]
  rw [show 517 = 26 + 491 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_8]
  rw [show 491 = 26 + 465 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_9]
  rw [show 465 = 26 + 439 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_10]
  rw [show 439 = 26 + 413 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_11]
  rw [show 413 = 26 + 387 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_12]
  rw [show 387 = 26 + 361 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_13]
  rw [show 361 = 26 + 335 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_14]
  rw [show 335 = 26 + 309 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_15]
  rw [show 309 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_16]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_17]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_18]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_19]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_20]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_21]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_22]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_23]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_24]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_25]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_5_26]
  exact w21GeometryArithmetic7045_5_27

end Koala7000.MiddleBanks

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w21GeometryArithmetic7045_6_0 : triRankChunk 368 163 163 78 70 431 0 = 1513554 := by decide +kernel
private theorem w21GeometryArithmetic7045_6_1 : triRankChunk 368 163 163 78 70 361 1513554 = 11345509 := by decide +kernel
private theorem w21GeometryArithmetic7045_6_2 : triRankChunk 368 163 163 78 70 291 11345509 = 38833387 := by decide +kernel
private theorem w21GeometryArithmetic7045_6_3 : triRankChunk 368 163 163 78 70 221 38833387 = 93148262 := by decide +kernel
private theorem w21GeometryArithmetic7045_6_4 : triRankChunk 368 163 163 78 70 151 93148262 = 179864900 := by decide +kernel
private theorem w21GeometryArithmetic7045_6_5 : triRankChunk 368 163 163 78 70 81 179864900 = 274612695 := by decide +kernel
private theorem w21GeometryArithmetic7045_6_6 : triRankChunk 368 163 163 78 70 11 274612695 = 302807787 := by decide +kernel
private theorem w21GeometryArithmetic7045_6_7 : triRankChunk 368 163 163 78 11 0 302807787 = 302910890 := by decide +kernel
theorem w21GeometryArithmetic7045_6 : triRankFastB 368 500 163 163 78 = 302910890 := by
  apply triRankFastB_of_chunk
  rw [show 500 + 1 = 70 + 431 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_6_0]
  rw [show 431 = 70 + 361 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_6_1]
  rw [show 361 = 70 + 291 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_6_2]
  rw [show 291 = 70 + 221 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_6_3]
  rw [show 221 = 70 + 151 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_6_4]
  rw [show 151 = 70 + 81 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_6_5]
  rw [show 81 = 70 + 11 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_6_6]
  exact w21GeometryArithmetic7045_6_7

private def cML_w21GeometryArithmetic7045_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3239, 3318, 3397, 3476, 3555, 3634, 3713, 3791, 3868, 3944, 4019, 4093, 4166, 4238, 4309, 4379, 4448, 4516, 4583, 4649, 4714, 4778, 4841, 4903, 4964, 5024, 5083, 5141, 5198, 5254, 5309, 5363, 5416, 5468, 5519, 5569, 5618, 5666, 5713, 5759, 5804, 5848, 5891, 5933, 5974, 6014, 6053, 6091, 6128, 6164, 6199, 6233, 6266, 6298, 6329, 6359, 6388, 6416, 6443, 6469, 6494, 6518, 6541, 6563, 6584, 6604, 6623, 6641, 6658, 6674, 6689, 6703, 6716, 6728, 6739, 6749, 6758, 6766, 6773, 6779, 6784, 6788, 6791, 6793]
private def rIL_w21GeometryArithmetic7045_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489, 4557, 4626, 4695, 4765, 4835, 4906, 4977, 5049, 5121, 5194, 5267, 5341, 5415, 5490, 5565, 5641, 5717, 5794, 5871, 5949, 6027, 6106, 6185, 6265, 6345, 6426, 6507, 6589, 6671, 6754]
private theorem cMF_w21GeometryArithmetic7045_7 : cFastB 163 163 78 663 163 163 = 6794 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_7 : Nat.sqrt 6794 = 82 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_7 : buildCMid 163 163 78 663 (nmin (500 + 1) 163) 0 = cML_w21GeometryArithmetic7045_7 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_7 : buildRInf 9 6794 200 1 = rIL_w21GeometryArithmetic7045_7 := by decide +kernel
private theorem w21GeometryArithmetic7045_7_0 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 800 0 0 = (829696, 9806684) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_1 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 774 829696 9806684 = (5967972, 83512023) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_2 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 748 5967972 83512023 = (19090409, 309012283) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_3 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 722 19090409 309012283 = (43453693, 799358667) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_4 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 696 43453693 799358667 = (81895616, 1688686350) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_5 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 670 81895616 1688686350 = (136835075, 3128144427) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_6 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 644 136835075 3128144427 = (204699527, 5274463336) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_7 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 618 204699527 5274463336 = (270909840, 8261175812) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_8 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 592 270909840 8261175812 = (333972491, 12206959404) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_9 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 566 333972491 12206959404 = (393242273, 17168070986) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_10 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 540 393242273 17168070986 = (448253815, 23085551471) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_11 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 514 448253815 23085551471 = (498750968, 29801637707) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_12 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 488 498750968 29801637707 = (544657530, 37097143132) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_13 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 462 544657530 37097143132 = (585971348, 44733722329) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_14 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 436 585971348 44733722329 = (622692422, 52472552610) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_15 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 410 622692422 52472552610 = (654820752, 60074811287) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_16 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 384 654820752 60074811287 = (682356338, 67301675672) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_17 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 358 682356338 67301675672 = (705299180, 73914323077) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_18 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 332 705299180 73914323077 = (723649283, 79673932459) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_19 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 306 723649283 79673932459 = (737444852, 84355208813) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_20 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 280 737444852 84355208813 = (746964791, 87827055041) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_21 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 254 746964791 87827055041 = (752745098, 90083358620) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_22 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 228 752745098 90083358620 = (755550329, 91253311843) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_23 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 202 755550329 91253311843 = (756373528, 91620366115) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_24 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 176 756373528 91620366115 = (756414709, 91639951435) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_25 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 150 756414709 91639951435 = (756414709, 91639951435) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_26 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 124 756414709 91639951435 = (756414709, 91639951435) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_27 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 98 756414709 91639951435 = (756414709, 91639951435) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_28 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 72 756414709 91639951435 = (756414709, 91639951435) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_29 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 46 756414709 91639951435 = (756414709, 91639951435) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_30 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 26 20 756414709 91639951435 = (756414709, 91639951435) := by decide +kernel
private theorem w21GeometryArithmetic7045_7_31 : pluckerChunk 500 163 163 78 663 9 82 cML_w21GeometryArithmetic7045_7 rIL_w21GeometryArithmetic7045_7 6794 20 0 756414709 91639951435 = (756414709, 91639951435) := by decide +kernel
theorem w21GeometryArithmetic7045_7 : pluckerUGFast 500 163 163 78 663 9 = (756414709, 91639951435) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_7 root_w21GeometryArithmetic7045_7 cm_w21GeometryArithmetic7045_7 rl_w21GeometryArithmetic7045_7
  rw [show 163 + 663 = 26 + 800 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_0]
  rw [show 800 = 26 + 774 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_1]
  rw [show 774 = 26 + 748 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_2]
  rw [show 748 = 26 + 722 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_3]
  rw [show 722 = 26 + 696 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_4]
  rw [show 696 = 26 + 670 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_5]
  rw [show 670 = 26 + 644 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_6]
  rw [show 644 = 26 + 618 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_7]
  rw [show 618 = 26 + 592 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_8]
  rw [show 592 = 26 + 566 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_9]
  rw [show 566 = 26 + 540 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_10]
  rw [show 540 = 26 + 514 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_11]
  rw [show 514 = 26 + 488 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_12]
  rw [show 488 = 26 + 462 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_13]
  rw [show 462 = 26 + 436 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_14]
  rw [show 436 = 26 + 410 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_15]
  rw [show 410 = 26 + 384 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_16]
  rw [show 384 = 26 + 358 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_17]
  rw [show 358 = 26 + 332 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_18]
  rw [show 332 = 26 + 306 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_19]
  rw [show 306 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_20]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_21]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_22]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_23]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_24]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_25]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_26]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_27]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_28]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_29]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_7_30]
  exact w21GeometryArithmetic7045_7_31

private theorem w21GeometryArithmetic7045_8_0 : triRankChunk 372 165 165 78 70 437 0 = 1513577 := by decide +kernel
private theorem w21GeometryArithmetic7045_8_1 : triRankChunk 372 165 165 78 70 367 1513577 = 11371366 := by decide +kernel
private theorem w21GeometryArithmetic7045_8_2 : triRankChunk 372 165 165 78 70 297 11371366 = 39011661 := by decide +kernel
private theorem w21GeometryArithmetic7045_8_3 : triRankChunk 372 165 165 78 70 227 39011661 = 93754990 := by decide +kernel
private theorem w21GeometryArithmetic7045_8_4 : triRankChunk 372 165 165 78 70 157 93754990 = 181570846 := by decide +kernel
private theorem w21GeometryArithmetic7045_8_5 : triRankChunk 372 165 165 78 70 87 181570846 = 281665736 := by decide +kernel
private theorem w21GeometryArithmetic7045_8_6 : triRankChunk 372 165 165 78 70 17 281665736 = 316203296 := by decide +kernel
private theorem w21GeometryArithmetic7045_8_7 : triRankChunk 372 165 165 78 17 0 316203296 = 316552136 := by decide +kernel
theorem w21GeometryArithmetic7045_8 : triRankFastB 372 506 165 165 78 = 316552136 := by
  apply triRankFastB_of_chunk
  rw [show 506 + 1 = 70 + 437 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_8_0]
  rw [show 437 = 70 + 367 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_8_1]
  rw [show 367 = 70 + 297 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_8_2]
  rw [show 297 = 70 + 227 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_8_3]
  rw [show 227 = 70 + 157 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_8_4]
  rw [show 157 = 70 + 87 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_8_5]
  rw [show 87 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_8_6]
  exact w21GeometryArithmetic7045_8_7

private def cML_w21GeometryArithmetic7045_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3239, 3318, 3397, 3476, 3555, 3634, 3713, 3792, 3871, 3949, 4026, 4102, 4177, 4251, 4324, 4396, 4467, 4537, 4606, 4674, 4741, 4807, 4872, 4936, 4999, 5061, 5122, 5182, 5241, 5299, 5356, 5412, 5467, 5521, 5574, 5626, 5677, 5727, 5776, 5824, 5871, 5917, 5962, 6006, 6049, 6091, 6132, 6172, 6211, 6249, 6286, 6322, 6357, 6391, 6424, 6456, 6487, 6517, 6546, 6574, 6601, 6627, 6652, 6676, 6699, 6721, 6742, 6762, 6781, 6799, 6816, 6832, 6847, 6861, 6874, 6886, 6897, 6907, 6916, 6924, 6931, 6937, 6942, 6946, 6949, 6951]
private def rIL_w21GeometryArithmetic7045_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489, 4557, 4626, 4695, 4765, 4835, 4906, 4977, 5049, 5121, 5194, 5267, 5341, 5415, 5490, 5565, 5641, 5717, 5794, 5871, 5949, 6027, 6106, 6185, 6265, 6345, 6426, 6507, 6589, 6671, 6754, 6837, 6921]
private theorem cMF_w21GeometryArithmetic7045_9 : cFastB 165 165 78 671 165 165 = 6952 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_9 : Nat.sqrt 6952 = 83 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_9 : buildCMid 165 165 78 671 (nmin (506 + 1) 165) 0 = cML_w21GeometryArithmetic7045_9 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_9 : buildRInf 9 6952 200 1 = rIL_w21GeometryArithmetic7045_9 := by decide +kernel
private theorem w21GeometryArithmetic7045_9_0 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 810 0 0 = (840070, 9929240) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_1 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 784 840070 9929240 = (6044490, 84580953) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_2 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 758 6044490 84580953 = (19341569, 313064149) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_3 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 732 19341569 313064149 = (44040721, 810099753) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_4 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 706 44040721 810099753 = (83032466, 1711949634) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_5 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 680 83032466 1711949634 = (138788429, 3172346559) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_6 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 654 138788429 3172346559 = (208754360, 5352504124) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_7 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 628 208754360 5352504124 = (277591739, 8390615948) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_8 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 602 277591739 8390615948 = (343280822, 12410761481) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_9 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 576 343280822 12410761481 = (405160499, 17480537936) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_10 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 550 405160499 17480537936 = (462732181, 23554739261) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_11 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 524 462732181 23554739261 = (515709441, 30483364589) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_12 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 498 515709441 30483364589 = (563992169, 38048766329) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_13 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 472 563992169 38048766329 = (607575345, 46007721749) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_14 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 446 607575345 46007721749 = (646458969, 54115854145) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_15 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 420 646458969 54115854145 = (680643041, 62128786813) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_16 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 394 680643041 62128786813 = (710127561, 69802143049) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_17 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 368 710127561 69802143049 = (734912529, 76891546149) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_18 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 342 734912529 76891546149 = (754997945, 83152619409) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_19 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 316 754997945 83152619409 = (770399934, 88346660838) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_20 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 290 770399934 88346660838 = (781329151, 92309573086) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_21 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 264 781329151 92309573086 = (788267940, 95002744531) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_22 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 238 788267940 95002744531 = (791928129, 96519795868) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_23 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 212 791928129 96519795868 = (793250034, 97105018683) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_24 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 186 793250034 97105018683 = (793401801, 97176648624) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_25 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 160 793401801 97176648624 = (793401801, 97176648624) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_26 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 134 793401801 97176648624 = (793401801, 97176648624) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_27 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 108 793401801 97176648624 = (793401801, 97176648624) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_28 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 82 793401801 97176648624 = (793401801, 97176648624) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_29 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 56 793401801 97176648624 = (793401801, 97176648624) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_30 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 30 793401801 97176648624 = (793401801, 97176648624) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_31 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 26 4 793401801 97176648624 = (793401801, 97176648624) := by decide +kernel
private theorem w21GeometryArithmetic7045_9_32 : pluckerChunk 506 165 165 78 671 9 83 cML_w21GeometryArithmetic7045_9 rIL_w21GeometryArithmetic7045_9 6952 4 0 793401801 97176648624 = (793401801, 97176648624) := by decide +kernel
theorem w21GeometryArithmetic7045_9 : pluckerUGFast 506 165 165 78 671 9 = (793401801, 97176648624) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_9 root_w21GeometryArithmetic7045_9 cm_w21GeometryArithmetic7045_9 rl_w21GeometryArithmetic7045_9
  rw [show 165 + 671 = 26 + 810 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_0]
  rw [show 810 = 26 + 784 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_1]
  rw [show 784 = 26 + 758 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_2]
  rw [show 758 = 26 + 732 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_3]
  rw [show 732 = 26 + 706 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_4]
  rw [show 706 = 26 + 680 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_5]
  rw [show 680 = 26 + 654 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_6]
  rw [show 654 = 26 + 628 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_7]
  rw [show 628 = 26 + 602 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_8]
  rw [show 602 = 26 + 576 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_9]
  rw [show 576 = 26 + 550 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_10]
  rw [show 550 = 26 + 524 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_11]
  rw [show 524 = 26 + 498 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_12]
  rw [show 498 = 26 + 472 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_13]
  rw [show 472 = 26 + 446 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_14]
  rw [show 446 = 26 + 420 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_15]
  rw [show 420 = 26 + 394 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_16]
  rw [show 394 = 26 + 368 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_17]
  rw [show 368 = 26 + 342 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_18]
  rw [show 342 = 26 + 316 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_19]
  rw [show 316 = 26 + 290 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_20]
  rw [show 290 = 26 + 264 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_21]
  rw [show 264 = 26 + 238 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_22]
  rw [show 238 = 26 + 212 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_23]
  rw [show 212 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_24]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_25]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_26]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_27]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_28]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_29]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_30]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_9_31]
  exact w21GeometryArithmetic7045_9_32

private theorem w21GeometryArithmetic7045_10_0 : triRankChunk 375 167 167 79 70 441 0 = 1572276 := by decide +kernel
private theorem w21GeometryArithmetic7045_10_1 : triRankChunk 375 167 167 79 70 371 1572276 = 11656997 := by decide +kernel
private theorem w21GeometryArithmetic7045_10_2 : triRankChunk 375 167 167 79 70 301 11656997 = 39806793 := by decide +kernel
private theorem w21GeometryArithmetic7045_10_3 : triRankChunk 375 167 167 79 70 231 39806793 = 95483019 := by decide +kernel
private theorem w21GeometryArithmetic7045_10_4 : triRankChunk 375 167 167 79 70 161 95483019 = 184938855 := by decide +kernel
private theorem w21GeometryArithmetic7045_10_5 : triRankChunk 375 167 167 79 70 91 184938855 = 289122410 := by decide +kernel
private theorem w21GeometryArithmetic7045_10_6 : triRankChunk 375 167 167 79 70 21 289122410 = 328304529 := by decide +kernel
private theorem w21GeometryArithmetic7045_10_7 : triRankChunk 375 167 167 79 21 0 328304529 = 328942089 := by decide +kernel
theorem w21GeometryArithmetic7045_10 : triRankFastB 375 510 167 167 79 = 328942089 := by
  apply triRankFastB_of_chunk
  rw [show 510 + 1 = 70 + 441 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_10_0]
  rw [show 441 = 70 + 371 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_10_1]
  rw [show 371 = 70 + 301 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_10_2]
  rw [show 301 = 70 + 231 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_10_3]
  rw [show 231 = 70 + 161 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_10_4]
  rw [show 161 = 70 + 91 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_10_5]
  rw [show 91 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_10_6]
  exact w21GeometryArithmetic7045_10_7

private def cML_w21GeometryArithmetic7045_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3240, 3320, 3400, 3480, 3560, 3640, 3720, 3800, 3880, 3960, 4039, 4117, 4194, 4270, 4345, 4419, 4492, 4564, 4635, 4705, 4774, 4842, 4909, 4975, 5040, 5104, 5167, 5229, 5290, 5350, 5409, 5467, 5524, 5580, 5635, 5689, 5742, 5794, 5845, 5895, 5944, 5992, 6039, 6085, 6130, 6174, 6217, 6259, 6300, 6340, 6379, 6417, 6454, 6490, 6525, 6559, 6592, 6624, 6655, 6685, 6714, 6742, 6769, 6795, 6820, 6844, 6867, 6889, 6910, 6930, 6949, 6967, 6984, 7000, 7015, 7029, 7042, 7054, 7065, 7075, 7084, 7092, 7099, 7105, 7110, 7114, 7117, 7119]
private def rIL_w21GeometryArithmetic7045_11 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371, 2420, 2470, 2520, 2571, 2622, 2674, 2726, 2779, 2832, 2886, 2940, 2995, 3050, 3106, 3162, 3219, 3276, 3334, 3392, 3451, 3510, 3570, 3630, 3691, 3752, 3814, 3876, 3939, 4002, 4066, 4130, 4195, 4260, 4326, 4392, 4459, 4526, 4594, 4662, 4731, 4800, 4870, 4940, 5011, 5082, 5154, 5226, 5299, 5372, 5446, 5520, 5595, 5670, 5746, 5822, 5899, 5976, 6054, 6132, 6211, 6290, 6370, 6450, 6531, 6612, 6694, 6776, 6859, 6942, 7026, 7110]
private theorem cMF_w21GeometryArithmetic7045_11 : cFastB 167 167 79 677 167 167 = 7120 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_11 : Nat.sqrt 7120 = 84 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_11 : buildCMid 167 167 79 677 (nmin (510 + 1) 167) 0 = cML_w21GeometryArithmetic7045_11 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_11 : buildRInf 4 7120 200 1 = rIL_w21GeometryArithmetic7045_11 := by decide +kernel
private theorem w21GeometryArithmetic7045_11_0 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 818 0 0 = (855631, 5834919) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_1 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 792 855631 5834919 = (6159267, 55388013) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_2 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 766 6159267 55388013 = (19718309, 220550403) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_3 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 740 19718309 220550403 = (44921263, 601605067) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_4 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 714 44921263 601605067 = (84737741, 1323155855) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_5 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 688 84737741 1323155855 = (141718460, 2530057457) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_6 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 662 141718460 2530057457 = (214362450, 4380197450) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_7 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 636 214362450 4380197450 = (286866115, 7020401961) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_8 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 610 286866115 7020401961 = (356572282, 10589622180) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_9 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 584 356572282 10589622180 = (422800721, 15198832747) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_10 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 558 422800721 15198832747 = (484915306, 20880988619) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_11 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 532 484915306 20880988619 = (542477199, 27549443947) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_12 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 506 542477199 27549443947 = (595270951, 35019426373) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_13 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 480 595270951 35019426373 = (643252131, 43051843103) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_14 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 454 643252131 43051843103 = (686420191, 51396531273) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_15 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 428 686420191 51396531273 = (724775131, 59803208643) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_16 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 402 724775131 59803208643 = (758316951, 68021592973) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_17 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 376 758316951 68021592973 = (787045651, 75801402023) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_18 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 350 787045651 75801402023 = (810961231, 82892353553) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_19 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 324 810961231 82892353553 = (830065762, 89044863250) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_20 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 298 830065762 89044863250 = (844446986, 94040631210) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_21 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 272 844446986 94040631210 = (854419507, 97756923222) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_22 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 246 854419507 97756923222 = (860528181, 100189740244) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_23 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 220 860528181 100189740244 = (863546352, 101472295760) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_24 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 194 863546352 101472295760 = (864475852, 101894070492) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_25 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 168 864475852 101894070492 = (864533296, 101921838630) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_26 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 142 864533296 101921838630 = (864533296, 101921838630) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_27 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 116 864533296 101921838630 = (864533296, 101921838630) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_28 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 90 864533296 101921838630 = (864533296, 101921838630) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_29 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 64 864533296 101921838630 = (864533296, 101921838630) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_30 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 38 864533296 101921838630 = (864533296, 101921838630) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_31 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 26 12 864533296 101921838630 = (864533296, 101921838630) := by decide +kernel
private theorem w21GeometryArithmetic7045_11_32 : pluckerChunk 510 167 167 79 677 4 84 cML_w21GeometryArithmetic7045_11 rIL_w21GeometryArithmetic7045_11 7120 12 0 864533296 101921838630 = (864533296, 101921838630) := by decide +kernel
theorem w21GeometryArithmetic7045_11 : pluckerUGFast 510 167 167 79 677 4 = (864533296, 101921838630) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_11 root_w21GeometryArithmetic7045_11 cm_w21GeometryArithmetic7045_11 rl_w21GeometryArithmetic7045_11
  rw [show 167 + 677 = 26 + 818 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_0]
  rw [show 818 = 26 + 792 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_1]
  rw [show 792 = 26 + 766 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_2]
  rw [show 766 = 26 + 740 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_3]
  rw [show 740 = 26 + 714 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_4]
  rw [show 714 = 26 + 688 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_5]
  rw [show 688 = 26 + 662 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_6]
  rw [show 662 = 26 + 636 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_7]
  rw [show 636 = 26 + 610 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_8]
  rw [show 610 = 26 + 584 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_9]
  rw [show 584 = 26 + 558 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_10]
  rw [show 558 = 26 + 532 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_11]
  rw [show 532 = 26 + 506 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_12]
  rw [show 506 = 26 + 480 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_13]
  rw [show 480 = 26 + 454 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_14]
  rw [show 454 = 26 + 428 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_15]
  rw [show 428 = 26 + 402 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_16]
  rw [show 402 = 26 + 376 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_17]
  rw [show 376 = 26 + 350 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_18]
  rw [show 350 = 26 + 324 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_19]
  rw [show 324 = 26 + 298 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_20]
  rw [show 298 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_21]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_22]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_23]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_24]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_25]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_26]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_27]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_28]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_29]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_30]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_11_31]
  exact w21GeometryArithmetic7045_11_32

end Koala7000.MiddleBanks

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w21GeometryArithmetic7045_12_0 : triRankChunk 44 18 18 8 61 0 0 = 67274 := by decide +kernel
theorem w21GeometryArithmetic7045_12 : triRankFastB 44 60 18 18 8 = 67274 := by
  apply triRankFastB_of_chunk
  exact w21GeometryArithmetic7045_12_0

private def cML_w21GeometryArithmetic7045_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 71, 78, 84, 89, 93, 96, 98]
private def rIL_w21GeometryArithmetic7045_13 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91]
private theorem cMF_w21GeometryArithmetic7045_13 : cFastB 18 18 8 78 18 18 = 99 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_13 : Nat.sqrt 99 = 9 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_13 : buildCMid 18 18 8 78 (nmin (60 + 1) 18) 0 = cML_w21GeometryArithmetic7045_13 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_13 : buildRInf 2 99 200 1 = rIL_w21GeometryArithmetic7045_13 := by decide +kernel
private theorem w21GeometryArithmetic7045_13_0 : pluckerChunk 60 18 18 8 78 2 9 cML_w21GeometryArithmetic7045_13 rIL_w21GeometryArithmetic7045_13 99 26 70 0 0 = (66519, 386589) := by decide +kernel
private theorem w21GeometryArithmetic7045_13_1 : pluckerChunk 60 18 18 8 78 2 9 cML_w21GeometryArithmetic7045_13 rIL_w21GeometryArithmetic7045_13 99 26 44 66519 386589 = (140523, 1963179) := by decide +kernel
private theorem w21GeometryArithmetic7045_13_2 : pluckerChunk 60 18 18 8 78 2 9 cML_w21GeometryArithmetic7045_13 rIL_w21GeometryArithmetic7045_13 99 26 18 140523 1963179 = (153627, 2515396) := by decide +kernel
private theorem w21GeometryArithmetic7045_13_3 : pluckerChunk 60 18 18 8 78 2 9 cML_w21GeometryArithmetic7045_13 rIL_w21GeometryArithmetic7045_13 99 18 0 153627 2515396 = (153627, 2515396) := by decide +kernel
theorem w21GeometryArithmetic7045_13 : pluckerUGFast 60 18 18 8 78 2 = (153627, 2515396) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_13 root_w21GeometryArithmetic7045_13 cm_w21GeometryArithmetic7045_13 rl_w21GeometryArithmetic7045_13
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_13_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_13_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_13_2]
  exact w21GeometryArithmetic7045_13_3

private theorem w21GeometryArithmetic7045_14_0 : triRankChunk 157 69 69 33 70 145 0 = 599327 := by decide +kernel
private theorem w21GeometryArithmetic7045_14_1 : triRankChunk 157 69 69 33 70 75 599327 = 4940418 := by decide +kernel
private theorem w21GeometryArithmetic7045_14_2 : triRankChunk 157 69 69 33 70 5 4940418 = 10302285 := by decide +kernel
private theorem w21GeometryArithmetic7045_14_3 : triRankChunk 157 69 69 33 5 0 10302285 = 10307675 := by decide +kernel
theorem w21GeometryArithmetic7045_14 : triRankFastB 157 214 69 69 33 = 10307675 := by
  apply triRankFastB_of_chunk
  rw [show 214 + 1 = 70 + 145 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_14_0]
  rw [show 145 = 70 + 75 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_14_1]
  rw [show 75 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_14_2]
  exact w21GeometryArithmetic7045_14_3

private def cML_w21GeometryArithmetic7045_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 730, 762, 793, 823, 852, 880, 907, 933, 958, 982, 1005, 1027, 1048, 1068, 1087, 1105, 1122, 1138, 1153, 1167, 1180, 1192, 1203, 1213, 1222, 1230, 1237, 1243, 1248, 1252, 1255, 1257]
private def rIL_w21GeometryArithmetic7045_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200]
private theorem cMF_w21GeometryArithmetic7045_15 : cFastB 69 69 33 283 69 69 = 1258 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_15 : Nat.sqrt 1258 = 35 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_15 : buildCMid 69 69 33 283 (nmin (214 + 1) 69) 0 = cML_w21GeometryArithmetic7045_15 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_15 : buildRInf 72 1258 200 1 = rIL_w21GeometryArithmetic7045_15 := by decide +kernel
private theorem w21GeometryArithmetic7045_15_0 : pluckerChunk 214 69 69 33 283 72 35 cML_w21GeometryArithmetic7045_15 rIL_w21GeometryArithmetic7045_15 1258 26 326 0 0 = (226275, 16933335) := by decide +kernel
private theorem w21GeometryArithmetic7045_15_1 : pluckerChunk 214 69 69 33 283 72 35 cML_w21GeometryArithmetic7045_15 rIL_w21GeometryArithmetic7045_15 1258 26 300 226275 16933335 = (1517175, 116917953) := by decide +kernel
private theorem w21GeometryArithmetic7045_15_2 : pluckerChunk 214 69 69 33 283 72 35 cML_w21GeometryArithmetic7045_15 rIL_w21GeometryArithmetic7045_15 1258 26 274 1517175 116917953 = (4330721, 347362127) := by decide +kernel
private theorem w21GeometryArithmetic7045_15_3 : pluckerChunk 214 69 69 33 283 72 35 cML_w21GeometryArithmetic7045_15 rIL_w21GeometryArithmetic7045_15 1258 26 248 4330721 347362127 = (6891643, 609167606) := by decide +kernel
private theorem w21GeometryArithmetic7045_15_4 : pluckerChunk 214 69 69 33 283 72 35 cML_w21GeometryArithmetic7045_15 rIL_w21GeometryArithmetic7045_15 1258 26 222 6891643 609167606 = (8602157, 828531777) := by decide +kernel
private theorem w21GeometryArithmetic7045_15_5 : pluckerChunk 214 69 69 33 283 72 35 cML_w21GeometryArithmetic7045_15 rIL_w21GeometryArithmetic7045_15 1258 26 196 8602157 828531777 = (9464664, 961588345) := by decide +kernel
private theorem w21GeometryArithmetic7045_15_6 : pluckerChunk 214 69 69 33 283 72 35 cML_w21GeometryArithmetic7045_15 rIL_w21GeometryArithmetic7045_15 1258 26 170 9464664 961588345 = (9631961, 991660405) := by decide +kernel
private theorem w21GeometryArithmetic7045_15_7 : pluckerChunk 214 69 69 33 283 72 35 cML_w21GeometryArithmetic7045_15 rIL_w21GeometryArithmetic7045_15 1258 26 144 9631961 991660405 = (9631961, 991660405) := by decide +kernel
private theorem w21GeometryArithmetic7045_15_8 : pluckerChunk 214 69 69 33 283 72 35 cML_w21GeometryArithmetic7045_15 rIL_w21GeometryArithmetic7045_15 1258 26 118 9631961 991660405 = (9631961, 991660405) := by decide +kernel
private theorem w21GeometryArithmetic7045_15_9 : pluckerChunk 214 69 69 33 283 72 35 cML_w21GeometryArithmetic7045_15 rIL_w21GeometryArithmetic7045_15 1258 26 92 9631961 991660405 = (9631961, 991660405) := by decide +kernel
private theorem w21GeometryArithmetic7045_15_10 : pluckerChunk 214 69 69 33 283 72 35 cML_w21GeometryArithmetic7045_15 rIL_w21GeometryArithmetic7045_15 1258 26 66 9631961 991660405 = (9631961, 991660405) := by decide +kernel
private theorem w21GeometryArithmetic7045_15_11 : pluckerChunk 214 69 69 33 283 72 35 cML_w21GeometryArithmetic7045_15 rIL_w21GeometryArithmetic7045_15 1258 26 40 9631961 991660405 = (9631961, 991660405) := by decide +kernel
private theorem w21GeometryArithmetic7045_15_12 : pluckerChunk 214 69 69 33 283 72 35 cML_w21GeometryArithmetic7045_15 rIL_w21GeometryArithmetic7045_15 1258 26 14 9631961 991660405 = (9631961, 991660405) := by decide +kernel
private theorem w21GeometryArithmetic7045_15_13 : pluckerChunk 214 69 69 33 283 72 35 cML_w21GeometryArithmetic7045_15 rIL_w21GeometryArithmetic7045_15 1258 14 0 9631961 991660405 = (9631961, 991660405) := by decide +kernel
theorem w21GeometryArithmetic7045_15 : pluckerUGFast 214 69 69 33 283 72 = (9631961, 991660405) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_15 root_w21GeometryArithmetic7045_15 cm_w21GeometryArithmetic7045_15 rl_w21GeometryArithmetic7045_15
  rw [show 69 + 283 = 26 + 326 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_15_0]
  rw [show 326 = 26 + 300 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_15_1]
  rw [show 300 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_15_2]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_15_3]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_15_4]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_15_5]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_15_6]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_15_7]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_15_8]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_15_9]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_15_10]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_15_11]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_15_12]
  exact w21GeometryArithmetic7045_15_13

private def cML_w21GeometryArithmetic7045_16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 730, 762, 793, 823, 852, 880, 907, 933, 958, 982, 1005, 1027, 1048, 1068, 1087, 1105, 1122, 1138, 1153, 1167, 1180, 1192, 1203, 1213, 1222, 1230, 1237, 1243, 1248, 1252, 1255, 1257]
private def rIL_w21GeometryArithmetic7045_16 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230]
private theorem cMF_w21GeometryArithmetic7045_16 : cFastB 69 69 33 283 69 69 = 1258 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_16 : Nat.sqrt 1258 = 35 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_16 : buildCMid 69 69 33 283 (nmin (214 + 1) 69) 0 = cML_w21GeometryArithmetic7045_16 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_16 : buildRInf 4 1258 200 1 = rIL_w21GeometryArithmetic7045_16 := by decide +kernel
private theorem w21GeometryArithmetic7045_16_0 : pluckerChunk 214 69 69 33 283 4 35 cML_w21GeometryArithmetic7045_16 rIL_w21GeometryArithmetic7045_16 1258 26 326 0 0 = (343847, 2347743) := by decide +kernel
private theorem w21GeometryArithmetic7045_16_1 : pluckerChunk 214 69 69 33 283 4 35 cML_w21GeometryArithmetic7045_16 rIL_w21GeometryArithmetic7045_16 1258 26 300 343847 2347743 = (2384379, 21528573) := by decide +kernel
private theorem w21GeometryArithmetic7045_16_2 : pluckerChunk 214 69 69 33 283 4 35 cML_w21GeometryArithmetic7045_16 rIL_w21GeometryArithmetic7045_16 1258 26 274 2384379 21528573 = (7110719, 82477207) := by decide +kernel
private theorem w21GeometryArithmetic7045_16_3 : pluckerChunk 214 69 69 33 283 4 35 cML_w21GeometryArithmetic7045_16 rIL_w21GeometryArithmetic7045_16 1258 26 248 7110719 82477207 = (12180380, 211349828) := by decide +kernel
private theorem w21GeometryArithmetic7045_16_4 : pluckerChunk 214 69 69 33 283 4 35 cML_w21GeometryArithmetic7045_16 rIL_w21GeometryArithmetic7045_16 1258 26 222 12180380 211349828 = (16516447, 416906269) := by decide +kernel
private theorem w21GeometryArithmetic7045_16_5 : pluckerChunk 214 69 69 33 283 4 35 cML_w21GeometryArithmetic7045_16 rIL_w21GeometryArithmetic7045_16 1258 26 196 16516447 416906269 = (20010353, 671791666) := by decide +kernel
private theorem w21GeometryArithmetic7045_16_6 : pluckerChunk 214 69 69 33 283 4 35 cML_w21GeometryArithmetic7045_16 rIL_w21GeometryArithmetic7045_16 1258 26 170 20010353 671791666 = (22653851, 932750923) := by decide +kernel
private theorem w21GeometryArithmetic7045_16_7 : pluckerChunk 214 69 69 33 283 4 35 cML_w21GeometryArithmetic7045_16 rIL_w21GeometryArithmetic7045_16 1258 26 144 22653851 932750923 = (24446941, 1155562824) := by decide +kernel
private theorem w21GeometryArithmetic7045_16_8 : pluckerChunk 214 69 69 33 283 4 35 cML_w21GeometryArithmetic7045_16 rIL_w21GeometryArithmetic7045_16 1258 26 118 24446941 1155562824 = (25404374, 1298408668) := by decide +kernel
private theorem w21GeometryArithmetic7045_16_9 : pluckerChunk 214 69 69 33 283 4 35 cML_w21GeometryArithmetic7045_16 rIL_w21GeometryArithmetic7045_16 1258 26 92 25404374 1298408668 = (25694157, 1348663452) := by decide +kernel
private theorem w21GeometryArithmetic7045_16_10 : pluckerChunk 214 69 69 33 283 4 35 cML_w21GeometryArithmetic7045_16 rIL_w21GeometryArithmetic7045_16 1258 26 66 25694157 1348663452 = (25706056, 1351008512) := by decide +kernel
private theorem w21GeometryArithmetic7045_16_11 : pluckerChunk 214 69 69 33 283 4 35 cML_w21GeometryArithmetic7045_16 rIL_w21GeometryArithmetic7045_16 1258 26 40 25706056 1351008512 = (25706056, 1351008512) := by decide +kernel
private theorem w21GeometryArithmetic7045_16_12 : pluckerChunk 214 69 69 33 283 4 35 cML_w21GeometryArithmetic7045_16 rIL_w21GeometryArithmetic7045_16 1258 26 14 25706056 1351008512 = (25706056, 1351008512) := by decide +kernel
private theorem w21GeometryArithmetic7045_16_13 : pluckerChunk 214 69 69 33 283 4 35 cML_w21GeometryArithmetic7045_16 rIL_w21GeometryArithmetic7045_16 1258 14 0 25706056 1351008512 = (25706056, 1351008512) := by decide +kernel
theorem w21GeometryArithmetic7045_16 : pluckerUGFast 214 69 69 33 283 4 = (25706056, 1351008512) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_16 root_w21GeometryArithmetic7045_16 cm_w21GeometryArithmetic7045_16 rl_w21GeometryArithmetic7045_16
  rw [show 69 + 283 = 26 + 326 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_16_0]
  rw [show 326 = 26 + 300 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_16_1]
  rw [show 300 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_16_2]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_16_3]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_16_4]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_16_5]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_16_6]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_16_7]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_16_8]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_16_9]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_16_10]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_16_11]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_16_12]
  exact w21GeometryArithmetic7045_16_13

private theorem w21GeometryArithmetic7045_17_0 : triRankChunk 149 64 64 29 70 134 0 = 530415 := by decide +kernel
private theorem w21GeometryArithmetic7045_17_1 : triRankChunk 149 64 64 29 70 64 530415 = 4436484 := by decide +kernel
private theorem w21GeometryArithmetic7045_17_2 : triRankChunk 149 64 64 29 64 0 4436484 = 8043054 := by decide +kernel
theorem w21GeometryArithmetic7045_17 : triRankFastB 149 203 64 64 29 = 8043054 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 70 + 134 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_17_0]
  rw [show 134 = 70 + 64 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_17_1]
  exact w21GeometryArithmetic7045_17_2

end Koala7000.MiddleBanks

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w21GeometryArithmetic7045_18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 674, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_w21GeometryArithmetic7045_18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_w21GeometryArithmetic7045_18 : cFastB 64 64 29 267 64 64 = 1080 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_18 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_18 : buildCMid 64 64 29 267 (nmin (203 + 1) 64) 0 = cML_w21GeometryArithmetic7045_18 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_18 : buildRInf 47 1080 200 1 = rIL_w21GeometryArithmetic7045_18 := by decide +kernel
private theorem w21GeometryArithmetic7045_18_0 : pluckerChunk 203 64 64 29 267 47 32 cML_w21GeometryArithmetic7045_18 rIL_w21GeometryArithmetic7045_18 1080 26 305 0 0 = (250481, 12482252) := by decide +kernel
private theorem w21GeometryArithmetic7045_18_1 : pluckerChunk 203 64 64 29 267 47 32 cML_w21GeometryArithmetic7045_18 rIL_w21GeometryArithmetic7045_18 1080 26 279 250481 12482252 = (1695717, 88267344) := by decide +kernel
private theorem w21GeometryArithmetic7045_18_2 : pluckerChunk 203 64 64 29 267 47 32 cML_w21GeometryArithmetic7045_18 rIL_w21GeometryArithmetic7045_18 1080 26 253 1695717 88267344 = (4650270, 261756963) := by decide +kernel
private theorem w21GeometryArithmetic7045_18_3 : pluckerChunk 203 64 64 29 267 47 32 cML_w21GeometryArithmetic7045_18 rIL_w21GeometryArithmetic7045_18 1080 26 227 4650270 261756963 = (7185634, 468780793) := by decide +kernel
private theorem w21GeometryArithmetic7045_18_4 : pluckerChunk 203 64 64 29 267 47 32 cML_w21GeometryArithmetic7045_18 rIL_w21GeometryArithmetic7045_18 1080 26 201 7185634 468780793 = (8990918, 663087711) := by decide +kernel
private theorem w21GeometryArithmetic7045_18_5 : pluckerChunk 203 64 64 29 267 47 32 cML_w21GeometryArithmetic7045_18 rIL_w21GeometryArithmetic7045_18 1080 26 175 8990918 663087711 = (10066122, 806713305) := by decide +kernel
private theorem w21GeometryArithmetic7045_18_6 : pluckerChunk 203 64 64 29 267 47 32 cML_w21GeometryArithmetic7045_18 rIL_w21GeometryArithmetic7045_18 1080 26 149 10066122 806713305 = (10439807, 866239468) := by decide +kernel
private theorem w21GeometryArithmetic7045_18_7 : pluckerChunk 203 64 64 29 267 47 32 cML_w21GeometryArithmetic7045_18 rIL_w21GeometryArithmetic7045_18 1080 26 123 10439807 866239468 = (10454615, 868975021) := by decide +kernel
private theorem w21GeometryArithmetic7045_18_8 : pluckerChunk 203 64 64 29 267 47 32 cML_w21GeometryArithmetic7045_18 rIL_w21GeometryArithmetic7045_18 1080 26 97 10454615 868975021 = (10454615, 868975021) := by decide +kernel
private theorem w21GeometryArithmetic7045_18_9 : pluckerChunk 203 64 64 29 267 47 32 cML_w21GeometryArithmetic7045_18 rIL_w21GeometryArithmetic7045_18 1080 26 71 10454615 868975021 = (10454615, 868975021) := by decide +kernel
private theorem w21GeometryArithmetic7045_18_10 : pluckerChunk 203 64 64 29 267 47 32 cML_w21GeometryArithmetic7045_18 rIL_w21GeometryArithmetic7045_18 1080 26 45 10454615 868975021 = (10454615, 868975021) := by decide +kernel
private theorem w21GeometryArithmetic7045_18_11 : pluckerChunk 203 64 64 29 267 47 32 cML_w21GeometryArithmetic7045_18 rIL_w21GeometryArithmetic7045_18 1080 26 19 10454615 868975021 = (10454615, 868975021) := by decide +kernel
private theorem w21GeometryArithmetic7045_18_12 : pluckerChunk 203 64 64 29 267 47 32 cML_w21GeometryArithmetic7045_18 rIL_w21GeometryArithmetic7045_18 1080 19 0 10454615 868975021 = (10454615, 868975021) := by decide +kernel
theorem w21GeometryArithmetic7045_18 : pluckerUGFast 203 64 64 29 267 47 = (10454615, 868975021) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_18 root_w21GeometryArithmetic7045_18 cm_w21GeometryArithmetic7045_18 rl_w21GeometryArithmetic7045_18
  rw [show 64 + 267 = 26 + 305 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_18_0]
  rw [show 305 = 26 + 279 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_18_1]
  rw [show 279 = 26 + 253 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_18_2]
  rw [show 253 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_18_3]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_18_4]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_18_5]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_18_6]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_18_7]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_18_8]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_18_9]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_18_10]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_18_11]
  exact w21GeometryArithmetic7045_18_12

private def cML_w21GeometryArithmetic7045_19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 674, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_w21GeometryArithmetic7045_19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055]
private theorem cMF_w21GeometryArithmetic7045_19 : cFastB 64 64 29 267 64 64 = 1080 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_19 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_19 : buildCMid 64 64 29 267 (nmin (203 + 1) 64) 0 = cML_w21GeometryArithmetic7045_19 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_19 : buildRInf 9 1080 200 1 = rIL_w21GeometryArithmetic7045_19 := by decide +kernel
private theorem w21GeometryArithmetic7045_19_0 : pluckerChunk 203 64 64 29 267 9 32 cML_w21GeometryArithmetic7045_19 rIL_w21GeometryArithmetic7045_19 1080 26 305 0 0 = (316183, 3740162) := by decide +kernel
private theorem w21GeometryArithmetic7045_19_1 : pluckerChunk 203 64 64 29 267 9 32 cML_w21GeometryArithmetic7045_19 rIL_w21GeometryArithmetic7045_19 1080 26 279 316183 3740162 = (2180331, 30599988) := by decide +kernel
private theorem w21GeometryArithmetic7045_19_2 : pluckerChunk 203 64 64 29 267 9 32 cML_w21GeometryArithmetic7045_19 rIL_w21GeometryArithmetic7045_19 1080 26 253 2180331 30599988 = (6147359, 107658657) := by decide +kernel
private theorem w21GeometryArithmetic7045_19_3 : pluckerChunk 203 64 64 29 267 9 32 cML_w21GeometryArithmetic7045_19 rIL_w21GeometryArithmetic7045_19 1080 26 227 6147359 107658657 = (9902714, 250410107) := by decide +kernel
private theorem w21GeometryArithmetic7045_19_4 : pluckerChunk 203 64 64 29 267 9 32 cML_w21GeometryArithmetic7045_19 rIL_w21GeometryArithmetic7045_19 1080 26 201 9902714 250410107 = (12944194, 442744977) := by decide +kernel
private theorem w21GeometryArithmetic7045_19_5 : pluckerChunk 203 64 64 29 267 9 32 cML_w21GeometryArithmetic7045_19 rIL_w21GeometryArithmetic7045_19 1080 26 175 12944194 442744977 = (15255594, 648680967) := by decide +kernel
private theorem w21GeometryArithmetic7045_19_6 : pluckerChunk 203 64 64 29 267 9 32 cML_w21GeometryArithmetic7045_19 rIL_w21GeometryArithmetic7045_19 1080 26 149 15255594 648680967 = (16836914, 830253917) := by decide +kernel
private theorem w21GeometryArithmetic7045_19_7 : pluckerChunk 203 64 64 29 267 9 32 cML_w21GeometryArithmetic7045_19 rIL_w21GeometryArithmetic7045_19 1080 26 123 16836914 830253917 = (17690540, 949860929) := by decide +kernel
private theorem w21GeometryArithmetic7045_19_8 : pluckerChunk 203 64 64 29 267 9 32 cML_w21GeometryArithmetic7045_19 rIL_w21GeometryArithmetic7045_19 1080 26 97 17690540 949860929 = (17933354, 989820898) := by decide +kernel
private theorem w21GeometryArithmetic7045_19_9 : pluckerChunk 203 64 64 29 267 9 32 cML_w21GeometryArithmetic7045_19 rIL_w21GeometryArithmetic7045_19 1080 26 71 17933354 989820898 = (17940209, 991112643) := by decide +kernel
private theorem w21GeometryArithmetic7045_19_10 : pluckerChunk 203 64 64 29 267 9 32 cML_w21GeometryArithmetic7045_19 rIL_w21GeometryArithmetic7045_19 1080 26 45 17940209 991112643 = (17940209, 991112643) := by decide +kernel
private theorem w21GeometryArithmetic7045_19_11 : pluckerChunk 203 64 64 29 267 9 32 cML_w21GeometryArithmetic7045_19 rIL_w21GeometryArithmetic7045_19 1080 26 19 17940209 991112643 = (17940209, 991112643) := by decide +kernel
private theorem w21GeometryArithmetic7045_19_12 : pluckerChunk 203 64 64 29 267 9 32 cML_w21GeometryArithmetic7045_19 rIL_w21GeometryArithmetic7045_19 1080 19 0 17940209 991112643 = (17940209, 991112643) := by decide +kernel
theorem w21GeometryArithmetic7045_19 : pluckerUGFast 203 64 64 29 267 9 = (17940209, 991112643) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_19 root_w21GeometryArithmetic7045_19 cm_w21GeometryArithmetic7045_19 rl_w21GeometryArithmetic7045_19
  rw [show 64 + 267 = 26 + 305 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_19_0]
  rw [show 305 = 26 + 279 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_19_1]
  rw [show 279 = 26 + 253 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_19_2]
  rw [show 253 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_19_3]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_19_4]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_19_5]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_19_6]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_19_7]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_19_8]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_19_9]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_19_10]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_19_11]
  exact w21GeometryArithmetic7045_19_12

private theorem w21GeometryArithmetic7045_20_0 : triRankChunk 136 58 58 27 70 116 0 = 489974 := by decide +kernel
private theorem w21GeometryArithmetic7045_20_1 : triRankChunk 136 58 58 27 70 46 489974 = 3972670 := by decide +kernel
private theorem w21GeometryArithmetic7045_20_2 : triRankChunk 136 58 58 27 46 0 3972670 = 5579821 := by decide +kernel
theorem w21GeometryArithmetic7045_20 : triRankFastB 136 185 58 58 27 = 5579821 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 70 + 116 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_20_0]
  rw [show 116 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_20_1]
  exact w21GeometryArithmetic7045_20_2

private def cML_w21GeometryArithmetic7045_21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_w21GeometryArithmetic7045_21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_w21GeometryArithmetic7045_21 : cFastB 58 58 27 243 58 58 = 896 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_21 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_21 : buildCMid 58 58 27 243 (nmin (185 + 1) 58) 0 = cML_w21GeometryArithmetic7045_21 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_21 : buildRInf 36 896 200 1 = rIL_w21GeometryArithmetic7045_21 := by decide +kernel
private theorem w21GeometryArithmetic7045_21_0 : pluckerChunk 185 58 58 27 243 36 29 cML_w21GeometryArithmetic7045_21 rIL_w21GeometryArithmetic7045_21 896 26 275 0 0 = (238378, 9257198) := by decide +kernel
private theorem w21GeometryArithmetic7045_21_1 : pluckerChunk 185 58 58 27 243 36 29 cML_w21GeometryArithmetic7045_21 rIL_w21GeometryArithmetic7045_21 896 26 249 238378 9257198 = (1606446, 65957055) := by decide +kernel
private theorem w21GeometryArithmetic7045_21_2 : pluckerChunk 185 58 58 27 243 36 29 cML_w21GeometryArithmetic7045_21 rIL_w21GeometryArithmetic7045_21 896 26 223 1606446 65957055 = (4026310, 188735810) := by decide +kernel
private theorem w21GeometryArithmetic7045_21_3 : pluckerChunk 185 58 58 27 243 36 29 cML_w21GeometryArithmetic7045_21 rIL_w21GeometryArithmetic7045_21 896 26 197 4026310 188735810 = (5914222, 331805672) := by decide +kernel
private theorem w21GeometryArithmetic7045_21_4 : pluckerChunk 185 58 58 27 243 36 29 cML_w21GeometryArithmetic7045_21 rIL_w21GeometryArithmetic7045_21 896 26 171 5914222 331805672 = (7196438, 462204590) := by decide +kernel
private theorem w21GeometryArithmetic7045_21_5 : pluckerChunk 185 58 58 27 243 36 29 cML_w21GeometryArithmetic7045_21 rIL_w21GeometryArithmetic7045_21 896 26 145 7196438 462204590 = (7873108, 548453154) := by decide +kernel
private theorem w21GeometryArithmetic7045_21_6 : pluckerChunk 185 58 58 27 243 36 29 cML_w21GeometryArithmetic7045_21 rIL_w21GeometryArithmetic7045_21 896 26 119 7873108 548453154 = (8017902, 570477569) := by decide +kernel
private theorem w21GeometryArithmetic7045_21_7 : pluckerChunk 185 58 58 27 243 36 29 cML_w21GeometryArithmetic7045_21 rIL_w21GeometryArithmetic7045_21 896 26 93 8017902 570477569 = (8017931, 570482853) := by decide +kernel
private theorem w21GeometryArithmetic7045_21_8 : pluckerChunk 185 58 58 27 243 36 29 cML_w21GeometryArithmetic7045_21 rIL_w21GeometryArithmetic7045_21 896 26 67 8017931 570482853 = (8017931, 570482853) := by decide +kernel
private theorem w21GeometryArithmetic7045_21_9 : pluckerChunk 185 58 58 27 243 36 29 cML_w21GeometryArithmetic7045_21 rIL_w21GeometryArithmetic7045_21 896 26 41 8017931 570482853 = (8017931, 570482853) := by decide +kernel
private theorem w21GeometryArithmetic7045_21_10 : pluckerChunk 185 58 58 27 243 36 29 cML_w21GeometryArithmetic7045_21 rIL_w21GeometryArithmetic7045_21 896 26 15 8017931 570482853 = (8017931, 570482853) := by decide +kernel
private theorem w21GeometryArithmetic7045_21_11 : pluckerChunk 185 58 58 27 243 36 29 cML_w21GeometryArithmetic7045_21 rIL_w21GeometryArithmetic7045_21 896 15 0 8017931 570482853 = (8017931, 570482853) := by decide +kernel
theorem w21GeometryArithmetic7045_21 : pluckerUGFast 185 58 58 27 243 36 = (8017931, 570482853) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_21 root_w21GeometryArithmetic7045_21 cm_w21GeometryArithmetic7045_21 rl_w21GeometryArithmetic7045_21
  rw [show 58 + 243 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_21_0]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_21_1]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_21_2]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_21_3]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_21_4]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_21_5]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_21_6]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_21_7]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_21_8]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_21_9]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_21_10]
  exact w21GeometryArithmetic7045_21_11

private def cML_w21GeometryArithmetic7045_22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_w21GeometryArithmetic7045_22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888]
private theorem cMF_w21GeometryArithmetic7045_22 : cFastB 58 58 27 243 58 58 = 896 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_22 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_22 : buildCMid 58 58 27 243 (nmin (185 + 1) 58) 0 = cML_w21GeometryArithmetic7045_22 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_22 : buildRInf 12 896 200 1 = rIL_w21GeometryArithmetic7045_22 := by decide +kernel
private theorem w21GeometryArithmetic7045_22_0 : pluckerChunk 185 58 58 27 243 12 29 cML_w21GeometryArithmetic7045_22 rIL_w21GeometryArithmetic7045_22 896 26 275 0 0 = (279874, 4150838) := by decide +kernel
private theorem w21GeometryArithmetic7045_22_1 : pluckerChunk 185 58 58 27 243 12 29 cML_w21GeometryArithmetic7045_22 rIL_w21GeometryArithmetic7045_22 896 26 249 279874 4150838 = (1912518, 32596287) := by decide +kernel
private theorem w21GeometryArithmetic7045_22_2 : pluckerChunk 185 58 58 27 243 12 29 cML_w21GeometryArithmetic7045_22 rIL_w21GeometryArithmetic7045_22 896 26 223 1912518 32596287 = (4910262, 108538652) := by decide +kernel
private theorem w21GeometryArithmetic7045_22_3 : pluckerChunk 185 58 58 27 243 12 29 cML_w21GeometryArithmetic7045_22 rIL_w21GeometryArithmetic7045_22 896 26 197 4910262 108538652 = (7428056, 230871926) := by decide +kernel
private theorem w21GeometryArithmetic7045_22_4 : pluckerChunk 185 58 58 27 243 12 29 cML_w21GeometryArithmetic7045_22 rIL_w21GeometryArithmetic7045_22 896 26 171 7428056 230871926 = (9340538, 373271768) := by decide +kernel
private theorem w21GeometryArithmetic7045_22_5 : pluckerChunk 185 58 58 27 243 12 29 cML_w21GeometryArithmetic7045_22 rIL_w21GeometryArithmetic7045_22 896 26 145 9340538 373271768 = (10647324, 504278306) := by decide +kernel
private theorem w21GeometryArithmetic7045_22_6 : pluckerChunk 185 58 58 27 243 12 29 cML_w21GeometryArithmetic7045_22 rIL_w21GeometryArithmetic7045_22 896 26 119 10647324 504278306 = (11348824, 592449745) := by decide +kernel
private theorem w21GeometryArithmetic7045_22_7 : pluckerChunk 185 58 58 27 243 12 29 cML_w21GeometryArithmetic7045_22 rIL_w21GeometryArithmetic7045_22 896 26 93 11348824 592449745 = (11526971, 619177977) := by decide +kernel
private theorem w21GeometryArithmetic7045_22_8 : pluckerChunk 185 58 58 27 243 12 29 cML_w21GeometryArithmetic7045_22 rIL_w21GeometryArithmetic7045_22 896 26 67 11526971 619177977 = (11529019, 619535533) := by decide +kernel
private theorem w21GeometryArithmetic7045_22_9 : pluckerChunk 185 58 58 27 243 12 29 cML_w21GeometryArithmetic7045_22 rIL_w21GeometryArithmetic7045_22 896 26 41 11529019 619535533 = (11529019, 619535533) := by decide +kernel
private theorem w21GeometryArithmetic7045_22_10 : pluckerChunk 185 58 58 27 243 12 29 cML_w21GeometryArithmetic7045_22 rIL_w21GeometryArithmetic7045_22 896 26 15 11529019 619535533 = (11529019, 619535533) := by decide +kernel
private theorem w21GeometryArithmetic7045_22_11 : pluckerChunk 185 58 58 27 243 12 29 cML_w21GeometryArithmetic7045_22 rIL_w21GeometryArithmetic7045_22 896 15 0 11529019 619535533 = (11529019, 619535533) := by decide +kernel
theorem w21GeometryArithmetic7045_22 : pluckerUGFast 185 58 58 27 243 12 = (11529019, 619535533) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_22 root_w21GeometryArithmetic7045_22 cm_w21GeometryArithmetic7045_22 rl_w21GeometryArithmetic7045_22
  rw [show 58 + 243 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_22_0]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_22_1]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_22_2]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_22_3]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_22_4]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_22_5]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_22_6]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_22_7]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_22_8]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_22_9]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_22_10]
  exact w21GeometryArithmetic7045_22_11

private theorem w21GeometryArithmetic7045_23_0 : triRankChunk 140 59 59 27 70 122 0 = 470758 := by decide +kernel
private theorem w21GeometryArithmetic7045_23_1 : triRankChunk 140 59 59 27 70 52 470758 = 3968573 := by decide +kernel
private theorem w21GeometryArithmetic7045_23_2 : triRankChunk 140 59 59 27 52 0 3968573 = 6121675 := by decide +kernel
theorem w21GeometryArithmetic7045_23 : triRankFastB 140 191 59 59 27 = 6121675 := by
  apply triRankFastB_of_chunk
  rw [show 191 + 1 = 70 + 122 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_23_0]
  rw [show 122 = 70 + 52 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_23_1]
  exact w21GeometryArithmetic7045_23_2

end Koala7000.MiddleBanks

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w21GeometryArithmetic7045_24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_w21GeometryArithmetic7045_24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767, 814, 861, 909]
private theorem cMF_w21GeometryArithmetic7045_24 : cFastB 59 59 27 250 59 59 = 924 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_24 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_24 : buildCMid 59 59 27 250 (nmin (191 + 1) 59) 0 = cML_w21GeometryArithmetic7045_24 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_24 : buildRInf 30 924 200 1 = rIL_w21GeometryArithmetic7045_24 := by decide +kernel
private theorem w21GeometryArithmetic7045_24_0 : pluckerChunk 191 59 59 27 250 30 30 cML_w21GeometryArithmetic7045_24 rIL_w21GeometryArithmetic7045_24 924 26 283 0 0 = (259126, 8507750) := by decide +kernel
private theorem w21GeometryArithmetic7045_24_1 : pluckerChunk 191 59 59 27 250 30 30 cML_w21GeometryArithmetic7045_24 rIL_w21GeometryArithmetic7045_24 924 26 257 259126 8507750 = (1759482, 61669995) := by decide +kernel
private theorem w21GeometryArithmetic7045_24_2 : pluckerChunk 191 59 59 27 250 30 30 cML_w21GeometryArithmetic7045_24 rIL_w21GeometryArithmetic7045_24 924 26 231 1759482 61669995 = (4520134, 183596515) := by decide +kernel
private theorem w21GeometryArithmetic7045_24_3 : pluckerChunk 191 59 59 27 250 30 30 cML_w21GeometryArithmetic7045_24 rIL_w21GeometryArithmetic7045_24 924 26 205 4520134 183596515 = (6764324, 338327273) := by decide +kernel
private theorem w21GeometryArithmetic7045_24_4 : pluckerChunk 191 59 59 27 250 30 30 cML_w21GeometryArithmetic7045_24 rIL_w21GeometryArithmetic7045_24 924 26 179 6764324 338327273 = (8383890, 492014287) := by decide +kernel
private theorem w21GeometryArithmetic7045_24_5 : pluckerChunk 191 59 59 27 250 30 30 cML_w21GeometryArithmetic7045_24 rIL_w21GeometryArithmetic7045_24 924 26 153 8383890 492014287 = (9378832, 612177109) := by decide +kernel
private theorem w21GeometryArithmetic7045_24_6 : pluckerChunk 191 59 59 27 250 30 30 cML_w21GeometryArithmetic7045_24 rIL_w21GeometryArithmetic7045_24 924 26 127 9378832 612177109 = (9761305, 668127274) := by decide +kernel
private theorem w21GeometryArithmetic7045_24_7 : pluckerChunk 191 59 59 27 250 30 30 cML_w21GeometryArithmetic7045_24 rIL_w21GeometryArithmetic7045_24 924 26 101 9761305 668127274 = (9783606, 671935863) := by decide +kernel
private theorem w21GeometryArithmetic7045_24_8 : pluckerChunk 191 59 59 27 250 30 30 cML_w21GeometryArithmetic7045_24 rIL_w21GeometryArithmetic7045_24 924 26 75 9783606 671935863 = (9783606, 671935863) := by decide +kernel
private theorem w21GeometryArithmetic7045_24_9 : pluckerChunk 191 59 59 27 250 30 30 cML_w21GeometryArithmetic7045_24 rIL_w21GeometryArithmetic7045_24 924 26 49 9783606 671935863 = (9783606, 671935863) := by decide +kernel
private theorem w21GeometryArithmetic7045_24_10 : pluckerChunk 191 59 59 27 250 30 30 cML_w21GeometryArithmetic7045_24 rIL_w21GeometryArithmetic7045_24 924 26 23 9783606 671935863 = (9783606, 671935863) := by decide +kernel
private theorem w21GeometryArithmetic7045_24_11 : pluckerChunk 191 59 59 27 250 30 30 cML_w21GeometryArithmetic7045_24 rIL_w21GeometryArithmetic7045_24 924 23 0 9783606 671935863 = (9783606, 671935863) := by decide +kernel
theorem w21GeometryArithmetic7045_24 : pluckerUGFast 191 59 59 27 250 30 = (9783606, 671935863) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_24 root_w21GeometryArithmetic7045_24 cm_w21GeometryArithmetic7045_24 rl_w21GeometryArithmetic7045_24
  rw [show 59 + 250 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_24_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_24_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_24_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_24_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_24_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_24_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_24_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_24_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_24_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_24_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_24_10]
  exact w21GeometryArithmetic7045_24_11

private def cML_w21GeometryArithmetic7045_25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_w21GeometryArithmetic7045_25 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731, 766, 801, 837, 873, 910]
private theorem cMF_w21GeometryArithmetic7045_25 : cFastB 59 59 27 250 59 59 = 924 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_25 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_25 : buildCMid 59 59 27 250 (nmin (191 + 1) 59) 0 = cML_w21GeometryArithmetic7045_25 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_25 : buildRInf 17 924 200 1 = rIL_w21GeometryArithmetic7045_25 := by decide +kernel
private theorem w21GeometryArithmetic7045_25_0 : pluckerChunk 191 59 59 27 250 17 30 cML_w21GeometryArithmetic7045_25 rIL_w21GeometryArithmetic7045_25 924 26 283 0 0 = (281603, 5584466) := by decide +kernel
private theorem w21GeometryArithmetic7045_25_1 : pluckerChunk 191 59 59 27 250 17 30 cML_w21GeometryArithmetic7045_25 rIL_w21GeometryArithmetic7045_25 924 26 257 281603 5584466 = (1925271, 42439056) := by decide +kernel
private theorem w21GeometryArithmetic7045_25_2 : pluckerChunk 191 59 59 27 250 17 30 cML_w21GeometryArithmetic7045_25 rIL_w21GeometryArithmetic7045_25 924 26 231 1925271 42439056 = (5004011, 136310920) := by decide +kernel
private theorem w21GeometryArithmetic7045_25_3 : pluckerChunk 191 59 59 27 250 17 30 cML_w21GeometryArithmetic7045_25 rIL_w21GeometryArithmetic7045_25 924 26 205 5004011 136310920 = (7592332, 277480223) := by decide +kernel
private theorem w21GeometryArithmetic7045_25_4 : pluckerChunk 191 59 59 27 250 17 30 cML_w21GeometryArithmetic7045_25 rIL_w21GeometryArithmetic7045_25 924 26 179 7592332 277480223 = (9556034, 435500397) := by decide +kernel
private theorem w21GeometryArithmetic7045_25_5 : pluckerChunk 191 59 59 27 250 17 30 cML_w21GeometryArithmetic7045_25 rIL_w21GeometryArithmetic7045_25 924 26 153 9556034 435500397 = (10895112, 577891451) := by decide +kernel
private theorem w21GeometryArithmetic7045_25_6 : pluckerChunk 191 59 59 27 250 17 30 cML_w21GeometryArithmetic7045_25 rIL_w21GeometryArithmetic7045_25 924 26 127 10895112 577891451 = (11609822, 672205945) := by decide +kernel
private theorem w21GeometryArithmetic7045_25_7 : pluckerChunk 191 59 59 27 250 17 30 cML_w21GeometryArithmetic7045_25 rIL_w21GeometryArithmetic7045_25 924 26 101 11609822 672205945 = (11779857, 698834301) := by decide +kernel
private theorem w21GeometryArithmetic7045_25_8 : pluckerChunk 191 59 59 27 250 17 30 cML_w21GeometryArithmetic7045_25 rIL_w21GeometryArithmetic7045_25 924 26 75 11779857 698834301 = (11780796, 699005777) := by decide +kernel
private theorem w21GeometryArithmetic7045_25_9 : pluckerChunk 191 59 59 27 250 17 30 cML_w21GeometryArithmetic7045_25 rIL_w21GeometryArithmetic7045_25 924 26 49 11780796 699005777 = (11780796, 699005777) := by decide +kernel
private theorem w21GeometryArithmetic7045_25_10 : pluckerChunk 191 59 59 27 250 17 30 cML_w21GeometryArithmetic7045_25 rIL_w21GeometryArithmetic7045_25 924 26 23 11780796 699005777 = (11780796, 699005777) := by decide +kernel
private theorem w21GeometryArithmetic7045_25_11 : pluckerChunk 191 59 59 27 250 17 30 cML_w21GeometryArithmetic7045_25 rIL_w21GeometryArithmetic7045_25 924 23 0 11780796 699005777 = (11780796, 699005777) := by decide +kernel
theorem w21GeometryArithmetic7045_25 : pluckerUGFast 191 59 59 27 250 17 = (11780796, 699005777) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_25 root_w21GeometryArithmetic7045_25 cm_w21GeometryArithmetic7045_25 rl_w21GeometryArithmetic7045_25
  rw [show 59 + 250 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_25_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_25_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_25_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_25_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_25_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_25_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_25_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_25_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_25_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_25_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_25_10]
  exact w21GeometryArithmetic7045_25_11

private theorem w21GeometryArithmetic7045_26_0 : triRankChunk 128 54 54 25 70 106 0 = 434258 := by decide +kernel
private theorem w21GeometryArithmetic7045_26_1 : triRankChunk 128 54 54 25 70 36 434258 = 3491084 := by decide +kernel
private theorem w21GeometryArithmetic7045_26_2 : triRankChunk 128 54 54 25 36 0 3491084 = 4323214 := by decide +kernel
theorem w21GeometryArithmetic7045_26 : triRankFastB 128 175 54 54 25 = 4323214 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 70 + 106 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_26_0]
  rw [show 106 = 70 + 36 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_26_1]
  exact w21GeometryArithmetic7045_26_2

private def cML_w21GeometryArithmetic7045_27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_w21GeometryArithmetic7045_27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587, 628, 669, 711, 753]
private theorem cMF_w21GeometryArithmetic7045_27 : cFastB 54 54 25 229 54 54 = 780 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_27 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_27 : buildCMid 54 54 25 229 (nmin (175 + 1) 54) 0 = cML_w21GeometryArithmetic7045_27 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_27 : buildRInf 26 780 200 1 = rIL_w21GeometryArithmetic7045_27 := by decide +kernel
private theorem w21GeometryArithmetic7045_27_0 : pluckerChunk 175 54 54 25 229 26 27 cML_w21GeometryArithmetic7045_27 rIL_w21GeometryArithmetic7045_27 780 26 257 0 0 = (238378, 6873418) := by decide +kernel
private theorem w21GeometryArithmetic7045_27_1 : pluckerChunk 175 54 54 25 229 26 27 cML_w21GeometryArithmetic7045_27 rIL_w21GeometryArithmetic7045_27 780 26 231 238378 6873418 = (1606446, 49892595) := by decide +kernel
private theorem w21GeometryArithmetic7045_27_2 : pluckerChunk 175 54 54 25 229 26 27 cML_w21GeometryArithmetic7045_27 rIL_w21GeometryArithmetic7045_27 780 26 205 1606446 49892595 = (3737386, 142356369) := by decide +kernel
private theorem w21GeometryArithmetic7045_27_3 : pluckerChunk 175 54 54 25 229 26 27 cML_w21GeometryArithmetic7045_27 rIL_w21GeometryArithmetic7045_27 780 26 179 3737386 142356369 = (5350452, 253993167) := by decide +kernel
private theorem w21GeometryArithmetic7045_27_4 : pluckerChunk 175 54 54 25 229 26 27 cML_w21GeometryArithmetic7045_27 rIL_w21GeometryArithmetic7045_27 780 26 153 5350452 253993167 = (6436238, 357235397) := by decide +kernel
private theorem w21GeometryArithmetic7045_27_5 : pluckerChunk 175 54 54 25 229 26 27 cML_w21GeometryArithmetic7045_27 rIL_w21GeometryArithmetic7045_27 780 26 127 6436238 357235397 = (6994894, 424680664) := by decide +kernel
private theorem w21GeometryArithmetic7045_27_6 : pluckerChunk 175 54 54 25 229 26 27 cML_w21GeometryArithmetic7045_27 rIL_w21GeometryArithmetic7045_27 780 26 101 6994894 424680664 = (7100020, 439903041) := by decide +kernel
private theorem w21GeometryArithmetic7045_27_7 : pluckerChunk 175 54 54 25 229 26 27 cML_w21GeometryArithmetic7045_27 rIL_w21GeometryArithmetic7045_27 780 26 75 7100020 439903041 = (7100020, 439903041) := by decide +kernel
private theorem w21GeometryArithmetic7045_27_8 : pluckerChunk 175 54 54 25 229 26 27 cML_w21GeometryArithmetic7045_27 rIL_w21GeometryArithmetic7045_27 780 26 49 7100020 439903041 = (7100020, 439903041) := by decide +kernel
private theorem w21GeometryArithmetic7045_27_9 : pluckerChunk 175 54 54 25 229 26 27 cML_w21GeometryArithmetic7045_27 rIL_w21GeometryArithmetic7045_27 780 26 23 7100020 439903041 = (7100020, 439903041) := by decide +kernel
private theorem w21GeometryArithmetic7045_27_10 : pluckerChunk 175 54 54 25 229 26 27 cML_w21GeometryArithmetic7045_27 rIL_w21GeometryArithmetic7045_27 780 23 0 7100020 439903041 = (7100020, 439903041) := by decide +kernel
theorem w21GeometryArithmetic7045_27 : pluckerUGFast 175 54 54 25 229 26 = (7100020, 439903041) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_27 root_w21GeometryArithmetic7045_27 cm_w21GeometryArithmetic7045_27 rl_w21GeometryArithmetic7045_27
  rw [show 54 + 229 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_27_0]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_27_1]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_27_2]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_27_3]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_27_4]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_27_5]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_27_6]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_27_7]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_27_8]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_27_9]
  exact w21GeometryArithmetic7045_27_10

private def cML_w21GeometryArithmetic7045_28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_w21GeometryArithmetic7045_28 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747]
private theorem cMF_w21GeometryArithmetic7045_28 : cFastB 54 54 25 229 54 54 = 780 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_28 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_28 : buildCMid 54 54 25 229 (nmin (175 + 1) 54) 0 = cML_w21GeometryArithmetic7045_28 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_28 : buildRInf 18 780 200 1 = rIL_w21GeometryArithmetic7045_28 := by decide +kernel
private theorem w21GeometryArithmetic7045_28_0 : pluckerChunk 175 54 54 25 229 18 27 cML_w21GeometryArithmetic7045_28 rIL_w21GeometryArithmetic7045_28 780 26 257 0 0 = (252210, 5254290) := by decide +kernel
private theorem w21GeometryArithmetic7045_28_1 : pluckerChunk 175 54 54 25 229 18 27 cML_w21GeometryArithmetic7045_28 rIL_w21GeometryArithmetic7045_28 780 26 231 252210 5254290 = (1708470, 39384483) := by decide +kernel
private theorem w21GeometryArithmetic7045_28_2 : pluckerChunk 175 54 54 25 229 18 27 cML_w21GeometryArithmetic7045_28 rIL_w21GeometryArithmetic7045_28 780 26 205 1708470 39384483 = (4011175, 119732806) := by decide +kernel
private theorem w21GeometryArithmetic7045_28_3 : pluckerChunk 175 54 54 25 229 18 27 cML_w21GeometryArithmetic7045_28 rIL_w21GeometryArithmetic7045_28 780 26 179 4011175 119732806 = (5800027, 227966282) := by decide +kernel
private theorem w21GeometryArithmetic7045_28_4 : pluckerChunk 175 54 54 25 229 18 27 cML_w21GeometryArithmetic7045_28 rIL_w21GeometryArithmetic7045_28 780 26 153 5800027 227966282 = (7061599, 336946062) := by decide +kernel
private theorem w21GeometryArithmetic7045_28_5 : pluckerChunk 175 54 54 25 229 18 27 cML_w21GeometryArithmetic7045_28 rIL_w21GeometryArithmetic7045_28 780 26 127 7061599 336946062 = (7795891, 419253565) := by decide +kernel
private theorem w21GeometryArithmetic7045_28_6 : pluckerChunk 175 54 54 25 229 18 27 cML_w21GeometryArithmetic7045_28 rIL_w21GeometryArithmetic7045_28 780 26 101 7795891 419253565 = (8027247, 450925516) := by decide +kernel
private theorem w21GeometryArithmetic7045_28_7 : pluckerChunk 175 54 54 25 229 18 27 cML_w21GeometryArithmetic7045_28 rIL_w21GeometryArithmetic7045_28 780 26 75 8027247 450925516 = (8032852, 451828961) := by decide +kernel
private theorem w21GeometryArithmetic7045_28_8 : pluckerChunk 175 54 54 25 229 18 27 cML_w21GeometryArithmetic7045_28 rIL_w21GeometryArithmetic7045_28 780 26 49 8032852 451828961 = (8032852, 451828961) := by decide +kernel
private theorem w21GeometryArithmetic7045_28_9 : pluckerChunk 175 54 54 25 229 18 27 cML_w21GeometryArithmetic7045_28 rIL_w21GeometryArithmetic7045_28 780 26 23 8032852 451828961 = (8032852, 451828961) := by decide +kernel
private theorem w21GeometryArithmetic7045_28_10 : pluckerChunk 175 54 54 25 229 18 27 cML_w21GeometryArithmetic7045_28 rIL_w21GeometryArithmetic7045_28 780 23 0 8032852 451828961 = (8032852, 451828961) := by decide +kernel
theorem w21GeometryArithmetic7045_28 : pluckerUGFast 175 54 54 25 229 18 = (8032852, 451828961) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_28 root_w21GeometryArithmetic7045_28 cm_w21GeometryArithmetic7045_28 rl_w21GeometryArithmetic7045_28
  rw [show 54 + 229 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_28_0]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_28_1]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_28_2]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_28_3]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_28_4]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_28_5]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_28_6]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_28_7]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_28_8]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_28_9]
  exact w21GeometryArithmetic7045_28_10

private theorem w21GeometryArithmetic7045_29_0 : triRankChunk 138 58 58 23 70 119 0 = 452072 := by decide +kernel
private theorem w21GeometryArithmetic7045_29_1 : triRankChunk 138 58 58 23 70 49 452072 = 3770340 := by decide +kernel
private theorem w21GeometryArithmetic7045_29_2 : triRankChunk 138 58 58 23 49 0 3770340 = 5571375 := by decide +kernel
theorem w21GeometryArithmetic7045_29 : triRankFastB 138 188 58 58 23 = 5571375 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 70 + 119 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_29_0]
  rw [show 119 = 70 + 49 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_29_1]
  exact w21GeometryArithmetic7045_29_2

end Koala7000.MiddleBanks

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w21GeometryArithmetic7045_30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_w21GeometryArithmetic7045_30 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853]
private theorem cMF_w21GeometryArithmetic7045_30 : cFastB 58 58 23 246 58 58 = 864 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_30 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_30 : buildCMid 58 58 23 246 (nmin (188 + 1) 58) 0 = cML_w21GeometryArithmetic7045_30 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_30 : buildRInf 23 864 200 1 = rIL_w21GeometryArithmetic7045_30 := by decide +kernel
private theorem w21GeometryArithmetic7045_30_0 : pluckerChunk 188 58 58 23 246 23 29 cML_w21GeometryArithmetic7045_30 rIL_w21GeometryArithmetic7045_30 864 26 278 0 0 = (266042, 6872396) := by decide +kernel
private theorem w21GeometryArithmetic7045_30_1 : pluckerChunk 188 58 58 23 246 23 29 cML_w21GeometryArithmetic7045_30 rIL_w21GeometryArithmetic7045_30 864 26 252 266042 6872396 = (1808568, 50748811) := by decide +kernel
private theorem w21GeometryArithmetic7045_30_2 : pluckerChunk 188 58 58 23 246 23 29 cML_w21GeometryArithmetic7045_30 rIL_w21GeometryArithmetic7045_30 864 26 226 1808568 50748811 = (4495478, 152801762) := by decide +kernel
private theorem w21GeometryArithmetic7045_30_3 : pluckerChunk 188 58 58 23 246 23 29 cML_w21GeometryArithmetic7045_30 rIL_w21GeometryArithmetic7045_30 864 26 200 4495478 152801762 = (6671860, 289878650) := by decide +kernel
private theorem w21GeometryArithmetic7045_30_4 : pluckerChunk 188 58 58 23 246 23 29 cML_w21GeometryArithmetic7045_30 rIL_w21GeometryArithmetic7045_30 864 26 174 6671860 289878650 = (8264178, 431491498) := by decide +kernel
private theorem w21GeometryArithmetic7045_30_5 : pluckerChunk 188 58 58 23 246 23 29 cML_w21GeometryArithmetic7045_30 rIL_w21GeometryArithmetic7045_30 864 26 148 8264178 431491498 = (9272432, 547268978) := by decide +kernel
private theorem w21GeometryArithmetic7045_30_6 : pluckerChunk 188 58 58 23 246 23 29 cML_w21GeometryArithmetic7045_30 rIL_w21GeometryArithmetic7045_30 864 26 122 9272432 547268978 = (9701842, 607572537) := by decide +kernel
private theorem w21GeometryArithmetic7045_30_7 : pluckerChunk 188 58 58 23 246 23 29 cML_w21GeometryArithmetic7045_30 rIL_w21GeometryArithmetic7045_30 864 26 96 9701842 607572537 = (9741222, 614056237) := by decide +kernel
private theorem w21GeometryArithmetic7045_30_8 : pluckerChunk 188 58 58 23 246 23 29 cML_w21GeometryArithmetic7045_30 rIL_w21GeometryArithmetic7045_30 864 26 70 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem w21GeometryArithmetic7045_30_9 : pluckerChunk 188 58 58 23 246 23 29 cML_w21GeometryArithmetic7045_30 rIL_w21GeometryArithmetic7045_30 864 26 44 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem w21GeometryArithmetic7045_30_10 : pluckerChunk 188 58 58 23 246 23 29 cML_w21GeometryArithmetic7045_30 rIL_w21GeometryArithmetic7045_30 864 26 18 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem w21GeometryArithmetic7045_30_11 : pluckerChunk 188 58 58 23 246 23 29 cML_w21GeometryArithmetic7045_30 rIL_w21GeometryArithmetic7045_30 864 18 0 9741222 614056237 = (9741222, 614056237) := by decide +kernel
theorem w21GeometryArithmetic7045_30 : pluckerUGFast 188 58 58 23 246 23 = (9741222, 614056237) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_30 root_w21GeometryArithmetic7045_30 cm_w21GeometryArithmetic7045_30 rl_w21GeometryArithmetic7045_30
  rw [show 58 + 246 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_30_0]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_30_1]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_30_2]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_30_3]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_30_4]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_30_5]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_30_6]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_30_7]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_30_8]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_30_9]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_30_10]
  exact w21GeometryArithmetic7045_30_11

private theorem w21GeometryArithmetic7045_31_0 : triRankChunk 117 48 48 19 70 91 0 = 362794 := by decide +kernel
private theorem w21GeometryArithmetic7045_31_1 : triRankChunk 117 48 48 19 70 21 362794 = 2630884 := by decide +kernel
private theorem w21GeometryArithmetic7045_31_2 : triRankChunk 117 48 48 19 21 0 2630884 = 2811429 := by decide +kernel
theorem w21GeometryArithmetic7045_31 : triRankFastB 117 160 48 48 19 = 2811429 := by
  apply triRankFastB_of_chunk
  rw [show 160 + 1 = 70 + 91 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_31_0]
  rw [show 91 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_31_1]
  exact w21GeometryArithmetic7045_31_2

private def cML_w21GeometryArithmetic7045_32 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 429, 447, 464, 480, 495, 509, 522, 534, 545, 555, 564, 572, 579, 585, 590, 594, 597, 599]
private def rIL_w21GeometryArithmetic7045_32 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595]
private theorem cMF_w21GeometryArithmetic7045_32 : cFastB 48 48 19 208 48 48 = 600 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_32 : Nat.sqrt 600 = 24 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_32 : buildCMid 48 48 19 208 (nmin (160 + 1) 48) 0 = cML_w21GeometryArithmetic7045_32 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_32 : buildRInf 20 600 200 1 = rIL_w21GeometryArithmetic7045_32 := by decide +kernel
private theorem w21GeometryArithmetic7045_32_0 : pluckerChunk 160 48 48 19 208 20 24 cML_w21GeometryArithmetic7045_32 rIL_w21GeometryArithmetic7045_32 600 26 230 0 0 = (222817, 5088145) := by decide +kernel
private theorem w21GeometryArithmetic7045_32_1 : pluckerChunk 160 48 48 19 208 20 24 cML_w21GeometryArithmetic7045_32 rIL_w21GeometryArithmetic7045_32 600 26 204 222817 5088145 = (1452699, 36929756) := by decide +kernel
private theorem w21GeometryArithmetic7045_32_2 : pluckerChunk 160 48 48 19 208 20 24 cML_w21GeometryArithmetic7045_32 rIL_w21GeometryArithmetic7045_32 600 26 178 1452699 36929756 = (2919091, 99584049) := by decide +kernel
private theorem w21GeometryArithmetic7045_32_3 : pluckerChunk 160 48 48 19 208 20 24 cML_w21GeometryArithmetic7045_32 rIL_w21GeometryArithmetic7045_32 600 26 152 2919091 99584049 = (3979891, 172377679) := by decide +kernel
private theorem w21GeometryArithmetic7045_32_4 : pluckerChunk 160 48 48 19 208 20 24 cML_w21GeometryArithmetic7045_32 rIL_w21GeometryArithmetic7045_32 600 26 126 3979891 172377679 = (4635091, 234220109) := by decide +kernel
private theorem w21GeometryArithmetic7045_32_5 : pluckerChunk 160 48 48 19 208 20 24 cML_w21GeometryArithmetic7045_32 rIL_w21GeometryArithmetic7045_32 600 26 100 4635091 234220109 = (4888787, 264523566) := by decide +kernel
private theorem w21GeometryArithmetic7045_32_6 : pluckerChunk 160 48 48 19 208 20 24 cML_w21GeometryArithmetic7045_32 rIL_w21GeometryArithmetic7045_32 600 26 74 4888787 264523566 = (4901386, 266323169) := by decide +kernel
private theorem w21GeometryArithmetic7045_32_7 : pluckerChunk 160 48 48 19 208 20 24 cML_w21GeometryArithmetic7045_32 rIL_w21GeometryArithmetic7045_32 600 26 48 4901386 266323169 = (4901386, 266323169) := by decide +kernel
private theorem w21GeometryArithmetic7045_32_8 : pluckerChunk 160 48 48 19 208 20 24 cML_w21GeometryArithmetic7045_32 rIL_w21GeometryArithmetic7045_32 600 26 22 4901386 266323169 = (4901386, 266323169) := by decide +kernel
private theorem w21GeometryArithmetic7045_32_9 : pluckerChunk 160 48 48 19 208 20 24 cML_w21GeometryArithmetic7045_32 rIL_w21GeometryArithmetic7045_32 600 22 0 4901386 266323169 = (4901386, 266323169) := by decide +kernel
theorem w21GeometryArithmetic7045_32 : pluckerUGFast 160 48 48 19 208 20 = (4901386, 266323169) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_32 root_w21GeometryArithmetic7045_32 cm_w21GeometryArithmetic7045_32 rl_w21GeometryArithmetic7045_32
  rw [show 48 + 208 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_32_0]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_32_1]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_32_2]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_32_3]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_32_4]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_32_5]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_32_6]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_32_7]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_32_8]
  exact w21GeometryArithmetic7045_32_9

private def cML_w21GeometryArithmetic7045_33 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 429, 447, 464, 480, 495, 509, 522, 534, 545, 555, 564, 572, 579, 585, 590, 594, 597, 599]
private def rIL_w21GeometryArithmetic7045_33 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586]
private theorem cMF_w21GeometryArithmetic7045_33 : cFastB 48 48 19 208 48 48 = 600 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_33 : Nat.sqrt 600 = 24 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_33 : buildCMid 48 48 19 208 (nmin (160 + 1) 48) 0 = cML_w21GeometryArithmetic7045_33 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_33 : buildRInf 19 600 200 1 = rIL_w21GeometryArithmetic7045_33 := by decide +kernel
private theorem w21GeometryArithmetic7045_33_0 : pluckerChunk 160 48 48 19 208 19 24 cML_w21GeometryArithmetic7045_33 rIL_w21GeometryArithmetic7045_33 600 26 230 0 0 = (224546, 4903044) := by decide +kernel
private theorem w21GeometryArithmetic7045_33_1 : pluckerChunk 160 48 48 19 208 19 24 cML_w21GeometryArithmetic7045_33 rIL_w21GeometryArithmetic7045_33 600 26 204 224546 4903044 = (1465179, 35775353) := by decide +kernel
private theorem w21GeometryArithmetic7045_33_2 : pluckerChunk 160 48 48 19 208 19 24 cML_w21GeometryArithmetic7045_33 rIL_w21GeometryArithmetic7045_33 600 26 178 1465179 35775353 = (2948306, 97550847) := by decide +kernel
private theorem w21GeometryArithmetic7045_33_3 : pluckerChunk 160 48 48 19 208 19 24 cML_w21GeometryArithmetic7045_33 rIL_w21GeometryArithmetic7045_33 600 26 152 2948306 97550847 = (4025876, 170334727) := by decide +kernel
private theorem w21GeometryArithmetic7045_33_4 : pluckerChunk 160 48 48 19 208 19 24 cML_w21GeometryArithmetic7045_33 rIL_w21GeometryArithmetic7045_33 600 26 126 4025876 170334727 = (4697846, 233039447) := by decide +kernel
private theorem w21GeometryArithmetic7045_33_5 : pluckerChunk 160 48 48 19 208 19 24 cML_w21GeometryArithmetic7045_33 rIL_w21GeometryArithmetic7045_33 600 26 100 4697846 233039447 = (4967380, 264959192) := by decide +kernel
private theorem w21GeometryArithmetic7045_33_6 : pluckerChunk 160 48 48 19 208 19 24 cML_w21GeometryArithmetic7045_33 rIL_w21GeometryArithmetic7045_33 600 26 74 4967380 264959192 = (4983521, 267245996) := by decide +kernel
private theorem w21GeometryArithmetic7045_33_7 : pluckerChunk 160 48 48 19 208 19 24 cML_w21GeometryArithmetic7045_33 rIL_w21GeometryArithmetic7045_33 600 26 48 4983521 267245996 = (4983521, 267245996) := by decide +kernel
private theorem w21GeometryArithmetic7045_33_8 : pluckerChunk 160 48 48 19 208 19 24 cML_w21GeometryArithmetic7045_33 rIL_w21GeometryArithmetic7045_33 600 26 22 4983521 267245996 = (4983521, 267245996) := by decide +kernel
private theorem w21GeometryArithmetic7045_33_9 : pluckerChunk 160 48 48 19 208 19 24 cML_w21GeometryArithmetic7045_33 rIL_w21GeometryArithmetic7045_33 600 22 0 4983521 267245996 = (4983521, 267245996) := by decide +kernel
theorem w21GeometryArithmetic7045_33 : pluckerUGFast 160 48 48 19 208 19 = (4983521, 267245996) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_33 root_w21GeometryArithmetic7045_33 cm_w21GeometryArithmetic7045_33 rl_w21GeometryArithmetic7045_33
  rw [show 48 + 208 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_33_0]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_33_1]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_33_2]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_33_3]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_33_4]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_33_5]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_33_6]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_33_7]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_33_8]
  exact w21GeometryArithmetic7045_33_9

private theorem w21GeometryArithmetic7045_34_0 : triRankChunk 107 44 44 18 70 77 0 = 350718 := by decide +kernel
private theorem w21GeometryArithmetic7045_34_1 : triRankChunk 107 44 44 18 70 7 350718 = 2002614 := by decide +kernel
private theorem w21GeometryArithmetic7045_34_2 : triRankChunk 107 44 44 18 7 0 2002614 = 2011224 := by decide +kernel
theorem w21GeometryArithmetic7045_34 : triRankFastB 107 146 44 44 18 = 2011224 := by
  apply triRankFastB_of_chunk
  rw [show 146 + 1 = 70 + 77 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_34_0]
  rw [show 77 = 70 + 7 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_34_1]
  exact w21GeometryArithmetic7045_34_2

private def cML_w21GeometryArithmetic7045_35 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_w21GeometryArithmetic7045_35 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510]
private theorem cMF_w21GeometryArithmetic7045_35 : cFastB 44 44 18 190 44 44 = 513 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_35 : Nat.sqrt 513 = 22 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_35 : buildCMid 44 44 18 190 (nmin (146 + 1) 44) 0 = cML_w21GeometryArithmetic7045_35 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_35 : buildRInf 15 513 200 1 = rIL_w21GeometryArithmetic7045_35 := by decide +kernel
private theorem w21GeometryArithmetic7045_35_0 : pluckerChunk 146 44 44 18 190 15 22 cML_w21GeometryArithmetic7045_35 rIL_w21GeometryArithmetic7045_35 513 26 208 0 0 = (207256, 3696860) := by decide +kernel
private theorem w21GeometryArithmetic7045_35_1 : pluckerChunk 146 44 44 18 190 15 22 cML_w21GeometryArithmetic7045_35 rIL_w21GeometryArithmetic7045_35 513 26 182 207256 3696860 = (1284987, 27034558) := by decide +kernel
private theorem w21GeometryArithmetic7045_35_2 : pluckerChunk 146 44 44 18 190 15 22 cML_w21GeometryArithmetic7045_35 rIL_w21GeometryArithmetic7045_35 513 26 156 1284987 27034558 = (2404353, 72570745) := by decide +kernel
private theorem w21GeometryArithmetic7045_35_3 : pluckerChunk 146 44 44 18 190 15 22 cML_w21GeometryArithmetic7045_35 rIL_w21GeometryArithmetic7045_35 513 26 130 2404353 72570745 = (3176956, 123948383) := by decide +kernel
private theorem w21GeometryArithmetic7045_35_4 : pluckerChunk 146 44 44 18 190 15 22 cML_w21GeometryArithmetic7045_35 rIL_w21GeometryArithmetic7045_35 513 26 104 3176956 123948383 = (3602771, 163136383) := by decide +kernel
private theorem w21GeometryArithmetic7045_35_5 : pluckerChunk 146 44 44 18 190 15 22 cML_w21GeometryArithmetic7045_35 rIL_w21GeometryArithmetic7045_35 513 26 78 3602771 163136383 = (3705882, 175069559) := by decide +kernel
private theorem w21GeometryArithmetic7045_35_6 : pluckerChunk 146 44 44 18 190 15 22 cML_w21GeometryArithmetic7045_35 rIL_w21GeometryArithmetic7045_35 513 26 52 3705882 175069559 = (3706016, 175088513) := by decide +kernel
private theorem w21GeometryArithmetic7045_35_7 : pluckerChunk 146 44 44 18 190 15 22 cML_w21GeometryArithmetic7045_35 rIL_w21GeometryArithmetic7045_35 513 26 26 3706016 175088513 = (3706016, 175088513) := by decide +kernel
private theorem w21GeometryArithmetic7045_35_8 : pluckerChunk 146 44 44 18 190 15 22 cML_w21GeometryArithmetic7045_35 rIL_w21GeometryArithmetic7045_35 513 26 0 3706016 175088513 = (3706016, 175088513) := by decide +kernel
theorem w21GeometryArithmetic7045_35 : pluckerUGFast 146 44 44 18 190 15 = (3706016, 175088513) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_35 root_w21GeometryArithmetic7045_35 cm_w21GeometryArithmetic7045_35 rl_w21GeometryArithmetic7045_35
  rw [show 44 + 190 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_35_0]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_35_1]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_35_2]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_35_3]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_35_4]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_35_5]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_35_6]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_35_7]
  exact w21GeometryArithmetic7045_35_8

end Koala7000.MiddleBanks

end BundlePiece5

section BundlePiece6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w21GeometryArithmetic7045_36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_w21GeometryArithmetic7045_36 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511]
private theorem cMF_w21GeometryArithmetic7045_36 : cFastB 44 44 18 190 44 44 = 513 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_36 : Nat.sqrt 513 = 22 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_36 : buildCMid 44 44 18 190 (nmin (146 + 1) 44) 0 = cML_w21GeometryArithmetic7045_36 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_36 : buildRInf 18 513 200 1 = rIL_w21GeometryArithmetic7045_36 := by decide +kernel
private theorem w21GeometryArithmetic7045_36_0 : pluckerChunk 146 44 44 18 190 18 22 cML_w21GeometryArithmetic7045_36 rIL_w21GeometryArithmetic7045_36 513 26 208 0 0 = (202069, 4210667) := by decide +kernel
private theorem w21GeometryArithmetic7045_36_1 : pluckerChunk 146 44 44 18 190 18 22 cML_w21GeometryArithmetic7045_36 rIL_w21GeometryArithmetic7045_36 513 26 182 202069 4210667 = (1248576, 30079842) := by decide +kernel
private theorem w21GeometryArithmetic7045_36_2 : pluckerChunk 146 44 44 18 190 18 22 cML_w21GeometryArithmetic7045_36 rIL_w21GeometryArithmetic7045_36 513 26 156 1248576 30079842 = (2323559, 77397762) := by decide +kernel
private theorem w21GeometryArithmetic7045_36_3 : pluckerChunk 146 44 44 18 190 18 22 cML_w21GeometryArithmetic7045_36 rIL_w21GeometryArithmetic7045_36 513 26 130 2323559 77397762 = (3051754, 128249810) := by decide +kernel
private theorem w21GeometryArithmetic7045_36_4 : pluckerChunk 146 44 44 18 190 18 22 cML_w21GeometryArithmetic7045_36 rIL_w21GeometryArithmetic7045_36 513 26 104 3051754 128249810 = (3433162, 164602987) := by decide +kernel
private theorem w21GeometryArithmetic7045_36_5 : pluckerChunk 146 44 44 18 190 18 22 cML_w21GeometryArithmetic7045_36 rIL_w21GeometryArithmetic7045_36 513 26 78 3433162 164602987 = (3505866, 173221678) := by decide +kernel
private theorem w21GeometryArithmetic7045_36_6 : pluckerChunk 146 44 44 18 190 18 22 cML_w21GeometryArithmetic7045_36 rIL_w21GeometryArithmetic7045_36 513 26 52 3505866 173221678 = (3505866, 173221678) := by decide +kernel
private theorem w21GeometryArithmetic7045_36_7 : pluckerChunk 146 44 44 18 190 18 22 cML_w21GeometryArithmetic7045_36 rIL_w21GeometryArithmetic7045_36 513 26 26 3505866 173221678 = (3505866, 173221678) := by decide +kernel
private theorem w21GeometryArithmetic7045_36_8 : pluckerChunk 146 44 44 18 190 18 22 cML_w21GeometryArithmetic7045_36 rIL_w21GeometryArithmetic7045_36 513 26 0 3505866 173221678 = (3505866, 173221678) := by decide +kernel
theorem w21GeometryArithmetic7045_36 : pluckerUGFast 146 44 44 18 190 18 = (3505866, 173221678) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_36 root_w21GeometryArithmetic7045_36 cm_w21GeometryArithmetic7045_36 rl_w21GeometryArithmetic7045_36
  rw [show 44 + 190 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_36_0]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_36_1]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_36_2]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_36_3]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_36_4]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_36_5]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_36_6]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_36_7]
  exact w21GeometryArithmetic7045_36_8

private theorem w21GeometryArithmetic7045_37_0 : triRankChunk 96 39 39 15 70 62 0 = 308129 := by decide +kernel
private theorem w21GeometryArithmetic7045_37_1 : triRankChunk 96 39 39 15 62 0 308129 = 1270550 := by decide +kernel
theorem w21GeometryArithmetic7045_37 : triRankFastB 96 131 39 39 15 = 1270550 := by
  apply triRankFastB_of_chunk
  rw [show 131 + 1 = 70 + 62 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_37_0]
  exact w21GeometryArithmetic7045_37_1

private def cML_w21GeometryArithmetic7045_38 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 295, 309, 322, 334, 345, 355, 364, 372, 379, 385, 390, 394, 397, 399]
private def rIL_w21GeometryArithmetic7045_38 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377]
private theorem cMF_w21GeometryArithmetic7045_38 : cFastB 39 39 15 170 39 39 = 400 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_38 : Nat.sqrt 400 = 20 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_38 : buildCMid 39 39 15 170 (nmin (131 + 1) 39) 0 = cML_w21GeometryArithmetic7045_38 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_38 : buildRInf 13 400 200 1 = rIL_w21GeometryArithmetic7045_38 := by decide +kernel
private theorem w21GeometryArithmetic7045_38_0 : pluckerChunk 131 39 39 15 170 13 20 cML_w21GeometryArithmetic7045_38 rIL_w21GeometryArithmetic7045_38 400 26 183 0 0 = (184779, 2926902) := by decide +kernel
private theorem w21GeometryArithmetic7045_38_1 : pluckerChunk 131 39 39 15 170 13 20 cML_w21GeometryArithmetic7045_38 rIL_w21GeometryArithmetic7045_38 400 26 157 184779 2926902 = (1011716, 20576320) := by decide +kernel
private theorem w21GeometryArithmetic7045_38_2 : pluckerChunk 131 39 39 15 170 13 20 cML_w21GeometryArithmetic7045_38 rIL_w21GeometryArithmetic7045_38 400 26 131 1011716 20576320 = (1727808, 51442818) := by decide +kernel
private theorem w21GeometryArithmetic7045_38_3 : pluckerChunk 131 39 39 15 170 13 20 cML_w21GeometryArithmetic7045_38 rIL_w21GeometryArithmetic7045_38 400 26 105 1727808 51442818 = (2173500, 82095700) := by decide +kernel
private theorem w21GeometryArithmetic7045_38_4 : pluckerChunk 131 39 39 15 170 13 20 cML_w21GeometryArithmetic7045_38 rIL_w21GeometryArithmetic7045_38 400 26 79 2173500 82095700 = (2350088, 98603658) := by decide +kernel
private theorem w21GeometryArithmetic7045_38_5 : pluckerChunk 131 39 39 15 170 13 20 cML_w21GeometryArithmetic7045_38 rIL_w21GeometryArithmetic7045_38 400 26 53 2350088 98603658 = (2358737, 99604007) := by decide +kernel
private theorem w21GeometryArithmetic7045_38_6 : pluckerChunk 131 39 39 15 170 13 20 cML_w21GeometryArithmetic7045_38 rIL_w21GeometryArithmetic7045_38 400 26 27 2358737 99604007 = (2358737, 99604007) := by decide +kernel
private theorem w21GeometryArithmetic7045_38_7 : pluckerChunk 131 39 39 15 170 13 20 cML_w21GeometryArithmetic7045_38 rIL_w21GeometryArithmetic7045_38 400 26 1 2358737 99604007 = (2358737, 99604007) := by decide +kernel
private theorem w21GeometryArithmetic7045_38_8 : pluckerChunk 131 39 39 15 170 13 20 cML_w21GeometryArithmetic7045_38 rIL_w21GeometryArithmetic7045_38 400 1 0 2358737 99604007 = (2358737, 99604007) := by decide +kernel
theorem w21GeometryArithmetic7045_38 : pluckerUGFast 131 39 39 15 170 13 = (2358737, 99604007) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_38 root_w21GeometryArithmetic7045_38 cm_w21GeometryArithmetic7045_38 rl_w21GeometryArithmetic7045_38
  rw [show 39 + 170 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_38_0]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_38_1]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_38_2]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_38_3]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_38_4]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_38_5]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_38_6]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_38_7]
  exact w21GeometryArithmetic7045_38_8

private def cML_w21GeometryArithmetic7045_39 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 295, 309, 322, 334, 345, 355, 364, 372, 379, 385, 390, 394, 397, 399]
private def rIL_w21GeometryArithmetic7045_39 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396]
private theorem cMF_w21GeometryArithmetic7045_39 : cFastB 39 39 15 170 39 39 = 400 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_39 : Nat.sqrt 400 = 20 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_39 : buildCMid 39 39 15 170 (nmin (131 + 1) 39) 0 = cML_w21GeometryArithmetic7045_39 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_39 : buildRInf 15 400 200 1 = rIL_w21GeometryArithmetic7045_39 := by decide +kernel
private theorem w21GeometryArithmetic7045_39_0 : pluckerChunk 131 39 39 15 170 15 20 cML_w21GeometryArithmetic7045_39 rIL_w21GeometryArithmetic7045_39 400 26 183 0 0 = (181321, 3234860) := by decide +kernel
private theorem w21GeometryArithmetic7045_39_1 : pluckerChunk 131 39 39 15 170 15 20 cML_w21GeometryArithmetic7045_39 rIL_w21GeometryArithmetic7045_39 400 26 157 181321 3234860 = (989441, 22175234) := by decide +kernel
private theorem w21GeometryArithmetic7045_39_2 : pluckerChunk 131 39 39 15 170 15 20 cML_w21GeometryArithmetic7045_39 rIL_w21GeometryArithmetic7045_39 400 26 131 989441 22175234 = (1682133, 53592490) := by decide +kernel
private theorem w21GeometryArithmetic7045_39_3 : pluckerChunk 131 39 39 15 170 15 20 cML_w21GeometryArithmetic7045_39 rIL_w21GeometryArithmetic7045_39 400 26 105 1682133 53592490 = (2104425, 83579330) := by decide +kernel
private theorem w21GeometryArithmetic7045_39_4 : pluckerChunk 131 39 39 15 170 15 20 cML_w21GeometryArithmetic7045_39 rIL_w21GeometryArithmetic7045_39 400 26 79 2104425 83579330 = (2258718, 98320016) := by decide +kernel
private theorem w21GeometryArithmetic7045_39_5 : pluckerChunk 131 39 39 15 170 15 20 cML_w21GeometryArithmetic7045_39 rIL_w21GeometryArithmetic7045_39 400 26 53 2258718 98320016 = (2263263, 98856883) := by decide +kernel
private theorem w21GeometryArithmetic7045_39_6 : pluckerChunk 131 39 39 15 170 15 20 cML_w21GeometryArithmetic7045_39 rIL_w21GeometryArithmetic7045_39 400 26 27 2263263 98856883 = (2263263, 98856883) := by decide +kernel
private theorem w21GeometryArithmetic7045_39_7 : pluckerChunk 131 39 39 15 170 15 20 cML_w21GeometryArithmetic7045_39 rIL_w21GeometryArithmetic7045_39 400 26 1 2263263 98856883 = (2263263, 98856883) := by decide +kernel
private theorem w21GeometryArithmetic7045_39_8 : pluckerChunk 131 39 39 15 170 15 20 cML_w21GeometryArithmetic7045_39 rIL_w21GeometryArithmetic7045_39 400 1 0 2263263 98856883 = (2263263, 98856883) := by decide +kernel
theorem w21GeometryArithmetic7045_39 : pluckerUGFast 131 39 39 15 170 15 = (2263263, 98856883) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_39 root_w21GeometryArithmetic7045_39 cm_w21GeometryArithmetic7045_39 rl_w21GeometryArithmetic7045_39
  rw [show 39 + 170 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_39_0]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_39_1]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_39_2]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_39_3]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_39_4]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_39_5]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_39_6]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_39_7]
  exact w21GeometryArithmetic7045_39_8

private theorem w21GeometryArithmetic7045_40_0 : triRankChunk 89 36 36 13 70 53 0 = 274627 := by decide +kernel
private theorem w21GeometryArithmetic7045_40_1 : triRankChunk 89 36 36 13 53 0 274627 = 920447 := by decide +kernel
theorem w21GeometryArithmetic7045_40 : triRankFastB 89 122 36 36 13 = 920447 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_40_0]
  exact w21GeometryArithmetic7045_40_1

private def cML_w21GeometryArithmetic7045_41 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_w21GeometryArithmetic7045_41 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331]
private theorem cMF_w21GeometryArithmetic7045_41 : cFastB 36 36 13 158 36 36 = 336 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_41 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_41 : buildCMid 36 36 13 158 (nmin (122 + 1) 36) 0 = cML_w21GeometryArithmetic7045_41 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_41 : buildRInf 11 336 200 1 = rIL_w21GeometryArithmetic7045_41 := by decide +kernel
private theorem w21GeometryArithmetic7045_41_0 : pluckerChunk 122 36 36 13 158 11 18 cML_w21GeometryArithmetic7045_41 rIL_w21GeometryArithmetic7045_41 336 26 168 0 0 = (172676, 2390156) := by decide +kernel
private theorem w21GeometryArithmetic7045_41_1 : pluckerChunk 122 36 36 13 158 11 18 cML_w21GeometryArithmetic7045_41 rIL_w21GeometryArithmetic7045_41 336 26 142 172676 2390156 = (849802, 16355355) := by decide +kernel
private theorem w21GeometryArithmetic7045_41_2 : pluckerChunk 122 36 36 13 158 11 18 cML_w21GeometryArithmetic7045_41 rIL_w21GeometryArithmetic7045_41 336 26 116 849802 16355355 = (1379994, 39500477) := by decide +kernel
private theorem w21GeometryArithmetic7045_41_3 : pluckerChunk 122 36 36 13 158 11 18 cML_w21GeometryArithmetic7045_41 rIL_w21GeometryArithmetic7045_41 336 26 90 1379994 39500477 = (1683050, 60460767) := by decide +kernel
private theorem w21GeometryArithmetic7045_41_4 : pluckerChunk 122 36 36 13 158 11 18 cML_w21GeometryArithmetic7045_41 rIL_w21GeometryArithmetic7045_41 336 26 64 1683050 60460767 = (1766989, 68241966) := by decide +kernel
private theorem w21GeometryArithmetic7045_41_5 : pluckerChunk 122 36 36 13 158 11 18 cML_w21GeometryArithmetic7045_41 rIL_w21GeometryArithmetic7045_41 336 26 38 1766989 68241966 = (1767265, 68274090) := by decide +kernel
private theorem w21GeometryArithmetic7045_41_6 : pluckerChunk 122 36 36 13 158 11 18 cML_w21GeometryArithmetic7045_41 rIL_w21GeometryArithmetic7045_41 336 26 12 1767265 68274090 = (1767265, 68274090) := by decide +kernel
private theorem w21GeometryArithmetic7045_41_7 : pluckerChunk 122 36 36 13 158 11 18 cML_w21GeometryArithmetic7045_41 rIL_w21GeometryArithmetic7045_41 336 12 0 1767265 68274090 = (1767265, 68274090) := by decide +kernel
theorem w21GeometryArithmetic7045_41 : pluckerUGFast 122 36 36 13 158 11 = (1767265, 68274090) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_41 root_w21GeometryArithmetic7045_41 cm_w21GeometryArithmetic7045_41 rl_w21GeometryArithmetic7045_41
  rw [show 36 + 158 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_41_0]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_41_1]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_41_2]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_41_3]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_41_4]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_41_5]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_41_6]
  exact w21GeometryArithmetic7045_41_7

end Koala7000.MiddleBanks

end BundlePiece6

section BundlePiece7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w21GeometryArithmetic7045_42 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_w21GeometryArithmetic7045_42 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327]
private theorem cMF_w21GeometryArithmetic7045_42 : cFastB 36 36 13 158 36 36 = 336 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_42 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_42 : buildCMid 36 36 13 158 (nmin (122 + 1) 36) 0 = cML_w21GeometryArithmetic7045_42 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_42 : buildRInf 13 336 200 1 = rIL_w21GeometryArithmetic7045_42 := by decide +kernel
private theorem w21GeometryArithmetic7045_42_0 : pluckerChunk 122 36 36 13 158 13 18 cML_w21GeometryArithmetic7045_42 rIL_w21GeometryArithmetic7045_42 336 26 168 0 0 = (169218, 2680824) := by decide +kernel
private theorem w21GeometryArithmetic7045_42_1 : pluckerChunk 122 36 36 13 158 13 18 cML_w21GeometryArithmetic7045_42 rIL_w21GeometryArithmetic7045_42 336 26 142 169218 2680824 = (829166, 17705206) := by decide +kernel
private theorem w21GeometryArithmetic7045_42_2 : pluckerChunk 122 36 36 13 158 13 18 cML_w21GeometryArithmetic7045_42 rIL_w21GeometryArithmetic7045_42 336 26 116 829166 17705206 = (1339156, 41147846) := by decide +kernel
private theorem w21GeometryArithmetic7045_42_3 : pluckerChunk 122 36 36 13 158 13 18 cML_w21GeometryArithmetic7045_42 rIL_w21GeometryArithmetic7045_42 336 26 90 1339156 41147846 = (1622010, 61355150) := by decide +kernel
private theorem w21GeometryArithmetic7045_42_4 : pluckerChunk 122 36 36 13 158 13 18 cML_w21GeometryArithmetic7045_42 rIL_w21GeometryArithmetic7045_42 336 26 64 1622010 61355150 = (1689757, 67762624) := by decide +kernel
private theorem w21GeometryArithmetic7045_42_5 : pluckerChunk 122 36 36 13 158 13 18 cML_w21GeometryArithmetic7045_42 rIL_w21GeometryArithmetic7045_42 336 26 38 1689757 67762624 = (1689766, 67763709) := by decide +kernel
private theorem w21GeometryArithmetic7045_42_6 : pluckerChunk 122 36 36 13 158 13 18 cML_w21GeometryArithmetic7045_42 rIL_w21GeometryArithmetic7045_42 336 26 12 1689766 67763709 = (1689766, 67763709) := by decide +kernel
private theorem w21GeometryArithmetic7045_42_7 : pluckerChunk 122 36 36 13 158 13 18 cML_w21GeometryArithmetic7045_42 rIL_w21GeometryArithmetic7045_42 336 12 0 1689766 67763709 = (1689766, 67763709) := by decide +kernel
theorem w21GeometryArithmetic7045_42 : pluckerUGFast 122 36 36 13 158 13 = (1689766, 67763709) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_42 root_w21GeometryArithmetic7045_42 cm_w21GeometryArithmetic7045_42 rl_w21GeometryArithmetic7045_42
  rw [show 36 + 158 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_42_0]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_42_1]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_42_2]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_42_3]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_42_4]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_42_5]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_42_6]
  exact w21GeometryArithmetic7045_42_7

private theorem w21GeometryArithmetic7045_43_0 : triRankChunk 84 34 34 13 70 46 0 = 269853 := by decide +kernel
private theorem w21GeometryArithmetic7045_43_1 : triRankChunk 84 34 34 13 46 0 269853 = 751950 := by decide +kernel
theorem w21GeometryArithmetic7045_43 : triRankFastB 84 115 34 34 13 = 751950 := by
  apply triRankFastB_of_chunk
  rw [show 115 + 1 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_43_0]
  exact w21GeometryArithmetic7045_43_1

private def cML_w21GeometryArithmetic7045_44 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_w21GeometryArithmetic7045_44 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306]
private theorem cMF_w21GeometryArithmetic7045_44 : cFastB 34 34 13 149 34 34 = 308 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_44 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_44 : buildCMid 34 34 13 149 (nmin (115 + 1) 34) 0 = cML_w21GeometryArithmetic7045_44 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_44 : buildRInf 9 308 200 1 = rIL_w21GeometryArithmetic7045_44 := by decide +kernel
private theorem w21GeometryArithmetic7045_44_0 : pluckerChunk 115 34 34 13 149 9 17 cML_w21GeometryArithmetic7045_44 rIL_w21GeometryArithmetic7045_44 308 26 157 0 0 = (164031, 1942674) := by decide +kernel
private theorem w21GeometryArithmetic7045_44_1 : pluckerChunk 115 34 34 13 149 9 17 cML_w21GeometryArithmetic7045_44 rIL_w21GeometryArithmetic7045_44 308 26 131 164031 1942674 = (764542, 13493716) := by decide +kernel
private theorem w21GeometryArithmetic7045_44_2 : pluckerChunk 115 34 34 13 149 9 17 cML_w21GeometryArithmetic7045_44 rIL_w21GeometryArithmetic7045_44 308 26 105 764542 13493716 = (1208492, 32481724) := by decide +kernel
private theorem w21GeometryArithmetic7045_44_3 : pluckerChunk 115 34 34 13 149 9 17 cML_w21GeometryArithmetic7045_44 rIL_w21GeometryArithmetic7045_44 308 26 79 1208492 32481724 = (1444234, 48529132) := by decide +kernel
private theorem w21GeometryArithmetic7045_44_4 : pluckerChunk 115 34 34 13 149 9 17 cML_w21GeometryArithmetic7045_44 rIL_w21GeometryArithmetic7045_44 308 26 53 1444234 48529132 = (1490684, 52730551) := by decide +kernel
private theorem w21GeometryArithmetic7045_44_5 : pluckerChunk 115 34 34 13 149 9 17 cML_w21GeometryArithmetic7045_44 rIL_w21GeometryArithmetic7045_44 308 26 27 1490684 52730551 = (1490684, 52730551) := by decide +kernel
private theorem w21GeometryArithmetic7045_44_6 : pluckerChunk 115 34 34 13 149 9 17 cML_w21GeometryArithmetic7045_44 rIL_w21GeometryArithmetic7045_44 308 26 1 1490684 52730551 = (1490684, 52730551) := by decide +kernel
private theorem w21GeometryArithmetic7045_44_7 : pluckerChunk 115 34 34 13 149 9 17 cML_w21GeometryArithmetic7045_44 rIL_w21GeometryArithmetic7045_44 308 1 0 1490684 52730551 = (1490684, 52730551) := by decide +kernel
theorem w21GeometryArithmetic7045_44 : pluckerUGFast 115 34 34 13 149 9 = (1490684, 52730551) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_44 root_w21GeometryArithmetic7045_44 cm_w21GeometryArithmetic7045_44 rl_w21GeometryArithmetic7045_44
  rw [show 34 + 149 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_44_0]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_44_1]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_44_2]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_44_3]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_44_4]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_44_5]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_44_6]
  exact w21GeometryArithmetic7045_44_7

private def cML_w21GeometryArithmetic7045_45 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_w21GeometryArithmetic7045_45 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303]
private theorem cMF_w21GeometryArithmetic7045_45 : cFastB 34 34 13 149 34 34 = 308 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_45 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_45 : buildCMid 34 34 13 149 (nmin (115 + 1) 34) 0 = cML_w21GeometryArithmetic7045_45 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_45 : buildRInf 13 308 200 1 = rIL_w21GeometryArithmetic7045_45 := by decide +kernel
private theorem w21GeometryArithmetic7045_45_0 : pluckerChunk 115 34 34 13 149 13 17 cML_w21GeometryArithmetic7045_45 rIL_w21GeometryArithmetic7045_45 308 26 157 0 0 = (157115, 2489430) := by decide +kernel
private theorem w21GeometryArithmetic7045_45_1 : pluckerChunk 115 34 34 13 149 13 17 cML_w21GeometryArithmetic7045_45 rIL_w21GeometryArithmetic7045_45 308 26 131 157115 2489430 = (724528, 15882424) := by decide +kernel
private theorem w21GeometryArithmetic7045_45_2 : pluckerChunk 115 34 34 13 149 13 17 cML_w21GeometryArithmetic7045_45 rIL_w21GeometryArithmetic7045_45 308 26 105 724528 15882424 = (1130544, 35167144) := by decide +kernel
private theorem w21GeometryArithmetic7045_45_3 : pluckerChunk 115 34 34 13 149 13 17 cML_w21GeometryArithmetic7045_45 rIL_w21GeometryArithmetic7045_45 308 26 79 1130544 35167144 = (1328353, 49538727) := by decide +kernel
private theorem w21GeometryArithmetic7045_45_4 : pluckerChunk 115 34 34 13 149 13 17 cML_w21GeometryArithmetic7045_45 rIL_w21GeometryArithmetic7045_45 308 26 53 1328353 49538727 = (1353263, 51890721) := by decide +kernel
private theorem w21GeometryArithmetic7045_45_5 : pluckerChunk 115 34 34 13 149 13 17 cML_w21GeometryArithmetic7045_45 rIL_w21GeometryArithmetic7045_45 308 26 27 1353263 51890721 = (1353263, 51890721) := by decide +kernel
private theorem w21GeometryArithmetic7045_45_6 : pluckerChunk 115 34 34 13 149 13 17 cML_w21GeometryArithmetic7045_45 rIL_w21GeometryArithmetic7045_45 308 26 1 1353263 51890721 = (1353263, 51890721) := by decide +kernel
private theorem w21GeometryArithmetic7045_45_7 : pluckerChunk 115 34 34 13 149 13 17 cML_w21GeometryArithmetic7045_45 rIL_w21GeometryArithmetic7045_45 308 1 0 1353263 51890721 = (1353263, 51890721) := by decide +kernel
theorem w21GeometryArithmetic7045_45 : pluckerUGFast 115 34 34 13 149 13 = (1353263, 51890721) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_45 root_w21GeometryArithmetic7045_45 cm_w21GeometryArithmetic7045_45 rl_w21GeometryArithmetic7045_45
  rw [show 34 + 149 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_45_0]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_45_1]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_45_2]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_45_3]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_45_4]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_45_5]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_45_6]
  exact w21GeometryArithmetic7045_45_7

private theorem w21GeometryArithmetic7045_46_0 : triRankChunk 79 32 32 12 70 39 0 = 256798 := by decide +kernel
private theorem w21GeometryArithmetic7045_46_1 : triRankChunk 79 32 32 12 39 0 256798 = 590222 := by decide +kernel
theorem w21GeometryArithmetic7045_46 : triRankFastB 79 108 32 32 12 = 590222 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_46_0]
  exact w21GeometryArithmetic7045_46_1

private def cML_w21GeometryArithmetic7045_47 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 207, 218, 228, 237, 245, 252, 258, 263, 267, 270, 272]
private def rIL_w21GeometryArithmetic7045_47 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265]
private theorem cMF_w21GeometryArithmetic7045_47 : cFastB 32 32 12 140 32 32 = 273 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_47 : Nat.sqrt 273 = 16 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_47 : buildCMid 32 32 12 140 (nmin (108 + 1) 32) 0 = cML_w21GeometryArithmetic7045_47 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_47 : buildRInf 9 273 200 1 = rIL_w21GeometryArithmetic7045_47 := by decide +kernel
private theorem w21GeometryArithmetic7045_47_0 : pluckerChunk 108 32 32 12 140 9 16 cML_w21GeometryArithmetic7045_47 rIL_w21GeometryArithmetic7045_47 273 26 146 0 0 = (151928, 1799692) := by decide +kernel
private theorem w21GeometryArithmetic7045_47_1 : pluckerChunk 108 32 32 12 140 9 16 cML_w21GeometryArithmetic7045_47 rIL_w21GeometryArithmetic7045_47 273 26 120 151928 1799692 = (647173, 11879222) := by decide +kernel
private theorem w21GeometryArithmetic7045_47_2 : pluckerChunk 108 32 32 12 140 9 16 cML_w21GeometryArithmetic7045_47 rIL_w21GeometryArithmetic7045_47 273 26 94 647173 11879222 = (983912, 26905376) := by decide +kernel
private theorem w21GeometryArithmetic7045_47_3 : pluckerChunk 108 32 32 12 140 9 16 cML_w21GeometryArithmetic7045_47 rIL_w21GeometryArithmetic7045_47 273 26 68 983912 26905376 = (1136142, 37483599) := by decide +kernel
private theorem w21GeometryArithmetic7045_47_4 : pluckerChunk 108 32 32 12 140 9 16 cML_w21GeometryArithmetic7045_47 rIL_w21GeometryArithmetic7045_47 273 26 42 1136142 37483599 = (1149471, 38693145) := by decide +kernel
private theorem w21GeometryArithmetic7045_47_5 : pluckerChunk 108 32 32 12 140 9 16 cML_w21GeometryArithmetic7045_47 rIL_w21GeometryArithmetic7045_47 273 26 16 1149471 38693145 = (1149471, 38693145) := by decide +kernel
private theorem w21GeometryArithmetic7045_47_6 : pluckerChunk 108 32 32 12 140 9 16 cML_w21GeometryArithmetic7045_47 rIL_w21GeometryArithmetic7045_47 273 16 0 1149471 38693145 = (1149471, 38693145) := by decide +kernel
theorem w21GeometryArithmetic7045_47 : pluckerUGFast 108 32 32 12 140 9 = (1149471, 38693145) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_47 root_w21GeometryArithmetic7045_47 cm_w21GeometryArithmetic7045_47 rl_w21GeometryArithmetic7045_47
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_47_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_47_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_47_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_47_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_47_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_47_5]
  exact w21GeometryArithmetic7045_47_6

end Koala7000.MiddleBanks

end BundlePiece7

section BundlePiece8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w21GeometryArithmetic7045_48 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 207, 218, 228, 237, 245, 252, 258, 263, 267, 270, 272]
private def rIL_w21GeometryArithmetic7045_48 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272]
private theorem cMF_w21GeometryArithmetic7045_48 : cFastB 32 32 12 140 32 32 = 273 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_48 : Nat.sqrt 273 = 16 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_48 : buildCMid 32 32 12 140 (nmin (108 + 1) 32) 0 = cML_w21GeometryArithmetic7045_48 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_48 : buildRInf 12 273 200 1 = rIL_w21GeometryArithmetic7045_48 := by decide +kernel
private theorem w21GeometryArithmetic7045_48_0 : pluckerChunk 108 32 32 12 140 12 16 cML_w21GeometryArithmetic7045_48 rIL_w21GeometryArithmetic7045_48 273 26 146 0 0 = (146741, 2178637) := by decide +kernel
private theorem w21GeometryArithmetic7045_48_1 : pluckerChunk 108 32 32 12 140 12 16 cML_w21GeometryArithmetic7045_48 rIL_w21GeometryArithmetic7045_48 273 26 120 146741 2178637 = (619218, 13352600) := by decide +kernel
private theorem w21GeometryArithmetic7045_48_2 : pluckerChunk 108 32 32 12 140 12 16 cML_w21GeometryArithmetic7045_48 rIL_w21GeometryArithmetic7045_48 273 26 94 619218 13352600 = (930919, 28353066) := by decide +kernel
private theorem w21GeometryArithmetic7045_48_3 : pluckerChunk 108 32 32 12 140 12 16 cML_w21GeometryArithmetic7045_48 rIL_w21GeometryArithmetic7045_48 273 26 68 930919 28353066 = (1058328, 37621183) := by decide +kernel
private theorem w21GeometryArithmetic7045_48_4 : pluckerChunk 108 32 32 12 140 12 16 cML_w21GeometryArithmetic7045_48 rIL_w21GeometryArithmetic7045_48 273 26 42 1058328 37621183 = (1064388, 38191634) := by decide +kernel
private theorem w21GeometryArithmetic7045_48_5 : pluckerChunk 108 32 32 12 140 12 16 cML_w21GeometryArithmetic7045_48 rIL_w21GeometryArithmetic7045_48 273 26 16 1064388 38191634 = (1064388, 38191634) := by decide +kernel
private theorem w21GeometryArithmetic7045_48_6 : pluckerChunk 108 32 32 12 140 12 16 cML_w21GeometryArithmetic7045_48 rIL_w21GeometryArithmetic7045_48 273 16 0 1064388 38191634 = (1064388, 38191634) := by decide +kernel
theorem w21GeometryArithmetic7045_48 : pluckerUGFast 108 32 32 12 140 12 = (1064388, 38191634) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_48 root_w21GeometryArithmetic7045_48 cm_w21GeometryArithmetic7045_48 rl_w21GeometryArithmetic7045_48
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_48_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_48_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_48_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_48_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_48_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_48_5]
  exact w21GeometryArithmetic7045_48_6

private theorem w21GeometryArithmetic7045_49_0 : triRankChunk 79 33 33 14 70 39 0 = 284140 := by decide +kernel
private theorem w21GeometryArithmetic7045_49_1 : triRankChunk 79 33 33 14 39 0 284140 = 641240 := by decide +kernel
theorem w21GeometryArithmetic7045_49 : triRankFastB 79 108 33 33 14 = 641240 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_49_0]
  exact w21GeometryArithmetic7045_49_1

private def cML_w21GeometryArithmetic7045_50 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 209, 222, 234, 245, 255, 264, 272, 279, 285, 290, 294, 297, 299]
private def rIL_w21GeometryArithmetic7045_50 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296]
private theorem cMF_w21GeometryArithmetic7045_50 : cFastB 33 33 14 141 33 33 = 300 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_50 : Nat.sqrt 300 = 17 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_50 : buildCMid 33 33 14 141 (nmin (108 + 1) 33) 0 = cML_w21GeometryArithmetic7045_50 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_50 : buildRInf 7 300 200 1 = rIL_w21GeometryArithmetic7045_50 := by decide +kernel
private theorem w21GeometryArithmetic7045_50_0 : pluckerChunk 108 33 33 14 141 7 17 cML_w21GeometryArithmetic7045_50 rIL_w21GeometryArithmetic7045_50 300 26 148 0 0 = (155386, 1529772) := by decide +kernel
private theorem w21GeometryArithmetic7045_50_1 : pluckerChunk 108 33 33 14 141 7 17 cML_w21GeometryArithmetic7045_50 rIL_w21GeometryArithmetic7045_50 300 26 122 155386 1529772 = (711911, 11099365) := by decide +kernel
private theorem w21GeometryArithmetic7045_50_2 : pluckerChunk 108 33 33 14 141 7 17 cML_w21GeometryArithmetic7045_50 rIL_w21GeometryArithmetic7045_50 300 26 96 711911 11099365 = (1109399, 27232755) := by decide +kernel
private theorem w21GeometryArithmetic7045_50_3 : pluckerChunk 108 33 33 14 141 7 17 cML_w21GeometryArithmetic7045_50 rIL_w21GeometryArithmetic7045_50 300 26 70 1109399 27232755 = (1304092, 40004070) := by decide +kernel
private theorem w21GeometryArithmetic7045_50_4 : pluckerChunk 108 33 33 14 141 7 17 cML_w21GeometryArithmetic7045_50 rIL_w21GeometryArithmetic7045_50 300 26 44 1304092 40004070 = (1330961, 42344414) := by decide +kernel
private theorem w21GeometryArithmetic7045_50_5 : pluckerChunk 108 33 33 14 141 7 17 cML_w21GeometryArithmetic7045_50 rIL_w21GeometryArithmetic7045_50 300 26 18 1330961 42344414 = (1330961, 42344414) := by decide +kernel
private theorem w21GeometryArithmetic7045_50_6 : pluckerChunk 108 33 33 14 141 7 17 cML_w21GeometryArithmetic7045_50 rIL_w21GeometryArithmetic7045_50 300 18 0 1330961 42344414 = (1330961, 42344414) := by decide +kernel
theorem w21GeometryArithmetic7045_50 : pluckerUGFast 108 33 33 14 141 7 = (1330961, 42344414) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_50 root_w21GeometryArithmetic7045_50 cm_w21GeometryArithmetic7045_50 rl_w21GeometryArithmetic7045_50
  rw [show 33 + 141 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_50_0]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_50_1]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_50_2]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_50_3]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_50_4]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_50_5]
  exact w21GeometryArithmetic7045_50_6

private def cML_w21GeometryArithmetic7045_51 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 209, 222, 234, 245, 255, 264, 272, 279, 285, 290, 294, 297, 299]
private def rIL_w21GeometryArithmetic7045_51 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285]
private theorem cMF_w21GeometryArithmetic7045_51 : cFastB 33 33 14 141 33 33 = 300 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_51 : Nat.sqrt 300 = 17 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_51 : buildCMid 33 33 14 141 (nmin (108 + 1) 33) 0 = cML_w21GeometryArithmetic7045_51 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_51 : buildRInf 14 300 200 1 = rIL_w21GeometryArithmetic7045_51 := by decide +kernel
private theorem w21GeometryArithmetic7045_51_0 : pluckerChunk 108 33 33 14 141 14 17 cML_w21GeometryArithmetic7045_51 rIL_w21GeometryArithmetic7045_51 300 26 148 0 0 = (143283, 2413977) := by decide +kernel
private theorem w21GeometryArithmetic7045_51_1 : pluckerChunk 108 33 33 14 141 14 17 cML_w21GeometryArithmetic7045_51 rIL_w21GeometryArithmetic7045_51 300 26 122 143283 2413977 = (641750, 14856630) := by decide +kernel
private theorem w21GeometryArithmetic7045_51_2 : pluckerChunk 108 33 33 14 141 14 17 cML_w21GeometryArithmetic7045_51 rIL_w21GeometryArithmetic7045_51 300 26 96 641750 14856630 = (972730, 31098570) := by decide +kernel
private theorem w21GeometryArithmetic7045_51_3 : pluckerChunk 108 33 33 14 141 14 17 cML_w21GeometryArithmetic7045_51 rIL_w21GeometryArithmetic7045_51 300 26 70 972730 31098570 = (1101535, 40570666) := by decide +kernel
private theorem w21GeometryArithmetic7045_51_4 : pluckerChunk 108 33 33 14 141 14 17 cML_w21GeometryArithmetic7045_51 rIL_w21GeometryArithmetic7045_51 300 26 44 1101535 40570666 = (1106175, 41011980) := by decide +kernel
private theorem w21GeometryArithmetic7045_51_5 : pluckerChunk 108 33 33 14 141 14 17 cML_w21GeometryArithmetic7045_51 rIL_w21GeometryArithmetic7045_51 300 26 18 1106175 41011980 = (1106175, 41011980) := by decide +kernel
private theorem w21GeometryArithmetic7045_51_6 : pluckerChunk 108 33 33 14 141 14 17 cML_w21GeometryArithmetic7045_51 rIL_w21GeometryArithmetic7045_51 300 18 0 1106175 41011980 = (1106175, 41011980) := by decide +kernel
theorem w21GeometryArithmetic7045_51 : pluckerUGFast 108 33 33 14 141 14 = (1106175, 41011980) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_51 root_w21GeometryArithmetic7045_51 cm_w21GeometryArithmetic7045_51 rl_w21GeometryArithmetic7045_51
  rw [show 33 + 141 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_51_0]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_51_1]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_51_2]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_51_3]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_51_4]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_51_5]
  exact w21GeometryArithmetic7045_51_6

private theorem w21GeometryArithmetic7045_52_0 : triRankChunk 73 30 30 12 70 31 0 = 249323 := by decide +kernel
private theorem w21GeometryArithmetic7045_52_1 : triRankChunk 73 30 30 12 31 0 249323 = 454333 := by decide +kernel
theorem w21GeometryArithmetic7045_52 : triRankFastB 73 100 30 30 12 = 454333 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_52_0]
  exact w21GeometryArithmetic7045_52_1

private def cML_w21GeometryArithmetic7045_53 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 181, 192, 202, 211, 219, 226, 232, 237, 241, 244, 246]
private def rIL_w21GeometryArithmetic7045_53 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240]
private theorem cMF_w21GeometryArithmetic7045_53 : cFastB 30 30 12 130 30 30 = 247 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_53 : Nat.sqrt 247 = 15 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_53 : buildCMid 30 30 12 130 (nmin (100 + 1) 30) 0 = cML_w21GeometryArithmetic7045_53 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_53 : buildRInf 7 247 200 1 = rIL_w21GeometryArithmetic7045_53 := by decide +kernel
private theorem w21GeometryArithmetic7045_53_0 : pluckerChunk 100 30 30 12 130 7 15 cML_w21GeometryArithmetic7045_53 rIL_w21GeometryArithmetic7045_53 247 26 134 0 0 = (141554, 1394028) := by decide +kernel
private theorem w21GeometryArithmetic7045_53_1 : pluckerChunk 100 30 30 12 130 7 15 cML_w21GeometryArithmetic7045_53 rIL_w21GeometryArithmetic7045_53 247 26 108 141554 1394028 = (560554, 9367848) := by decide +kernel
private theorem w21GeometryArithmetic7045_53_2 : pluckerChunk 100 30 30 12 130 7 15 cML_w21GeometryArithmetic7045_53 rIL_w21GeometryArithmetic7045_53 247 26 82 560554 9367848 = (825637, 20912719) := by decide +kernel
private theorem w21GeometryArithmetic7045_53_3 : pluckerChunk 100 30 30 12 130 7 15 cML_w21GeometryArithmetic7045_53 rIL_w21GeometryArithmetic7045_53 247 26 56 825637 20912719 = (924658, 27613114) := by decide +kernel
private theorem w21GeometryArithmetic7045_53_4 : pluckerChunk 100 30 30 12 130 7 15 cML_w21GeometryArithmetic7045_53 rIL_w21GeometryArithmetic7045_53 247 26 30 924658 27613114 = (927813, 27892509) := by decide +kernel
private theorem w21GeometryArithmetic7045_53_5 : pluckerChunk 100 30 30 12 130 7 15 cML_w21GeometryArithmetic7045_53 rIL_w21GeometryArithmetic7045_53 247 26 4 927813 27892509 = (927813, 27892509) := by decide +kernel
private theorem w21GeometryArithmetic7045_53_6 : pluckerChunk 100 30 30 12 130 7 15 cML_w21GeometryArithmetic7045_53 rIL_w21GeometryArithmetic7045_53 247 4 0 927813 27892509 = (927813, 27892509) := by decide +kernel
theorem w21GeometryArithmetic7045_53 : pluckerUGFast 100 30 30 12 130 7 = (927813, 27892509) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_53 root_w21GeometryArithmetic7045_53 cm_w21GeometryArithmetic7045_53 rl_w21GeometryArithmetic7045_53
  rw [show 30 + 130 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_53_0]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_53_1]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_53_2]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_53_3]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_53_4]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_53_5]
  exact w21GeometryArithmetic7045_53_6

end Koala7000.MiddleBanks

end BundlePiece8

section BundlePiece9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w21GeometryArithmetic7045_54 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 181, 192, 202, 211, 219, 226, 232, 237, 241, 244, 246]
private def rIL_w21GeometryArithmetic7045_54 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228]
private theorem cMF_w21GeometryArithmetic7045_54 : cFastB 30 30 12 130 30 30 = 247 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_54 : Nat.sqrt 247 = 15 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_54 : buildCMid 30 30 12 130 (nmin (100 + 1) 30) 0 = cML_w21GeometryArithmetic7045_54 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_54 : buildRInf 12 247 200 1 = rIL_w21GeometryArithmetic7045_54 := by decide +kernel
private theorem w21GeometryArithmetic7045_54_0 : pluckerChunk 100 30 30 12 130 12 15 cML_w21GeometryArithmetic7045_54 rIL_w21GeometryArithmetic7045_54 247 26 134 0 0 = (132909, 1973733) := by decide +kernel
private theorem w21GeometryArithmetic7045_54_1 : pluckerChunk 100 30 30 12 130 12 15 cML_w21GeometryArithmetic7045_54 rIL_w21GeometryArithmetic7045_54 247 26 108 132909 1973733 = (515894, 11420517) := by decide +kernel
private theorem w21GeometryArithmetic7045_54_2 : pluckerChunk 100 30 30 12 130 12 15 cML_w21GeometryArithmetic7045_54 rIL_w21GeometryArithmetic7045_54 247 26 82 515894 11420517 = (742133, 22622838) := by decide +kernel
private theorem w21GeometryArithmetic7045_54_3 : pluckerChunk 100 30 30 12 130 12 15 cML_w21GeometryArithmetic7045_54 rIL_w21GeometryArithmetic7045_54 247 26 56 742133 22622838 = (805491, 27229448) := by decide +kernel
private theorem w21GeometryArithmetic7045_54_4 : pluckerChunk 100 30 30 12 130 12 15 cML_w21GeometryArithmetic7045_54 rIL_w21GeometryArithmetic7045_54 247 26 30 805491 27229448 = (805569, 27236959) := by decide +kernel
private theorem w21GeometryArithmetic7045_54_5 : pluckerChunk 100 30 30 12 130 12 15 cML_w21GeometryArithmetic7045_54 rIL_w21GeometryArithmetic7045_54 247 26 4 805569 27236959 = (805569, 27236959) := by decide +kernel
private theorem w21GeometryArithmetic7045_54_6 : pluckerChunk 100 30 30 12 130 12 15 cML_w21GeometryArithmetic7045_54 rIL_w21GeometryArithmetic7045_54 247 4 0 805569 27236959 = (805569, 27236959) := by decide +kernel
theorem w21GeometryArithmetic7045_54 : pluckerUGFast 100 30 30 12 130 12 = (805569, 27236959) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_54 root_w21GeometryArithmetic7045_54 cm_w21GeometryArithmetic7045_54 rl_w21GeometryArithmetic7045_54
  rw [show 30 + 130 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_54_0]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_54_1]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_54_2]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_54_3]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_54_4]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_54_5]
  exact w21GeometryArithmetic7045_54_6

private theorem w21GeometryArithmetic7045_55_0 : triRankChunk 72 29 29 12 70 30 0 = 234636 := by decide +kernel
private theorem w21GeometryArithmetic7045_55_1 : triRankChunk 72 29 29 12 30 0 234636 = 421680 := by decide +kernel
theorem w21GeometryArithmetic7045_55 : triRankFastB 72 99 29 29 12 = 421680 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_55_0]
  exact w21GeometryArithmetic7045_55_1

private def cML_w21GeometryArithmetic7045_56 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w21GeometryArithmetic7045_56 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226]
private theorem cMF_w21GeometryArithmetic7045_56 : cFastB 29 29 12 128 29 29 = 234 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_56 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_56 : buildCMid 29 29 12 128 (nmin (99 + 1) 29) 0 = cML_w21GeometryArithmetic7045_56 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_56 : buildRInf 6 234 200 1 = rIL_w21GeometryArithmetic7045_56 := by decide +kernel
private theorem w21GeometryArithmetic7045_56_0 : pluckerChunk 99 29 29 12 128 6 15 cML_w21GeometryArithmetic7045_56 rIL_w21GeometryArithmetic7045_56 234 26 131 0 0 = (141554, 1252474) := by decide +kernel
private theorem w21GeometryArithmetic7045_56_1 : pluckerChunk 99 29 29 12 128 6 15 cML_w21GeometryArithmetic7045_56 rIL_w21GeometryArithmetic7045_56 234 26 105 141554 1252474 = (541833, 8608190) := by decide +kernel
private theorem w21GeometryArithmetic7045_56_2 : pluckerChunk 99 29 29 12 128 6 15 cML_w21GeometryArithmetic7045_56 rIL_w21GeometryArithmetic7045_56 234 26 79 541833 8608190 = (792915, 19407719) := by decide +kernel
private theorem w21GeometryArithmetic7045_56_3 : pluckerChunk 99 29 29 12 128 6 15 cML_w21GeometryArithmetic7045_56 rIL_w21GeometryArithmetic7045_56 234 26 53 792915 19407719 = (886713, 25697656) := by decide +kernel
private theorem w21GeometryArithmetic7045_56_4 : pluckerChunk 99 29 29 12 128 6 15 cML_w21GeometryArithmetic7045_56 rIL_w21GeometryArithmetic7045_56 234 26 27 886713 25697656 = (889758, 25964660) := by decide +kernel
private theorem w21GeometryArithmetic7045_56_5 : pluckerChunk 99 29 29 12 128 6 15 cML_w21GeometryArithmetic7045_56 rIL_w21GeometryArithmetic7045_56 234 26 1 889758 25964660 = (889758, 25964660) := by decide +kernel
private theorem w21GeometryArithmetic7045_56_6 : pluckerChunk 99 29 29 12 128 6 15 cML_w21GeometryArithmetic7045_56 rIL_w21GeometryArithmetic7045_56 234 1 0 889758 25964660 = (889758, 25964660) := by decide +kernel
theorem w21GeometryArithmetic7045_56 : pluckerUGFast 99 29 29 12 128 6 = (889758, 25964660) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_56 root_w21GeometryArithmetic7045_56 cm_w21GeometryArithmetic7045_56 rl_w21GeometryArithmetic7045_56
  rw [show 29 + 128 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_56_0]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_56_1]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_56_2]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_56_3]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_56_4]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_56_5]
  exact w21GeometryArithmetic7045_56_6

private def cML_w21GeometryArithmetic7045_57 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w21GeometryArithmetic7045_57 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228]
private theorem cMF_w21GeometryArithmetic7045_57 : cFastB 29 29 12 128 29 29 = 234 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_57 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_57 : buildCMid 29 29 12 128 (nmin (99 + 1) 29) 0 = cML_w21GeometryArithmetic7045_57 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_57 : buildRInf 12 234 200 1 = rIL_w21GeometryArithmetic7045_57 := by decide +kernel
private theorem w21GeometryArithmetic7045_57_0 : pluckerChunk 99 29 29 12 128 12 15 cML_w21GeometryArithmetic7045_57 rIL_w21GeometryArithmetic7045_57 234 26 131 0 0 = (131180, 1948120) := by decide +kernel
private theorem w21GeometryArithmetic7045_57_1 : pluckerChunk 99 29 29 12 128 12 15 cML_w21GeometryArithmetic7045_57 rIL_w21GeometryArithmetic7045_57 234 26 105 131180 1948120 = (489457, 10996471) := by decide +kernel
private theorem w21GeometryArithmetic7045_57_2 : pluckerChunk 99 29 29 12 128 12 15 cML_w21GeometryArithmetic7045_57 rIL_w21GeometryArithmetic7045_57 234 26 79 489457 10996471 = (695585, 21362138) := by decide +kernel
private theorem w21GeometryArithmetic7045_57_3 : pluckerChunk 99 29 29 12 128 12 15 cML_w21GeometryArithmetic7045_57 rIL_w21GeometryArithmetic7045_57 234 26 53 695585 21362138 = (748734, 25247923) := by decide +kernel
private theorem w21GeometryArithmetic7045_57_4 : pluckerChunk 99 29 29 12 128 12 15 cML_w21GeometryArithmetic7045_57 rIL_w21GeometryArithmetic7045_57 234 26 27 748734 25247923 = (748740, 25248510) := by decide +kernel
private theorem w21GeometryArithmetic7045_57_5 : pluckerChunk 99 29 29 12 128 12 15 cML_w21GeometryArithmetic7045_57 rIL_w21GeometryArithmetic7045_57 234 26 1 748740 25248510 = (748740, 25248510) := by decide +kernel
private theorem w21GeometryArithmetic7045_57_6 : pluckerChunk 99 29 29 12 128 12 15 cML_w21GeometryArithmetic7045_57 rIL_w21GeometryArithmetic7045_57 234 1 0 748740 25248510 = (748740, 25248510) := by decide +kernel
theorem w21GeometryArithmetic7045_57 : pluckerUGFast 99 29 29 12 128 12 = (748740, 25248510) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_57 root_w21GeometryArithmetic7045_57 cm_w21GeometryArithmetic7045_57 rl_w21GeometryArithmetic7045_57
  rw [show 29 + 128 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_57_0]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_57_1]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_57_2]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_57_3]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_57_4]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_57_5]
  exact w21GeometryArithmetic7045_57_6

private theorem w21GeometryArithmetic7045_58_0 : triRankChunk 77 31 31 13 70 36 0 = 259087 := by decide +kernel
private theorem w21GeometryArithmetic7045_58_1 : triRankChunk 77 31 31 13 36 0 259087 = 547431 := by decide +kernel
theorem w21GeometryArithmetic7045_58 : triRankFastB 77 105 31 31 13 = 547431 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 70 + 36 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_58_0]
  exact w21GeometryArithmetic7045_58_1

private def cML_w21GeometryArithmetic7045_59 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w21GeometryArithmetic7045_59 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258]
private theorem cMF_w21GeometryArithmetic7045_59 : cFastB 31 31 13 136 31 31 = 266 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_59 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_59 : buildCMid 31 31 13 136 (nmin (105 + 1) 31) 0 = cML_w21GeometryArithmetic7045_59 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_59 : buildRInf 7 266 200 1 = rIL_w21GeometryArithmetic7045_59 := by decide +kernel
private theorem w21GeometryArithmetic7045_59_0 : pluckerChunk 105 31 31 13 136 7 16 cML_w21GeometryArithmetic7045_59 rIL_w21GeometryArithmetic7045_59 266 26 141 0 0 = (150199, 1478868) := by decide +kernel
private theorem w21GeometryArithmetic7045_59_1 : pluckerChunk 105 31 31 13 136 7 16 cML_w21GeometryArithmetic7045_59 rIL_w21GeometryArithmetic7045_59 266 26 115 150199 1478868 = (632645, 10328370) := by decide +kernel
private theorem w21GeometryArithmetic7045_59_2 : pluckerChunk 105 31 31 13 136 7 16 cML_w21GeometryArithmetic7045_59 rIL_w21GeometryArithmetic7045_59 266 26 89 632645 10328370 = (956969, 24134149) := by decide +kernel
private theorem w21GeometryArithmetic7045_59_3 : pluckerChunk 105 31 31 13 136 7 16 cML_w21GeometryArithmetic7045_59 rIL_w21GeometryArithmetic7045_59 266 26 63 956969 24134149 = (1101558, 33862473) := by decide +kernel
private theorem w21GeometryArithmetic7045_59_4 : pluckerChunk 105 31 31 13 136 7 16 cML_w21GeometryArithmetic7045_59 rIL_w21GeometryArithmetic7045_59 266 26 37 1101558 33862473 = (1113850, 34946685) := by decide +kernel
private theorem w21GeometryArithmetic7045_59_5 : pluckerChunk 105 31 31 13 136 7 16 cML_w21GeometryArithmetic7045_59 rIL_w21GeometryArithmetic7045_59 266 26 11 1113850 34946685 = (1113850, 34946685) := by decide +kernel
private theorem w21GeometryArithmetic7045_59_6 : pluckerChunk 105 31 31 13 136 7 16 cML_w21GeometryArithmetic7045_59 rIL_w21GeometryArithmetic7045_59 266 11 0 1113850 34946685 = (1113850, 34946685) := by decide +kernel
theorem w21GeometryArithmetic7045_59 : pluckerUGFast 105 31 31 13 136 7 = (1113850, 34946685) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_59 root_w21GeometryArithmetic7045_59 cm_w21GeometryArithmetic7045_59 rl_w21GeometryArithmetic7045_59
  rw [show 31 + 136 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_59_0]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_59_1]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_59_2]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_59_3]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_59_4]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_59_5]
  exact w21GeometryArithmetic7045_59_6

end Koala7000.MiddleBanks

end BundlePiece9

section BundlePiece10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w21GeometryArithmetic7045_60 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w21GeometryArithmetic7045_60 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265]
private theorem cMF_w21GeometryArithmetic7045_60 : cFastB 31 31 13 136 31 31 = 266 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_60 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_60 : buildCMid 31 31 13 136 (nmin (105 + 1) 31) 0 = cML_w21GeometryArithmetic7045_60 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_60 : buildRInf 15 266 200 1 = rIL_w21GeometryArithmetic7045_60 := by decide +kernel
private theorem w21GeometryArithmetic7045_60_0 : pluckerChunk 105 31 31 13 136 15 16 cML_w21GeometryArithmetic7045_60 rIL_w21GeometryArithmetic7045_60 266 26 141 0 0 = (136367, 2434060) := by decide +kernel
private theorem w21GeometryArithmetic7045_60_1 : pluckerChunk 105 31 31 13 136 15 16 cML_w21GeometryArithmetic7045_60 rIL_w21GeometryArithmetic7045_60 266 26 115 136367 2434060 = (559303, 13897689) := by decide +kernel
private theorem w21GeometryArithmetic7045_60_2 : pluckerChunk 105 31 31 13 136 15 16 cML_w21GeometryArithmetic7045_60 rIL_w21GeometryArithmetic7045_60 266 26 89 559303 13897689 = (819095, 27350856) := by decide +kernel
private theorem w21GeometryArithmetic7045_60_3 : pluckerChunk 105 31 31 13 136 15 16 cML_w21GeometryArithmetic7045_60 rIL_w21GeometryArithmetic7045_60 266 26 63 819095 27350856 = (901472, 33569065) := by decide +kernel
private theorem w21GeometryArithmetic7045_60_4 : pluckerChunk 105 31 31 13 136 15 16 cML_w21GeometryArithmetic7045_60 rIL_w21GeometryArithmetic7045_60 266 26 37 901472 33569065 = (901976, 33618543) := by decide +kernel
private theorem w21GeometryArithmetic7045_60_5 : pluckerChunk 105 31 31 13 136 15 16 cML_w21GeometryArithmetic7045_60 rIL_w21GeometryArithmetic7045_60 266 26 11 901976 33618543 = (901976, 33618543) := by decide +kernel
private theorem w21GeometryArithmetic7045_60_6 : pluckerChunk 105 31 31 13 136 15 16 cML_w21GeometryArithmetic7045_60 rIL_w21GeometryArithmetic7045_60 266 11 0 901976 33618543 = (901976, 33618543) := by decide +kernel
theorem w21GeometryArithmetic7045_60 : pluckerUGFast 105 31 31 13 136 15 = (901976, 33618543) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_60 root_w21GeometryArithmetic7045_60 cm_w21GeometryArithmetic7045_60 rl_w21GeometryArithmetic7045_60
  rw [show 31 + 136 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_60_0]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_60_1]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_60_2]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_60_3]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_60_4]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_60_5]
  exact w21GeometryArithmetic7045_60_6

private theorem w21GeometryArithmetic7045_61_0 : triRankChunk 68 28 28 12 70 24 0 = 238539 := by decide +kernel
private theorem w21GeometryArithmetic7045_61_1 : triRankChunk 68 28 28 12 24 0 238539 = 352998 := by decide +kernel
theorem w21GeometryArithmetic7045_61 : triRankFastB 68 93 28 28 12 = 352998 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 70 + 24 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_61_0]
  exact w21GeometryArithmetic7045_61_1

private def cML_w21GeometryArithmetic7045_62 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_w21GeometryArithmetic7045_62 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209]
private theorem cMF_w21GeometryArithmetic7045_62 : cFastB 28 28 12 121 28 28 = 221 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_62 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_62 : buildCMid 28 28 12 121 (nmin (93 + 1) 28) 0 = cML_w21GeometryArithmetic7045_62 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_62 : buildRInf 6 221 200 1 = rIL_w21GeometryArithmetic7045_62 := by decide +kernel
private theorem w21GeometryArithmetic7045_62_0 : pluckerChunk 93 28 28 12 121 6 14 cML_w21GeometryArithmetic7045_62 rIL_w21GeometryArithmetic7045_62 221 26 123 0 0 = (131180, 1161040) := by decide +kernel
private theorem w21GeometryArithmetic7045_62_1 : pluckerChunk 93 28 28 12 121 6 14 cML_w21GeometryArithmetic7045_62 rIL_w21GeometryArithmetic7045_62 221 26 97 131180 1161040 = (475776, 7699515) := by decide +kernel
private theorem w21GeometryArithmetic7045_62_2 : pluckerChunk 93 28 28 12 121 6 14 cML_w21GeometryArithmetic7045_62 rIL_w21GeometryArithmetic7045_62 221 26 71 475776 7699515 = (675781, 16446942) := by decide +kernel
private theorem w21GeometryArithmetic7045_62_3 : pluckerChunk 93 28 28 12 121 6 14 cML_w21GeometryArithmetic7045_62 rIL_w21GeometryArithmetic7045_62 221 26 45 675781 16446942 = (731115, 20134896) := by decide +kernel
private theorem w21GeometryArithmetic7045_62_4 : pluckerChunk 93 28 28 12 121 6 14 cML_w21GeometryArithmetic7045_62 rIL_w21GeometryArithmetic7045_62 221 26 19 731115 20134896 = (731251, 20146951) := by decide +kernel
private theorem w21GeometryArithmetic7045_62_5 : pluckerChunk 93 28 28 12 121 6 14 cML_w21GeometryArithmetic7045_62 rIL_w21GeometryArithmetic7045_62 221 19 0 731251 20146951 = (731251, 20146951) := by decide +kernel
theorem w21GeometryArithmetic7045_62 : pluckerUGFast 93 28 28 12 121 6 = (731251, 20146951) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_62 root_w21GeometryArithmetic7045_62 cm_w21GeometryArithmetic7045_62 rl_w21GeometryArithmetic7045_62
  rw [show 28 + 121 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_62_0]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_62_1]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_62_2]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_62_3]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_62_4]
  exact w21GeometryArithmetic7045_62_5

private def cML_w21GeometryArithmetic7045_63 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_w21GeometryArithmetic7045_63 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem cMF_w21GeometryArithmetic7045_63 : cFastB 28 28 12 121 28 28 = 221 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_63 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_63 : buildCMid 28 28 12 121 (nmin (93 + 1) 28) 0 = cML_w21GeometryArithmetic7045_63 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_63 : buildRInf 12 221 200 1 = rIL_w21GeometryArithmetic7045_63 := by decide +kernel
private theorem w21GeometryArithmetic7045_63_0 : pluckerChunk 93 28 28 12 121 12 14 cML_w21GeometryArithmetic7045_63 rIL_w21GeometryArithmetic7045_63 221 26 123 0 0 = (120806, 1794442) := by decide +kernel
private theorem w21GeometryArithmetic7045_63_1 : pluckerChunk 93 28 28 12 121 12 14 cML_w21GeometryArithmetic7045_63 rIL_w21GeometryArithmetic7045_63 221 26 97 120806 1794442 = (425582, 9665473) := by decide +kernel
private theorem w21GeometryArithmetic7045_63_2 : pluckerChunk 93 28 28 12 121 12 14 cML_w21GeometryArithmetic7045_63 rIL_w21GeometryArithmetic7045_63 221 26 71 425582 9665473 = (583727, 17700552) := by decide +kernel
private theorem w21GeometryArithmetic7045_63_3 : pluckerChunk 93 28 28 12 121 12 14 cML_w21GeometryArithmetic7045_63 rIL_w21GeometryArithmetic7045_63 221 26 45 583727 17700552 = (608922, 19521246) := by decide +kernel
private theorem w21GeometryArithmetic7045_63_4 : pluckerChunk 93 28 28 12 121 12 14 cML_w21GeometryArithmetic7045_63 rIL_w21GeometryArithmetic7045_63 221 26 19 608922 19521246 = (608922, 19521246) := by decide +kernel
private theorem w21GeometryArithmetic7045_63_5 : pluckerChunk 93 28 28 12 121 12 14 cML_w21GeometryArithmetic7045_63 rIL_w21GeometryArithmetic7045_63 221 19 0 608922 19521246 = (608922, 19521246) := by decide +kernel
theorem w21GeometryArithmetic7045_63 : pluckerUGFast 93 28 28 12 121 12 = (608922, 19521246) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_63 root_w21GeometryArithmetic7045_63 cm_w21GeometryArithmetic7045_63 rl_w21GeometryArithmetic7045_63
  rw [show 28 + 121 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_63_0]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_63_1]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_63_2]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_63_3]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_63_4]
  exact w21GeometryArithmetic7045_63_5

private theorem w21GeometryArithmetic7045_64_0 : triRankChunk 72 29 29 13 70 29 0 = 248853 := by decide +kernel
private theorem w21GeometryArithmetic7045_64_1 : triRankChunk 72 29 29 13 29 0 248853 = 428781 := by decide +kernel
theorem w21GeometryArithmetic7045_64 : triRankFastB 72 98 29 29 13 = 428781 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_64_0]
  exact w21GeometryArithmetic7045_64_1

private def cML_w21GeometryArithmetic7045_65 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_w21GeometryArithmetic7045_65 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226]
private theorem cMF_w21GeometryArithmetic7045_65 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_65 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_65 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_w21GeometryArithmetic7045_65 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_65 : buildRInf 6 238 200 1 = rIL_w21GeometryArithmetic7045_65 := by decide +kernel
private theorem w21GeometryArithmetic7045_65_0 : pluckerChunk 98 29 29 13 127 6 15 cML_w21GeometryArithmetic7045_65 rIL_w21GeometryArithmetic7045_65 238 26 130 0 0 = (139825, 1237235) := by decide +kernel
private theorem w21GeometryArithmetic7045_65_1 : pluckerChunk 98 29 29 13 127 6 15 cML_w21GeometryArithmetic7045_65 rIL_w21GeometryArithmetic7045_65 238 26 104 139825 1237235 = (541254, 8560715) := by decide +kernel
private theorem w21GeometryArithmetic7045_65_2 : pluckerChunk 98 29 29 13 127 6 15 cML_w21GeometryArithmetic7045_65 rIL_w21GeometryArithmetic7045_65 238 26 78 541254 8560715 = (791296, 19270258) := by decide +kernel
private theorem w21GeometryArithmetic7045_65_3 : pluckerChunk 98 29 29 13 127 6 15 cML_w21GeometryArithmetic7045_65 rIL_w21GeometryArithmetic7045_65 238 26 52 791296 19270258 = (881711, 25304156) := by decide +kernel
private theorem w21GeometryArithmetic7045_65_4 : pluckerChunk 98 29 29 13 127 6 15 cML_w21GeometryArithmetic7045_65 rIL_w21GeometryArithmetic7045_65 238 26 26 881711 25304156 = (884161, 25518213) := by decide +kernel
private theorem w21GeometryArithmetic7045_65_5 : pluckerChunk 98 29 29 13 127 6 15 cML_w21GeometryArithmetic7045_65 rIL_w21GeometryArithmetic7045_65 238 26 0 884161 25518213 = (884161, 25518213) := by decide +kernel
theorem w21GeometryArithmetic7045_65 : pluckerUGFast 98 29 29 13 127 6 = (884161, 25518213) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_65 root_w21GeometryArithmetic7045_65 cm_w21GeometryArithmetic7045_65 rl_w21GeometryArithmetic7045_65
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_65_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_65_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_65_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_65_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_65_4]
  exact w21GeometryArithmetic7045_65_5

end Koala7000.MiddleBanks

end BundlePiece10

section BundlePiece11

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w21GeometryArithmetic7045_66 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_w21GeometryArithmetic7045_66 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237]
private theorem cMF_w21GeometryArithmetic7045_66 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_66 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_66 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_w21GeometryArithmetic7045_66 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_66 : buildRInf 14 238 200 1 = rIL_w21GeometryArithmetic7045_66 := by decide +kernel
private theorem w21GeometryArithmetic7045_66_0 : pluckerChunk 98 29 29 13 127 14 15 cML_w21GeometryArithmetic7045_66 rIL_w21GeometryArithmetic7045_66 238 26 130 0 0 = (125993, 2123267) := by decide +kernel
private theorem w21GeometryArithmetic7045_66_1 : pluckerChunk 98 29 29 13 127 14 15 cML_w21GeometryArithmetic7045_66 rIL_w21GeometryArithmetic7045_66 238 26 104 125993 2123267 = (471889, 11530718) := by decide +kernel
private theorem w21GeometryArithmetic7045_66_2 : pluckerChunk 98 29 29 13 127 14 15 cML_w21GeometryArithmetic7045_66 rIL_w21GeometryArithmetic7045_66 238 26 78 471889 11530718 = (663015, 21498195) := by decide +kernel
private theorem w21GeometryArithmetic7045_66_3 : pluckerChunk 98 29 29 13 127 14 15 cML_w21GeometryArithmetic7045_66 rIL_w21GeometryArithmetic7045_66 238 26 52 663015 21498195 = (703195, 24483808) := by decide +kernel
private theorem w21GeometryArithmetic7045_66_4 : pluckerChunk 98 29 29 13 127 14 15 cML_w21GeometryArithmetic7045_66 rIL_w21GeometryArithmetic7045_66 238 26 26 703195 24483808 = (703195, 24483808) := by decide +kernel
private theorem w21GeometryArithmetic7045_66_5 : pluckerChunk 98 29 29 13 127 14 15 cML_w21GeometryArithmetic7045_66 rIL_w21GeometryArithmetic7045_66 238 26 0 703195 24483808 = (703195, 24483808) := by decide +kernel
theorem w21GeometryArithmetic7045_66 : pluckerUGFast 98 29 29 13 127 14 = (703195, 24483808) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_66 root_w21GeometryArithmetic7045_66 cm_w21GeometryArithmetic7045_66 rl_w21GeometryArithmetic7045_66
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_66_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_66_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_66_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_66_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_66_4]
  exact w21GeometryArithmetic7045_66_5

private theorem w21GeometryArithmetic7045_67_0 : triRankChunk 66 27 27 12 70 21 0 = 230948 := by decide +kernel
private theorem w21GeometryArithmetic7045_67_1 : triRankChunk 66 27 27 12 21 0 230948 = 313894 := by decide +kernel
theorem w21GeometryArithmetic7045_67 : triRankFastB 66 90 27 27 12 = 313894 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_67_0]
  exact w21GeometryArithmetic7045_67_1

private def cML_w21GeometryArithmetic7045_68 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 142, 153, 163, 172, 180, 187, 193, 198, 202, 205, 207]
private def rIL_w21GeometryArithmetic7045_68 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195]
private theorem cMF_w21GeometryArithmetic7045_68 : cFastB 27 27 12 117 27 27 = 208 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_68 : Nat.sqrt 208 = 14 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_68 : buildCMid 27 27 12 117 (nmin (90 + 1) 27) 0 = cML_w21GeometryArithmetic7045_68 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_68 : buildRInf 5 208 200 1 = rIL_w21GeometryArithmetic7045_68 := by decide +kernel
private theorem w21GeometryArithmetic7045_68_0 : pluckerChunk 90 27 27 12 117 5 14 cML_w21GeometryArithmetic7045_68 rIL_w21GeometryArithmetic7045_68 208 26 118 0 0 = (127722, 1002840) := by decide +kernel
private theorem w21GeometryArithmetic7045_68_1 : pluckerChunk 90 27 27 12 117 5 14 cML_w21GeometryArithmetic7045_68 rIL_w21GeometryArithmetic7045_68 208 26 92 127722 1002840 = (442980, 6781279) := by decide +kernel
private theorem w21GeometryArithmetic7045_68_2 : pluckerChunk 90 27 27 12 117 5 14 cML_w21GeometryArithmetic7045_68 rIL_w21GeometryArithmetic7045_68 208 26 66 442980 6781279 = (620534, 14428633) := by decide +kernel
private theorem w21GeometryArithmetic7045_68_3 : pluckerChunk 90 27 27 12 117 5 14 cML_w21GeometryArithmetic7045_68 rIL_w21GeometryArithmetic7045_68 208 26 40 620534 14428633 = (664260, 17291885) := by decide +kernel
private theorem w21GeometryArithmetic7045_68_4 : pluckerChunk 90 27 27 12 117 5 14 cML_w21GeometryArithmetic7045_68 rIL_w21GeometryArithmetic7045_68 208 26 14 664260 17291885 = (664273, 17293031) := by decide +kernel
private theorem w21GeometryArithmetic7045_68_5 : pluckerChunk 90 27 27 12 117 5 14 cML_w21GeometryArithmetic7045_68 rIL_w21GeometryArithmetic7045_68 208 14 0 664273 17293031 = (664273, 17293031) := by decide +kernel
theorem w21GeometryArithmetic7045_68 : pluckerUGFast 90 27 27 12 117 5 = (664273, 17293031) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_68 root_w21GeometryArithmetic7045_68 cm_w21GeometryArithmetic7045_68 rl_w21GeometryArithmetic7045_68
  rw [show 27 + 117 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_68_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_68_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_68_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_68_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_68_4]
  exact w21GeometryArithmetic7045_68_5

private def cML_w21GeometryArithmetic7045_69 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 142, 153, 163, 172, 180, 187, 193, 198, 202, 205, 207]
private def rIL_w21GeometryArithmetic7045_69 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem cMF_w21GeometryArithmetic7045_69 : cFastB 27 27 12 117 27 27 = 208 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_69 : Nat.sqrt 208 = 14 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_69 : buildCMid 27 27 12 117 (nmin (90 + 1) 27) 0 = cML_w21GeometryArithmetic7045_69 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_69 : buildRInf 12 208 200 1 = rIL_w21GeometryArithmetic7045_69 := by decide +kernel
private theorem w21GeometryArithmetic7045_69_0 : pluckerChunk 90 27 27 12 117 12 14 cML_w21GeometryArithmetic7045_69 rIL_w21GeometryArithmetic7045_69 208 26 118 0 0 = (115619, 1717603) := by decide +kernel
private theorem w21GeometryArithmetic7045_69_1 : pluckerChunk 90 27 27 12 117 12 14 cML_w21GeometryArithmetic7045_69 rIL_w21GeometryArithmetic7045_69 208 26 92 115619 1717603 = (385971, 8878142) := by decide +kernel
private theorem w21GeometryArithmetic7045_69_2 : pluckerChunk 90 27 27 12 117 12 14 cML_w21GeometryArithmetic7045_69 rIL_w21GeometryArithmetic7045_69 208 26 66 385971 8878142 = (516569, 15593005) := by decide +kernel
private theorem w21GeometryArithmetic7045_69_3 : pluckerChunk 90 27 27 12 117 12 14 cML_w21GeometryArithmetic7045_69 rIL_w21GeometryArithmetic7045_69 208 26 40 516569 15593005 = (531141, 16646422) := by decide +kernel
private theorem w21GeometryArithmetic7045_69_4 : pluckerChunk 90 27 27 12 117 12 14 cML_w21GeometryArithmetic7045_69 rIL_w21GeometryArithmetic7045_69 208 26 14 531141 16646422 = (531141, 16646422) := by decide +kernel
private theorem w21GeometryArithmetic7045_69_5 : pluckerChunk 90 27 27 12 117 12 14 cML_w21GeometryArithmetic7045_69 rIL_w21GeometryArithmetic7045_69 208 14 0 531141 16646422 = (531141, 16646422) := by decide +kernel
theorem w21GeometryArithmetic7045_69 : pluckerUGFast 90 27 27 12 117 12 = (531141, 16646422) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_69 root_w21GeometryArithmetic7045_69 cm_w21GeometryArithmetic7045_69 rl_w21GeometryArithmetic7045_69
  rw [show 27 + 117 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_69_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_69_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_69_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_69_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_69_4]
  exact w21GeometryArithmetic7045_69_5

private def cML_w21GeometryArithmetic7045_70 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_w21GeometryArithmetic7045_70 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem cMF_w21GeometryArithmetic7045_70 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_70 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_70 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_w21GeometryArithmetic7045_70 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_70 : buildRInf 5 238 200 1 = rIL_w21GeometryArithmetic7045_70 := by decide +kernel
private theorem w21GeometryArithmetic7045_70_0 : pluckerChunk 98 29 29 13 127 5 15 cML_w21GeometryArithmetic7045_70 rIL_w21GeometryArithmetic7045_70 238 26 130 0 0 = (141554, 1110920) := by decide +kernel
private theorem w21GeometryArithmetic7045_70_1 : pluckerChunk 98 29 29 13 127 5 15 cML_w21GeometryArithmetic7045_70 rIL_w21GeometryArithmetic7045_70 238 26 104 141554 1110920 = (551242, 8045781) := by decide +kernel
private theorem w21GeometryArithmetic7045_70_2 : pluckerChunk 98 29 29 13 127 5 15 cML_w21GeometryArithmetic7045_70 rIL_w21GeometryArithmetic7045_70 238 26 78 551242 8045781 = (810878, 18765776) := by decide +kernel
private theorem w21GeometryArithmetic7045_70_3 : pluckerChunk 98 29 29 13 127 5 15 cML_w21GeometryArithmetic7045_70 rIL_w21GeometryArithmetic7045_70 238 26 52 810878 18765776 = (910506, 25277876) := by decide +kernel
private theorem w21GeometryArithmetic7045_70_4 : pluckerChunk 98 29 29 13 127 5 15 cML_w21GeometryArithmetic7045_70 rIL_w21GeometryArithmetic7045_70 238 26 26 910506 25277876 = (914552, 25624802) := by decide +kernel
private theorem w21GeometryArithmetic7045_70_5 : pluckerChunk 98 29 29 13 127 5 15 cML_w21GeometryArithmetic7045_70 rIL_w21GeometryArithmetic7045_70 238 26 0 914552 25624802 = (914552, 25624802) := by decide +kernel
theorem w21GeometryArithmetic7045_70 : pluckerUGFast 98 29 29 13 127 5 = (914552, 25624802) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_70 root_w21GeometryArithmetic7045_70 cm_w21GeometryArithmetic7045_70 rl_w21GeometryArithmetic7045_70
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_70_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_70_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_70_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_70_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_70_4]
  exact w21GeometryArithmetic7045_70_5

private def cML_w21GeometryArithmetic7045_71 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_w21GeometryArithmetic7045_71 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216]
private theorem cMF_w21GeometryArithmetic7045_71 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_71 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_71 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_w21GeometryArithmetic7045_71 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_71 : buildRInf 15 238 200 1 = rIL_w21GeometryArithmetic7045_71 := by decide +kernel
private theorem w21GeometryArithmetic7045_71_0 : pluckerChunk 98 29 29 13 127 15 15 cML_w21GeometryArithmetic7045_71 rIL_w21GeometryArithmetic7045_71 238 26 130 0 0 = (124264, 2218460) := by decide +kernel
private theorem w21GeometryArithmetic7045_71_1 : pluckerChunk 98 29 29 13 127 15 15 cML_w21GeometryArithmetic7045_71 rIL_w21GeometryArithmetic7045_71 238 26 104 124264 2218460 = (463965, 11797794) := by decide +kernel
private theorem w21GeometryArithmetic7045_71_2 : pluckerChunk 98 29 29 13 127 15 15 cML_w21GeometryArithmetic7045_71 rIL_w21GeometryArithmetic7045_71 238 26 78 463965 11797794 = (648799, 21616369) := by decide +kernel
private theorem w21GeometryArithmetic7045_71_3 : pluckerChunk 98 29 29 13 127 15 15 cML_w21GeometryArithmetic7045_71 rIL_w21GeometryArithmetic7045_71 238 26 52 648799 21616369 = (684753, 24315561) := by decide +kernel
private theorem w21GeometryArithmetic7045_71_4 : pluckerChunk 98 29 29 13 127 15 15 cML_w21GeometryArithmetic7045_71 rIL_w21GeometryArithmetic7045_71 238 26 26 684753 24315561 = (684753, 24315561) := by decide +kernel
private theorem w21GeometryArithmetic7045_71_5 : pluckerChunk 98 29 29 13 127 15 15 cML_w21GeometryArithmetic7045_71 rIL_w21GeometryArithmetic7045_71 238 26 0 684753 24315561 = (684753, 24315561) := by decide +kernel
theorem w21GeometryArithmetic7045_71 : pluckerUGFast 98 29 29 13 127 15 = (684753, 24315561) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_71 root_w21GeometryArithmetic7045_71 cm_w21GeometryArithmetic7045_71 rl_w21GeometryArithmetic7045_71
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_71_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_71_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_71_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_71_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_71_4]
  exact w21GeometryArithmetic7045_71_5

end Koala7000.MiddleBanks

end BundlePiece11

section BundlePiece12

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w21GeometryArithmetic7045_72_0 : triRankChunk 65 26 26 11 70 20 0 = 211865 := by decide +kernel
private theorem w21GeometryArithmetic7045_72_1 : triRankChunk 65 26 26 11 20 0 211865 = 283355 := by decide +kernel
theorem w21GeometryArithmetic7045_72 : triRankFastB 65 89 26 26 11 = 283355 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_72_0]
  exact w21GeometryArithmetic7045_72_1

private def cML_w21GeometryArithmetic7045_73 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w21GeometryArithmetic7045_73 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180]
private theorem cMF_w21GeometryArithmetic7045_73 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_73 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_73 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_w21GeometryArithmetic7045_73 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_73 : buildRInf 5 192 200 1 = rIL_w21GeometryArithmetic7045_73 := by decide +kernel
private theorem w21GeometryArithmetic7045_73_0 : pluckerChunk 89 26 26 11 115 5 13 cML_w21GeometryArithmetic7045_73 rIL_w21GeometryArithmetic7045_73 192 26 115 0 0 = (125765, 988880) := by decide +kernel
private theorem w21GeometryArithmetic7045_73_1 : pluckerChunk 89 26 26 11 115 5 13 cML_w21GeometryArithmetic7045_73 rIL_w21GeometryArithmetic7045_73 192 26 89 125765 988880 = (410113, 6455223) := by decide +kernel
private theorem w21GeometryArithmetic7045_73_2 : pluckerChunk 89 26 26 11 115 5 13 cML_w21GeometryArithmetic7045_73 rIL_w21GeometryArithmetic7045_73 192 26 63 410113 6455223 = (565905, 13328895) := by decide +kernel
private theorem w21GeometryArithmetic7045_73_3 : pluckerChunk 89 26 26 11 115 5 13 cML_w21GeometryArithmetic7045_73 rIL_w21GeometryArithmetic7045_73 192 26 37 565905 13328895 = (600085, 15588519) := by decide +kernel
private theorem w21GeometryArithmetic7045_73_4 : pluckerChunk 89 26 26 11 115 5 13 cML_w21GeometryArithmetic7045_73 rIL_w21GeometryArithmetic7045_73 192 26 11 600085 15588519 = (600085, 15588519) := by decide +kernel
private theorem w21GeometryArithmetic7045_73_5 : pluckerChunk 89 26 26 11 115 5 13 cML_w21GeometryArithmetic7045_73 rIL_w21GeometryArithmetic7045_73 192 11 0 600085 15588519 = (600085, 15588519) := by decide +kernel
theorem w21GeometryArithmetic7045_73 : pluckerUGFast 89 26 26 11 115 5 = (600085, 15588519) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_73 root_w21GeometryArithmetic7045_73 cm_w21GeometryArithmetic7045_73 rl_w21GeometryArithmetic7045_73
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_73_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_73_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_73_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_73_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_73_4]
  exact w21GeometryArithmetic7045_73_5

private def cML_w21GeometryArithmetic7045_74 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w21GeometryArithmetic7045_74 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186]
private theorem cMF_w21GeometryArithmetic7045_74 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_74 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_74 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_w21GeometryArithmetic7045_74 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_74 : buildRInf 12 192 200 1 = rIL_w21GeometryArithmetic7045_74 := by decide +kernel
private theorem w21GeometryArithmetic7045_74_0 : pluckerChunk 89 26 26 11 115 12 13 cML_w21GeometryArithmetic7045_74 rIL_w21GeometryArithmetic7045_74 192 26 115 0 0 = (113683, 1690126) := by decide +kernel
private theorem w21GeometryArithmetic7045_74_1 : pluckerChunk 89 26 26 11 115 12 13 cML_w21GeometryArithmetic7045_74 rIL_w21GeometryArithmetic7045_74 192 26 89 113683 1690126 = (356797, 8334432) := by decide +kernel
private theorem w21GeometryArithmetic7045_74_2 : pluckerChunk 89 26 26 11 115 12 13 cML_w21GeometryArithmetic7045_74 rIL_w21GeometryArithmetic7045_74 192 26 63 356797 8334432 = (470105, 14252052) := by decide +kernel
private theorem w21GeometryArithmetic7045_74_3 : pluckerChunk 89 26 26 11 115 12 13 cML_w21GeometryArithmetic7045_74 rIL_w21GeometryArithmetic7045_74 192 26 37 470105 14252052 = (480526, 15011439) := by decide +kernel
private theorem w21GeometryArithmetic7045_74_4 : pluckerChunk 89 26 26 11 115 12 13 cML_w21GeometryArithmetic7045_74 rIL_w21GeometryArithmetic7045_74 192 26 11 480526 15011439 = (480526, 15011439) := by decide +kernel
private theorem w21GeometryArithmetic7045_74_5 : pluckerChunk 89 26 26 11 115 12 13 cML_w21GeometryArithmetic7045_74 rIL_w21GeometryArithmetic7045_74 192 11 0 480526 15011439 = (480526, 15011439) := by decide +kernel
theorem w21GeometryArithmetic7045_74 : pluckerUGFast 89 26 26 11 115 12 = (480526, 15011439) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_74 root_w21GeometryArithmetic7045_74 cm_w21GeometryArithmetic7045_74 rl_w21GeometryArithmetic7045_74
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_74_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_74_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_74_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_74_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_74_4]
  exact w21GeometryArithmetic7045_74_5

private theorem w21GeometryArithmetic7045_75_0 : triRankChunk 61 24 24 10 70 15 0 = 182655 := by decide +kernel
private theorem w21GeometryArithmetic7045_75_1 : triRankChunk 61 24 24 10 15 0 182655 = 216040 := by decide +kernel
theorem w21GeometryArithmetic7045_75 : triRankFastB 61 84 24 24 10 = 216040 := by
  apply triRankFastB_of_chunk
  rw [show 84 + 1 = 70 + 15 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_75_0]
  exact w21GeometryArithmetic7045_75_1

private def cML_w21GeometryArithmetic7045_76 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w21GeometryArithmetic7045_76 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151]
private theorem cMF_w21GeometryArithmetic7045_76 : cFastB 24 24 10 108 24 24 = 165 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_76 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_76 : buildCMid 24 24 10 108 (nmin (84 + 1) 24) 0 = cML_w21GeometryArithmetic7045_76 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_76 : buildRInf 5 165 200 1 = rIL_w21GeometryArithmetic7045_76 := by decide +kernel
private theorem w21GeometryArithmetic7045_76_0 : pluckerChunk 84 24 24 10 108 5 12 cML_w21GeometryArithmetic7045_76 rIL_w21GeometryArithmetic7045_76 165 26 106 0 0 = (115712, 919150) := by decide +kernel
private theorem w21GeometryArithmetic7045_76_1 : pluckerChunk 84 24 24 10 108 5 12 cML_w21GeometryArithmetic7045_76 rIL_w21GeometryArithmetic7045_76 165 26 80 115712 919150 = (334567, 5517046) := by decide +kernel
private theorem w21GeometryArithmetic7045_76_2 : pluckerChunk 84 24 24 10 108 5 12 cML_w21GeometryArithmetic7045_76 rIL_w21GeometryArithmetic7045_76 165 26 54 334567 5517046 = (442272, 10451976) := by decide +kernel
private theorem w21GeometryArithmetic7045_76_3 : pluckerChunk 84 24 24 10 108 5 12 cML_w21GeometryArithmetic7045_76 rIL_w21GeometryArithmetic7045_76 165 26 28 442272 10451976 = (456002, 11364737) := by decide +kernel
private theorem w21GeometryArithmetic7045_76_4 : pluckerChunk 84 24 24 10 108 5 12 cML_w21GeometryArithmetic7045_76 rIL_w21GeometryArithmetic7045_76 165 26 2 456002 11364737 = (456002, 11364737) := by decide +kernel
private theorem w21GeometryArithmetic7045_76_5 : pluckerChunk 84 24 24 10 108 5 12 cML_w21GeometryArithmetic7045_76 rIL_w21GeometryArithmetic7045_76 165 2 0 456002 11364737 = (456002, 11364737) := by decide +kernel
theorem w21GeometryArithmetic7045_76 : pluckerUGFast 84 24 24 10 108 5 = (456002, 11364737) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_76 root_w21GeometryArithmetic7045_76 cm_w21GeometryArithmetic7045_76 rl_w21GeometryArithmetic7045_76
  rw [show 24 + 108 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_76_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_76_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_76_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_76_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_76_4]
  exact w21GeometryArithmetic7045_76_5

private def cML_w21GeometryArithmetic7045_77 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w21GeometryArithmetic7045_77 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159]
private theorem cMF_w21GeometryArithmetic7045_77 : cFastB 24 24 10 108 24 24 = 165 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_77 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_77 : buildCMid 24 24 10 108 (nmin (84 + 1) 24) 0 = cML_w21GeometryArithmetic7045_77 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_77 : buildRInf 10 165 200 1 = rIL_w21GeometryArithmetic7045_77 := by decide +kernel
private theorem w21GeometryArithmetic7045_77_0 : pluckerChunk 84 24 24 10 108 10 12 cML_w21GeometryArithmetic7045_77 rIL_w21GeometryArithmetic7045_77 165 26 106 0 0 = (107150, 1389375) := by decide +kernel
private theorem w21GeometryArithmetic7045_77_1 : pluckerChunk 84 24 24 10 108 10 12 cML_w21GeometryArithmetic7045_77 rIL_w21GeometryArithmetic7045_77 165 26 80 107150 1389375 = (300082, 6588251) := by decide +kernel
private theorem w21GeometryArithmetic7045_77_2 : pluckerChunk 84 24 24 10 108 10 12 cML_w21GeometryArithmetic7045_77 rIL_w21GeometryArithmetic7045_77 165 26 54 300082 6588251 = (381491, 10778083) := by decide +kernel
private theorem w21GeometryArithmetic7045_77_3 : pluckerChunk 84 24 24 10 108 10 12 cML_w21GeometryArithmetic7045_77 rIL_w21GeometryArithmetic7045_77 165 26 28 381491 10778083 = (385482, 11064408) := by decide +kernel
private theorem w21GeometryArithmetic7045_77_4 : pluckerChunk 84 24 24 10 108 10 12 cML_w21GeometryArithmetic7045_77 rIL_w21GeometryArithmetic7045_77 165 26 2 385482 11064408 = (385482, 11064408) := by decide +kernel
private theorem w21GeometryArithmetic7045_77_5 : pluckerChunk 84 24 24 10 108 10 12 cML_w21GeometryArithmetic7045_77 rIL_w21GeometryArithmetic7045_77 165 2 0 385482 11064408 = (385482, 11064408) := by decide +kernel
theorem w21GeometryArithmetic7045_77 : pluckerUGFast 84 24 24 10 108 10 = (385482, 11064408) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_77 root_w21GeometryArithmetic7045_77 cm_w21GeometryArithmetic7045_77 rl_w21GeometryArithmetic7045_77
  rw [show 24 + 108 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_77_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_77_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_77_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_77_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_77_4]
  exact w21GeometryArithmetic7045_77_5

end Koala7000.MiddleBanks

end BundlePiece12

section BundlePiece13

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w21GeometryArithmetic7045_78_0 : triRankChunk 69 28 28 12 70 25 0 = 238969 := by decide +kernel
private theorem w21GeometryArithmetic7045_78_1 : triRankChunk 69 28 28 12 25 0 238969 = 365153 := by decide +kernel
theorem w21GeometryArithmetic7045_78 : triRankFastB 69 94 28 28 12 = 365153 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_78_0]
  exact w21GeometryArithmetic7045_78_1

private def cML_w21GeometryArithmetic7045_79 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_w21GeometryArithmetic7045_79 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211]
private theorem cMF_w21GeometryArithmetic7045_79 : cFastB 28 28 12 122 28 28 = 221 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_79 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_79 : buildCMid 28 28 12 122 (nmin (94 + 1) 28) 0 = cML_w21GeometryArithmetic7045_79 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_79 : buildRInf 5 221 200 1 = rIL_w21GeometryArithmetic7045_79 := by decide +kernel
private theorem w21GeometryArithmetic7045_79_0 : pluckerChunk 94 28 28 12 122 5 14 cML_w21GeometryArithmetic7045_79 rIL_w21GeometryArithmetic7045_79 221 26 124 0 0 = (134638, 1056880) := by decide +kernel
private theorem w21GeometryArithmetic7045_79_1 : pluckerChunk 94 28 28 12 122 5 14 cML_w21GeometryArithmetic7045_79 rIL_w21GeometryArithmetic7045_79 221 26 98 134638 1056880 = (492697, 7381525) := by decide +kernel
private theorem w21GeometryArithmetic7045_79_2 : pluckerChunk 94 28 28 12 122 5 14 cML_w21GeometryArithmetic7045_79 rIL_w21GeometryArithmetic7045_79 221 26 72 492697 7381525 = (707184, 16448375) := by decide +kernel
private theorem w21GeometryArithmetic7045_79_3 : pluckerChunk 94 28 28 12 122 5 14 cML_w21GeometryArithmetic7045_79 rIL_w21GeometryArithmetic7045_79 221 26 46 707184 16448375 = (775109, 20906777) := by decide +kernel
private theorem w21GeometryArithmetic7045_79_4 : pluckerChunk 94 28 28 12 122 5 14 cML_w21GeometryArithmetic7045_79 rIL_w21GeometryArithmetic7045_79 221 26 20 775109 20906777 = (775855, 20971324) := by decide +kernel
private theorem w21GeometryArithmetic7045_79_5 : pluckerChunk 94 28 28 12 122 5 14 cML_w21GeometryArithmetic7045_79 rIL_w21GeometryArithmetic7045_79 221 20 0 775855 20971324 = (775855, 20971324) := by decide +kernel
theorem w21GeometryArithmetic7045_79 : pluckerUGFast 94 28 28 12 122 5 = (775855, 20971324) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_79 root_w21GeometryArithmetic7045_79 cm_w21GeometryArithmetic7045_79 rl_w21GeometryArithmetic7045_79
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_79_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_79_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_79_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_79_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_79_4]
  exact w21GeometryArithmetic7045_79_5

private def cML_w21GeometryArithmetic7045_80 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_w21GeometryArithmetic7045_80 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216]
private theorem cMF_w21GeometryArithmetic7045_80 : cFastB 28 28 12 122 28 28 = 221 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_80 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_80 : buildCMid 28 28 12 122 (nmin (94 + 1) 28) 0 = cML_w21GeometryArithmetic7045_80 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_80 : buildRInf 15 221 200 1 = rIL_w21GeometryArithmetic7045_80 := by decide +kernel
private theorem w21GeometryArithmetic7045_80_0 : pluckerChunk 94 28 28 12 122 15 14 cML_w21GeometryArithmetic7045_80 rIL_w21GeometryArithmetic7045_80 221 26 124 0 0 = (117348, 2095260) := by decide +kernel
private theorem w21GeometryArithmetic7045_80_1 : pluckerChunk 94 28 28 12 122 15 14 cML_w21GeometryArithmetic7045_80 rIL_w21GeometryArithmetic7045_80 221 26 98 117348 2095260 = (410286, 10551890) := by decide +kernel
private theorem w21GeometryArithmetic7045_80_2 : pluckerChunk 94 28 28 12 122 15 14 cML_w21GeometryArithmetic7045_80 rIL_w21GeometryArithmetic7045_80 221 26 72 410286 10551890 = (556445, 18411247) := by decide +kernel
private theorem w21GeometryArithmetic7045_80_3 : pluckerChunk 94 28 28 12 122 15 14 cML_w21GeometryArithmetic7045_80 rIL_w21GeometryArithmetic7045_80 221 26 46 556445 18411247 = (575336, 19826508) := by decide +kernel
private theorem w21GeometryArithmetic7045_80_4 : pluckerChunk 94 28 28 12 122 15 14 cML_w21GeometryArithmetic7045_80 rIL_w21GeometryArithmetic7045_80 221 26 20 575336 19826508 = (575336, 19826508) := by decide +kernel
private theorem w21GeometryArithmetic7045_80_5 : pluckerChunk 94 28 28 12 122 15 14 cML_w21GeometryArithmetic7045_80 rIL_w21GeometryArithmetic7045_80 221 20 0 575336 19826508 = (575336, 19826508) := by decide +kernel
theorem w21GeometryArithmetic7045_80 : pluckerUGFast 94 28 28 12 122 15 = (575336, 19826508) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_80 root_w21GeometryArithmetic7045_80 cm_w21GeometryArithmetic7045_80 rl_w21GeometryArithmetic7045_80
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_80_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_80_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_80_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_80_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_80_4]
  exact w21GeometryArithmetic7045_80_5

private def cML_w21GeometryArithmetic7045_81 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w21GeometryArithmetic7045_81 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189]
private theorem cMF_w21GeometryArithmetic7045_81 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_81 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_81 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_w21GeometryArithmetic7045_81 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_81 : buildRInf 13 192 200 1 = rIL_w21GeometryArithmetic7045_81 := by decide +kernel
private theorem w21GeometryArithmetic7045_81_0 : pluckerChunk 89 26 26 11 115 13 13 cML_w21GeometryArithmetic7045_81 rIL_w21GeometryArithmetic7045_81 192 26 115 0 0 = (111957, 1776496) := by decide +kernel
private theorem w21GeometryArithmetic7045_81_1 : pluckerChunk 89 26 26 11 115 13 13 cML_w21GeometryArithmetic7045_81 rIL_w21GeometryArithmetic7045_81 192 26 89 111957 1776496 = (349933, 8520819) := by decide +kernel
private theorem w21GeometryArithmetic7045_81_2 : pluckerChunk 89 26 26 11 115 13 13 cML_w21GeometryArithmetic7045_81 rIL_w21GeometryArithmetic7045_81 192 26 63 349933 8520819 = (458094, 14271260) := by decide +kernel
private theorem w21GeometryArithmetic7045_81_3 : pluckerChunk 89 26 26 11 115 13 13 cML_w21GeometryArithmetic7045_81 rIL_w21GeometryArithmetic7045_81 192 26 37 458094 14271260 = (466668, 14903505) := by decide +kernel
private theorem w21GeometryArithmetic7045_81_4 : pluckerChunk 89 26 26 11 115 13 13 cML_w21GeometryArithmetic7045_81 rIL_w21GeometryArithmetic7045_81 192 26 11 466668 14903505 = (466668, 14903505) := by decide +kernel
private theorem w21GeometryArithmetic7045_81_5 : pluckerChunk 89 26 26 11 115 13 13 cML_w21GeometryArithmetic7045_81 rIL_w21GeometryArithmetic7045_81 192 11 0 466668 14903505 = (466668, 14903505) := by decide +kernel
theorem w21GeometryArithmetic7045_81 : pluckerUGFast 89 26 26 11 115 13 = (466668, 14903505) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_81 root_w21GeometryArithmetic7045_81 cm_w21GeometryArithmetic7045_81 rl_w21GeometryArithmetic7045_81
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_81_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_81_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_81_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_81_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_81_4]
  exact w21GeometryArithmetic7045_81_5

private theorem w21GeometryArithmetic7045_82_0 : triRankChunk 63 25 25 11 70 17 0 = 202853 := by decide +kernel
private theorem w21GeometryArithmetic7045_82_1 : triRankChunk 63 25 25 11 17 0 202853 = 250403 := by decide +kernel
theorem w21GeometryArithmetic7045_82 : triRankFastB 63 86 25 25 11 = 250403 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_82_0]
  exact w21GeometryArithmetic7045_82_1

private def cML_w21GeometryArithmetic7045_83 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w21GeometryArithmetic7045_83 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_w21GeometryArithmetic7045_83 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_83 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_83 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_w21GeometryArithmetic7045_83 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_83 : buildRInf 4 180 200 1 = rIL_w21GeometryArithmetic7045_83 := by decide +kernel
private theorem w21GeometryArithmetic7045_83_0 : pluckerChunk 86 25 25 11 111 4 13 cML_w21GeometryArithmetic7045_83 rIL_w21GeometryArithmetic7045_83 180 26 110 0 0 = (122313, 839557) := by decide +kernel
private theorem w21GeometryArithmetic7045_83_1 : pluckerChunk 86 25 25 11 111 4 13 cML_w21GeometryArithmetic7045_83 rIL_w21GeometryArithmetic7045_83 180 26 84 122313 839557 = (379888, 5629208) := by decide +kernel
private theorem w21GeometryArithmetic7045_83_2 : pluckerChunk 86 25 25 11 111 4 13 cML_w21GeometryArithmetic7045_83 rIL_w21GeometryArithmetic7045_83 180 26 58 379888 5629208 = (517038, 11575278) := by decide +kernel
private theorem w21GeometryArithmetic7045_83_3 : pluckerChunk 86 25 25 11 111 4 13 cML_w21GeometryArithmetic7045_83 rIL_w21GeometryArithmetic7045_83 180 26 32 517038 11575278 = (543258, 13275384) := by decide +kernel
private theorem w21GeometryArithmetic7045_83_4 : pluckerChunk 86 25 25 11 111 4 13 cML_w21GeometryArithmetic7045_83 rIL_w21GeometryArithmetic7045_83 180 26 6 543258 13275384 = (543258, 13275384) := by decide +kernel
private theorem w21GeometryArithmetic7045_83_5 : pluckerChunk 86 25 25 11 111 4 13 cML_w21GeometryArithmetic7045_83 rIL_w21GeometryArithmetic7045_83 180 6 0 543258 13275384 = (543258, 13275384) := by decide +kernel
theorem w21GeometryArithmetic7045_83 : pluckerUGFast 86 25 25 11 111 4 = (543258, 13275384) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_83 root_w21GeometryArithmetic7045_83 cm_w21GeometryArithmetic7045_83 rl_w21GeometryArithmetic7045_83
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_83_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_83_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_83_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_83_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_83_4]
  exact w21GeometryArithmetic7045_83_5

end Koala7000.MiddleBanks

end BundlePiece13

section BundlePiece14

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w21GeometryArithmetic7045_84 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w21GeometryArithmetic7045_84 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166]
private theorem cMF_w21GeometryArithmetic7045_84 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_84 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_84 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_w21GeometryArithmetic7045_84 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_84 : buildRInf 12 180 200 1 = rIL_w21GeometryArithmetic7045_84 := by decide +kernel
private theorem w21GeometryArithmetic7045_84_0 : pluckerChunk 86 25 25 11 111 12 13 cML_w21GeometryArithmetic7045_84 rIL_w21GeometryArithmetic7045_84 180 26 110 0 0 = (108505, 1613365) := by decide +kernel
private theorem w21GeometryArithmetic7045_84_1 : pluckerChunk 86 25 25 11 111 12 13 cML_w21GeometryArithmetic7045_84 rIL_w21GeometryArithmetic7045_84 180 26 84 108505 1613365 = (320723, 7575928) := by decide +kernel
private theorem w21GeometryArithmetic7045_84_2 : pluckerChunk 86 25 25 11 111 12 13 cML_w21GeometryArithmetic7045_84 rIL_w21GeometryArithmetic7045_84 180 26 58 320723 7575928 = (411271, 12345914) := by decide +kernel
private theorem w21GeometryArithmetic7045_84_3 : pluckerChunk 86 25 25 11 111 12 13 cML_w21GeometryArithmetic7045_84 rIL_w21GeometryArithmetic7045_84 180 26 32 411271 12345914 = (416090, 12697980) := by decide +kernel
private theorem w21GeometryArithmetic7045_84_4 : pluckerChunk 86 25 25 11 111 12 13 cML_w21GeometryArithmetic7045_84 rIL_w21GeometryArithmetic7045_84 180 26 6 416090 12697980 = (416090, 12697980) := by decide +kernel
private theorem w21GeometryArithmetic7045_84_5 : pluckerChunk 86 25 25 11 111 12 13 cML_w21GeometryArithmetic7045_84 rIL_w21GeometryArithmetic7045_84 180 6 0 416090 12697980 = (416090, 12697980) := by decide +kernel
theorem w21GeometryArithmetic7045_84 : pluckerUGFast 86 25 25 11 111 12 = (416090, 12697980) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_84 root_w21GeometryArithmetic7045_84 cm_w21GeometryArithmetic7045_84 rl_w21GeometryArithmetic7045_84
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_84_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_84_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_84_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_84_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_84_4]
  exact w21GeometryArithmetic7045_84_5

private def cML_w21GeometryArithmetic7045_85 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_w21GeometryArithmetic7045_85 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217]
private theorem cMF_w21GeometryArithmetic7045_85 : cFastB 28 28 12 122 28 28 = 221 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_85 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_85 : buildCMid 28 28 12 122 (nmin (94 + 1) 28) 0 = cML_w21GeometryArithmetic7045_85 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_85 : buildRInf 16 221 200 1 = rIL_w21GeometryArithmetic7045_85 := by decide +kernel
private theorem w21GeometryArithmetic7045_85_0 : pluckerChunk 94 28 28 12 122 16 14 cML_w21GeometryArithmetic7045_85 rIL_w21GeometryArithmetic7045_85 221 26 124 0 0 = (115619, 2180079) := by decide +kernel
private theorem w21GeometryArithmetic7045_85_1 : pluckerChunk 94 28 28 12 122 16 14 cML_w21GeometryArithmetic7045_85 rIL_w21GeometryArithmetic7045_85 221 26 98 115619 2180079 = (402827, 10754818) := by decide +kernel
private theorem w21GeometryArithmetic7045_85_2 : pluckerChunk 94 28 28 12 122 16 14 cML_w21GeometryArithmetic7045_85 rIL_w21GeometryArithmetic7045_85 221 26 72 402827 10754818 = (543214, 18434614) := by decide +kernel
private theorem w21GeometryArithmetic7045_85_3 : pluckerChunk 94 28 28 12 122 16 14 cML_w21GeometryArithmetic7045_85 rIL_w21GeometryArithmetic7045_85 221 26 46 543214 18434614 = (559450, 19664113) := by decide +kernel
private theorem w21GeometryArithmetic7045_85_4 : pluckerChunk 94 28 28 12 122 16 14 cML_w21GeometryArithmetic7045_85 rIL_w21GeometryArithmetic7045_85 221 26 20 559450 19664113 = (559450, 19664113) := by decide +kernel
private theorem w21GeometryArithmetic7045_85_5 : pluckerChunk 94 28 28 12 122 16 14 cML_w21GeometryArithmetic7045_85 rIL_w21GeometryArithmetic7045_85 221 20 0 559450 19664113 = (559450, 19664113) := by decide +kernel
theorem w21GeometryArithmetic7045_85 : pluckerUGFast 94 28 28 12 122 16 = (559450, 19664113) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_85 root_w21GeometryArithmetic7045_85 cm_w21GeometryArithmetic7045_85 rl_w21GeometryArithmetic7045_85
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_85_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_85_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_85_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_85_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_85_4]
  exact w21GeometryArithmetic7045_85_5

private theorem w21GeometryArithmetic7045_86_0 : triRankChunk 66 26 26 11 70 21 0 = 212775 := by decide +kernel
private theorem w21GeometryArithmetic7045_86_1 : triRankChunk 66 26 26 11 21 0 212775 = 293531 := by decide +kernel
theorem w21GeometryArithmetic7045_86 : triRankFastB 66 90 26 26 11 = 293531 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_86_0]
  exact w21GeometryArithmetic7045_86_1

private def cML_w21GeometryArithmetic7045_87 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w21GeometryArithmetic7045_87 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180]
private theorem cMF_w21GeometryArithmetic7045_87 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_87 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_87 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_w21GeometryArithmetic7045_87 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_87 : buildRInf 5 192 200 1 = rIL_w21GeometryArithmetic7045_87 := by decide +kernel
private theorem w21GeometryArithmetic7045_87_0 : pluckerChunk 90 26 26 11 116 5 13 cML_w21GeometryArithmetic7045_87 rIL_w21GeometryArithmetic7045_87 192 26 116 0 0 = (127491, 1002385) := by decide +kernel
private theorem w21GeometryArithmetic7045_87_1 : pluckerChunk 90 26 26 11 116 5 13 cML_w21GeometryArithmetic7045_87 rIL_w21GeometryArithmetic7045_87 192 26 90 127491 1002385 = (416831, 6568764) := by decide +kernel
private theorem w21GeometryArithmetic7045_87_2 : pluckerChunk 90 26 26 11 116 5 13 cML_w21GeometryArithmetic7045_87 rIL_w21GeometryArithmetic7045_87 192 26 64 416831 6568764 = (577615, 13671028) := by decide +kernel
private theorem w21GeometryArithmetic7045_87_3 : pluckerChunk 90 26 26 11 116 5 13 cML_w21GeometryArithmetic7045_87 rIL_w21GeometryArithmetic7045_87 192 26 38 577615 13671028 = (615387, 16178596) := by decide +kernel
private theorem w21GeometryArithmetic7045_87_4 : pluckerChunk 90 26 26 11 116 5 13 cML_w21GeometryArithmetic7045_87 rIL_w21GeometryArithmetic7045_87 192 26 12 615387 16178596 = (615387, 16178596) := by decide +kernel
private theorem w21GeometryArithmetic7045_87_5 : pluckerChunk 90 26 26 11 116 5 13 cML_w21GeometryArithmetic7045_87 rIL_w21GeometryArithmetic7045_87 192 12 0 615387 16178596 = (615387, 16178596) := by decide +kernel
theorem w21GeometryArithmetic7045_87 : pluckerUGFast 90 26 26 11 116 5 = (615387, 16178596) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_87 root_w21GeometryArithmetic7045_87 cm_w21GeometryArithmetic7045_87 rl_w21GeometryArithmetic7045_87
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_87_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_87_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_87_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_87_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_87_4]
  exact w21GeometryArithmetic7045_87_5

private def cML_w21GeometryArithmetic7045_88 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w21GeometryArithmetic7045_88 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191]
private theorem cMF_w21GeometryArithmetic7045_88 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_88 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_88 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_w21GeometryArithmetic7045_88 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_88 : buildRInf 14 192 200 1 = rIL_w21GeometryArithmetic7045_88 := by decide +kernel
private theorem w21GeometryArithmetic7045_88_0 : pluckerChunk 90 26 26 11 116 14 13 cML_w21GeometryArithmetic7045_88 rIL_w21GeometryArithmetic7045_88 192 26 116 0 0 = (111957, 1888453) := by decide +kernel
private theorem w21GeometryArithmetic7045_88_1 : pluckerChunk 90 26 26 11 116 14 13 cML_w21GeometryArithmetic7045_88 rIL_w21GeometryArithmetic7045_88 192 26 90 111957 1888453 = (349859, 8872331) := by decide +kernel
private theorem w21GeometryArithmetic7045_88_2 : pluckerChunk 90 26 26 11 116 14 13 cML_w21GeometryArithmetic7045_88 rIL_w21GeometryArithmetic7045_88 192 26 64 349859 8872331 = (457942, 14728645) := by decide +kernel
private theorem w21GeometryArithmetic7045_88_3 : pluckerChunk 90 26 26 11 116 14 13 cML_w21GeometryArithmetic7045_88 rIL_w21GeometryArithmetic7045_88 192 26 38 457942 14728645 = (466475, 15366545) := by decide +kernel
private theorem w21GeometryArithmetic7045_88_4 : pluckerChunk 90 26 26 11 116 14 13 cML_w21GeometryArithmetic7045_88 rIL_w21GeometryArithmetic7045_88 192 26 12 466475 15366545 = (466475, 15366545) := by decide +kernel
private theorem w21GeometryArithmetic7045_88_5 : pluckerChunk 90 26 26 11 116 14 13 cML_w21GeometryArithmetic7045_88 rIL_w21GeometryArithmetic7045_88 192 12 0 466475 15366545 = (466475, 15366545) := by decide +kernel
theorem w21GeometryArithmetic7045_88 : pluckerUGFast 90 26 26 11 116 14 = (466475, 15366545) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_88 root_w21GeometryArithmetic7045_88 cm_w21GeometryArithmetic7045_88 rl_w21GeometryArithmetic7045_88
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_88_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_88_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_88_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_88_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_88_4]
  exact w21GeometryArithmetic7045_88_5

private theorem w21GeometryArithmetic7045_89_0 : triRankChunk 63 25 25 12 70 17 0 = 205172 := by decide +kernel
private theorem w21GeometryArithmetic7045_89_1 : triRankChunk 63 25 25 12 17 0 205172 = 253161 := by decide +kernel
theorem w21GeometryArithmetic7045_89 : triRankFastB 63 86 25 25 12 = 253161 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_89_0]
  exact w21GeometryArithmetic7045_89_1

end Koala7000.MiddleBanks

end BundlePiece14

section BundlePiece15

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w21GeometryArithmetic7045_90 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 116, 127, 137, 146, 154, 161, 167, 172, 176, 179, 181]
private def rIL_w21GeometryArithmetic7045_90 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem cMF_w21GeometryArithmetic7045_90 : cFastB 25 25 12 111 25 25 = 182 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_90 : Nat.sqrt 182 = 13 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_90 : buildCMid 25 25 12 111 (nmin (86 + 1) 25) 0 = cML_w21GeometryArithmetic7045_90 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_90 : buildRInf 4 182 200 1 = rIL_w21GeometryArithmetic7045_90 := by decide +kernel
private theorem w21GeometryArithmetic7045_90_0 : pluckerChunk 86 25 25 12 111 4 13 cML_w21GeometryArithmetic7045_90 rIL_w21GeometryArithmetic7045_90 182 26 110 0 0 = (122535, 839775) := by decide +kernel
private theorem w21GeometryArithmetic7045_90_1 : pluckerChunk 86 25 25 12 111 4 13 cML_w21GeometryArithmetic7045_90 rIL_w21GeometryArithmetic7045_90 182 26 84 122535 839775 = (383368, 5667179) := by decide +kernel
private theorem w21GeometryArithmetic7045_90_2 : pluckerChunk 86 25 25 12 111 4 13 cML_w21GeometryArithmetic7045_90 rIL_w21GeometryArithmetic7045_90 182 26 58 383368 5667179 = (522468, 11684138) := by decide +kernel
private theorem w21GeometryArithmetic7045_90_3 : pluckerChunk 86 25 25 12 111 4 13 cML_w21GeometryArithmetic7045_90 rIL_w21GeometryArithmetic7045_90 182 26 32 522468 11684138 = (549288, 13420609) := by decide +kernel
private theorem w21GeometryArithmetic7045_90_4 : pluckerChunk 86 25 25 12 111 4 13 cML_w21GeometryArithmetic7045_90 rIL_w21GeometryArithmetic7045_90 182 26 6 549288 13420609 = (549288, 13420609) := by decide +kernel
private theorem w21GeometryArithmetic7045_90_5 : pluckerChunk 86 25 25 12 111 4 13 cML_w21GeometryArithmetic7045_90 rIL_w21GeometryArithmetic7045_90 182 6 0 549288 13420609 = (549288, 13420609) := by decide +kernel
theorem w21GeometryArithmetic7045_90 : pluckerUGFast 86 25 25 12 111 4 = (549288, 13420609) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_90 root_w21GeometryArithmetic7045_90 cm_w21GeometryArithmetic7045_90 rl_w21GeometryArithmetic7045_90
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_90_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_90_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_90_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_90_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_90_4]
  exact w21GeometryArithmetic7045_90_5

private def cML_w21GeometryArithmetic7045_91 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 116, 127, 137, 146, 154, 161, 167, 172, 176, 179, 181]
private def rIL_w21GeometryArithmetic7045_91 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168]
private theorem cMF_w21GeometryArithmetic7045_91 : cFastB 25 25 12 111 25 25 = 182 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_91 : Nat.sqrt 182 = 13 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_91 : buildCMid 25 25 12 111 (nmin (86 + 1) 25) 0 = cML_w21GeometryArithmetic7045_91 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_91 : buildRInf 13 182 200 1 = rIL_w21GeometryArithmetic7045_91 := by decide +kernel
private theorem w21GeometryArithmetic7045_91_0 : pluckerChunk 86 25 25 12 111 13 13 cML_w21GeometryArithmetic7045_91 rIL_w21GeometryArithmetic7045_91 182 26 110 0 0 = (106974, 1696512) := by decide +kernel
private theorem w21GeometryArithmetic7045_91_1 : pluckerChunk 86 25 25 12 111 13 13 cML_w21GeometryArithmetic7045_91 rIL_w21GeometryArithmetic7045_91 182 26 84 106974 1696512 = (317010, 7793613) := by decide +kernel
private theorem w21GeometryArithmetic7045_91_2 : pluckerChunk 86 25 25 12 111 13 13 cML_w21GeometryArithmetic7045_91 rIL_w21GeometryArithmetic7045_91 182 26 58 317010 7793613 = (404045, 12450247) := by decide +kernel
private theorem w21GeometryArithmetic7045_91_3 : pluckerChunk 86 25 25 12 111 13 13 cML_w21GeometryArithmetic7045_91 rIL_w21GeometryArithmetic7045_91 182 26 32 404045 12450247 = (407870, 12732834) := by decide +kernel
private theorem w21GeometryArithmetic7045_91_4 : pluckerChunk 86 25 25 12 111 13 13 cML_w21GeometryArithmetic7045_91 rIL_w21GeometryArithmetic7045_91 182 26 6 407870 12732834 = (407870, 12732834) := by decide +kernel
private theorem w21GeometryArithmetic7045_91_5 : pluckerChunk 86 25 25 12 111 13 13 cML_w21GeometryArithmetic7045_91 rIL_w21GeometryArithmetic7045_91 182 6 0 407870 12732834 = (407870, 12732834) := by decide +kernel
theorem w21GeometryArithmetic7045_91 : pluckerUGFast 86 25 25 12 111 13 = (407870, 12732834) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_91 root_w21GeometryArithmetic7045_91 cm_w21GeometryArithmetic7045_91 rl_w21GeometryArithmetic7045_91
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_91_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_91_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_91_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_91_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_91_4]
  exact w21GeometryArithmetic7045_91_5

private def cML_w21GeometryArithmetic7045_92 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w21GeometryArithmetic7045_92 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168]
private theorem cMF_w21GeometryArithmetic7045_92 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_92 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_92 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_w21GeometryArithmetic7045_92 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_92 : buildRInf 13 180 200 1 = rIL_w21GeometryArithmetic7045_92 := by decide +kernel
private theorem w21GeometryArithmetic7045_92_0 : pluckerChunk 86 25 25 11 111 13 13 cML_w21GeometryArithmetic7045_92 rIL_w21GeometryArithmetic7045_92 180 26 110 0 0 = (106779, 1694557) := by decide +kernel
private theorem w21GeometryArithmetic7045_92_1 : pluckerChunk 86 25 25 11 111 13 13 cML_w21GeometryArithmetic7045_92 rIL_w21GeometryArithmetic7045_92 180 26 84 106779 1694557 = (314239, 7729673) := by decide +kernel
private theorem w21GeometryArithmetic7045_92_2 : pluckerChunk 86 25 25 11 111 13 13 cML_w21GeometryArithmetic7045_92 rIL_w21GeometryArithmetic7045_92 180 26 58 314239 7729673 = (400052, 12326258) := by decide +kernel
private theorem w21GeometryArithmetic7045_92_3 : pluckerChunk 86 25 25 11 111 13 13 cML_w21GeometryArithmetic7045_92 rIL_w21GeometryArithmetic7045_92 180 26 32 400052 12326258 = (403767, 12601065) := by decide +kernel
private theorem w21GeometryArithmetic7045_92_4 : pluckerChunk 86 25 25 11 111 13 13 cML_w21GeometryArithmetic7045_92 rIL_w21GeometryArithmetic7045_92 180 26 6 403767 12601065 = (403767, 12601065) := by decide +kernel
private theorem w21GeometryArithmetic7045_92_5 : pluckerChunk 86 25 25 11 111 13 13 cML_w21GeometryArithmetic7045_92 rIL_w21GeometryArithmetic7045_92 180 6 0 403767 12601065 = (403767, 12601065) := by decide +kernel
theorem w21GeometryArithmetic7045_92 : pluckerUGFast 86 25 25 11 111 13 = (403767, 12601065) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_92 root_w21GeometryArithmetic7045_92 cm_w21GeometryArithmetic7045_92 rl_w21GeometryArithmetic7045_92
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_92_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_92_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_92_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_92_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_92_4]
  exact w21GeometryArithmetic7045_92_5

private theorem w21GeometryArithmetic7045_93_0 : triRankChunk 61 24 24 10 70 14 0 = 187824 := by decide +kernel
private theorem w21GeometryArithmetic7045_93_1 : triRankChunk 61 24 24 10 14 0 187824 = 216039 := by decide +kernel
theorem w21GeometryArithmetic7045_93 : triRankFastB 61 83 24 24 10 = 216039 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_93_0]
  exact w21GeometryArithmetic7045_93_1

private def cML_w21GeometryArithmetic7045_94 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w21GeometryArithmetic7045_94 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152]
private theorem cMF_w21GeometryArithmetic7045_94 : cFastB 24 24 10 107 24 24 = 165 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_94 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_94 : buildCMid 24 24 10 107 (nmin (83 + 1) 24) 0 = cML_w21GeometryArithmetic7045_94 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_94 : buildRInf 4 165 200 1 = rIL_w21GeometryArithmetic7045_94 := by decide +kernel
private theorem w21GeometryArithmetic7045_94_0 : pluckerChunk 83 24 24 10 107 4 12 cML_w21GeometryArithmetic7045_94 rIL_w21GeometryArithmetic7045_94 165 26 105 0 0 = (115723, 802822) := by decide +kernel
private theorem w21GeometryArithmetic7045_94_1 : pluckerChunk 83 24 24 10 107 4 12 cML_w21GeometryArithmetic7045_94 rIL_w21GeometryArithmetic7045_94 165 26 79 115723 802822 = (336608, 5121620) := by decide +kernel
private theorem w21GeometryArithmetic7045_94_2 : pluckerChunk 83 24 24 10 107 4 12 cML_w21GeometryArithmetic7045_94 rIL_w21GeometryArithmetic7045_94 165 26 53 336608 5121620 = (446679, 9993123) := by decide +kernel
private theorem w21GeometryArithmetic7045_94_3 : pluckerChunk 83 24 24 10 107 4 12 cML_w21GeometryArithmetic7045_94 rIL_w21GeometryArithmetic7045_94 165 26 27 446679 9993123 = (461774, 10974124) := by decide +kernel
private theorem w21GeometryArithmetic7045_94_4 : pluckerChunk 83 24 24 10 107 4 12 cML_w21GeometryArithmetic7045_94 rIL_w21GeometryArithmetic7045_94 165 26 1 461774 10974124 = (461774, 10974124) := by decide +kernel
private theorem w21GeometryArithmetic7045_94_5 : pluckerChunk 83 24 24 10 107 4 12 cML_w21GeometryArithmetic7045_94 rIL_w21GeometryArithmetic7045_94 165 1 0 461774 10974124 = (461774, 10974124) := by decide +kernel
theorem w21GeometryArithmetic7045_94 : pluckerUGFast 83 24 24 10 107 4 = (461774, 10974124) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_94 root_w21GeometryArithmetic7045_94 cm_w21GeometryArithmetic7045_94 rl_w21GeometryArithmetic7045_94
  rw [show 24 + 107 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_94_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_94_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_94_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_94_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_94_4]
  exact w21GeometryArithmetic7045_94_5

private def cML_w21GeometryArithmetic7045_95 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w21GeometryArithmetic7045_95 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146]
private theorem cMF_w21GeometryArithmetic7045_95 : cFastB 24 24 10 107 24 24 = 165 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_95 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_95 : buildCMid 24 24 10 107 (nmin (83 + 1) 24) 0 = cML_w21GeometryArithmetic7045_95 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_95 : buildRInf 12 165 200 1 = rIL_w21GeometryArithmetic7045_95 := by decide +kernel
private theorem w21GeometryArithmetic7045_95_0 : pluckerChunk 83 24 24 10 107 12 12 cML_w21GeometryArithmetic7045_95 rIL_w21GeometryArithmetic7045_95 165 26 105 0 0 = (102028, 1527609) := by decide +kernel
private theorem w21GeometryArithmetic7045_95_1 : pluckerChunk 83 24 24 10 107 12 12 cML_w21GeometryArithmetic7045_95 rIL_w21GeometryArithmetic7045_95 165 26 79 102028 1527609 = (281703, 6732036) := by decide +kernel
private theorem w21GeometryArithmetic7045_95_2 : pluckerChunk 83 24 24 10 107 12 12 cML_w21GeometryArithmetic7045_95 rIL_w21GeometryArithmetic7045_95 165 26 53 281703 6732036 = (349986, 10358133) := by decide +kernel
private theorem w21GeometryArithmetic7045_95_3 : pluckerChunk 83 24 24 10 107 12 12 cML_w21GeometryArithmetic7045_95 rIL_w21GeometryArithmetic7045_95 165 26 27 349986 10358133 = (351523, 10471347) := by decide +kernel
private theorem w21GeometryArithmetic7045_95_4 : pluckerChunk 83 24 24 10 107 12 12 cML_w21GeometryArithmetic7045_95 rIL_w21GeometryArithmetic7045_95 165 26 1 351523 10471347 = (351523, 10471347) := by decide +kernel
private theorem w21GeometryArithmetic7045_95_5 : pluckerChunk 83 24 24 10 107 12 12 cML_w21GeometryArithmetic7045_95 rIL_w21GeometryArithmetic7045_95 165 1 0 351523 10471347 = (351523, 10471347) := by decide +kernel
theorem w21GeometryArithmetic7045_95 : pluckerUGFast 83 24 24 10 107 12 = (351523, 10471347) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_95 root_w21GeometryArithmetic7045_95 cm_w21GeometryArithmetic7045_95 rl_w21GeometryArithmetic7045_95
  rw [show 24 + 107 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_95_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_95_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_95_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_95_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_95_4]
  exact w21GeometryArithmetic7045_95_5

end Koala7000.MiddleBanks

end BundlePiece15

section BundlePiece16

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w21GeometryArithmetic7045_96 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w21GeometryArithmetic7045_96 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem cMF_w21GeometryArithmetic7045_96 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_96 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_96 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_w21GeometryArithmetic7045_96 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_96 : buildRInf 4 192 200 1 = rIL_w21GeometryArithmetic7045_96 := by decide +kernel
private theorem w21GeometryArithmetic7045_96_0 : pluckerChunk 90 26 26 11 116 4 13 cML_w21GeometryArithmetic7045_96 rIL_w21GeometryArithmetic7045_96 192 26 116 0 0 = (129217, 886673) := by decide +kernel
private theorem w21GeometryArithmetic7045_96_1 : pluckerChunk 90 26 26 11 116 4 13 cML_w21GeometryArithmetic7045_96 rIL_w21GeometryArithmetic7045_96 192 26 90 129217 886673 = (425857, 6172002) := by decide +kernel
private theorem w21GeometryArithmetic7045_96_2 : pluckerChunk 90 26 26 11 116 4 13 cML_w21GeometryArithmetic7045_96 rIL_w21GeometryArithmetic7045_96 192 26 64 425857 6172002 = (594675, 13362224) := by decide +kernel
private theorem w21GeometryArithmetic7045_96_3 : pluckerChunk 90 26 26 11 116 4 13 cML_w21GeometryArithmetic7045_96 rIL_w21GeometryArithmetic7045_96 192 26 38 594675 13362224 = (638897, 16243544) := by decide +kernel
private theorem w21GeometryArithmetic7045_96_4 : pluckerChunk 90 26 26 11 116 4 13 cML_w21GeometryArithmetic7045_96 rIL_w21GeometryArithmetic7045_96 192 26 12 638897 16243544 = (638947, 16247891) := by decide +kernel
private theorem w21GeometryArithmetic7045_96_5 : pluckerChunk 90 26 26 11 116 4 13 cML_w21GeometryArithmetic7045_96 rIL_w21GeometryArithmetic7045_96 192 12 0 638947 16247891 = (638947, 16247891) := by decide +kernel
theorem w21GeometryArithmetic7045_96 : pluckerUGFast 90 26 26 11 116 4 = (638947, 16247891) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_96 root_w21GeometryArithmetic7045_96 cm_w21GeometryArithmetic7045_96 rl_w21GeometryArithmetic7045_96
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_96_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_96_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_96_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_96_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_96_4]
  exact w21GeometryArithmetic7045_96_5

private def cML_w21GeometryArithmetic7045_97 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w21GeometryArithmetic7045_97 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w21GeometryArithmetic7045_97 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_97 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_97 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_w21GeometryArithmetic7045_97 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_97 : buildRInf 15 192 200 1 = rIL_w21GeometryArithmetic7045_97 := by decide +kernel
private theorem w21GeometryArithmetic7045_97_0 : pluckerChunk 90 26 26 11 116 15 13 cML_w21GeometryArithmetic7045_97 rIL_w21GeometryArithmetic7045_97 192 26 116 0 0 = (110231, 1969645) := by decide +kernel
private theorem w21GeometryArithmetic7045_97_1 : pluckerChunk 90 26 26 11 116 15 13 cML_w21GeometryArithmetic7045_97 rIL_w21GeometryArithmetic7045_97 192 26 90 110231 1969645 = (343116, 9035459) := by decide +kernel
private theorem w21GeometryArithmetic7045_97_2 : pluckerChunk 90 26 26 11 116 15 13 cML_w21GeometryArithmetic7045_97 rIL_w21GeometryArithmetic7045_97 192 26 64 343116 9035459 = (446185, 14713006) := by decide +kernel
private theorem w21GeometryArithmetic7045_97_3 : pluckerChunk 90 26 26 11 116 15 13 cML_w21GeometryArithmetic7045_97 rIL_w21GeometryArithmetic7045_97 192 26 38 446185 14713006 = (453136, 15238607) := by decide +kernel
private theorem w21GeometryArithmetic7045_97_4 : pluckerChunk 90 26 26 11 116 15 13 cML_w21GeometryArithmetic7045_97 rIL_w21GeometryArithmetic7045_97 192 26 12 453136 15238607 = (453136, 15238607) := by decide +kernel
private theorem w21GeometryArithmetic7045_97_5 : pluckerChunk 90 26 26 11 116 15 13 cML_w21GeometryArithmetic7045_97 rIL_w21GeometryArithmetic7045_97 192 12 0 453136 15238607 = (453136, 15238607) := by decide +kernel
theorem w21GeometryArithmetic7045_97 : pluckerUGFast 90 26 26 11 116 15 = (453136, 15238607) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_97 root_w21GeometryArithmetic7045_97 cm_w21GeometryArithmetic7045_97 rl_w21GeometryArithmetic7045_97
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_97_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_97_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_97_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_97_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_97_4]
  exact w21GeometryArithmetic7045_97_5

private def cML_w21GeometryArithmetic7045_98 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w21GeometryArithmetic7045_98 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem cMF_w21GeometryArithmetic7045_98 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_98 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_98 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_w21GeometryArithmetic7045_98 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_98 : buildRInf 4 192 200 1 = rIL_w21GeometryArithmetic7045_98 := by decide +kernel
private theorem w21GeometryArithmetic7045_98_0 : pluckerChunk 89 26 26 11 115 4 13 cML_w21GeometryArithmetic7045_98 rIL_w21GeometryArithmetic7045_98 192 26 115 0 0 = (127491, 874894) := by decide +kernel
private theorem w21GeometryArithmetic7045_98_1 : pluckerChunk 89 26 26 11 115 4 13 cML_w21GeometryArithmetic7045_98 rIL_w21GeometryArithmetic7045_98 192 26 89 127491 874894 = (419139, 6067487) := by decide +kernel
private theorem w21GeometryArithmetic7045_98_2 : pluckerChunk 89 26 26 11 115 4 13 cML_w21GeometryArithmetic7045_98 rIL_w21GeometryArithmetic7045_98 192 26 63 419139 6067487 = (582965, 13037151) := by decide +kernel
private theorem w21GeometryArithmetic7045_98_3 : pluckerChunk 89 26 26 11 115 4 13 cML_w21GeometryArithmetic7045_98 rIL_w21GeometryArithmetic7045_98 192 26 37 582965 13037151 = (623324, 15655910) := by decide +kernel
private theorem w21GeometryArithmetic7045_98_4 : pluckerChunk 89 26 26 11 115 4 13 cML_w21GeometryArithmetic7045_98 rIL_w21GeometryArithmetic7045_98 192 26 11 623324 15655910 = (623336, 15656957) := by decide +kernel
private theorem w21GeometryArithmetic7045_98_5 : pluckerChunk 89 26 26 11 115 4 13 cML_w21GeometryArithmetic7045_98 rIL_w21GeometryArithmetic7045_98 192 11 0 623336 15656957 = (623336, 15656957) := by decide +kernel
theorem w21GeometryArithmetic7045_98 : pluckerUGFast 89 26 26 11 115 4 = (623336, 15656957) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_98 root_w21GeometryArithmetic7045_98 cm_w21GeometryArithmetic7045_98 rl_w21GeometryArithmetic7045_98
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_98_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_98_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_98_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_98_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_98_4]
  exact w21GeometryArithmetic7045_98_5

private def cML_w21GeometryArithmetic7045_99 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w21GeometryArithmetic7045_99 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w21GeometryArithmetic7045_99 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_99 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_99 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_w21GeometryArithmetic7045_99 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_99 : buildRInf 15 192 200 1 = rIL_w21GeometryArithmetic7045_99 := by decide +kernel
private theorem w21GeometryArithmetic7045_99_0 : pluckerChunk 89 26 26 11 115 15 13 cML_w21GeometryArithmetic7045_99 rIL_w21GeometryArithmetic7045_99 192 26 115 0 0 = (108505, 1938880) := by decide +kernel
private theorem w21GeometryArithmetic7045_99_1 : pluckerChunk 89 26 26 11 115 15 13 cML_w21GeometryArithmetic7045_99 rIL_w21GeometryArithmetic7045_99 192 26 89 108505 1938880 = (336398, 8848203) := by decide +kernel
private theorem w21GeometryArithmetic7045_99_2 : pluckerChunk 89 26 26 11 115 15 13 cML_w21GeometryArithmetic7045_99 rIL_w21GeometryArithmetic7045_99 192 26 63 336398 8848203 = (434486, 14240121) := by decide +kernel
private theorem w21GeometryArithmetic7045_99_3 : pluckerChunk 89 26 26 11 115 15 13 cML_w21GeometryArithmetic7045_99 rIL_w21GeometryArithmetic7045_99 192 26 37 434486 14240121 = (440054, 14660439) := by decide +kernel
private theorem w21GeometryArithmetic7045_99_4 : pluckerChunk 89 26 26 11 115 15 13 cML_w21GeometryArithmetic7045_99 rIL_w21GeometryArithmetic7045_99 192 26 11 440054 14660439 = (440054, 14660439) := by decide +kernel
private theorem w21GeometryArithmetic7045_99_5 : pluckerChunk 89 26 26 11 115 15 13 cML_w21GeometryArithmetic7045_99 rIL_w21GeometryArithmetic7045_99 192 11 0 440054 14660439 = (440054, 14660439) := by decide +kernel
theorem w21GeometryArithmetic7045_99 : pluckerUGFast 89 26 26 11 115 15 = (440054, 14660439) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_99 root_w21GeometryArithmetic7045_99 cm_w21GeometryArithmetic7045_99 rl_w21GeometryArithmetic7045_99
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_99_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_99_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_99_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_99_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_99_4]
  exact w21GeometryArithmetic7045_99_5

private def cML_w21GeometryArithmetic7045_100 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w21GeometryArithmetic7045_100 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w21GeometryArithmetic7045_100 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_100 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_100 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_w21GeometryArithmetic7045_100 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_100 : buildRInf 14 180 200 1 = rIL_w21GeometryArithmetic7045_100 := by decide +kernel
private theorem w21GeometryArithmetic7045_100_0 : pluckerChunk 86 25 25 11 111 14 13 cML_w21GeometryArithmetic7045_100 rIL_w21GeometryArithmetic7045_100 180 26 110 0 0 = (105053, 1772297) := by decide +kernel
private theorem w21GeometryArithmetic7045_100_1 : pluckerChunk 86 25 25 11 111 14 13 cML_w21GeometryArithmetic7045_100 rIL_w21GeometryArithmetic7045_100 180 26 84 105053 1772297 = (307806, 7869478) := by decide +kernel
private theorem w21GeometryArithmetic7045_100_2 : pluckerChunk 86 25 25 11 111 14 13 cML_w21GeometryArithmetic7045_100 rIL_w21GeometryArithmetic7045_100 180 26 58 307806 7869478 = (388955, 12286109) := by decide +kernel
private theorem w21GeometryArithmetic7045_100_3 : pluckerChunk 86 25 25 11 111 14 13 cML_w21GeometryArithmetic7045_100 rIL_w21GeometryArithmetic7045_100 180 26 32 388955 12286109 = (391750, 12495459) := by decide +kernel
private theorem w21GeometryArithmetic7045_100_4 : pluckerChunk 86 25 25 11 111 14 13 cML_w21GeometryArithmetic7045_100 rIL_w21GeometryArithmetic7045_100 180 26 6 391750 12495459 = (391750, 12495459) := by decide +kernel
private theorem w21GeometryArithmetic7045_100_5 : pluckerChunk 86 25 25 11 111 14 13 cML_w21GeometryArithmetic7045_100 rIL_w21GeometryArithmetic7045_100 180 6 0 391750 12495459 = (391750, 12495459) := by decide +kernel
theorem w21GeometryArithmetic7045_100 : pluckerUGFast 86 25 25 11 111 14 = (391750, 12495459) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_100 root_w21GeometryArithmetic7045_100 cm_w21GeometryArithmetic7045_100 rl_w21GeometryArithmetic7045_100
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_100_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_100_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_100_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_100_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_100_4]
  exact w21GeometryArithmetic7045_100_5

private def cML_w21GeometryArithmetic7045_101 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w21GeometryArithmetic7045_101 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w21GeometryArithmetic7045_101 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_101 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_101 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_w21GeometryArithmetic7045_101 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_101 : buildRInf 16 192 200 1 = rIL_w21GeometryArithmetic7045_101 := by decide +kernel
private theorem w21GeometryArithmetic7045_101_0 : pluckerChunk 90 26 26 11 116 16 13 cML_w21GeometryArithmetic7045_101 rIL_w21GeometryArithmetic7045_101 192 26 116 0 0 = (108505, 2047385) := by decide +kernel
private theorem w21GeometryArithmetic7045_101_1 : pluckerChunk 90 26 26 11 116 16 13 cML_w21GeometryArithmetic7045_101 rIL_w21GeometryArithmetic7045_101 192 26 90 108505 2047385 = (336398, 9184601) := by decide +kernel
private theorem w21GeometryArithmetic7045_101_2 : pluckerChunk 90 26 26 11 116 16 13 cML_w21GeometryArithmetic7045_101 rIL_w21GeometryArithmetic7045_101 192 26 64 336398 9184601 = (434486, 14674607) := by decide +kernel
private theorem w21GeometryArithmetic7045_101_3 : pluckerChunk 90 26 26 11 116 16 13 cML_w21GeometryArithmetic7045_101 rIL_w21GeometryArithmetic7045_101 192 26 38 434486 14674607 = (440054, 15100493) := by decide +kernel
private theorem w21GeometryArithmetic7045_101_4 : pluckerChunk 90 26 26 11 116 16 13 cML_w21GeometryArithmetic7045_101 rIL_w21GeometryArithmetic7045_101 192 26 12 440054 15100493 = (440054, 15100493) := by decide +kernel
private theorem w21GeometryArithmetic7045_101_5 : pluckerChunk 90 26 26 11 116 16 13 cML_w21GeometryArithmetic7045_101 rIL_w21GeometryArithmetic7045_101 192 12 0 440054 15100493 = (440054, 15100493) := by decide +kernel
theorem w21GeometryArithmetic7045_101 : pluckerUGFast 90 26 26 11 116 16 = (440054, 15100493) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_101 root_w21GeometryArithmetic7045_101 cm_w21GeometryArithmetic7045_101 rl_w21GeometryArithmetic7045_101
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_101_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_101_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_101_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_101_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_101_4]
  exact w21GeometryArithmetic7045_101_5

end Koala7000.MiddleBanks

end BundlePiece16

section BundlePiece17

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w21GeometryArithmetic7045_102_0 : triRankChunk 64 25 25 11 70 19 0 = 197434 := by decide +kernel
private theorem w21GeometryArithmetic7045_102_1 : triRankChunk 64 25 25 11 19 0 197434 = 259674 := by decide +kernel
theorem w21GeometryArithmetic7045_102 : triRankFastB 64 88 25 25 11 = 259674 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_102_0]
  exact w21GeometryArithmetic7045_102_1

private def cML_w21GeometryArithmetic7045_103 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w21GeometryArithmetic7045_103 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_w21GeometryArithmetic7045_103 : cFastB 25 25 11 113 25 25 = 180 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_103 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_103 : buildCMid 25 25 11 113 (nmin (88 + 1) 25) 0 = cML_w21GeometryArithmetic7045_103 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_103 : buildRInf 4 180 200 1 = rIL_w21GeometryArithmetic7045_103 := by decide +kernel
private theorem w21GeometryArithmetic7045_103_0 : pluckerChunk 88 25 25 11 113 4 13 cML_w21GeometryArithmetic7045_103 rIL_w21GeometryArithmetic7045_103 180 26 112 0 0 = (125765, 863115) := by decide +kernel
private theorem w21GeometryArithmetic7045_103_1 : pluckerChunk 88 25 25 11 113 4 13 cML_w21GeometryArithmetic7045_103 rIL_w21GeometryArithmetic7045_103 180 26 86 125765 863115 = (392700, 5834936) := by decide +kernel
private theorem w21GeometryArithmetic7045_103_2 : pluckerChunk 88 25 25 11 113 4 13 cML_w21GeometryArithmetic7045_103 rIL_w21GeometryArithmetic7045_103 180 26 60 392700 5834936 = (539210, 12204026) := by decide +kernel
private theorem w21GeometryArithmetic7045_103_3 : pluckerChunk 88 25 25 11 113 4 13 cML_w21GeometryArithmetic7045_103 rIL_w21GeometryArithmetic7045_103 180 26 34 539210 12204026 = (571660, 14326102) := by decide +kernel
private theorem w21GeometryArithmetic7045_103_4 : pluckerChunk 88 25 25 11 113 4 13 cML_w21GeometryArithmetic7045_103 rIL_w21GeometryArithmetic7045_103 180 26 8 571660 14326102 = (571660, 14326102) := by decide +kernel
private theorem w21GeometryArithmetic7045_103_5 : pluckerChunk 88 25 25 11 113 4 13 cML_w21GeometryArithmetic7045_103 rIL_w21GeometryArithmetic7045_103 180 8 0 571660 14326102 = (571660, 14326102) := by decide +kernel
theorem w21GeometryArithmetic7045_103 : pluckerUGFast 88 25 25 11 113 4 = (571660, 14326102) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_103 root_w21GeometryArithmetic7045_103 cm_w21GeometryArithmetic7045_103 rl_w21GeometryArithmetic7045_103
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_103_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_103_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_103_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_103_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_103_4]
  exact w21GeometryArithmetic7045_103_5

private def cML_w21GeometryArithmetic7045_104 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w21GeometryArithmetic7045_104 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w21GeometryArithmetic7045_104 : cFastB 25 25 11 113 25 25 = 180 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_104 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_104 : buildCMid 25 25 11 113 (nmin (88 + 1) 25) 0 = cML_w21GeometryArithmetic7045_104 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_104 : buildRInf 15 180 200 1 = rIL_w21GeometryArithmetic7045_104 := by decide +kernel
private theorem w21GeometryArithmetic7045_104_0 : pluckerChunk 88 25 25 11 113 15 13 cML_w21GeometryArithmetic7045_104 rIL_w21GeometryArithmetic7045_104 180 26 112 0 0 = (106779, 1908115) := by decide +kernel
private theorem w21GeometryArithmetic7045_104_1 : pluckerChunk 88 25 25 11 113 15 13 cML_w21GeometryArithmetic7045_104 rIL_w21GeometryArithmetic7045_104 180 26 86 106779 1908115 = (314211, 8358679) := by decide +kernel
private theorem w21GeometryArithmetic7045_104_2 : pluckerChunk 88 25 25 11 113 15 13 cML_w21GeometryArithmetic7045_104 rIL_w21GeometryArithmetic7045_104 180 26 60 314211 8358679 = (399998, 13125979) := by decide +kernel
private theorem w21GeometryArithmetic7045_104_3 : pluckerChunk 88 25 25 11 113 15 13 cML_w21GeometryArithmetic7045_104 rIL_w21GeometryArithmetic7045_104 180 26 34 399998 13125979 = (403703, 13407484) := by decide +kernel
private theorem w21GeometryArithmetic7045_104_4 : pluckerChunk 88 25 25 11 113 15 13 cML_w21GeometryArithmetic7045_104 rIL_w21GeometryArithmetic7045_104 180 26 8 403703 13407484 = (403703, 13407484) := by decide +kernel
private theorem w21GeometryArithmetic7045_104_5 : pluckerChunk 88 25 25 11 113 15 13 cML_w21GeometryArithmetic7045_104 rIL_w21GeometryArithmetic7045_104 180 8 0 403703 13407484 = (403703, 13407484) := by decide +kernel
theorem w21GeometryArithmetic7045_104 : pluckerUGFast 88 25 25 11 113 15 = (403703, 13407484) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_104 root_w21GeometryArithmetic7045_104 cm_w21GeometryArithmetic7045_104 rl_w21GeometryArithmetic7045_104
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_104_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_104_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_104_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_104_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_104_4]
  exact w21GeometryArithmetic7045_104_5

private def cML_w21GeometryArithmetic7045_105 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w21GeometryArithmetic7045_105 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w21GeometryArithmetic7045_105 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_105 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_105 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_w21GeometryArithmetic7045_105 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_105 : buildRInf 15 180 200 1 = rIL_w21GeometryArithmetic7045_105 := by decide +kernel
private theorem w21GeometryArithmetic7045_105_0 : pluckerChunk 86 25 25 11 111 15 13 cML_w21GeometryArithmetic7045_105 rIL_w21GeometryArithmetic7045_105 180 26 110 0 0 = (103327, 1846585) := by decide +kernel
private theorem w21GeometryArithmetic7045_105_1 : pluckerChunk 86 25 25 11 111 15 13 cML_w21GeometryArithmetic7045_105 rIL_w21GeometryArithmetic7045_105 180 26 84 103327 1846585 = (301399, 7995973) := by decide +kernel
private theorem w21GeometryArithmetic7045_105_2 : pluckerChunk 86 25 25 11 111 15 13 cML_w21GeometryArithmetic7045_105 rIL_w21GeometryArithmetic7045_105 180 26 58 301399 7995973 = (377937, 12226012) := by decide +kernel
private theorem w21GeometryArithmetic7045_105_3 : pluckerChunk 86 25 25 11 111 15 13 cML_w21GeometryArithmetic7045_105 rIL_w21GeometryArithmetic7045_105 180 26 32 377937 12226012 = (379975, 12380608) := by decide +kernel
private theorem w21GeometryArithmetic7045_105_4 : pluckerChunk 86 25 25 11 111 15 13 cML_w21GeometryArithmetic7045_105 rIL_w21GeometryArithmetic7045_105 180 26 6 379975 12380608 = (379975, 12380608) := by decide +kernel
private theorem w21GeometryArithmetic7045_105_5 : pluckerChunk 86 25 25 11 111 15 13 cML_w21GeometryArithmetic7045_105 rIL_w21GeometryArithmetic7045_105 180 6 0 379975 12380608 = (379975, 12380608) := by decide +kernel
theorem w21GeometryArithmetic7045_105 : pluckerUGFast 86 25 25 11 111 15 = (379975, 12380608) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_105 root_w21GeometryArithmetic7045_105 cm_w21GeometryArithmetic7045_105 rl_w21GeometryArithmetic7045_105
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_105_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_105_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_105_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_105_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_105_4]
  exact w21GeometryArithmetic7045_105_5

private theorem w21GeometryArithmetic7045_106_0 : triRankChunk 57 23 23 10 70 9 0 = 166473 := by decide +kernel
private theorem w21GeometryArithmetic7045_106_1 : triRankChunk 57 23 23 10 9 0 166473 = 174888 := by decide +kernel
theorem w21GeometryArithmetic7045_106 : triRankFastB 57 78 23 23 10 = 174888 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_106_0]
  exact w21GeometryArithmetic7045_106_1

private def cML_w21GeometryArithmetic7045_107 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_w21GeometryArithmetic7045_107 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151]
private theorem cMF_w21GeometryArithmetic7045_107 : cFastB 23 23 10 101 23 23 = 154 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_107 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_107 : buildCMid 23 23 10 101 (nmin (78 + 1) 23) 0 = cML_w21GeometryArithmetic7045_107 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_107 : buildRInf 3 154 200 1 = rIL_w21GeometryArithmetic7045_107 := by decide +kernel
private theorem w21GeometryArithmetic7045_107_0 : pluckerChunk 78 23 23 10 101 3 12 cML_w21GeometryArithmetic7045_107 rIL_w21GeometryArithmetic7045_107 154 26 98 0 0 = (107596, 645619) := by decide +kernel
private theorem w21GeometryArithmetic7045_107_1 : pluckerChunk 78 23 23 10 101 3 12 cML_w21GeometryArithmetic7045_107 rIL_w21GeometryArithmetic7045_107 154 26 72 107596 645619 = (298490, 4226943) := by decide +kernel
private theorem w21GeometryArithmetic7045_107_2 : pluckerChunk 78 23 23 10 101 3 12 cML_w21GeometryArithmetic7045_107 rIL_w21GeometryArithmetic7045_107 154 26 46 298490 4226943 = (386063, 8001431) := by decide +kernel
private theorem w21GeometryArithmetic7045_107_3 : pluckerChunk 78 23 23 10 101 3 12 cML_w21GeometryArithmetic7045_107 rIL_w21GeometryArithmetic7045_107 154 26 20 386063 8001431 = (393967, 8500426) := by decide +kernel
private theorem w21GeometryArithmetic7045_107_4 : pluckerChunk 78 23 23 10 101 3 12 cML_w21GeometryArithmetic7045_107 rIL_w21GeometryArithmetic7045_107 154 20 0 393967 8500426 = (393967, 8500426) := by decide +kernel
theorem w21GeometryArithmetic7045_107 : pluckerUGFast 78 23 23 10 101 3 = (393967, 8500426) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_107 root_w21GeometryArithmetic7045_107 cm_w21GeometryArithmetic7045_107 rl_w21GeometryArithmetic7045_107
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_107_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_107_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_107_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_107_3]
  exact w21GeometryArithmetic7045_107_4

end Koala7000.MiddleBanks

end BundlePiece17

section BundlePiece18

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w21GeometryArithmetic7045_108 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_w21GeometryArithmetic7045_108 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146]
private theorem cMF_w21GeometryArithmetic7045_108 : cFastB 23 23 10 101 23 23 = 154 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_108 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_108 : buildCMid 23 23 10 101 (nmin (78 + 1) 23) 0 = cML_w21GeometryArithmetic7045_108 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_108 : buildRInf 12 154 200 1 = rIL_w21GeometryArithmetic7045_108 := by decide +kernel
private theorem w21GeometryArithmetic7045_108_0 : pluckerChunk 78 23 23 10 101 12 12 cML_w21GeometryArithmetic7045_108 rIL_w21GeometryArithmetic7045_108 154 26 98 0 0 = (92270, 1393597) := by decide +kernel
private theorem w21GeometryArithmetic7045_108_1 : pluckerChunk 78 23 23 10 101 12 12 cML_w21GeometryArithmetic7045_108 rIL_w21GeometryArithmetic7045_108 154 26 72 92270 1393597 = (238624, 5726484) := by decide +kernel
private theorem w21GeometryArithmetic7045_108_2 : pluckerChunk 78 23 23 10 101 12 12 cML_w21GeometryArithmetic7045_108 rIL_w21GeometryArithmetic7045_108 154 26 46 238624 5726484 = (282170, 8020220) := by decide +kernel
private theorem w21GeometryArithmetic7045_108_3 : pluckerChunk 78 23 23 10 101 12 12 cML_w21GeometryArithmetic7045_108 rIL_w21GeometryArithmetic7045_108 154 26 20 282170 8020220 = (282213, 8023450) := by decide +kernel
private theorem w21GeometryArithmetic7045_108_4 : pluckerChunk 78 23 23 10 101 12 12 cML_w21GeometryArithmetic7045_108 rIL_w21GeometryArithmetic7045_108 154 20 0 282213 8023450 = (282213, 8023450) := by decide +kernel
theorem w21GeometryArithmetic7045_108 : pluckerUGFast 78 23 23 10 101 12 = (282213, 8023450) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_108 root_w21GeometryArithmetic7045_108 cm_w21GeometryArithmetic7045_108 rl_w21GeometryArithmetic7045_108
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_108_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_108_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_108_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_108_3]
  exact w21GeometryArithmetic7045_108_4

private theorem w21GeometryArithmetic7045_109_0 : triRankChunk 61 24 24 11 70 14 0 = 191410 := by decide +kernel
private theorem w21GeometryArithmetic7045_109_1 : triRankChunk 61 24 24 11 14 0 191410 = 219917 := by decide +kernel
theorem w21GeometryArithmetic7045_109 : triRankFastB 61 83 24 24 11 = 219917 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_109_0]
  exact w21GeometryArithmetic7045_109_1

private def cML_w21GeometryArithmetic7045_110 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 113, 123, 132, 140, 147, 153, 158, 162, 165, 167]
private def rIL_w21GeometryArithmetic7045_110 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164]
private theorem cMF_w21GeometryArithmetic7045_110 : cFastB 24 24 11 107 24 24 = 168 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_110 : Nat.sqrt 168 = 12 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_110 : buildCMid 24 24 11 107 (nmin (83 + 1) 24) 0 = cML_w21GeometryArithmetic7045_110 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_110 : buildRInf 3 168 200 1 = rIL_w21GeometryArithmetic7045_110 := by decide +kernel
private theorem w21GeometryArithmetic7045_110_0 : pluckerChunk 83 24 24 11 107 3 12 cML_w21GeometryArithmetic7045_110 rIL_w21GeometryArithmetic7045_110 168 26 105 0 0 = (118088, 696811) := by decide +kernel
private theorem w21GeometryArithmetic7045_110_1 : pluckerChunk 83 24 24 11 107 3 12 cML_w21GeometryArithmetic7045_110 rIL_w21GeometryArithmetic7045_110 168 26 79 118088 696811 = (350576, 4848431) := by decide +kernel
private theorem w21GeometryArithmetic7045_110_2 : pluckerChunk 83 24 24 11 107 3 12 cML_w21GeometryArithmetic7045_110 rIL_w21GeometryArithmetic7045_110 168 26 53 350576 4848431 = (470826, 9952621) := by decide +kernel
private theorem w21GeometryArithmetic7045_110_3 : pluckerChunk 83 24 24 11 107 3 12 cML_w21GeometryArithmetic7045_110 rIL_w21GeometryArithmetic7045_110 168 26 27 470826 9952621 = (490812, 11221144) := by decide +kernel
private theorem w21GeometryArithmetic7045_110_4 : pluckerChunk 83 24 24 11 107 3 12 cML_w21GeometryArithmetic7045_110 rIL_w21GeometryArithmetic7045_110 168 26 1 490812 11221144 = (490812, 11221144) := by decide +kernel
private theorem w21GeometryArithmetic7045_110_5 : pluckerChunk 83 24 24 11 107 3 12 cML_w21GeometryArithmetic7045_110 rIL_w21GeometryArithmetic7045_110 168 1 0 490812 11221144 = (490812, 11221144) := by decide +kernel
theorem w21GeometryArithmetic7045_110 : pluckerUGFast 83 24 24 11 107 3 = (490812, 11221144) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_110 root_w21GeometryArithmetic7045_110 cm_w21GeometryArithmetic7045_110 rl_w21GeometryArithmetic7045_110
  rw [show 24 + 107 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_110_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_110_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_110_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_110_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_110_4]
  exact w21GeometryArithmetic7045_110_5

private def cML_w21GeometryArithmetic7045_111 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 113, 123, 132, 140, 147, 153, 158, 162, 165, 167]
private def rIL_w21GeometryArithmetic7045_111 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem cMF_w21GeometryArithmetic7045_111 : cFastB 24 24 11 107 24 24 = 168 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_111 : Nat.sqrt 168 = 12 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_111 : buildCMid 24 24 11 107 (nmin (83 + 1) 24) 0 = cML_w21GeometryArithmetic7045_111 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_111 : buildRInf 14 168 200 1 = rIL_w21GeometryArithmetic7045_111 := by decide +kernel
private theorem w21GeometryArithmetic7045_111_0 : pluckerChunk 83 24 24 11 107 14 12 cML_w21GeometryArithmetic7045_111 rIL_w21GeometryArithmetic7045_111 168 26 105 0 0 = (99160, 1680562) := by decide +kernel
private theorem w21GeometryArithmetic7045_111_1 : pluckerChunk 83 24 24 11 107 14 12 cML_w21GeometryArithmetic7045_111 rIL_w21GeometryArithmetic7045_111 168 26 79 99160 1680562 = (273700, 7060952) := by decide +kernel
private theorem w21GeometryArithmetic7045_111_2 : pluckerChunk 83 24 24 11 107 14 12 cML_w21GeometryArithmetic7045_111 rIL_w21GeometryArithmetic7045_111 168 26 53 273700 7060952 = (335080, 10414726) := by decide +kernel
private theorem w21GeometryArithmetic7045_111_3 : pluckerChunk 83 24 24 11 107 14 12 cML_w21GeometryArithmetic7045_111 rIL_w21GeometryArithmetic7045_111 168 26 27 335080 10414726 = (335776, 10467333) := by decide +kernel
private theorem w21GeometryArithmetic7045_111_4 : pluckerChunk 83 24 24 11 107 14 12 cML_w21GeometryArithmetic7045_111 rIL_w21GeometryArithmetic7045_111 168 26 1 335776 10467333 = (335776, 10467333) := by decide +kernel
private theorem w21GeometryArithmetic7045_111_5 : pluckerChunk 83 24 24 11 107 14 12 cML_w21GeometryArithmetic7045_111 rIL_w21GeometryArithmetic7045_111 168 1 0 335776 10467333 = (335776, 10467333) := by decide +kernel
theorem w21GeometryArithmetic7045_111 : pluckerUGFast 83 24 24 11 107 14 = (335776, 10467333) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_111 root_w21GeometryArithmetic7045_111 cm_w21GeometryArithmetic7045_111 rl_w21GeometryArithmetic7045_111
  rw [show 24 + 107 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_111_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_111_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_111_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_111_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_111_4]
  exact w21GeometryArithmetic7045_111_5

private theorem w21GeometryArithmetic7045_112_0 : triRankChunk 60 23 23 10 70 13 0 = 173822 := by decide +kernel
private theorem w21GeometryArithmetic7045_112_1 : triRankChunk 60 23 23 10 13 0 173822 = 196834 := by decide +kernel
theorem w21GeometryArithmetic7045_112 : triRankFastB 60 82 23 23 10 = 196834 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_112_0]
  exact w21GeometryArithmetic7045_112_1

private def cML_w21GeometryArithmetic7045_113 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_w21GeometryArithmetic7045_113 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151]
private theorem cMF_w21GeometryArithmetic7045_113 : cFastB 23 23 10 105 23 23 = 154 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_113 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_113 : buildCMid 23 23 10 105 (nmin (82 + 1) 23) 0 = cML_w21GeometryArithmetic7045_113 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_113 : buildRInf 3 154 200 1 = rIL_w21GeometryArithmetic7045_113 := by decide +kernel
private theorem w21GeometryArithmetic7045_113_0 : pluckerChunk 82 23 23 10 105 3 12 cML_w21GeometryArithmetic7045_113 rIL_w21GeometryArithmetic7045_113 154 26 102 0 0 = (114328, 685815) := by decide +kernel
private theorem w21GeometryArithmetic7045_113_1 : pluckerChunk 82 23 23 10 105 3 12 cML_w21GeometryArithmetic7045_113 rIL_w21GeometryArithmetic7045_113 154 26 76 114328 685815 = (321238, 4584643) := by decide +kernel
private theorem w21GeometryArithmetic7045_113_2 : pluckerChunk 82 23 23 10 105 3 12 cML_w21GeometryArithmetic7045_113 rIL_w21GeometryArithmetic7045_113 154 26 50 321238 4584643 = (424822, 9089650) := by decide +kernel
private theorem w21GeometryArithmetic7045_113_3 : pluckerChunk 82 23 23 10 105 3 12 cML_w21GeometryArithmetic7045_113 rIL_w21GeometryArithmetic7045_113 154 26 24 424822 9089650 = (439427, 10026348) := by decide +kernel
private theorem w21GeometryArithmetic7045_113_4 : pluckerChunk 82 23 23 10 105 3 12 cML_w21GeometryArithmetic7045_113 rIL_w21GeometryArithmetic7045_113 154 24 0 439427 10026348 = (439427, 10026348) := by decide +kernel
theorem w21GeometryArithmetic7045_113 : pluckerUGFast 82 23 23 10 105 3 = (439427, 10026348) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_113 root_w21GeometryArithmetic7045_113 cm_w21GeometryArithmetic7045_113 rl_w21GeometryArithmetic7045_113
  rw [show 23 + 105 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_113_0]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_113_1]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_113_2]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_113_3]
  exact w21GeometryArithmetic7045_113_4

end Koala7000.MiddleBanks

end BundlePiece18

section BundlePiece19

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w21GeometryArithmetic7045_114 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_w21GeometryArithmetic7045_114 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem cMF_w21GeometryArithmetic7045_114 : cFastB 23 23 10 105 23 23 = 154 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_114 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_114 : buildCMid 23 23 10 105 (nmin (82 + 1) 23) 0 = cML_w21GeometryArithmetic7045_114 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_114 : buildRInf 13 154 200 1 = rIL_w21GeometryArithmetic7045_114 := by decide +kernel
private theorem w21GeometryArithmetic7045_114_0 : pluckerChunk 82 23 23 10 105 13 12 cML_w21GeometryArithmetic7045_114 rIL_w21GeometryArithmetic7045_114 154 26 102 0 0 = (97317, 1567121) := by decide +kernel
private theorem w21GeometryArithmetic7045_114_1 : pluckerChunk 82 23 23 10 105 13 12 cML_w21GeometryArithmetic7045_114 rIL_w21GeometryArithmetic7045_114 154 26 76 97317 1567121 = (255657, 6430434) := by decide +kernel
private theorem w21GeometryArithmetic7045_114_2 : pluckerChunk 82 23 23 10 105 13 12 cML_w21GeometryArithmetic7045_114 rIL_w21GeometryArithmetic7045_114 154 26 50 255657 6430434 = (310303, 9404305) := by decide +kernel
private theorem w21GeometryArithmetic7045_114_3 : pluckerChunk 82 23 23 10 105 13 12 cML_w21GeometryArithmetic7045_114 rIL_w21GeometryArithmetic7045_114 154 26 24 310303 9404305 = (310789, 9440941) := by decide +kernel
private theorem w21GeometryArithmetic7045_114_4 : pluckerChunk 82 23 23 10 105 13 12 cML_w21GeometryArithmetic7045_114 rIL_w21GeometryArithmetic7045_114 154 24 0 310789 9440941 = (310789, 9440941) := by decide +kernel
theorem w21GeometryArithmetic7045_114 : pluckerUGFast 82 23 23 10 105 13 = (310789, 9440941) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_114 root_w21GeometryArithmetic7045_114 cm_w21GeometryArithmetic7045_114 rl_w21GeometryArithmetic7045_114
  rw [show 23 + 105 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_114_0]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_114_1]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_114_2]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_114_3]
  exact w21GeometryArithmetic7045_114_4

private theorem w21GeometryArithmetic7045_115_0 : triRankChunk 136 58 58 28 70 116 0 = 491776 := by decide +kernel
private theorem w21GeometryArithmetic7045_115_1 : triRankChunk 136 58 58 28 70 46 491776 = 3986177 := by decide +kernel
private theorem w21GeometryArithmetic7045_115_2 : triRankChunk 136 58 58 28 46 0 3986177 = 5598378 := by decide +kernel
theorem w21GeometryArithmetic7045_115 : triRankFastB 136 185 58 58 28 = 5598378 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 70 + 116 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_115_0]
  rw [show 116 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, w21GeometryArithmetic7045_115_1]
  exact w21GeometryArithmetic7045_115_2

private def cML_w21GeometryArithmetic7045_116 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 521, 548, 574, 599, 623, 646, 668, 689, 709, 728, 746, 763, 779, 794, 808, 821, 833, 844, 854, 863, 871, 878, 884, 889, 893, 896, 898]
private def rIL_w21GeometryArithmetic7045_116 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 674, 718, 762, 807, 852, 898]
private theorem cMF_w21GeometryArithmetic7045_116 : cFastB 58 58 28 243 58 58 = 899 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_116 : Nat.sqrt 899 = 29 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_116 : buildCMid 58 58 28 243 (nmin (185 + 1) 58) 0 = cML_w21GeometryArithmetic7045_116 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_116 : buildRInf 28 899 200 1 = rIL_w21GeometryArithmetic7045_116 := by decide +kernel
private theorem w21GeometryArithmetic7045_116_0 : pluckerChunk 185 58 58 28 243 28 29 cML_w21GeometryArithmetic7045_116 rIL_w21GeometryArithmetic7045_116 899 26 275 0 0 = (252210, 7776390) := by decide +kernel
private theorem w21GeometryArithmetic7045_116_1 : pluckerChunk 185 58 58 28 243 28 29 cML_w21GeometryArithmetic7045_116 rIL_w21GeometryArithmetic7045_116 899 26 249 252210 7776390 = (1708470, 56469183) := by decide +kernel
private theorem w21GeometryArithmetic7045_116_2 : pluckerChunk 185 58 58 28 243 28 29 cML_w21GeometryArithmetic7045_116 rIL_w21GeometryArithmetic7045_116 899 26 223 1708470 56469183 = (4318630, 167860378) := by decide +kernel
private theorem w21GeometryArithmetic7045_116_3 : pluckerChunk 185 58 58 28 243 28 29 cML_w21GeometryArithmetic7045_116 rIL_w21GeometryArithmetic7045_116 899 26 197 4318630 167860378 = (6401685, 308907102) := by decide +kernel
private theorem w21GeometryArithmetic7045_116_4 : pluckerChunk 185 58 58 28 243 28 29 cML_w21GeometryArithmetic7045_116 rIL_w21GeometryArithmetic7045_116 899 26 171 6401685 308907102 = (7877016, 447059194) := by decide +kernel
private theorem w21GeometryArithmetic7045_116_5 : pluckerChunk 185 58 58 28 243 28 29 cML_w21GeometryArithmetic7045_116 rIL_w21GeometryArithmetic7045_116 899 26 145 7877016 447059194 = (8744623, 550714950) := by decide +kernel
private theorem w21GeometryArithmetic7045_116_6 : pluckerChunk 185 58 58 28 243 28 29 cML_w21GeometryArithmetic7045_116 rIL_w21GeometryArithmetic7045_116 899 26 119 8744623 550714950 = (9028920, 591860653) := by decide +kernel
private theorem w21GeometryArithmetic7045_116_7 : pluckerChunk 185 58 58 28 243 28 29 cML_w21GeometryArithmetic7045_116 rIL_w21GeometryArithmetic7045_116 899 26 93 9028920 591860653 = (9036360, 593124675) := by decide +kernel
private theorem w21GeometryArithmetic7045_116_8 : pluckerChunk 185 58 58 28 243 28 29 cML_w21GeometryArithmetic7045_116 rIL_w21GeometryArithmetic7045_116 899 26 67 9036360 593124675 = (9036360, 593124675) := by decide +kernel
private theorem w21GeometryArithmetic7045_116_9 : pluckerChunk 185 58 58 28 243 28 29 cML_w21GeometryArithmetic7045_116 rIL_w21GeometryArithmetic7045_116 899 26 41 9036360 593124675 = (9036360, 593124675) := by decide +kernel
private theorem w21GeometryArithmetic7045_116_10 : pluckerChunk 185 58 58 28 243 28 29 cML_w21GeometryArithmetic7045_116 rIL_w21GeometryArithmetic7045_116 899 26 15 9036360 593124675 = (9036360, 593124675) := by decide +kernel
private theorem w21GeometryArithmetic7045_116_11 : pluckerChunk 185 58 58 28 243 28 29 cML_w21GeometryArithmetic7045_116 rIL_w21GeometryArithmetic7045_116 899 15 0 9036360 593124675 = (9036360, 593124675) := by decide +kernel
theorem w21GeometryArithmetic7045_116 : pluckerUGFast 185 58 58 28 243 28 = (9036360, 593124675) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_116 root_w21GeometryArithmetic7045_116 cm_w21GeometryArithmetic7045_116 rl_w21GeometryArithmetic7045_116
  rw [show 58 + 243 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_116_0]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_116_1]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_116_2]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_116_3]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_116_4]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_116_5]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_116_6]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_116_7]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_116_8]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_116_9]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_116_10]
  exact w21GeometryArithmetic7045_116_11

private def cML_w21GeometryArithmetic7045_117 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 521, 548, 574, 599, 623, 646, 668, 689, 709, 728, 746, 763, 779, 794, 808, 821, 833, 844, 854, 863, 871, 878, 884, 889, 893, 896, 898]
private def rIL_w21GeometryArithmetic7045_117 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888]
private theorem cMF_w21GeometryArithmetic7045_117 : cFastB 58 58 28 243 58 58 = 899 := by decide +kernel
private theorem root_w21GeometryArithmetic7045_117 : Nat.sqrt 899 = 29 := by decide +kernel
private theorem cm_w21GeometryArithmetic7045_117 : buildCMid 58 58 28 243 (nmin (185 + 1) 58) 0 = cML_w21GeometryArithmetic7045_117 := by decide +kernel
private theorem rl_w21GeometryArithmetic7045_117 : buildRInf 16 899 200 1 = rIL_w21GeometryArithmetic7045_117 := by decide +kernel
private theorem w21GeometryArithmetic7045_117_0 : pluckerChunk 185 58 58 28 243 16 29 cML_w21GeometryArithmetic7045_117 rIL_w21GeometryArithmetic7045_117 899 26 275 0 0 = (272958, 5140218) := by decide +kernel
private theorem w21GeometryArithmetic7045_117_1 : pluckerChunk 185 58 58 28 243 16 29 cML_w21GeometryArithmetic7045_117 rIL_w21GeometryArithmetic7045_117 899 26 249 272958 5140218 = (1861506, 39176655) := by decide +kernel
private theorem w21GeometryArithmetic7045_117_2 : pluckerChunk 185 58 58 28 243 16 29 cML_w21GeometryArithmetic7045_117 rIL_w21GeometryArithmetic7045_117 899 26 223 1861506 39176655 = (4763298, 125899122) := by decide +kernel
private theorem w21GeometryArithmetic7045_117_3 : pluckerChunk 185 58 58 28 243 16 29 cML_w21GeometryArithmetic7045_117 rIL_w21GeometryArithmetic7045_117 899 26 197 4763298 125899122 = (7161702, 255719873) := by decide +kernel
private theorem w21GeometryArithmetic7045_117_4 : pluckerChunk 185 58 58 28 243 16 29 cML_w21GeometryArithmetic7045_117 rIL_w21GeometryArithmetic7045_117 899 26 171 7161702 255719873 = (8952387, 399043963) := by decide +kernel
private theorem w21GeometryArithmetic7045_117_5 : pluckerChunk 185 58 58 28 243 16 29 cML_w21GeometryArithmetic7045_117 rIL_w21GeometryArithmetic7045_117 899 26 145 8952387 399043963 = (10135348, 524270181) := by decide +kernel
private theorem w21GeometryArithmetic7045_117_6 : pluckerChunk 185 58 58 28 243 16 29 cML_w21GeometryArithmetic7045_117 rIL_w21GeometryArithmetic7045_117 899 26 119 10135348 524270181 = (10712370, 600038335) := by decide +kernel
private theorem w21GeometryArithmetic7045_117_7 : pluckerChunk 185 58 58 28 243 16 29 cML_w21GeometryArithmetic7045_117 rIL_w21GeometryArithmetic7045_117 899 26 93 10712370 600038335 = (10812062, 615523638) := by decide +kernel
private theorem w21GeometryArithmetic7045_117_8 : pluckerChunk 185 58 58 28 243 16 29 cML_w21GeometryArithmetic7045_117 rIL_w21GeometryArithmetic7045_117 899 26 67 10812062 615523638 = (10812062, 615523638) := by decide +kernel
private theorem w21GeometryArithmetic7045_117_9 : pluckerChunk 185 58 58 28 243 16 29 cML_w21GeometryArithmetic7045_117 rIL_w21GeometryArithmetic7045_117 899 26 41 10812062 615523638 = (10812062, 615523638) := by decide +kernel
private theorem w21GeometryArithmetic7045_117_10 : pluckerChunk 185 58 58 28 243 16 29 cML_w21GeometryArithmetic7045_117 rIL_w21GeometryArithmetic7045_117 899 26 15 10812062 615523638 = (10812062, 615523638) := by decide +kernel
private theorem w21GeometryArithmetic7045_117_11 : pluckerChunk 185 58 58 28 243 16 29 cML_w21GeometryArithmetic7045_117 rIL_w21GeometryArithmetic7045_117 899 15 0 10812062 615523638 = (10812062, 615523638) := by decide +kernel
theorem w21GeometryArithmetic7045_117 : pluckerUGFast 185 58 58 28 243 16 = (10812062, 615523638) := by
  apply pluckerUGFast_of_chunk cMF_w21GeometryArithmetic7045_117 root_w21GeometryArithmetic7045_117 cm_w21GeometryArithmetic7045_117 rl_w21GeometryArithmetic7045_117
  rw [show 58 + 243 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_117_0]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_117_1]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_117_2]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_117_3]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_117_4]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_117_5]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_117_6]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_117_7]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_117_8]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_117_9]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w21GeometryArithmetic7045_117_10]
  exact w21GeometryArithmetic7045_117_11

end Koala7000.MiddleBanks

end BundlePiece19
