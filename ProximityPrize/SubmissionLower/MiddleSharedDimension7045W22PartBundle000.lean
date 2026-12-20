import ProximityPrize.SubmissionLower.MiddleBanks7000Core

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w22GeometryArithmetic7045_0_0 : triRankChunk 195 87 87 42 70 196 0 = 796771 := by decide +kernel
private theorem w22GeometryArithmetic7045_0_1 : triRankChunk 195 87 87 42 70 126 796771 = 6404247 := by decide +kernel
private theorem w22GeometryArithmetic7045_0_2 : triRankChunk 195 87 87 42 70 56 6404247 = 20157827 := by decide +kernel
private theorem w22GeometryArithmetic7045_0_3 : triRankChunk 195 87 87 42 56 0 20157827 = 24805577 := by decide +kernel
theorem w22GeometryArithmetic7045_0 : triRankFastB 195 265 87 87 42 = 24805577 := by
  apply triRankFastB_of_chunk
  rw [show 265 + 1 = 70 + 196 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_0_0]
  rw [show 196 = 70 + 126 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_0_1]
  rw [show 126 = 70 + 56 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_0_2]
  exact w22GeometryArithmetic7045_0_3

private def cML_w22GeometryArithmetic7045_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1117, 1158, 1198, 1237, 1275, 1312, 1348, 1383, 1417, 1450, 1482, 1513, 1543, 1572, 1600, 1627, 1653, 1678, 1702, 1725, 1747, 1768, 1788, 1807, 1825, 1842, 1858, 1873, 1887, 1900, 1912, 1923, 1933, 1942, 1950, 1957, 1963, 1968, 1972, 1975, 1977]
private def rIL_w22GeometryArithmetic7045_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889, 1933, 1977]
private theorem cMF_w22GeometryArithmetic7045_1 : cFastB 87 87 42 352 87 87 = 1978 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_1 : Nat.sqrt 1978 = 44 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_1 : buildCMid 87 87 42 352 (nmin (265 + 1) 87) 0 = cML_w22GeometryArithmetic7045_1 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_1 : buildRInf 1 1978 200 1 = rIL_w22GeometryArithmetic7045_1 := by decide +kernel
private theorem w22GeometryArithmetic7045_1_0 : pluckerChunk 265 87 87 42 352 1 44 cML_w22GeometryArithmetic7045_1 rIL_w22GeometryArithmetic7045_1 1978 26 413 0 0 = (437213, 1672278) := by decide +kernel
private theorem w22GeometryArithmetic7045_1_1 : pluckerChunk 265 87 87 42 352 1 44 cML_w22GeometryArithmetic7045_1 rIL_w22GeometryArithmetic7045_1 1978 26 387 437213 1672278 = (3073041, 18486510) := by decide +kernel
private theorem w22GeometryArithmetic7045_1_2 : pluckerChunk 265 87 87 42 352 1 44 cML_w22GeometryArithmetic7045_1 rIL_w22GeometryArithmetic7045_1 1978 26 361 3073041 18486510 = (9588189, 79011174) := by decide +kernel
private theorem w22GeometryArithmetic7045_1_3 : pluckerChunk 265 87 87 42 352 1 44 cML_w22GeometryArithmetic7045_1 rIL_w22GeometryArithmetic7045_1 1978 26 335 9588189 79011174 = (19976695, 222375722) := by decide +kernel
private theorem w22GeometryArithmetic7045_1_4 : pluckerChunk 265 87 87 42 352 1 44 cML_w22GeometryArithmetic7045_1 rIL_w22GeometryArithmetic7045_1 1978 26 309 19976695 222375722 = (30065500, 488446294) := by decide +kernel
private theorem w22GeometryArithmetic7045_1_5 : pluckerChunk 265 87 87 42 352 1 44 cML_w22GeometryArithmetic7045_1 rIL_w22GeometryArithmetic7045_1 1978 26 283 30065500 488446294 = (39126240, 904253472) := by decide +kernel
private theorem w22GeometryArithmetic7045_1_6 : pluckerChunk 265 87 87 42 352 1 44 cML_w22GeometryArithmetic7045_1 rIL_w22GeometryArithmetic7045_1 1978 26 257 39126240 904253472 = (46912742, 1452280660) := by decide +kernel
private theorem w22GeometryArithmetic7045_1_7 : pluckerChunk 265 87 87 42 352 1 44 cML_w22GeometryArithmetic7045_1 rIL_w22GeometryArithmetic7045_1 1978 26 231 46912742 1452280660 = (53363602, 2072821529) := by decide +kernel
private theorem w22GeometryArithmetic7045_1_8 : pluckerChunk 265 87 87 42 352 1 44 cML_w22GeometryArithmetic7045_1 rIL_w22GeometryArithmetic7045_1 1978 26 205 53363602 2072821529 = (58477334, 2696530810) := by decide +kernel
private theorem w22GeometryArithmetic7045_1_9 : pluckerChunk 265 87 87 42 352 1 44 cML_w22GeometryArithmetic7045_1 rIL_w22GeometryArithmetic7045_1 1978 26 179 58477334 2696530810 = (62253938, 3253877847) := by decide +kernel
private theorem w22GeometryArithmetic7045_1_10 : pluckerChunk 265 87 87 42 352 1 44 cML_w22GeometryArithmetic7045_1 rIL_w22GeometryArithmetic7045_1 1978 26 153 62253938 3253877847 = (64700740, 3676708480) := by decide +kernel
private theorem w22GeometryArithmetic7045_1_11 : pluckerChunk 265 87 87 42 352 1 44 cML_w22GeometryArithmetic7045_1 rIL_w22GeometryArithmetic7045_1 1978 26 127 64700740 3676708480 = (65932958, 3920179685) := by decide +kernel
private theorem w22GeometryArithmetic7045_1_12 : pluckerChunk 265 87 87 42 352 1 44 cML_w22GeometryArithmetic7045_1 rIL_w22GeometryArithmetic7045_1 1978 26 101 65932958 3920179685 = (66284517, 3998399965) := by decide +kernel
private theorem w22GeometryArithmetic7045_1_13 : pluckerChunk 265 87 87 42 352 1 44 cML_w22GeometryArithmetic7045_1 rIL_w22GeometryArithmetic7045_1 1978 26 75 66284517 3998399965 = (66296884, 4001463623) := by decide +kernel
private theorem w22GeometryArithmetic7045_1_14 : pluckerChunk 265 87 87 42 352 1 44 cML_w22GeometryArithmetic7045_1 rIL_w22GeometryArithmetic7045_1 1978 26 49 66296884 4001463623 = (66296884, 4001463623) := by decide +kernel
private theorem w22GeometryArithmetic7045_1_15 : pluckerChunk 265 87 87 42 352 1 44 cML_w22GeometryArithmetic7045_1 rIL_w22GeometryArithmetic7045_1 1978 26 23 66296884 4001463623 = (66296884, 4001463623) := by decide +kernel
private theorem w22GeometryArithmetic7045_1_16 : pluckerChunk 265 87 87 42 352 1 44 cML_w22GeometryArithmetic7045_1 rIL_w22GeometryArithmetic7045_1 1978 23 0 66296884 4001463623 = (66296884, 4001463623) := by decide +kernel
theorem w22GeometryArithmetic7045_1 : pluckerUGFast 265 87 87 42 352 1 = (66296884, 4001463623) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_1 root_w22GeometryArithmetic7045_1 cm_w22GeometryArithmetic7045_1 rl_w22GeometryArithmetic7045_1
  rw [show 87 + 352 = 26 + 413 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_1_0]
  rw [show 413 = 26 + 387 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_1_1]
  rw [show 387 = 26 + 361 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_1_2]
  rw [show 361 = 26 + 335 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_1_3]
  rw [show 335 = 26 + 309 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_1_4]
  rw [show 309 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_1_5]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_1_6]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_1_7]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_1_8]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_1_9]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_1_10]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_1_11]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_1_12]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_1_13]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_1_14]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_1_15]
  exact w22GeometryArithmetic7045_1_16

private theorem w22GeometryArithmetic7045_2_0 : triRankChunk 196 86 86 40 70 198 0 = 727013 := by decide +kernel
private theorem w22GeometryArithmetic7045_2_1 : triRankChunk 196 86 86 40 70 128 727013 = 6070679 := by decide +kernel
private theorem w22GeometryArithmetic7045_2_2 : triRankChunk 196 86 86 40 70 58 6070679 = 19500893 := by decide +kernel
private theorem w22GeometryArithmetic7045_2_3 : triRankChunk 196 86 86 40 58 0 19500893 = 24566072 := by decide +kernel
theorem w22GeometryArithmetic7045_2 : triRankFastB 196 267 86 86 40 = 24566072 := by
  apply triRankFastB_of_chunk
  rw [show 267 + 1 = 70 + 198 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_2_0]
  rw [show 198 = 70 + 128 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_2_1]
  rw [show 128 = 70 + 58 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_2_2]
  exact w22GeometryArithmetic7045_2_3

private def cML_w22GeometryArithmetic7045_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1147, 1186, 1224, 1261, 1297, 1332, 1366, 1399, 1431, 1462, 1492, 1521, 1549, 1576, 1602, 1627, 1651, 1674, 1696, 1717, 1737, 1756, 1774, 1791, 1807, 1822, 1836, 1849, 1861, 1872, 1882, 1891, 1899, 1906, 1912, 1917, 1921, 1924, 1926]
private def rIL_w22GeometryArithmetic7045_3 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889]
private theorem cMF_w22GeometryArithmetic7045_3 : cFastB 86 86 40 353 86 86 = 1927 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_3 : Nat.sqrt 1927 = 43 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_3 : buildCMid 86 86 40 353 (nmin (267 + 1) 86) 0 = cML_w22GeometryArithmetic7045_3 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_3 : buildRInf 1 1927 200 1 = rIL_w22GeometryArithmetic7045_3 := by decide +kernel
private theorem w22GeometryArithmetic7045_3_0 : pluckerChunk 267 86 86 40 353 1 43 cML_w22GeometryArithmetic7045_3 rIL_w22GeometryArithmetic7045_3 1927 26 413 0 0 = (440671, 1685466) := by decide +kernel
private theorem w22GeometryArithmetic7045_3_1 : pluckerChunk 267 86 86 40 353 1 43 cML_w22GeometryArithmetic7045_3 rIL_w22GeometryArithmetic7045_3 1927 26 387 440671 1685466 = (3098547, 18638772) := by decide +kernel
private theorem w22GeometryArithmetic7045_3_2 : pluckerChunk 267 86 86 40 353 1 43 cML_w22GeometryArithmetic7045_3 rIL_w22GeometryArithmetic7045_3 1927 26 361 3098547 18638772 = (9671909, 79692036) := by decide +kernel
private theorem w22GeometryArithmetic7045_3_3 : pluckerChunk 267 86 86 40 353 1 43 cML_w22GeometryArithmetic7045_3 rIL_w22GeometryArithmetic7045_3 1927 26 335 9671909 79692036 = (19976446, 224291204) := by decide +kernel
private theorem w22GeometryArithmetic7045_3_4 : pluckerChunk 267 86 86 40 353 1 43 cML_w22GeometryArithmetic7045_3 rIL_w22GeometryArithmetic7045_3 1927 26 309 19976446 224291204 = (29895614, 492555133) := by decide +kernel
private theorem w22GeometryArithmetic7045_3_5 : pluckerChunk 267 86 86 40 353 1 43 cML_w22GeometryArithmetic7045_3 rIL_w22GeometryArithmetic7045_3 1927 26 283 29895614 492555133 = (38793899, 910460982) := by decide +kernel
private theorem w22GeometryArithmetic7045_3_6 : pluckerChunk 267 86 86 40 353 1 43 cML_w22GeometryArithmetic7045_3 rIL_w22GeometryArithmetic7045_3 1927 26 257 38793899 910460982 = (46442003, 1458496073) := by decide +kernel
private theorem w22GeometryArithmetic7045_3_7 : pluckerChunk 267 86 86 40 353 1 43 cML_w22GeometryArithmetic7045_3 rIL_w22GeometryArithmetic7045_3 1927 26 231 46442003 1458496073 = (52788330, 2077201979) := by decide +kernel
private theorem w22GeometryArithmetic7045_3_8 : pluckerChunk 267 86 86 40 353 1 43 cML_w22GeometryArithmetic7045_3 rIL_w22GeometryArithmetic7045_3 1927 26 205 52788330 2077201979 = (57832005, 2698951237) := by decide +kernel
private theorem w22GeometryArithmetic7045_3_9 : pluckerChunk 267 86 86 40 353 1 43 cML_w22GeometryArithmetic7045_3 rIL_w22GeometryArithmetic7045_3 1927 26 179 57832005 2698951237 = (61573028, 3256005943) := by decide +kernel
private theorem w22GeometryArithmetic7045_3_10 : pluckerChunk 267 86 86 40 353 1 43 cML_w22GeometryArithmetic7045_3 rIL_w22GeometryArithmetic7045_3 1927 26 153 61573028 3256005943 = (64016554, 3681602236) := by decide +kernel
private theorem w22GeometryArithmetic7045_3_11 : pluckerChunk 267 86 86 40 353 1 43 cML_w22GeometryArithmetic7045_3 rIL_w22GeometryArithmetic7045_3 1927 26 127 64016554 3681602236 = (65263774, 3929763096) := by decide +kernel
private theorem w22GeometryArithmetic7045_3_12 : pluckerChunk 267 86 86 40 353 1 43 cML_w22GeometryArithmetic7045_3 rIL_w22GeometryArithmetic7045_3 1927 26 101 65263774 3929763096 = (65631011, 4011965631) := by decide +kernel
private theorem w22GeometryArithmetic7045_3_13 : pluckerChunk 267 86 86 40 353 1 43 cML_w22GeometryArithmetic7045_3 rIL_w22GeometryArithmetic7045_3 1927 26 75 65631011 4011965631 = (65645978, 4015690130) := by decide +kernel
private theorem w22GeometryArithmetic7045_3_14 : pluckerChunk 267 86 86 40 353 1 43 cML_w22GeometryArithmetic7045_3 rIL_w22GeometryArithmetic7045_3 1927 26 49 65645978 4015690130 = (65645978, 4015690130) := by decide +kernel
private theorem w22GeometryArithmetic7045_3_15 : pluckerChunk 267 86 86 40 353 1 43 cML_w22GeometryArithmetic7045_3 rIL_w22GeometryArithmetic7045_3 1927 26 23 65645978 4015690130 = (65645978, 4015690130) := by decide +kernel
private theorem w22GeometryArithmetic7045_3_16 : pluckerChunk 267 86 86 40 353 1 43 cML_w22GeometryArithmetic7045_3 rIL_w22GeometryArithmetic7045_3 1927 23 0 65645978 4015690130 = (65645978, 4015690130) := by decide +kernel
theorem w22GeometryArithmetic7045_3 : pluckerUGFast 267 86 86 40 353 1 = (65645978, 4015690130) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_3 root_w22GeometryArithmetic7045_3 cm_w22GeometryArithmetic7045_3 rl_w22GeometryArithmetic7045_3
  rw [show 86 + 353 = 26 + 413 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_3_0]
  rw [show 413 = 26 + 387 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_3_1]
  rw [show 387 = 26 + 361 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_3_2]
  rw [show 361 = 26 + 335 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_3_3]
  rw [show 335 = 26 + 309 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_3_4]
  rw [show 309 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_3_5]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_3_6]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_3_7]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_3_8]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_3_9]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_3_10]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_3_11]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_3_12]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_3_13]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_3_14]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_3_15]
  exact w22GeometryArithmetic7045_3_16

private theorem w22GeometryArithmetic7045_4_0 : triRankChunk 323 143 143 67 70 370 0 = 1288406 := by decide +kernel
private theorem w22GeometryArithmetic7045_4_1 : triRankChunk 323 143 143 67 70 300 1288406 = 9961752 := by decide +kernel
private theorem w22GeometryArithmetic7045_4_2 : triRankChunk 323 143 143 67 70 230 9961752 = 34240453 := by decide +kernel
private theorem w22GeometryArithmetic7045_4_3 : triRankChunk 323 143 143 67 70 160 34240453 = 81435734 := by decide +kernel
private theorem w22GeometryArithmetic7045_4_4 : triRankChunk 323 143 143 67 70 90 81435734 = 148418254 := by decide +kernel
private theorem w22GeometryArithmetic7045_4_5 : triRankChunk 323 143 143 67 70 20 148418254 = 179530577 := by decide +kernel
private theorem w22GeometryArithmetic7045_4_6 : triRankChunk 323 143 143 67 20 0 179530577 = 180006052 := by decide +kernel
theorem w22GeometryArithmetic7045_4 : triRankFastB 323 439 143 143 67 = 180006052 := by
  apply triRankFastB_of_chunk
  rw [show 439 + 1 = 70 + 370 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_4_0]
  rw [show 370 = 70 + 300 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_4_1]
  rw [show 300 = 70 + 230 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_4_2]
  rw [show 230 = 70 + 160 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_4_3]
  rw [show 160 = 70 + 90 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_4_4]
  rw [show 90 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_4_5]
  exact w22GeometryArithmetic7045_4_6

private def cML_w22GeometryArithmetic7045_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2414, 2482, 2550, 2618, 2686, 2754, 2822, 2890, 2958, 3025, 3091, 3156, 3220, 3283, 3345, 3406, 3466, 3525, 3583, 3640, 3696, 3751, 3805, 3858, 3910, 3961, 4011, 4060, 4108, 4155, 4201, 4246, 4290, 4333, 4375, 4416, 4456, 4495, 4533, 4570, 4606, 4641, 4675, 4708, 4740, 4771, 4801, 4830, 4858, 4885, 4911, 4936, 4960, 4983, 5005, 5026, 5046, 5065, 5083, 5100, 5116, 5131, 5145, 5158, 5170, 5181, 5191, 5200, 5208, 5215, 5221, 5226, 5230, 5233, 5235]
private def rIL_w22GeometryArithmetic7045_5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193, 2241, 2289, 2338, 2387, 2437, 2487, 2538, 2589, 2641, 2693, 2746, 2799, 2853, 2907, 2962, 3017, 3073, 3129, 3186, 3243, 3301, 3359, 3418, 3477, 3537, 3597, 3658, 3719, 3781, 3843, 3906, 3969, 4033, 4097, 4162, 4227, 4293, 4359, 4426, 4493, 4561, 4629, 4698, 4767, 4837, 4907, 4978, 5049, 5121, 5193]
private theorem cMF_w22GeometryArithmetic7045_5 : cFastB 143 143 67 582 143 143 = 5236 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_5 : Nat.sqrt 5236 = 72 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_5 : buildCMid 143 143 67 582 (nmin (439 + 1) 143) 0 = cML_w22GeometryArithmetic7045_5 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_5 : buildRInf 6 5236 200 1 = rIL_w22GeometryArithmetic7045_5 := by decide +kernel
private theorem w22GeometryArithmetic7045_5_0 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 699 0 0 = (729414, 6433734) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_1 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 673 729414 6433734 = (5228298, 57494139) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_2 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 647 5228298 57494139 = (16662529, 219856658) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_3 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 621 16662529 219856658 = (37779089, 582190902) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_4 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 595 37779089 582190902 = (70906066, 1251089740) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_5 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 569 70906066 1251089740 = (115923363, 2345096201) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_6 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 543 115923363 2345096201 = (161258078, 3972990489) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_7 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 517 161258078 3972990489 = (204288697, 6230854556) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_8 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 491 204288697 6230854556 = (244445296, 9170995934) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_9 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 465 244445296 9170995934 = (281309408, 12752353801) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_10 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 439 281309408 12752353801 = (314676078, 16847132885) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_11 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 413 314676078 16847132885 = (344503538, 21280586949) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_12 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 387 344503538 21280586949 = (370791462, 25868721981) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_13 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 361 370791462 25868721981 = (393539850, 30427482109) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_14 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 335 393539850 30427482109 = (412748702, 34772811461) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_15 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 309 412748702 34772811461 = (428418018, 38720654165) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_16 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 283 428418018 38720654165 = (440548207, 42087073777) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_17 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 257 440548207 42087073777 = (449204426, 44708723300) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_18 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 231 449204426 44708723300 = (454686825, 46507797546) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_19 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 205 454686825 46507797546 = (457531472, 47514757298) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_20 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 179 457531472 47514757298 = (458502923, 47885274823) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_21 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 153 458502923 47885274823 = (458591013, 47921353264) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_22 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 127 458591013 47921353264 = (458591013, 47921353264) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_23 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 101 458591013 47921353264 = (458591013, 47921353264) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_24 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 75 458591013 47921353264 = (458591013, 47921353264) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_25 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 49 458591013 47921353264 = (458591013, 47921353264) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_26 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 26 23 458591013 47921353264 = (458591013, 47921353264) := by decide +kernel
private theorem w22GeometryArithmetic7045_5_27 : pluckerChunk 439 143 143 67 582 6 72 cML_w22GeometryArithmetic7045_5 rIL_w22GeometryArithmetic7045_5 5236 23 0 458591013 47921353264 = (458591013, 47921353264) := by decide +kernel
theorem w22GeometryArithmetic7045_5 : pluckerUGFast 439 143 143 67 582 6 = (458591013, 47921353264) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_5 root_w22GeometryArithmetic7045_5 cm_w22GeometryArithmetic7045_5 rl_w22GeometryArithmetic7045_5
  rw [show 143 + 582 = 26 + 699 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_0]
  rw [show 699 = 26 + 673 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_1]
  rw [show 673 = 26 + 647 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_2]
  rw [show 647 = 26 + 621 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_3]
  rw [show 621 = 26 + 595 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_4]
  rw [show 595 = 26 + 569 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_5]
  rw [show 569 = 26 + 543 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_6]
  rw [show 543 = 26 + 517 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_7]
  rw [show 517 = 26 + 491 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_8]
  rw [show 491 = 26 + 465 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_9]
  rw [show 465 = 26 + 439 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_10]
  rw [show 439 = 26 + 413 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_11]
  rw [show 413 = 26 + 387 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_12]
  rw [show 387 = 26 + 361 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_13]
  rw [show 361 = 26 + 335 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_14]
  rw [show 335 = 26 + 309 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_15]
  rw [show 309 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_16]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_17]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_18]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_19]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_20]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_21]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_22]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_23]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_24]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_25]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_5_26]
  exact w22GeometryArithmetic7045_5_27

end Koala7000.MiddleBanks

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w22GeometryArithmetic7045_6_0 : triRankChunk 366 162 162 78 70 429 0 = 1456922 := by decide +kernel
private theorem w22GeometryArithmetic7045_6_1 : triRankChunk 366 162 162 78 70 359 1456922 = 11091061 := by decide +kernel
private theorem w22GeometryArithmetic7045_6_2 : triRankChunk 366 162 162 78 70 289 11091061 = 38181449 := by decide +kernel
private theorem w22GeometryArithmetic7045_6_3 : triRankChunk 366 162 162 78 70 219 38181449 = 91837920 := by decide +kernel
private theorem w22GeometryArithmetic7045_6_4 : triRankChunk 366 162 162 78 70 149 91837920 = 177525680 := by decide +kernel
private theorem w22GeometryArithmetic7045_6_5 : triRankChunk 366 162 162 78 70 79 177525680 = 269994195 := by decide +kernel
private theorem w22GeometryArithmetic7045_6_6 : triRankChunk 366 162 162 78 70 9 269994195 = 296170695 := by decide +kernel
private theorem w22GeometryArithmetic7045_6_7 : triRankChunk 366 162 162 78 9 0 296170695 = 296230095 := by decide +kernel
theorem w22GeometryArithmetic7045_6 : triRankFastB 366 498 162 162 78 = 296230095 := by
  apply triRankFastB_of_chunk
  rw [show 498 + 1 = 70 + 429 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_6_0]
  rw [show 429 = 70 + 359 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_6_1]
  rw [show 359 = 70 + 289 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_6_2]
  rw [show 289 = 70 + 219 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_6_3]
  rw [show 219 = 70 + 149 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_6_4]
  rw [show 149 = 70 + 79 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_6_5]
  rw [show 79 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_6_6]
  exact w22GeometryArithmetic7045_6_7

private def cML_w22GeometryArithmetic7045_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3239, 3318, 3397, 3476, 3555, 3634, 3712, 3789, 3865, 3940, 4014, 4087, 4159, 4230, 4300, 4369, 4437, 4504, 4570, 4635, 4699, 4762, 4824, 4885, 4945, 5004, 5062, 5119, 5175, 5230, 5284, 5337, 5389, 5440, 5490, 5539, 5587, 5634, 5680, 5725, 5769, 5812, 5854, 5895, 5935, 5974, 6012, 6049, 6085, 6120, 6154, 6187, 6219, 6250, 6280, 6309, 6337, 6364, 6390, 6415, 6439, 6462, 6484, 6505, 6525, 6544, 6562, 6579, 6595, 6610, 6624, 6637, 6649, 6660, 6670, 6679, 6687, 6694, 6700, 6705, 6709, 6712, 6714]
private def rIL_w22GeometryArithmetic7045_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314, 4381, 4448, 4516, 4584, 4653, 4722, 4792, 4862, 4933, 5004, 5076, 5148, 5221, 5294, 5368, 5442, 5517, 5592, 5668, 5744, 5821, 5898, 5976, 6054, 6133, 6212, 6292, 6372, 6453, 6534, 6616, 6698]
private theorem cMF_w22GeometryArithmetic7045_7 : cFastB 162 162 78 660 162 162 = 6715 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_7 : Nat.sqrt 6715 = 81 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_7 : buildCMid 162 162 78 660 (nmin (498 + 1) 162) 0 = cML_w22GeometryArithmetic7045_7 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_7 : buildRInf 8 6715 200 1 = rIL_w22GeometryArithmetic7045_7 := by decide +kernel
private theorem w22GeometryArithmetic7045_7_0 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 796 0 0 = (827967, 8958291) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_1 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 770 827967 8958291 = (5955219, 77378649) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_2 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 744 5955219 77378649 = (19048549, 289288423) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_3 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 718 19048549 289288423 = (43355855, 754212631) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_4 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 692 43355855 754212631 = (81706141, 1603102995) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_5 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 666 81706141 1603102995 = (136509516, 2984267889) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_6 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 640 136509516 2984267889 = (203651548, 5051697117) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_7 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 614 203651548 5051697117 = (268989665, 7938659645) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_8 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 588 268989665 7938659645 = (331249527, 11764676133) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_9 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 562 331249527 11764676133 = (389783171, 16590826552) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_10 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 536 389783171 16590826552 = (444116858, 22364331911) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_11 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 510 444116858 22364331911 = (493991560, 28931355165) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_12 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 484 493991560 28931355165 = (539329411, 36075970864) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_13 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 458 539329411 36075970864 = (580127922, 43562687855) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_14 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 432 580127922 43562687855 = (616387093, 51155460458) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_15 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 406 616387093 51155460458 = (648106924, 58618242993) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_16 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 380 648106924 58618242993 = (675287415, 65714989780) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_17 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 354 675287415 65714989780 = (697928566, 72209655139) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_18 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 328 697928566 72209655139 = (716030393, 77866198622) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_19 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 302 716030393 77866198622 = (729634618, 82463292035) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_20 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 276 729634618 82463292035 = (739018759, 85872045138) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_21 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 250 739018759 85872045138 = (744710081, 88085186540) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_22 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 224 744710081 88085186540 = (747464352, 89229716903) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_23 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 198 747464352 89229716903 = (748265828, 89585838774) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_24 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 172 748265828 89585838774 = (748304342, 89604094850) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_25 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 146 748304342 89604094850 = (748304342, 89604094850) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_26 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 120 748304342 89604094850 = (748304342, 89604094850) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_27 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 94 748304342 89604094850 = (748304342, 89604094850) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_28 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 68 748304342 89604094850 = (748304342, 89604094850) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_29 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 42 748304342 89604094850 = (748304342, 89604094850) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_30 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 26 16 748304342 89604094850 = (748304342, 89604094850) := by decide +kernel
private theorem w22GeometryArithmetic7045_7_31 : pluckerChunk 498 162 162 78 660 8 81 cML_w22GeometryArithmetic7045_7 rIL_w22GeometryArithmetic7045_7 6715 16 0 748304342 89604094850 = (748304342, 89604094850) := by decide +kernel
theorem w22GeometryArithmetic7045_7 : pluckerUGFast 498 162 162 78 660 8 = (748304342, 89604094850) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_7 root_w22GeometryArithmetic7045_7 cm_w22GeometryArithmetic7045_7 rl_w22GeometryArithmetic7045_7
  rw [show 162 + 660 = 26 + 796 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_0]
  rw [show 796 = 26 + 770 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_1]
  rw [show 770 = 26 + 744 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_2]
  rw [show 744 = 26 + 718 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_3]
  rw [show 718 = 26 + 692 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_4]
  rw [show 692 = 26 + 666 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_5]
  rw [show 666 = 26 + 640 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_6]
  rw [show 640 = 26 + 614 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_7]
  rw [show 614 = 26 + 588 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_8]
  rw [show 588 = 26 + 562 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_9]
  rw [show 562 = 26 + 536 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_10]
  rw [show 536 = 26 + 510 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_11]
  rw [show 510 = 26 + 484 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_12]
  rw [show 484 = 26 + 458 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_13]
  rw [show 458 = 26 + 432 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_14]
  rw [show 432 = 26 + 406 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_15]
  rw [show 406 = 26 + 380 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_16]
  rw [show 380 = 26 + 354 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_17]
  rw [show 354 = 26 + 328 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_18]
  rw [show 328 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_19]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_20]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_21]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_22]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_23]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_24]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_25]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_26]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_27]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_28]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_29]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_7_30]
  exact w22GeometryArithmetic7045_7_31

private theorem w22GeometryArithmetic7045_8_0 : triRankChunk 372 165 165 78 70 437 0 = 1513577 := by decide +kernel
private theorem w22GeometryArithmetic7045_8_1 : triRankChunk 372 165 165 78 70 367 1513577 = 11371366 := by decide +kernel
private theorem w22GeometryArithmetic7045_8_2 : triRankChunk 372 165 165 78 70 297 11371366 = 39011661 := by decide +kernel
private theorem w22GeometryArithmetic7045_8_3 : triRankChunk 372 165 165 78 70 227 39011661 = 93754990 := by decide +kernel
private theorem w22GeometryArithmetic7045_8_4 : triRankChunk 372 165 165 78 70 157 93754990 = 181570846 := by decide +kernel
private theorem w22GeometryArithmetic7045_8_5 : triRankChunk 372 165 165 78 70 87 181570846 = 281665736 := by decide +kernel
private theorem w22GeometryArithmetic7045_8_6 : triRankChunk 372 165 165 78 70 17 281665736 = 316203296 := by decide +kernel
private theorem w22GeometryArithmetic7045_8_7 : triRankChunk 372 165 165 78 17 0 316203296 = 316552136 := by decide +kernel
theorem w22GeometryArithmetic7045_8 : triRankFastB 372 506 165 165 78 = 316552136 := by
  apply triRankFastB_of_chunk
  rw [show 506 + 1 = 70 + 437 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_8_0]
  rw [show 437 = 70 + 367 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_8_1]
  rw [show 367 = 70 + 297 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_8_2]
  rw [show 297 = 70 + 227 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_8_3]
  rw [show 227 = 70 + 157 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_8_4]
  rw [show 157 = 70 + 87 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_8_5]
  rw [show 87 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_8_6]
  exact w22GeometryArithmetic7045_8_7

private def cML_w22GeometryArithmetic7045_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3239, 3318, 3397, 3476, 3555, 3634, 3713, 3792, 3871, 3949, 4026, 4102, 4177, 4251, 4324, 4396, 4467, 4537, 4606, 4674, 4741, 4807, 4872, 4936, 4999, 5061, 5122, 5182, 5241, 5299, 5356, 5412, 5467, 5521, 5574, 5626, 5677, 5727, 5776, 5824, 5871, 5917, 5962, 6006, 6049, 6091, 6132, 6172, 6211, 6249, 6286, 6322, 6357, 6391, 6424, 6456, 6487, 6517, 6546, 6574, 6601, 6627, 6652, 6676, 6699, 6721, 6742, 6762, 6781, 6799, 6816, 6832, 6847, 6861, 6874, 6886, 6897, 6907, 6916, 6924, 6931, 6937, 6942, 6946, 6949, 6951]
private def rIL_w22GeometryArithmetic7045_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489, 4557, 4626, 4695, 4765, 4835, 4906, 4977, 5049, 5121, 5194, 5267, 5341, 5415, 5490, 5565, 5641, 5717, 5794, 5871, 5949, 6027, 6106, 6185, 6265, 6345, 6426, 6507, 6589, 6671, 6754, 6837, 6921]
private theorem cMF_w22GeometryArithmetic7045_9 : cFastB 165 165 78 671 165 165 = 6952 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_9 : Nat.sqrt 6952 = 83 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_9 : buildCMid 165 165 78 671 (nmin (506 + 1) 165) 0 = cML_w22GeometryArithmetic7045_9 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_9 : buildRInf 9 6952 200 1 = rIL_w22GeometryArithmetic7045_9 := by decide +kernel
private theorem w22GeometryArithmetic7045_9_0 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 810 0 0 = (840070, 9929240) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_1 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 784 840070 9929240 = (6044490, 84580953) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_2 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 758 6044490 84580953 = (19341569, 313064149) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_3 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 732 19341569 313064149 = (44040721, 810099753) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_4 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 706 44040721 810099753 = (83032466, 1711949634) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_5 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 680 83032466 1711949634 = (138788429, 3172346559) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_6 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 654 138788429 3172346559 = (208754360, 5352504124) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_7 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 628 208754360 5352504124 = (277591739, 8390615948) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_8 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 602 277591739 8390615948 = (343280822, 12410761481) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_9 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 576 343280822 12410761481 = (405160499, 17480537936) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_10 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 550 405160499 17480537936 = (462732181, 23554739261) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_11 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 524 462732181 23554739261 = (515709441, 30483364589) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_12 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 498 515709441 30483364589 = (563992169, 38048766329) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_13 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 472 563992169 38048766329 = (607575345, 46007721749) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_14 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 446 607575345 46007721749 = (646458969, 54115854145) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_15 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 420 646458969 54115854145 = (680643041, 62128786813) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_16 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 394 680643041 62128786813 = (710127561, 69802143049) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_17 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 368 710127561 69802143049 = (734912529, 76891546149) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_18 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 342 734912529 76891546149 = (754997945, 83152619409) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_19 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 316 754997945 83152619409 = (770399934, 88346660838) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_20 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 290 770399934 88346660838 = (781329151, 92309573086) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_21 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 264 781329151 92309573086 = (788267940, 95002744531) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_22 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 238 788267940 95002744531 = (791928129, 96519795868) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_23 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 212 791928129 96519795868 = (793250034, 97105018683) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_24 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 186 793250034 97105018683 = (793401801, 97176648624) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_25 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 160 793401801 97176648624 = (793401801, 97176648624) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_26 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 134 793401801 97176648624 = (793401801, 97176648624) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_27 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 108 793401801 97176648624 = (793401801, 97176648624) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_28 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 82 793401801 97176648624 = (793401801, 97176648624) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_29 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 56 793401801 97176648624 = (793401801, 97176648624) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_30 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 30 793401801 97176648624 = (793401801, 97176648624) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_31 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 26 4 793401801 97176648624 = (793401801, 97176648624) := by decide +kernel
private theorem w22GeometryArithmetic7045_9_32 : pluckerChunk 506 165 165 78 671 9 83 cML_w22GeometryArithmetic7045_9 rIL_w22GeometryArithmetic7045_9 6952 4 0 793401801 97176648624 = (793401801, 97176648624) := by decide +kernel
theorem w22GeometryArithmetic7045_9 : pluckerUGFast 506 165 165 78 671 9 = (793401801, 97176648624) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_9 root_w22GeometryArithmetic7045_9 cm_w22GeometryArithmetic7045_9 rl_w22GeometryArithmetic7045_9
  rw [show 165 + 671 = 26 + 810 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_0]
  rw [show 810 = 26 + 784 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_1]
  rw [show 784 = 26 + 758 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_2]
  rw [show 758 = 26 + 732 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_3]
  rw [show 732 = 26 + 706 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_4]
  rw [show 706 = 26 + 680 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_5]
  rw [show 680 = 26 + 654 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_6]
  rw [show 654 = 26 + 628 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_7]
  rw [show 628 = 26 + 602 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_8]
  rw [show 602 = 26 + 576 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_9]
  rw [show 576 = 26 + 550 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_10]
  rw [show 550 = 26 + 524 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_11]
  rw [show 524 = 26 + 498 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_12]
  rw [show 498 = 26 + 472 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_13]
  rw [show 472 = 26 + 446 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_14]
  rw [show 446 = 26 + 420 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_15]
  rw [show 420 = 26 + 394 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_16]
  rw [show 394 = 26 + 368 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_17]
  rw [show 368 = 26 + 342 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_18]
  rw [show 342 = 26 + 316 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_19]
  rw [show 316 = 26 + 290 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_20]
  rw [show 290 = 26 + 264 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_21]
  rw [show 264 = 26 + 238 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_22]
  rw [show 238 = 26 + 212 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_23]
  rw [show 212 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_24]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_25]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_26]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_27]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_28]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_29]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_30]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_9_31]
  exact w22GeometryArithmetic7045_9_32

private theorem w22GeometryArithmetic7045_10_0 : triRankChunk 375 167 167 79 70 441 0 = 1572276 := by decide +kernel
private theorem w22GeometryArithmetic7045_10_1 : triRankChunk 375 167 167 79 70 371 1572276 = 11656997 := by decide +kernel
private theorem w22GeometryArithmetic7045_10_2 : triRankChunk 375 167 167 79 70 301 11656997 = 39806793 := by decide +kernel
private theorem w22GeometryArithmetic7045_10_3 : triRankChunk 375 167 167 79 70 231 39806793 = 95483019 := by decide +kernel
private theorem w22GeometryArithmetic7045_10_4 : triRankChunk 375 167 167 79 70 161 95483019 = 184938855 := by decide +kernel
private theorem w22GeometryArithmetic7045_10_5 : triRankChunk 375 167 167 79 70 91 184938855 = 289122410 := by decide +kernel
private theorem w22GeometryArithmetic7045_10_6 : triRankChunk 375 167 167 79 70 21 289122410 = 328304529 := by decide +kernel
private theorem w22GeometryArithmetic7045_10_7 : triRankChunk 375 167 167 79 21 0 328304529 = 328942089 := by decide +kernel
theorem w22GeometryArithmetic7045_10 : triRankFastB 375 510 167 167 79 = 328942089 := by
  apply triRankFastB_of_chunk
  rw [show 510 + 1 = 70 + 441 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_10_0]
  rw [show 441 = 70 + 371 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_10_1]
  rw [show 371 = 70 + 301 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_10_2]
  rw [show 301 = 70 + 231 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_10_3]
  rw [show 231 = 70 + 161 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_10_4]
  rw [show 161 = 70 + 91 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_10_5]
  rw [show 91 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_10_6]
  exact w22GeometryArithmetic7045_10_7

private def cML_w22GeometryArithmetic7045_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3240, 3320, 3400, 3480, 3560, 3640, 3720, 3800, 3880, 3960, 4039, 4117, 4194, 4270, 4345, 4419, 4492, 4564, 4635, 4705, 4774, 4842, 4909, 4975, 5040, 5104, 5167, 5229, 5290, 5350, 5409, 5467, 5524, 5580, 5635, 5689, 5742, 5794, 5845, 5895, 5944, 5992, 6039, 6085, 6130, 6174, 6217, 6259, 6300, 6340, 6379, 6417, 6454, 6490, 6525, 6559, 6592, 6624, 6655, 6685, 6714, 6742, 6769, 6795, 6820, 6844, 6867, 6889, 6910, 6930, 6949, 6967, 6984, 7000, 7015, 7029, 7042, 7054, 7065, 7075, 7084, 7092, 7099, 7105, 7110, 7114, 7117, 7119]
private def rIL_w22GeometryArithmetic7045_11 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371, 2420, 2470, 2520, 2571, 2622, 2674, 2726, 2779, 2832, 2886, 2940, 2995, 3050, 3106, 3162, 3219, 3276, 3334, 3392, 3451, 3510, 3570, 3630, 3691, 3752, 3814, 3876, 3939, 4002, 4066, 4130, 4195, 4260, 4326, 4392, 4459, 4526, 4594, 4662, 4731, 4800, 4870, 4940, 5011, 5082, 5154, 5226, 5299, 5372, 5446, 5520, 5595, 5670, 5746, 5822, 5899, 5976, 6054, 6132, 6211, 6290, 6370, 6450, 6531, 6612, 6694, 6776, 6859, 6942, 7026, 7110]
private theorem cMF_w22GeometryArithmetic7045_11 : cFastB 167 167 79 677 167 167 = 7120 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_11 : Nat.sqrt 7120 = 84 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_11 : buildCMid 167 167 79 677 (nmin (510 + 1) 167) 0 = cML_w22GeometryArithmetic7045_11 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_11 : buildRInf 4 7120 200 1 = rIL_w22GeometryArithmetic7045_11 := by decide +kernel
private theorem w22GeometryArithmetic7045_11_0 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 818 0 0 = (855631, 5834919) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_1 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 792 855631 5834919 = (6159267, 55388013) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_2 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 766 6159267 55388013 = (19718309, 220550403) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_3 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 740 19718309 220550403 = (44921263, 601605067) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_4 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 714 44921263 601605067 = (84737741, 1323155855) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_5 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 688 84737741 1323155855 = (141718460, 2530057457) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_6 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 662 141718460 2530057457 = (214362450, 4380197450) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_7 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 636 214362450 4380197450 = (286866115, 7020401961) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_8 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 610 286866115 7020401961 = (356572282, 10589622180) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_9 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 584 356572282 10589622180 = (422800721, 15198832747) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_10 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 558 422800721 15198832747 = (484915306, 20880988619) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_11 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 532 484915306 20880988619 = (542477199, 27549443947) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_12 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 506 542477199 27549443947 = (595270951, 35019426373) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_13 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 480 595270951 35019426373 = (643252131, 43051843103) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_14 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 454 643252131 43051843103 = (686420191, 51396531273) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_15 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 428 686420191 51396531273 = (724775131, 59803208643) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_16 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 402 724775131 59803208643 = (758316951, 68021592973) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_17 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 376 758316951 68021592973 = (787045651, 75801402023) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_18 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 350 787045651 75801402023 = (810961231, 82892353553) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_19 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 324 810961231 82892353553 = (830065762, 89044863250) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_20 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 298 830065762 89044863250 = (844446986, 94040631210) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_21 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 272 844446986 94040631210 = (854419507, 97756923222) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_22 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 246 854419507 97756923222 = (860528181, 100189740244) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_23 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 220 860528181 100189740244 = (863546352, 101472295760) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_24 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 194 863546352 101472295760 = (864475852, 101894070492) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_25 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 168 864475852 101894070492 = (864533296, 101921838630) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_26 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 142 864533296 101921838630 = (864533296, 101921838630) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_27 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 116 864533296 101921838630 = (864533296, 101921838630) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_28 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 90 864533296 101921838630 = (864533296, 101921838630) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_29 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 64 864533296 101921838630 = (864533296, 101921838630) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_30 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 38 864533296 101921838630 = (864533296, 101921838630) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_31 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 26 12 864533296 101921838630 = (864533296, 101921838630) := by decide +kernel
private theorem w22GeometryArithmetic7045_11_32 : pluckerChunk 510 167 167 79 677 4 84 cML_w22GeometryArithmetic7045_11 rIL_w22GeometryArithmetic7045_11 7120 12 0 864533296 101921838630 = (864533296, 101921838630) := by decide +kernel
theorem w22GeometryArithmetic7045_11 : pluckerUGFast 510 167 167 79 677 4 = (864533296, 101921838630) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_11 root_w22GeometryArithmetic7045_11 cm_w22GeometryArithmetic7045_11 rl_w22GeometryArithmetic7045_11
  rw [show 167 + 677 = 26 + 818 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_0]
  rw [show 818 = 26 + 792 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_1]
  rw [show 792 = 26 + 766 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_2]
  rw [show 766 = 26 + 740 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_3]
  rw [show 740 = 26 + 714 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_4]
  rw [show 714 = 26 + 688 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_5]
  rw [show 688 = 26 + 662 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_6]
  rw [show 662 = 26 + 636 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_7]
  rw [show 636 = 26 + 610 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_8]
  rw [show 610 = 26 + 584 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_9]
  rw [show 584 = 26 + 558 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_10]
  rw [show 558 = 26 + 532 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_11]
  rw [show 532 = 26 + 506 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_12]
  rw [show 506 = 26 + 480 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_13]
  rw [show 480 = 26 + 454 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_14]
  rw [show 454 = 26 + 428 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_15]
  rw [show 428 = 26 + 402 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_16]
  rw [show 402 = 26 + 376 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_17]
  rw [show 376 = 26 + 350 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_18]
  rw [show 350 = 26 + 324 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_19]
  rw [show 324 = 26 + 298 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_20]
  rw [show 298 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_21]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_22]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_23]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_24]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_25]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_26]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_27]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_28]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_29]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_30]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_11_31]
  exact w22GeometryArithmetic7045_11_32

end Koala7000.MiddleBanks

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w22GeometryArithmetic7045_12_0 : triRankChunk 44 18 18 8 61 0 0 = 67274 := by decide +kernel
theorem w22GeometryArithmetic7045_12 : triRankFastB 44 60 18 18 8 = 67274 := by
  apply triRankFastB_of_chunk
  exact w22GeometryArithmetic7045_12_0

private def cML_w22GeometryArithmetic7045_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 71, 78, 84, 89, 93, 96, 98]
private def rIL_w22GeometryArithmetic7045_13 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91]
private theorem cMF_w22GeometryArithmetic7045_13 : cFastB 18 18 8 78 18 18 = 99 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_13 : Nat.sqrt 99 = 9 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_13 : buildCMid 18 18 8 78 (nmin (60 + 1) 18) 0 = cML_w22GeometryArithmetic7045_13 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_13 : buildRInf 2 99 200 1 = rIL_w22GeometryArithmetic7045_13 := by decide +kernel
private theorem w22GeometryArithmetic7045_13_0 : pluckerChunk 60 18 18 8 78 2 9 cML_w22GeometryArithmetic7045_13 rIL_w22GeometryArithmetic7045_13 99 26 70 0 0 = (66519, 386589) := by decide +kernel
private theorem w22GeometryArithmetic7045_13_1 : pluckerChunk 60 18 18 8 78 2 9 cML_w22GeometryArithmetic7045_13 rIL_w22GeometryArithmetic7045_13 99 26 44 66519 386589 = (140523, 1963179) := by decide +kernel
private theorem w22GeometryArithmetic7045_13_2 : pluckerChunk 60 18 18 8 78 2 9 cML_w22GeometryArithmetic7045_13 rIL_w22GeometryArithmetic7045_13 99 26 18 140523 1963179 = (153627, 2515396) := by decide +kernel
private theorem w22GeometryArithmetic7045_13_3 : pluckerChunk 60 18 18 8 78 2 9 cML_w22GeometryArithmetic7045_13 rIL_w22GeometryArithmetic7045_13 99 18 0 153627 2515396 = (153627, 2515396) := by decide +kernel
theorem w22GeometryArithmetic7045_13 : pluckerUGFast 60 18 18 8 78 2 = (153627, 2515396) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_13 root_w22GeometryArithmetic7045_13 cm_w22GeometryArithmetic7045_13 rl_w22GeometryArithmetic7045_13
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_13_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_13_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_13_2]
  exact w22GeometryArithmetic7045_13_3

private theorem w22GeometryArithmetic7045_14_0 : triRankChunk 170 74 74 35 70 162 0 = 640071 := by decide +kernel
private theorem w22GeometryArithmetic7045_14_1 : triRankChunk 170 74 74 35 70 92 640071 = 5301545 := by decide +kernel
private theorem w22GeometryArithmetic7045_14_2 : triRankChunk 170 74 74 35 70 22 5301545 = 13558183 := by decide +kernel
private theorem w22GeometryArithmetic7045_14_3 : triRankChunk 170 74 74 35 22 0 13558183 = 13870385 := by decide +kernel
theorem w22GeometryArithmetic7045_14 : triRankFastB 170 231 74 74 35 = 13870385 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 70 + 162 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_14_0]
  rw [show 162 = 70 + 92 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_14_1]
  rw [show 92 = 70 + 22 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_14_2]
  exact w22GeometryArithmetic7045_14_3

private def cML_w22GeometryArithmetic7045_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 845, 879, 912, 944, 975, 1005, 1034, 1062, 1089, 1115, 1140, 1164, 1187, 1209, 1230, 1250, 1269, 1287, 1304, 1320, 1335, 1349, 1362, 1374, 1385, 1395, 1404, 1412, 1419, 1425, 1430, 1434, 1437, 1439]
private def rIL_w22GeometryArithmetic7045_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200, 1261, 1323, 1387]
private theorem cMF_w22GeometryArithmetic7045_15 : cFastB 74 74 35 305 74 74 = 1440 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_15 : Nat.sqrt 1440 = 37 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_15 : buildCMid 74 74 35 305 (nmin (231 + 1) 74) 0 = cML_w22GeometryArithmetic7045_15 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_15 : buildRInf 76 1440 200 1 = rIL_w22GeometryArithmetic7045_15 := by decide +kernel
private theorem w22GeometryArithmetic7045_15_0 : pluckerChunk 231 74 74 35 305 76 37 cML_w22GeometryArithmetic7045_15 rIL_w22GeometryArithmetic7045_15 1440 26 353 0 0 = (248752, 19609932) := by decide +kernel
private theorem w22GeometryArithmetic7045_15_1 : pluckerChunk 231 74 74 35 305 76 37 cML_w22GeometryArithmetic7045_15 rIL_w22GeometryArithmetic7045_15 1440 26 327 248752 19609932 = (1682964, 136410531) := by decide +kernel
private theorem w22GeometryArithmetic7045_15_2 : pluckerChunk 231 74 74 35 305 76 37 cML_w22GeometryArithmetic7045_15 rIL_w22GeometryArithmetic7045_15 1440 26 301 1682964 136410531 = (4993878, 417045146) := by decide +kernel
private theorem w22GeometryArithmetic7045_15_3 : pluckerChunk 231 74 74 35 305 76 37 cML_w22GeometryArithmetic7045_15 rIL_w22GeometryArithmetic7045_15 1440 26 275 4993878 417045146 = (8483751, 772669892) := by decide +kernel
private theorem w22GeometryArithmetic7045_15_4 : pluckerChunk 231 74 74 35 305 76 37 cML_w22GeometryArithmetic7045_15 rIL_w22GeometryArithmetic7045_15 1440 26 249 8483751 772669892 = (11000005, 1094633560) := by decide +kernel
private theorem w22GeometryArithmetic7045_15_5 : pluckerChunk 231 74 74 35 305 76 37 cML_w22GeometryArithmetic7045_15 rIL_w22GeometryArithmetic7045_15 1440 26 223 11000005 1094633560 = (12542819, 1332311404) := by decide +kernel
private theorem w22GeometryArithmetic7045_15_6 : pluckerChunk 231 74 74 35 305 76 37 cML_w22GeometryArithmetic7045_15 rIL_w22GeometryArithmetic7045_15 1440 26 197 12542819 1332311404 = (13145408, 1440970327) := by decide +kernel
private theorem w22GeometryArithmetic7045_15_7 : pluckerChunk 231 74 74 35 305 76 37 cML_w22GeometryArithmetic7045_15 rIL_w22GeometryArithmetic7045_15 1440 26 171 13145408 1440970327 = (13192412, 1450661377) := by decide +kernel
private theorem w22GeometryArithmetic7045_15_8 : pluckerChunk 231 74 74 35 305 76 37 cML_w22GeometryArithmetic7045_15 rIL_w22GeometryArithmetic7045_15 1440 26 145 13192412 1450661377 = (13192412, 1450661377) := by decide +kernel
private theorem w22GeometryArithmetic7045_15_9 : pluckerChunk 231 74 74 35 305 76 37 cML_w22GeometryArithmetic7045_15 rIL_w22GeometryArithmetic7045_15 1440 26 119 13192412 1450661377 = (13192412, 1450661377) := by decide +kernel
private theorem w22GeometryArithmetic7045_15_10 : pluckerChunk 231 74 74 35 305 76 37 cML_w22GeometryArithmetic7045_15 rIL_w22GeometryArithmetic7045_15 1440 26 93 13192412 1450661377 = (13192412, 1450661377) := by decide +kernel
private theorem w22GeometryArithmetic7045_15_11 : pluckerChunk 231 74 74 35 305 76 37 cML_w22GeometryArithmetic7045_15 rIL_w22GeometryArithmetic7045_15 1440 26 67 13192412 1450661377 = (13192412, 1450661377) := by decide +kernel
private theorem w22GeometryArithmetic7045_15_12 : pluckerChunk 231 74 74 35 305 76 37 cML_w22GeometryArithmetic7045_15 rIL_w22GeometryArithmetic7045_15 1440 26 41 13192412 1450661377 = (13192412, 1450661377) := by decide +kernel
private theorem w22GeometryArithmetic7045_15_13 : pluckerChunk 231 74 74 35 305 76 37 cML_w22GeometryArithmetic7045_15 rIL_w22GeometryArithmetic7045_15 1440 26 15 13192412 1450661377 = (13192412, 1450661377) := by decide +kernel
private theorem w22GeometryArithmetic7045_15_14 : pluckerChunk 231 74 74 35 305 76 37 cML_w22GeometryArithmetic7045_15 rIL_w22GeometryArithmetic7045_15 1440 15 0 13192412 1450661377 = (13192412, 1450661377) := by decide +kernel
theorem w22GeometryArithmetic7045_15 : pluckerUGFast 231 74 74 35 305 76 = (13192412, 1450661377) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_15 root_w22GeometryArithmetic7045_15 cm_w22GeometryArithmetic7045_15 rl_w22GeometryArithmetic7045_15
  rw [show 74 + 305 = 26 + 353 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_15_0]
  rw [show 353 = 26 + 327 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_15_1]
  rw [show 327 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_15_2]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_15_3]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_15_4]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_15_5]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_15_6]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_15_7]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_15_8]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_15_9]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_15_10]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_15_11]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_15_12]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_15_13]
  exact w22GeometryArithmetic7045_15_14

private def cML_w22GeometryArithmetic7045_16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 845, 879, 912, 944, 975, 1005, 1034, 1062, 1089, 1115, 1140, 1164, 1187, 1209, 1230, 1250, 1269, 1287, 1304, 1320, 1335, 1349, 1362, 1374, 1385, 1395, 1404, 1412, 1419, 1425, 1430, 1434, 1437, 1439]
private def rIL_w22GeometryArithmetic7045_16 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437]
private theorem cMF_w22GeometryArithmetic7045_16 : cFastB 74 74 35 305 74 74 = 1440 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_16 : Nat.sqrt 1440 = 37 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_16 : buildCMid 74 74 35 305 (nmin (231 + 1) 74) 0 = cML_w22GeometryArithmetic7045_16 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_16 : buildRInf 5 1440 200 1 = rIL_w22GeometryArithmetic7045_16 := by decide +kernel
private theorem w22GeometryArithmetic7045_16_0 : pluckerChunk 231 74 74 35 305 5 37 cML_w22GeometryArithmetic7045_16 rIL_w22GeometryArithmetic7045_16 1440 26 353 0 0 = (371511, 2907750) := by decide +kernel
private theorem w22GeometryArithmetic7045_16_1 : pluckerChunk 231 74 74 35 305 5 37 cML_w22GeometryArithmetic7045_16 rIL_w22GeometryArithmetic7045_16 1440 26 327 371511 2907750 = (2588427, 25947240) := by decide +kernel
private theorem w22GeometryArithmetic7045_16_2 : pluckerChunk 231 74 74 35 305 5 37 cML_w22GeometryArithmetic7045_16 rIL_w22GeometryArithmetic7045_16 1440 26 301 2588427 25947240 = (7953359, 98037998) := by decide +kernel
private theorem w22GeometryArithmetic7045_16_3 : pluckerChunk 231 74 74 35 305 5 37 cML_w22GeometryArithmetic7045_16 rIL_w22GeometryArithmetic7045_16 1440 26 275 7953359 98037998 = (14363459, 250815845) := by decide +kernel
private theorem w22GeometryArithmetic7045_16_4 : pluckerChunk 231 74 74 35 305 5 37 cML_w22GeometryArithmetic7045_16 rIL_w22GeometryArithmetic7045_16 1440 26 249 14363459 250815845 = (19982651, 500985663) := by decide +kernel
private theorem w22GeometryArithmetic7045_16_5 : pluckerChunk 231 74 74 35 305 5 37 cML_w22GeometryArithmetic7045_16 rIL_w22GeometryArithmetic7045_16 1440 26 223 19982651 500985663 = (24651602, 826311126) := by decide +kernel
private theorem w22GeometryArithmetic7045_16_6 : pluckerChunk 231 74 74 35 305 5 37 cML_w22GeometryArithmetic7045_16 rIL_w22GeometryArithmetic7045_16 1440 26 197 24651602 826311126 = (28347138, 1179290558) := by decide +kernel
private theorem w22GeometryArithmetic7045_16_7 : pluckerChunk 231 74 74 35 305 5 37 cML_w22GeometryArithmetic7045_16 rIL_w22GeometryArithmetic7045_16 1440 26 171 28347138 1179290558 = (31069234, 1509307622) := by decide +kernel
private theorem w22GeometryArithmetic7045_16_8 : pluckerChunk 231 74 74 35 305 5 37 cML_w22GeometryArithmetic7045_16 rIL_w22GeometryArithmetic7045_16 1440 26 145 31069234 1509307622 = (32818145, 1765784487) := by decide +kernel
private theorem w22GeometryArithmetic7045_16_9 : pluckerChunk 231 74 74 35 305 5 37 cML_w22GeometryArithmetic7045_16 rIL_w22GeometryArithmetic7045_16 1440 26 119 32818145 1765784487 = (33649222, 1908268137) := by decide +kernel
private theorem w22GeometryArithmetic7045_16_10 : pluckerChunk 231 74 74 35 305 5 37 cML_w22GeometryArithmetic7045_16 rIL_w22GeometryArithmetic7045_16 1440 26 93 33649222 1908268137 = (33837592, 1945132691) := by decide +kernel
private theorem w22GeometryArithmetic7045_16_11 : pluckerChunk 231 74 74 35 305 5 37 cML_w22GeometryArithmetic7045_16 rIL_w22GeometryArithmetic7045_16 1440 26 67 33837592 1945132691 = (33838974, 1945438929) := by decide +kernel
private theorem w22GeometryArithmetic7045_16_12 : pluckerChunk 231 74 74 35 305 5 37 cML_w22GeometryArithmetic7045_16 rIL_w22GeometryArithmetic7045_16 1440 26 41 33838974 1945438929 = (33838974, 1945438929) := by decide +kernel
private theorem w22GeometryArithmetic7045_16_13 : pluckerChunk 231 74 74 35 305 5 37 cML_w22GeometryArithmetic7045_16 rIL_w22GeometryArithmetic7045_16 1440 26 15 33838974 1945438929 = (33838974, 1945438929) := by decide +kernel
private theorem w22GeometryArithmetic7045_16_14 : pluckerChunk 231 74 74 35 305 5 37 cML_w22GeometryArithmetic7045_16 rIL_w22GeometryArithmetic7045_16 1440 15 0 33838974 1945438929 = (33838974, 1945438929) := by decide +kernel
theorem w22GeometryArithmetic7045_16 : pluckerUGFast 231 74 74 35 305 5 = (33838974, 1945438929) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_16 root_w22GeometryArithmetic7045_16 cm_w22GeometryArithmetic7045_16 rl_w22GeometryArithmetic7045_16
  rw [show 74 + 305 = 26 + 353 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_16_0]
  rw [show 353 = 26 + 327 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_16_1]
  rw [show 327 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_16_2]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_16_3]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_16_4]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_16_5]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_16_6]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_16_7]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_16_8]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_16_9]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_16_10]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_16_11]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_16_12]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_16_13]
  exact w22GeometryArithmetic7045_16_14

private theorem w22GeometryArithmetic7045_17_0 : triRankChunk 148 64 64 32 70 133 0 = 535304 := by decide +kernel
private theorem w22GeometryArithmetic7045_17_1 : triRankChunk 148 64 64 32 70 63 535304 = 4473659 := by decide +kernel
private theorem w22GeometryArithmetic7045_17_2 : triRankChunk 148 64 64 32 63 0 4473659 = 7982139 := by decide +kernel
theorem w22GeometryArithmetic7045_17 : triRankFastB 148 202 64 64 32 = 7982139 := by
  apply triRankFastB_of_chunk
  rw [show 202 + 1 = 70 + 133 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_17_0]
  rw [show 133 = 70 + 63 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_17_1]
  exact w22GeometryArithmetic7045_17_2

end Koala7000.MiddleBanks

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w22GeometryArithmetic7045_18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 593, 624, 654, 683, 711, 738, 764, 789, 813, 836, 858, 879, 899, 918, 936, 953, 969, 984, 998, 1011, 1023, 1034, 1044, 1053, 1061, 1068, 1074, 1079, 1083, 1086, 1088]
private def rIL_w22GeometryArithmetic7045_18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem cMF_w22GeometryArithmetic7045_18 : cFastB 64 64 32 266 64 64 = 1089 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_18 : Nat.sqrt 1089 = 33 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_18 : buildCMid 64 64 32 266 (nmin (202 + 1) 64) 0 = cML_w22GeometryArithmetic7045_18 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_18 : buildRInf 48 1089 200 1 = rIL_w22GeometryArithmetic7045_18 := by decide +kernel
private theorem w22GeometryArithmetic7045_18_0 : pluckerChunk 202 64 64 32 266 48 33 cML_w22GeometryArithmetic7045_18 rIL_w22GeometryArithmetic7045_18 1089 26 304 0 0 = (247023, 12557019) := by decide +kernel
private theorem w22GeometryArithmetic7045_18_1 : pluckerChunk 202 64 64 32 266 48 33 cML_w22GeometryArithmetic7045_18 rIL_w22GeometryArithmetic7045_18 1089 26 278 247023 12557019 = (1670211, 88612017) := by decide +kernel
private theorem w22GeometryArithmetic7045_18_2 : pluckerChunk 202 64 64 32 266 48 33 cML_w22GeometryArithmetic7045_18 rIL_w22GeometryArithmetic7045_18 1089 26 252 1670211 88612017 = (4590340, 262818076) := by decide +kernel
private theorem w22GeometryArithmetic7045_18_3 : pluckerChunk 202 64 64 32 266 48 33 cML_w22GeometryArithmetic7045_18 rIL_w22GeometryArithmetic7045_18 1089 26 226 4590340 262818076 = (7093217, 469392704) := by decide +kernel
private theorem w22GeometryArithmetic7045_18_4 : pluckerChunk 202 64 64 32 266 48 33 cML_w22GeometryArithmetic7045_18 rIL_w22GeometryArithmetic7045_18 1089 26 200 7093217 469392704 = (8859930, 661092628) := by decide +kernel
private theorem w22GeometryArithmetic7045_18_5 : pluckerChunk 202 64 64 32 266 48 33 cML_w22GeometryArithmetic7045_18 rIL_w22GeometryArithmetic7045_18 1089 26 174 8859930 661092628 = (9890480, 799636676) := by decide +kernel
private theorem w22GeometryArithmetic7045_18_6 : pluckerChunk 202 64 64 32 266 48 33 cML_w22GeometryArithmetic7045_18 rIL_w22GeometryArithmetic7045_18 1089 26 148 9890480 799636676 = (10223280, 852906139) := by decide +kernel
private theorem w22GeometryArithmetic7045_18_7 : pluckerChunk 202 64 64 32 266 48 33 cML_w22GeometryArithmetic7045_18 rIL_w22GeometryArithmetic7045_18 1089 26 122 10223280 852906139 = (10232390, 854599920) := by decide +kernel
private theorem w22GeometryArithmetic7045_18_8 : pluckerChunk 202 64 64 32 266 48 33 cML_w22GeometryArithmetic7045_18 rIL_w22GeometryArithmetic7045_18 1089 26 96 10232390 854599920 = (10232390, 854599920) := by decide +kernel
private theorem w22GeometryArithmetic7045_18_9 : pluckerChunk 202 64 64 32 266 48 33 cML_w22GeometryArithmetic7045_18 rIL_w22GeometryArithmetic7045_18 1089 26 70 10232390 854599920 = (10232390, 854599920) := by decide +kernel
private theorem w22GeometryArithmetic7045_18_10 : pluckerChunk 202 64 64 32 266 48 33 cML_w22GeometryArithmetic7045_18 rIL_w22GeometryArithmetic7045_18 1089 26 44 10232390 854599920 = (10232390, 854599920) := by decide +kernel
private theorem w22GeometryArithmetic7045_18_11 : pluckerChunk 202 64 64 32 266 48 33 cML_w22GeometryArithmetic7045_18 rIL_w22GeometryArithmetic7045_18 1089 26 18 10232390 854599920 = (10232390, 854599920) := by decide +kernel
private theorem w22GeometryArithmetic7045_18_12 : pluckerChunk 202 64 64 32 266 48 33 cML_w22GeometryArithmetic7045_18 rIL_w22GeometryArithmetic7045_18 1089 18 0 10232390 854599920 = (10232390, 854599920) := by decide +kernel
theorem w22GeometryArithmetic7045_18 : pluckerUGFast 202 64 64 32 266 48 = (10232390, 854599920) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_18 root_w22GeometryArithmetic7045_18 cm_w22GeometryArithmetic7045_18 rl_w22GeometryArithmetic7045_18
  rw [show 64 + 266 = 26 + 304 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_18_0]
  rw [show 304 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_18_1]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_18_2]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_18_3]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_18_4]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_18_5]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_18_6]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_18_7]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_18_8]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_18_9]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_18_10]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_18_11]
  exact w22GeometryArithmetic7045_18_12

private def cML_w22GeometryArithmetic7045_19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 593, 624, 654, 683, 711, 738, 764, 789, 813, 836, 858, 879, 899, 918, 936, 953, 969, 984, 998, 1011, 1023, 1034, 1044, 1053, 1061, 1068, 1074, 1079, 1083, 1086, 1088]
private def rIL_w22GeometryArithmetic7045_19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055]
private theorem cMF_w22GeometryArithmetic7045_19 : cFastB 64 64 32 266 64 64 = 1089 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_19 : Nat.sqrt 1089 = 33 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_19 : buildCMid 64 64 32 266 (nmin (202 + 1) 64) 0 = cML_w22GeometryArithmetic7045_19 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_19 : buildRInf 9 1089 200 1 = rIL_w22GeometryArithmetic7045_19 := by decide +kernel
private theorem w22GeometryArithmetic7045_19_0 : pluckerChunk 202 64 64 32 266 9 33 cML_w22GeometryArithmetic7045_19 rIL_w22GeometryArithmetic7045_19 1089 26 304 0 0 = (314454, 3719736) := by decide +kernel
private theorem w22GeometryArithmetic7045_19_1 : pluckerChunk 202 64 64 32 266 9 33 cML_w22GeometryArithmetic7045_19 rIL_w22GeometryArithmetic7045_19 1089 26 278 314454 3719736 = (2167578, 30421833) := by decide +kernel
private theorem w22GeometryArithmetic7045_19_2 : pluckerChunk 202 64 64 32 266 9 33 cML_w22GeometryArithmetic7045_19 rIL_w22GeometryArithmetic7045_19 1089 26 252 2167578 30421833 = (6132165, 107081586) := by decide +kernel
private theorem w22GeometryArithmetic7045_19_3 : pluckerChunk 202 64 64 32 266 9 33 cML_w22GeometryArithmetic7045_19 rIL_w22GeometryArithmetic7045_19 1089 26 226 6132165 107081586 = (9894783, 249494082) := by decide +kernel
private theorem w22GeometryArithmetic7045_19_4 : pluckerChunk 202 64 64 32 266 9 33 cML_w22GeometryArithmetic7045_19 rIL_w22GeometryArithmetic7045_19 1089 26 200 9894783 249494082 = (12937784, 441389370) := by decide +kernel
private theorem w22GeometryArithmetic7045_19_5 : pluckerChunk 202 64 64 32 266 9 33 cML_w22GeometryArithmetic7045_19 rIL_w22GeometryArithmetic7045_19 1089 26 174 12937784 441389370 = (15244621, 646496402) := by decide +kernel
private theorem w22GeometryArithmetic7045_19_6 : pluckerChunk 202 64 64 32 266 9 33 cML_w22GeometryArithmetic7045_19 rIL_w22GeometryArithmetic7045_19 1089 26 148 15244621 646496402 = (16815294, 826534650) := by decide +kernel
private theorem w22GeometryArithmetic7045_19_7 : pluckerChunk 202 64 64 32 266 9 33 cML_w22GeometryArithmetic7045_19 rIL_w22GeometryArithmetic7045_19 1089 26 122 16815294 826534650 = (17652932, 943696901) := by decide +kernel
private theorem w22GeometryArithmetic7045_19_8 : pluckerChunk 202 64 64 32 266 9 33 cML_w22GeometryArithmetic7045_19 rIL_w22GeometryArithmetic7045_19 1089 26 96 17652932 943696901 = (17883838, 981619984) := by decide +kernel
private theorem w22GeometryArithmetic7045_19_9 : pluckerChunk 202 64 64 32 266 9 33 cML_w22GeometryArithmetic7045_19 rIL_w22GeometryArithmetic7045_19 1089 26 70 17883838 981619984 = (17889368, 982661012) := by decide +kernel
private theorem w22GeometryArithmetic7045_19_10 : pluckerChunk 202 64 64 32 266 9 33 cML_w22GeometryArithmetic7045_19 rIL_w22GeometryArithmetic7045_19 1089 26 44 17889368 982661012 = (17889368, 982661012) := by decide +kernel
private theorem w22GeometryArithmetic7045_19_11 : pluckerChunk 202 64 64 32 266 9 33 cML_w22GeometryArithmetic7045_19 rIL_w22GeometryArithmetic7045_19 1089 26 18 17889368 982661012 = (17889368, 982661012) := by decide +kernel
private theorem w22GeometryArithmetic7045_19_12 : pluckerChunk 202 64 64 32 266 9 33 cML_w22GeometryArithmetic7045_19 rIL_w22GeometryArithmetic7045_19 1089 18 0 17889368 982661012 = (17889368, 982661012) := by decide +kernel
theorem w22GeometryArithmetic7045_19 : pluckerUGFast 202 64 64 32 266 9 = (17889368, 982661012) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_19 root_w22GeometryArithmetic7045_19 cm_w22GeometryArithmetic7045_19 rl_w22GeometryArithmetic7045_19
  rw [show 64 + 266 = 26 + 304 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_19_0]
  rw [show 304 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_19_1]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_19_2]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_19_3]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_19_4]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_19_5]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_19_6]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_19_7]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_19_8]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_19_9]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_19_10]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_19_11]
  exact w22GeometryArithmetic7045_19_12

private theorem w22GeometryArithmetic7045_20_0 : triRankChunk 146 63 63 30 70 130 0 = 530788 := by decide +kernel
private theorem w22GeometryArithmetic7045_20_1 : triRankChunk 146 63 63 30 70 60 530788 = 4405223 := by decide +kernel
private theorem w22GeometryArithmetic7045_20_2 : triRankChunk 146 63 63 30 60 0 4405223 = 7525391 := by decide +kernel
theorem w22GeometryArithmetic7045_20 : triRankFastB 146 199 63 63 30 = 7525391 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 70 + 130 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_20_0]
  rw [show 130 = 70 + 60 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_20_1]
  exact w22GeometryArithmetic7045_20_2

private def cML_w22GeometryArithmetic7045_21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_w22GeometryArithmetic7045_21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_w22GeometryArithmetic7045_21 : cFastB 63 63 30 262 63 63 = 1054 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_21 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_21 : buildCMid 63 63 30 262 (nmin (199 + 1) 63) 0 = cML_w22GeometryArithmetic7045_21 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_21 : buildRInf 37 1054 200 1 = rIL_w22GeometryArithmetic7045_21 := by decide +kernel
private theorem w22GeometryArithmetic7045_21_0 : pluckerChunk 199 63 63 30 262 37 32 cML_w22GeometryArithmetic7045_21 rIL_w22GeometryArithmetic7045_21 1054 26 299 0 0 = (260855, 10390470) := by decide +kernel
private theorem w22GeometryArithmetic7045_21_1 : pluckerChunk 199 63 63 30 262 37 32 cML_w22GeometryArithmetic7045_21 rIL_w22GeometryArithmetic7045_21 1054 26 273 260855 10390470 = (1772235, 74521608) := by decide +kernel
private theorem w22GeometryArithmetic7045_21_2 : pluckerChunk 199 63 63 30 262 37 32 cML_w22GeometryArithmetic7045_21 rIL_w22GeometryArithmetic7045_21 1054 26 247 1772235 74521608 = (4835734, 224943339) := by decide +kernel
private theorem w22GeometryArithmetic7045_21_3 : pluckerChunk 199 63 63 30 262 37 32 cML_w22GeometryArithmetic7045_21 rIL_w22GeometryArithmetic7045_21 1054 26 221 4835734 224943339 = (7466232, 415482844) := by decide +kernel
private theorem w22GeometryArithmetic7045_21_4 : pluckerChunk 199 63 63 30 262 37 32 cML_w22GeometryArithmetic7045_21 rIL_w22GeometryArithmetic7045_21 1054 26 195 7466232 415482844 = (9384226, 604226217) := by decide +kernel
private theorem w22GeometryArithmetic7045_21_5 : pluckerChunk 199 63 63 30 262 37 32 cML_w22GeometryArithmetic7045_21 rIL_w22GeometryArithmetic7045_21 1054 26 169 9384226 604226217 = (10589716, 754123250) := by decide +kernel
private theorem w22GeometryArithmetic7045_21_6 : pluckerChunk 199 63 63 30 262 37 32 cML_w22GeometryArithmetic7045_21 rIL_w22GeometryArithmetic7045_21 1054 26 143 10589716 754123250 = (11092702, 829618079) := by decide +kernel
private theorem w22GeometryArithmetic7045_21_7 : pluckerChunk 199 63 63 30 262 37 32 cML_w22GeometryArithmetic7045_21 rIL_w22GeometryArithmetic7045_21 1054 26 117 11092702 829618079 = (11136937, 837348373) := by decide +kernel
private theorem w22GeometryArithmetic7045_21_8 : pluckerChunk 199 63 63 30 262 37 32 cML_w22GeometryArithmetic7045_21 rIL_w22GeometryArithmetic7045_21 1054 26 91 11136937 837348373 = (11136937, 837348373) := by decide +kernel
private theorem w22GeometryArithmetic7045_21_9 : pluckerChunk 199 63 63 30 262 37 32 cML_w22GeometryArithmetic7045_21 rIL_w22GeometryArithmetic7045_21 1054 26 65 11136937 837348373 = (11136937, 837348373) := by decide +kernel
private theorem w22GeometryArithmetic7045_21_10 : pluckerChunk 199 63 63 30 262 37 32 cML_w22GeometryArithmetic7045_21 rIL_w22GeometryArithmetic7045_21 1054 26 39 11136937 837348373 = (11136937, 837348373) := by decide +kernel
private theorem w22GeometryArithmetic7045_21_11 : pluckerChunk 199 63 63 30 262 37 32 cML_w22GeometryArithmetic7045_21 rIL_w22GeometryArithmetic7045_21 1054 26 13 11136937 837348373 = (11136937, 837348373) := by decide +kernel
private theorem w22GeometryArithmetic7045_21_12 : pluckerChunk 199 63 63 30 262 37 32 cML_w22GeometryArithmetic7045_21 rIL_w22GeometryArithmetic7045_21 1054 13 0 11136937 837348373 = (11136937, 837348373) := by decide +kernel
theorem w22GeometryArithmetic7045_21 : pluckerUGFast 199 63 63 30 262 37 = (11136937, 837348373) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_21 root_w22GeometryArithmetic7045_21 cm_w22GeometryArithmetic7045_21 rl_w22GeometryArithmetic7045_21
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_21_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_21_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_21_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_21_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_21_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_21_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_21_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_21_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_21_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_21_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_21_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_21_11]
  exact w22GeometryArithmetic7045_21_12

private def cML_w22GeometryArithmetic7045_22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_w22GeometryArithmetic7045_22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017]
private theorem cMF_w22GeometryArithmetic7045_22 : cFastB 63 63 30 262 63 63 = 1054 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_22 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_22 : buildCMid 63 63 30 262 (nmin (199 + 1) 63) 0 = cML_w22GeometryArithmetic7045_22 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_22 : buildRInf 14 1054 200 1 = rIL_w22GeometryArithmetic7045_22 := by decide +kernel
private theorem w22GeometryArithmetic7045_22_0 : pluckerChunk 199 63 63 30 262 14 32 cML_w22GeometryArithmetic7045_22 rIL_w22GeometryArithmetic7045_22 1054 26 299 0 0 = (300622, 5059438) := by decide +kernel
private theorem w22GeometryArithmetic7045_22_1 : pluckerChunk 199 63 63 30 262 14 32 cML_w22GeometryArithmetic7045_22 rIL_w22GeometryArithmetic7045_22 1054 26 273 300622 5059438 = (2065554, 39324363) := by decide +kernel
private theorem w22GeometryArithmetic7045_22_2 : pluckerChunk 199 63 63 30 262 14 32 cML_w22GeometryArithmetic7045_22 rIL_w22GeometryArithmetic7045_22 1054 26 247 2065554 39324363 = (5735969, 131889466) := by decide +kernel
private theorem w22GeometryArithmetic7045_22_3 : pluckerChunk 199 63 63 30 262 14 32 cML_w22GeometryArithmetic7045_22 rIL_w22GeometryArithmetic7045_22 1054 26 221 5735969 131889466 = (9073373, 287027054) := by decide +kernel
private theorem w22GeometryArithmetic7045_22_4 : pluckerChunk 199 63 63 30 262 14 32 cML_w22GeometryArithmetic7045_22 rIL_w22GeometryArithmetic7045_22 1054 26 195 9073373 287027054 = (11700335, 477013175) := by decide +kernel
private theorem w22GeometryArithmetic7045_22_5 : pluckerChunk 199 63 63 30 262 14 32 cML_w22GeometryArithmetic7045_22 rIL_w22GeometryArithmetic7045_22 1054 26 169 11700335 477013175 = (13614793, 665019292) := by decide +kernel
private theorem w22GeometryArithmetic7045_22_6 : pluckerChunk 199 63 63 30 262 14 32 cML_w22GeometryArithmetic7045_22 rIL_w22GeometryArithmetic7045_22 1054 26 143 13614793 665019292 = (14816747, 813995197) := by decide +kernel
private theorem w22GeometryArithmetic7045_22_7 : pluckerChunk 199 63 63 30 262 14 32 cML_w22GeometryArithmetic7045_22 rIL_w22GeometryArithmetic7045_22 1054 26 117 14816747 813995197 = (15323477, 889582096) := by decide +kernel
private theorem w22GeometryArithmetic7045_22_8 : pluckerChunk 199 63 63 30 262 14 32 cML_w22GeometryArithmetic7045_22 rIL_w22GeometryArithmetic7045_22 1054 26 91 15323477 889582096 = (15384164, 900077569) := by decide +kernel
private theorem w22GeometryArithmetic7045_22_9 : pluckerChunk 199 63 63 30 262 14 32 cML_w22GeometryArithmetic7045_22 rIL_w22GeometryArithmetic7045_22 1054 26 65 15384164 900077569 = (15384164, 900077569) := by decide +kernel
private theorem w22GeometryArithmetic7045_22_10 : pluckerChunk 199 63 63 30 262 14 32 cML_w22GeometryArithmetic7045_22 rIL_w22GeometryArithmetic7045_22 1054 26 39 15384164 900077569 = (15384164, 900077569) := by decide +kernel
private theorem w22GeometryArithmetic7045_22_11 : pluckerChunk 199 63 63 30 262 14 32 cML_w22GeometryArithmetic7045_22 rIL_w22GeometryArithmetic7045_22 1054 26 13 15384164 900077569 = (15384164, 900077569) := by decide +kernel
private theorem w22GeometryArithmetic7045_22_12 : pluckerChunk 199 63 63 30 262 14 32 cML_w22GeometryArithmetic7045_22 rIL_w22GeometryArithmetic7045_22 1054 13 0 15384164 900077569 = (15384164, 900077569) := by decide +kernel
theorem w22GeometryArithmetic7045_22 : pluckerUGFast 199 63 63 30 262 14 = (15384164, 900077569) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_22 root_w22GeometryArithmetic7045_22 cm_w22GeometryArithmetic7045_22 rl_w22GeometryArithmetic7045_22
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_22_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_22_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_22_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_22_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_22_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_22_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_22_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_22_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_22_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_22_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_22_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_22_11]
  exact w22GeometryArithmetic7045_22_12

private theorem w22GeometryArithmetic7045_23_0 : triRankChunk 138 59 59 28 70 119 0 = 494564 := by decide +kernel
private theorem w22GeometryArithmetic7045_23_1 : triRankChunk 138 59 59 28 70 49 494564 = 4056590 := by decide +kernel
private theorem w22GeometryArithmetic7045_23_2 : triRankChunk 138 59 59 28 49 0 4056590 = 5943739 := by decide +kernel
theorem w22GeometryArithmetic7045_23 : triRankFastB 138 188 59 59 28 = 5943739 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 70 + 119 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_23_0]
  rw [show 119 = 70 + 49 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_23_1]
  exact w22GeometryArithmetic7045_23_2

end Koala7000.MiddleBanks

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w22GeometryArithmetic7045_24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_w22GeometryArithmetic7045_24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 866, 916]
private theorem cMF_w22GeometryArithmetic7045_24 : cFastB 59 59 28 247 59 59 = 928 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_24 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_24 : buildCMid 59 59 28 247 (nmin (188 + 1) 59) 0 = cML_w22GeometryArithmetic7045_24 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_24 : buildRInf 32 928 200 1 = rIL_w22GeometryArithmetic7045_24 := by decide +kernel
private theorem w22GeometryArithmetic7045_24_0 : pluckerChunk 188 59 59 28 247 32 30 cML_w22GeometryArithmetic7045_24 rIL_w22GeometryArithmetic7045_24 928 26 280 0 0 = (250481, 8725037) := by decide +kernel
private theorem w22GeometryArithmetic7045_24_1 : pluckerChunk 188 59 59 28 247 32 30 cML_w22GeometryArithmetic7045_24 rIL_w22GeometryArithmetic7045_24 928 26 254 250481 8725037 = (1695717, 62831589) := by decide +kernel
private theorem w22GeometryArithmetic7045_24_2 : pluckerChunk 188 59 59 28 247 32 30 cML_w22GeometryArithmetic7045_24 rIL_w22GeometryArithmetic7045_24 928 26 228 1695717 62831589 = (4350074, 185294611) := by decide +kernel
private theorem w22GeometryArithmetic7045_24_3 : pluckerChunk 188 59 59 28 247 32 30 cML_w22GeometryArithmetic7045_24 rIL_w22GeometryArithmetic7045_24 928 26 202 4350074 185294611 = (6484180, 336605017) := by decide +kernel
private theorem w22GeometryArithmetic7045_24_4 : pluckerChunk 188 59 59 28 247 32 30 cML_w22GeometryArithmetic7045_24 rIL_w22GeometryArithmetic7045_24 928 26 176 6484180 336605017 = (7990958, 482519591) := by decide +kernel
private theorem w22GeometryArithmetic7045_24_5 : pluckerChunk 188 59 59 28 247 32 30 cML_w22GeometryArithmetic7045_24 rIL_w22GeometryArithmetic7045_24 928 26 150 7990958 482519591 = (8870408, 590417151) := by decide +kernel
private theorem w22GeometryArithmetic7045_24_6 : pluckerChunk 188 59 59 28 247 32 30 cML_w22GeometryArithmetic7045_24 rIL_w22GeometryArithmetic7045_24 928 26 124 8870408 590417151 = (9151091, 631956040) := by decide +kernel
private theorem w22GeometryArithmetic7045_24_7 : pluckerChunk 188 59 59 28 247 32 30 cML_w22GeometryArithmetic7045_24 rIL_w22GeometryArithmetic7045_24 928 26 98 9151091 631956040 = (9157431, 633055939) := by decide +kernel
private theorem w22GeometryArithmetic7045_24_8 : pluckerChunk 188 59 59 28 247 32 30 cML_w22GeometryArithmetic7045_24 rIL_w22GeometryArithmetic7045_24 928 26 72 9157431 633055939 = (9157431, 633055939) := by decide +kernel
private theorem w22GeometryArithmetic7045_24_9 : pluckerChunk 188 59 59 28 247 32 30 cML_w22GeometryArithmetic7045_24 rIL_w22GeometryArithmetic7045_24 928 26 46 9157431 633055939 = (9157431, 633055939) := by decide +kernel
private theorem w22GeometryArithmetic7045_24_10 : pluckerChunk 188 59 59 28 247 32 30 cML_w22GeometryArithmetic7045_24 rIL_w22GeometryArithmetic7045_24 928 26 20 9157431 633055939 = (9157431, 633055939) := by decide +kernel
private theorem w22GeometryArithmetic7045_24_11 : pluckerChunk 188 59 59 28 247 32 30 cML_w22GeometryArithmetic7045_24 rIL_w22GeometryArithmetic7045_24 928 20 0 9157431 633055939 = (9157431, 633055939) := by decide +kernel
theorem w22GeometryArithmetic7045_24 : pluckerUGFast 188 59 59 28 247 32 = (9157431, 633055939) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_24 root_w22GeometryArithmetic7045_24 cm_w22GeometryArithmetic7045_24 rl_w22GeometryArithmetic7045_24
  rw [show 59 + 247 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_24_0]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_24_1]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_24_2]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_24_3]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_24_4]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_24_5]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_24_6]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_24_7]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_24_8]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_24_9]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_24_10]
  exact w22GeometryArithmetic7045_24_11

private def cML_w22GeometryArithmetic7045_25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_w22GeometryArithmetic7045_25 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731, 766, 801, 837, 873, 910]
private theorem cMF_w22GeometryArithmetic7045_25 : cFastB 59 59 28 247 59 59 = 928 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_25 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_25 : buildCMid 59 59 28 247 (nmin (188 + 1) 59) 0 = cML_w22GeometryArithmetic7045_25 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_25 : buildRInf 17 928 200 1 = rIL_w22GeometryArithmetic7045_25 := by decide +kernel
private theorem w22GeometryArithmetic7045_25_0 : pluckerChunk 188 59 59 28 247 17 30 cML_w22GeometryArithmetic7045_25 rIL_w22GeometryArithmetic7045_25 928 26 280 0 0 = (276416, 5481692) := by decide +kernel
private theorem w22GeometryArithmetic7045_25_1 : pluckerChunk 188 59 59 28 247 17 30 cML_w22GeometryArithmetic7045_25 rIL_w22GeometryArithmetic7045_25 928 26 254 276416 5481692 = (1887012, 41598519) := by decide +kernel
private theorem w22GeometryArithmetic7045_25_2 : pluckerChunk 188 59 59 28 247 17 30 cML_w22GeometryArithmetic7045_25 rIL_w22GeometryArithmetic7045_25 928 26 228 1887012 41598519 = (4907672, 133554205) := by decide +kernel
private theorem w22GeometryArithmetic7045_25_3 : pluckerChunk 188 59 59 28 247 17 30 cML_w22GeometryArithmetic7045_25 rIL_w22GeometryArithmetic7045_25 928 26 202 4907672 133554205 = (7436349, 271279793) := by decide +kernel
private theorem w22GeometryArithmetic7045_25_4 : pluckerChunk 188 59 59 28 247 17 30 cML_w22GeometryArithmetic7045_25 rIL_w22GeometryArithmetic7045_25 928 26 176 7436349 271279793 = (9337703, 424127059) := by decide +kernel
private theorem w22GeometryArithmetic7045_25_5 : pluckerChunk 188 59 59 28 247 17 30 cML_w22GeometryArithmetic7045_25 rIL_w22GeometryArithmetic7045_25 928 26 150 9337703 424127059 = (10611729, 559475389) := by decide +kernel
private theorem w22GeometryArithmetic7045_25_6 : pluckerChunk 188 59 59 28 247 17 30 cML_w22GeometryArithmetic7045_25 rIL_w22GeometryArithmetic7045_25 928 26 124 10611729 559475389 = (11259342, 644825689) := by decide +kernel
private theorem w22GeometryArithmetic7045_25_7 : pluckerChunk 188 59 59 28 247 17 30 cML_w22GeometryArithmetic7045_25 rIL_w22GeometryArithmetic7045_25 928 26 98 11259342 644825689 = (11388947, 665065228) := by decide +kernel
private theorem w22GeometryArithmetic7045_25_8 : pluckerChunk 188 59 59 28 247 17 30 cML_w22GeometryArithmetic7045_25 rIL_w22GeometryArithmetic7045_25 928 26 72 11388947 665065228 = (11389038, 665081967) := by decide +kernel
private theorem w22GeometryArithmetic7045_25_9 : pluckerChunk 188 59 59 28 247 17 30 cML_w22GeometryArithmetic7045_25 rIL_w22GeometryArithmetic7045_25 928 26 46 11389038 665081967 = (11389038, 665081967) := by decide +kernel
private theorem w22GeometryArithmetic7045_25_10 : pluckerChunk 188 59 59 28 247 17 30 cML_w22GeometryArithmetic7045_25 rIL_w22GeometryArithmetic7045_25 928 26 20 11389038 665081967 = (11389038, 665081967) := by decide +kernel
private theorem w22GeometryArithmetic7045_25_11 : pluckerChunk 188 59 59 28 247 17 30 cML_w22GeometryArithmetic7045_25 rIL_w22GeometryArithmetic7045_25 928 20 0 11389038 665081967 = (11389038, 665081967) := by decide +kernel
theorem w22GeometryArithmetic7045_25 : pluckerUGFast 188 59 59 28 247 17 = (11389038, 665081967) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_25 root_w22GeometryArithmetic7045_25 cm_w22GeometryArithmetic7045_25 rl_w22GeometryArithmetic7045_25
  rw [show 59 + 247 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_25_0]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_25_1]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_25_2]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_25_3]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_25_4]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_25_5]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_25_6]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_25_7]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_25_8]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_25_9]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_25_10]
  exact w22GeometryArithmetic7045_25_11

private theorem w22GeometryArithmetic7045_26_0 : triRankChunk 131 57 57 27 70 109 0 = 509164 := by decide +kernel
private theorem w22GeometryArithmetic7045_26_1 : triRankChunk 131 57 57 27 70 39 509164 = 3927310 := by decide +kernel
private theorem w22GeometryArithmetic7045_26_2 : triRankChunk 131 57 57 27 39 0 3927310 = 4981277 := by decide +kernel
theorem w22GeometryArithmetic7045_26 : triRankFastB 131 178 57 57 27 = 4981277 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 70 + 109 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_26_0]
  rw [show 109 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_26_1]
  exact w22GeometryArithmetic7045_26_2

private def cML_w22GeometryArithmetic7045_27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865, 867]
private def rIL_w22GeometryArithmetic7045_27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831]
private theorem cMF_w22GeometryArithmetic7045_27 : cFastB 57 57 27 235 57 57 = 868 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_27 : Nat.sqrt 868 = 29 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_27 : buildCMid 57 57 27 235 (nmin (178 + 1) 57) 0 = cML_w22GeometryArithmetic7045_27 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_27 : buildRInf 25 868 200 1 = rIL_w22GeometryArithmetic7045_27 := by decide +kernel
private theorem w22GeometryArithmetic7045_27_0 : pluckerChunk 178 57 57 27 235 25 29 cML_w22GeometryArithmetic7045_27 rIL_w22GeometryArithmetic7045_27 868 26 266 0 0 = (245294, 6827400) := by decide +kernel
private theorem w22GeometryArithmetic7045_27_1 : pluckerChunk 178 57 57 27 235 25 29 cML_w22GeometryArithmetic7045_27 rIL_w22GeometryArithmetic7045_27 868 26 240 245294 6827400 = (1657458, 49814961) := by decide +kernel
private theorem w22GeometryArithmetic7045_27_2 : pluckerChunk 178 57 57 27 235 25 29 cML_w22GeometryArithmetic7045_27 rIL_w22GeometryArithmetic7045_27 868 26 214 1657458 49814961 = (4103365, 148224825) := by decide +kernel
private theorem w22GeometryArithmetic7045_27_3 : pluckerChunk 178 57 57 27 235 25 29 cML_w22GeometryArithmetic7045_27 rIL_w22GeometryArithmetic7045_27 868 26 188 4103365 148224825 = (6017329, 273567653) := by decide +kernel
private theorem w22GeometryArithmetic7045_27_4 : pluckerChunk 178 57 57 27 235 25 29 cML_w22GeometryArithmetic7045_27 rIL_w22GeometryArithmetic7045_27 868 26 162 6017329 273567653 = (7344525, 394872057) := by decide +kernel
private theorem w22GeometryArithmetic7045_27_5 : pluckerChunk 178 57 57 27 235 25 29 cML_w22GeometryArithmetic7045_27 rIL_w22GeometryArithmetic7045_27 868 26 136 7344525 394872057 = (8084958, 481625964) := by decide +kernel
private theorem w22GeometryArithmetic7045_27_6 : pluckerChunk 178 57 57 27 235 25 29 cML_w22GeometryArithmetic7045_27 rIL_w22GeometryArithmetic7045_27 868 26 110 8084958 481625964 = (8282813, 509730790) := by decide +kernel
private theorem w22GeometryArithmetic7045_27_7 : pluckerChunk 178 57 57 27 235 25 29 cML_w22GeometryArithmetic7045_27 rIL_w22GeometryArithmetic7045_27 868 26 84 8282813 509730790 = (8284204, 509965176) := by decide +kernel
private theorem w22GeometryArithmetic7045_27_8 : pluckerChunk 178 57 57 27 235 25 29 cML_w22GeometryArithmetic7045_27 rIL_w22GeometryArithmetic7045_27 868 26 58 8284204 509965176 = (8284204, 509965176) := by decide +kernel
private theorem w22GeometryArithmetic7045_27_9 : pluckerChunk 178 57 57 27 235 25 29 cML_w22GeometryArithmetic7045_27 rIL_w22GeometryArithmetic7045_27 868 26 32 8284204 509965176 = (8284204, 509965176) := by decide +kernel
private theorem w22GeometryArithmetic7045_27_10 : pluckerChunk 178 57 57 27 235 25 29 cML_w22GeometryArithmetic7045_27 rIL_w22GeometryArithmetic7045_27 868 26 6 8284204 509965176 = (8284204, 509965176) := by decide +kernel
private theorem w22GeometryArithmetic7045_27_11 : pluckerChunk 178 57 57 27 235 25 29 cML_w22GeometryArithmetic7045_27 rIL_w22GeometryArithmetic7045_27 868 6 0 8284204 509965176 = (8284204, 509965176) := by decide +kernel
theorem w22GeometryArithmetic7045_27 : pluckerUGFast 178 57 57 27 235 25 = (8284204, 509965176) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_27 root_w22GeometryArithmetic7045_27 cm_w22GeometryArithmetic7045_27 rl_w22GeometryArithmetic7045_27
  rw [show 57 + 235 = 26 + 266 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_27_0]
  rw [show 266 = 26 + 240 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_27_1]
  rw [show 240 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_27_2]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_27_3]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_27_4]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_27_5]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_27_6]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_27_7]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_27_8]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_27_9]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_27_10]
  exact w22GeometryArithmetic7045_27_11

private def cML_w22GeometryArithmetic7045_28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865, 867]
private def rIL_w22GeometryArithmetic7045_28 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836]
private theorem cMF_w22GeometryArithmetic7045_28 : cFastB 57 57 27 235 57 57 = 868 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_28 : Nat.sqrt 868 = 29 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_28 : buildCMid 57 57 27 235 (nmin (178 + 1) 57) 0 = cML_w22GeometryArithmetic7045_28 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_28 : buildRInf 19 868 200 1 = rIL_w22GeometryArithmetic7045_28 := by decide +kernel
private theorem w22GeometryArithmetic7045_28_0 : pluckerChunk 178 57 57 27 235 19 29 cML_w22GeometryArithmetic7045_28 rIL_w22GeometryArithmetic7045_28 868 26 266 0 0 = (255668, 5581932) := by decide +kernel
private theorem w22GeometryArithmetic7045_28_1 : pluckerChunk 178 57 57 27 235 19 29 cML_w22GeometryArithmetic7045_28 rIL_w22GeometryArithmetic7045_28 868 26 240 255668 5581932 = (1733976, 41704323) := by decide +kernel
private theorem w22GeometryArithmetic7045_28_2 : pluckerChunk 178 57 57 27 235 19 29 cML_w22GeometryArithmetic7045_28 rIL_w22GeometryArithmetic7045_28 868 26 214 1733976 41704323 = (4321394, 129291988) := by decide +kernel
private theorem w22GeometryArithmetic7045_28_3 : pluckerChunk 178 57 57 27 235 19 29 cML_w22GeometryArithmetic7045_28 rIL_w22GeometryArithmetic7045_28 868 26 188 4321394 129291988 = (6384832, 250671584) := by decide +kernel
private theorem w22GeometryArithmetic7045_28_4 : pluckerChunk 178 57 57 27 235 19 29 cML_w22GeometryArithmetic7045_28 rIL_w22GeometryArithmetic7045_28 868 26 162 6384832 250671584 = (7861502, 375785404) := by decide +kernel
private theorem w22GeometryArithmetic7045_28_5 : pluckerChunk 178 57 57 27 235 19 29 cML_w22GeometryArithmetic7045_28 rIL_w22GeometryArithmetic7045_28 868 26 136 7861502 375785404 = (8751404, 474121511) := by decide +kernel
private theorem w22GeometryArithmetic7045_28_6 : pluckerChunk 178 57 57 27 235 19 29 cML_w22GeometryArithmetic7045_28 rIL_w22GeometryArithmetic7045_28 868 26 110 8751404 474121511 = (9072023, 517612734) := by decide +kernel
private theorem w22GeometryArithmetic7045_28_7 : pluckerChunk 178 57 57 27 235 19 29 cML_w22GeometryArithmetic7045_28 rIL_w22GeometryArithmetic7045_28 868 26 84 9072023 517612734 = (9087983, 520160868) := by decide +kernel
private theorem w22GeometryArithmetic7045_28_8 : pluckerChunk 178 57 57 27 235 19 29 cML_w22GeometryArithmetic7045_28 rIL_w22GeometryArithmetic7045_28 868 26 58 9087983 520160868 = (9087983, 520160868) := by decide +kernel
private theorem w22GeometryArithmetic7045_28_9 : pluckerChunk 178 57 57 27 235 19 29 cML_w22GeometryArithmetic7045_28 rIL_w22GeometryArithmetic7045_28 868 26 32 9087983 520160868 = (9087983, 520160868) := by decide +kernel
private theorem w22GeometryArithmetic7045_28_10 : pluckerChunk 178 57 57 27 235 19 29 cML_w22GeometryArithmetic7045_28 rIL_w22GeometryArithmetic7045_28 868 26 6 9087983 520160868 = (9087983, 520160868) := by decide +kernel
private theorem w22GeometryArithmetic7045_28_11 : pluckerChunk 178 57 57 27 235 19 29 cML_w22GeometryArithmetic7045_28 rIL_w22GeometryArithmetic7045_28 868 6 0 9087983 520160868 = (9087983, 520160868) := by decide +kernel
theorem w22GeometryArithmetic7045_28 : pluckerUGFast 178 57 57 27 235 19 = (9087983, 520160868) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_28 root_w22GeometryArithmetic7045_28 cm_w22GeometryArithmetic7045_28 rl_w22GeometryArithmetic7045_28
  rw [show 57 + 235 = 26 + 266 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_28_0]
  rw [show 266 = 26 + 240 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_28_1]
  rw [show 240 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_28_2]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_28_3]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_28_4]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_28_5]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_28_6]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_28_7]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_28_8]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_28_9]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_28_10]
  exact w22GeometryArithmetic7045_28_11

private theorem w22GeometryArithmetic7045_29_0 : triRankChunk 133 55 55 21 70 113 0 = 399147 := by decide +kernel
private theorem w22GeometryArithmetic7045_29_1 : triRankChunk 133 55 55 21 70 43 399147 = 3382921 := by decide +kernel
private theorem w22GeometryArithmetic7045_29_2 : triRankChunk 133 55 55 21 43 0 3382921 = 4642060 := by decide +kernel
theorem w22GeometryArithmetic7045_29 : triRankFastB 133 182 55 55 21 = 4642060 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 70 + 113 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_29_0]
  rw [show 113 = 70 + 43 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_29_1]
  exact w22GeometryArithmetic7045_29_2

end Koala7000.MiddleBanks

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w22GeometryArithmetic7045_30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 539, 560, 580, 599, 617, 634, 650, 665, 679, 692, 704, 715, 725, 734, 742, 749, 755, 760, 764, 767, 769]
private def rIL_w22GeometryArithmetic7045_30 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740]
private theorem cMF_w22GeometryArithmetic7045_30 : cFastB 55 55 21 237 55 55 = 770 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_30 : Nat.sqrt 770 = 27 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_30 : buildCMid 55 55 21 237 (nmin (182 + 1) 55) 0 = cML_w22GeometryArithmetic7045_30 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_30 : buildRInf 24 770 200 1 = rIL_w22GeometryArithmetic7045_30 := by decide +kernel
private theorem w22GeometryArithmetic7045_30_0 : pluckerChunk 182 55 55 21 237 24 27 cML_w22GeometryArithmetic7045_30 rIL_w22GeometryArithmetic7045_30 770 26 266 0 0 = (253939, 6813911) := by decide +kernel
private theorem w22GeometryArithmetic7045_30_1 : pluckerChunk 182 55 55 21 237 24 27 cML_w22GeometryArithmetic7045_30 rIL_w22GeometryArithmetic7045_30 770 26 240 253939 6813911 = (1711363, 49825719) := by decide +kernel
private theorem w22GeometryArithmetic7045_30_2 : pluckerChunk 182 55 55 21 237 24 27 cML_w22GeometryArithmetic7045_30 rIL_w22GeometryArithmetic7045_30 770 26 214 1711363 49825719 = (3984858, 143469747) := by decide +kernel
private theorem w22GeometryArithmetic7045_30_3 : pluckerChunk 182 55 55 21 237 24 27 cML_w22GeometryArithmetic7045_30 rIL_w22GeometryArithmetic7045_30 770 26 188 3984858 143469747 = (5755848, 261899032) := by decide +kernel
private theorem w22GeometryArithmetic7045_30_4 : pluckerChunk 182 55 55 21 237 24 27 cML_w22GeometryArithmetic7045_30 rIL_w22GeometryArithmetic7045_30 770 26 162 5755848 261899032 = (7006318, 377945417) := by decide +kernel
private theorem w22GeometryArithmetic7045_30_5 : pluckerChunk 182 55 55 21 237 24 27 cML_w22GeometryArithmetic7045_30 rIL_w22GeometryArithmetic7045_30 770 26 136 7006318 377945417 = (7736268, 464541841) := by decide +kernel
private theorem w22GeometryArithmetic7045_30_6 : pluckerChunk 182 55 55 21 237 24 27 cML_w22GeometryArithmetic7045_30 rIL_w22GeometryArithmetic7045_30 770 26 110 7736268 464541841 = (7966434, 497639604) := by decide +kernel
private theorem w22GeometryArithmetic7045_30_7 : pluckerChunk 182 55 55 21 237 24 27 cML_w22GeometryArithmetic7045_30 rIL_w22GeometryArithmetic7045_30 770 26 84 7966434 497639604 = (7970828, 498382157) := by decide +kernel
private theorem w22GeometryArithmetic7045_30_8 : pluckerChunk 182 55 55 21 237 24 27 cML_w22GeometryArithmetic7045_30 rIL_w22GeometryArithmetic7045_30 770 26 58 7970828 498382157 = (7970828, 498382157) := by decide +kernel
private theorem w22GeometryArithmetic7045_30_9 : pluckerChunk 182 55 55 21 237 24 27 cML_w22GeometryArithmetic7045_30 rIL_w22GeometryArithmetic7045_30 770 26 32 7970828 498382157 = (7970828, 498382157) := by decide +kernel
private theorem w22GeometryArithmetic7045_30_10 : pluckerChunk 182 55 55 21 237 24 27 cML_w22GeometryArithmetic7045_30 rIL_w22GeometryArithmetic7045_30 770 26 6 7970828 498382157 = (7970828, 498382157) := by decide +kernel
private theorem w22GeometryArithmetic7045_30_11 : pluckerChunk 182 55 55 21 237 24 27 cML_w22GeometryArithmetic7045_30 rIL_w22GeometryArithmetic7045_30 770 6 0 7970828 498382157 = (7970828, 498382157) := by decide +kernel
theorem w22GeometryArithmetic7045_30 : pluckerUGFast 182 55 55 21 237 24 = (7970828, 498382157) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_30 root_w22GeometryArithmetic7045_30 cm_w22GeometryArithmetic7045_30 rl_w22GeometryArithmetic7045_30
  rw [show 55 + 237 = 26 + 266 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_30_0]
  rw [show 266 = 26 + 240 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_30_1]
  rw [show 240 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_30_2]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_30_3]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_30_4]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_30_5]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_30_6]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_30_7]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_30_8]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_30_9]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_30_10]
  exact w22GeometryArithmetic7045_30_11

private def cML_w22GeometryArithmetic7045_31 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 539, 560, 580, 599, 617, 634, 650, 665, 679, 692, 704, 715, 725, 734, 742, 749, 755, 760, 764, 767, 769]
private def rIL_w22GeometryArithmetic7045_31 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751]
private theorem cMF_w22GeometryArithmetic7045_31 : cFastB 55 55 21 237 55 55 = 770 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_31 : Nat.sqrt 770 = 27 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_31 : buildCMid 55 55 21 237 (nmin (182 + 1) 55) 0 = cML_w22GeometryArithmetic7045_31 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_31 : buildRInf 21 770 200 1 = rIL_w22GeometryArithmetic7045_31 := by decide +kernel
private theorem w22GeometryArithmetic7045_31_0 : pluckerChunk 182 55 55 21 237 21 27 cML_w22GeometryArithmetic7045_31 rIL_w22GeometryArithmetic7045_31 770 26 266 0 0 = (259126, 6175616) := by decide +kernel
private theorem w22GeometryArithmetic7045_31_1 : pluckerChunk 182 55 55 21 237 21 27 cML_w22GeometryArithmetic7045_31 rIL_w22GeometryArithmetic7045_31 770 26 240 259126 6175616 = (1749412, 45682143) := by decide +kernel
private theorem w22GeometryArithmetic7045_31_2 : pluckerChunk 182 55 55 21 237 21 27 cML_w22GeometryArithmetic7045_31 rIL_w22GeometryArithmetic7045_31 770 26 214 1749412 45682143 = (4085531, 134550610) := by decide +kernel
private theorem w22GeometryArithmetic7045_31_3 : pluckerChunk 182 55 55 21 237 21 27 cML_w22GeometryArithmetic7045_31 rIL_w22GeometryArithmetic7045_31 770 26 188 4085531 134550610 = (5920611, 251369065) := by decide +kernel
private theorem w22GeometryArithmetic7045_31_4 : pluckerChunk 182 55 55 21 237 21 27 cML_w22GeometryArithmetic7045_31 rIL_w22GeometryArithmetic7045_31 770 26 162 5920611 251369065 = (7235171, 369137300) := by decide +kernel
private theorem w22GeometryArithmetic7045_31_5 : pluckerChunk 182 55 55 21 237 21 27 cML_w22GeometryArithmetic7045_31 rIL_w22GeometryArithmetic7045_31 770 26 136 7235171 369137300 = (8029211, 460788275) := by decide +kernel
private theorem w22GeometryArithmetic7045_31_6 : pluckerChunk 182 55 55 21 237 21 27 cML_w22GeometryArithmetic7045_31 rIL_w22GeometryArithmetic7045_31 770 26 110 8029211 460788275 = (8314886, 500987776) := by decide +kernel
private theorem w22GeometryArithmetic7045_31_7 : pluckerChunk 182 55 55 21 237 21 27 cML_w22GeometryArithmetic7045_31 rIL_w22GeometryArithmetic7045_31 770 26 84 8314886 500987776 = (8326816, 502956532) := by decide +kernel
private theorem w22GeometryArithmetic7045_31_8 : pluckerChunk 182 55 55 21 237 21 27 cML_w22GeometryArithmetic7045_31 rIL_w22GeometryArithmetic7045_31 770 26 58 8326816 502956532 = (8326816, 502956532) := by decide +kernel
private theorem w22GeometryArithmetic7045_31_9 : pluckerChunk 182 55 55 21 237 21 27 cML_w22GeometryArithmetic7045_31 rIL_w22GeometryArithmetic7045_31 770 26 32 8326816 502956532 = (8326816, 502956532) := by decide +kernel
private theorem w22GeometryArithmetic7045_31_10 : pluckerChunk 182 55 55 21 237 21 27 cML_w22GeometryArithmetic7045_31 rIL_w22GeometryArithmetic7045_31 770 26 6 8326816 502956532 = (8326816, 502956532) := by decide +kernel
private theorem w22GeometryArithmetic7045_31_11 : pluckerChunk 182 55 55 21 237 21 27 cML_w22GeometryArithmetic7045_31 rIL_w22GeometryArithmetic7045_31 770 6 0 8326816 502956532 = (8326816, 502956532) := by decide +kernel
theorem w22GeometryArithmetic7045_31 : pluckerUGFast 182 55 55 21 237 21 = (8326816, 502956532) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_31 root_w22GeometryArithmetic7045_31 cm_w22GeometryArithmetic7045_31 rl_w22GeometryArithmetic7045_31
  rw [show 55 + 237 = 26 + 266 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_31_0]
  rw [show 266 = 26 + 240 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_31_1]
  rw [show 240 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_31_2]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_31_3]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_31_4]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_31_5]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_31_6]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_31_7]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_31_8]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_31_9]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_31_10]
  exact w22GeometryArithmetic7045_31_11

private theorem w22GeometryArithmetic7045_32_0 : triRankChunk 114 47 47 17 70 87 0 = 348615 := by decide +kernel
private theorem w22GeometryArithmetic7045_32_1 : triRankChunk 114 47 47 17 70 17 348615 = 2381937 := by decide +kernel
private theorem w22GeometryArithmetic7045_32_2 : triRankChunk 114 47 47 17 17 0 2381937 = 2480775 := by decide +kernel
theorem w22GeometryArithmetic7045_32 : triRankFastB 114 156 47 47 17 = 2480775 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 70 + 87 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_32_0]
  rw [show 87 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_32_1]
  exact w22GeometryArithmetic7045_32_2

private def cML_w22GeometryArithmetic7045_33 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 422, 438, 453, 467, 480, 492, 503, 513, 522, 530, 537, 543, 548, 552, 555, 557]
private def rIL_w22GeometryArithmetic7045_33 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552]
private theorem cMF_w22GeometryArithmetic7045_33 : cFastB 47 47 17 203 47 47 = 558 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_33 : Nat.sqrt 558 = 23 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_33 : buildCMid 47 47 17 203 (nmin (156 + 1) 47) 0 = cML_w22GeometryArithmetic7045_33 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_33 : buildRInf 19 558 200 1 = rIL_w22GeometryArithmetic7045_33 := by decide +kernel
private theorem w22GeometryArithmetic7045_33_0 : pluckerChunk 156 47 47 17 203 19 23 cML_w22GeometryArithmetic7045_33 rIL_w22GeometryArithmetic7045_33 558 26 224 0 0 = (217630, 4752180) := by decide +kernel
private theorem w22GeometryArithmetic7045_33_1 : pluckerChunk 156 47 47 17 203 19 23 cML_w22GeometryArithmetic7045_33 rIL_w22GeometryArithmetic7045_33 558 26 198 217630 4752180 = (1380046, 34080503) := by decide +kernel
private theorem w22GeometryArithmetic7045_33_2 : pluckerChunk 156 47 47 17 203 19 23 cML_w22GeometryArithmetic7045_33 rIL_w22GeometryArithmetic7045_33 558 26 172 1380046 34080503 = (2690695, 90288358) := by decide +kernel
private theorem w22GeometryArithmetic7045_33_3 : pluckerChunk 156 47 47 17 203 19 23 cML_w22GeometryArithmetic7045_33 rIL_w22GeometryArithmetic7045_33 558 26 146 2690695 90288358 = (3624147, 154484971) := by decide +kernel
private theorem w22GeometryArithmetic7045_33_4 : pluckerChunk 156 47 47 17 203 19 23 cML_w22GeometryArithmetic7045_33 rIL_w22GeometryArithmetic7045_33 558 26 120 3624147 154484971 = (4180391, 207056412) := by decide +kernel
private theorem w22GeometryArithmetic7045_33_5 : pluckerChunk 156 47 47 17 203 19 23 cML_w22GeometryArithmetic7045_33 rIL_w22GeometryArithmetic7045_33 558 26 94 4180391 207056412 = (4367572, 229389893) := by decide +kernel
private theorem w22GeometryArithmetic7045_33_6 : pluckerChunk 156 47 47 17 203 19 23 cML_w22GeometryArithmetic7045_33 rIL_w22GeometryArithmetic7045_33 558 26 68 4367572 229389893 = (4371722, 229984692) := by decide +kernel
private theorem w22GeometryArithmetic7045_33_7 : pluckerChunk 156 47 47 17 203 19 23 cML_w22GeometryArithmetic7045_33 rIL_w22GeometryArithmetic7045_33 558 26 42 4371722 229984692 = (4371722, 229984692) := by decide +kernel
private theorem w22GeometryArithmetic7045_33_8 : pluckerChunk 156 47 47 17 203 19 23 cML_w22GeometryArithmetic7045_33 rIL_w22GeometryArithmetic7045_33 558 26 16 4371722 229984692 = (4371722, 229984692) := by decide +kernel
private theorem w22GeometryArithmetic7045_33_9 : pluckerChunk 156 47 47 17 203 19 23 cML_w22GeometryArithmetic7045_33 rIL_w22GeometryArithmetic7045_33 558 16 0 4371722 229984692 = (4371722, 229984692) := by decide +kernel
theorem w22GeometryArithmetic7045_33 : pluckerUGFast 156 47 47 17 203 19 = (4371722, 229984692) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_33 root_w22GeometryArithmetic7045_33 cm_w22GeometryArithmetic7045_33 rl_w22GeometryArithmetic7045_33
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_33_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_33_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_33_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_33_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_33_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_33_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_33_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_33_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_33_8]
  exact w22GeometryArithmetic7045_33_9

private def cML_w22GeometryArithmetic7045_34 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 422, 438, 453, 467, 480, 492, 503, 513, 522, 530, 537, 543, 548, 552, 555, 557]
private def rIL_w22GeometryArithmetic7045_34 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533]
private theorem cMF_w22GeometryArithmetic7045_34 : cFastB 47 47 17 203 47 47 = 558 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_34 : Nat.sqrt 558 = 23 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_34 : buildCMid 47 47 17 203 (nmin (156 + 1) 47) 0 = cML_w22GeometryArithmetic7045_34 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_34 : buildRInf 17 558 200 1 = rIL_w22GeometryArithmetic7045_34 := by decide +kernel
private theorem w22GeometryArithmetic7045_34_0 : pluckerChunk 156 47 47 17 203 17 23 cML_w22GeometryArithmetic7045_34 rIL_w22GeometryArithmetic7045_34 558 26 224 0 0 = (221088, 4385436) := by decide +kernel
private theorem w22GeometryArithmetic7045_34_1 : pluckerChunk 156 47 47 17 203 17 23 cML_w22GeometryArithmetic7045_34 rIL_w22GeometryArithmetic7045_34 558 26 198 221088 4385436 = (1404474, 31854895) := by decide +kernel
private theorem w22GeometryArithmetic7045_34_2 : pluckerChunk 156 47 47 17 203 17 23 cML_w22GeometryArithmetic7045_34 rIL_w22GeometryArithmetic7045_34 558 26 172 1404474 31854895 = (2746684, 86489148) := by decide +kernel
private theorem w22GeometryArithmetic7045_34_3 : pluckerChunk 156 47 47 17 203 17 23 cML_w22GeometryArithmetic7045_34 rIL_w22GeometryArithmetic7045_34 558 26 146 2746684 86489148 = (3711752, 150751567) := by decide +kernel
private theorem w22GeometryArithmetic7045_34_4 : pluckerChunk 156 47 47 17 203 17 23 cML_w22GeometryArithmetic7045_34 rIL_w22GeometryArithmetic7045_34 558 26 120 3711752 150751567 = (4299612, 205032846) := by decide +kernel
private theorem w22GeometryArithmetic7045_34_5 : pluckerChunk 156 47 47 17 203 17 23 cML_w22GeometryArithmetic7045_34 rIL_w22GeometryArithmetic7045_34 558 26 94 4299612 205032846 = (4515484, 230350062) := by decide +kernel
private theorem w22GeometryArithmetic7045_34_6 : pluckerChunk 156 47 47 17 203 17 23 cML_w22GeometryArithmetic7045_34 rIL_w22GeometryArithmetic7045_34 558 26 68 4515484 230350062 = (4523754, 231513943) := by decide +kernel
private theorem w22GeometryArithmetic7045_34_7 : pluckerChunk 156 47 47 17 203 17 23 cML_w22GeometryArithmetic7045_34 rIL_w22GeometryArithmetic7045_34 558 26 42 4523754 231513943 = (4523754, 231513943) := by decide +kernel
private theorem w22GeometryArithmetic7045_34_8 : pluckerChunk 156 47 47 17 203 17 23 cML_w22GeometryArithmetic7045_34 rIL_w22GeometryArithmetic7045_34 558 26 16 4523754 231513943 = (4523754, 231513943) := by decide +kernel
private theorem w22GeometryArithmetic7045_34_9 : pluckerChunk 156 47 47 17 203 17 23 cML_w22GeometryArithmetic7045_34 rIL_w22GeometryArithmetic7045_34 558 16 0 4523754 231513943 = (4523754, 231513943) := by decide +kernel
theorem w22GeometryArithmetic7045_34 : pluckerUGFast 156 47 47 17 203 17 = (4523754, 231513943) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_34 root_w22GeometryArithmetic7045_34 cm_w22GeometryArithmetic7045_34 rl_w22GeometryArithmetic7045_34
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_34_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_34_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_34_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_34_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_34_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_34_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_34_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_34_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_34_8]
  exact w22GeometryArithmetic7045_34_9

private theorem w22GeometryArithmetic7045_35_0 : triRankChunk 102 42 42 16 70 71 0 = 320149 := by decide +kernel
private theorem w22GeometryArithmetic7045_35_1 : triRankChunk 102 42 42 16 70 1 320149 = 1636478 := by decide +kernel
private theorem w22GeometryArithmetic7045_35_2 : triRankChunk 102 42 42 16 1 0 1636478 = 1636580 := by decide +kernel
theorem w22GeometryArithmetic7045_35 : triRankFastB 102 140 42 42 16 = 1636580 := by
  apply triRankFastB_of_chunk
  rw [show 140 + 1 = 70 + 71 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_35_0]
  rw [show 71 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_35_1]
  exact w22GeometryArithmetic7045_35_2

end Koala7000.MiddleBanks

end BundlePiece5

section BundlePiece6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w22GeometryArithmetic7045_36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 339, 354, 368, 381, 393, 404, 414, 423, 431, 438, 444, 449, 453, 456, 458]
private def rIL_w22GeometryArithmetic7045_36 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433]
private theorem cMF_w22GeometryArithmetic7045_36 : cFastB 42 42 16 182 42 42 = 459 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_36 : Nat.sqrt 459 = 21 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_36 : buildCMid 42 42 16 182 (nmin (140 + 1) 42) 0 = cML_w22GeometryArithmetic7045_36 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_36 : buildRInf 16 459 200 1 = rIL_w22GeometryArithmetic7045_36 := by decide +kernel
private theorem w22GeometryArithmetic7045_36_0 : pluckerChunk 140 42 42 16 182 16 21 cML_w22GeometryArithmetic7045_36 rIL_w22GeometryArithmetic7045_36 459 26 198 0 0 = (195153, 3676413) := by decide +kernel
private theorem w22GeometryArithmetic7045_36_1 : pluckerChunk 140 42 42 16 182 16 21 cML_w22GeometryArithmetic7045_36 rIL_w22GeometryArithmetic7045_36 459 26 172 195153 3676413 = (1145568, 25918497) := by decide +kernel
private theorem w22GeometryArithmetic7045_36_2 : pluckerChunk 140 42 42 16 182 16 21 cML_w22GeometryArithmetic7045_36 rIL_w22GeometryArithmetic7045_36 459 26 146 1145568 25918497 = (2049289, 65539832) := by decide +kernel
private theorem w22GeometryArithmetic7045_36_3 : pluckerChunk 140 42 42 16 182 16 21 cML_w22GeometryArithmetic7045_36 rIL_w22GeometryArithmetic7045_36 459 26 120 2049289 65539832 = (2642726, 106853195) := by decide +kernel
private theorem w22GeometryArithmetic7045_36_4 : pluckerChunk 140 42 42 16 182 16 21 cML_w22GeometryArithmetic7045_36 rIL_w22GeometryArithmetic7045_36 459 26 94 2642726 106853195 = (2925960, 133731243) := by decide +kernel
private theorem w22GeometryArithmetic7045_36_5 : pluckerChunk 140 42 42 16 182 16 21 cML_w22GeometryArithmetic7045_36 rIL_w22GeometryArithmetic7045_36 459 26 68 2925960 133731243 = (2960780, 137822348) := by decide +kernel
private theorem w22GeometryArithmetic7045_36_6 : pluckerChunk 140 42 42 16 182 16 21 cML_w22GeometryArithmetic7045_36 rIL_w22GeometryArithmetic7045_36 459 26 42 2960780 137822348 = (2960780, 137822348) := by decide +kernel
private theorem w22GeometryArithmetic7045_36_7 : pluckerChunk 140 42 42 16 182 16 21 cML_w22GeometryArithmetic7045_36 rIL_w22GeometryArithmetic7045_36 459 26 16 2960780 137822348 = (2960780, 137822348) := by decide +kernel
private theorem w22GeometryArithmetic7045_36_8 : pluckerChunk 140 42 42 16 182 16 21 cML_w22GeometryArithmetic7045_36 rIL_w22GeometryArithmetic7045_36 459 16 0 2960780 137822348 = (2960780, 137822348) := by decide +kernel
theorem w22GeometryArithmetic7045_36 : pluckerUGFast 140 42 42 16 182 16 = (2960780, 137822348) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_36 root_w22GeometryArithmetic7045_36 cm_w22GeometryArithmetic7045_36 rl_w22GeometryArithmetic7045_36
  rw [show 42 + 182 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_36_0]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_36_1]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_36_2]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_36_3]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_36_4]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_36_5]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_36_6]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_36_7]
  exact w22GeometryArithmetic7045_36_8

private theorem w22GeometryArithmetic7045_37_0 : triRankChunk 95 38 38 15 70 61 0 = 292466 := by decide +kernel
private theorem w22GeometryArithmetic7045_37_1 : triRankChunk 95 38 38 15 61 0 292466 = 1200860 := by decide +kernel
theorem w22GeometryArithmetic7045_37 : triRankFastB 95 130 38 38 15 = 1200860 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 70 + 61 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_37_0]
  exact w22GeometryArithmetic7045_37_1

private def cML_w22GeometryArithmetic7045_38 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_w22GeometryArithmetic7045_38 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377]
private theorem cMF_w22GeometryArithmetic7045_38 : cFastB 38 38 15 168 38 38 = 384 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_38 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_38 : buildCMid 38 38 15 168 (nmin (130 + 1) 38) 0 = cML_w22GeometryArithmetic7045_38 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_38 : buildRInf 13 384 200 1 = rIL_w22GeometryArithmetic7045_38 := by decide +kernel
private theorem w22GeometryArithmetic7045_38_0 : pluckerChunk 130 38 38 15 168 13 19 cML_w22GeometryArithmetic7045_38 rIL_w22GeometryArithmetic7045_38 384 26 180 0 0 = (183050, 2899560) := by decide +kernel
private theorem w22GeometryArithmetic7045_38_1 : pluckerChunk 130 38 38 15 168 13 19 cML_w22GeometryArithmetic7045_38 rIL_w22GeometryArithmetic7045_38 384 26 154 183050 2899560 = (981296, 20224452) := by decide +kernel
private theorem w22GeometryArithmetic7045_38_2 : pluckerChunk 130 38 38 15 168 13 19 cML_w22GeometryArithmetic7045_38 rIL_w22GeometryArithmetic7045_38 384 26 128 981296 20224452 = (1655164, 49832342) := by decide +kernel
private theorem w22GeometryArithmetic7045_38_3 : pluckerChunk 130 38 38 15 168 13 19 cML_w22GeometryArithmetic7045_38 rIL_w22GeometryArithmetic7045_38 384 26 102 1655164 49832342 = (2069448, 78658776) := by decide +kernel
private theorem w22GeometryArithmetic7045_38_4 : pluckerChunk 130 38 38 15 168 13 19 cML_w22GeometryArithmetic7045_38 rIL_w22GeometryArithmetic7045_38 384 26 76 2069448 78658776 = (2225933, 93386074) := by decide +kernel
private theorem w22GeometryArithmetic7045_38_5 : pluckerChunk 130 38 38 15 168 13 19 cML_w22GeometryArithmetic7045_38 rIL_w22GeometryArithmetic7045_38 384 26 50 2225933 93386074 = (2231695, 94056161) := by decide +kernel
private theorem w22GeometryArithmetic7045_38_6 : pluckerChunk 130 38 38 15 168 13 19 cML_w22GeometryArithmetic7045_38 rIL_w22GeometryArithmetic7045_38 384 26 24 2231695 94056161 = (2231695, 94056161) := by decide +kernel
private theorem w22GeometryArithmetic7045_38_7 : pluckerChunk 130 38 38 15 168 13 19 cML_w22GeometryArithmetic7045_38 rIL_w22GeometryArithmetic7045_38 384 24 0 2231695 94056161 = (2231695, 94056161) := by decide +kernel
theorem w22GeometryArithmetic7045_38 : pluckerUGFast 130 38 38 15 168 13 = (2231695, 94056161) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_38 root_w22GeometryArithmetic7045_38 cm_w22GeometryArithmetic7045_38 rl_w22GeometryArithmetic7045_38
  rw [show 38 + 168 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_38_0]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_38_1]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_38_2]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_38_3]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_38_4]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_38_5]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_38_6]
  exact w22GeometryArithmetic7045_38_7

private def cML_w22GeometryArithmetic7045_39 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_w22GeometryArithmetic7045_39 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369]
private theorem cMF_w22GeometryArithmetic7045_39 : cFastB 38 38 15 168 38 38 = 384 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_39 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_39 : buildCMid 38 38 15 168 (nmin (130 + 1) 38) 0 = cML_w22GeometryArithmetic7045_39 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_39 : buildRInf 15 384 200 1 = rIL_w22GeometryArithmetic7045_39 := by decide +kernel
private theorem w22GeometryArithmetic7045_39_0 : pluckerChunk 130 38 38 15 168 15 19 cML_w22GeometryArithmetic7045_39 rIL_w22GeometryArithmetic7045_39 384 26 180 0 0 = (179592, 3204060) := by decide +kernel
private theorem w22GeometryArithmetic7045_39_1 : pluckerChunk 130 38 38 15 168 15 19 cML_w22GeometryArithmetic7045_39 rIL_w22GeometryArithmetic7045_39 384 26 154 179592 3204060 = (959463, 21762349) := by decide +kernel
private theorem w22GeometryArithmetic7045_39_2 : pluckerChunk 130 38 38 15 168 15 19 cML_w22GeometryArithmetic7045_39 rIL_w22GeometryArithmetic7045_39 384 26 128 959463 21762349 = (1611075, 51843725) := by decide +kernel
private theorem w22GeometryArithmetic7045_39_3 : pluckerChunk 130 38 38 15 168 15 19 cML_w22GeometryArithmetic7045_39 rIL_w22GeometryArithmetic7045_39 384 26 102 1611075 51843725 = (2003103, 79986333) := by decide +kernel
private theorem w22GeometryArithmetic7045_39_4 : pluckerChunk 130 38 38 15 168 15 19 cML_w22GeometryArithmetic7045_39 rIL_w22GeometryArithmetic7045_39 384 26 76 2003103 79986333 = (2138711, 93018771) := by decide +kernel
private theorem w22GeometryArithmetic7045_39_5 : pluckerChunk 130 38 38 15 168 15 19 cML_w22GeometryArithmetic7045_39 rIL_w22GeometryArithmetic7045_39 384 26 50 2138711 93018771 = (2141439, 93342964) := by decide +kernel
private theorem w22GeometryArithmetic7045_39_6 : pluckerChunk 130 38 38 15 168 15 19 cML_w22GeometryArithmetic7045_39 rIL_w22GeometryArithmetic7045_39 384 26 24 2141439 93342964 = (2141439, 93342964) := by decide +kernel
private theorem w22GeometryArithmetic7045_39_7 : pluckerChunk 130 38 38 15 168 15 19 cML_w22GeometryArithmetic7045_39 rIL_w22GeometryArithmetic7045_39 384 24 0 2141439 93342964 = (2141439, 93342964) := by decide +kernel
theorem w22GeometryArithmetic7045_39 : pluckerUGFast 130 38 38 15 168 15 = (2141439, 93342964) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_39 root_w22GeometryArithmetic7045_39 cm_w22GeometryArithmetic7045_39 rl_w22GeometryArithmetic7045_39
  rw [show 38 + 168 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_39_0]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_39_1]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_39_2]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_39_3]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_39_4]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_39_5]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_39_6]
  exact w22GeometryArithmetic7045_39_7

private theorem w22GeometryArithmetic7045_40_0 : triRankChunk 89 36 36 13 70 53 0 = 274627 := by decide +kernel
private theorem w22GeometryArithmetic7045_40_1 : triRankChunk 89 36 36 13 53 0 274627 = 920447 := by decide +kernel
theorem w22GeometryArithmetic7045_40 : triRankFastB 89 122 36 36 13 = 920447 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_40_0]
  exact w22GeometryArithmetic7045_40_1

private def cML_w22GeometryArithmetic7045_41 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_w22GeometryArithmetic7045_41 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319]
private theorem cMF_w22GeometryArithmetic7045_41 : cFastB 36 36 13 158 36 36 = 336 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_41 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_41 : buildCMid 36 36 13 158 (nmin (122 + 1) 36) 0 = cML_w22GeometryArithmetic7045_41 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_41 : buildRInf 10 336 200 1 = rIL_w22GeometryArithmetic7045_41 := by decide +kernel
private theorem w22GeometryArithmetic7045_41_0 : pluckerChunk 122 36 36 13 158 10 18 cML_w22GeometryArithmetic7045_41 rIL_w22GeometryArithmetic7045_41 336 26 168 0 0 = (174405, 2239635) := by decide +kernel
private theorem w22GeometryArithmetic7045_41_1 : pluckerChunk 122 36 36 13 158 10 18 cML_w22GeometryArithmetic7045_41 rIL_w22GeometryArithmetic7045_41 336 26 142 174405 2239635 = (860355, 15633607) := by decide +kernel
private theorem w22GeometryArithmetic7045_41_2 : pluckerChunk 122 36 36 13 158 10 18 cML_w22GeometryArithmetic7045_41 rIL_w22GeometryArithmetic7045_41 336 26 116 860355 15633607 = (1401311, 38579569) := by decide +kernel
private theorem w22GeometryArithmetic7045_41_3 : pluckerChunk 122 36 36 13 158 10 18 cML_w22GeometryArithmetic7045_41 rIL_w22GeometryArithmetic7045_41 336 26 90 1401311 38579569 = (1715131, 59900427) := by decide +kernel
private theorem w22GeometryArithmetic7045_41_4 : pluckerChunk 122 36 36 13 158 10 18 cML_w22GeometryArithmetic7045_41 rIL_w22GeometryArithmetic7045_41 336 26 64 1715131 59900427 = (1808250, 68435488) := by decide +kernel
private theorem w22GeometryArithmetic7045_41_5 : pluckerChunk 122 36 36 13 158 10 18 cML_w22GeometryArithmetic7045_41 rIL_w22GeometryArithmetic7045_41 336 26 38 1808250 68435488 = (1808934, 68513868) := by decide +kernel
private theorem w22GeometryArithmetic7045_41_6 : pluckerChunk 122 36 36 13 158 10 18 cML_w22GeometryArithmetic7045_41 rIL_w22GeometryArithmetic7045_41 336 26 12 1808934 68513868 = (1808934, 68513868) := by decide +kernel
private theorem w22GeometryArithmetic7045_41_7 : pluckerChunk 122 36 36 13 158 10 18 cML_w22GeometryArithmetic7045_41 rIL_w22GeometryArithmetic7045_41 336 12 0 1808934 68513868 = (1808934, 68513868) := by decide +kernel
theorem w22GeometryArithmetic7045_41 : pluckerUGFast 122 36 36 13 158 10 = (1808934, 68513868) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_41 root_w22GeometryArithmetic7045_41 cm_w22GeometryArithmetic7045_41 rl_w22GeometryArithmetic7045_41
  rw [show 36 + 158 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_41_0]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_41_1]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_41_2]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_41_3]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_41_4]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_41_5]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_41_6]
  exact w22GeometryArithmetic7045_41_7

end Koala7000.MiddleBanks

end BundlePiece6

section BundlePiece7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w22GeometryArithmetic7045_42 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_w22GeometryArithmetic7045_42 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327]
private theorem cMF_w22GeometryArithmetic7045_42 : cFastB 36 36 13 158 36 36 = 336 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_42 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_42 : buildCMid 36 36 13 158 (nmin (122 + 1) 36) 0 = cML_w22GeometryArithmetic7045_42 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_42 : buildRInf 13 336 200 1 = rIL_w22GeometryArithmetic7045_42 := by decide +kernel
private theorem w22GeometryArithmetic7045_42_0 : pluckerChunk 122 36 36 13 158 13 18 cML_w22GeometryArithmetic7045_42 rIL_w22GeometryArithmetic7045_42 336 26 168 0 0 = (169218, 2680824) := by decide +kernel
private theorem w22GeometryArithmetic7045_42_1 : pluckerChunk 122 36 36 13 158 13 18 cML_w22GeometryArithmetic7045_42 rIL_w22GeometryArithmetic7045_42 336 26 142 169218 2680824 = (829166, 17705206) := by decide +kernel
private theorem w22GeometryArithmetic7045_42_2 : pluckerChunk 122 36 36 13 158 13 18 cML_w22GeometryArithmetic7045_42 rIL_w22GeometryArithmetic7045_42 336 26 116 829166 17705206 = (1339156, 41147846) := by decide +kernel
private theorem w22GeometryArithmetic7045_42_3 : pluckerChunk 122 36 36 13 158 13 18 cML_w22GeometryArithmetic7045_42 rIL_w22GeometryArithmetic7045_42 336 26 90 1339156 41147846 = (1622010, 61355150) := by decide +kernel
private theorem w22GeometryArithmetic7045_42_4 : pluckerChunk 122 36 36 13 158 13 18 cML_w22GeometryArithmetic7045_42 rIL_w22GeometryArithmetic7045_42 336 26 64 1622010 61355150 = (1689757, 67762624) := by decide +kernel
private theorem w22GeometryArithmetic7045_42_5 : pluckerChunk 122 36 36 13 158 13 18 cML_w22GeometryArithmetic7045_42 rIL_w22GeometryArithmetic7045_42 336 26 38 1689757 67762624 = (1689766, 67763709) := by decide +kernel
private theorem w22GeometryArithmetic7045_42_6 : pluckerChunk 122 36 36 13 158 13 18 cML_w22GeometryArithmetic7045_42 rIL_w22GeometryArithmetic7045_42 336 26 12 1689766 67763709 = (1689766, 67763709) := by decide +kernel
private theorem w22GeometryArithmetic7045_42_7 : pluckerChunk 122 36 36 13 158 13 18 cML_w22GeometryArithmetic7045_42 rIL_w22GeometryArithmetic7045_42 336 12 0 1689766 67763709 = (1689766, 67763709) := by decide +kernel
theorem w22GeometryArithmetic7045_42 : pluckerUGFast 122 36 36 13 158 13 = (1689766, 67763709) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_42 root_w22GeometryArithmetic7045_42 cm_w22GeometryArithmetic7045_42 rl_w22GeometryArithmetic7045_42
  rw [show 36 + 158 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_42_0]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_42_1]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_42_2]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_42_3]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_42_4]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_42_5]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_42_6]
  exact w22GeometryArithmetic7045_42_7

private theorem w22GeometryArithmetic7045_43_0 : triRankChunk 83 34 34 13 70 44 0 = 281859 := by decide +kernel
private theorem w22GeometryArithmetic7045_43_1 : triRankChunk 83 34 34 13 44 0 281859 = 731308 := by decide +kernel
theorem w22GeometryArithmetic7045_43 : triRankFastB 83 113 34 34 13 = 731308 := by
  apply triRankFastB_of_chunk
  rw [show 113 + 1 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_43_0]
  exact w22GeometryArithmetic7045_43_1

private def cML_w22GeometryArithmetic7045_44 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_w22GeometryArithmetic7045_44 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306]
private theorem cMF_w22GeometryArithmetic7045_44 : cFastB 34 34 13 147 34 34 = 308 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_44 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_44 : buildCMid 34 34 13 147 (nmin (113 + 1) 34) 0 = cML_w22GeometryArithmetic7045_44 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_44 : buildRInf 9 308 200 1 = rIL_w22GeometryArithmetic7045_44 := by decide +kernel
private theorem w22GeometryArithmetic7045_44_0 : pluckerChunk 113 34 34 13 147 9 17 cML_w22GeometryArithmetic7045_44 rIL_w22GeometryArithmetic7045_44 308 26 155 0 0 = (160573, 1901822) := by decide +kernel
private theorem w22GeometryArithmetic7045_44_1 : pluckerChunk 113 34 34 13 147 9 17 cML_w22GeometryArithmetic7045_44 rIL_w22GeometryArithmetic7045_44 308 26 129 160573 1901822 = (746076, 13159862) := by decide +kernel
private theorem w22GeometryArithmetic7045_44_2 : pluckerChunk 113 34 34 13 147 9 17 cML_w22GeometryArithmetic7045_44 rIL_w22GeometryArithmetic7045_44 308 26 103 746076 13159862 = (1174010, 31450186) := by decide +kernel
private theorem w22GeometryArithmetic7045_44_3 : pluckerChunk 113 34 34 13 147 9 17 cML_w22GeometryArithmetic7045_44 rIL_w22GeometryArithmetic7045_44 308 26 77 1174010 31450186 = (1393736, 46383488) := by decide +kernel
private theorem w22GeometryArithmetic7045_44_4 : pluckerChunk 113 34 34 13 147 9 17 cML_w22GeometryArithmetic7045_44 rIL_w22GeometryArithmetic7045_44 308 26 51 1393736 46383488 = (1430676, 49708881) := by decide +kernel
private theorem w22GeometryArithmetic7045_44_5 : pluckerChunk 113 34 34 13 147 9 17 cML_w22GeometryArithmetic7045_44 rIL_w22GeometryArithmetic7045_44 308 26 25 1430676 49708881 = (1430676, 49708881) := by decide +kernel
private theorem w22GeometryArithmetic7045_44_6 : pluckerChunk 113 34 34 13 147 9 17 cML_w22GeometryArithmetic7045_44 rIL_w22GeometryArithmetic7045_44 308 25 0 1430676 49708881 = (1430676, 49708881) := by decide +kernel
theorem w22GeometryArithmetic7045_44 : pluckerUGFast 113 34 34 13 147 9 = (1430676, 49708881) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_44 root_w22GeometryArithmetic7045_44 cm_w22GeometryArithmetic7045_44 rl_w22GeometryArithmetic7045_44
  rw [show 34 + 147 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_44_0]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_44_1]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_44_2]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_44_3]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_44_4]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_44_5]
  exact w22GeometryArithmetic7045_44_6

private def cML_w22GeometryArithmetic7045_45 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_w22GeometryArithmetic7045_45 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303]
private theorem cMF_w22GeometryArithmetic7045_45 : cFastB 34 34 13 147 34 34 = 308 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_45 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_45 : buildCMid 34 34 13 147 (nmin (113 + 1) 34) 0 = cML_w22GeometryArithmetic7045_45 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_45 : buildRInf 13 308 200 1 = rIL_w22GeometryArithmetic7045_45 := by decide +kernel
private theorem w22GeometryArithmetic7045_45_0 : pluckerChunk 113 34 34 13 147 13 17 cML_w22GeometryArithmetic7045_45 rIL_w22GeometryArithmetic7045_45 308 26 155 0 0 = (153657, 2434746) := by decide +kernel
private theorem w22GeometryArithmetic7045_45_1 : pluckerChunk 113 34 34 13 147 13 17 cML_w22GeometryArithmetic7045_45 rIL_w22GeometryArithmetic7045_45 308 26 129 153657 2434746 = (706062, 15468542) := by decide +kernel
private theorem w22GeometryArithmetic7045_45_2 : pluckerChunk 113 34 34 13 147 13 17 cML_w22GeometryArithmetic7045_45 rIL_w22GeometryArithmetic7045_45 308 26 103 706062 15468542 = (1096062, 33979710) := by decide +kernel
private theorem w22GeometryArithmetic7045_45_3 : pluckerChunk 113 34 34 13 147 13 17 cML_w22GeometryArithmetic7045_45 rIL_w22GeometryArithmetic7045_45 308 26 77 1096062 33979710 = (1277870, 47162423) := by decide +kernel
private theorem w22GeometryArithmetic7045_45_4 : pluckerChunk 113 34 34 13 147 13 17 cML_w22GeometryArithmetic7045_45 rIL_w22GeometryArithmetic7045_45 308 26 51 1277870 47162423 = (1296173, 48885145) := by decide +kernel
private theorem w22GeometryArithmetic7045_45_5 : pluckerChunk 113 34 34 13 147 13 17 cML_w22GeometryArithmetic7045_45 rIL_w22GeometryArithmetic7045_45 308 26 25 1296173 48885145 = (1296173, 48885145) := by decide +kernel
private theorem w22GeometryArithmetic7045_45_6 : pluckerChunk 113 34 34 13 147 13 17 cML_w22GeometryArithmetic7045_45 rIL_w22GeometryArithmetic7045_45 308 25 0 1296173 48885145 = (1296173, 48885145) := by decide +kernel
theorem w22GeometryArithmetic7045_45 : pluckerUGFast 113 34 34 13 147 13 = (1296173, 48885145) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_45 root_w22GeometryArithmetic7045_45 cm_w22GeometryArithmetic7045_45 rl_w22GeometryArithmetic7045_45
  rw [show 34 + 147 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_45_0]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_45_1]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_45_2]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_45_3]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_45_4]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_45_5]
  exact w22GeometryArithmetic7045_45_6

private theorem w22GeometryArithmetic7045_46_0 : triRankChunk 79 32 32 12 70 39 0 = 256798 := by decide +kernel
private theorem w22GeometryArithmetic7045_46_1 : triRankChunk 79 32 32 12 39 0 256798 = 590222 := by decide +kernel
theorem w22GeometryArithmetic7045_46 : triRankFastB 79 108 32 32 12 = 590222 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_46_0]
  exact w22GeometryArithmetic7045_46_1

private def cML_w22GeometryArithmetic7045_47 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 207, 218, 228, 237, 245, 252, 258, 263, 267, 270, 272]
private def rIL_w22GeometryArithmetic7045_47 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272]
private theorem cMF_w22GeometryArithmetic7045_47 : cFastB 32 32 12 140 32 32 = 273 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_47 : Nat.sqrt 273 = 16 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_47 : buildCMid 32 32 12 140 (nmin (108 + 1) 32) 0 = cML_w22GeometryArithmetic7045_47 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_47 : buildRInf 8 273 200 1 = rIL_w22GeometryArithmetic7045_47 := by decide +kernel
private theorem w22GeometryArithmetic7045_47_0 : pluckerChunk 108 32 32 12 140 8 16 cML_w22GeometryArithmetic7045_47 rIL_w22GeometryArithmetic7045_47 273 26 146 0 0 = (153657, 1666461) := by decide +kernel
private theorem w22GeometryArithmetic7045_47_1 : pluckerChunk 108 32 32 12 140 8 16 cML_w22GeometryArithmetic7045_47 rIL_w22GeometryArithmetic7045_47 273 26 120 153657 1666461 = (656910, 11327417) := by decide +kernel
private theorem w22GeometryArithmetic7045_47_2 : pluckerChunk 108 32 32 12 140 8 16 cML_w22GeometryArithmetic7045_47 rIL_w22GeometryArithmetic7045_47 273 26 94 656910 11327417 = (1002801, 26316287) := by decide +kernel
private theorem w22GeometryArithmetic7045_47_3 : pluckerChunk 108 32 32 12 140 8 16 cML_w22GeometryArithmetic7045_47 rIL_w22GeometryArithmetic7045_47 273 26 68 1002801 26316287 = (1164160, 37331479) := by decide +kernel
private theorem w22GeometryArithmetic7045_47_4 : pluckerChunk 108 32 32 12 140 8 16 cML_w22GeometryArithmetic7045_47 rIL_w22GeometryArithmetic7045_47 273 26 42 1164160 37331479 = (1181011, 38840884) := by decide +kernel
private theorem w22GeometryArithmetic7045_47_5 : pluckerChunk 108 32 32 12 140 8 16 cML_w22GeometryArithmetic7045_47 rIL_w22GeometryArithmetic7045_47 273 26 16 1181011 38840884 = (1181011, 38840884) := by decide +kernel
private theorem w22GeometryArithmetic7045_47_6 : pluckerChunk 108 32 32 12 140 8 16 cML_w22GeometryArithmetic7045_47 rIL_w22GeometryArithmetic7045_47 273 16 0 1181011 38840884 = (1181011, 38840884) := by decide +kernel
theorem w22GeometryArithmetic7045_47 : pluckerUGFast 108 32 32 12 140 8 = (1181011, 38840884) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_47 root_w22GeometryArithmetic7045_47 cm_w22GeometryArithmetic7045_47 rl_w22GeometryArithmetic7045_47
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_47_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_47_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_47_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_47_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_47_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_47_5]
  exact w22GeometryArithmetic7045_47_6

end Koala7000.MiddleBanks

end BundlePiece7

section BundlePiece8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w22GeometryArithmetic7045_48 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 207, 218, 228, 237, 245, 252, 258, 263, 267, 270, 272]
private def rIL_w22GeometryArithmetic7045_48 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272]
private theorem cMF_w22GeometryArithmetic7045_48 : cFastB 32 32 12 140 32 32 = 273 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_48 : Nat.sqrt 273 = 16 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_48 : buildCMid 32 32 12 140 (nmin (108 + 1) 32) 0 = cML_w22GeometryArithmetic7045_48 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_48 : buildRInf 12 273 200 1 = rIL_w22GeometryArithmetic7045_48 := by decide +kernel
private theorem w22GeometryArithmetic7045_48_0 : pluckerChunk 108 32 32 12 140 12 16 cML_w22GeometryArithmetic7045_48 rIL_w22GeometryArithmetic7045_48 273 26 146 0 0 = (146741, 2178637) := by decide +kernel
private theorem w22GeometryArithmetic7045_48_1 : pluckerChunk 108 32 32 12 140 12 16 cML_w22GeometryArithmetic7045_48 rIL_w22GeometryArithmetic7045_48 273 26 120 146741 2178637 = (619218, 13352600) := by decide +kernel
private theorem w22GeometryArithmetic7045_48_2 : pluckerChunk 108 32 32 12 140 12 16 cML_w22GeometryArithmetic7045_48 rIL_w22GeometryArithmetic7045_48 273 26 94 619218 13352600 = (930919, 28353066) := by decide +kernel
private theorem w22GeometryArithmetic7045_48_3 : pluckerChunk 108 32 32 12 140 12 16 cML_w22GeometryArithmetic7045_48 rIL_w22GeometryArithmetic7045_48 273 26 68 930919 28353066 = (1058328, 37621183) := by decide +kernel
private theorem w22GeometryArithmetic7045_48_4 : pluckerChunk 108 32 32 12 140 12 16 cML_w22GeometryArithmetic7045_48 rIL_w22GeometryArithmetic7045_48 273 26 42 1058328 37621183 = (1064388, 38191634) := by decide +kernel
private theorem w22GeometryArithmetic7045_48_5 : pluckerChunk 108 32 32 12 140 12 16 cML_w22GeometryArithmetic7045_48 rIL_w22GeometryArithmetic7045_48 273 26 16 1064388 38191634 = (1064388, 38191634) := by decide +kernel
private theorem w22GeometryArithmetic7045_48_6 : pluckerChunk 108 32 32 12 140 12 16 cML_w22GeometryArithmetic7045_48 rIL_w22GeometryArithmetic7045_48 273 16 0 1064388 38191634 = (1064388, 38191634) := by decide +kernel
theorem w22GeometryArithmetic7045_48 : pluckerUGFast 108 32 32 12 140 12 = (1064388, 38191634) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_48 root_w22GeometryArithmetic7045_48 cm_w22GeometryArithmetic7045_48 rl_w22GeometryArithmetic7045_48
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_48_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_48_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_48_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_48_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_48_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_48_5]
  exact w22GeometryArithmetic7045_48_6

private theorem w22GeometryArithmetic7045_49_0 : triRankChunk 75 30 30 12 70 34 0 = 238952 := by decide +kernel
private theorem w22GeometryArithmetic7045_49_1 : triRankChunk 75 30 30 12 34 0 238952 = 483729 := by decide +kernel
theorem w22GeometryArithmetic7045_49 : triRankFastB 75 103 30 30 12 = 483729 := by
  apply triRankFastB_of_chunk
  rw [show 103 + 1 = 70 + 34 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_49_0]
  exact w22GeometryArithmetic7045_49_1

private def cML_w22GeometryArithmetic7045_50 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 181, 192, 202, 211, 219, 226, 232, 237, 241, 244, 246]
private def rIL_w22GeometryArithmetic7045_50 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234]
private theorem cMF_w22GeometryArithmetic7045_50 : cFastB 30 30 12 133 30 30 = 247 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_50 : Nat.sqrt 247 = 15 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_50 : buildCMid 30 30 12 133 (nmin (103 + 1) 30) 0 = cML_w22GeometryArithmetic7045_50 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_50 : buildRInf 8 247 200 1 = rIL_w22GeometryArithmetic7045_50 := by decide +kernel
private theorem w22GeometryArithmetic7045_50_0 : pluckerChunk 103 30 30 12 133 8 15 cML_w22GeometryArithmetic7045_50 rIL_w22GeometryArithmetic7045_50 247 26 137 0 0 = (145012, 1572976) := by decide +kernel
private theorem w22GeometryArithmetic7045_50_1 : pluckerChunk 103 30 30 12 133 8 15 cML_w22GeometryArithmetic7045_50 rIL_w22GeometryArithmetic7045_50 247 26 111 145012 1572976 = (575180, 10286447) := by decide +kernel
private theorem w22GeometryArithmetic7045_50_2 : pluckerChunk 103 30 30 12 133 8 15 cML_w22GeometryArithmetic7045_50 rIL_w22GeometryArithmetic7045_50 247 26 85 575180 10286447 = (850897, 22685249) := by decide +kernel
private theorem w22GeometryArithmetic7045_50_3 : pluckerChunk 103 30 30 12 133 8 15 cML_w22GeometryArithmetic7045_50 rIL_w22GeometryArithmetic7045_50 247 26 59 850897 22685249 = (960052, 30252371) := by decide +kernel
private theorem w22GeometryArithmetic7045_50_4 : pluckerChunk 103 30 30 12 133 8 15 cML_w22GeometryArithmetic7045_50 rIL_w22GeometryArithmetic7045_50 247 26 33 960052 30252371 = (964670, 30669056) := by decide +kernel
private theorem w22GeometryArithmetic7045_50_5 : pluckerChunk 103 30 30 12 133 8 15 cML_w22GeometryArithmetic7045_50 rIL_w22GeometryArithmetic7045_50 247 26 7 964670 30669056 = (964670, 30669056) := by decide +kernel
private theorem w22GeometryArithmetic7045_50_6 : pluckerChunk 103 30 30 12 133 8 15 cML_w22GeometryArithmetic7045_50 rIL_w22GeometryArithmetic7045_50 247 7 0 964670 30669056 = (964670, 30669056) := by decide +kernel
theorem w22GeometryArithmetic7045_50 : pluckerUGFast 103 30 30 12 133 8 = (964670, 30669056) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_50 root_w22GeometryArithmetic7045_50 cm_w22GeometryArithmetic7045_50 rl_w22GeometryArithmetic7045_50
  rw [show 30 + 133 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_50_0]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_50_1]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_50_2]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_50_3]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_50_4]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_50_5]
  exact w22GeometryArithmetic7045_50_6

private def cML_w22GeometryArithmetic7045_51 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 181, 192, 202, 211, 219, 226, 232, 237, 241, 244, 246]
private def rIL_w22GeometryArithmetic7045_51 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228]
private theorem cMF_w22GeometryArithmetic7045_51 : cFastB 30 30 12 133 30 30 = 247 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_51 : Nat.sqrt 247 = 15 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_51 : buildCMid 30 30 12 133 (nmin (103 + 1) 30) 0 = cML_w22GeometryArithmetic7045_51 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_51 : buildRInf 12 247 200 1 = rIL_w22GeometryArithmetic7045_51 := by decide +kernel
private theorem w22GeometryArithmetic7045_51_0 : pluckerChunk 103 30 30 12 133 12 15 cML_w22GeometryArithmetic7045_51 rIL_w22GeometryArithmetic7045_51 247 26 137 0 0 = (138096, 2050572) := by decide +kernel
private theorem w22GeometryArithmetic7045_51_1 : pluckerChunk 103 30 30 12 133 12 15 cML_w22GeometryArithmetic7045_51 rIL_w22GeometryArithmetic7045_51 247 26 111 138096 2050572 = (539957, 11974857) := by decide +kernel
private theorem w22GeometryArithmetic7045_51_2 : pluckerChunk 103 30 30 12 133 12 15 cML_w22GeometryArithmetic7045_51 rIL_w22GeometryArithmetic7045_51 247 26 85 539957 11974857 = (785462, 24155337) := by decide +kernel
private theorem w22GeometryArithmetic7045_51_3 : pluckerChunk 103 30 30 12 133 12 15 cML_w22GeometryArithmetic7045_51 rIL_w22GeometryArithmetic7045_51 247 26 59 785462 24155337 = (865780, 30048861) := by decide +kernel
private theorem w22GeometryArithmetic7045_51_4 : pluckerChunk 103 30 30 12 133 12 15 cML_w22GeometryArithmetic7045_51 rIL_w22GeometryArithmetic7045_51 247 26 33 865780 30048861 = (866481, 30115835) := by decide +kernel
private theorem w22GeometryArithmetic7045_51_5 : pluckerChunk 103 30 30 12 133 12 15 cML_w22GeometryArithmetic7045_51 rIL_w22GeometryArithmetic7045_51 247 26 7 866481 30115835 = (866481, 30115835) := by decide +kernel
private theorem w22GeometryArithmetic7045_51_6 : pluckerChunk 103 30 30 12 133 12 15 cML_w22GeometryArithmetic7045_51 rIL_w22GeometryArithmetic7045_51 247 7 0 866481 30115835 = (866481, 30115835) := by decide +kernel
theorem w22GeometryArithmetic7045_51 : pluckerUGFast 103 30 30 12 133 12 = (866481, 30115835) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_51 root_w22GeometryArithmetic7045_51 cm_w22GeometryArithmetic7045_51 rl_w22GeometryArithmetic7045_51
  rw [show 30 + 133 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_51_0]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_51_1]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_51_2]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_51_3]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_51_4]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_51_5]
  exact w22GeometryArithmetic7045_51_6

private theorem w22GeometryArithmetic7045_52_0 : triRankChunk 76 30 30 13 70 35 0 = 243732 := by decide +kernel
private theorem w22GeometryArithmetic7045_52_1 : triRankChunk 76 30 30 13 35 0 243732 = 508731 := by decide +kernel
theorem w22GeometryArithmetic7045_52 : triRankFastB 76 104 30 30 13 = 508731 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_52_0]
  exact w22GeometryArithmetic7045_52_1

private def cML_w22GeometryArithmetic7045_53 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w22GeometryArithmetic7045_53 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240]
private theorem cMF_w22GeometryArithmetic7045_53 : cFastB 30 30 13 134 30 30 = 252 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_53 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_53 : buildCMid 30 30 13 134 (nmin (104 + 1) 30) 0 = cML_w22GeometryArithmetic7045_53 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_53 : buildRInf 7 252 200 1 = rIL_w22GeometryArithmetic7045_53 := by decide +kernel
private theorem w22GeometryArithmetic7045_53_0 : pluckerChunk 104 30 30 13 134 7 15 cML_w22GeometryArithmetic7045_53 rIL_w22GeometryArithmetic7045_53 252 26 138 0 0 = (148470, 1461900) := by decide +kernel
private theorem w22GeometryArithmetic7045_53_1 : pluckerChunk 104 30 30 13 134 7 15 cML_w22GeometryArithmetic7045_53 rIL_w22GeometryArithmetic7045_53 252 26 112 148470 1461900 = (601978, 10042125) := by decide +kernel
private theorem w22GeometryArithmetic7045_53_2 : pluckerChunk 104 30 30 13 134 7 15 cML_w22GeometryArithmetic7045_53 rIL_w22GeometryArithmetic7045_53 252 26 86 601978 10042125 = (899704, 22987187) := by decide +kernel
private theorem w22GeometryArithmetic7045_53_3 : pluckerChunk 104 30 30 13 134 7 15 cML_w22GeometryArithmetic7045_53 rIL_w22GeometryArithmetic7045_53 252 26 60 899704 22987187 = (1027228, 31664977) := by decide +kernel
private theorem w22GeometryArithmetic7045_53_4 : pluckerChunk 104 30 30 13 134 7 15 cML_w22GeometryArithmetic7045_53 rIL_w22GeometryArithmetic7045_53 252 26 34 1027228 31664977 = (1035894, 32434345) := by decide +kernel
private theorem w22GeometryArithmetic7045_53_5 : pluckerChunk 104 30 30 13 134 7 15 cML_w22GeometryArithmetic7045_53 rIL_w22GeometryArithmetic7045_53 252 26 8 1035894 32434345 = (1035894, 32434345) := by decide +kernel
private theorem w22GeometryArithmetic7045_53_6 : pluckerChunk 104 30 30 13 134 7 15 cML_w22GeometryArithmetic7045_53 rIL_w22GeometryArithmetic7045_53 252 8 0 1035894 32434345 = (1035894, 32434345) := by decide +kernel
theorem w22GeometryArithmetic7045_53 : pluckerUGFast 104 30 30 13 134 7 = (1035894, 32434345) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_53 root_w22GeometryArithmetic7045_53 cm_w22GeometryArithmetic7045_53 rl_w22GeometryArithmetic7045_53
  rw [show 30 + 134 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_53_0]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_53_1]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_53_2]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_53_3]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_53_4]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_53_5]
  exact w22GeometryArithmetic7045_53_6

end Koala7000.MiddleBanks

end BundlePiece8

section BundlePiece9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w22GeometryArithmetic7045_54 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w22GeometryArithmetic7045_54 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233]
private theorem cMF_w22GeometryArithmetic7045_54 : cFastB 30 30 13 134 30 30 = 252 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_54 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_54 : buildCMid 30 30 13 134 (nmin (104 + 1) 30) 0 = cML_w22GeometryArithmetic7045_54 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_54 : buildRInf 13 252 200 1 = rIL_w22GeometryArithmetic7045_54 := by decide +kernel
private theorem w22GeometryArithmetic7045_54_0 : pluckerChunk 104 30 30 13 134 13 15 cML_w22GeometryArithmetic7045_54 rIL_w22GeometryArithmetic7045_54 252 26 138 0 0 = (138096, 2188668) := by decide +kernel
private theorem w22GeometryArithmetic7045_54_1 : pluckerChunk 104 30 30 13 134 13 15 cML_w22GeometryArithmetic7045_54 rIL_w22GeometryArithmetic7045_54 252 26 112 138096 2188668 = (548023, 12692892) := by decide +kernel
private theorem w22GeometryArithmetic7045_54_2 : pluckerChunk 104 30 30 13 134 13 15 cML_w22GeometryArithmetic7045_54 rIL_w22GeometryArithmetic7045_54 252 26 86 548023 12692892 = (798923, 25374002) := by decide +kernel
private theorem w22GeometryArithmetic7045_54_3 : pluckerChunk 104 30 30 13 134 13 15 cML_w22GeometryArithmetic7045_54 rIL_w22GeometryArithmetic7045_54 252 26 60 798923 25374002 = (881256, 31491529) := by decide +kernel
private theorem w22GeometryArithmetic7045_54_4 : pluckerChunk 104 30 30 13 134 13 15 cML_w22GeometryArithmetic7045_54 rIL_w22GeometryArithmetic7045_54 252 26 34 881256 31491529 = (881977, 31561075) := by decide +kernel
private theorem w22GeometryArithmetic7045_54_5 : pluckerChunk 104 30 30 13 134 13 15 cML_w22GeometryArithmetic7045_54 rIL_w22GeometryArithmetic7045_54 252 26 8 881977 31561075 = (881977, 31561075) := by decide +kernel
private theorem w22GeometryArithmetic7045_54_6 : pluckerChunk 104 30 30 13 134 13 15 cML_w22GeometryArithmetic7045_54 rIL_w22GeometryArithmetic7045_54 252 8 0 881977 31561075 = (881977, 31561075) := by decide +kernel
theorem w22GeometryArithmetic7045_54 : pluckerUGFast 104 30 30 13 134 13 = (881977, 31561075) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_54 root_w22GeometryArithmetic7045_54 cm_w22GeometryArithmetic7045_54 rl_w22GeometryArithmetic7045_54
  rw [show 30 + 134 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_54_0]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_54_1]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_54_2]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_54_3]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_54_4]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_54_5]
  exact w22GeometryArithmetic7045_54_6

private theorem w22GeometryArithmetic7045_55_0 : triRankChunk 73 30 30 12 70 31 0 = 249323 := by decide +kernel
private theorem w22GeometryArithmetic7045_55_1 : triRankChunk 73 30 30 12 31 0 249323 = 454333 := by decide +kernel
theorem w22GeometryArithmetic7045_55 : triRankFastB 73 100 30 30 12 = 454333 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_55_0]
  exact w22GeometryArithmetic7045_55_1

private def cML_w22GeometryArithmetic7045_56 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 181, 192, 202, 211, 219, 226, 232, 237, 241, 244, 246]
private def rIL_w22GeometryArithmetic7045_56 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240]
private theorem cMF_w22GeometryArithmetic7045_56 : cFastB 30 30 12 130 30 30 = 247 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_56 : Nat.sqrt 247 = 15 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_56 : buildCMid 30 30 12 130 (nmin (100 + 1) 30) 0 = cML_w22GeometryArithmetic7045_56 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_56 : buildRInf 7 247 200 1 = rIL_w22GeometryArithmetic7045_56 := by decide +kernel
private theorem w22GeometryArithmetic7045_56_0 : pluckerChunk 100 30 30 12 130 7 15 cML_w22GeometryArithmetic7045_56 rIL_w22GeometryArithmetic7045_56 247 26 134 0 0 = (141554, 1394028) := by decide +kernel
private theorem w22GeometryArithmetic7045_56_1 : pluckerChunk 100 30 30 12 130 7 15 cML_w22GeometryArithmetic7045_56 rIL_w22GeometryArithmetic7045_56 247 26 108 141554 1394028 = (560554, 9367848) := by decide +kernel
private theorem w22GeometryArithmetic7045_56_2 : pluckerChunk 100 30 30 12 130 7 15 cML_w22GeometryArithmetic7045_56 rIL_w22GeometryArithmetic7045_56 247 26 82 560554 9367848 = (825637, 20912719) := by decide +kernel
private theorem w22GeometryArithmetic7045_56_3 : pluckerChunk 100 30 30 12 130 7 15 cML_w22GeometryArithmetic7045_56 rIL_w22GeometryArithmetic7045_56 247 26 56 825637 20912719 = (924658, 27613114) := by decide +kernel
private theorem w22GeometryArithmetic7045_56_4 : pluckerChunk 100 30 30 12 130 7 15 cML_w22GeometryArithmetic7045_56 rIL_w22GeometryArithmetic7045_56 247 26 30 924658 27613114 = (927813, 27892509) := by decide +kernel
private theorem w22GeometryArithmetic7045_56_5 : pluckerChunk 100 30 30 12 130 7 15 cML_w22GeometryArithmetic7045_56 rIL_w22GeometryArithmetic7045_56 247 26 4 927813 27892509 = (927813, 27892509) := by decide +kernel
private theorem w22GeometryArithmetic7045_56_6 : pluckerChunk 100 30 30 12 130 7 15 cML_w22GeometryArithmetic7045_56 rIL_w22GeometryArithmetic7045_56 247 4 0 927813 27892509 = (927813, 27892509) := by decide +kernel
theorem w22GeometryArithmetic7045_56 : pluckerUGFast 100 30 30 12 130 7 = (927813, 27892509) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_56 root_w22GeometryArithmetic7045_56 cm_w22GeometryArithmetic7045_56 rl_w22GeometryArithmetic7045_56
  rw [show 30 + 130 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_56_0]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_56_1]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_56_2]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_56_3]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_56_4]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_56_5]
  exact w22GeometryArithmetic7045_56_6

private def cML_w22GeometryArithmetic7045_57 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 181, 192, 202, 211, 219, 226, 232, 237, 241, 244, 246]
private def rIL_w22GeometryArithmetic7045_57 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233]
private theorem cMF_w22GeometryArithmetic7045_57 : cFastB 30 30 12 130 30 30 = 247 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_57 : Nat.sqrt 247 = 15 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_57 : buildCMid 30 30 12 130 (nmin (100 + 1) 30) 0 = cML_w22GeometryArithmetic7045_57 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_57 : buildRInf 13 247 200 1 = rIL_w22GeometryArithmetic7045_57 := by decide +kernel
private theorem w22GeometryArithmetic7045_57_0 : pluckerChunk 100 30 30 12 130 13 15 cML_w22GeometryArithmetic7045_57 rIL_w22GeometryArithmetic7045_57 247 26 134 0 0 = (131180, 2079300) := by decide +kernel
private theorem w22GeometryArithmetic7045_57_1 : pluckerChunk 100 30 30 12 130 13 15 cML_w22GeometryArithmetic7045_57 rIL_w22GeometryArithmetic7045_57 247 26 108 131180 2079300 = (507577, 11753216) := by decide +kernel
private theorem w22GeometryArithmetic7045_57_2 : pluckerChunk 100 30 30 12 130 13 15 cML_w22GeometryArithmetic7045_57 rIL_w22GeometryArithmetic7045_57 247 26 82 507577 11753216 = (727004, 22844101) := by decide +kernel
private theorem w22GeometryArithmetic7045_57_3 : pluckerChunk 100 30 30 12 130 13 15 cML_w22GeometryArithmetic7045_57 rIL_w22GeometryArithmetic7045_57 247 26 56 727004 22844101 = (784674, 27083604) := by decide +kernel
private theorem w22GeometryArithmetic7045_57_4 : pluckerChunk 100 30 30 12 130 13 15 cML_w22GeometryArithmetic7045_57 rIL_w22GeometryArithmetic7045_57 247 26 30 784674 27083604 = (784688, 27084977) := by decide +kernel
private theorem w22GeometryArithmetic7045_57_5 : pluckerChunk 100 30 30 12 130 13 15 cML_w22GeometryArithmetic7045_57 rIL_w22GeometryArithmetic7045_57 247 26 4 784688 27084977 = (784688, 27084977) := by decide +kernel
private theorem w22GeometryArithmetic7045_57_6 : pluckerChunk 100 30 30 12 130 13 15 cML_w22GeometryArithmetic7045_57 rIL_w22GeometryArithmetic7045_57 247 4 0 784688 27084977 = (784688, 27084977) := by decide +kernel
theorem w22GeometryArithmetic7045_57 : pluckerUGFast 100 30 30 12 130 13 = (784688, 27084977) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_57 root_w22GeometryArithmetic7045_57 cm_w22GeometryArithmetic7045_57 rl_w22GeometryArithmetic7045_57
  rw [show 30 + 130 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_57_0]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_57_1]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_57_2]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_57_3]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_57_4]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_57_5]
  exact w22GeometryArithmetic7045_57_6

private theorem w22GeometryArithmetic7045_58_0 : triRankChunk 72 29 29 12 70 30 0 = 234636 := by decide +kernel
private theorem w22GeometryArithmetic7045_58_1 : triRankChunk 72 29 29 12 30 0 234636 = 421680 := by decide +kernel
theorem w22GeometryArithmetic7045_58 : triRankFastB 72 99 29 29 12 = 421680 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_58_0]
  exact w22GeometryArithmetic7045_58_1

private def cML_w22GeometryArithmetic7045_59 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w22GeometryArithmetic7045_59 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226]
private theorem cMF_w22GeometryArithmetic7045_59 : cFastB 29 29 12 128 29 29 = 234 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_59 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_59 : buildCMid 29 29 12 128 (nmin (99 + 1) 29) 0 = cML_w22GeometryArithmetic7045_59 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_59 : buildRInf 6 234 200 1 = rIL_w22GeometryArithmetic7045_59 := by decide +kernel
private theorem w22GeometryArithmetic7045_59_0 : pluckerChunk 99 29 29 12 128 6 15 cML_w22GeometryArithmetic7045_59 rIL_w22GeometryArithmetic7045_59 234 26 131 0 0 = (141554, 1252474) := by decide +kernel
private theorem w22GeometryArithmetic7045_59_1 : pluckerChunk 99 29 29 12 128 6 15 cML_w22GeometryArithmetic7045_59 rIL_w22GeometryArithmetic7045_59 234 26 105 141554 1252474 = (541833, 8608190) := by decide +kernel
private theorem w22GeometryArithmetic7045_59_2 : pluckerChunk 99 29 29 12 128 6 15 cML_w22GeometryArithmetic7045_59 rIL_w22GeometryArithmetic7045_59 234 26 79 541833 8608190 = (792915, 19407719) := by decide +kernel
private theorem w22GeometryArithmetic7045_59_3 : pluckerChunk 99 29 29 12 128 6 15 cML_w22GeometryArithmetic7045_59 rIL_w22GeometryArithmetic7045_59 234 26 53 792915 19407719 = (886713, 25697656) := by decide +kernel
private theorem w22GeometryArithmetic7045_59_4 : pluckerChunk 99 29 29 12 128 6 15 cML_w22GeometryArithmetic7045_59 rIL_w22GeometryArithmetic7045_59 234 26 27 886713 25697656 = (889758, 25964660) := by decide +kernel
private theorem w22GeometryArithmetic7045_59_5 : pluckerChunk 99 29 29 12 128 6 15 cML_w22GeometryArithmetic7045_59 rIL_w22GeometryArithmetic7045_59 234 26 1 889758 25964660 = (889758, 25964660) := by decide +kernel
private theorem w22GeometryArithmetic7045_59_6 : pluckerChunk 99 29 29 12 128 6 15 cML_w22GeometryArithmetic7045_59 rIL_w22GeometryArithmetic7045_59 234 1 0 889758 25964660 = (889758, 25964660) := by decide +kernel
theorem w22GeometryArithmetic7045_59 : pluckerUGFast 99 29 29 12 128 6 = (889758, 25964660) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_59 root_w22GeometryArithmetic7045_59 cm_w22GeometryArithmetic7045_59 rl_w22GeometryArithmetic7045_59
  rw [show 29 + 128 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_59_0]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_59_1]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_59_2]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_59_3]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_59_4]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_59_5]
  exact w22GeometryArithmetic7045_59_6

end Koala7000.MiddleBanks

end BundlePiece9

section BundlePiece10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w22GeometryArithmetic7045_60 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w22GeometryArithmetic7045_60 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233]
private theorem cMF_w22GeometryArithmetic7045_60 : cFastB 29 29 12 128 29 29 = 234 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_60 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_60 : buildCMid 29 29 12 128 (nmin (99 + 1) 29) 0 = cML_w22GeometryArithmetic7045_60 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_60 : buildRInf 13 234 200 1 = rIL_w22GeometryArithmetic7045_60 := by decide +kernel
private theorem w22GeometryArithmetic7045_60_0 : pluckerChunk 99 29 29 12 128 13 15 cML_w22GeometryArithmetic7045_60 rIL_w22GeometryArithmetic7045_60 234 26 131 0 0 = (129451, 2051958) := by decide +kernel
private theorem w22GeometryArithmetic7045_60_1 : pluckerChunk 99 29 29 12 128 13 15 cML_w22GeometryArithmetic7045_60 rIL_w22GeometryArithmetic7045_60 234 26 105 129451 2051958 = (481412, 11306458) := by decide +kernel
private theorem w22GeometryArithmetic7045_60_2 : pluckerChunk 99 29 29 12 128 13 15 cML_w22GeometryArithmetic7045_60 rIL_w22GeometryArithmetic7045_60 234 26 79 481412 11306458 = (681066, 21552135) := by decide +kernel
private theorem w22GeometryArithmetic7045_60_3 : pluckerChunk 99 29 29 12 128 13 15 cML_w22GeometryArithmetic7045_60 rIL_w22GeometryArithmetic7045_60 234 26 53 681066 21552135 = (729082, 25100642) := by decide +kernel
private theorem w22GeometryArithmetic7045_60_4 : pluckerChunk 99 29 29 12 128 13 15 cML_w22GeometryArithmetic7045_60 rIL_w22GeometryArithmetic7045_60 234 26 27 729082 25100642 = (729082, 25100642) := by decide +kernel
private theorem w22GeometryArithmetic7045_60_5 : pluckerChunk 99 29 29 12 128 13 15 cML_w22GeometryArithmetic7045_60 rIL_w22GeometryArithmetic7045_60 234 26 1 729082 25100642 = (729082, 25100642) := by decide +kernel
private theorem w22GeometryArithmetic7045_60_6 : pluckerChunk 99 29 29 12 128 13 15 cML_w22GeometryArithmetic7045_60 rIL_w22GeometryArithmetic7045_60 234 1 0 729082 25100642 = (729082, 25100642) := by decide +kernel
theorem w22GeometryArithmetic7045_60 : pluckerUGFast 99 29 29 12 128 13 = (729082, 25100642) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_60 root_w22GeometryArithmetic7045_60 cm_w22GeometryArithmetic7045_60 rl_w22GeometryArithmetic7045_60
  rw [show 29 + 128 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_60_0]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_60_1]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_60_2]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_60_3]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_60_4]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_60_5]
  exact w22GeometryArithmetic7045_60_6

private theorem w22GeometryArithmetic7045_61_0 : triRankChunk 77 31 31 13 70 36 0 = 259087 := by decide +kernel
private theorem w22GeometryArithmetic7045_61_1 : triRankChunk 77 31 31 13 36 0 259087 = 547431 := by decide +kernel
theorem w22GeometryArithmetic7045_61 : triRankFastB 77 105 31 31 13 = 547431 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 70 + 36 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_61_0]
  exact w22GeometryArithmetic7045_61_1

private def cML_w22GeometryArithmetic7045_62 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w22GeometryArithmetic7045_62 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258]
private theorem cMF_w22GeometryArithmetic7045_62 : cFastB 31 31 13 136 31 31 = 266 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_62 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_62 : buildCMid 31 31 13 136 (nmin (105 + 1) 31) 0 = cML_w22GeometryArithmetic7045_62 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_62 : buildRInf 7 266 200 1 = rIL_w22GeometryArithmetic7045_62 := by decide +kernel
private theorem w22GeometryArithmetic7045_62_0 : pluckerChunk 105 31 31 13 136 7 16 cML_w22GeometryArithmetic7045_62 rIL_w22GeometryArithmetic7045_62 266 26 141 0 0 = (150199, 1478868) := by decide +kernel
private theorem w22GeometryArithmetic7045_62_1 : pluckerChunk 105 31 31 13 136 7 16 cML_w22GeometryArithmetic7045_62 rIL_w22GeometryArithmetic7045_62 266 26 115 150199 1478868 = (632645, 10328370) := by decide +kernel
private theorem w22GeometryArithmetic7045_62_2 : pluckerChunk 105 31 31 13 136 7 16 cML_w22GeometryArithmetic7045_62 rIL_w22GeometryArithmetic7045_62 266 26 89 632645 10328370 = (956969, 24134149) := by decide +kernel
private theorem w22GeometryArithmetic7045_62_3 : pluckerChunk 105 31 31 13 136 7 16 cML_w22GeometryArithmetic7045_62 rIL_w22GeometryArithmetic7045_62 266 26 63 956969 24134149 = (1101558, 33862473) := by decide +kernel
private theorem w22GeometryArithmetic7045_62_4 : pluckerChunk 105 31 31 13 136 7 16 cML_w22GeometryArithmetic7045_62 rIL_w22GeometryArithmetic7045_62 266 26 37 1101558 33862473 = (1113850, 34946685) := by decide +kernel
private theorem w22GeometryArithmetic7045_62_5 : pluckerChunk 105 31 31 13 136 7 16 cML_w22GeometryArithmetic7045_62 rIL_w22GeometryArithmetic7045_62 266 26 11 1113850 34946685 = (1113850, 34946685) := by decide +kernel
private theorem w22GeometryArithmetic7045_62_6 : pluckerChunk 105 31 31 13 136 7 16 cML_w22GeometryArithmetic7045_62 rIL_w22GeometryArithmetic7045_62 266 11 0 1113850 34946685 = (1113850, 34946685) := by decide +kernel
theorem w22GeometryArithmetic7045_62 : pluckerUGFast 105 31 31 13 136 7 = (1113850, 34946685) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_62 root_w22GeometryArithmetic7045_62 cm_w22GeometryArithmetic7045_62 rl_w22GeometryArithmetic7045_62
  rw [show 31 + 136 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_62_0]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_62_1]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_62_2]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_62_3]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_62_4]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_62_5]
  exact w22GeometryArithmetic7045_62_6

private def cML_w22GeometryArithmetic7045_63 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w22GeometryArithmetic7045_63 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242]
private theorem cMF_w22GeometryArithmetic7045_63 : cFastB 31 31 13 136 31 31 = 266 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_63 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_63 : buildCMid 31 31 13 136 (nmin (105 + 1) 31) 0 = cML_w22GeometryArithmetic7045_63 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_63 : buildRInf 16 266 200 1 = rIL_w22GeometryArithmetic7045_63 := by decide +kernel
private theorem w22GeometryArithmetic7045_63_0 : pluckerChunk 105 31 31 13 136 16 16 cML_w22GeometryArithmetic7045_63 rIL_w22GeometryArithmetic7045_63 266 26 141 0 0 = (134638, 2537898) := by decide +kernel
private theorem w22GeometryArithmetic7045_63_1 : pluckerChunk 105 31 31 13 136 16 16 cML_w22GeometryArithmetic7045_63 rIL_w22GeometryArithmetic7045_63 266 26 115 134638 2537898 = (550785, 14235057) := by decide +kernel
private theorem w22GeometryArithmetic7045_63_2 : pluckerChunk 105 31 31 13 136 16 16 cML_w22GeometryArithmetic7045_63 rIL_w22GeometryArithmetic7045_63 266 26 89 550785 14235057 = (803557, 27573746) := by decide +kernel
private theorem w22GeometryArithmetic7045_63_3 : pluckerChunk 105 31 31 13 136 16 16 cML_w22GeometryArithmetic7045_63 rIL_w22GeometryArithmetic7045_63 266 26 63 803557 27573746 = (879677, 33380549) := by decide +kernel
private theorem w22GeometryArithmetic7045_63_4 : pluckerChunk 105 31 31 13 136 16 16 cML_w22GeometryArithmetic7045_63 rIL_w22GeometryArithmetic7045_63 266 26 37 879677 33380549 = (879921, 33404829) := by decide +kernel
private theorem w22GeometryArithmetic7045_63_5 : pluckerChunk 105 31 31 13 136 16 16 cML_w22GeometryArithmetic7045_63 rIL_w22GeometryArithmetic7045_63 266 26 11 879921 33404829 = (879921, 33404829) := by decide +kernel
private theorem w22GeometryArithmetic7045_63_6 : pluckerChunk 105 31 31 13 136 16 16 cML_w22GeometryArithmetic7045_63 rIL_w22GeometryArithmetic7045_63 266 11 0 879921 33404829 = (879921, 33404829) := by decide +kernel
theorem w22GeometryArithmetic7045_63 : pluckerUGFast 105 31 31 13 136 16 = (879921, 33404829) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_63 root_w22GeometryArithmetic7045_63 cm_w22GeometryArithmetic7045_63 rl_w22GeometryArithmetic7045_63
  rw [show 31 + 136 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_63_0]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_63_1]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_63_2]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_63_3]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_63_4]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_63_5]
  exact w22GeometryArithmetic7045_63_6

private theorem w22GeometryArithmetic7045_64_0 : triRankChunk 65 26 26 11 70 20 0 = 211865 := by decide +kernel
private theorem w22GeometryArithmetic7045_64_1 : triRankChunk 65 26 26 11 20 0 211865 = 283355 := by decide +kernel
theorem w22GeometryArithmetic7045_64 : triRankFastB 65 89 26 26 11 = 283355 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_64_0]
  exact w22GeometryArithmetic7045_64_1

private def cML_w22GeometryArithmetic7045_65 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w22GeometryArithmetic7045_65 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180]
private theorem cMF_w22GeometryArithmetic7045_65 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_65 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_65 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_w22GeometryArithmetic7045_65 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_65 : buildRInf 5 192 200 1 = rIL_w22GeometryArithmetic7045_65 := by decide +kernel
private theorem w22GeometryArithmetic7045_65_0 : pluckerChunk 89 26 26 11 115 5 13 cML_w22GeometryArithmetic7045_65 rIL_w22GeometryArithmetic7045_65 192 26 115 0 0 = (125765, 988880) := by decide +kernel
private theorem w22GeometryArithmetic7045_65_1 : pluckerChunk 89 26 26 11 115 5 13 cML_w22GeometryArithmetic7045_65 rIL_w22GeometryArithmetic7045_65 192 26 89 125765 988880 = (410113, 6455223) := by decide +kernel
private theorem w22GeometryArithmetic7045_65_2 : pluckerChunk 89 26 26 11 115 5 13 cML_w22GeometryArithmetic7045_65 rIL_w22GeometryArithmetic7045_65 192 26 63 410113 6455223 = (565905, 13328895) := by decide +kernel
private theorem w22GeometryArithmetic7045_65_3 : pluckerChunk 89 26 26 11 115 5 13 cML_w22GeometryArithmetic7045_65 rIL_w22GeometryArithmetic7045_65 192 26 37 565905 13328895 = (600085, 15588519) := by decide +kernel
private theorem w22GeometryArithmetic7045_65_4 : pluckerChunk 89 26 26 11 115 5 13 cML_w22GeometryArithmetic7045_65 rIL_w22GeometryArithmetic7045_65 192 26 11 600085 15588519 = (600085, 15588519) := by decide +kernel
private theorem w22GeometryArithmetic7045_65_5 : pluckerChunk 89 26 26 11 115 5 13 cML_w22GeometryArithmetic7045_65 rIL_w22GeometryArithmetic7045_65 192 11 0 600085 15588519 = (600085, 15588519) := by decide +kernel
theorem w22GeometryArithmetic7045_65 : pluckerUGFast 89 26 26 11 115 5 = (600085, 15588519) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_65 root_w22GeometryArithmetic7045_65 cm_w22GeometryArithmetic7045_65 rl_w22GeometryArithmetic7045_65
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_65_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_65_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_65_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_65_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_65_4]
  exact w22GeometryArithmetic7045_65_5

end Koala7000.MiddleBanks

end BundlePiece10

section BundlePiece11

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w22GeometryArithmetic7045_66 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w22GeometryArithmetic7045_66 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182]
private theorem cMF_w22GeometryArithmetic7045_66 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_66 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_66 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_w22GeometryArithmetic7045_66 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_66 : buildRInf 11 192 200 1 = rIL_w22GeometryArithmetic7045_66 := by decide +kernel
private theorem w22GeometryArithmetic7045_66_0 : pluckerChunk 89 26 26 11 115 11 13 cML_w22GeometryArithmetic7045_66 rIL_w22GeometryArithmetic7045_66 192 26 115 0 0 = (115409, 1600304) := by decide +kernel
private theorem w22GeometryArithmetic7045_66_1 : pluckerChunk 89 26 26 11 115 11 13 cML_w22GeometryArithmetic7045_66 rIL_w22GeometryArithmetic7045_66 192 26 89 115409 1600304 = (363755, 8131769) := by decide +kernel
private theorem w22GeometryArithmetic7045_66_2 : pluckerChunk 89 26 26 11 115 11 13 cML_w22GeometryArithmetic7045_66 rIL_w22GeometryArithmetic7045_66 192 26 63 363755 8131769 = (482315, 14208670) := by decide +kernel
private theorem w22GeometryArithmetic7045_66_3 : pluckerChunk 89 26 26 11 115 11 13 cML_w22GeometryArithmetic7045_66 rIL_w22GeometryArithmetic7045_66 192 26 37 482315 14208670 = (494844, 15110737) := by decide +kernel
private theorem w22GeometryArithmetic7045_66_4 : pluckerChunk 89 26 26 11 115 11 13 cML_w22GeometryArithmetic7045_66 rIL_w22GeometryArithmetic7045_66 192 26 11 494844 15110737 = (494844, 15110737) := by decide +kernel
private theorem w22GeometryArithmetic7045_66_5 : pluckerChunk 89 26 26 11 115 11 13 cML_w22GeometryArithmetic7045_66 rIL_w22GeometryArithmetic7045_66 192 11 0 494844 15110737 = (494844, 15110737) := by decide +kernel
theorem w22GeometryArithmetic7045_66 : pluckerUGFast 89 26 26 11 115 11 = (494844, 15110737) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_66 root_w22GeometryArithmetic7045_66 cm_w22GeometryArithmetic7045_66 rl_w22GeometryArithmetic7045_66
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_66_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_66_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_66_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_66_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_66_4]
  exact w22GeometryArithmetic7045_66_5

private theorem w22GeometryArithmetic7045_67_0 : triRankChunk 73 29 29 12 70 31 0 = 234636 := by decide +kernel
private theorem w22GeometryArithmetic7045_67_1 : triRankChunk 73 29 29 12 31 0 234636 = 435369 := by decide +kernel
theorem w22GeometryArithmetic7045_67 : triRankFastB 73 100 29 29 12 = 435369 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_67_0]
  exact w22GeometryArithmetic7045_67_1

private def cML_w22GeometryArithmetic7045_68 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w22GeometryArithmetic7045_68 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226]
private theorem cMF_w22GeometryArithmetic7045_68 : cFastB 29 29 12 129 29 29 = 234 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_68 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_68 : buildCMid 29 29 12 129 (nmin (100 + 1) 29) 0 = cML_w22GeometryArithmetic7045_68 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_68 : buildRInf 6 234 200 1 = rIL_w22GeometryArithmetic7045_68 := by decide +kernel
private theorem w22GeometryArithmetic7045_68_0 : pluckerChunk 100 29 29 12 129 6 15 cML_w22GeometryArithmetic7045_68 rIL_w22GeometryArithmetic7045_68 234 26 132 0 0 = (143283, 1267713) := by decide +kernel
private theorem w22GeometryArithmetic7045_68_1 : pluckerChunk 100 29 29 12 129 6 15 cML_w22GeometryArithmetic7045_68 rIL_w22GeometryArithmetic7045_68 234 26 106 143283 1267713 = (549568, 8737274) := by decide +kernel
private theorem w22GeometryArithmetic7045_68_2 : pluckerChunk 100 29 29 12 129 6 15 cML_w22GeometryArithmetic7045_68 rIL_w22GeometryArithmetic7045_68 234 26 80 549568 8737274 = (806734, 19805903) := by decide +kernel
private theorem w22GeometryArithmetic7045_68_3 : pluckerChunk 100 29 29 12 129 6 15 cML_w22GeometryArithmetic7045_68 rIL_w22GeometryArithmetic7045_68 234 26 54 806734 19805903 = (906336, 26500906) := by decide +kernel
private theorem w22GeometryArithmetic7045_68_4 : pluckerChunk 100 29 29 12 129 6 15 cML_w22GeometryArithmetic7045_68 rIL_w22GeometryArithmetic7045_68 234 26 28 906336 26500906 = (910309, 26849723) := by decide +kernel
private theorem w22GeometryArithmetic7045_68_5 : pluckerChunk 100 29 29 12 129 6 15 cML_w22GeometryArithmetic7045_68 rIL_w22GeometryArithmetic7045_68 234 26 2 910309 26849723 = (910309, 26849723) := by decide +kernel
private theorem w22GeometryArithmetic7045_68_6 : pluckerChunk 100 29 29 12 129 6 15 cML_w22GeometryArithmetic7045_68 rIL_w22GeometryArithmetic7045_68 234 2 0 910309 26849723 = (910309, 26849723) := by decide +kernel
theorem w22GeometryArithmetic7045_68 : pluckerUGFast 100 29 29 12 129 6 = (910309, 26849723) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_68 root_w22GeometryArithmetic7045_68 cm_w22GeometryArithmetic7045_68 rl_w22GeometryArithmetic7045_68
  rw [show 29 + 129 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_68_0]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_68_1]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_68_2]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_68_3]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_68_4]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_68_5]
  exact w22GeometryArithmetic7045_68_6

private def cML_w22GeometryArithmetic7045_69 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w22GeometryArithmetic7045_69 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216]
private theorem cMF_w22GeometryArithmetic7045_69 : cFastB 29 29 12 129 29 29 = 234 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_69 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_69 : buildCMid 29 29 12 129 (nmin (100 + 1) 29) 0 = cML_w22GeometryArithmetic7045_69 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_69 : buildRInf 15 234 200 1 = rIL_w22GeometryArithmetic7045_69 := by decide +kernel
private theorem w22GeometryArithmetic7045_69_0 : pluckerChunk 100 29 29 12 129 15 15 cML_w22GeometryArithmetic7045_69 rIL_w22GeometryArithmetic7045_69 234 26 132 0 0 = (127722, 2280060) := by decide +kernel
private theorem w22GeometryArithmetic7045_69_1 : pluckerChunk 100 29 29 12 129 15 15 cML_w22GeometryArithmetic7045_69 rIL_w22GeometryArithmetic7045_69 234 26 106 127722 2280060 = (473455, 12070911) := by decide +kernel
private theorem w22GeometryArithmetic7045_69_2 : pluckerChunk 100 29 29 12 129 15 15 cML_w22GeometryArithmetic7045_69 rIL_w22GeometryArithmetic7045_69 234 26 80 473455 12070911 = (666765, 22378416) := by decide +kernel
private theorem w22GeometryArithmetic7045_69_3 : pluckerChunk 100 29 29 12 129 15 15 cML_w22GeometryArithmetic7045_69 rIL_w22GeometryArithmetic7045_69 234 26 54 666765 22378416 = (710025, 25652348) := by decide +kernel
private theorem w22GeometryArithmetic7045_69_4 : pluckerChunk 100 29 29 12 129 15 15 cML_w22GeometryArithmetic7045_69 rIL_w22GeometryArithmetic7045_69 234 26 28 710025 25652348 = (710025, 25652348) := by decide +kernel
private theorem w22GeometryArithmetic7045_69_5 : pluckerChunk 100 29 29 12 129 15 15 cML_w22GeometryArithmetic7045_69 rIL_w22GeometryArithmetic7045_69 234 26 2 710025 25652348 = (710025, 25652348) := by decide +kernel
private theorem w22GeometryArithmetic7045_69_6 : pluckerChunk 100 29 29 12 129 15 15 cML_w22GeometryArithmetic7045_69 rIL_w22GeometryArithmetic7045_69 234 2 0 710025 25652348 = (710025, 25652348) := by decide +kernel
theorem w22GeometryArithmetic7045_69 : pluckerUGFast 100 29 29 12 129 15 = (710025, 25652348) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_69 root_w22GeometryArithmetic7045_69 cm_w22GeometryArithmetic7045_69 rl_w22GeometryArithmetic7045_69
  rw [show 29 + 129 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_69_0]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_69_1]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_69_2]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_69_3]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_69_4]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_69_5]
  exact w22GeometryArithmetic7045_69_6

private def cML_w22GeometryArithmetic7045_70 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w22GeometryArithmetic7045_70 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186]
private theorem cMF_w22GeometryArithmetic7045_70 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_70 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_70 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_w22GeometryArithmetic7045_70 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_70 : buildRInf 12 192 200 1 = rIL_w22GeometryArithmetic7045_70 := by decide +kernel
private theorem w22GeometryArithmetic7045_70_0 : pluckerChunk 89 26 26 11 115 12 13 cML_w22GeometryArithmetic7045_70 rIL_w22GeometryArithmetic7045_70 192 26 115 0 0 = (113683, 1690126) := by decide +kernel
private theorem w22GeometryArithmetic7045_70_1 : pluckerChunk 89 26 26 11 115 12 13 cML_w22GeometryArithmetic7045_70 rIL_w22GeometryArithmetic7045_70 192 26 89 113683 1690126 = (356797, 8334432) := by decide +kernel
private theorem w22GeometryArithmetic7045_70_2 : pluckerChunk 89 26 26 11 115 12 13 cML_w22GeometryArithmetic7045_70 rIL_w22GeometryArithmetic7045_70 192 26 63 356797 8334432 = (470105, 14252052) := by decide +kernel
private theorem w22GeometryArithmetic7045_70_3 : pluckerChunk 89 26 26 11 115 12 13 cML_w22GeometryArithmetic7045_70 rIL_w22GeometryArithmetic7045_70 192 26 37 470105 14252052 = (480526, 15011439) := by decide +kernel
private theorem w22GeometryArithmetic7045_70_4 : pluckerChunk 89 26 26 11 115 12 13 cML_w22GeometryArithmetic7045_70 rIL_w22GeometryArithmetic7045_70 192 26 11 480526 15011439 = (480526, 15011439) := by decide +kernel
private theorem w22GeometryArithmetic7045_70_5 : pluckerChunk 89 26 26 11 115 12 13 cML_w22GeometryArithmetic7045_70 rIL_w22GeometryArithmetic7045_70 192 11 0 480526 15011439 = (480526, 15011439) := by decide +kernel
theorem w22GeometryArithmetic7045_70 : pluckerUGFast 89 26 26 11 115 12 = (480526, 15011439) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_70 root_w22GeometryArithmetic7045_70 cm_w22GeometryArithmetic7045_70 rl_w22GeometryArithmetic7045_70
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_70_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_70_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_70_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_70_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_70_4]
  exact w22GeometryArithmetic7045_70_5

private theorem w22GeometryArithmetic7045_71_0 : triRankChunk 61 24 24 10 70 14 0 = 187824 := by decide +kernel
private theorem w22GeometryArithmetic7045_71_1 : triRankChunk 61 24 24 10 14 0 187824 = 216039 := by decide +kernel
theorem w22GeometryArithmetic7045_71 : triRankFastB 61 83 24 24 10 = 216039 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_71_0]
  exact w22GeometryArithmetic7045_71_1

end Koala7000.MiddleBanks

end BundlePiece11

section BundlePiece12

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w22GeometryArithmetic7045_72 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w22GeometryArithmetic7045_72 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151]
private theorem cMF_w22GeometryArithmetic7045_72 : cFastB 24 24 10 107 24 24 = 165 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_72 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_72 : buildCMid 24 24 10 107 (nmin (83 + 1) 24) 0 = cML_w22GeometryArithmetic7045_72 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_72 : buildRInf 5 165 200 1 = rIL_w22GeometryArithmetic7045_72 := by decide +kernel
private theorem w22GeometryArithmetic7045_72_0 : pluckerChunk 83 24 24 10 107 5 12 cML_w22GeometryArithmetic7045_72 rIL_w22GeometryArithmetic7045_72 165 26 105 0 0 = (114007, 905667) := by decide +kernel
private theorem w22GeometryArithmetic7045_72_1 : pluckerChunk 83 24 24 10 107 5 12 cML_w22GeometryArithmetic7045_72 rIL_w22GeometryArithmetic7045_72 165 26 79 114007 905667 = (328572, 5409248) := by decide +kernel
private theorem w22GeometryArithmetic7045_72_2 : pluckerChunk 83 24 24 10 107 5 12 cML_w22GeometryArithmetic7045_72 rIL_w22GeometryArithmetic7045_72 165 26 53 328572 5409248 = (431987, 10138713) := by decide +kernel
private theorem w22GeometryArithmetic7045_72_3 : pluckerChunk 83 24 24 10 107 5 12 cML_w22GeometryArithmetic7045_72 rIL_w22GeometryArithmetic7045_72 165 26 27 431987 10138713 = (443802, 10921404) := by decide +kernel
private theorem w22GeometryArithmetic7045_72_4 : pluckerChunk 83 24 24 10 107 5 12 cML_w22GeometryArithmetic7045_72 rIL_w22GeometryArithmetic7045_72 165 26 1 443802 10921404 = (443802, 10921404) := by decide +kernel
private theorem w22GeometryArithmetic7045_72_5 : pluckerChunk 83 24 24 10 107 5 12 cML_w22GeometryArithmetic7045_72 rIL_w22GeometryArithmetic7045_72 165 1 0 443802 10921404 = (443802, 10921404) := by decide +kernel
theorem w22GeometryArithmetic7045_72 : pluckerUGFast 83 24 24 10 107 5 = (443802, 10921404) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_72 root_w22GeometryArithmetic7045_72 cm_w22GeometryArithmetic7045_72 rl_w22GeometryArithmetic7045_72
  rw [show 24 + 107 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_72_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_72_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_72_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_72_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_72_4]
  exact w22GeometryArithmetic7045_72_5

private def cML_w22GeometryArithmetic7045_73 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w22GeometryArithmetic7045_73 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159]
private theorem cMF_w22GeometryArithmetic7045_73 : cFastB 24 24 10 107 24 24 = 165 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_73 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_73 : buildCMid 24 24 10 107 (nmin (83 + 1) 24) 0 = cML_w22GeometryArithmetic7045_73 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_73 : buildRInf 10 165 200 1 = rIL_w22GeometryArithmetic7045_73 := by decide +kernel
private theorem w22GeometryArithmetic7045_73_0 : pluckerChunk 83 24 24 10 107 10 12 cML_w22GeometryArithmetic7045_73 rIL_w22GeometryArithmetic7045_73 165 26 105 0 0 = (105445, 1367330) := by decide +kernel
private theorem w22GeometryArithmetic7045_73_1 : pluckerChunk 83 24 24 10 107 10 12 cML_w22GeometryArithmetic7045_73 rIL_w22GeometryArithmetic7045_73 165 26 79 105445 1367330 = (294087, 6445968) := by decide +kernel
private theorem w22GeometryArithmetic7045_73_2 : pluckerChunk 83 24 24 10 107 10 12 cML_w22GeometryArithmetic7045_73 rIL_w22GeometryArithmetic7045_73 165 26 53 294087 6445968 = (371229, 10405438) := by decide +kernel
private theorem w22GeometryArithmetic7045_73_3 : pluckerChunk 83 24 24 10 107 10 12 cML_w22GeometryArithmetic7045_73 rIL_w22GeometryArithmetic7045_73 165 26 27 371229 10405438 = (374294, 10625007) := by decide +kernel
private theorem w22GeometryArithmetic7045_73_4 : pluckerChunk 83 24 24 10 107 10 12 cML_w22GeometryArithmetic7045_73 rIL_w22GeometryArithmetic7045_73 165 26 1 374294 10625007 = (374294, 10625007) := by decide +kernel
private theorem w22GeometryArithmetic7045_73_5 : pluckerChunk 83 24 24 10 107 10 12 cML_w22GeometryArithmetic7045_73 rIL_w22GeometryArithmetic7045_73 165 1 0 374294 10625007 = (374294, 10625007) := by decide +kernel
theorem w22GeometryArithmetic7045_73 : pluckerUGFast 83 24 24 10 107 10 = (374294, 10625007) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_73 root_w22GeometryArithmetic7045_73 cm_w22GeometryArithmetic7045_73 rl_w22GeometryArithmetic7045_73
  rw [show 24 + 107 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_73_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_73_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_73_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_73_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_73_4]
  exact w22GeometryArithmetic7045_73_5

private theorem w22GeometryArithmetic7045_74_0 : triRankChunk 69 28 28 13 70 25 0 = 242216 := by decide +kernel
private theorem w22GeometryArithmetic7045_74_1 : triRankChunk 69 28 28 13 25 0 242216 = 370051 := by decide +kernel
theorem w22GeometryArithmetic7045_74 : triRankFastB 69 94 28 28 13 = 370051 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_74_0]
  exact w22GeometryArithmetic7045_74_1

private def cML_w22GeometryArithmetic7045_75 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 146, 158, 169, 179, 188, 196, 203, 209, 214, 218, 221, 223]
private def rIL_w22GeometryArithmetic7045_75 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211]
private theorem cMF_w22GeometryArithmetic7045_75 : cFastB 28 28 13 122 28 28 = 224 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_75 : Nat.sqrt 224 = 14 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_75 : buildCMid 28 28 13 122 (nmin (94 + 1) 28) 0 = cML_w22GeometryArithmetic7045_75 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_75 : buildRInf 5 224 200 1 = rIL_w22GeometryArithmetic7045_75 := by decide +kernel
private theorem w22GeometryArithmetic7045_75_0 : pluckerChunk 94 28 28 13 122 5 14 cML_w22GeometryArithmetic7045_75 rIL_w22GeometryArithmetic7045_75 224 26 124 0 0 = (134638, 1056880) := by decide +kernel
private theorem w22GeometryArithmetic7045_75_1 : pluckerChunk 94 28 28 13 122 5 14 cML_w22GeometryArithmetic7045_75 rIL_w22GeometryArithmetic7045_75 224 26 98 134638 1056880 = (497966, 7437644) := by decide +kernel
private theorem w22GeometryArithmetic7045_75_2 : pluckerChunk 94 28 28 13 122 5 14 cML_w22GeometryArithmetic7045_75 rIL_w22GeometryArithmetic7045_75 224 26 72 497966 7437644 = (716002, 16628930) := by decide +kernel
private theorem w22GeometryArithmetic7045_75_3 : pluckerChunk 94 28 28 13 122 5 14 cML_w22GeometryArithmetic7045_75 rIL_w22GeometryArithmetic7045_75 224 26 46 716002 16628930 = (785448, 21179315) := by decide +kernel
private theorem w22GeometryArithmetic7045_75_4 : pluckerChunk 94 28 28 13 122 5 14 cML_w22GeometryArithmetic7045_75 rIL_w22GeometryArithmetic7045_75 224 26 20 785448 21179315 = (786257, 21249155) := by decide +kernel
private theorem w22GeometryArithmetic7045_75_5 : pluckerChunk 94 28 28 13 122 5 14 cML_w22GeometryArithmetic7045_75 rIL_w22GeometryArithmetic7045_75 224 20 0 786257 21249155 = (786257, 21249155) := by decide +kernel
theorem w22GeometryArithmetic7045_75 : pluckerUGFast 94 28 28 13 122 5 = (786257, 21249155) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_75 root_w22GeometryArithmetic7045_75 cm_w22GeometryArithmetic7045_75 rl_w22GeometryArithmetic7045_75
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_75_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_75_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_75_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_75_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_75_4]
  exact w22GeometryArithmetic7045_75_5

private def cML_w22GeometryArithmetic7045_76 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 146, 158, 169, 179, 188, 196, 203, 209, 214, 218, 221, 223]
private def rIL_w22GeometryArithmetic7045_76 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216]
private theorem cMF_w22GeometryArithmetic7045_76 : cFastB 28 28 13 122 28 28 = 224 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_76 : Nat.sqrt 224 = 14 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_76 : buildCMid 28 28 13 122 (nmin (94 + 1) 28) 0 = cML_w22GeometryArithmetic7045_76 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_76 : buildRInf 15 224 200 1 = rIL_w22GeometryArithmetic7045_76 := by decide +kernel
private theorem w22GeometryArithmetic7045_76_0 : pluckerChunk 94 28 28 13 122 15 14 cML_w22GeometryArithmetic7045_76 rIL_w22GeometryArithmetic7045_76 224 26 124 0 0 = (117348, 2095260) := by decide +kernel
private theorem w22GeometryArithmetic7045_76_1 : pluckerChunk 94 28 28 13 122 15 14 cML_w22GeometryArithmetic7045_76 rIL_w22GeometryArithmetic7045_76 224 26 98 117348 2095260 = (414571, 10651691) := by decide +kernel
private theorem w22GeometryArithmetic7045_76_2 : pluckerChunk 94 28 28 13 122 15 14 cML_w22GeometryArithmetic7045_76 rIL_w22GeometryArithmetic7045_76 224 26 72 414571 10651691 = (563187, 18629843) := by decide +kernel
private theorem w22GeometryArithmetic7045_76_3 : pluckerChunk 94 28 28 13 122 15 14 cML_w22GeometryArithmetic7045_76 rIL_w22GeometryArithmetic7045_76 224 26 46 563187 18629843 = (582591, 20081562) := by decide +kernel
private theorem w22GeometryArithmetic7045_76_4 : pluckerChunk 94 28 28 13 122 15 14 cML_w22GeometryArithmetic7045_76 rIL_w22GeometryArithmetic7045_76 224 26 20 582591 20081562 = (582591, 20081562) := by decide +kernel
private theorem w22GeometryArithmetic7045_76_5 : pluckerChunk 94 28 28 13 122 15 14 cML_w22GeometryArithmetic7045_76 rIL_w22GeometryArithmetic7045_76 224 20 0 582591 20081562 = (582591, 20081562) := by decide +kernel
theorem w22GeometryArithmetic7045_76 : pluckerUGFast 94 28 28 13 122 15 = (582591, 20081562) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_76 root_w22GeometryArithmetic7045_76 cm_w22GeometryArithmetic7045_76 rl_w22GeometryArithmetic7045_76
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_76_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_76_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_76_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_76_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_76_4]
  exact w22GeometryArithmetic7045_76_5

private def cML_w22GeometryArithmetic7045_77 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w22GeometryArithmetic7045_77 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189]
private theorem cMF_w22GeometryArithmetic7045_77 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_77 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_77 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_w22GeometryArithmetic7045_77 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_77 : buildRInf 13 192 200 1 = rIL_w22GeometryArithmetic7045_77 := by decide +kernel
private theorem w22GeometryArithmetic7045_77_0 : pluckerChunk 89 26 26 11 115 13 13 cML_w22GeometryArithmetic7045_77 rIL_w22GeometryArithmetic7045_77 192 26 115 0 0 = (111957, 1776496) := by decide +kernel
private theorem w22GeometryArithmetic7045_77_1 : pluckerChunk 89 26 26 11 115 13 13 cML_w22GeometryArithmetic7045_77 rIL_w22GeometryArithmetic7045_77 192 26 89 111957 1776496 = (349933, 8520819) := by decide +kernel
private theorem w22GeometryArithmetic7045_77_2 : pluckerChunk 89 26 26 11 115 13 13 cML_w22GeometryArithmetic7045_77 rIL_w22GeometryArithmetic7045_77 192 26 63 349933 8520819 = (458094, 14271260) := by decide +kernel
private theorem w22GeometryArithmetic7045_77_3 : pluckerChunk 89 26 26 11 115 13 13 cML_w22GeometryArithmetic7045_77 rIL_w22GeometryArithmetic7045_77 192 26 37 458094 14271260 = (466668, 14903505) := by decide +kernel
private theorem w22GeometryArithmetic7045_77_4 : pluckerChunk 89 26 26 11 115 13 13 cML_w22GeometryArithmetic7045_77 rIL_w22GeometryArithmetic7045_77 192 26 11 466668 14903505 = (466668, 14903505) := by decide +kernel
private theorem w22GeometryArithmetic7045_77_5 : pluckerChunk 89 26 26 11 115 13 13 cML_w22GeometryArithmetic7045_77 rIL_w22GeometryArithmetic7045_77 192 11 0 466668 14903505 = (466668, 14903505) := by decide +kernel
theorem w22GeometryArithmetic7045_77 : pluckerUGFast 89 26 26 11 115 13 = (466668, 14903505) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_77 root_w22GeometryArithmetic7045_77 cm_w22GeometryArithmetic7045_77 rl_w22GeometryArithmetic7045_77
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_77_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_77_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_77_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_77_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_77_4]
  exact w22GeometryArithmetic7045_77_5

end Koala7000.MiddleBanks

end BundlePiece12

section BundlePiece13

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w22GeometryArithmetic7045_78_0 : triRankChunk 61 24 24 10 70 15 0 = 182655 := by decide +kernel
private theorem w22GeometryArithmetic7045_78_1 : triRankChunk 61 24 24 10 15 0 182655 = 216040 := by decide +kernel
theorem w22GeometryArithmetic7045_78 : triRankFastB 61 84 24 24 10 = 216040 := by
  apply triRankFastB_of_chunk
  rw [show 84 + 1 = 70 + 15 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_78_0]
  exact w22GeometryArithmetic7045_78_1

private def cML_w22GeometryArithmetic7045_79 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w22GeometryArithmetic7045_79 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151]
private theorem cMF_w22GeometryArithmetic7045_79 : cFastB 24 24 10 108 24 24 = 165 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_79 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_79 : buildCMid 24 24 10 108 (nmin (84 + 1) 24) 0 = cML_w22GeometryArithmetic7045_79 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_79 : buildRInf 5 165 200 1 = rIL_w22GeometryArithmetic7045_79 := by decide +kernel
private theorem w22GeometryArithmetic7045_79_0 : pluckerChunk 84 24 24 10 108 5 12 cML_w22GeometryArithmetic7045_79 rIL_w22GeometryArithmetic7045_79 165 26 106 0 0 = (115712, 919150) := by decide +kernel
private theorem w22GeometryArithmetic7045_79_1 : pluckerChunk 84 24 24 10 108 5 12 cML_w22GeometryArithmetic7045_79 rIL_w22GeometryArithmetic7045_79 165 26 80 115712 919150 = (334567, 5517046) := by decide +kernel
private theorem w22GeometryArithmetic7045_79_2 : pluckerChunk 84 24 24 10 108 5 12 cML_w22GeometryArithmetic7045_79 rIL_w22GeometryArithmetic7045_79 165 26 54 334567 5517046 = (442272, 10451976) := by decide +kernel
private theorem w22GeometryArithmetic7045_79_3 : pluckerChunk 84 24 24 10 108 5 12 cML_w22GeometryArithmetic7045_79 rIL_w22GeometryArithmetic7045_79 165 26 28 442272 10451976 = (456002, 11364737) := by decide +kernel
private theorem w22GeometryArithmetic7045_79_4 : pluckerChunk 84 24 24 10 108 5 12 cML_w22GeometryArithmetic7045_79 rIL_w22GeometryArithmetic7045_79 165 26 2 456002 11364737 = (456002, 11364737) := by decide +kernel
private theorem w22GeometryArithmetic7045_79_5 : pluckerChunk 84 24 24 10 108 5 12 cML_w22GeometryArithmetic7045_79 rIL_w22GeometryArithmetic7045_79 165 2 0 456002 11364737 = (456002, 11364737) := by decide +kernel
theorem w22GeometryArithmetic7045_79 : pluckerUGFast 84 24 24 10 108 5 = (456002, 11364737) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_79 root_w22GeometryArithmetic7045_79 cm_w22GeometryArithmetic7045_79 rl_w22GeometryArithmetic7045_79
  rw [show 24 + 108 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_79_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_79_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_79_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_79_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_79_4]
  exact w22GeometryArithmetic7045_79_5

private def cML_w22GeometryArithmetic7045_80 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w22GeometryArithmetic7045_80 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163]
private theorem cMF_w22GeometryArithmetic7045_80 : cFastB 24 24 10 108 24 24 = 165 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_80 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_80 : buildCMid 24 24 10 108 (nmin (84 + 1) 24) 0 = cML_w22GeometryArithmetic7045_80 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_80 : buildRInf 11 165 200 1 = rIL_w22GeometryArithmetic7045_80 := by decide +kernel
private theorem w22GeometryArithmetic7045_80_0 : pluckerChunk 84 24 24 10 108 11 12 cML_w22GeometryArithmetic7045_80 rIL_w22GeometryArithmetic7045_80 165 26 106 0 0 = (105441, 1472957) := by decide +kernel
private theorem w22GeometryArithmetic7045_80_1 : pluckerChunk 84 24 24 10 108 11 12 cML_w22GeometryArithmetic7045_80 rIL_w22GeometryArithmetic7045_80 165 26 80 105441 1472957 = (293827, 6745000) := by decide +kernel
private theorem w22GeometryArithmetic7045_80_2 : pluckerChunk 84 24 24 10 108 11 12 cML_w22GeometryArithmetic7045_80 rIL_w22GeometryArithmetic7045_80 165 26 54 293827 6745000 = (370709, 10773032) := by decide +kernel
private theorem w22GeometryArithmetic7045_80_3 : pluckerChunk 84 24 24 10 108 11 12 cML_w22GeometryArithmetic7045_80 rIL_w22GeometryArithmetic7045_80 165 26 28 370709 10773032 = (373684, 10989375) := by decide +kernel
private theorem w22GeometryArithmetic7045_80_4 : pluckerChunk 84 24 24 10 108 11 12 cML_w22GeometryArithmetic7045_80 rIL_w22GeometryArithmetic7045_80 165 26 2 373684 10989375 = (373684, 10989375) := by decide +kernel
private theorem w22GeometryArithmetic7045_80_5 : pluckerChunk 84 24 24 10 108 11 12 cML_w22GeometryArithmetic7045_80 rIL_w22GeometryArithmetic7045_80 165 2 0 373684 10989375 = (373684, 10989375) := by decide +kernel
theorem w22GeometryArithmetic7045_80 : pluckerUGFast 84 24 24 10 108 11 = (373684, 10989375) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_80 root_w22GeometryArithmetic7045_80 cm_w22GeometryArithmetic7045_80 rl_w22GeometryArithmetic7045_80
  rw [show 24 + 108 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_80_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_80_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_80_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_80_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_80_4]
  exact w22GeometryArithmetic7045_80_5

private def cML_w22GeometryArithmetic7045_81 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w22GeometryArithmetic7045_81 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152]
private theorem cMF_w22GeometryArithmetic7045_81 : cFastB 24 24 10 107 24 24 = 165 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_81 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_81 : buildCMid 24 24 10 107 (nmin (83 + 1) 24) 0 = cML_w22GeometryArithmetic7045_81 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_81 : buildRInf 4 165 200 1 = rIL_w22GeometryArithmetic7045_81 := by decide +kernel
private theorem w22GeometryArithmetic7045_81_0 : pluckerChunk 83 24 24 10 107 4 12 cML_w22GeometryArithmetic7045_81 rIL_w22GeometryArithmetic7045_81 165 26 105 0 0 = (115723, 802822) := by decide +kernel
private theorem w22GeometryArithmetic7045_81_1 : pluckerChunk 83 24 24 10 107 4 12 cML_w22GeometryArithmetic7045_81 rIL_w22GeometryArithmetic7045_81 165 26 79 115723 802822 = (336608, 5121620) := by decide +kernel
private theorem w22GeometryArithmetic7045_81_2 : pluckerChunk 83 24 24 10 107 4 12 cML_w22GeometryArithmetic7045_81 rIL_w22GeometryArithmetic7045_81 165 26 53 336608 5121620 = (446679, 9993123) := by decide +kernel
private theorem w22GeometryArithmetic7045_81_3 : pluckerChunk 83 24 24 10 107 4 12 cML_w22GeometryArithmetic7045_81 rIL_w22GeometryArithmetic7045_81 165 26 27 446679 9993123 = (461774, 10974124) := by decide +kernel
private theorem w22GeometryArithmetic7045_81_4 : pluckerChunk 83 24 24 10 107 4 12 cML_w22GeometryArithmetic7045_81 rIL_w22GeometryArithmetic7045_81 165 26 1 461774 10974124 = (461774, 10974124) := by decide +kernel
private theorem w22GeometryArithmetic7045_81_5 : pluckerChunk 83 24 24 10 107 4 12 cML_w22GeometryArithmetic7045_81 rIL_w22GeometryArithmetic7045_81 165 1 0 461774 10974124 = (461774, 10974124) := by decide +kernel
theorem w22GeometryArithmetic7045_81 : pluckerUGFast 83 24 24 10 107 4 = (461774, 10974124) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_81 root_w22GeometryArithmetic7045_81 cm_w22GeometryArithmetic7045_81 rl_w22GeometryArithmetic7045_81
  rw [show 24 + 107 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_81_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_81_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_81_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_81_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_81_4]
  exact w22GeometryArithmetic7045_81_5

private def cML_w22GeometryArithmetic7045_82 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w22GeometryArithmetic7045_82 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163]
private theorem cMF_w22GeometryArithmetic7045_82 : cFastB 24 24 10 107 24 24 = 165 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_82 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_82 : buildCMid 24 24 10 107 (nmin (83 + 1) 24) 0 = cML_w22GeometryArithmetic7045_82 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_82 : buildRInf 11 165 200 1 = rIL_w22GeometryArithmetic7045_82 := by decide +kernel
private theorem w22GeometryArithmetic7045_82_0 : pluckerChunk 83 24 24 10 107 11 12 cML_w22GeometryArithmetic7045_82 rIL_w22GeometryArithmetic7045_82 165 26 105 0 0 = (103736, 1449203) := by decide +kernel
private theorem w22GeometryArithmetic7045_82_1 : pluckerChunk 83 24 24 10 107 11 12 cML_w22GeometryArithmetic7045_82 rIL_w22GeometryArithmetic7045_82 165 26 79 103736 1449203 = (287832, 6596462) := by decide +kernel
private theorem w22GeometryArithmetic7045_82_2 : pluckerChunk 83 24 24 10 107 11 12 cML_w22GeometryArithmetic7045_82 rIL_w22GeometryArithmetic7045_82 165 26 53 287832 6596462 = (360466, 10390803) := by decide +kernel
private theorem w22GeometryArithmetic7045_82_3 : pluckerChunk 83 24 24 10 107 11 12 cML_w22GeometryArithmetic7045_82 rIL_w22GeometryArithmetic7045_82 165 26 27 360466 10390803 = (362671, 10550991) := by decide +kernel
private theorem w22GeometryArithmetic7045_82_4 : pluckerChunk 83 24 24 10 107 11 12 cML_w22GeometryArithmetic7045_82 rIL_w22GeometryArithmetic7045_82 165 26 1 362671 10550991 = (362671, 10550991) := by decide +kernel
private theorem w22GeometryArithmetic7045_82_5 : pluckerChunk 83 24 24 10 107 11 12 cML_w22GeometryArithmetic7045_82 rIL_w22GeometryArithmetic7045_82 165 1 0 362671 10550991 = (362671, 10550991) := by decide +kernel
theorem w22GeometryArithmetic7045_82 : pluckerUGFast 83 24 24 10 107 11 = (362671, 10550991) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_82 root_w22GeometryArithmetic7045_82 cm_w22GeometryArithmetic7045_82 rl_w22GeometryArithmetic7045_82
  rw [show 24 + 107 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_82_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_82_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_82_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_82_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_82_4]
  exact w22GeometryArithmetic7045_82_5

private def cML_w22GeometryArithmetic7045_83 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w22GeometryArithmetic7045_83 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191]
private theorem cMF_w22GeometryArithmetic7045_83 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_83 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_83 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_w22GeometryArithmetic7045_83 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_83 : buildRInf 14 192 200 1 = rIL_w22GeometryArithmetic7045_83 := by decide +kernel
private theorem w22GeometryArithmetic7045_83_0 : pluckerChunk 89 26 26 11 115 14 13 cML_w22GeometryArithmetic7045_83 rIL_w22GeometryArithmetic7045_83 192 26 115 0 0 = (110231, 1859414) := by decide +kernel
private theorem w22GeometryArithmetic7045_83_1 : pluckerChunk 89 26 26 11 115 14 13 cML_w22GeometryArithmetic7045_83 rIL_w22GeometryArithmetic7045_83 192 26 89 110231 1859414 = (343141, 8691818) := by decide +kernel
private theorem w22GeometryArithmetic7045_83_2 : pluckerChunk 89 26 26 11 115 14 13 cML_w22GeometryArithmetic7045_83 rIL_w22GeometryArithmetic7045_83 192 26 63 343141 8691818 = (446236, 14267077) := by decide +kernel
private theorem w22GeometryArithmetic7045_83_3 : pluckerChunk 89 26 26 11 115 14 13 cML_w22GeometryArithmetic7045_83 rIL_w22GeometryArithmetic7045_83 192 26 37 446236 14267077 = (453200, 14786657) := by decide +kernel
private theorem w22GeometryArithmetic7045_83_4 : pluckerChunk 89 26 26 11 115 14 13 cML_w22GeometryArithmetic7045_83 rIL_w22GeometryArithmetic7045_83 192 26 11 453200 14786657 = (453200, 14786657) := by decide +kernel
private theorem w22GeometryArithmetic7045_83_5 : pluckerChunk 89 26 26 11 115 14 13 cML_w22GeometryArithmetic7045_83 rIL_w22GeometryArithmetic7045_83 192 11 0 453200 14786657 = (453200, 14786657) := by decide +kernel
theorem w22GeometryArithmetic7045_83 : pluckerUGFast 89 26 26 11 115 14 = (453200, 14786657) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_83 root_w22GeometryArithmetic7045_83 cm_w22GeometryArithmetic7045_83 rl_w22GeometryArithmetic7045_83
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_83_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_83_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_83_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_83_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_83_4]
  exact w22GeometryArithmetic7045_83_5

end Koala7000.MiddleBanks

end BundlePiece13

section BundlePiece14

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w22GeometryArithmetic7045_84_0 : triRankChunk 63 25 25 11 70 17 0 = 202853 := by decide +kernel
private theorem w22GeometryArithmetic7045_84_1 : triRankChunk 63 25 25 11 17 0 202853 = 250403 := by decide +kernel
theorem w22GeometryArithmetic7045_84 : triRankFastB 63 86 25 25 11 = 250403 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_84_0]
  exact w22GeometryArithmetic7045_84_1

private def cML_w22GeometryArithmetic7045_85 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w22GeometryArithmetic7045_85 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_w22GeometryArithmetic7045_85 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_85 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_85 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_w22GeometryArithmetic7045_85 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_85 : buildRInf 4 180 200 1 = rIL_w22GeometryArithmetic7045_85 := by decide +kernel
private theorem w22GeometryArithmetic7045_85_0 : pluckerChunk 86 25 25 11 111 4 13 cML_w22GeometryArithmetic7045_85 rIL_w22GeometryArithmetic7045_85 180 26 110 0 0 = (122313, 839557) := by decide +kernel
private theorem w22GeometryArithmetic7045_85_1 : pluckerChunk 86 25 25 11 111 4 13 cML_w22GeometryArithmetic7045_85 rIL_w22GeometryArithmetic7045_85 180 26 84 122313 839557 = (379888, 5629208) := by decide +kernel
private theorem w22GeometryArithmetic7045_85_2 : pluckerChunk 86 25 25 11 111 4 13 cML_w22GeometryArithmetic7045_85 rIL_w22GeometryArithmetic7045_85 180 26 58 379888 5629208 = (517038, 11575278) := by decide +kernel
private theorem w22GeometryArithmetic7045_85_3 : pluckerChunk 86 25 25 11 111 4 13 cML_w22GeometryArithmetic7045_85 rIL_w22GeometryArithmetic7045_85 180 26 32 517038 11575278 = (543258, 13275384) := by decide +kernel
private theorem w22GeometryArithmetic7045_85_4 : pluckerChunk 86 25 25 11 111 4 13 cML_w22GeometryArithmetic7045_85 rIL_w22GeometryArithmetic7045_85 180 26 6 543258 13275384 = (543258, 13275384) := by decide +kernel
private theorem w22GeometryArithmetic7045_85_5 : pluckerChunk 86 25 25 11 111 4 13 cML_w22GeometryArithmetic7045_85 rIL_w22GeometryArithmetic7045_85 180 6 0 543258 13275384 = (543258, 13275384) := by decide +kernel
theorem w22GeometryArithmetic7045_85 : pluckerUGFast 86 25 25 11 111 4 = (543258, 13275384) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_85 root_w22GeometryArithmetic7045_85 cm_w22GeometryArithmetic7045_85 rl_w22GeometryArithmetic7045_85
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_85_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_85_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_85_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_85_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_85_4]
  exact w22GeometryArithmetic7045_85_5

private def cML_w22GeometryArithmetic7045_86 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w22GeometryArithmetic7045_86 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168]
private theorem cMF_w22GeometryArithmetic7045_86 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_86 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_86 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_w22GeometryArithmetic7045_86 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_86 : buildRInf 13 180 200 1 = rIL_w22GeometryArithmetic7045_86 := by decide +kernel
private theorem w22GeometryArithmetic7045_86_0 : pluckerChunk 86 25 25 11 111 13 13 cML_w22GeometryArithmetic7045_86 rIL_w22GeometryArithmetic7045_86 180 26 110 0 0 = (106779, 1694557) := by decide +kernel
private theorem w22GeometryArithmetic7045_86_1 : pluckerChunk 86 25 25 11 111 13 13 cML_w22GeometryArithmetic7045_86 rIL_w22GeometryArithmetic7045_86 180 26 84 106779 1694557 = (314239, 7729673) := by decide +kernel
private theorem w22GeometryArithmetic7045_86_2 : pluckerChunk 86 25 25 11 111 13 13 cML_w22GeometryArithmetic7045_86 rIL_w22GeometryArithmetic7045_86 180 26 58 314239 7729673 = (400052, 12326258) := by decide +kernel
private theorem w22GeometryArithmetic7045_86_3 : pluckerChunk 86 25 25 11 111 13 13 cML_w22GeometryArithmetic7045_86 rIL_w22GeometryArithmetic7045_86 180 26 32 400052 12326258 = (403767, 12601065) := by decide +kernel
private theorem w22GeometryArithmetic7045_86_4 : pluckerChunk 86 25 25 11 111 13 13 cML_w22GeometryArithmetic7045_86 rIL_w22GeometryArithmetic7045_86 180 26 6 403767 12601065 = (403767, 12601065) := by decide +kernel
private theorem w22GeometryArithmetic7045_86_5 : pluckerChunk 86 25 25 11 111 13 13 cML_w22GeometryArithmetic7045_86 rIL_w22GeometryArithmetic7045_86 180 6 0 403767 12601065 = (403767, 12601065) := by decide +kernel
theorem w22GeometryArithmetic7045_86 : pluckerUGFast 86 25 25 11 111 13 = (403767, 12601065) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_86 root_w22GeometryArithmetic7045_86 cm_w22GeometryArithmetic7045_86 rl_w22GeometryArithmetic7045_86
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_86_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_86_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_86_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_86_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_86_4]
  exact w22GeometryArithmetic7045_86_5

private def cML_w22GeometryArithmetic7045_87 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w22GeometryArithmetic7045_87 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152]
private theorem cMF_w22GeometryArithmetic7045_87 : cFastB 24 24 10 108 24 24 = 165 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_87 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_87 : buildCMid 24 24 10 108 (nmin (84 + 1) 24) 0 = cML_w22GeometryArithmetic7045_87 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_87 : buildRInf 4 165 200 1 = rIL_w22GeometryArithmetic7045_87 := by decide +kernel
private theorem w22GeometryArithmetic7045_87_0 : pluckerChunk 84 24 24 10 108 4 12 cML_w22GeometryArithmetic7045_87 rIL_w22GeometryArithmetic7045_87 165 26 106 0 0 = (117428, 814589) := by decide +kernel
private theorem w22GeometryArithmetic7045_87_1 : pluckerChunk 84 24 24 10 108 4 12 cML_w22GeometryArithmetic7045_87 rIL_w22GeometryArithmetic7045_87 165 26 80 117428 814589 = (342603, 5221382) := by decide +kernel
private theorem w22GeometryArithmetic7045_87_2 : pluckerChunk 84 24 24 10 108 4 12 cML_w22GeometryArithmetic7045_87 rIL_w22GeometryArithmetic7045_87 165 26 54 342603 5221382 = (456964, 10291694) := by decide +kernel
private theorem w22GeometryArithmetic7045_87_3 : pluckerChunk 84 24 24 10 108 4 12 cML_w22GeometryArithmetic7045_87 rIL_w22GeometryArithmetic7045_87 165 26 28 456964 10291694 = (474230, 11418164) := by decide +kernel
private theorem w22GeometryArithmetic7045_87_4 : pluckerChunk 84 24 24 10 108 4 12 cML_w22GeometryArithmetic7045_87 rIL_w22GeometryArithmetic7045_87 165 26 2 474230 11418164 = (474230, 11418164) := by decide +kernel
private theorem w22GeometryArithmetic7045_87_5 : pluckerChunk 84 24 24 10 108 4 12 cML_w22GeometryArithmetic7045_87 rIL_w22GeometryArithmetic7045_87 165 2 0 474230 11418164 = (474230, 11418164) := by decide +kernel
theorem w22GeometryArithmetic7045_87 : pluckerUGFast 84 24 24 10 108 4 = (474230, 11418164) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_87 root_w22GeometryArithmetic7045_87 cm_w22GeometryArithmetic7045_87 rl_w22GeometryArithmetic7045_87
  rw [show 24 + 108 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_87_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_87_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_87_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_87_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_87_4]
  exact w22GeometryArithmetic7045_87_5

private def cML_w22GeometryArithmetic7045_88 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w22GeometryArithmetic7045_88 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146]
private theorem cMF_w22GeometryArithmetic7045_88 : cFastB 24 24 10 108 24 24 = 165 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_88 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_88 : buildCMid 24 24 10 108 (nmin (84 + 1) 24) 0 = cML_w22GeometryArithmetic7045_88 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_88 : buildRInf 12 165 200 1 = rIL_w22GeometryArithmetic7045_88 := by decide +kernel
private theorem w22GeometryArithmetic7045_88_0 : pluckerChunk 84 24 24 10 108 12 12 cML_w22GeometryArithmetic7045_88 rIL_w22GeometryArithmetic7045_88 165 26 106 0 0 = (103733, 1553071) := by decide +kernel
private theorem w22GeometryArithmetic7045_88_1 : pluckerChunk 84 24 24 10 108 12 12 cML_w22GeometryArithmetic7045_88 rIL_w22GeometryArithmetic7045_88 165 26 80 103733 1553071 = (287698, 6886703) := by decide +kernel
private theorem w22GeometryArithmetic7045_88_2 : pluckerChunk 84 24 24 10 108 12 12 cML_w22GeometryArithmetic7045_88 rIL_w22GeometryArithmetic7045_88 165 26 54 287698 6886703 = (360202, 10749149) := by decide +kernel
private theorem w22GeometryArithmetic7045_88_3 : pluckerChunk 84 24 24 10 108 12 12 cML_w22GeometryArithmetic7045_88 rIL_w22GeometryArithmetic7045_88 165 26 28 360202 10749149 = (362366, 10908618) := by decide +kernel
private theorem w22GeometryArithmetic7045_88_4 : pluckerChunk 84 24 24 10 108 12 12 cML_w22GeometryArithmetic7045_88 rIL_w22GeometryArithmetic7045_88 165 26 2 362366 10908618 = (362366, 10908618) := by decide +kernel
private theorem w22GeometryArithmetic7045_88_5 : pluckerChunk 84 24 24 10 108 12 12 cML_w22GeometryArithmetic7045_88 rIL_w22GeometryArithmetic7045_88 165 2 0 362366 10908618 = (362366, 10908618) := by decide +kernel
theorem w22GeometryArithmetic7045_88 : pluckerUGFast 84 24 24 10 108 12 = (362366, 10908618) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_88 root_w22GeometryArithmetic7045_88 cm_w22GeometryArithmetic7045_88 rl_w22GeometryArithmetic7045_88
  rw [show 24 + 108 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_88_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_88_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_88_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_88_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_88_4]
  exact w22GeometryArithmetic7045_88_5

private def cML_w22GeometryArithmetic7045_89 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w22GeometryArithmetic7045_89 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146]
private theorem cMF_w22GeometryArithmetic7045_89 : cFastB 24 24 10 107 24 24 = 165 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_89 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_89 : buildCMid 24 24 10 107 (nmin (83 + 1) 24) 0 = cML_w22GeometryArithmetic7045_89 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_89 : buildRInf 12 165 200 1 = rIL_w22GeometryArithmetic7045_89 := by decide +kernel
private theorem w22GeometryArithmetic7045_89_0 : pluckerChunk 83 24 24 10 107 12 12 cML_w22GeometryArithmetic7045_89 rIL_w22GeometryArithmetic7045_89 165 26 105 0 0 = (102028, 1527609) := by decide +kernel
private theorem w22GeometryArithmetic7045_89_1 : pluckerChunk 83 24 24 10 107 12 12 cML_w22GeometryArithmetic7045_89 rIL_w22GeometryArithmetic7045_89 165 26 79 102028 1527609 = (281703, 6732036) := by decide +kernel
private theorem w22GeometryArithmetic7045_89_2 : pluckerChunk 83 24 24 10 107 12 12 cML_w22GeometryArithmetic7045_89 rIL_w22GeometryArithmetic7045_89 165 26 53 281703 6732036 = (349986, 10358133) := by decide +kernel
private theorem w22GeometryArithmetic7045_89_3 : pluckerChunk 83 24 24 10 107 12 12 cML_w22GeometryArithmetic7045_89 rIL_w22GeometryArithmetic7045_89 165 26 27 349986 10358133 = (351523, 10471347) := by decide +kernel
private theorem w22GeometryArithmetic7045_89_4 : pluckerChunk 83 24 24 10 107 12 12 cML_w22GeometryArithmetic7045_89 rIL_w22GeometryArithmetic7045_89 165 26 1 351523 10471347 = (351523, 10471347) := by decide +kernel
private theorem w22GeometryArithmetic7045_89_5 : pluckerChunk 83 24 24 10 107 12 12 cML_w22GeometryArithmetic7045_89 rIL_w22GeometryArithmetic7045_89 165 1 0 351523 10471347 = (351523, 10471347) := by decide +kernel
theorem w22GeometryArithmetic7045_89 : pluckerUGFast 83 24 24 10 107 12 = (351523, 10471347) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_89 root_w22GeometryArithmetic7045_89 cm_w22GeometryArithmetic7045_89 rl_w22GeometryArithmetic7045_89
  rw [show 24 + 107 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_89_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_89_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_89_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_89_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_89_4]
  exact w22GeometryArithmetic7045_89_5

end Koala7000.MiddleBanks

end BundlePiece14

section BundlePiece15

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w22GeometryArithmetic7045_90 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w22GeometryArithmetic7045_90 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem cMF_w22GeometryArithmetic7045_90 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_90 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_90 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_w22GeometryArithmetic7045_90 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_90 : buildRInf 4 192 200 1 = rIL_w22GeometryArithmetic7045_90 := by decide +kernel
private theorem w22GeometryArithmetic7045_90_0 : pluckerChunk 89 26 26 11 115 4 13 cML_w22GeometryArithmetic7045_90 rIL_w22GeometryArithmetic7045_90 192 26 115 0 0 = (127491, 874894) := by decide +kernel
private theorem w22GeometryArithmetic7045_90_1 : pluckerChunk 89 26 26 11 115 4 13 cML_w22GeometryArithmetic7045_90 rIL_w22GeometryArithmetic7045_90 192 26 89 127491 874894 = (419139, 6067487) := by decide +kernel
private theorem w22GeometryArithmetic7045_90_2 : pluckerChunk 89 26 26 11 115 4 13 cML_w22GeometryArithmetic7045_90 rIL_w22GeometryArithmetic7045_90 192 26 63 419139 6067487 = (582965, 13037151) := by decide +kernel
private theorem w22GeometryArithmetic7045_90_3 : pluckerChunk 89 26 26 11 115 4 13 cML_w22GeometryArithmetic7045_90 rIL_w22GeometryArithmetic7045_90 192 26 37 582965 13037151 = (623324, 15655910) := by decide +kernel
private theorem w22GeometryArithmetic7045_90_4 : pluckerChunk 89 26 26 11 115 4 13 cML_w22GeometryArithmetic7045_90 rIL_w22GeometryArithmetic7045_90 192 26 11 623324 15655910 = (623336, 15656957) := by decide +kernel
private theorem w22GeometryArithmetic7045_90_5 : pluckerChunk 89 26 26 11 115 4 13 cML_w22GeometryArithmetic7045_90 rIL_w22GeometryArithmetic7045_90 192 11 0 623336 15656957 = (623336, 15656957) := by decide +kernel
theorem w22GeometryArithmetic7045_90 : pluckerUGFast 89 26 26 11 115 4 = (623336, 15656957) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_90 root_w22GeometryArithmetic7045_90 cm_w22GeometryArithmetic7045_90 rl_w22GeometryArithmetic7045_90
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_90_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_90_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_90_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_90_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_90_4]
  exact w22GeometryArithmetic7045_90_5

private def cML_w22GeometryArithmetic7045_91 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w22GeometryArithmetic7045_91 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w22GeometryArithmetic7045_91 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_91 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_91 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_w22GeometryArithmetic7045_91 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_91 : buildRInf 15 192 200 1 = rIL_w22GeometryArithmetic7045_91 := by decide +kernel
private theorem w22GeometryArithmetic7045_91_0 : pluckerChunk 89 26 26 11 115 15 13 cML_w22GeometryArithmetic7045_91 rIL_w22GeometryArithmetic7045_91 192 26 115 0 0 = (108505, 1938880) := by decide +kernel
private theorem w22GeometryArithmetic7045_91_1 : pluckerChunk 89 26 26 11 115 15 13 cML_w22GeometryArithmetic7045_91 rIL_w22GeometryArithmetic7045_91 192 26 89 108505 1938880 = (336398, 8848203) := by decide +kernel
private theorem w22GeometryArithmetic7045_91_2 : pluckerChunk 89 26 26 11 115 15 13 cML_w22GeometryArithmetic7045_91 rIL_w22GeometryArithmetic7045_91 192 26 63 336398 8848203 = (434486, 14240121) := by decide +kernel
private theorem w22GeometryArithmetic7045_91_3 : pluckerChunk 89 26 26 11 115 15 13 cML_w22GeometryArithmetic7045_91 rIL_w22GeometryArithmetic7045_91 192 26 37 434486 14240121 = (440054, 14660439) := by decide +kernel
private theorem w22GeometryArithmetic7045_91_4 : pluckerChunk 89 26 26 11 115 15 13 cML_w22GeometryArithmetic7045_91 rIL_w22GeometryArithmetic7045_91 192 26 11 440054 14660439 = (440054, 14660439) := by decide +kernel
private theorem w22GeometryArithmetic7045_91_5 : pluckerChunk 89 26 26 11 115 15 13 cML_w22GeometryArithmetic7045_91 rIL_w22GeometryArithmetic7045_91 192 11 0 440054 14660439 = (440054, 14660439) := by decide +kernel
theorem w22GeometryArithmetic7045_91 : pluckerUGFast 89 26 26 11 115 15 = (440054, 14660439) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_91 root_w22GeometryArithmetic7045_91 cm_w22GeometryArithmetic7045_91 rl_w22GeometryArithmetic7045_91
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_91_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_91_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_91_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_91_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_91_4]
  exact w22GeometryArithmetic7045_91_5

private def cML_w22GeometryArithmetic7045_92 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w22GeometryArithmetic7045_92 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w22GeometryArithmetic7045_92 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_92 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_92 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_w22GeometryArithmetic7045_92 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_92 : buildRInf 14 180 200 1 = rIL_w22GeometryArithmetic7045_92 := by decide +kernel
private theorem w22GeometryArithmetic7045_92_0 : pluckerChunk 86 25 25 11 111 14 13 cML_w22GeometryArithmetic7045_92 rIL_w22GeometryArithmetic7045_92 180 26 110 0 0 = (105053, 1772297) := by decide +kernel
private theorem w22GeometryArithmetic7045_92_1 : pluckerChunk 86 25 25 11 111 14 13 cML_w22GeometryArithmetic7045_92 rIL_w22GeometryArithmetic7045_92 180 26 84 105053 1772297 = (307806, 7869478) := by decide +kernel
private theorem w22GeometryArithmetic7045_92_2 : pluckerChunk 86 25 25 11 111 14 13 cML_w22GeometryArithmetic7045_92 rIL_w22GeometryArithmetic7045_92 180 26 58 307806 7869478 = (388955, 12286109) := by decide +kernel
private theorem w22GeometryArithmetic7045_92_3 : pluckerChunk 86 25 25 11 111 14 13 cML_w22GeometryArithmetic7045_92 rIL_w22GeometryArithmetic7045_92 180 26 32 388955 12286109 = (391750, 12495459) := by decide +kernel
private theorem w22GeometryArithmetic7045_92_4 : pluckerChunk 86 25 25 11 111 14 13 cML_w22GeometryArithmetic7045_92 rIL_w22GeometryArithmetic7045_92 180 26 6 391750 12495459 = (391750, 12495459) := by decide +kernel
private theorem w22GeometryArithmetic7045_92_5 : pluckerChunk 86 25 25 11 111 14 13 cML_w22GeometryArithmetic7045_92 rIL_w22GeometryArithmetic7045_92 180 6 0 391750 12495459 = (391750, 12495459) := by decide +kernel
theorem w22GeometryArithmetic7045_92 : pluckerUGFast 86 25 25 11 111 14 = (391750, 12495459) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_92 root_w22GeometryArithmetic7045_92 cm_w22GeometryArithmetic7045_92 rl_w22GeometryArithmetic7045_92
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_92_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_92_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_92_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_92_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_92_4]
  exact w22GeometryArithmetic7045_92_5

private theorem w22GeometryArithmetic7045_93_0 : triRankChunk 60 24 24 11 70 13 0 = 188528 := by decide +kernel
private theorem w22GeometryArithmetic7045_93_1 : triRankChunk 60 24 24 11 13 0 188528 = 211685 := by decide +kernel
theorem w22GeometryArithmetic7045_93 : triRankFastB 60 82 24 24 11 = 211685 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_93_0]
  exact w22GeometryArithmetic7045_93_1

private def cML_w22GeometryArithmetic7045_94 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 113, 123, 132, 140, 147, 153, 158, 162, 165, 167]
private def rIL_w22GeometryArithmetic7045_94 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_w22GeometryArithmetic7045_94 : cFastB 24 24 11 106 24 24 = 168 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_94 : Nat.sqrt 168 = 12 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_94 : buildCMid 24 24 11 106 (nmin (82 + 1) 24) 0 = cML_w22GeometryArithmetic7045_94 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_94 : buildRInf 4 168 200 1 = rIL_w22GeometryArithmetic7045_94 := by decide +kernel
private theorem w22GeometryArithmetic7045_94_0 : pluckerChunk 82 24 24 11 106 4 12 cML_w22GeometryArithmetic7045_94 rIL_w22GeometryArithmetic7045_94 168 26 104 0 0 = (114647, 792082) := by decide +kernel
private theorem w22GeometryArithmetic7045_94_1 : pluckerChunk 82 24 24 11 106 4 12 cML_w22GeometryArithmetic7045_94 rIL_w22GeometryArithmetic7045_94 168 26 78 114647 792082 = (335738, 5081098) := by decide +kernel
private theorem w22GeometryArithmetic7045_94_2 : pluckerChunk 82 24 24 11 106 4 12 cML_w22GeometryArithmetic7045_94 rIL_w22GeometryArithmetic7045_94 168 26 52 335738 5081098 = (444028, 9848848) := by decide +kernel
private theorem w22GeometryArithmetic7045_94_3 : pluckerChunk 82 24 24 11 106 4 12 cML_w22GeometryArithmetic7045_94 rIL_w22GeometryArithmetic7045_94 168 26 26 444028 9848848 = (457668, 10729764) := by decide +kernel
private theorem w22GeometryArithmetic7045_94_4 : pluckerChunk 82 24 24 11 106 4 12 cML_w22GeometryArithmetic7045_94 rIL_w22GeometryArithmetic7045_94 168 26 0 457668 10729764 = (457668, 10729764) := by decide +kernel
theorem w22GeometryArithmetic7045_94 : pluckerUGFast 82 24 24 11 106 4 = (457668, 10729764) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_94 root_w22GeometryArithmetic7045_94 cm_w22GeometryArithmetic7045_94 rl_w22GeometryArithmetic7045_94
  rw [show 24 + 106 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_94_0]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_94_1]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_94_2]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_94_3]
  exact w22GeometryArithmetic7045_94_4

private def cML_w22GeometryArithmetic7045_95 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 113, 123, 132, 140, 147, 153, 158, 162, 165, 167]
private def rIL_w22GeometryArithmetic7045_95 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem cMF_w22GeometryArithmetic7045_95 : cFastB 24 24 11 106 24 24 = 168 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_95 : Nat.sqrt 168 = 12 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_95 : buildCMid 24 24 11 106 (nmin (82 + 1) 24) 0 = cML_w22GeometryArithmetic7045_95 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_95 : buildRInf 13 168 200 1 = rIL_w22GeometryArithmetic7045_95 := by decide +kernel
private theorem w22GeometryArithmetic7045_95_0 : pluckerChunk 82 24 24 11 106 13 12 cML_w22GeometryArithmetic7045_95 rIL_w22GeometryArithmetic7045_95 168 26 104 0 0 = (99161, 1581361) := by decide +kernel
private theorem w22GeometryArithmetic7045_95_1 : pluckerChunk 82 24 24 11 106 13 12 cML_w22GeometryArithmetic7045_95 rIL_w22GeometryArithmetic7045_95 168 26 78 99161 1581361 = (273703, 6787135) := by decide +kernel
private theorem w22GeometryArithmetic7045_95_2 : pluckerChunk 82 24 24 11 106 13 12 cML_w22GeometryArithmetic7045_95 rIL_w22GeometryArithmetic7045_95 168 26 52 273703 6787135 = (335083, 10079529) := by decide +kernel
private theorem w22GeometryArithmetic7045_95_3 : pluckerChunk 82 24 24 11 106 13 12 cML_w22GeometryArithmetic7045_95 rIL_w22GeometryArithmetic7045_95 168 26 26 335083 10079529 = (335779, 10131440) := by decide +kernel
private theorem w22GeometryArithmetic7045_95_4 : pluckerChunk 82 24 24 11 106 13 12 cML_w22GeometryArithmetic7045_95 rIL_w22GeometryArithmetic7045_95 168 26 0 335779 10131440 = (335779, 10131440) := by decide +kernel
theorem w22GeometryArithmetic7045_95 : pluckerUGFast 82 24 24 11 106 13 = (335779, 10131440) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_95 root_w22GeometryArithmetic7045_95 cm_w22GeometryArithmetic7045_95 rl_w22GeometryArithmetic7045_95
  rw [show 24 + 106 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_95_0]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_95_1]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_95_2]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_95_3]
  exact w22GeometryArithmetic7045_95_4

end Koala7000.MiddleBanks

end BundlePiece15

section BundlePiece16

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w22GeometryArithmetic7045_96_0 : triRankChunk 64 25 25 11 70 19 0 = 197434 := by decide +kernel
private theorem w22GeometryArithmetic7045_96_1 : triRankChunk 64 25 25 11 19 0 197434 = 259674 := by decide +kernel
theorem w22GeometryArithmetic7045_96 : triRankFastB 64 88 25 25 11 = 259674 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_96_0]
  exact w22GeometryArithmetic7045_96_1

private def cML_w22GeometryArithmetic7045_97 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w22GeometryArithmetic7045_97 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_w22GeometryArithmetic7045_97 : cFastB 25 25 11 113 25 25 = 180 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_97 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_97 : buildCMid 25 25 11 113 (nmin (88 + 1) 25) 0 = cML_w22GeometryArithmetic7045_97 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_97 : buildRInf 4 180 200 1 = rIL_w22GeometryArithmetic7045_97 := by decide +kernel
private theorem w22GeometryArithmetic7045_97_0 : pluckerChunk 88 25 25 11 113 4 13 cML_w22GeometryArithmetic7045_97 rIL_w22GeometryArithmetic7045_97 180 26 112 0 0 = (125765, 863115) := by decide +kernel
private theorem w22GeometryArithmetic7045_97_1 : pluckerChunk 88 25 25 11 113 4 13 cML_w22GeometryArithmetic7045_97 rIL_w22GeometryArithmetic7045_97 180 26 86 125765 863115 = (392700, 5834936) := by decide +kernel
private theorem w22GeometryArithmetic7045_97_2 : pluckerChunk 88 25 25 11 113 4 13 cML_w22GeometryArithmetic7045_97 rIL_w22GeometryArithmetic7045_97 180 26 60 392700 5834936 = (539210, 12204026) := by decide +kernel
private theorem w22GeometryArithmetic7045_97_3 : pluckerChunk 88 25 25 11 113 4 13 cML_w22GeometryArithmetic7045_97 rIL_w22GeometryArithmetic7045_97 180 26 34 539210 12204026 = (571660, 14326102) := by decide +kernel
private theorem w22GeometryArithmetic7045_97_4 : pluckerChunk 88 25 25 11 113 4 13 cML_w22GeometryArithmetic7045_97 rIL_w22GeometryArithmetic7045_97 180 26 8 571660 14326102 = (571660, 14326102) := by decide +kernel
private theorem w22GeometryArithmetic7045_97_5 : pluckerChunk 88 25 25 11 113 4 13 cML_w22GeometryArithmetic7045_97 rIL_w22GeometryArithmetic7045_97 180 8 0 571660 14326102 = (571660, 14326102) := by decide +kernel
theorem w22GeometryArithmetic7045_97 : pluckerUGFast 88 25 25 11 113 4 = (571660, 14326102) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_97 root_w22GeometryArithmetic7045_97 cm_w22GeometryArithmetic7045_97 rl_w22GeometryArithmetic7045_97
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_97_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_97_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_97_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_97_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_97_4]
  exact w22GeometryArithmetic7045_97_5

private def cML_w22GeometryArithmetic7045_98 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w22GeometryArithmetic7045_98 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w22GeometryArithmetic7045_98 : cFastB 25 25 11 113 25 25 = 180 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_98 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_98 : buildCMid 25 25 11 113 (nmin (88 + 1) 25) 0 = cML_w22GeometryArithmetic7045_98 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_98 : buildRInf 15 180 200 1 = rIL_w22GeometryArithmetic7045_98 := by decide +kernel
private theorem w22GeometryArithmetic7045_98_0 : pluckerChunk 88 25 25 11 113 15 13 cML_w22GeometryArithmetic7045_98 rIL_w22GeometryArithmetic7045_98 180 26 112 0 0 = (106779, 1908115) := by decide +kernel
private theorem w22GeometryArithmetic7045_98_1 : pluckerChunk 88 25 25 11 113 15 13 cML_w22GeometryArithmetic7045_98 rIL_w22GeometryArithmetic7045_98 180 26 86 106779 1908115 = (314211, 8358679) := by decide +kernel
private theorem w22GeometryArithmetic7045_98_2 : pluckerChunk 88 25 25 11 113 15 13 cML_w22GeometryArithmetic7045_98 rIL_w22GeometryArithmetic7045_98 180 26 60 314211 8358679 = (399998, 13125979) := by decide +kernel
private theorem w22GeometryArithmetic7045_98_3 : pluckerChunk 88 25 25 11 113 15 13 cML_w22GeometryArithmetic7045_98 rIL_w22GeometryArithmetic7045_98 180 26 34 399998 13125979 = (403703, 13407484) := by decide +kernel
private theorem w22GeometryArithmetic7045_98_4 : pluckerChunk 88 25 25 11 113 15 13 cML_w22GeometryArithmetic7045_98 rIL_w22GeometryArithmetic7045_98 180 26 8 403703 13407484 = (403703, 13407484) := by decide +kernel
private theorem w22GeometryArithmetic7045_98_5 : pluckerChunk 88 25 25 11 113 15 13 cML_w22GeometryArithmetic7045_98 rIL_w22GeometryArithmetic7045_98 180 8 0 403703 13407484 = (403703, 13407484) := by decide +kernel
theorem w22GeometryArithmetic7045_98 : pluckerUGFast 88 25 25 11 113 15 = (403703, 13407484) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_98 root_w22GeometryArithmetic7045_98 cm_w22GeometryArithmetic7045_98 rl_w22GeometryArithmetic7045_98
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_98_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_98_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_98_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_98_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_98_4]
  exact w22GeometryArithmetic7045_98_5

private theorem w22GeometryArithmetic7045_99_0 : triRankChunk 63 24 24 11 70 17 0 = 189622 := by decide +kernel
private theorem w22GeometryArithmetic7045_99_1 : triRankChunk 63 24 24 11 17 0 189622 = 236886 := by decide +kernel
theorem w22GeometryArithmetic7045_99 : triRankFastB 63 86 24 24 11 = 236886 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_99_0]
  exact w22GeometryArithmetic7045_99_1

private def cML_w22GeometryArithmetic7045_100 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 113, 123, 132, 140, 147, 153, 158, 162, 165, 167]
private def rIL_w22GeometryArithmetic7045_100 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_w22GeometryArithmetic7045_100 : cFastB 24 24 11 110 24 24 = 168 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_100 : Nat.sqrt 168 = 12 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_100 : buildCMid 24 24 11 110 (nmin (86 + 1) 24) 0 = cML_w22GeometryArithmetic7045_100 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_100 : buildRInf 4 168 200 1 = rIL_w22GeometryArithmetic7045_100 := by decide +kernel
private theorem w22GeometryArithmetic7045_100_0 : pluckerChunk 86 24 24 11 110 4 12 cML_w22GeometryArithmetic7045_100 rIL_w22GeometryArithmetic7045_100 168 26 108 0 0 = (121503, 839198) := by decide +kernel
private theorem w22GeometryArithmetic7045_100_1 : pluckerChunk 86 24 24 11 110 4 12 cML_w22GeometryArithmetic7045_100 rIL_w22GeometryArithmetic7045_100 168 26 82 121503 839198 = (360066, 5484362) := by decide +kernel
private theorem w22GeometryArithmetic7045_100_2 : pluckerChunk 86 24 24 11 110 4 12 cML_w22GeometryArithmetic7045_100 rIL_w22GeometryArithmetic7045_100 168 26 56 360066 5484362 = (485828, 11059464) := by decide +kernel
private theorem w22GeometryArithmetic7045_100_3 : pluckerChunk 86 24 24 11 110 4 12 cML_w22GeometryArithmetic7045_100 rIL_w22GeometryArithmetic7045_100 168 26 30 485828 11059464 = (508736, 12562848) := by decide +kernel
private theorem w22GeometryArithmetic7045_100_4 : pluckerChunk 86 24 24 11 110 4 12 cML_w22GeometryArithmetic7045_100 rIL_w22GeometryArithmetic7045_100 168 26 4 508736 12562848 = (508736, 12562848) := by decide +kernel
private theorem w22GeometryArithmetic7045_100_5 : pluckerChunk 86 24 24 11 110 4 12 cML_w22GeometryArithmetic7045_100 rIL_w22GeometryArithmetic7045_100 168 4 0 508736 12562848 = (508736, 12562848) := by decide +kernel
theorem w22GeometryArithmetic7045_100 : pluckerUGFast 86 24 24 11 110 4 = (508736, 12562848) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_100 root_w22GeometryArithmetic7045_100 cm_w22GeometryArithmetic7045_100 rl_w22GeometryArithmetic7045_100
  rw [show 24 + 110 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_100_0]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_100_1]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_100_2]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_100_3]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_100_4]
  exact w22GeometryArithmetic7045_100_5

private def cML_w22GeometryArithmetic7045_101 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 113, 123, 132, 140, 147, 153, 158, 162, 165, 167]
private def rIL_w22GeometryArithmetic7045_101 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem cMF_w22GeometryArithmetic7045_101 : cFastB 24 24 11 110 24 24 = 168 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_101 : Nat.sqrt 168 = 12 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_101 : buildCMid 24 24 11 110 (nmin (86 + 1) 24) 0 = cML_w22GeometryArithmetic7045_101 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_101 : buildRInf 14 168 200 1 = rIL_w22GeometryArithmetic7045_101 := by decide +kernel
private theorem w22GeometryArithmetic7045_101_0 : pluckerChunk 86 24 24 11 110 14 12 cML_w22GeometryArithmetic7045_101 rIL_w22GeometryArithmetic7045_101 168 26 108 0 0 = (104302, 1767502) := by decide +kernel
private theorem w22GeometryArithmetic7045_101_1 : pluckerChunk 86 24 24 11 110 14 12 cML_w22GeometryArithmetic7045_101 rIL_w22GeometryArithmetic7045_101 168 26 82 104302 1767502 = (291946, 7567760) := by decide +kernel
private theorem w22GeometryArithmetic7045_101_2 : pluckerChunk 86 24 24 11 110 14 12 cML_w22GeometryArithmetic7045_101 rIL_w22GeometryArithmetic7045_101 168 26 56 291946 7567760 = (366101, 11660404) := by decide +kernel
private theorem w22GeometryArithmetic7045_101_3 : pluckerChunk 86 24 24 11 110 14 12 cML_w22GeometryArithmetic7045_101 rIL_w22GeometryArithmetic7045_101 168 26 30 366101 11660404 = (368365, 11831466) := by decide +kernel
private theorem w22GeometryArithmetic7045_101_4 : pluckerChunk 86 24 24 11 110 14 12 cML_w22GeometryArithmetic7045_101 rIL_w22GeometryArithmetic7045_101 168 26 4 368365 11831466 = (368365, 11831466) := by decide +kernel
private theorem w22GeometryArithmetic7045_101_5 : pluckerChunk 86 24 24 11 110 14 12 cML_w22GeometryArithmetic7045_101 rIL_w22GeometryArithmetic7045_101 168 4 0 368365 11831466 = (368365, 11831466) := by decide +kernel
theorem w22GeometryArithmetic7045_101 : pluckerUGFast 86 24 24 11 110 14 = (368365, 11831466) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_101 root_w22GeometryArithmetic7045_101 cm_w22GeometryArithmetic7045_101 rl_w22GeometryArithmetic7045_101
  rw [show 24 + 110 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_101_0]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_101_1]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_101_2]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_101_3]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_101_4]
  exact w22GeometryArithmetic7045_101_5

end Koala7000.MiddleBanks

end BundlePiece16

section BundlePiece17

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w22GeometryArithmetic7045_102 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w22GeometryArithmetic7045_102 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w22GeometryArithmetic7045_102 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_102 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_102 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_w22GeometryArithmetic7045_102 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_102 : buildRInf 15 180 200 1 = rIL_w22GeometryArithmetic7045_102 := by decide +kernel
private theorem w22GeometryArithmetic7045_102_0 : pluckerChunk 86 25 25 11 111 15 13 cML_w22GeometryArithmetic7045_102 rIL_w22GeometryArithmetic7045_102 180 26 110 0 0 = (103327, 1846585) := by decide +kernel
private theorem w22GeometryArithmetic7045_102_1 : pluckerChunk 86 25 25 11 111 15 13 cML_w22GeometryArithmetic7045_102 rIL_w22GeometryArithmetic7045_102 180 26 84 103327 1846585 = (301399, 7995973) := by decide +kernel
private theorem w22GeometryArithmetic7045_102_2 : pluckerChunk 86 25 25 11 111 15 13 cML_w22GeometryArithmetic7045_102 rIL_w22GeometryArithmetic7045_102 180 26 58 301399 7995973 = (377937, 12226012) := by decide +kernel
private theorem w22GeometryArithmetic7045_102_3 : pluckerChunk 86 25 25 11 111 15 13 cML_w22GeometryArithmetic7045_102 rIL_w22GeometryArithmetic7045_102 180 26 32 377937 12226012 = (379975, 12380608) := by decide +kernel
private theorem w22GeometryArithmetic7045_102_4 : pluckerChunk 86 25 25 11 111 15 13 cML_w22GeometryArithmetic7045_102 rIL_w22GeometryArithmetic7045_102 180 26 6 379975 12380608 = (379975, 12380608) := by decide +kernel
private theorem w22GeometryArithmetic7045_102_5 : pluckerChunk 86 25 25 11 111 15 13 cML_w22GeometryArithmetic7045_102 rIL_w22GeometryArithmetic7045_102 180 6 0 379975 12380608 = (379975, 12380608) := by decide +kernel
theorem w22GeometryArithmetic7045_102 : pluckerUGFast 86 25 25 11 111 15 = (379975, 12380608) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_102 root_w22GeometryArithmetic7045_102 cm_w22GeometryArithmetic7045_102 rl_w22GeometryArithmetic7045_102
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_102_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_102_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_102_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_102_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_102_4]
  exact w22GeometryArithmetic7045_102_5

private theorem w22GeometryArithmetic7045_103_0 : triRankChunk 57 23 23 10 70 9 0 = 166473 := by decide +kernel
private theorem w22GeometryArithmetic7045_103_1 : triRankChunk 57 23 23 10 9 0 166473 = 174888 := by decide +kernel
theorem w22GeometryArithmetic7045_103 : triRankFastB 57 78 23 23 10 = 174888 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w22GeometryArithmetic7045_103_0]
  exact w22GeometryArithmetic7045_103_1

private def cML_w22GeometryArithmetic7045_104 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_w22GeometryArithmetic7045_104 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151]
private theorem cMF_w22GeometryArithmetic7045_104 : cFastB 23 23 10 101 23 23 = 154 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_104 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_104 : buildCMid 23 23 10 101 (nmin (78 + 1) 23) 0 = cML_w22GeometryArithmetic7045_104 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_104 : buildRInf 3 154 200 1 = rIL_w22GeometryArithmetic7045_104 := by decide +kernel
private theorem w22GeometryArithmetic7045_104_0 : pluckerChunk 78 23 23 10 101 3 12 cML_w22GeometryArithmetic7045_104 rIL_w22GeometryArithmetic7045_104 154 26 98 0 0 = (107596, 645619) := by decide +kernel
private theorem w22GeometryArithmetic7045_104_1 : pluckerChunk 78 23 23 10 101 3 12 cML_w22GeometryArithmetic7045_104 rIL_w22GeometryArithmetic7045_104 154 26 72 107596 645619 = (298490, 4226943) := by decide +kernel
private theorem w22GeometryArithmetic7045_104_2 : pluckerChunk 78 23 23 10 101 3 12 cML_w22GeometryArithmetic7045_104 rIL_w22GeometryArithmetic7045_104 154 26 46 298490 4226943 = (386063, 8001431) := by decide +kernel
private theorem w22GeometryArithmetic7045_104_3 : pluckerChunk 78 23 23 10 101 3 12 cML_w22GeometryArithmetic7045_104 rIL_w22GeometryArithmetic7045_104 154 26 20 386063 8001431 = (393967, 8500426) := by decide +kernel
private theorem w22GeometryArithmetic7045_104_4 : pluckerChunk 78 23 23 10 101 3 12 cML_w22GeometryArithmetic7045_104 rIL_w22GeometryArithmetic7045_104 154 20 0 393967 8500426 = (393967, 8500426) := by decide +kernel
theorem w22GeometryArithmetic7045_104 : pluckerUGFast 78 23 23 10 101 3 = (393967, 8500426) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_104 root_w22GeometryArithmetic7045_104 cm_w22GeometryArithmetic7045_104 rl_w22GeometryArithmetic7045_104
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_104_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_104_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_104_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_104_3]
  exact w22GeometryArithmetic7045_104_4

private def cML_w22GeometryArithmetic7045_105 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_w22GeometryArithmetic7045_105 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146]
private theorem cMF_w22GeometryArithmetic7045_105 : cFastB 23 23 10 101 23 23 = 154 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_105 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_105 : buildCMid 23 23 10 101 (nmin (78 + 1) 23) 0 = cML_w22GeometryArithmetic7045_105 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_105 : buildRInf 12 154 200 1 = rIL_w22GeometryArithmetic7045_105 := by decide +kernel
private theorem w22GeometryArithmetic7045_105_0 : pluckerChunk 78 23 23 10 101 12 12 cML_w22GeometryArithmetic7045_105 rIL_w22GeometryArithmetic7045_105 154 26 98 0 0 = (92270, 1393597) := by decide +kernel
private theorem w22GeometryArithmetic7045_105_1 : pluckerChunk 78 23 23 10 101 12 12 cML_w22GeometryArithmetic7045_105 rIL_w22GeometryArithmetic7045_105 154 26 72 92270 1393597 = (238624, 5726484) := by decide +kernel
private theorem w22GeometryArithmetic7045_105_2 : pluckerChunk 78 23 23 10 101 12 12 cML_w22GeometryArithmetic7045_105 rIL_w22GeometryArithmetic7045_105 154 26 46 238624 5726484 = (282170, 8020220) := by decide +kernel
private theorem w22GeometryArithmetic7045_105_3 : pluckerChunk 78 23 23 10 101 12 12 cML_w22GeometryArithmetic7045_105 rIL_w22GeometryArithmetic7045_105 154 26 20 282170 8020220 = (282213, 8023450) := by decide +kernel
private theorem w22GeometryArithmetic7045_105_4 : pluckerChunk 78 23 23 10 101 12 12 cML_w22GeometryArithmetic7045_105 rIL_w22GeometryArithmetic7045_105 154 20 0 282213 8023450 = (282213, 8023450) := by decide +kernel
theorem w22GeometryArithmetic7045_105 : pluckerUGFast 78 23 23 10 101 12 = (282213, 8023450) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_105 root_w22GeometryArithmetic7045_105 cm_w22GeometryArithmetic7045_105 rl_w22GeometryArithmetic7045_105
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_105_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_105_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_105_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_105_3]
  exact w22GeometryArithmetic7045_105_4

private def cML_w22GeometryArithmetic7045_106 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w22GeometryArithmetic7045_106 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem cMF_w22GeometryArithmetic7045_106 : cFastB 24 24 10 108 24 24 = 165 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_106 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_106 : buildCMid 24 24 10 108 (nmin (84 + 1) 24) 0 = cML_w22GeometryArithmetic7045_106 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_106 : buildRInf 14 165 200 1 = rIL_w22GeometryArithmetic7045_106 := by decide +kernel
private theorem w22GeometryArithmetic7045_106_0 : pluckerChunk 84 24 24 10 108 14 12 cML_w22GeometryArithmetic7045_106 rIL_w22GeometryArithmetic7045_106 165 26 106 0 0 = (100320, 1702915) := by decide +kernel
private theorem w22GeometryArithmetic7045_106_1 : pluckerChunk 84 24 24 10 108 14 12 cML_w22GeometryArithmetic7045_106 rIL_w22GeometryArithmetic7045_106 165 26 80 100320 1702915 = (275677, 7129323) := by decide +kernel
private theorem w22GeometryArithmetic7045_106_2 : pluckerChunk 84 24 24 10 108 14 12 cML_w22GeometryArithmetic7045_106 rIL_w22GeometryArithmetic7045_106 165 26 54 275677 7129323 = (339750, 10648622) := by decide +kernel
private theorem w22GeometryArithmetic7045_106_3 : pluckerChunk 84 24 24 10 108 14 12 cML_w22GeometryArithmetic7045_106 rIL_w22GeometryArithmetic7045_106 165 26 28 339750 10648622 = (340782, 10726725) := by decide +kernel
private theorem w22GeometryArithmetic7045_106_4 : pluckerChunk 84 24 24 10 108 14 12 cML_w22GeometryArithmetic7045_106 rIL_w22GeometryArithmetic7045_106 165 26 2 340782 10726725 = (340782, 10726725) := by decide +kernel
private theorem w22GeometryArithmetic7045_106_5 : pluckerChunk 84 24 24 10 108 14 12 cML_w22GeometryArithmetic7045_106 rIL_w22GeometryArithmetic7045_106 165 2 0 340782 10726725 = (340782, 10726725) := by decide +kernel
theorem w22GeometryArithmetic7045_106 : pluckerUGFast 84 24 24 10 108 14 = (340782, 10726725) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_106 root_w22GeometryArithmetic7045_106 cm_w22GeometryArithmetic7045_106 rl_w22GeometryArithmetic7045_106
  rw [show 24 + 108 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_106_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_106_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_106_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_106_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_106_4]
  exact w22GeometryArithmetic7045_106_5

private def cML_w22GeometryArithmetic7045_107 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w22GeometryArithmetic7045_107 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164]
private theorem cMF_w22GeometryArithmetic7045_107 : cFastB 24 24 10 107 24 24 = 165 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_107 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_107 : buildCMid 24 24 10 107 (nmin (83 + 1) 24) 0 = cML_w22GeometryArithmetic7045_107 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_107 : buildRInf 3 165 200 1 = rIL_w22GeometryArithmetic7045_107 := by decide +kernel
private theorem w22GeometryArithmetic7045_107_0 : pluckerChunk 83 24 24 10 107 3 12 cML_w22GeometryArithmetic7045_107 rIL_w22GeometryArithmetic7045_107 165 26 105 0 0 = (117441, 696406) := by decide +kernel
private theorem w22GeometryArithmetic7045_107_1 : pluckerChunk 83 24 24 10 107 3 12 cML_w22GeometryArithmetic7045_107 rIL_w22GeometryArithmetic7045_107 165 26 79 117441 696406 = (345196, 4795522) := by decide +kernel
private theorem w22GeometryArithmetic7045_107_2 : pluckerChunk 83 24 24 10 107 3 12 cML_w22GeometryArithmetic7045_107 rIL_w22GeometryArithmetic7045_107 165 26 53 345196 4795522 = (462677, 9800327) := by decide +kernel
private theorem w22GeometryArithmetic7045_107_3 : pluckerChunk 83 24 24 10 107 3 12 cML_w22GeometryArithmetic7045_107 rIL_w22GeometryArithmetic7045_107 165 26 27 462677 9800327 = (481904, 11023584) := by decide +kernel
private theorem w22GeometryArithmetic7045_107_4 : pluckerChunk 83 24 24 10 107 3 12 cML_w22GeometryArithmetic7045_107 rIL_w22GeometryArithmetic7045_107 165 26 1 481904 11023584 = (481904, 11023584) := by decide +kernel
private theorem w22GeometryArithmetic7045_107_5 : pluckerChunk 83 24 24 10 107 3 12 cML_w22GeometryArithmetic7045_107 rIL_w22GeometryArithmetic7045_107 165 1 0 481904 11023584 = (481904, 11023584) := by decide +kernel
theorem w22GeometryArithmetic7045_107 : pluckerUGFast 83 24 24 10 107 3 = (481904, 11023584) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_107 root_w22GeometryArithmetic7045_107 cm_w22GeometryArithmetic7045_107 rl_w22GeometryArithmetic7045_107
  rw [show 24 + 107 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_107_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_107_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_107_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_107_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_107_4]
  exact w22GeometryArithmetic7045_107_5

end Koala7000.MiddleBanks

end BundlePiece17

section BundlePiece18

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w22GeometryArithmetic7045_108 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w22GeometryArithmetic7045_108 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem cMF_w22GeometryArithmetic7045_108 : cFastB 24 24 10 107 24 24 = 165 := by decide +kernel
private theorem root_w22GeometryArithmetic7045_108 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w22GeometryArithmetic7045_108 : buildCMid 24 24 10 107 (nmin (83 + 1) 24) 0 = cML_w22GeometryArithmetic7045_108 := by decide +kernel
private theorem rl_w22GeometryArithmetic7045_108 : buildRInf 14 165 200 1 = rIL_w22GeometryArithmetic7045_108 := by decide +kernel
private theorem w22GeometryArithmetic7045_108_0 : pluckerChunk 83 24 24 10 107 14 12 cML_w22GeometryArithmetic7045_108 rIL_w22GeometryArithmetic7045_108 165 26 105 0 0 = (98615, 1674040) := by decide +kernel
private theorem w22GeometryArithmetic7045_108_1 : pluckerChunk 83 24 24 10 107 14 12 cML_w22GeometryArithmetic7045_108 rIL_w22GeometryArithmetic7045_108 165 26 79 98615 1674040 = (269682, 6962635) := by decide +kernel
private theorem w22GeometryArithmetic7045_108_2 : pluckerChunk 83 24 24 10 107 14 12 cML_w22GeometryArithmetic7045_108 rIL_w22GeometryArithmetic7045_108 165 26 53 269682 6962635 = (329619, 10242730) := by decide +kernel
private theorem w22GeometryArithmetic7045_108_3 : pluckerChunk 83 24 24 10 107 14 12 cML_w22GeometryArithmetic7045_108 rIL_w22GeometryArithmetic7045_108 165 26 27 329619 10242730 = (330270, 10292037) := by decide +kernel
private theorem w22GeometryArithmetic7045_108_4 : pluckerChunk 83 24 24 10 107 14 12 cML_w22GeometryArithmetic7045_108 rIL_w22GeometryArithmetic7045_108 165 26 1 330270 10292037 = (330270, 10292037) := by decide +kernel
private theorem w22GeometryArithmetic7045_108_5 : pluckerChunk 83 24 24 10 107 14 12 cML_w22GeometryArithmetic7045_108 rIL_w22GeometryArithmetic7045_108 165 1 0 330270 10292037 = (330270, 10292037) := by decide +kernel
theorem w22GeometryArithmetic7045_108 : pluckerUGFast 83 24 24 10 107 14 = (330270, 10292037) := by
  apply pluckerUGFast_of_chunk cMF_w22GeometryArithmetic7045_108 root_w22GeometryArithmetic7045_108 cm_w22GeometryArithmetic7045_108 rl_w22GeometryArithmetic7045_108
  rw [show 24 + 107 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_108_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_108_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_108_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_108_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w22GeometryArithmetic7045_108_4]
  exact w22GeometryArithmetic7045_108_5

end Koala7000.MiddleBanks

end BundlePiece18
