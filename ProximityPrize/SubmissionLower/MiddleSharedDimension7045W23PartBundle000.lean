import ProximityPrize.SubmissionLower.MiddleBanks7000Core

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w23GeometryArithmetic7045_0_0 : triRankChunk 196 87 87 42 70 197 0 = 796771 := by decide +kernel
private theorem w23GeometryArithmetic7045_0_1 : triRankChunk 196 87 87 42 70 127 796771 = 6404247 := by decide +kernel
private theorem w23GeometryArithmetic7045_0_2 : triRankChunk 196 87 87 42 70 57 6404247 = 20221811 := by decide +kernel
private theorem w23GeometryArithmetic7045_0_3 : triRankChunk 196 87 87 42 57 0 20221811 = 25107222 := by decide +kernel
theorem w23GeometryArithmetic7045_0 : triRankFastB 196 266 87 87 42 = 25107222 := by
  apply triRankFastB_of_chunk
  rw [show 266 + 1 = 70 + 197 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_0_0]
  rw [show 197 = 70 + 127 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_0_1]
  rw [show 127 = 70 + 57 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_0_2]
  exact w23GeometryArithmetic7045_0_3

private def cML_w23GeometryArithmetic7045_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1117, 1158, 1198, 1237, 1275, 1312, 1348, 1383, 1417, 1450, 1482, 1513, 1543, 1572, 1600, 1627, 1653, 1678, 1702, 1725, 1747, 1768, 1788, 1807, 1825, 1842, 1858, 1873, 1887, 1900, 1912, 1923, 1933, 1942, 1950, 1957, 1963, 1968, 1972, 1975, 1977]
private def rIL_w23GeometryArithmetic7045_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889, 1933, 1977]
private theorem cMF_w23GeometryArithmetic7045_1 : cFastB 87 87 42 353 87 87 = 1978 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_1 : Nat.sqrt 1978 = 44 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_1 : buildCMid 87 87 42 353 (nmin (266 + 1) 87) 0 = cML_w23GeometryArithmetic7045_1 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_1 : buildRInf 1 1978 200 1 = rIL_w23GeometryArithmetic7045_1 := by decide +kernel
private theorem w23GeometryArithmetic7045_1_0 : pluckerChunk 266 87 87 42 353 1 44 cML_w23GeometryArithmetic7045_1 rIL_w23GeometryArithmetic7045_1 1978 26 414 0 0 = (438942, 1678872) := by decide +kernel
private theorem w23GeometryArithmetic7045_1_1 : pluckerChunk 266 87 87 42 353 1 44 cML_w23GeometryArithmetic7045_1 rIL_w23GeometryArithmetic7045_1 1978 26 388 438942 1678872 = (3085794, 18562641) := by decide +kernel
private theorem w23GeometryArithmetic7045_1_2 : pluckerChunk 266 87 87 42 353 1 44 cML_w23GeometryArithmetic7045_1 rIL_w23GeometryArithmetic7045_1 1978 26 362 3085794 18562641 = (9630049, 79351605) := by decide +kernel
private theorem w23GeometryArithmetic7045_1_3 : pluckerChunk 266 87 87 42 353 1 44 cML_w23GeometryArithmetic7045_1 rIL_w23GeometryArithmetic7045_1 1978 26 336 9630049 79351605 = (20068070, 223383199) := by decide +kernel
private theorem w23GeometryArithmetic7045_1_4 : pluckerChunk 266 87 87 42 353 1 44 cML_w23GeometryArithmetic7045_1 rIL_w23GeometryArithmetic7045_1 1978 26 310 20068070 223383199 = (30208303, 490807696) := by decide +kernel
private theorem w23GeometryArithmetic7045_1_5 : pluckerChunk 266 87 87 42 353 1 44 cML_w23GeometryArithmetic7045_1 rIL_w23GeometryArithmetic7045_1 1978 26 284 30208303 490807696 = (39320471, 908996864) := by decide +kernel
private theorem w23GeometryArithmetic7045_1_6 : pluckerChunk 266 87 87 42 353 1 44 cML_w23GeometryArithmetic7045_1 rIL_w23GeometryArithmetic7045_1 1978 26 258 39320471 908996864 = (47158401, 1460680280) := by decide +kernel
private theorem w23GeometryArithmetic7045_1_7 : pluckerChunk 266 87 87 42 353 1 44 cML_w23GeometryArithmetic7045_1 rIL_w23GeometryArithmetic7045_1 1978 26 232 47158401 1460680280 = (53660689, 2086213019) := by decide +kernel
private theorem w23GeometryArithmetic7045_1_8 : pluckerChunk 266 87 87 42 353 1 44 cML_w23GeometryArithmetic7045_1 rIL_w23GeometryArithmetic7045_1 1978 26 206 53660689 2086213019 = (58825849, 2716251298) := by decide +kernel
private theorem w23GeometryArithmetic7045_1_9 : pluckerChunk 266 87 87 42 353 1 44 cML_w23GeometryArithmetic7045_1 rIL_w23GeometryArithmetic7045_1 1978 26 180 58825849 2716251298 = (62653881, 3281264461) := by decide +kernel
private theorem w23GeometryArithmetic7045_1_10 : pluckerChunk 266 87 87 42 353 1 44 cML_w23GeometryArithmetic7045_1 rIL_w23GeometryArithmetic7045_1 1978 26 154 62653881 3281264461 = (65150955, 3712881350) := by decide +kernel
private theorem w23GeometryArithmetic7045_1_11 : pluckerChunk 266 87 87 42 353 1 44 cML_w23GeometryArithmetic7045_1 rIL_w23GeometryArithmetic7045_1 1978 26 128 65150955 3712881350 = (66425176, 3964714909) := by decide +kernel
private theorem w23GeometryArithmetic7045_1_12 : pluckerChunk 266 87 87 42 353 1 44 cML_w23GeometryArithmetic7045_1 rIL_w23GeometryArithmetic7045_1 1978 26 102 66425176 3964714909 = (66801669, 4048498165) := by decide +kernel
private theorem w23GeometryArithmetic7045_1_13 : pluckerChunk 266 87 87 42 353 1 44 cML_w23GeometryArithmetic7045_1 rIL_w23GeometryArithmetic7045_1 1978 26 76 66801669 4048498165 = (66817356, 4052382374) := by decide +kernel
private theorem w23GeometryArithmetic7045_1_14 : pluckerChunk 266 87 87 42 353 1 44 cML_w23GeometryArithmetic7045_1 rIL_w23GeometryArithmetic7045_1 1978 26 50 66817356 4052382374 = (66817356, 4052382374) := by decide +kernel
private theorem w23GeometryArithmetic7045_1_15 : pluckerChunk 266 87 87 42 353 1 44 cML_w23GeometryArithmetic7045_1 rIL_w23GeometryArithmetic7045_1 1978 26 24 66817356 4052382374 = (66817356, 4052382374) := by decide +kernel
private theorem w23GeometryArithmetic7045_1_16 : pluckerChunk 266 87 87 42 353 1 44 cML_w23GeometryArithmetic7045_1 rIL_w23GeometryArithmetic7045_1 1978 24 0 66817356 4052382374 = (66817356, 4052382374) := by decide +kernel
theorem w23GeometryArithmetic7045_1 : pluckerUGFast 266 87 87 42 353 1 = (66817356, 4052382374) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_1 root_w23GeometryArithmetic7045_1 cm_w23GeometryArithmetic7045_1 rl_w23GeometryArithmetic7045_1
  rw [show 87 + 353 = 26 + 414 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_1_0]
  rw [show 414 = 26 + 388 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_1_1]
  rw [show 388 = 26 + 362 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_1_2]
  rw [show 362 = 26 + 336 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_1_3]
  rw [show 336 = 26 + 310 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_1_4]
  rw [show 310 = 26 + 284 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_1_5]
  rw [show 284 = 26 + 258 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_1_6]
  rw [show 258 = 26 + 232 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_1_7]
  rw [show 232 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_1_8]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_1_9]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_1_10]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_1_11]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_1_12]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_1_13]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_1_14]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_1_15]
  exact w23GeometryArithmetic7045_1_16

private theorem w23GeometryArithmetic7045_2_0 : triRankChunk 196 86 86 41 70 198 0 = 729023 := by decide +kernel
private theorem w23GeometryArithmetic7045_2_1 : triRankChunk 196 86 86 41 70 128 729023 = 6086734 := by decide +kernel
private theorem w23GeometryArithmetic7045_2_2 : triRankChunk 196 86 86 41 70 58 6086734 = 19553173 := by decide +kernel
private theorem w23GeometryArithmetic7045_2_3 : triRankChunk 196 86 86 41 58 0 19553173 = 24629307 := by decide +kernel
theorem w23GeometryArithmetic7045_2 : triRankFastB 196 267 86 86 41 = 24629307 := by
  apply triRankFastB_of_chunk
  rw [show 267 + 1 = 70 + 198 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_2_0]
  rw [show 198 = 70 + 128 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_2_1]
  rw [show 128 = 70 + 58 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_2_2]
  exact w23GeometryArithmetic7045_2_3

private def cML_w23GeometryArithmetic7045_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1112, 1152, 1191, 1229, 1266, 1302, 1337, 1371, 1404, 1436, 1467, 1497, 1526, 1554, 1581, 1607, 1632, 1656, 1679, 1701, 1722, 1742, 1761, 1779, 1796, 1812, 1827, 1841, 1854, 1866, 1877, 1887, 1896, 1904, 1911, 1917, 1922, 1926, 1929, 1931]
private def rIL_w23GeometryArithmetic7045_3 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889]
private theorem cMF_w23GeometryArithmetic7045_3 : cFastB 86 86 41 353 86 86 = 1932 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_3 : Nat.sqrt 1932 = 43 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_3 : buildCMid 86 86 41 353 (nmin (267 + 1) 86) 0 = cML_w23GeometryArithmetic7045_3 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_3 : buildRInf 1 1932 200 1 = rIL_w23GeometryArithmetic7045_3 := by decide +kernel
private theorem w23GeometryArithmetic7045_3_0 : pluckerChunk 267 86 86 41 353 1 43 cML_w23GeometryArithmetic7045_3 rIL_w23GeometryArithmetic7045_3 1932 26 413 0 0 = (440671, 1685466) := by decide +kernel
private theorem w23GeometryArithmetic7045_3_1 : pluckerChunk 267 86 86 41 353 1 43 cML_w23GeometryArithmetic7045_3 rIL_w23GeometryArithmetic7045_3 1932 26 387 440671 1685466 = (3098547, 18638772) := by decide +kernel
private theorem w23GeometryArithmetic7045_3_2 : pluckerChunk 267 86 86 41 353 1 43 cML_w23GeometryArithmetic7045_3 rIL_w23GeometryArithmetic7045_3 1932 26 361 3098547 18638772 = (9671909, 79692036) := by decide +kernel
private theorem w23GeometryArithmetic7045_3_3 : pluckerChunk 267 86 86 41 353 1 43 cML_w23GeometryArithmetic7045_3 rIL_w23GeometryArithmetic7045_3 1932 26 335 9671909 79692036 = (19998956, 224301946) := by decide +kernel
private theorem w23GeometryArithmetic7045_3_4 : pluckerChunk 267 86 86 41 353 1 43 cML_w23GeometryArithmetic7045_3 rIL_w23GeometryArithmetic7045_3 1932 26 309 19998956 224301946 = (29947273, 492633974) := by decide +kernel
private theorem w23GeometryArithmetic7045_3_5 : pluckerChunk 267 86 86 41 353 1 43 cML_w23GeometryArithmetic7045_3 rIL_w23GeometryArithmetic7045_3 1932 26 283 29947273 492633974 = (38872527, 911063941) := by decide +kernel
private theorem w23GeometryArithmetic7045_3_6 : pluckerChunk 267 86 86 41 353 1 43 cML_w23GeometryArithmetic7045_3 rIL_w23GeometryArithmetic7045_3 1932 26 257 38872527 911063941 = (46544226, 1460171012) := by decide +kernel
private theorem w23GeometryArithmetic7045_3_7 : pluckerChunk 267 86 86 41 353 1 43 cML_w23GeometryArithmetic7045_3 rIL_w23GeometryArithmetic7045_3 1932 26 231 46544226 1460171012 = (52910768, 2080327458) := by decide +kernel
private theorem w23GeometryArithmetic7045_3_8 : pluckerChunk 267 86 86 41 353 1 43 cML_w23GeometryArithmetic7045_3 rIL_w23GeometryArithmetic7045_3 1932 26 205 52910768 2080327458 = (57971278, 2703730056) := by decide +kernel
private theorem w23GeometryArithmetic7045_3_9 : pluckerChunk 267 86 86 41 353 1 43 cML_w23GeometryArithmetic7045_3 rIL_w23GeometryArithmetic7045_3 1932 26 179 57971278 2703730056 = (61725756, 3262465142) := by decide +kernel
private theorem w23GeometryArithmetic7045_3_10 : pluckerChunk 267 86 86 41 353 1 43 cML_w23GeometryArithmetic7045_3 rIL_w23GeometryArithmetic7045_3 1932 26 153 61725756 3262465142 = (64179357, 3689593095) := by decide +kernel
private theorem w23GeometryArithmetic7045_3_11 : pluckerChunk 267 86 86 41 353 1 43 cML_w23GeometryArithmetic7045_3 rIL_w23GeometryArithmetic7045_3 1932 26 127 64179357 3689593095 = (65433272, 3938957585) := by decide +kernel
private theorem w23GeometryArithmetic7045_3_12 : pluckerChunk 267 86 86 41 353 1 43 cML_w23GeometryArithmetic7045_3 rIL_w23GeometryArithmetic7045_3 1932 26 101 65433272 3938957585 = (65803824, 4021858366) := by decide +kernel
private theorem w23GeometryArithmetic7045_3_13 : pluckerChunk 267 86 86 41 353 1 43 cML_w23GeometryArithmetic7045_3 rIL_w23GeometryArithmetic7045_3 1932 26 75 65803824 4021858366 = (65819181, 4025677971) := by decide +kernel
private theorem w23GeometryArithmetic7045_3_14 : pluckerChunk 267 86 86 41 353 1 43 cML_w23GeometryArithmetic7045_3 rIL_w23GeometryArithmetic7045_3 1932 26 49 65819181 4025677971 = (65819181, 4025677971) := by decide +kernel
private theorem w23GeometryArithmetic7045_3_15 : pluckerChunk 267 86 86 41 353 1 43 cML_w23GeometryArithmetic7045_3 rIL_w23GeometryArithmetic7045_3 1932 26 23 65819181 4025677971 = (65819181, 4025677971) := by decide +kernel
private theorem w23GeometryArithmetic7045_3_16 : pluckerChunk 267 86 86 41 353 1 43 cML_w23GeometryArithmetic7045_3 rIL_w23GeometryArithmetic7045_3 1932 23 0 65819181 4025677971 = (65819181, 4025677971) := by decide +kernel
theorem w23GeometryArithmetic7045_3 : pluckerUGFast 267 86 86 41 353 1 = (65819181, 4025677971) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_3 root_w23GeometryArithmetic7045_3 cm_w23GeometryArithmetic7045_3 rl_w23GeometryArithmetic7045_3
  rw [show 86 + 353 = 26 + 413 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_3_0]
  rw [show 413 = 26 + 387 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_3_1]
  rw [show 387 = 26 + 361 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_3_2]
  rw [show 361 = 26 + 335 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_3_3]
  rw [show 335 = 26 + 309 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_3_4]
  rw [show 309 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_3_5]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_3_6]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_3_7]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_3_8]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_3_9]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_3_10]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_3_11]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_3_12]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_3_13]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_3_14]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_3_15]
  exact w23GeometryArithmetic7045_3_16

private theorem w23GeometryArithmetic7045_4_0 : triRankChunk 317 140 140 67 70 363 0 = 1189716 := by decide +kernel
private theorem w23GeometryArithmetic7045_4_1 : triRankChunk 317 140 140 67 70 293 1189716 = 9490499 := by decide +kernel
private theorem w23GeometryArithmetic7045_4_2 : triRankChunk 317 140 140 67 70 223 9490499 = 32955210 := by decide +kernel
private theorem w23GeometryArithmetic7045_4_3 : triRankChunk 317 140 140 67 70 153 32955210 = 78640790 := by decide +kernel
private theorem w23GeometryArithmetic7045_4_4 : triRankChunk 317 140 140 67 70 83 78640790 = 141760690 := by decide +kernel
private theorem w23GeometryArithmetic7045_4_5 : triRankChunk 317 140 140 67 70 13 141760690 = 166655000 := by decide +kernel
private theorem w23GeometryArithmetic7045_4_6 : triRankChunk 317 140 140 67 13 0 166655000 = 166795140 := by decide +kernel
theorem w23GeometryArithmetic7045_4 : triRankFastB 317 432 140 140 67 = 166795140 := by
  apply triRankFastB_of_chunk
  rw [show 432 + 1 = 70 + 363 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_4_0]
  rw [show 363 = 70 + 293 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_4_1]
  rw [show 293 = 70 + 223 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_4_2]
  rw [show 223 = 70 + 153 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_4_3]
  rw [show 153 = 70 + 83 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_4_4]
  rw [show 83 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_4_5]
  exact w23GeometryArithmetic7045_4_6

private def cML_w23GeometryArithmetic7045_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2414, 2482, 2550, 2618, 2686, 2754, 2821, 2887, 2952, 3016, 3079, 3141, 3202, 3262, 3321, 3379, 3436, 3492, 3547, 3601, 3654, 3706, 3757, 3807, 3856, 3904, 3951, 3997, 4042, 4086, 4129, 4171, 4212, 4252, 4291, 4329, 4366, 4402, 4437, 4471, 4504, 4536, 4567, 4597, 4626, 4654, 4681, 4707, 4732, 4756, 4779, 4801, 4822, 4842, 4861, 4879, 4896, 4912, 4927, 4941, 4954, 4966, 4977, 4987, 4996, 5004, 5011, 5017, 5022, 5026, 5029, 5031]
private def rIL_w23GeometryArithmetic7045_5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193, 2241, 2289, 2338, 2387, 2437, 2487, 2538, 2589, 2641, 2693, 2746, 2799, 2853, 2907, 2962, 3017, 3073, 3129, 3186, 3243, 3301, 3359, 3418, 3477, 3537, 3597, 3658, 3719, 3781, 3843, 3906, 3969, 4033, 4097, 4162, 4227, 4293, 4359, 4426, 4493, 4561, 4629, 4698, 4767, 4837, 4907, 4978]
private theorem cMF_w23GeometryArithmetic7045_5 : cFastB 140 140 67 572 140 140 = 5032 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_5 : Nat.sqrt 5032 = 70 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_5 : buildCMid 140 140 67 572 (nmin (432 + 1) 140) 0 = cML_w23GeometryArithmetic7045_5 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_5 : buildRInf 6 5032 200 1 = rIL_w23GeometryArithmetic7045_5 := by decide +kernel
private theorem w23GeometryArithmetic7045_5_0 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 686 0 0 = (717311, 6327061) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_1 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 660 717311 6327061 = (5139027, 56514867) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_2 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 634 5139027 56514867 = (16369509, 216008541) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_3 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 608 16369509 216008541 = (37094223, 571714233) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_4 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 582 37094223 571714233 = (69579741, 1227928217) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_5 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 556 69579741 1227928217 = (112760445, 2299418533) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_6 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 530 112760445 2299418533 = (155421060, 3889967918) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_7 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 504 155421060 3889967918 = (195778332, 6089999874) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_8 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 478 195778332 6089999874 = (233284684, 8938842244) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_9 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 452 233284684 8938842244 = (267571056, 12379309210) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_10 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 426 267571056 12379309210 = (298477745, 16275892459) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_11 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 400 298477745 16275892459 = (325982807, 20456388051) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_12 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 374 325982807 20456388051 = (350086237, 24743912019) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_13 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 348 350086237 24743912019 = (370788035, 28961579499) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_14 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 322 370788035 28961579499 = (388088201, 32932505627) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_15 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 296 388088201 32932505627 = (401986735, 36479805539) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_16 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 270 401986735 36479805539 = (412487403, 39427709101) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_17 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 244 412487403 39427709101 = (419707343, 41637082181) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_18 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 218 419707343 41637082181 = (424013216, 43063869014) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_19 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 192 424013216 43063869014 = (426002606, 43775150464) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_20 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 166 426002606 43775150464 = (426501585, 43967492375) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_21 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 140 426501585 43967492375 = (426512405, 43971981447) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_22 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 114 426512405 43971981447 = (426512405, 43971981447) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_23 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 88 426512405 43971981447 = (426512405, 43971981447) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_24 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 62 426512405 43971981447 = (426512405, 43971981447) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_25 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 36 426512405 43971981447 = (426512405, 43971981447) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_26 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 26 10 426512405 43971981447 = (426512405, 43971981447) := by decide +kernel
private theorem w23GeometryArithmetic7045_5_27 : pluckerChunk 432 140 140 67 572 6 70 cML_w23GeometryArithmetic7045_5 rIL_w23GeometryArithmetic7045_5 5032 10 0 426512405 43971981447 = (426512405, 43971981447) := by decide +kernel
theorem w23GeometryArithmetic7045_5 : pluckerUGFast 432 140 140 67 572 6 = (426512405, 43971981447) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_5 root_w23GeometryArithmetic7045_5 cm_w23GeometryArithmetic7045_5 rl_w23GeometryArithmetic7045_5
  rw [show 140 + 572 = 26 + 686 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_0]
  rw [show 686 = 26 + 660 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_1]
  rw [show 660 = 26 + 634 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_2]
  rw [show 634 = 26 + 608 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_3]
  rw [show 608 = 26 + 582 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_4]
  rw [show 582 = 26 + 556 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_5]
  rw [show 556 = 26 + 530 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_6]
  rw [show 530 = 26 + 504 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_7]
  rw [show 504 = 26 + 478 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_8]
  rw [show 478 = 26 + 452 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_9]
  rw [show 452 = 26 + 426 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_10]
  rw [show 426 = 26 + 400 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_11]
  rw [show 400 = 26 + 374 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_12]
  rw [show 374 = 26 + 348 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_13]
  rw [show 348 = 26 + 322 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_14]
  rw [show 322 = 26 + 296 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_15]
  rw [show 296 = 26 + 270 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_16]
  rw [show 270 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_17]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_18]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_19]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_20]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_21]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_22]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_23]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_24]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_25]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_5_26]
  exact w23GeometryArithmetic7045_5_27

end Koala7000.MiddleBanks

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w23GeometryArithmetic7045_6_0 : triRankChunk 357 162 162 77 70 415 0 = 1754299 := by decide +kernel
private theorem w23GeometryArithmetic7045_6_1 : triRankChunk 357 162 162 77 70 345 1754299 = 12310676 := by decide +kernel
private theorem w23GeometryArithmetic7045_6_2 : triRankChunk 357 162 162 77 70 275 12310676 = 40975740 := by decide +kernel
private theorem w23GeometryArithmetic7045_6_3 : triRankChunk 357 162 162 77 70 205 40975740 = 96760979 := by decide +kernel
private theorem w23GeometryArithmetic7045_6_4 : triRankChunk 357 162 162 77 70 135 96760979 = 184016273 := by decide +kernel
private theorem w23GeometryArithmetic7045_6_5 : triRankChunk 357 162 162 77 70 65 184016273 = 264145050 := by decide +kernel
private theorem w23GeometryArithmetic7045_6_6 : triRankChunk 357 162 162 77 65 0 264145050 = 278947695 := by decide +kernel
theorem w23GeometryArithmetic7045_6 : triRankFastB 357 484 162 162 77 = 278947695 := by
  apply triRankFastB_of_chunk
  rw [show 484 + 1 = 70 + 415 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_6_0]
  rw [show 415 = 70 + 345 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_6_1]
  rw [show 345 = 70 + 275 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_6_2]
  rw [show 275 = 70 + 205 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_6_3]
  rw [show 205 = 70 + 135 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_6_4]
  rw [show 135 = 70 + 65 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_6_5]
  exact w23GeometryArithmetic7045_6_6

private def cML_w23GeometryArithmetic7045_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3159, 3237, 3315, 3393, 3471, 3549, 3627, 3705, 3782, 3858, 3933, 4007, 4080, 4152, 4223, 4293, 4362, 4430, 4497, 4563, 4628, 4692, 4755, 4817, 4878, 4938, 4997, 5055, 5112, 5168, 5223, 5277, 5330, 5382, 5433, 5483, 5532, 5580, 5627, 5673, 5718, 5762, 5805, 5847, 5888, 5928, 5967, 6005, 6042, 6078, 6113, 6147, 6180, 6212, 6243, 6273, 6302, 6330, 6357, 6383, 6408, 6432, 6455, 6477, 6498, 6518, 6537, 6555, 6572, 6588, 6603, 6617, 6630, 6642, 6653, 6663, 6672, 6680, 6687, 6693, 6698, 6702, 6705, 6707]
private def rIL_w23GeometryArithmetic7045_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314, 4381, 4448, 4516, 4584, 4653, 4722, 4792, 4862, 4933, 5004, 5076, 5148, 5221, 5294, 5368, 5442, 5517, 5592, 5668, 5744, 5821, 5898, 5976, 6054, 6133, 6212, 6292, 6372, 6453, 6534, 6616, 6698]
private theorem cMF_w23GeometryArithmetic7045_7 : cFastB 162 162 77 646 162 162 = 6708 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_7 : Nat.sqrt 6708 = 81 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_7 : buildCMid 162 162 77 646 (nmin (484 + 1) 162) 0 = cML_w23GeometryArithmetic7045_7 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_7 : buildRInf 8 6708 200 1 = rIL_w23GeometryArithmetic7045_7 := by decide +kernel
private theorem w23GeometryArithmetic7045_7_0 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 782 0 0 = (803761, 8696533) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_1 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 756 803761 8696533 = (5776677, 75063021) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_2 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 730 5776677 75063021 = (18462509, 280420109) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_3 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 704 18462509 280420109 = (41986123, 730519829) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_4 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 678 41986123 730519829 = (79053491, 1551474649) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_5 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 652 79053491 1551474649 = (131951690, 2885687407) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_6 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 626 131951690 2885687407 = (196607616, 4880100300) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_7 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 600 196607616 4880100300 = (259427945, 7659919645) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_8 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 574 259427945 7659919645 = (319171042, 11335186479) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_9 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 548 319171042 11335186479 = (375192085, 15956901395) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_10 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 522 375192085 15956901395 = (427017879, 21465676792) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_11 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 496 427017879 21465676792 = (474389155, 27704328587) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_12 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 470 474389155 27704328587 = (517228237, 34456026761) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_13 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 444 517228237 34456026761 = (555532711, 41485475759) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_14 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 418 555532711 41485475759 = (589302577, 48556875965) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_15 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 392 589302577 48556875965 = (618537835, 55434427763) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_16 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 366 618537835 55434427763 = (643238485, 61882331537) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_17 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 340 643238485 61882331537 = (663404527, 67664787671) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_18 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 314 663404527 67664787671 = (679042192, 72548034065) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_19 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 288 679042192 72548034065 = (690300998, 76349284695) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_20 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 262 690300998 76349284695 = (697599965, 78999177787) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_21 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 236 697599965 78999177787 = (701589405, 80551546995) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_22 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 210 701589405 80551546995 = (703148118, 81201345613) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_23 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 184 703148118 81201345613 = (703383392, 81306283398) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_24 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 158 703383392 81306283398 = (703383392, 81306283398) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_25 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 132 703383392 81306283398 = (703383392, 81306283398) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_26 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 106 703383392 81306283398 = (703383392, 81306283398) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_27 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 80 703383392 81306283398 = (703383392, 81306283398) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_28 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 54 703383392 81306283398 = (703383392, 81306283398) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_29 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 28 703383392 81306283398 = (703383392, 81306283398) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_30 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 26 2 703383392 81306283398 = (703383392, 81306283398) := by decide +kernel
private theorem w23GeometryArithmetic7045_7_31 : pluckerChunk 484 162 162 77 646 8 81 cML_w23GeometryArithmetic7045_7 rIL_w23GeometryArithmetic7045_7 6708 2 0 703383392 81306283398 = (703383392, 81306283398) := by decide +kernel
theorem w23GeometryArithmetic7045_7 : pluckerUGFast 484 162 162 77 646 8 = (703383392, 81306283398) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_7 root_w23GeometryArithmetic7045_7 cm_w23GeometryArithmetic7045_7 rl_w23GeometryArithmetic7045_7
  rw [show 162 + 646 = 26 + 782 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_0]
  rw [show 782 = 26 + 756 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_1]
  rw [show 756 = 26 + 730 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_2]
  rw [show 730 = 26 + 704 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_3]
  rw [show 704 = 26 + 678 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_4]
  rw [show 678 = 26 + 652 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_5]
  rw [show 652 = 26 + 626 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_6]
  rw [show 626 = 26 + 600 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_7]
  rw [show 600 = 26 + 574 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_8]
  rw [show 574 = 26 + 548 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_9]
  rw [show 548 = 26 + 522 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_10]
  rw [show 522 = 26 + 496 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_11]
  rw [show 496 = 26 + 470 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_12]
  rw [show 470 = 26 + 444 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_13]
  rw [show 444 = 26 + 418 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_14]
  rw [show 418 = 26 + 392 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_15]
  rw [show 392 = 26 + 366 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_16]
  rw [show 366 = 26 + 340 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_17]
  rw [show 340 = 26 + 314 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_18]
  rw [show 314 = 26 + 288 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_19]
  rw [show 288 = 26 + 262 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_20]
  rw [show 262 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_21]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_22]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_23]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_24]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_25]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_26]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_27]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_28]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_29]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_7_30]
  exact w23GeometryArithmetic7045_7_31

private theorem w23GeometryArithmetic7045_8_0 : triRankChunk 373 166 166 78 70 438 0 = 1571705 := by decide +kernel
private theorem w23GeometryArithmetic7045_8_1 : triRankChunk 373 166 166 78 70 368 1571705 = 11628255 := by decide +kernel
private theorem w23GeometryArithmetic7045_8_2 : triRankChunk 373 166 166 78 70 298 11628255 = 39665350 := by decide +kernel
private theorem w23GeometryArithmetic7045_8_3 : triRankChunk 373 166 166 78 70 228 39665350 = 95062310 := by decide +kernel
private theorem w23GeometryArithmetic7045_8_4 : triRankChunk 373 166 166 78 70 158 95062310 = 183876919 := by decide +kernel
private theorem w23GeometryArithmetic7045_8_5 : triRankChunk 373 166 166 78 70 88 183876919 = 285357074 := by decide +kernel
private theorem w23GeometryArithmetic7045_8_6 : triRankChunk 373 166 166 78 70 18 285357074 = 321053339 := by decide +kernel
private theorem w23GeometryArithmetic7045_8_7 : triRankChunk 373 166 166 78 18 0 321053339 = 321464024 := by decide +kernel
theorem w23GeometryArithmetic7045_8 : triRankFastB 373 507 166 166 78 = 321464024 := by
  apply triRankFastB_of_chunk
  rw [show 507 + 1 = 70 + 438 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_8_0]
  rw [show 438 = 70 + 368 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_8_1]
  rw [show 368 = 70 + 298 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_8_2]
  rw [show 298 = 70 + 228 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_8_3]
  rw [show 228 = 70 + 158 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_8_4]
  rw [show 158 = 70 + 88 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_8_5]
  rw [show 88 = 70 + 18 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_8_6]
  exact w23GeometryArithmetic7045_8_7

private def cML_w23GeometryArithmetic7045_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3239, 3318, 3397, 3476, 3555, 3634, 3713, 3792, 3871, 3950, 4028, 4105, 4181, 4256, 4330, 4403, 4475, 4546, 4616, 4685, 4753, 4820, 4886, 4951, 5015, 5078, 5140, 5201, 5261, 5320, 5378, 5435, 5491, 5546, 5600, 5653, 5705, 5756, 5806, 5855, 5903, 5950, 5996, 6041, 6085, 6128, 6170, 6211, 6251, 6290, 6328, 6365, 6401, 6436, 6470, 6503, 6535, 6566, 6596, 6625, 6653, 6680, 6706, 6731, 6755, 6778, 6800, 6821, 6841, 6860, 6878, 6895, 6911, 6926, 6940, 6953, 6965, 6976, 6986, 6995, 7003, 7010, 7016, 7021, 7025, 7028, 7030]
private def rIL_w23GeometryArithmetic7045_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489, 4557, 4626, 4695, 4765, 4835, 4906, 4977, 5049, 5121, 5194, 5267, 5341, 5415, 5490, 5565, 5641, 5717, 5794, 5871, 5949, 6027, 6106, 6185, 6265, 6345, 6426, 6507, 6589, 6671, 6754, 6837, 6921, 7005]
private theorem cMF_w23GeometryArithmetic7045_9 : cFastB 166 166 78 673 166 166 = 7031 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_9 : Nat.sqrt 7031 = 83 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_9 : buildCMid 166 166 78 673 (nmin (507 + 1) 166) 0 = cML_w23GeometryArithmetic7045_9 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_9 : buildRInf 9 7031 200 1 = rIL_w23GeometryArithmetic7045_9 := by decide +kernel
private theorem w23GeometryArithmetic7045_9_0 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 813 0 0 = (841799, 9949666) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_1 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 787 841799 9949666 = (6057243, 84759108) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_2 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 761 6057243 84759108 = (19383429, 313739460) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_3 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 735 19383429 313739460 = (44138559, 811889934) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_4 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 709 44138559 811889934 = (83221941, 1715826848) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_5 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 683 83221941 1715826848 = (139113988, 3179713581) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_6 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 657 139113988 3179713581 = (209738700, 5365920958) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_7 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 631 209738700 5365920958 = (279539405, 8413881001) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_8 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 605 279539405 8413881001 = (346191646, 12448944586) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_9 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 579 346191646 12448944586 = (409027719, 17542669942) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_10 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 553 409027719 17542669942 = (467532852, 23655866020) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_11 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 527 467532852 23655866020 = (521405189, 30642204849) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_12 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 501 521405189 30642204849 = (570531760, 38285031443) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_13 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 475 570531760 38285031443 = (614905375, 46338856573) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_14 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 449 614905375 46338856573 = (654526034, 54556526527) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_15 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 423 654526034 54556526527 = (689393737, 62690887593) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_16 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 397 689393737 62690887593 = (719508484, 70494786059) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_17 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 371 719508484 70494786059 = (744870275, 77721068213) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_18 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 345 744870275 77721068213 = (765479110, 84122580343) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_19 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 319 765479110 84122580343 = (781348629, 89456955585) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_20 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 293 781348629 89456955585 = (792678298, 93552763642) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_21 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 267 792678298 93552763642 = (799941320, 96363787597) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_22 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 241 799941320 96363787597 = (803840735, 97975462650) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_23 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 215 803840735 97975462650 = (805308071, 98623174500) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_24 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 189 805308071 98623174500 = (805503285, 98715067700) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_25 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 163 805503285 98715067700 = (805503285, 98715067700) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_26 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 137 805503285 98715067700 = (805503285, 98715067700) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_27 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 111 805503285 98715067700 = (805503285, 98715067700) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_28 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 85 805503285 98715067700 = (805503285, 98715067700) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_29 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 59 805503285 98715067700 = (805503285, 98715067700) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_30 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 33 805503285 98715067700 = (805503285, 98715067700) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_31 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 26 7 805503285 98715067700 = (805503285, 98715067700) := by decide +kernel
private theorem w23GeometryArithmetic7045_9_32 : pluckerChunk 507 166 166 78 673 9 83 cML_w23GeometryArithmetic7045_9 rIL_w23GeometryArithmetic7045_9 7031 7 0 805503285 98715067700 = (805503285, 98715067700) := by decide +kernel
theorem w23GeometryArithmetic7045_9 : pluckerUGFast 507 166 166 78 673 9 = (805503285, 98715067700) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_9 root_w23GeometryArithmetic7045_9 cm_w23GeometryArithmetic7045_9 rl_w23GeometryArithmetic7045_9
  rw [show 166 + 673 = 26 + 813 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_0]
  rw [show 813 = 26 + 787 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_1]
  rw [show 787 = 26 + 761 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_2]
  rw [show 761 = 26 + 735 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_3]
  rw [show 735 = 26 + 709 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_4]
  rw [show 709 = 26 + 683 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_5]
  rw [show 683 = 26 + 657 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_6]
  rw [show 657 = 26 + 631 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_7]
  rw [show 631 = 26 + 605 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_8]
  rw [show 605 = 26 + 579 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_9]
  rw [show 579 = 26 + 553 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_10]
  rw [show 553 = 26 + 527 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_11]
  rw [show 527 = 26 + 501 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_12]
  rw [show 501 = 26 + 475 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_13]
  rw [show 475 = 26 + 449 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_14]
  rw [show 449 = 26 + 423 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_15]
  rw [show 423 = 26 + 397 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_16]
  rw [show 397 = 26 + 371 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_17]
  rw [show 371 = 26 + 345 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_18]
  rw [show 345 = 26 + 319 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_19]
  rw [show 319 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_20]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_21]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_22]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_23]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_24]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_25]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_26]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_27]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_28]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_29]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_30]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_9_31]
  exact w23GeometryArithmetic7045_9_32

private theorem w23GeometryArithmetic7045_10_0 : triRankChunk 389 174 174 82 70 459 0 = 1758058 := by decide +kernel
private theorem w23GeometryArithmetic7045_10_1 : triRankChunk 389 174 174 82 70 389 1758058 = 12554535 := by decide +kernel
private theorem w23GeometryArithmetic7045_10_2 : triRankChunk 389 174 174 82 70 319 12554535 = 42334429 := by decide +kernel
private theorem w23GeometryArithmetic7045_10_3 : triRankChunk 389 174 174 82 70 249 42334429 = 101034244 := by decide +kernel
private theorem w23GeometryArithmetic7045_10_4 : triRankChunk 389 174 174 82 70 179 101034244 = 195884104 := by decide +kernel
private theorem w23GeometryArithmetic7045_10_5 : triRankChunk 389 174 174 82 70 109 195884104 = 315888199 := by decide +kernel
private theorem w23GeometryArithmetic7045_10_6 : triRankChunk 389 174 174 82 70 39 315888199 = 379190902 := by decide +kernel
private theorem w23GeometryArithmetic7045_10_7 : triRankChunk 389 174 174 82 39 0 379190902 = 383033832 := by decide +kernel
theorem w23GeometryArithmetic7045_10 : triRankFastB 389 528 174 174 82 = 383033832 := by
  apply triRankFastB_of_chunk
  rw [show 528 + 1 = 70 + 459 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_10_0]
  rw [show 459 = 70 + 389 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_10_1]
  rw [show 389 = 70 + 319 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_10_2]
  rw [show 319 = 70 + 249 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_10_3]
  rw [show 249 = 70 + 179 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_10_4]
  rw [show 179 = 70 + 109 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_10_5]
  rw [show 109 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_10_6]
  exact w23GeometryArithmetic7045_10_7

private def cML_w23GeometryArithmetic7045_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3240, 3321, 3403, 3486, 3569, 3652, 3735, 3818, 3901, 3984, 4067, 4150, 4233, 4316, 4398, 4479, 4559, 4638, 4716, 4793, 4869, 4944, 5018, 5091, 5163, 5234, 5304, 5373, 5441, 5508, 5574, 5639, 5703, 5766, 5828, 5889, 5949, 6008, 6066, 6123, 6179, 6234, 6288, 6341, 6393, 6444, 6494, 6543, 6591, 6638, 6684, 6729, 6773, 6816, 6858, 6899, 6939, 6978, 7016, 7053, 7089, 7124, 7158, 7191, 7223, 7254, 7284, 7313, 7341, 7368, 7394, 7419, 7443, 7466, 7488, 7509, 7529, 7548, 7566, 7583, 7599, 7614, 7628, 7641, 7653, 7664, 7674, 7683, 7691, 7698, 7704, 7709, 7713, 7716, 7718]
private def rIL_w23GeometryArithmetic7045_11 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371, 2420, 2470, 2520, 2571, 2622, 2674, 2726, 2779, 2832, 2886, 2940, 2995, 3050, 3106, 3162, 3219, 3276, 3334, 3392, 3451, 3510, 3570, 3630, 3691, 3752, 3814, 3876, 3939, 4002, 4066, 4130, 4195, 4260, 4326, 4392, 4459, 4526, 4594, 4662, 4731, 4800, 4870, 4940, 5011, 5082, 5154, 5226, 5299, 5372, 5446, 5520, 5595, 5670, 5746, 5822, 5899, 5976, 6054, 6132, 6211, 6290, 6370, 6450, 6531, 6612, 6694, 6776, 6859, 6942, 7026, 7110, 7195, 7280, 7366, 7452, 7539, 7626, 7714]
private theorem cMF_w23GeometryArithmetic7045_11 : cFastB 174 174 82 702 174 174 = 7719 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_11 : Nat.sqrt 7719 = 87 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_11 : buildCMid 174 174 82 702 (nmin (528 + 1) 174) 0 = cML_w23GeometryArithmetic7045_11 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_11 : buildRInf 4 7719 200 1 = rIL_w23GeometryArithmetic7045_11 := by decide +kernel
private theorem w23GeometryArithmetic7045_11_0 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 850 0 0 = (886753, 6046977) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_1 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 824 886753 6046977 = (6388821, 57447033) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_2 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 798 6388821 57447033 = (20471789, 228938601) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_3 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 772 20471789 228938601 = (46682347, 625022905) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_4 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 746 46682347 625022905 = (88148291, 1375892957) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_5 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 720 88148291 1375892957 = (147578522, 2633363543) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_6 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 694 147578522 2633363543 = (226154162, 4565916954) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_7 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 668 226154162 4565916954 = (308225775, 7334885289) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_8 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 642 308225775 7334885289 = (387499856, 11092724966) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_9 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 616 387499856 11092724966 = (463287727, 15972637736) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_10 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 590 463287727 15972637736 = (534884096, 22051054033) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_11 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 564 534884096 22051054033 = (601730980, 29289390929) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_12 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 538 601730980 29289390929 = (663493995, 37531849277) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_13 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 512 663493995 37531849277 = (720049650, 46541923116) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_14 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 486 720049650 46541923116 = (771387261, 56050846423) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_15 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 460 771387261 56050846423 = (817506828, 65787280910) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_16 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 434 817506828 65787280910 = (858408351, 75479888289) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_17 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 408 858408351 75479888289 = (894091830, 84857330272) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_18 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 382 894091830 84857330272 = (924557265, 93648268571) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_19 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 356 924557265 93648268571 = (949804656, 101581364898) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_20 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 330 949804656 101581364898 = (969844768, 108389102540) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_21 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 304 969844768 108389102540 = (984828087, 113858163639) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_22 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 278 984828087 113858163639 = (995141091, 117883630959) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_23 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 252 995141091 117883630959 = (1001398940, 120487436241) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_24 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 226 1001398940 120487436241 = (1004445282, 121837230943) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_25 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 200 1004445282 121837230943 = (1005352253, 122265608089) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_26 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 174 1005352253 122265608089 = (1005401097, 122290147893) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_27 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 148 1005401097 122290147893 = (1005401097, 122290147893) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_28 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 122 1005401097 122290147893 = (1005401097, 122290147893) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_29 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 96 1005401097 122290147893 = (1005401097, 122290147893) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_30 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 70 1005401097 122290147893 = (1005401097, 122290147893) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_31 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 44 1005401097 122290147893 = (1005401097, 122290147893) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_32 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 26 18 1005401097 122290147893 = (1005401097, 122290147893) := by decide +kernel
private theorem w23GeometryArithmetic7045_11_33 : pluckerChunk 528 174 174 82 702 4 87 cML_w23GeometryArithmetic7045_11 rIL_w23GeometryArithmetic7045_11 7719 18 0 1005401097 122290147893 = (1005401097, 122290147893) := by decide +kernel
theorem w23GeometryArithmetic7045_11 : pluckerUGFast 528 174 174 82 702 4 = (1005401097, 122290147893) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_11 root_w23GeometryArithmetic7045_11 cm_w23GeometryArithmetic7045_11 rl_w23GeometryArithmetic7045_11
  rw [show 174 + 702 = 26 + 850 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_0]
  rw [show 850 = 26 + 824 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_1]
  rw [show 824 = 26 + 798 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_2]
  rw [show 798 = 26 + 772 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_3]
  rw [show 772 = 26 + 746 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_4]
  rw [show 746 = 26 + 720 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_5]
  rw [show 720 = 26 + 694 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_6]
  rw [show 694 = 26 + 668 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_7]
  rw [show 668 = 26 + 642 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_8]
  rw [show 642 = 26 + 616 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_9]
  rw [show 616 = 26 + 590 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_10]
  rw [show 590 = 26 + 564 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_11]
  rw [show 564 = 26 + 538 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_12]
  rw [show 538 = 26 + 512 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_13]
  rw [show 512 = 26 + 486 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_14]
  rw [show 486 = 26 + 460 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_15]
  rw [show 460 = 26 + 434 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_16]
  rw [show 434 = 26 + 408 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_17]
  rw [show 408 = 26 + 382 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_18]
  rw [show 382 = 26 + 356 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_19]
  rw [show 356 = 26 + 330 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_20]
  rw [show 330 = 26 + 304 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_21]
  rw [show 304 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_22]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_23]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_24]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_25]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_26]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_27]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_28]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_29]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_30]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_31]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_11_32]
  exact w23GeometryArithmetic7045_11_33

end Koala7000.MiddleBanks

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w23GeometryArithmetic7045_12_0 : triRankChunk 44 18 18 8 61 0 0 = 67274 := by decide +kernel
theorem w23GeometryArithmetic7045_12 : triRankFastB 44 60 18 18 8 = 67274 := by
  apply triRankFastB_of_chunk
  exact w23GeometryArithmetic7045_12_0

private def cML_w23GeometryArithmetic7045_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 71, 78, 84, 89, 93, 96, 98]
private def rIL_w23GeometryArithmetic7045_13 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91]
private theorem cMF_w23GeometryArithmetic7045_13 : cFastB 18 18 8 78 18 18 = 99 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_13 : Nat.sqrt 99 = 9 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_13 : buildCMid 18 18 8 78 (nmin (60 + 1) 18) 0 = cML_w23GeometryArithmetic7045_13 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_13 : buildRInf 2 99 200 1 = rIL_w23GeometryArithmetic7045_13 := by decide +kernel
private theorem w23GeometryArithmetic7045_13_0 : pluckerChunk 60 18 18 8 78 2 9 cML_w23GeometryArithmetic7045_13 rIL_w23GeometryArithmetic7045_13 99 26 70 0 0 = (66519, 386589) := by decide +kernel
private theorem w23GeometryArithmetic7045_13_1 : pluckerChunk 60 18 18 8 78 2 9 cML_w23GeometryArithmetic7045_13 rIL_w23GeometryArithmetic7045_13 99 26 44 66519 386589 = (140523, 1963179) := by decide +kernel
private theorem w23GeometryArithmetic7045_13_2 : pluckerChunk 60 18 18 8 78 2 9 cML_w23GeometryArithmetic7045_13 rIL_w23GeometryArithmetic7045_13 99 26 18 140523 1963179 = (153627, 2515396) := by decide +kernel
private theorem w23GeometryArithmetic7045_13_3 : pluckerChunk 60 18 18 8 78 2 9 cML_w23GeometryArithmetic7045_13 rIL_w23GeometryArithmetic7045_13 99 18 0 153627 2515396 = (153627, 2515396) := by decide +kernel
theorem w23GeometryArithmetic7045_13 : pluckerUGFast 60 18 18 8 78 2 = (153627, 2515396) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_13 root_w23GeometryArithmetic7045_13 cm_w23GeometryArithmetic7045_13 rl_w23GeometryArithmetic7045_13
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_13_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_13_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_13_2]
  exact w23GeometryArithmetic7045_13_3

private theorem w23GeometryArithmetic7045_14_0 : triRankChunk 157 69 69 32 70 145 0 = 597207 := by decide +kernel
private theorem w23GeometryArithmetic7045_14_1 : triRankChunk 157 69 69 32 70 75 597207 = 4924552 := by decide +kernel
private theorem w23GeometryArithmetic7045_14_2 : triRankChunk 157 69 69 32 70 5 4924552 = 10269771 := by decide +kernel
private theorem w23GeometryArithmetic7045_14_3 : triRankChunk 157 69 69 32 5 0 10269771 = 10275161 := by decide +kernel
theorem w23GeometryArithmetic7045_14 : triRankFastB 157 214 69 69 32 = 10275161 := by
  apply triRankFastB_of_chunk
  rw [show 214 + 1 = 70 + 145 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_14_0]
  rw [show 145 = 70 + 75 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_14_1]
  rw [show 75 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_14_2]
  exact w23GeometryArithmetic7045_14_3

private def cML_w23GeometryArithmetic7045_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251, 1253]
private def rIL_w23GeometryArithmetic7045_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200]
private theorem cMF_w23GeometryArithmetic7045_15 : cFastB 69 69 32 283 69 69 = 1254 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_15 : Nat.sqrt 1254 = 35 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_15 : buildCMid 69 69 32 283 (nmin (214 + 1) 69) 0 = cML_w23GeometryArithmetic7045_15 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_15 : buildRInf 69 1254 200 1 = rIL_w23GeometryArithmetic7045_15 := by decide +kernel
private theorem w23GeometryArithmetic7045_15_0 : pluckerChunk 214 69 69 32 283 69 35 cML_w23GeometryArithmetic7045_15 rIL_w23GeometryArithmetic7045_15 1254 26 326 0 0 = (231462, 16627008) := by decide +kernel
private theorem w23GeometryArithmetic7045_15_1 : pluckerChunk 214 69 69 32 283 69 35 cML_w23GeometryArithmetic7045_15 rIL_w23GeometryArithmetic7045_15 1254 26 300 231462 16627008 = (1555434, 115196433) := by decide +kernel
private theorem w23GeometryArithmetic7045_15_2 : pluckerChunk 214 69 69 32 283 69 35 cML_w23GeometryArithmetic7045_15 rIL_w23GeometryArithmetic7045_15 1254 26 274 1555434 115196433 = (4447417, 343422548) := by decide +kernel
private theorem w23GeometryArithmetic7045_15_3 : pluckerChunk 214 69 69 32 283 69 35 cML_w23GeometryArithmetic7045_15 rIL_w23GeometryArithmetic7045_15 1254 26 248 4447417 343422548 = (7096635, 606431307) := by decide +kernel
private theorem w23GeometryArithmetic7045_15_4 : pluckerChunk 214 69 69 32 283 69 35 cML_w23GeometryArithmetic7045_15 rIL_w23GeometryArithmetic7045_15 1254 26 222 7096635 606431307 = (8898149, 832148526) := by decide +kernel
private theorem w23GeometryArithmetic7045_15_5 : pluckerChunk 214 69 69 32 283 69 35 cML_w23GeometryArithmetic7045_15 rIL_w23GeometryArithmetic7045_15 1254 26 196 8898149 832148526 = (9852874, 976621456) := by decide +kernel
private theorem w23GeometryArithmetic7045_15_6 : pluckerChunk 214 69 69 32 283 69 35 cML_w23GeometryArithmetic7045_15 rIL_w23GeometryArithmetic7045_15 1254 26 170 9852874 976621456 = (10075200, 1015982831) := by decide +kernel
private theorem w23GeometryArithmetic7045_15_7 : pluckerChunk 214 69 69 32 283 69 35 cML_w23GeometryArithmetic7045_15 rIL_w23GeometryArithmetic7045_15 1254 26 144 10075200 1015982831 = (10075759, 1016098257) := by decide +kernel
private theorem w23GeometryArithmetic7045_15_8 : pluckerChunk 214 69 69 32 283 69 35 cML_w23GeometryArithmetic7045_15 rIL_w23GeometryArithmetic7045_15 1254 26 118 10075759 1016098257 = (10075759, 1016098257) := by decide +kernel
private theorem w23GeometryArithmetic7045_15_9 : pluckerChunk 214 69 69 32 283 69 35 cML_w23GeometryArithmetic7045_15 rIL_w23GeometryArithmetic7045_15 1254 26 92 10075759 1016098257 = (10075759, 1016098257) := by decide +kernel
private theorem w23GeometryArithmetic7045_15_10 : pluckerChunk 214 69 69 32 283 69 35 cML_w23GeometryArithmetic7045_15 rIL_w23GeometryArithmetic7045_15 1254 26 66 10075759 1016098257 = (10075759, 1016098257) := by decide +kernel
private theorem w23GeometryArithmetic7045_15_11 : pluckerChunk 214 69 69 32 283 69 35 cML_w23GeometryArithmetic7045_15 rIL_w23GeometryArithmetic7045_15 1254 26 40 10075759 1016098257 = (10075759, 1016098257) := by decide +kernel
private theorem w23GeometryArithmetic7045_15_12 : pluckerChunk 214 69 69 32 283 69 35 cML_w23GeometryArithmetic7045_15 rIL_w23GeometryArithmetic7045_15 1254 26 14 10075759 1016098257 = (10075759, 1016098257) := by decide +kernel
private theorem w23GeometryArithmetic7045_15_13 : pluckerChunk 214 69 69 32 283 69 35 cML_w23GeometryArithmetic7045_15 rIL_w23GeometryArithmetic7045_15 1254 14 0 10075759 1016098257 = (10075759, 1016098257) := by decide +kernel
theorem w23GeometryArithmetic7045_15 : pluckerUGFast 214 69 69 32 283 69 = (10075759, 1016098257) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_15 root_w23GeometryArithmetic7045_15 cm_w23GeometryArithmetic7045_15 rl_w23GeometryArithmetic7045_15
  rw [show 69 + 283 = 26 + 326 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_15_0]
  rw [show 326 = 26 + 300 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_15_1]
  rw [show 300 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_15_2]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_15_3]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_15_4]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_15_5]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_15_6]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_15_7]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_15_8]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_15_9]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_15_10]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_15_11]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_15_12]
  exact w23GeometryArithmetic7045_15_13

private def cML_w23GeometryArithmetic7045_16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251, 1253]
private def rIL_w23GeometryArithmetic7045_16 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230]
private theorem cMF_w23GeometryArithmetic7045_16 : cFastB 69 69 32 283 69 69 = 1254 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_16 : Nat.sqrt 1254 = 35 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_16 : buildCMid 69 69 32 283 (nmin (214 + 1) 69) 0 = cML_w23GeometryArithmetic7045_16 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_16 : buildRInf 4 1254 200 1 = rIL_w23GeometryArithmetic7045_16 := by decide +kernel
private theorem w23GeometryArithmetic7045_16_0 : pluckerChunk 214 69 69 32 283 4 35 cML_w23GeometryArithmetic7045_16 rIL_w23GeometryArithmetic7045_16 1254 26 326 0 0 = (343847, 2347743) := by decide +kernel
private theorem w23GeometryArithmetic7045_16_1 : pluckerChunk 214 69 69 32 283 4 35 cML_w23GeometryArithmetic7045_16 rIL_w23GeometryArithmetic7045_16 1254 26 300 343847 2347743 = (2384379, 21528573) := by decide +kernel
private theorem w23GeometryArithmetic7045_16_2 : pluckerChunk 214 69 69 32 283 4 35 cML_w23GeometryArithmetic7045_16 rIL_w23GeometryArithmetic7045_16 1254 26 274 2384379 21528573 = (7103133, 82473043) := by decide +kernel
private theorem w23GeometryArithmetic7045_16_3 : pluckerChunk 214 69 69 32 283 4 35 cML_w23GeometryArithmetic7045_16 rIL_w23GeometryArithmetic7045_16 1254 26 248 7103133 82473043 = (12154386, 211257318) := by decide +kernel
private theorem w23GeometryArithmetic7045_16_4 : pluckerChunk 214 69 69 32 283 4 35 cML_w23GeometryArithmetic7045_16 rIL_w23GeometryArithmetic7045_16 1254 26 222 12154386 211257318 = (16474335, 416381114) := by decide +kernel
private theorem w23GeometryArithmetic7045_16_5 : pluckerChunk 214 69 69 32 283 4 35 cML_w23GeometryArithmetic7045_16 rIL_w23GeometryArithmetic7045_16 1254 26 196 16474335 416381114 = (19954773, 670557933) := by decide +kernel
private theorem w23GeometryArithmetic7045_16_6 : pluckerChunk 214 69 69 32 283 4 35 cML_w23GeometryArithmetic7045_16 rIL_w23GeometryArithmetic7045_16 1254 26 170 19954773 670557933 = (22587507, 930666652) := by decide +kernel
private theorem w23GeometryArithmetic7045_16_7 : pluckerChunk 214 69 69 32 283 4 35 cML_w23GeometryArithmetic7045_16 rIL_w23GeometryArithmetic7045_16 1254 26 144 22587507 930666652 = (24372537, 1152626663) := by decide +kernel
private theorem w23GeometryArithmetic7045_16_8 : pluckerChunk 214 69 69 32 283 4 35 cML_w23GeometryArithmetic7045_16 rIL_w23GeometryArithmetic7045_16 1254 26 118 24372537 1152626663 = (25324614, 1294760997) := by decide +kernel
private theorem w23GeometryArithmetic7045_16_9 : pluckerChunk 214 69 69 32 283 4 35 cML_w23GeometryArithmetic7045_16 rIL_w23GeometryArithmetic7045_16 1254 26 92 25324614 1294760997 = (25611745, 1344587184) := by decide +kernel
private theorem w23GeometryArithmetic7045_16_10 : pluckerChunk 214 69 69 32 283 4 35 cML_w23GeometryArithmetic7045_16 rIL_w23GeometryArithmetic7045_16 1254 26 66 25611745 1344587184 = (25623332, 1346872191) := by decide +kernel
private theorem w23GeometryArithmetic7045_16_11 : pluckerChunk 214 69 69 32 283 4 35 cML_w23GeometryArithmetic7045_16 rIL_w23GeometryArithmetic7045_16 1254 26 40 25623332 1346872191 = (25623332, 1346872191) := by decide +kernel
private theorem w23GeometryArithmetic7045_16_12 : pluckerChunk 214 69 69 32 283 4 35 cML_w23GeometryArithmetic7045_16 rIL_w23GeometryArithmetic7045_16 1254 26 14 25623332 1346872191 = (25623332, 1346872191) := by decide +kernel
private theorem w23GeometryArithmetic7045_16_13 : pluckerChunk 214 69 69 32 283 4 35 cML_w23GeometryArithmetic7045_16 rIL_w23GeometryArithmetic7045_16 1254 14 0 25623332 1346872191 = (25623332, 1346872191) := by decide +kernel
theorem w23GeometryArithmetic7045_16 : pluckerUGFast 214 69 69 32 283 4 = (25623332, 1346872191) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_16 root_w23GeometryArithmetic7045_16 cm_w23GeometryArithmetic7045_16 rl_w23GeometryArithmetic7045_16
  rw [show 69 + 283 = 26 + 326 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_16_0]
  rw [show 326 = 26 + 300 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_16_1]
  rw [show 300 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_16_2]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_16_3]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_16_4]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_16_5]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_16_6]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_16_7]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_16_8]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_16_9]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_16_10]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_16_11]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_16_12]
  exact w23GeometryArithmetic7045_16_13

private theorem w23GeometryArithmetic7045_17_0 : triRankChunk 148 64 64 32 70 133 0 = 535304 := by decide +kernel
private theorem w23GeometryArithmetic7045_17_1 : triRankChunk 148 64 64 32 70 63 535304 = 4473659 := by decide +kernel
private theorem w23GeometryArithmetic7045_17_2 : triRankChunk 148 64 64 32 63 0 4473659 = 7982139 := by decide +kernel
theorem w23GeometryArithmetic7045_17 : triRankFastB 148 202 64 64 32 = 7982139 := by
  apply triRankFastB_of_chunk
  rw [show 202 + 1 = 70 + 133 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_17_0]
  rw [show 133 = 70 + 63 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_17_1]
  exact w23GeometryArithmetic7045_17_2

end Koala7000.MiddleBanks

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w23GeometryArithmetic7045_18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 593, 624, 654, 683, 711, 738, 764, 789, 813, 836, 858, 879, 899, 918, 936, 953, 969, 984, 998, 1011, 1023, 1034, 1044, 1053, 1061, 1068, 1074, 1079, 1083, 1086, 1088]
private def rIL_w23GeometryArithmetic7045_18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem cMF_w23GeometryArithmetic7045_18 : cFastB 64 64 32 266 64 64 = 1089 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_18 : Nat.sqrt 1089 = 33 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_18 : buildCMid 64 64 32 266 (nmin (202 + 1) 64) 0 = cML_w23GeometryArithmetic7045_18 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_18 : buildRInf 47 1089 200 1 = rIL_w23GeometryArithmetic7045_18 := by decide +kernel
private theorem w23GeometryArithmetic7045_18_0 : pluckerChunk 202 64 64 32 266 47 33 cML_w23GeometryArithmetic7045_18 rIL_w23GeometryArithmetic7045_18 1089 26 304 0 0 = (248752, 12396124) := by decide +kernel
private theorem w23GeometryArithmetic7045_18_1 : pluckerChunk 202 64 64 32 266 47 33 cML_w23GeometryArithmetic7045_18 rIL_w23GeometryArithmetic7045_18 1089 26 278 248752 12396124 = (1682964, 87604575) := by decide +kernel
private theorem w23GeometryArithmetic7045_18_2 : pluckerChunk 202 64 64 32 266 47 33 cML_w23GeometryArithmetic7045_18 rIL_w23GeometryArithmetic7045_18 1089 26 252 1682964 87604575 = (4628994, 260406048) := by decide +kernel
private theorem w23GeometryArithmetic7045_18_3 : pluckerChunk 202 64 64 32 266 47 33 cML_w23GeometryArithmetic7045_18 rIL_w23GeometryArithmetic7045_18 1089 26 226 4628994 260406048 = (7160185, 466788302) := by decide +kernel
private theorem w23GeometryArithmetic7045_18_4 : pluckerChunk 202 64 64 32 266 47 33 cML_w23GeometryArithmetic7045_18 rIL_w23GeometryArithmetic7045_18 1089 26 200 7160185 466788302 = (8955212, 659768180) := by decide +kernel
private theorem w23GeometryArithmetic7045_18_5 : pluckerChunk 202 64 64 32 266 47 33 cML_w23GeometryArithmetic7045_18 rIL_w23GeometryArithmetic7045_18 1089 26 174 8955212 659768180 = (10014075, 801064692) := by decide +kernel
private theorem w23GeometryArithmetic7045_18_6 : pluckerChunk 202 64 64 32 266 47 33 cML_w23GeometryArithmetic7045_18 rIL_w23GeometryArithmetic7045_18 1089 26 148 10014075 801064692 = (10369989, 857690292) := by decide +kernel
private theorem w23GeometryArithmetic7045_18_7 : pluckerChunk 202 64 64 32 266 47 33 cML_w23GeometryArithmetic7045_18 rIL_w23GeometryArithmetic7045_18 1089 26 122 10369989 857690292 = (10382010, 859910671) := by decide +kernel
private theorem w23GeometryArithmetic7045_18_8 : pluckerChunk 202 64 64 32 266 47 33 cML_w23GeometryArithmetic7045_18 rIL_w23GeometryArithmetic7045_18 1089 26 96 10382010 859910671 = (10382010, 859910671) := by decide +kernel
private theorem w23GeometryArithmetic7045_18_9 : pluckerChunk 202 64 64 32 266 47 33 cML_w23GeometryArithmetic7045_18 rIL_w23GeometryArithmetic7045_18 1089 26 70 10382010 859910671 = (10382010, 859910671) := by decide +kernel
private theorem w23GeometryArithmetic7045_18_10 : pluckerChunk 202 64 64 32 266 47 33 cML_w23GeometryArithmetic7045_18 rIL_w23GeometryArithmetic7045_18 1089 26 44 10382010 859910671 = (10382010, 859910671) := by decide +kernel
private theorem w23GeometryArithmetic7045_18_11 : pluckerChunk 202 64 64 32 266 47 33 cML_w23GeometryArithmetic7045_18 rIL_w23GeometryArithmetic7045_18 1089 26 18 10382010 859910671 = (10382010, 859910671) := by decide +kernel
private theorem w23GeometryArithmetic7045_18_12 : pluckerChunk 202 64 64 32 266 47 33 cML_w23GeometryArithmetic7045_18 rIL_w23GeometryArithmetic7045_18 1089 18 0 10382010 859910671 = (10382010, 859910671) := by decide +kernel
theorem w23GeometryArithmetic7045_18 : pluckerUGFast 202 64 64 32 266 47 = (10382010, 859910671) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_18 root_w23GeometryArithmetic7045_18 cm_w23GeometryArithmetic7045_18 rl_w23GeometryArithmetic7045_18
  rw [show 64 + 266 = 26 + 304 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_18_0]
  rw [show 304 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_18_1]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_18_2]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_18_3]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_18_4]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_18_5]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_18_6]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_18_7]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_18_8]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_18_9]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_18_10]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_18_11]
  exact w23GeometryArithmetic7045_18_12

private def cML_w23GeometryArithmetic7045_19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 593, 624, 654, 683, 711, 738, 764, 789, 813, 836, 858, 879, 899, 918, 936, 953, 969, 984, 998, 1011, 1023, 1034, 1044, 1053, 1061, 1068, 1074, 1079, 1083, 1086, 1088]
private def rIL_w23GeometryArithmetic7045_19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055]
private theorem cMF_w23GeometryArithmetic7045_19 : cFastB 64 64 32 266 64 64 = 1089 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_19 : Nat.sqrt 1089 = 33 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_19 : buildCMid 64 64 32 266 (nmin (202 + 1) 64) 0 = cML_w23GeometryArithmetic7045_19 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_19 : buildRInf 9 1089 200 1 = rIL_w23GeometryArithmetic7045_19 := by decide +kernel
private theorem w23GeometryArithmetic7045_19_0 : pluckerChunk 202 64 64 32 266 9 33 cML_w23GeometryArithmetic7045_19 rIL_w23GeometryArithmetic7045_19 1089 26 304 0 0 = (314454, 3719736) := by decide +kernel
private theorem w23GeometryArithmetic7045_19_1 : pluckerChunk 202 64 64 32 266 9 33 cML_w23GeometryArithmetic7045_19 rIL_w23GeometryArithmetic7045_19 1089 26 278 314454 3719736 = (2167578, 30421833) := by decide +kernel
private theorem w23GeometryArithmetic7045_19_2 : pluckerChunk 202 64 64 32 266 9 33 cML_w23GeometryArithmetic7045_19 rIL_w23GeometryArithmetic7045_19 1089 26 252 2167578 30421833 = (6132165, 107081586) := by decide +kernel
private theorem w23GeometryArithmetic7045_19_3 : pluckerChunk 202 64 64 32 266 9 33 cML_w23GeometryArithmetic7045_19 rIL_w23GeometryArithmetic7045_19 1089 26 226 6132165 107081586 = (9894783, 249494082) := by decide +kernel
private theorem w23GeometryArithmetic7045_19_4 : pluckerChunk 202 64 64 32 266 9 33 cML_w23GeometryArithmetic7045_19 rIL_w23GeometryArithmetic7045_19 1089 26 200 9894783 249494082 = (12937784, 441389370) := by decide +kernel
private theorem w23GeometryArithmetic7045_19_5 : pluckerChunk 202 64 64 32 266 9 33 cML_w23GeometryArithmetic7045_19 rIL_w23GeometryArithmetic7045_19 1089 26 174 12937784 441389370 = (15244621, 646496402) := by decide +kernel
private theorem w23GeometryArithmetic7045_19_6 : pluckerChunk 202 64 64 32 266 9 33 cML_w23GeometryArithmetic7045_19 rIL_w23GeometryArithmetic7045_19 1089 26 148 15244621 646496402 = (16815294, 826534650) := by decide +kernel
private theorem w23GeometryArithmetic7045_19_7 : pluckerChunk 202 64 64 32 266 9 33 cML_w23GeometryArithmetic7045_19 rIL_w23GeometryArithmetic7045_19 1089 26 122 16815294 826534650 = (17652932, 943696901) := by decide +kernel
private theorem w23GeometryArithmetic7045_19_8 : pluckerChunk 202 64 64 32 266 9 33 cML_w23GeometryArithmetic7045_19 rIL_w23GeometryArithmetic7045_19 1089 26 96 17652932 943696901 = (17883838, 981619984) := by decide +kernel
private theorem w23GeometryArithmetic7045_19_9 : pluckerChunk 202 64 64 32 266 9 33 cML_w23GeometryArithmetic7045_19 rIL_w23GeometryArithmetic7045_19 1089 26 70 17883838 981619984 = (17889368, 982661012) := by decide +kernel
private theorem w23GeometryArithmetic7045_19_10 : pluckerChunk 202 64 64 32 266 9 33 cML_w23GeometryArithmetic7045_19 rIL_w23GeometryArithmetic7045_19 1089 26 44 17889368 982661012 = (17889368, 982661012) := by decide +kernel
private theorem w23GeometryArithmetic7045_19_11 : pluckerChunk 202 64 64 32 266 9 33 cML_w23GeometryArithmetic7045_19 rIL_w23GeometryArithmetic7045_19 1089 26 18 17889368 982661012 = (17889368, 982661012) := by decide +kernel
private theorem w23GeometryArithmetic7045_19_12 : pluckerChunk 202 64 64 32 266 9 33 cML_w23GeometryArithmetic7045_19 rIL_w23GeometryArithmetic7045_19 1089 18 0 17889368 982661012 = (17889368, 982661012) := by decide +kernel
theorem w23GeometryArithmetic7045_19 : pluckerUGFast 202 64 64 32 266 9 = (17889368, 982661012) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_19 root_w23GeometryArithmetic7045_19 cm_w23GeometryArithmetic7045_19 rl_w23GeometryArithmetic7045_19
  rw [show 64 + 266 = 26 + 304 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_19_0]
  rw [show 304 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_19_1]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_19_2]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_19_3]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_19_4]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_19_5]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_19_6]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_19_7]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_19_8]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_19_9]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_19_10]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_19_11]
  exact w23GeometryArithmetic7045_19_12

private theorem w23GeometryArithmetic7045_20_0 : triRankChunk 146 63 63 29 70 130 0 = 528574 := by decide +kernel
private theorem w23GeometryArithmetic7045_20_1 : triRankChunk 146 63 63 29 70 60 528574 = 4388389 := by decide +kernel
private theorem w23GeometryArithmetic7045_20_2 : triRankChunk 146 63 63 29 60 0 4388389 = 7497069 := by decide +kernel
theorem w23GeometryArithmetic7045_20 : triRankFastB 146 199 63 63 29 = 7497069 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 70 + 130 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_20_0]
  rw [show 130 = 70 + 60 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_20_1]
  exact w23GeometryArithmetic7045_20_2

private def cML_w23GeometryArithmetic7045_21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_w23GeometryArithmetic7045_21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_w23GeometryArithmetic7045_21 : cFastB 63 63 29 262 63 63 = 1050 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_21 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_21 : buildCMid 63 63 29 262 (nmin (199 + 1) 63) 0 = cML_w23GeometryArithmetic7045_21 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_21 : buildRInf 36 1050 200 1 = rIL_w23GeometryArithmetic7045_21 := by decide +kernel
private theorem w23GeometryArithmetic7045_21_0 : pluckerChunk 199 63 63 29 262 36 32 cML_w23GeometryArithmetic7045_21 rIL_w23GeometryArithmetic7045_21 1050 26 299 0 0 = (262584, 10196724) := by decide +kernel
private theorem w23GeometryArithmetic7045_21_1 : pluckerChunk 199 63 63 29 262 36 32 cML_w23GeometryArithmetic7045_21 rIL_w23GeometryArithmetic7045_21 1050 26 273 262584 10196724 = (1784988, 73271859) := by decide +kernel
private theorem w23GeometryArithmetic7045_21_2 : pluckerChunk 199 63 63 29 262 36 32 cML_w23GeometryArithmetic7045_21 rIL_w23GeometryArithmetic7045_21 1050 26 247 1784988 73271859 = (4865202, 221525307) := by decide +kernel
private theorem w23GeometryArithmetic7045_21_3 : pluckerChunk 199 63 63 29 262 36 32 cML_w23GeometryArithmetic7045_21 rIL_w23GeometryArithmetic7045_21 1050 26 221 4865202 221525307 = (7511716, 410719104) := by decide +kernel
private theorem w23GeometryArithmetic7045_21_4 : pluckerChunk 199 63 63 29 262 36 32 cML_w23GeometryArithmetic7045_21 rIL_w23GeometryArithmetic7045_21 1050 26 195 7511716 410719104 = (9448430, 599475529) := by decide +kernel
private theorem w23GeometryArithmetic7045_21_5 : pluckerChunk 199 63 63 29 262 36 32 cML_w23GeometryArithmetic7045_21 rIL_w23GeometryArithmetic7045_21 1050 26 169 9448430 599475529 = (10675344, 750884982) := by decide +kernel
private theorem w23GeometryArithmetic7045_21_6 : pluckerChunk 199 63 63 29 262 36 32 cML_w23GeometryArithmetic7045_21 rIL_w23GeometryArithmetic7045_21 1050 26 143 10675344 750884982 = (11200603, 829244048) := by decide +kernel
private theorem w23GeometryArithmetic7045_21_7 : pluckerChunk 199 63 63 29 262 36 32 cML_w23GeometryArithmetic7045_21 rIL_w23GeometryArithmetic7045_21 1050 26 117 11200603 829244048 = (11251795, 838142517) := by decide +kernel
private theorem w23GeometryArithmetic7045_21_8 : pluckerChunk 199 63 63 29 262 36 32 cML_w23GeometryArithmetic7045_21 rIL_w23GeometryArithmetic7045_21 1050 26 91 11251795 838142517 = (11251795, 838142517) := by decide +kernel
private theorem w23GeometryArithmetic7045_21_9 : pluckerChunk 199 63 63 29 262 36 32 cML_w23GeometryArithmetic7045_21 rIL_w23GeometryArithmetic7045_21 1050 26 65 11251795 838142517 = (11251795, 838142517) := by decide +kernel
private theorem w23GeometryArithmetic7045_21_10 : pluckerChunk 199 63 63 29 262 36 32 cML_w23GeometryArithmetic7045_21 rIL_w23GeometryArithmetic7045_21 1050 26 39 11251795 838142517 = (11251795, 838142517) := by decide +kernel
private theorem w23GeometryArithmetic7045_21_11 : pluckerChunk 199 63 63 29 262 36 32 cML_w23GeometryArithmetic7045_21 rIL_w23GeometryArithmetic7045_21 1050 26 13 11251795 838142517 = (11251795, 838142517) := by decide +kernel
private theorem w23GeometryArithmetic7045_21_12 : pluckerChunk 199 63 63 29 262 36 32 cML_w23GeometryArithmetic7045_21 rIL_w23GeometryArithmetic7045_21 1050 13 0 11251795 838142517 = (11251795, 838142517) := by decide +kernel
theorem w23GeometryArithmetic7045_21 : pluckerUGFast 199 63 63 29 262 36 = (11251795, 838142517) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_21 root_w23GeometryArithmetic7045_21 cm_w23GeometryArithmetic7045_21 rl_w23GeometryArithmetic7045_21
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_21_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_21_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_21_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_21_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_21_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_21_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_21_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_21_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_21_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_21_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_21_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_21_11]
  exact w23GeometryArithmetic7045_21_12

private def cML_w23GeometryArithmetic7045_22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_w23GeometryArithmetic7045_22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017]
private theorem cMF_w23GeometryArithmetic7045_22 : cFastB 63 63 29 262 63 63 = 1050 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_22 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_22 : buildCMid 63 63 29 262 (nmin (199 + 1) 63) 0 = cML_w23GeometryArithmetic7045_22 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_22 : buildRInf 14 1050 200 1 = rIL_w23GeometryArithmetic7045_22 := by decide +kernel
private theorem w23GeometryArithmetic7045_22_0 : pluckerChunk 199 63 63 29 262 14 32 cML_w23GeometryArithmetic7045_22 rIL_w23GeometryArithmetic7045_22 1050 26 299 0 0 = (300622, 5059438) := by decide +kernel
private theorem w23GeometryArithmetic7045_22_1 : pluckerChunk 199 63 63 29 262 14 32 cML_w23GeometryArithmetic7045_22 rIL_w23GeometryArithmetic7045_22 1050 26 273 300622 5059438 = (2065554, 39324363) := by decide +kernel
private theorem w23GeometryArithmetic7045_22_2 : pluckerChunk 199 63 63 29 262 14 32 cML_w23GeometryArithmetic7045_22 rIL_w23GeometryArithmetic7045_22 1050 26 247 2065554 39324363 = (5725571, 131767583) := by decide +kernel
private theorem w23GeometryArithmetic7045_22_3 : pluckerChunk 199 63 63 29 262 14 32 cML_w23GeometryArithmetic7045_22 rIL_w23GeometryArithmetic7045_22 1050 26 221 5725571 131767583 = (9048595, 286461157) := by decide +kernel
private theorem w23GeometryArithmetic7045_22_4 : pluckerChunk 199 63 63 29 262 14 32 cML_w23GeometryArithmetic7045_22 rIL_w23GeometryArithmetic7045_22 1050 26 195 9048595 286461157 = (11663857, 475782848) := by decide +kernel
private theorem w23GeometryArithmetic7045_22_5 : pluckerChunk 199 63 63 29 262 14 32 cML_w23GeometryArithmetic7045_22 rIL_w23GeometryArithmetic7045_22 1050 26 169 11663857 475782848 = (13569319, 663042063) := by decide +kernel
private theorem w23GeometryArithmetic7045_22_6 : pluckerChunk 199 63 63 29 262 14 32 cML_w23GeometryArithmetic7045_22 rIL_w23GeometryArithmetic7045_22 1050 26 143 13569319 663042063 = (14764981, 811329202) := by decide +kernel
private theorem w23GeometryArithmetic7045_22_7 : pluckerChunk 199 63 63 29 262 14 32 cML_w23GeometryArithmetic7045_22 rIL_w23GeometryArithmetic7045_22 1050 26 117 14764981 811329202 = (15268123, 886426018) := by decide +kernel
private theorem w23GeometryArithmetic7045_22_8 : pluckerChunk 199 63 63 29 262 14 32 cML_w23GeometryArithmetic7045_22 rIL_w23GeometryArithmetic7045_22 1050 26 91 15268123 886426018 = (15327886, 896767959) := by decide +kernel
private theorem w23GeometryArithmetic7045_22_9 : pluckerChunk 199 63 63 29 262 14 32 cML_w23GeometryArithmetic7045_22 rIL_w23GeometryArithmetic7045_22 1050 26 65 15327886 896767959 = (15327886, 896767959) := by decide +kernel
private theorem w23GeometryArithmetic7045_22_10 : pluckerChunk 199 63 63 29 262 14 32 cML_w23GeometryArithmetic7045_22 rIL_w23GeometryArithmetic7045_22 1050 26 39 15327886 896767959 = (15327886, 896767959) := by decide +kernel
private theorem w23GeometryArithmetic7045_22_11 : pluckerChunk 199 63 63 29 262 14 32 cML_w23GeometryArithmetic7045_22 rIL_w23GeometryArithmetic7045_22 1050 26 13 15327886 896767959 = (15327886, 896767959) := by decide +kernel
private theorem w23GeometryArithmetic7045_22_12 : pluckerChunk 199 63 63 29 262 14 32 cML_w23GeometryArithmetic7045_22 rIL_w23GeometryArithmetic7045_22 1050 13 0 15327886 896767959 = (15327886, 896767959) := by decide +kernel
theorem w23GeometryArithmetic7045_22 : pluckerUGFast 199 63 63 29 262 14 = (15327886, 896767959) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_22 root_w23GeometryArithmetic7045_22 cm_w23GeometryArithmetic7045_22 rl_w23GeometryArithmetic7045_22
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_22_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_22_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_22_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_22_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_22_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_22_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_22_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_22_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_22_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_22_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_22_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_22_11]
  exact w23GeometryArithmetic7045_22_12

private theorem w23GeometryArithmetic7045_23_0 : triRankChunk 143 60 60 29 70 126 0 = 476912 := by decide +kernel
private theorem w23GeometryArithmetic7045_23_1 : triRankChunk 143 60 60 29 70 56 476912 = 4056985 := by decide +kernel
private theorem w23GeometryArithmetic7045_23_2 : triRankChunk 143 60 60 29 56 0 4056985 = 6644070 := by decide +kernel
theorem w23GeometryArithmetic7045_23 : triRankFastB 143 195 60 60 29 = 6644070 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 70 + 126 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_23_0]
  rw [show 126 = 70 + 56 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_23_1]
  exact w23GeometryArithmetic7045_23_2

end Koala7000.MiddleBanks

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w23GeometryArithmetic7045_24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 554, 582, 609, 635, 660, 684, 707, 729, 750, 770, 789, 807, 824, 840, 855, 869, 882, 894, 905, 915, 924, 932, 939, 945, 950, 954, 957, 959]
private def rIL_w23GeometryArithmetic7045_24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_w23GeometryArithmetic7045_24 : cFastB 60 60 29 255 60 60 = 960 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_24 : Nat.sqrt 960 = 30 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_24 : buildCMid 60 60 29 255 (nmin (195 + 1) 60) 0 = cML_w23GeometryArithmetic7045_24 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_24 : buildRInf 34 960 200 1 = rIL_w23GeometryArithmetic7045_24 := by decide +kernel
private theorem w23GeometryArithmetic7045_24_0 : pluckerChunk 195 60 60 29 255 34 30 cML_w23GeometryArithmetic7045_24 rIL_w23GeometryArithmetic7045_24 960 26 289 0 0 = (259126, 9544254) := by decide +kernel
private theorem w23GeometryArithmetic7045_24_1 : pluckerChunk 195 60 60 29 255 34 30 cML_w23GeometryArithmetic7045_24 rIL_w23GeometryArithmetic7045_24 960 26 263 259126 9544254 = (1759482, 68707923) := by decide +kernel
private theorem w23GeometryArithmetic7045_24_2 : pluckerChunk 195 60 60 29 255 34 30 cML_w23GeometryArithmetic7045_24 rIL_w23GeometryArithmetic7045_24 960 26 237 1759482 68707923 = (4604493, 204064881) := by decide +kernel
private theorem w23GeometryArithmetic7045_24_3 : pluckerChunk 195 60 60 29 255 34 30 cML_w23GeometryArithmetic7045_24 rIL_w23GeometryArithmetic7045_24 960 26 211 4604493 204064881 = (6946911, 372780493) := by decide +kernel
private theorem w23GeometryArithmetic7045_24_4 : pluckerChunk 195 60 60 29 255 34 30 cML_w23GeometryArithmetic7045_24 rIL_w23GeometryArithmetic7045_24 960 26 185 6946911 372780493 = (8640369, 538701521) := by decide +kernel
private theorem w23GeometryArithmetic7045_24_5 : pluckerChunk 195 60 60 29 255 34 30 cML_w23GeometryArithmetic7045_24 rIL_w23GeometryArithmetic7045_24 960 26 159 8640369 538701521 = (9684867, 668082045) := by decide +kernel
private theorem w23GeometryArithmetic7045_24_6 : pluckerChunk 195 60 60 29 255 34 30 cML_w23GeometryArithmetic7045_24 rIL_w23GeometryArithmetic7045_24 960 26 133 9684867 668082045 = (10092560, 729003780) := by decide +kernel
private theorem w23GeometryArithmetic7045_24_7 : pluckerChunk 195 60 60 29 255 34 30 cML_w23GeometryArithmetic7045_24 rIL_w23GeometryArithmetic7045_24 960 26 107 10092560 729003780 = (10118376, 733494700) := by decide +kernel
private theorem w23GeometryArithmetic7045_24_8 : pluckerChunk 195 60 60 29 255 34 30 cML_w23GeometryArithmetic7045_24 rIL_w23GeometryArithmetic7045_24 960 26 81 10118376 733494700 = (10118376, 733494700) := by decide +kernel
private theorem w23GeometryArithmetic7045_24_9 : pluckerChunk 195 60 60 29 255 34 30 cML_w23GeometryArithmetic7045_24 rIL_w23GeometryArithmetic7045_24 960 26 55 10118376 733494700 = (10118376, 733494700) := by decide +kernel
private theorem w23GeometryArithmetic7045_24_10 : pluckerChunk 195 60 60 29 255 34 30 cML_w23GeometryArithmetic7045_24 rIL_w23GeometryArithmetic7045_24 960 26 29 10118376 733494700 = (10118376, 733494700) := by decide +kernel
private theorem w23GeometryArithmetic7045_24_11 : pluckerChunk 195 60 60 29 255 34 30 cML_w23GeometryArithmetic7045_24 rIL_w23GeometryArithmetic7045_24 960 26 3 10118376 733494700 = (10118376, 733494700) := by decide +kernel
private theorem w23GeometryArithmetic7045_24_12 : pluckerChunk 195 60 60 29 255 34 30 cML_w23GeometryArithmetic7045_24 rIL_w23GeometryArithmetic7045_24 960 3 0 10118376 733494700 = (10118376, 733494700) := by decide +kernel
theorem w23GeometryArithmetic7045_24 : pluckerUGFast 195 60 60 29 255 34 = (10118376, 733494700) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_24 root_w23GeometryArithmetic7045_24 cm_w23GeometryArithmetic7045_24 rl_w23GeometryArithmetic7045_24
  rw [show 60 + 255 = 26 + 289 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_24_0]
  rw [show 289 = 26 + 263 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_24_1]
  rw [show 263 = 26 + 237 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_24_2]
  rw [show 237 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_24_3]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_24_4]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_24_5]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_24_6]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_24_7]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_24_8]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_24_9]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_24_10]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_24_11]
  exact w23GeometryArithmetic7045_24_12

private def cML_w23GeometryArithmetic7045_25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 554, 582, 609, 635, 660, 684, 707, 729, 750, 770, 789, 807, 824, 840, 855, 869, 882, 894, 905, 915, 924, 932, 939, 945, 950, 954, 957, 959]
private def rIL_w23GeometryArithmetic7045_25 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856, 893, 931]
private theorem cMF_w23GeometryArithmetic7045_25 : cFastB 60 60 29 255 60 60 = 960 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_25 : Nat.sqrt 960 = 30 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_25 : buildCMid 60 60 29 255 (nmin (195 + 1) 60) 0 = cML_w23GeometryArithmetic7045_25 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_25 : buildRInf 18 960 200 1 = rIL_w23GeometryArithmetic7045_25 := by decide +kernel
private theorem w23GeometryArithmetic7045_25_0 : pluckerChunk 195 60 60 29 255 18 30 cML_w23GeometryArithmetic7045_25 rIL_w23GeometryArithmetic7045_25 960 26 289 0 0 = (286790, 5974030) := by decide +kernel
private theorem w23GeometryArithmetic7045_25_1 : pluckerChunk 195 60 60 29 255 18 30 cML_w23GeometryArithmetic7045_25 rIL_w23GeometryArithmetic7045_25 960 26 263 286790 5974030 = (1963530, 45243123) := by decide +kernel
private theorem w23GeometryArithmetic7045_25_2 : pluckerChunk 195 60 60 29 255 18 30 cML_w23GeometryArithmetic7045_25 rIL_w23GeometryArithmetic7045_25 960 26 237 1963530 45243123 = (5205297, 145684190) := by decide +kernel
private theorem w23GeometryArithmetic7045_25_3 : pluckerChunk 195 60 60 29 255 18 30 cML_w23GeometryArithmetic7045_25 rIL_w23GeometryArithmetic7045_25 960 26 211 5205297 145684190 = (7977152, 297440032) := by decide +kernel
private theorem w23GeometryArithmetic7045_25_4 : pluckerChunk 195 60 60 29 255 18 30 cML_w23GeometryArithmetic7045_25 rIL_w23GeometryArithmetic7045_25 960 26 185 7977152 297440032 = (10100052, 468731802) := by decide +kernel
private theorem w23GeometryArithmetic7045_25_5 : pluckerChunk 195 60 60 29 255 18 30 cML_w23GeometryArithmetic7045_25 rIL_w23GeometryArithmetic7045_25 960 26 159 10100052 468731802 = (11573992, 625814052) := by decide +kernel
private theorem w23GeometryArithmetic7045_25_6 : pluckerChunk 195 60 60 29 255 18 30 cML_w23GeometryArithmetic7045_25 rIL_w23GeometryArithmetic7045_25 960 26 133 11573992 625814052 = (12399011, 734945269) := by decide +kernel
private theorem w23GeometryArithmetic7045_25_7 : pluckerChunk 195 60 60 29 255 18 30 cML_w23GeometryArithmetic7045_25 rIL_w23GeometryArithmetic7045_25 960 26 107 12399011 734945269 = (12631711, 771528633) := by decide +kernel
private theorem w23GeometryArithmetic7045_25_8 : pluckerChunk 195 60 60 29 255 18 30 cML_w23GeometryArithmetic7045_25 rIL_w23GeometryArithmetic7045_25 960 26 81 12631711 771528633 = (12635867, 772285969) := by decide +kernel
private theorem w23GeometryArithmetic7045_25_9 : pluckerChunk 195 60 60 29 255 18 30 cML_w23GeometryArithmetic7045_25 rIL_w23GeometryArithmetic7045_25 960 26 55 12635867 772285969 = (12635867, 772285969) := by decide +kernel
private theorem w23GeometryArithmetic7045_25_10 : pluckerChunk 195 60 60 29 255 18 30 cML_w23GeometryArithmetic7045_25 rIL_w23GeometryArithmetic7045_25 960 26 29 12635867 772285969 = (12635867, 772285969) := by decide +kernel
private theorem w23GeometryArithmetic7045_25_11 : pluckerChunk 195 60 60 29 255 18 30 cML_w23GeometryArithmetic7045_25 rIL_w23GeometryArithmetic7045_25 960 26 3 12635867 772285969 = (12635867, 772285969) := by decide +kernel
private theorem w23GeometryArithmetic7045_25_12 : pluckerChunk 195 60 60 29 255 18 30 cML_w23GeometryArithmetic7045_25 rIL_w23GeometryArithmetic7045_25 960 3 0 12635867 772285969 = (12635867, 772285969) := by decide +kernel
theorem w23GeometryArithmetic7045_25 : pluckerUGFast 195 60 60 29 255 18 = (12635867, 772285969) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_25 root_w23GeometryArithmetic7045_25 cm_w23GeometryArithmetic7045_25 rl_w23GeometryArithmetic7045_25
  rw [show 60 + 255 = 26 + 289 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_25_0]
  rw [show 289 = 26 + 263 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_25_1]
  rw [show 263 = 26 + 237 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_25_2]
  rw [show 237 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_25_3]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_25_4]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_25_5]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_25_6]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_25_7]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_25_8]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_25_9]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_25_10]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_25_11]
  exact w23GeometryArithmetic7045_25_12

private theorem w23GeometryArithmetic7045_26_0 : triRankChunk 131 56 56 26 70 109 0 = 482513 := by decide +kernel
private theorem w23GeometryArithmetic7045_26_1 : triRankChunk 131 56 56 26 70 39 482513 = 3788061 := by decide +kernel
private theorem w23GeometryArithmetic7045_26_2 : triRankChunk 131 56 56 26 39 0 3788061 = 4834488 := by decide +kernel
theorem w23GeometryArithmetic7045_26 : triRankFastB 131 178 56 56 26 = 4834488 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 70 + 109 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_26_0]
  rw [show 109 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_26_1]
  exact w23GeometryArithmetic7045_26_2

private def cML_w23GeometryArithmetic7045_27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_w23GeometryArithmetic7045_27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831]
private theorem cMF_w23GeometryArithmetic7045_27 : cFastB 56 56 26 234 56 56 = 837 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_27 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_27 : buildCMid 56 56 26 234 (nmin (178 + 1) 56) 0 = cML_w23GeometryArithmetic7045_27 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_27 : buildRInf 25 837 200 1 = rIL_w23GeometryArithmetic7045_27 := by decide +kernel
private theorem w23GeometryArithmetic7045_27_0 : pluckerChunk 178 56 56 26 234 25 28 cML_w23GeometryArithmetic7045_27 rIL_w23GeometryArithmetic7045_27 837 26 264 0 0 = (245294, 6827400) := by decide +kernel
private theorem w23GeometryArithmetic7045_27_1 : pluckerChunk 178 56 56 26 234 25 28 cML_w23GeometryArithmetic7045_27 rIL_w23GeometryArithmetic7045_27 837 26 238 245294 6827400 = (1657458, 49814961) := by decide +kernel
private theorem w23GeometryArithmetic7045_27_2 : pluckerChunk 178 56 56 26 234 25 28 cML_w23GeometryArithmetic7045_27 rIL_w23GeometryArithmetic7045_27 837 26 212 1657458 49814961 = (4024378, 146672818) := by decide +kernel
private theorem w23GeometryArithmetic7045_27_3 : pluckerChunk 178 56 56 26 234 25 28 cML_w23GeometryArithmetic7045_27 rIL_w23GeometryArithmetic7045_27 837 26 186 4024378 146672818 = (5860563, 268614040) := by decide +kernel
private theorem w23GeometryArithmetic7045_27_4 : pluckerChunk 178 56 56 26 234 25 28 cML_w23GeometryArithmetic7045_27 rIL_w23GeometryArithmetic7045_27 837 26 160 5860563 268614040 = (7130936, 385888158) := by decide +kernel
private theorem w23GeometryArithmetic7045_27_5 : pluckerChunk 178 56 56 26 234 25 28 cML_w23GeometryArithmetic7045_27 rIL_w23GeometryArithmetic7045_27 837 26 134 7130936 385888158 = (7835502, 469072816) := by decide +kernel
private theorem w23GeometryArithmetic7045_27_6 : pluckerChunk 178 56 56 26 234 25 28 cML_w23GeometryArithmetic7045_27 rIL_w23GeometryArithmetic7045_27 837 26 108 7835502 469072816 = (8018446, 495204080) := by decide +kernel
private theorem w23GeometryArithmetic7045_27_7 : pluckerChunk 178 56 56 26 234 25 28 cML_w23GeometryArithmetic7045_27 rIL_w23GeometryArithmetic7045_27 837 26 82 8018446 495204080 = (8019372, 495361096) := by decide +kernel
private theorem w23GeometryArithmetic7045_27_8 : pluckerChunk 178 56 56 26 234 25 28 cML_w23GeometryArithmetic7045_27 rIL_w23GeometryArithmetic7045_27 837 26 56 8019372 495361096 = (8019372, 495361096) := by decide +kernel
private theorem w23GeometryArithmetic7045_27_9 : pluckerChunk 178 56 56 26 234 25 28 cML_w23GeometryArithmetic7045_27 rIL_w23GeometryArithmetic7045_27 837 26 30 8019372 495361096 = (8019372, 495361096) := by decide +kernel
private theorem w23GeometryArithmetic7045_27_10 : pluckerChunk 178 56 56 26 234 25 28 cML_w23GeometryArithmetic7045_27 rIL_w23GeometryArithmetic7045_27 837 26 4 8019372 495361096 = (8019372, 495361096) := by decide +kernel
private theorem w23GeometryArithmetic7045_27_11 : pluckerChunk 178 56 56 26 234 25 28 cML_w23GeometryArithmetic7045_27 rIL_w23GeometryArithmetic7045_27 837 4 0 8019372 495361096 = (8019372, 495361096) := by decide +kernel
theorem w23GeometryArithmetic7045_27 : pluckerUGFast 178 56 56 26 234 25 = (8019372, 495361096) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_27 root_w23GeometryArithmetic7045_27 cm_w23GeometryArithmetic7045_27 rl_w23GeometryArithmetic7045_27
  rw [show 56 + 234 = 26 + 264 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_27_0]
  rw [show 264 = 26 + 238 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_27_1]
  rw [show 238 = 26 + 212 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_27_2]
  rw [show 212 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_27_3]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_27_4]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_27_5]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_27_6]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_27_7]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_27_8]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_27_9]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_27_10]
  exact w23GeometryArithmetic7045_27_11

private def cML_w23GeometryArithmetic7045_28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_w23GeometryArithmetic7045_28 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836]
private theorem cMF_w23GeometryArithmetic7045_28 : cFastB 56 56 26 234 56 56 = 837 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_28 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_28 : buildCMid 56 56 26 234 (nmin (178 + 1) 56) 0 = cML_w23GeometryArithmetic7045_28 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_28 : buildRInf 19 837 200 1 = rIL_w23GeometryArithmetic7045_28 := by decide +kernel
private theorem w23GeometryArithmetic7045_28_0 : pluckerChunk 178 56 56 26 234 19 28 cML_w23GeometryArithmetic7045_28 rIL_w23GeometryArithmetic7045_28 837 26 264 0 0 = (255668, 5581932) := by decide +kernel
private theorem w23GeometryArithmetic7045_28_1 : pluckerChunk 178 56 56 26 234 19 28 cML_w23GeometryArithmetic7045_28 rIL_w23GeometryArithmetic7045_28 837 26 238 255668 5581932 = (1733976, 41704323) := by decide +kernel
private theorem w23GeometryArithmetic7045_28_2 : pluckerChunk 178 56 56 26 234 19 28 cML_w23GeometryArithmetic7045_28 rIL_w23GeometryArithmetic7045_28 837 26 212 1733976 41704323 = (4238083, 128204211) := by decide +kernel
private theorem w23GeometryArithmetic7045_28_3 : pluckerChunk 178 56 56 26 234 19 28 cML_w23GeometryArithmetic7045_28 rIL_w23GeometryArithmetic7045_28 837 26 186 4238083 128204211 = (6217294, 246564609) := by decide +kernel
private theorem w23GeometryArithmetic7045_28_4 : pluckerChunk 178 56 56 26 234 19 28 cML_w23GeometryArithmetic7045_28 rIL_w23GeometryArithmetic7045_28 837 26 160 6217294 246564609 = (7630693, 367695255) := by decide +kernel
private theorem w23GeometryArithmetic7045_28_5 : pluckerChunk 178 56 56 26 234 19 28 cML_w23GeometryArithmetic7045_28 rIL_w23GeometryArithmetic7045_28 837 26 134 7630693 367695255 = (8478280, 462173924) := by decide +kernel
private theorem w23GeometryArithmetic7045_28_6 : pluckerChunk 178 56 56 26 234 19 28 cML_w23GeometryArithmetic7045_28 rIL_w23GeometryArithmetic7045_28 837 26 108 8478280 462173924 = (8777540, 503040405) := by decide +kernel
private theorem w23GeometryArithmetic7045_28_7 : pluckerChunk 178 56 56 26 234 19 28 cML_w23GeometryArithmetic7045_28 rIL_w23GeometryArithmetic7045_28 837 26 82 8777540 503040405 = (8790679, 505150385) := by decide +kernel
private theorem w23GeometryArithmetic7045_28_8 : pluckerChunk 178 56 56 26 234 19 28 cML_w23GeometryArithmetic7045_28 rIL_w23GeometryArithmetic7045_28 837 26 56 8790679 505150385 = (8790679, 505150385) := by decide +kernel
private theorem w23GeometryArithmetic7045_28_9 : pluckerChunk 178 56 56 26 234 19 28 cML_w23GeometryArithmetic7045_28 rIL_w23GeometryArithmetic7045_28 837 26 30 8790679 505150385 = (8790679, 505150385) := by decide +kernel
private theorem w23GeometryArithmetic7045_28_10 : pluckerChunk 178 56 56 26 234 19 28 cML_w23GeometryArithmetic7045_28 rIL_w23GeometryArithmetic7045_28 837 26 4 8790679 505150385 = (8790679, 505150385) := by decide +kernel
private theorem w23GeometryArithmetic7045_28_11 : pluckerChunk 178 56 56 26 234 19 28 cML_w23GeometryArithmetic7045_28 rIL_w23GeometryArithmetic7045_28 837 4 0 8790679 505150385 = (8790679, 505150385) := by decide +kernel
theorem w23GeometryArithmetic7045_28 : pluckerUGFast 178 56 56 26 234 19 = (8790679, 505150385) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_28 root_w23GeometryArithmetic7045_28 cm_w23GeometryArithmetic7045_28 rl_w23GeometryArithmetic7045_28
  rw [show 56 + 234 = 26 + 264 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_28_0]
  rw [show 264 = 26 + 238 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_28_1]
  rw [show 238 = 26 + 212 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_28_2]
  rw [show 212 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_28_3]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_28_4]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_28_5]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_28_6]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_28_7]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_28_8]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_28_9]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_28_10]
  exact w23GeometryArithmetic7045_28_11

private theorem w23GeometryArithmetic7045_29_0 : triRankChunk 133 55 55 21 70 113 0 = 399147 := by decide +kernel
private theorem w23GeometryArithmetic7045_29_1 : triRankChunk 133 55 55 21 70 43 399147 = 3382921 := by decide +kernel
private theorem w23GeometryArithmetic7045_29_2 : triRankChunk 133 55 55 21 43 0 3382921 = 4642060 := by decide +kernel
theorem w23GeometryArithmetic7045_29 : triRankFastB 133 182 55 55 21 = 4642060 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 70 + 113 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_29_0]
  rw [show 113 = 70 + 43 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_29_1]
  exact w23GeometryArithmetic7045_29_2

end Koala7000.MiddleBanks

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w23GeometryArithmetic7045_30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 539, 560, 580, 599, 617, 634, 650, 665, 679, 692, 704, 715, 725, 734, 742, 749, 755, 760, 764, 767, 769]
private def rIL_w23GeometryArithmetic7045_30 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732]
private theorem cMF_w23GeometryArithmetic7045_30 : cFastB 55 55 21 237 55 55 = 770 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_30 : Nat.sqrt 770 = 27 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_30 : buildCMid 55 55 21 237 (nmin (182 + 1) 55) 0 = cML_w23GeometryArithmetic7045_30 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_30 : buildRInf 23 770 200 1 = rIL_w23GeometryArithmetic7045_30 := by decide +kernel
private theorem w23GeometryArithmetic7045_30_0 : pluckerChunk 182 55 55 21 237 23 27 cML_w23GeometryArithmetic7045_30 rIL_w23GeometryArithmetic7045_30 770 26 266 0 0 = (255668, 6604604) := by decide +kernel
private theorem w23GeometryArithmetic7045_30_1 : pluckerChunk 182 55 55 21 237 23 27 cML_w23GeometryArithmetic7045_30 rIL_w23GeometryArithmetic7045_30 770 26 240 255668 6604604 = (1724046, 48469893) := by decide +kernel
private theorem w23GeometryArithmetic7045_30_2 : pluckerChunk 182 55 55 21 237 23 27 cML_w23GeometryArithmetic7045_30 rIL_w23GeometryArithmetic7045_30 770 26 214 1724046 48469893 = (4018145, 140586157) := by decide +kernel
private theorem w23GeometryArithmetic7045_30_3 : pluckerChunk 182 55 55 21 237 23 27 cML_w23GeometryArithmetic7045_30 rIL_w23GeometryArithmetic7045_30 770 26 188 4018145 140586157 = (5810091, 258536912) := by decide +kernel
private theorem w23GeometryArithmetic7045_30_4 : pluckerChunk 182 55 55 21 237 23 27 cML_w23GeometryArithmetic7045_30 rIL_w23GeometryArithmetic7045_30 770 26 162 5810091 258536912 = (7081517, 375194479) := by decide +kernel
private theorem w23GeometryArithmetic7045_30_5 : pluckerChunk 182 55 55 21 237 23 27 cML_w23GeometryArithmetic7045_30 rIL_w23GeometryArithmetic7045_30 770 26 136 7081517 375194479 = (7832423, 463491812) := by decide +kernel
private theorem w23GeometryArithmetic7045_30_6 : pluckerChunk 182 55 55 21 237 23 27 cML_w23GeometryArithmetic7045_30 rIL_w23GeometryArithmetic7045_30 770 26 110 7832423 463491812 = (8080299, 498890036) := by decide +kernel
private theorem w23GeometryArithmetic7045_30_7 : pluckerChunk 182 55 55 21 237 23 27 cML_w23GeometryArithmetic7045_30 rIL_w23GeometryArithmetic7045_30 770 26 84 8080299 498890036 = (8086609, 499947944) := by decide +kernel
private theorem w23GeometryArithmetic7045_30_8 : pluckerChunk 182 55 55 21 237 23 27 cML_w23GeometryArithmetic7045_30 rIL_w23GeometryArithmetic7045_30 770 26 58 8086609 499947944 = (8086609, 499947944) := by decide +kernel
private theorem w23GeometryArithmetic7045_30_9 : pluckerChunk 182 55 55 21 237 23 27 cML_w23GeometryArithmetic7045_30 rIL_w23GeometryArithmetic7045_30 770 26 32 8086609 499947944 = (8086609, 499947944) := by decide +kernel
private theorem w23GeometryArithmetic7045_30_10 : pluckerChunk 182 55 55 21 237 23 27 cML_w23GeometryArithmetic7045_30 rIL_w23GeometryArithmetic7045_30 770 26 6 8086609 499947944 = (8086609, 499947944) := by decide +kernel
private theorem w23GeometryArithmetic7045_30_11 : pluckerChunk 182 55 55 21 237 23 27 cML_w23GeometryArithmetic7045_30 rIL_w23GeometryArithmetic7045_30 770 6 0 8086609 499947944 = (8086609, 499947944) := by decide +kernel
theorem w23GeometryArithmetic7045_30 : pluckerUGFast 182 55 55 21 237 23 = (8086609, 499947944) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_30 root_w23GeometryArithmetic7045_30 cm_w23GeometryArithmetic7045_30 rl_w23GeometryArithmetic7045_30
  rw [show 55 + 237 = 26 + 266 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_30_0]
  rw [show 266 = 26 + 240 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_30_1]
  rw [show 240 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_30_2]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_30_3]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_30_4]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_30_5]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_30_6]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_30_7]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_30_8]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_30_9]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_30_10]
  exact w23GeometryArithmetic7045_30_11

private def cML_w23GeometryArithmetic7045_31 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 539, 560, 580, 599, 617, 634, 650, 665, 679, 692, 704, 715, 725, 734, 742, 749, 755, 760, 764, 767, 769]
private def rIL_w23GeometryArithmetic7045_31 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751]
private theorem cMF_w23GeometryArithmetic7045_31 : cFastB 55 55 21 237 55 55 = 770 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_31 : Nat.sqrt 770 = 27 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_31 : buildCMid 55 55 21 237 (nmin (182 + 1) 55) 0 = cML_w23GeometryArithmetic7045_31 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_31 : buildRInf 21 770 200 1 = rIL_w23GeometryArithmetic7045_31 := by decide +kernel
private theorem w23GeometryArithmetic7045_31_0 : pluckerChunk 182 55 55 21 237 21 27 cML_w23GeometryArithmetic7045_31 rIL_w23GeometryArithmetic7045_31 770 26 266 0 0 = (259126, 6175616) := by decide +kernel
private theorem w23GeometryArithmetic7045_31_1 : pluckerChunk 182 55 55 21 237 21 27 cML_w23GeometryArithmetic7045_31 rIL_w23GeometryArithmetic7045_31 770 26 240 259126 6175616 = (1749412, 45682143) := by decide +kernel
private theorem w23GeometryArithmetic7045_31_2 : pluckerChunk 182 55 55 21 237 21 27 cML_w23GeometryArithmetic7045_31 rIL_w23GeometryArithmetic7045_31 770 26 214 1749412 45682143 = (4085531, 134550610) := by decide +kernel
private theorem w23GeometryArithmetic7045_31_3 : pluckerChunk 182 55 55 21 237 21 27 cML_w23GeometryArithmetic7045_31 rIL_w23GeometryArithmetic7045_31 770 26 188 4085531 134550610 = (5920611, 251369065) := by decide +kernel
private theorem w23GeometryArithmetic7045_31_4 : pluckerChunk 182 55 55 21 237 21 27 cML_w23GeometryArithmetic7045_31 rIL_w23GeometryArithmetic7045_31 770 26 162 5920611 251369065 = (7235171, 369137300) := by decide +kernel
private theorem w23GeometryArithmetic7045_31_5 : pluckerChunk 182 55 55 21 237 21 27 cML_w23GeometryArithmetic7045_31 rIL_w23GeometryArithmetic7045_31 770 26 136 7235171 369137300 = (8029211, 460788275) := by decide +kernel
private theorem w23GeometryArithmetic7045_31_6 : pluckerChunk 182 55 55 21 237 21 27 cML_w23GeometryArithmetic7045_31 rIL_w23GeometryArithmetic7045_31 770 26 110 8029211 460788275 = (8314886, 500987776) := by decide +kernel
private theorem w23GeometryArithmetic7045_31_7 : pluckerChunk 182 55 55 21 237 21 27 cML_w23GeometryArithmetic7045_31 rIL_w23GeometryArithmetic7045_31 770 26 84 8314886 500987776 = (8326816, 502956532) := by decide +kernel
private theorem w23GeometryArithmetic7045_31_8 : pluckerChunk 182 55 55 21 237 21 27 cML_w23GeometryArithmetic7045_31 rIL_w23GeometryArithmetic7045_31 770 26 58 8326816 502956532 = (8326816, 502956532) := by decide +kernel
private theorem w23GeometryArithmetic7045_31_9 : pluckerChunk 182 55 55 21 237 21 27 cML_w23GeometryArithmetic7045_31 rIL_w23GeometryArithmetic7045_31 770 26 32 8326816 502956532 = (8326816, 502956532) := by decide +kernel
private theorem w23GeometryArithmetic7045_31_10 : pluckerChunk 182 55 55 21 237 21 27 cML_w23GeometryArithmetic7045_31 rIL_w23GeometryArithmetic7045_31 770 26 6 8326816 502956532 = (8326816, 502956532) := by decide +kernel
private theorem w23GeometryArithmetic7045_31_11 : pluckerChunk 182 55 55 21 237 21 27 cML_w23GeometryArithmetic7045_31 rIL_w23GeometryArithmetic7045_31 770 6 0 8326816 502956532 = (8326816, 502956532) := by decide +kernel
theorem w23GeometryArithmetic7045_31 : pluckerUGFast 182 55 55 21 237 21 = (8326816, 502956532) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_31 root_w23GeometryArithmetic7045_31 cm_w23GeometryArithmetic7045_31 rl_w23GeometryArithmetic7045_31
  rw [show 55 + 237 = 26 + 266 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_31_0]
  rw [show 266 = 26 + 240 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_31_1]
  rw [show 240 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_31_2]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_31_3]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_31_4]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_31_5]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_31_6]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_31_7]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_31_8]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_31_9]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_31_10]
  exact w23GeometryArithmetic7045_31_11

private theorem w23GeometryArithmetic7045_32_0 : triRankChunk 114 47 47 17 70 87 0 = 348615 := by decide +kernel
private theorem w23GeometryArithmetic7045_32_1 : triRankChunk 114 47 47 17 70 17 348615 = 2381937 := by decide +kernel
private theorem w23GeometryArithmetic7045_32_2 : triRankChunk 114 47 47 17 17 0 2381937 = 2480775 := by decide +kernel
theorem w23GeometryArithmetic7045_32 : triRankFastB 114 156 47 47 17 = 2480775 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 70 + 87 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_32_0]
  rw [show 87 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_32_1]
  exact w23GeometryArithmetic7045_32_2

private def cML_w23GeometryArithmetic7045_33 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 422, 438, 453, 467, 480, 492, 503, 513, 522, 530, 537, 543, 548, 552, 555, 557]
private def rIL_w23GeometryArithmetic7045_33 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533]
private theorem cMF_w23GeometryArithmetic7045_33 : cFastB 47 47 17 203 47 47 = 558 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_33 : Nat.sqrt 558 = 23 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_33 : buildCMid 47 47 17 203 (nmin (156 + 1) 47) 0 = cML_w23GeometryArithmetic7045_33 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_33 : buildRInf 17 558 200 1 = rIL_w23GeometryArithmetic7045_33 := by decide +kernel
private theorem w23GeometryArithmetic7045_33_0 : pluckerChunk 156 47 47 17 203 17 23 cML_w23GeometryArithmetic7045_33 rIL_w23GeometryArithmetic7045_33 558 26 224 0 0 = (221088, 4385436) := by decide +kernel
private theorem w23GeometryArithmetic7045_33_1 : pluckerChunk 156 47 47 17 203 17 23 cML_w23GeometryArithmetic7045_33 rIL_w23GeometryArithmetic7045_33 558 26 198 221088 4385436 = (1404474, 31854895) := by decide +kernel
private theorem w23GeometryArithmetic7045_33_2 : pluckerChunk 156 47 47 17 203 17 23 cML_w23GeometryArithmetic7045_33 rIL_w23GeometryArithmetic7045_33 558 26 172 1404474 31854895 = (2746684, 86489148) := by decide +kernel
private theorem w23GeometryArithmetic7045_33_3 : pluckerChunk 156 47 47 17 203 17 23 cML_w23GeometryArithmetic7045_33 rIL_w23GeometryArithmetic7045_33 558 26 146 2746684 86489148 = (3711752, 150751567) := by decide +kernel
private theorem w23GeometryArithmetic7045_33_4 : pluckerChunk 156 47 47 17 203 17 23 cML_w23GeometryArithmetic7045_33 rIL_w23GeometryArithmetic7045_33 558 26 120 3711752 150751567 = (4299612, 205032846) := by decide +kernel
private theorem w23GeometryArithmetic7045_33_5 : pluckerChunk 156 47 47 17 203 17 23 cML_w23GeometryArithmetic7045_33 rIL_w23GeometryArithmetic7045_33 558 26 94 4299612 205032846 = (4515484, 230350062) := by decide +kernel
private theorem w23GeometryArithmetic7045_33_6 : pluckerChunk 156 47 47 17 203 17 23 cML_w23GeometryArithmetic7045_33 rIL_w23GeometryArithmetic7045_33 558 26 68 4515484 230350062 = (4523754, 231513943) := by decide +kernel
private theorem w23GeometryArithmetic7045_33_7 : pluckerChunk 156 47 47 17 203 17 23 cML_w23GeometryArithmetic7045_33 rIL_w23GeometryArithmetic7045_33 558 26 42 4523754 231513943 = (4523754, 231513943) := by decide +kernel
private theorem w23GeometryArithmetic7045_33_8 : pluckerChunk 156 47 47 17 203 17 23 cML_w23GeometryArithmetic7045_33 rIL_w23GeometryArithmetic7045_33 558 26 16 4523754 231513943 = (4523754, 231513943) := by decide +kernel
private theorem w23GeometryArithmetic7045_33_9 : pluckerChunk 156 47 47 17 203 17 23 cML_w23GeometryArithmetic7045_33 rIL_w23GeometryArithmetic7045_33 558 16 0 4523754 231513943 = (4523754, 231513943) := by decide +kernel
theorem w23GeometryArithmetic7045_33 : pluckerUGFast 156 47 47 17 203 17 = (4523754, 231513943) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_33 root_w23GeometryArithmetic7045_33 cm_w23GeometryArithmetic7045_33 rl_w23GeometryArithmetic7045_33
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_33_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_33_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_33_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_33_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_33_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_33_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_33_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_33_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_33_8]
  exact w23GeometryArithmetic7045_33_9

private theorem w23GeometryArithmetic7045_34_0 : triRankChunk 102 42 42 16 70 71 0 = 320149 := by decide +kernel
private theorem w23GeometryArithmetic7045_34_1 : triRankChunk 102 42 42 16 70 1 320149 = 1636478 := by decide +kernel
private theorem w23GeometryArithmetic7045_34_2 : triRankChunk 102 42 42 16 1 0 1636478 = 1636580 := by decide +kernel
theorem w23GeometryArithmetic7045_34 : triRankFastB 102 140 42 42 16 = 1636580 := by
  apply triRankFastB_of_chunk
  rw [show 140 + 1 = 70 + 71 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_34_0]
  rw [show 71 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_34_1]
  exact w23GeometryArithmetic7045_34_2

private def cML_w23GeometryArithmetic7045_35 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 339, 354, 368, 381, 393, 404, 414, 423, 431, 438, 444, 449, 453, 456, 458]
private def rIL_w23GeometryArithmetic7045_35 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441]
private theorem cMF_w23GeometryArithmetic7045_35 : cFastB 42 42 16 182 42 42 = 459 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_35 : Nat.sqrt 459 = 21 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_35 : buildCMid 42 42 16 182 (nmin (140 + 1) 42) 0 = cML_w23GeometryArithmetic7045_35 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_35 : buildRInf 14 459 200 1 = rIL_w23GeometryArithmetic7045_35 := by decide +kernel
private theorem w23GeometryArithmetic7045_35_0 : pluckerChunk 140 42 42 16 182 14 21 cML_w23GeometryArithmetic7045_35 rIL_w23GeometryArithmetic7045_35 459 26 198 0 0 = (198611, 3344249) := by decide +kernel
private theorem w23GeometryArithmetic7045_35_1 : pluckerChunk 140 42 42 16 182 14 21 cML_w23GeometryArithmetic7045_35 rIL_w23GeometryArithmetic7045_35 459 26 172 198611 3344249 = (1168978, 24048929) := by decide +kernel
private theorem w23GeometryArithmetic7045_35_2 : pluckerChunk 140 42 42 16 182 14 21 cML_w23GeometryArithmetic7045_35 rIL_w23GeometryArithmetic7045_35 459 26 146 1168978 24048929 = (2099634, 62743824) := by decide +kernel
private theorem w23GeometryArithmetic7045_35_3 : pluckerChunk 140 42 42 16 182 14 21 cML_w23GeometryArithmetic7045_35 rIL_w23GeometryArithmetic7045_35 459 26 120 2099634 62743824 = (2720007, 104531349) := by decide +kernel
private theorem w23GeometryArithmetic7045_35_4 : pluckerChunk 140 42 42 16 182 14 21 cML_w23GeometryArithmetic7045_35 rIL_w23GeometryArithmetic7045_35 459 26 94 2720007 104531349 = (3030112, 133278056) := by decide +kernel
private theorem w23GeometryArithmetic7045_35_5 : pluckerChunk 140 42 42 16 182 14 21 cML_w23GeometryArithmetic7045_35 rIL_w23GeometryArithmetic7045_35 459 26 68 3030112 133278056 = (3077973, 138804251) := by decide +kernel
private theorem w23GeometryArithmetic7045_35_6 : pluckerChunk 140 42 42 16 182 14 21 cML_w23GeometryArithmetic7045_35 rIL_w23GeometryArithmetic7045_35 459 26 42 3077973 138804251 = (3077973, 138804251) := by decide +kernel
private theorem w23GeometryArithmetic7045_35_7 : pluckerChunk 140 42 42 16 182 14 21 cML_w23GeometryArithmetic7045_35 rIL_w23GeometryArithmetic7045_35 459 26 16 3077973 138804251 = (3077973, 138804251) := by decide +kernel
private theorem w23GeometryArithmetic7045_35_8 : pluckerChunk 140 42 42 16 182 14 21 cML_w23GeometryArithmetic7045_35 rIL_w23GeometryArithmetic7045_35 459 16 0 3077973 138804251 = (3077973, 138804251) := by decide +kernel
theorem w23GeometryArithmetic7045_35 : pluckerUGFast 140 42 42 16 182 14 = (3077973, 138804251) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_35 root_w23GeometryArithmetic7045_35 cm_w23GeometryArithmetic7045_35 rl_w23GeometryArithmetic7045_35
  rw [show 42 + 182 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_35_0]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_35_1]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_35_2]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_35_3]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_35_4]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_35_5]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_35_6]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_35_7]
  exact w23GeometryArithmetic7045_35_8

end Koala7000.MiddleBanks

end BundlePiece5

section BundlePiece6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w23GeometryArithmetic7045_36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 339, 354, 368, 381, 393, 404, 414, 423, 431, 438, 444, 449, 453, 456, 458]
private def rIL_w23GeometryArithmetic7045_36 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433]
private theorem cMF_w23GeometryArithmetic7045_36 : cFastB 42 42 16 182 42 42 = 459 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_36 : Nat.sqrt 459 = 21 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_36 : buildCMid 42 42 16 182 (nmin (140 + 1) 42) 0 = cML_w23GeometryArithmetic7045_36 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_36 : buildRInf 16 459 200 1 = rIL_w23GeometryArithmetic7045_36 := by decide +kernel
private theorem w23GeometryArithmetic7045_36_0 : pluckerChunk 140 42 42 16 182 16 21 cML_w23GeometryArithmetic7045_36 rIL_w23GeometryArithmetic7045_36 459 26 198 0 0 = (195153, 3676413) := by decide +kernel
private theorem w23GeometryArithmetic7045_36_1 : pluckerChunk 140 42 42 16 182 16 21 cML_w23GeometryArithmetic7045_36 rIL_w23GeometryArithmetic7045_36 459 26 172 195153 3676413 = (1145568, 25918497) := by decide +kernel
private theorem w23GeometryArithmetic7045_36_2 : pluckerChunk 140 42 42 16 182 16 21 cML_w23GeometryArithmetic7045_36 rIL_w23GeometryArithmetic7045_36 459 26 146 1145568 25918497 = (2049289, 65539832) := by decide +kernel
private theorem w23GeometryArithmetic7045_36_3 : pluckerChunk 140 42 42 16 182 16 21 cML_w23GeometryArithmetic7045_36 rIL_w23GeometryArithmetic7045_36 459 26 120 2049289 65539832 = (2642726, 106853195) := by decide +kernel
private theorem w23GeometryArithmetic7045_36_4 : pluckerChunk 140 42 42 16 182 16 21 cML_w23GeometryArithmetic7045_36 rIL_w23GeometryArithmetic7045_36 459 26 94 2642726 106853195 = (2925960, 133731243) := by decide +kernel
private theorem w23GeometryArithmetic7045_36_5 : pluckerChunk 140 42 42 16 182 16 21 cML_w23GeometryArithmetic7045_36 rIL_w23GeometryArithmetic7045_36 459 26 68 2925960 133731243 = (2960780, 137822348) := by decide +kernel
private theorem w23GeometryArithmetic7045_36_6 : pluckerChunk 140 42 42 16 182 16 21 cML_w23GeometryArithmetic7045_36 rIL_w23GeometryArithmetic7045_36 459 26 42 2960780 137822348 = (2960780, 137822348) := by decide +kernel
private theorem w23GeometryArithmetic7045_36_7 : pluckerChunk 140 42 42 16 182 16 21 cML_w23GeometryArithmetic7045_36 rIL_w23GeometryArithmetic7045_36 459 26 16 2960780 137822348 = (2960780, 137822348) := by decide +kernel
private theorem w23GeometryArithmetic7045_36_8 : pluckerChunk 140 42 42 16 182 16 21 cML_w23GeometryArithmetic7045_36 rIL_w23GeometryArithmetic7045_36 459 16 0 2960780 137822348 = (2960780, 137822348) := by decide +kernel
theorem w23GeometryArithmetic7045_36 : pluckerUGFast 140 42 42 16 182 16 = (2960780, 137822348) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_36 root_w23GeometryArithmetic7045_36 cm_w23GeometryArithmetic7045_36 rl_w23GeometryArithmetic7045_36
  rw [show 42 + 182 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_36_0]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_36_1]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_36_2]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_36_3]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_36_4]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_36_5]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_36_6]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_36_7]
  exact w23GeometryArithmetic7045_36_8

private theorem w23GeometryArithmetic7045_37_0 : triRankChunk 95 38 37 14 70 61 0 = 284913 := by decide +kernel
private theorem w23GeometryArithmetic7045_37_1 : triRankChunk 95 38 37 14 61 0 284913 = 1171240 := by decide +kernel
theorem w23GeometryArithmetic7045_37 : triRankFastB 95 130 38 37 14 = 1171240 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 70 + 61 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_37_0]
  exact w23GeometryArithmetic7045_37_1

private def cML_w23GeometryArithmetic7045_38 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 284, 297, 309, 320, 330, 339, 347, 354, 360, 365, 369, 372]
private def rIL_w23GeometryArithmetic7045_38 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361]
private theorem cMF_w23GeometryArithmetic7045_38 : cFastB 38 37 14 168 37 38 = 374 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_38 : Nat.sqrt 374 = 19 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_38 : buildCMid 38 37 14 168 (nmin (130 + 1) 37) 0 = cML_w23GeometryArithmetic7045_38 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_38 : buildRInf 14 374 200 1 = rIL_w23GeometryArithmetic7045_38 := by decide +kernel
private theorem w23GeometryArithmetic7045_38_0 : pluckerChunk 130 38 37 14 168 14 19 cML_w23GeometryArithmetic7045_38 rIL_w23GeometryArithmetic7045_38 374 26 180 0 0 = (181321, 3053539) := by decide +kernel
private theorem w23GeometryArithmetic7045_38_1 : pluckerChunk 130 38 37 14 168 14 19 cML_w23GeometryArithmetic7045_38 rIL_w23GeometryArithmetic7045_38 374 26 154 181321 3053539 = (953403, 20751723) := by decide +kernel
private theorem w23GeometryArithmetic7045_38_2 : pluckerChunk 130 38 37 14 168 14 19 cML_w23GeometryArithmetic7045_38 rIL_w23GeometryArithmetic7045_38 374 26 128 953403 20751723 = (1596565, 49920096) := by decide +kernel
private theorem w23GeometryArithmetic7045_38_3 : pluckerChunk 130 38 37 14 168 14 19 cML_w23GeometryArithmetic7045_38 rIL_w23GeometryArithmetic7045_38 374 26 102 1596565 49920096 = (1986903, 77630337) := by decide +kernel
private theorem w23GeometryArithmetic7045_38_4 : pluckerChunk 130 38 37 14 168 14 19 cML_w23GeometryArithmetic7045_38 rIL_w23GeometryArithmetic7045_38 374 26 76 1986903 77630337 = (2126818, 90981561) := by decide +kernel
private theorem w23GeometryArithmetic7045_38_5 : pluckerChunk 130 38 37 14 168 14 19 cML_w23GeometryArithmetic7045_38 rIL_w23GeometryArithmetic7045_38 374 26 50 2126818 90981561 = (2130393, 91403348) := by decide +kernel
private theorem w23GeometryArithmetic7045_38_6 : pluckerChunk 130 38 37 14 168 14 19 cML_w23GeometryArithmetic7045_38 rIL_w23GeometryArithmetic7045_38 374 26 24 2130393 91403348 = (2130393, 91403348) := by decide +kernel
private theorem w23GeometryArithmetic7045_38_7 : pluckerChunk 130 38 37 14 168 14 19 cML_w23GeometryArithmetic7045_38 rIL_w23GeometryArithmetic7045_38 374 24 0 2130393 91403348 = (2130393, 91403348) := by decide +kernel
theorem w23GeometryArithmetic7045_38 : pluckerUGFast 130 38 37 14 168 14 = (2130393, 91403348) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_38 root_w23GeometryArithmetic7045_38 cm_w23GeometryArithmetic7045_38 rl_w23GeometryArithmetic7045_38
  rw [show 38 + 168 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_38_0]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_38_1]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_38_2]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_38_3]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_38_4]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_38_5]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_38_6]
  exact w23GeometryArithmetic7045_38_7

private theorem w23GeometryArithmetic7045_39_0 : triRankChunk 87 36 36 13 70 50 0 = 287053 := by decide +kernel
private theorem w23GeometryArithmetic7045_39_1 : triRankChunk 87 36 36 13 50 0 287053 = 873065 := by decide +kernel
theorem w23GeometryArithmetic7045_39 : triRankFastB 87 119 36 36 13 = 873065 := by
  apply triRankFastB_of_chunk
  rw [show 119 + 1 = 70 + 50 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_39_0]
  exact w23GeometryArithmetic7045_39_1

private def cML_w23GeometryArithmetic7045_40 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_w23GeometryArithmetic7045_40 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331]
private theorem cMF_w23GeometryArithmetic7045_40 : cFastB 36 36 13 155 36 36 = 336 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_40 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_40 : buildCMid 36 36 13 155 (nmin (119 + 1) 36) 0 = cML_w23GeometryArithmetic7045_40 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_40 : buildRInf 11 336 200 1 = rIL_w23GeometryArithmetic7045_40 := by decide +kernel
private theorem w23GeometryArithmetic7045_40_0 : pluckerChunk 119 36 36 13 155 11 18 cML_w23GeometryArithmetic7045_40 rIL_w23GeometryArithmetic7045_40 336 26 165 0 0 = (167489, 2318504) := by decide +kernel
private theorem w23GeometryArithmetic7045_40_1 : pluckerChunk 119 36 36 13 155 11 18 cML_w23GeometryArithmetic7045_40 rIL_w23GeometryArithmetic7045_40 336 26 139 167489 2318504 = (820717, 15786156) := by decide +kernel
private theorem w23GeometryArithmetic7045_40_2 : pluckerChunk 119 36 36 13 155 11 18 cML_w23GeometryArithmetic7045_40 rIL_w23GeometryArithmetic7045_40 336 26 113 820717 15786156 = (1324701, 37770014) := by decide +kernel
private theorem w23GeometryArithmetic7045_40_3 : pluckerChunk 119 36 36 13 155 11 18 cML_w23GeometryArithmetic7045_40 rIL_w23GeometryArithmetic7045_40 336 26 87 1324701 37770014 = (1601549, 56887632) := by decide +kernel
private theorem w23GeometryArithmetic7045_40_4 : pluckerChunk 119 36 36 13 155 11 18 cML_w23GeometryArithmetic7045_40 rIL_w23GeometryArithmetic7045_40 336 26 61 1601549 56887632 = (1665407, 62766793) := by decide +kernel
private theorem w23GeometryArithmetic7045_40_5 : pluckerChunk 119 36 36 13 155 11 18 cML_w23GeometryArithmetic7045_40 rIL_w23GeometryArithmetic7045_40 336 26 35 1665407 62766793 = (1665412, 62767383) := by decide +kernel
private theorem w23GeometryArithmetic7045_40_6 : pluckerChunk 119 36 36 13 155 11 18 cML_w23GeometryArithmetic7045_40 rIL_w23GeometryArithmetic7045_40 336 26 9 1665412 62767383 = (1665412, 62767383) := by decide +kernel
private theorem w23GeometryArithmetic7045_40_7 : pluckerChunk 119 36 36 13 155 11 18 cML_w23GeometryArithmetic7045_40 rIL_w23GeometryArithmetic7045_40 336 9 0 1665412 62767383 = (1665412, 62767383) := by decide +kernel
theorem w23GeometryArithmetic7045_40 : pluckerUGFast 119 36 36 13 155 11 = (1665412, 62767383) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_40 root_w23GeometryArithmetic7045_40 cm_w23GeometryArithmetic7045_40 rl_w23GeometryArithmetic7045_40
  rw [show 36 + 155 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_40_0]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_40_1]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_40_2]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_40_3]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_40_4]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_40_5]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_40_6]
  exact w23GeometryArithmetic7045_40_7

private def cML_w23GeometryArithmetic7045_41 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_w23GeometryArithmetic7045_41 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327]
private theorem cMF_w23GeometryArithmetic7045_41 : cFastB 36 36 13 155 36 36 = 336 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_41 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_41 : buildCMid 36 36 13 155 (nmin (119 + 1) 36) 0 = cML_w23GeometryArithmetic7045_41 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_41 : buildRInf 13 336 200 1 = rIL_w23GeometryArithmetic7045_41 := by decide +kernel
private theorem w23GeometryArithmetic7045_41_0 : pluckerChunk 119 36 36 13 155 13 18 cML_w23GeometryArithmetic7045_41 rIL_w23GeometryArithmetic7045_41 336 26 165 0 0 = (164031, 2598798) := by decide +kernel
private theorem w23GeometryArithmetic7045_41_1 : pluckerChunk 119 36 36 13 155 13 18 cML_w23GeometryArithmetic7045_41 rIL_w23GeometryArithmetic7045_41 336 26 139 164031 2598798 = (800081, 17074099) := by decide +kernel
private theorem w23GeometryArithmetic7045_41_2 : pluckerChunk 119 36 36 13 155 13 18 cML_w23GeometryArithmetic7045_41 rIL_w23GeometryArithmetic7045_41 336 26 113 800081 17074099 = (1283863, 39294869) := by decide +kernel
private theorem w23GeometryArithmetic7045_41_3 : pluckerChunk 119 36 36 13 155 13 18 cML_w23GeometryArithmetic7045_41 rIL_w23GeometryArithmetic7045_41 336 26 87 1283863 39294869 = (1540509, 57598894) := by decide +kernel
private theorem w23GeometryArithmetic7045_41_4 : pluckerChunk 119 36 36 13 155 13 18 cML_w23GeometryArithmetic7045_41 rIL_w23GeometryArithmetic7045_41 336 26 61 1540509 57598894 = (1590244, 62270748) := by decide +kernel
private theorem w23GeometryArithmetic7045_41_5 : pluckerChunk 119 36 36 13 155 13 18 cML_w23GeometryArithmetic7045_41 rIL_w23GeometryArithmetic7045_41 336 26 35 1590244 62270748 = (1590244, 62270748) := by decide +kernel
private theorem w23GeometryArithmetic7045_41_6 : pluckerChunk 119 36 36 13 155 13 18 cML_w23GeometryArithmetic7045_41 rIL_w23GeometryArithmetic7045_41 336 26 9 1590244 62270748 = (1590244, 62270748) := by decide +kernel
private theorem w23GeometryArithmetic7045_41_7 : pluckerChunk 119 36 36 13 155 13 18 cML_w23GeometryArithmetic7045_41 rIL_w23GeometryArithmetic7045_41 336 9 0 1590244 62270748 = (1590244, 62270748) := by decide +kernel
theorem w23GeometryArithmetic7045_41 : pluckerUGFast 119 36 36 13 155 13 = (1590244, 62270748) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_41 root_w23GeometryArithmetic7045_41 cm_w23GeometryArithmetic7045_41 rl_w23GeometryArithmetic7045_41
  rw [show 36 + 155 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_41_0]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_41_1]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_41_2]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_41_3]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_41_4]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_41_5]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_41_6]
  exact w23GeometryArithmetic7045_41_7

end Koala7000.MiddleBanks

end BundlePiece6

section BundlePiece7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w23GeometryArithmetic7045_42_0 : triRankChunk 83 34 34 13 70 44 0 = 281859 := by decide +kernel
private theorem w23GeometryArithmetic7045_42_1 : triRankChunk 83 34 34 13 44 0 281859 = 731308 := by decide +kernel
theorem w23GeometryArithmetic7045_42 : triRankFastB 83 113 34 34 13 = 731308 := by
  apply triRankFastB_of_chunk
  rw [show 113 + 1 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_42_0]
  exact w23GeometryArithmetic7045_42_1

private def cML_w23GeometryArithmetic7045_43 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_w23GeometryArithmetic7045_43 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292]
private theorem cMF_w23GeometryArithmetic7045_43 : cFastB 34 34 13 147 34 34 = 308 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_43 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_43 : buildCMid 34 34 13 147 (nmin (113 + 1) 34) 0 = cML_w23GeometryArithmetic7045_43 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_43 : buildRInf 8 308 200 1 = rIL_w23GeometryArithmetic7045_43 := by decide +kernel
private theorem w23GeometryArithmetic7045_43_0 : pluckerChunk 113 34 34 13 147 8 17 cML_w23GeometryArithmetic7045_43 rIL_w23GeometryArithmetic7045_43 308 26 155 0 0 = (162302, 1759946) := by decide +kernel
private theorem w23GeometryArithmetic7045_43_1 : pluckerChunk 113 34 34 13 147 8 17 cML_w23GeometryArithmetic7045_43 rIL_w23GeometryArithmetic7045_43 308 26 129 162302 1759946 = (756584, 12501631) := by decide +kernel
private theorem w23GeometryArithmetic7045_43_2 : pluckerChunk 113 34 34 13 147 8 17 cML_w23GeometryArithmetic7045_43 rIL_w23GeometryArithmetic7045_43 308 26 103 756584 12501631 = (1195256, 30659849) := by decide +kernel
private theorem w23GeometryArithmetic7045_43_3 : pluckerChunk 113 34 34 13 147 8 17 cML_w23GeometryArithmetic7045_43 rIL_w23GeometryArithmetic7045_43 308 26 77 1195256 30659849 = (1425720, 46019427) := by decide +kernel
private theorem w23GeometryArithmetic7045_43_4 : pluckerChunk 113 34 34 13 147 8 17 cML_w23GeometryArithmetic7045_43 rIL_w23GeometryArithmetic7045_43 308 26 51 1425720 46019427 = (1469326, 49896268) := by decide +kernel
private theorem w23GeometryArithmetic7045_43_5 : pluckerChunk 113 34 34 13 147 8 17 cML_w23GeometryArithmetic7045_43 rIL_w23GeometryArithmetic7045_43 308 26 25 1469326 49896268 = (1469326, 49896268) := by decide +kernel
private theorem w23GeometryArithmetic7045_43_6 : pluckerChunk 113 34 34 13 147 8 17 cML_w23GeometryArithmetic7045_43 rIL_w23GeometryArithmetic7045_43 308 25 0 1469326 49896268 = (1469326, 49896268) := by decide +kernel
theorem w23GeometryArithmetic7045_43 : pluckerUGFast 113 34 34 13 147 8 = (1469326, 49896268) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_43 root_w23GeometryArithmetic7045_43 cm_w23GeometryArithmetic7045_43 rl_w23GeometryArithmetic7045_43
  rw [show 34 + 147 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_43_0]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_43_1]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_43_2]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_43_3]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_43_4]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_43_5]
  exact w23GeometryArithmetic7045_43_6

private def cML_w23GeometryArithmetic7045_44 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_w23GeometryArithmetic7045_44 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303]
private theorem cMF_w23GeometryArithmetic7045_44 : cFastB 34 34 13 147 34 34 = 308 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_44 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_44 : buildCMid 34 34 13 147 (nmin (113 + 1) 34) 0 = cML_w23GeometryArithmetic7045_44 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_44 : buildRInf 13 308 200 1 = rIL_w23GeometryArithmetic7045_44 := by decide +kernel
private theorem w23GeometryArithmetic7045_44_0 : pluckerChunk 113 34 34 13 147 13 17 cML_w23GeometryArithmetic7045_44 rIL_w23GeometryArithmetic7045_44 308 26 155 0 0 = (153657, 2434746) := by decide +kernel
private theorem w23GeometryArithmetic7045_44_1 : pluckerChunk 113 34 34 13 147 13 17 cML_w23GeometryArithmetic7045_44 rIL_w23GeometryArithmetic7045_44 308 26 129 153657 2434746 = (706062, 15468542) := by decide +kernel
private theorem w23GeometryArithmetic7045_44_2 : pluckerChunk 113 34 34 13 147 13 17 cML_w23GeometryArithmetic7045_44 rIL_w23GeometryArithmetic7045_44 308 26 103 706062 15468542 = (1096062, 33979710) := by decide +kernel
private theorem w23GeometryArithmetic7045_44_3 : pluckerChunk 113 34 34 13 147 13 17 cML_w23GeometryArithmetic7045_44 rIL_w23GeometryArithmetic7045_44 308 26 77 1096062 33979710 = (1277870, 47162423) := by decide +kernel
private theorem w23GeometryArithmetic7045_44_4 : pluckerChunk 113 34 34 13 147 13 17 cML_w23GeometryArithmetic7045_44 rIL_w23GeometryArithmetic7045_44 308 26 51 1277870 47162423 = (1296173, 48885145) := by decide +kernel
private theorem w23GeometryArithmetic7045_44_5 : pluckerChunk 113 34 34 13 147 13 17 cML_w23GeometryArithmetic7045_44 rIL_w23GeometryArithmetic7045_44 308 26 25 1296173 48885145 = (1296173, 48885145) := by decide +kernel
private theorem w23GeometryArithmetic7045_44_6 : pluckerChunk 113 34 34 13 147 13 17 cML_w23GeometryArithmetic7045_44 rIL_w23GeometryArithmetic7045_44 308 25 0 1296173 48885145 = (1296173, 48885145) := by decide +kernel
theorem w23GeometryArithmetic7045_44 : pluckerUGFast 113 34 34 13 147 13 = (1296173, 48885145) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_44 root_w23GeometryArithmetic7045_44 cm_w23GeometryArithmetic7045_44 rl_w23GeometryArithmetic7045_44
  rw [show 34 + 147 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_44_0]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_44_1]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_44_2]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_44_3]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_44_4]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_44_5]
  exact w23GeometryArithmetic7045_44_6

private theorem w23GeometryArithmetic7045_45_0 : triRankChunk 79 32 32 12 70 39 0 = 256798 := by decide +kernel
private theorem w23GeometryArithmetic7045_45_1 : triRankChunk 79 32 32 12 39 0 256798 = 590222 := by decide +kernel
theorem w23GeometryArithmetic7045_45 : triRankFastB 79 108 32 32 12 = 590222 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_45_0]
  exact w23GeometryArithmetic7045_45_1

private def cML_w23GeometryArithmetic7045_46 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 207, 218, 228, 237, 245, 252, 258, 263, 267, 270, 272]
private def rIL_w23GeometryArithmetic7045_46 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258]
private theorem cMF_w23GeometryArithmetic7045_46 : cFastB 32 32 12 140 32 32 = 273 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_46 : Nat.sqrt 273 = 16 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_46 : buildCMid 32 32 12 140 (nmin (108 + 1) 32) 0 = cML_w23GeometryArithmetic7045_46 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_46 : buildRInf 7 273 200 1 = rIL_w23GeometryArithmetic7045_46 := by decide +kernel
private theorem w23GeometryArithmetic7045_46_0 : pluckerChunk 108 32 32 12 140 7 16 cML_w23GeometryArithmetic7045_46 rIL_w23GeometryArithmetic7045_46 273 26 146 0 0 = (155386, 1529772) := by decide +kernel
private theorem w23GeometryArithmetic7045_46_1 : pluckerChunk 108 32 32 12 140 7 16 cML_w23GeometryArithmetic7045_46 rIL_w23GeometryArithmetic7045_46 273 26 120 155386 1529772 = (666942, 10739040) := by decide +kernel
private theorem w23GeometryArithmetic7045_46_2 : pluckerChunk 108 32 32 12 140 7 16 cML_w23GeometryArithmetic7045_46 rIL_w23GeometryArithmetic7045_46 273 26 94 666942 10739040 = (1022661, 25660024) := by decide +kernel
private theorem w23GeometryArithmetic7045_46_3 : pluckerChunk 108 32 32 12 140 7 16 cML_w23GeometryArithmetic7045_46 rIL_w23GeometryArithmetic7045_46 273 26 68 1022661 25660024 = (1193837, 37117538) := by decide +kernel
private theorem w23GeometryArithmetic7045_46_4 : pluckerChunk 108 32 32 12 140 7 16 cML_w23GeometryArithmetic7045_46 rIL_w23GeometryArithmetic7045_46 273 26 42 1193837 37117538 = (1215032, 38989866) := by decide +kernel
private theorem w23GeometryArithmetic7045_46_5 : pluckerChunk 108 32 32 12 140 7 16 cML_w23GeometryArithmetic7045_46 rIL_w23GeometryArithmetic7045_46 273 26 16 1215032 38989866 = (1215032, 38989866) := by decide +kernel
private theorem w23GeometryArithmetic7045_46_6 : pluckerChunk 108 32 32 12 140 7 16 cML_w23GeometryArithmetic7045_46 rIL_w23GeometryArithmetic7045_46 273 16 0 1215032 38989866 = (1215032, 38989866) := by decide +kernel
theorem w23GeometryArithmetic7045_46 : pluckerUGFast 108 32 32 12 140 7 = (1215032, 38989866) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_46 root_w23GeometryArithmetic7045_46 cm_w23GeometryArithmetic7045_46 rl_w23GeometryArithmetic7045_46
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_46_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_46_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_46_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_46_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_46_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_46_5]
  exact w23GeometryArithmetic7045_46_6

private def cML_w23GeometryArithmetic7045_47 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 207, 218, 228, 237, 245, 252, 258, 263, 267, 270, 272]
private def rIL_w23GeometryArithmetic7045_47 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272]
private theorem cMF_w23GeometryArithmetic7045_47 : cFastB 32 32 12 140 32 32 = 273 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_47 : Nat.sqrt 273 = 16 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_47 : buildCMid 32 32 12 140 (nmin (108 + 1) 32) 0 = cML_w23GeometryArithmetic7045_47 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_47 : buildRInf 12 273 200 1 = rIL_w23GeometryArithmetic7045_47 := by decide +kernel
private theorem w23GeometryArithmetic7045_47_0 : pluckerChunk 108 32 32 12 140 12 16 cML_w23GeometryArithmetic7045_47 rIL_w23GeometryArithmetic7045_47 273 26 146 0 0 = (146741, 2178637) := by decide +kernel
private theorem w23GeometryArithmetic7045_47_1 : pluckerChunk 108 32 32 12 140 12 16 cML_w23GeometryArithmetic7045_47 rIL_w23GeometryArithmetic7045_47 273 26 120 146741 2178637 = (619218, 13352600) := by decide +kernel
private theorem w23GeometryArithmetic7045_47_2 : pluckerChunk 108 32 32 12 140 12 16 cML_w23GeometryArithmetic7045_47 rIL_w23GeometryArithmetic7045_47 273 26 94 619218 13352600 = (930919, 28353066) := by decide +kernel
private theorem w23GeometryArithmetic7045_47_3 : pluckerChunk 108 32 32 12 140 12 16 cML_w23GeometryArithmetic7045_47 rIL_w23GeometryArithmetic7045_47 273 26 68 930919 28353066 = (1058328, 37621183) := by decide +kernel
private theorem w23GeometryArithmetic7045_47_4 : pluckerChunk 108 32 32 12 140 12 16 cML_w23GeometryArithmetic7045_47 rIL_w23GeometryArithmetic7045_47 273 26 42 1058328 37621183 = (1064388, 38191634) := by decide +kernel
private theorem w23GeometryArithmetic7045_47_5 : pluckerChunk 108 32 32 12 140 12 16 cML_w23GeometryArithmetic7045_47 rIL_w23GeometryArithmetic7045_47 273 26 16 1064388 38191634 = (1064388, 38191634) := by decide +kernel
private theorem w23GeometryArithmetic7045_47_6 : pluckerChunk 108 32 32 12 140 12 16 cML_w23GeometryArithmetic7045_47 rIL_w23GeometryArithmetic7045_47 273 16 0 1064388 38191634 = (1064388, 38191634) := by decide +kernel
theorem w23GeometryArithmetic7045_47 : pluckerUGFast 108 32 32 12 140 12 = (1064388, 38191634) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_47 root_w23GeometryArithmetic7045_47 cm_w23GeometryArithmetic7045_47 rl_w23GeometryArithmetic7045_47
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_47_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_47_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_47_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_47_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_47_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_47_5]
  exact w23GeometryArithmetic7045_47_6

end Koala7000.MiddleBanks

end BundlePiece7

section BundlePiece8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w23GeometryArithmetic7045_48_0 : triRankChunk 76 31 31 13 70 35 0 = 259087 := by decide +kernel
private theorem w23GeometryArithmetic7045_48_1 : triRankChunk 76 31 31 13 35 0 259087 = 531072 := by decide +kernel
theorem w23GeometryArithmetic7045_48 : triRankFastB 76 104 31 31 13 = 531072 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_48_0]
  exact w23GeometryArithmetic7045_48_1

private def cML_w23GeometryArithmetic7045_49 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w23GeometryArithmetic7045_49 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258]
private theorem cMF_w23GeometryArithmetic7045_49 : cFastB 31 31 13 135 31 31 = 266 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_49 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_49 : buildCMid 31 31 13 135 (nmin (104 + 1) 31) 0 = cML_w23GeometryArithmetic7045_49 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_49 : buildRInf 7 266 200 1 = rIL_w23GeometryArithmetic7045_49 := by decide +kernel
private theorem w23GeometryArithmetic7045_49_0 : pluckerChunk 104 31 31 13 135 7 16 cML_w23GeometryArithmetic7045_49 rIL_w23GeometryArithmetic7045_49 266 26 140 0 0 = (148470, 1461900) := by decide +kernel
private theorem w23GeometryArithmetic7045_49_1 : pluckerChunk 104 31 31 13 135 7 16 cML_w23GeometryArithmetic7045_49 rIL_w23GeometryArithmetic7045_49 266 26 114 148470 1461900 = (624210, 10185345) := by decide +kernel
private theorem w23GeometryArithmetic7045_49_2 : pluckerChunk 104 31 31 13 135 7 16 cML_w23GeometryArithmetic7045_49 rIL_w23GeometryArithmetic7045_49 266 26 88 624210 10185345 = (941618, 23689550) := by decide +kernel
private theorem w23GeometryArithmetic7045_49_3 : pluckerChunk 104 31 31 13 135 7 16 cML_w23GeometryArithmetic7045_49 rIL_w23GeometryArithmetic7045_49 266 26 62 941618 23689550 = (1079360, 32941881) := by decide +kernel
private theorem w23GeometryArithmetic7045_49_4 : pluckerChunk 104 31 31 13 135 7 16 cML_w23GeometryArithmetic7045_49 rIL_w23GeometryArithmetic7045_49 266 26 36 1079360 32941881 = (1089616, 33844800) := by decide +kernel
private theorem w23GeometryArithmetic7045_49_5 : pluckerChunk 104 31 31 13 135 7 16 cML_w23GeometryArithmetic7045_49 rIL_w23GeometryArithmetic7045_49 266 26 10 1089616 33844800 = (1089616, 33844800) := by decide +kernel
private theorem w23GeometryArithmetic7045_49_6 : pluckerChunk 104 31 31 13 135 7 16 cML_w23GeometryArithmetic7045_49 rIL_w23GeometryArithmetic7045_49 266 10 0 1089616 33844800 = (1089616, 33844800) := by decide +kernel
theorem w23GeometryArithmetic7045_49 : pluckerUGFast 104 31 31 13 135 7 = (1089616, 33844800) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_49 root_w23GeometryArithmetic7045_49 cm_w23GeometryArithmetic7045_49 rl_w23GeometryArithmetic7045_49
  rw [show 31 + 135 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_49_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_49_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_49_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_49_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_49_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_49_5]
  exact w23GeometryArithmetic7045_49_6

private def cML_w23GeometryArithmetic7045_50 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w23GeometryArithmetic7045_50 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256]
private theorem cMF_w23GeometryArithmetic7045_50 : cFastB 31 31 13 135 31 31 = 266 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_50 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_50 : buildCMid 31 31 13 135 (nmin (104 + 1) 31) 0 = cML_w23GeometryArithmetic7045_50 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_50 : buildRInf 13 266 200 1 = rIL_w23GeometryArithmetic7045_50 := by decide +kernel
private theorem w23GeometryArithmetic7045_50_0 : pluckerChunk 104 31 31 13 135 13 16 cML_w23GeometryArithmetic7045_50 rIL_w23GeometryArithmetic7045_50 266 26 140 0 0 = (138096, 2188668) := by decide +kernel
private theorem w23GeometryArithmetic7045_50_1 : pluckerChunk 104 31 31 13 135 13 16 cML_w23GeometryArithmetic7045_50 rIL_w23GeometryArithmetic7045_50 266 26 114 138096 2188668 = (568208, 12960890) := by decide +kernel
private theorem w23GeometryArithmetic7045_50_2 : pluckerChunk 104 31 31 13 135 13 16 cML_w23GeometryArithmetic7045_50 rIL_w23GeometryArithmetic7045_50 266 26 88 568208 12960890 = (835566, 26251427) := by decide +kernel
private theorem w23GeometryArithmetic7045_50_3 : pluckerChunk 104 31 31 13 135 13 16 cML_w23GeometryArithmetic7045_50 rIL_w23GeometryArithmetic7045_50 266 26 62 835566 26251427 = (924893, 32824355) := by decide +kernel
private theorem w23GeometryArithmetic7045_50_4 : pluckerChunk 104 31 31 13 135 13 16 cML_w23GeometryArithmetic7045_50 rIL_w23GeometryArithmetic7045_50 266 26 36 924893 32824355 = (925884, 32919210) := by decide +kernel
private theorem w23GeometryArithmetic7045_50_5 : pluckerChunk 104 31 31 13 135 13 16 cML_w23GeometryArithmetic7045_50 rIL_w23GeometryArithmetic7045_50 266 26 10 925884 32919210 = (925884, 32919210) := by decide +kernel
private theorem w23GeometryArithmetic7045_50_6 : pluckerChunk 104 31 31 13 135 13 16 cML_w23GeometryArithmetic7045_50 rIL_w23GeometryArithmetic7045_50 266 10 0 925884 32919210 = (925884, 32919210) := by decide +kernel
theorem w23GeometryArithmetic7045_50 : pluckerUGFast 104 31 31 13 135 13 = (925884, 32919210) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_50 root_w23GeometryArithmetic7045_50 cm_w23GeometryArithmetic7045_50 rl_w23GeometryArithmetic7045_50
  rw [show 31 + 135 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_50_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_50_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_50_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_50_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_50_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_50_5]
  exact w23GeometryArithmetic7045_50_6

private theorem w23GeometryArithmetic7045_51_0 : triRankChunk 72 29 29 12 70 30 0 = 234636 := by decide +kernel
private theorem w23GeometryArithmetic7045_51_1 : triRankChunk 72 29 29 12 30 0 234636 = 421680 := by decide +kernel
theorem w23GeometryArithmetic7045_51 : triRankFastB 72 99 29 29 12 = 421680 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_51_0]
  exact w23GeometryArithmetic7045_51_1

private def cML_w23GeometryArithmetic7045_52 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w23GeometryArithmetic7045_52 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222]
private theorem cMF_w23GeometryArithmetic7045_52 : cFastB 29 29 12 128 29 29 = 234 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_52 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_52 : buildCMid 29 29 12 128 (nmin (99 + 1) 29) 0 = cML_w23GeometryArithmetic7045_52 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_52 : buildRInf 7 234 200 1 = rIL_w23GeometryArithmetic7045_52 := by decide +kernel
private theorem w23GeometryArithmetic7045_52_0 : pluckerChunk 99 29 29 12 128 7 15 cML_w23GeometryArithmetic7045_52 rIL_w23GeometryArithmetic7045_52 234 26 131 0 0 = (139825, 1377060) := by decide +kernel
private theorem w23GeometryArithmetic7045_52_1 : pluckerChunk 99 29 29 12 128 7 15 cML_w23GeometryArithmetic7045_52 rIL_w23GeometryArithmetic7045_52 234 26 105 139825 1377060 = (532390, 9083973) := by decide +kernel
private theorem w23GeometryArithmetic7045_52_2 : pluckerChunk 99 29 29 12 128 7 15 cML_w23GeometryArithmetic7045_52 rIL_w23GeometryArithmetic7045_52 234 26 79 532390 9083973 = (774814, 19854356) := by decide +kernel
private theorem w23GeometryArithmetic7045_52_3 : pluckerChunk 99 29 29 12 128 7 15 cML_w23GeometryArithmetic7045_52 rIL_w23GeometryArithmetic7045_52 234 26 53 774814 19854356 = (860335, 25695968) := by decide +kernel
private theorem w23GeometryArithmetic7045_52_4 : pluckerChunk 99 29 29 12 128 7 15 cML_w23GeometryArithmetic7045_52 rIL_w23GeometryArithmetic7045_52 234 26 27 860335 25695968 = (862149, 25857852) := by decide +kernel
private theorem w23GeometryArithmetic7045_52_5 : pluckerChunk 99 29 29 12 128 7 15 cML_w23GeometryArithmetic7045_52 rIL_w23GeometryArithmetic7045_52 234 26 1 862149 25857852 = (862149, 25857852) := by decide +kernel
private theorem w23GeometryArithmetic7045_52_6 : pluckerChunk 99 29 29 12 128 7 15 cML_w23GeometryArithmetic7045_52 rIL_w23GeometryArithmetic7045_52 234 1 0 862149 25857852 = (862149, 25857852) := by decide +kernel
theorem w23GeometryArithmetic7045_52 : pluckerUGFast 99 29 29 12 128 7 = (862149, 25857852) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_52 root_w23GeometryArithmetic7045_52 cm_w23GeometryArithmetic7045_52 rl_w23GeometryArithmetic7045_52
  rw [show 29 + 128 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_52_0]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_52_1]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_52_2]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_52_3]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_52_4]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_52_5]
  exact w23GeometryArithmetic7045_52_6

private def cML_w23GeometryArithmetic7045_53 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w23GeometryArithmetic7045_53 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228]
private theorem cMF_w23GeometryArithmetic7045_53 : cFastB 29 29 12 128 29 29 = 234 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_53 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_53 : buildCMid 29 29 12 128 (nmin (99 + 1) 29) 0 = cML_w23GeometryArithmetic7045_53 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_53 : buildRInf 12 234 200 1 = rIL_w23GeometryArithmetic7045_53 := by decide +kernel
private theorem w23GeometryArithmetic7045_53_0 : pluckerChunk 99 29 29 12 128 12 15 cML_w23GeometryArithmetic7045_53 rIL_w23GeometryArithmetic7045_53 234 26 131 0 0 = (131180, 1948120) := by decide +kernel
private theorem w23GeometryArithmetic7045_53_1 : pluckerChunk 99 29 29 12 128 12 15 cML_w23GeometryArithmetic7045_53 rIL_w23GeometryArithmetic7045_53 234 26 105 131180 1948120 = (489457, 10996471) := by decide +kernel
private theorem w23GeometryArithmetic7045_53_2 : pluckerChunk 99 29 29 12 128 12 15 cML_w23GeometryArithmetic7045_53 rIL_w23GeometryArithmetic7045_53 234 26 79 489457 10996471 = (695585, 21362138) := by decide +kernel
private theorem w23GeometryArithmetic7045_53_3 : pluckerChunk 99 29 29 12 128 12 15 cML_w23GeometryArithmetic7045_53 rIL_w23GeometryArithmetic7045_53 234 26 53 695585 21362138 = (748734, 25247923) := by decide +kernel
private theorem w23GeometryArithmetic7045_53_4 : pluckerChunk 99 29 29 12 128 12 15 cML_w23GeometryArithmetic7045_53 rIL_w23GeometryArithmetic7045_53 234 26 27 748734 25247923 = (748740, 25248510) := by decide +kernel
private theorem w23GeometryArithmetic7045_53_5 : pluckerChunk 99 29 29 12 128 12 15 cML_w23GeometryArithmetic7045_53 rIL_w23GeometryArithmetic7045_53 234 26 1 748740 25248510 = (748740, 25248510) := by decide +kernel
private theorem w23GeometryArithmetic7045_53_6 : pluckerChunk 99 29 29 12 128 12 15 cML_w23GeometryArithmetic7045_53 rIL_w23GeometryArithmetic7045_53 234 1 0 748740 25248510 = (748740, 25248510) := by decide +kernel
theorem w23GeometryArithmetic7045_53 : pluckerUGFast 99 29 29 12 128 12 = (748740, 25248510) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_53 root_w23GeometryArithmetic7045_53 cm_w23GeometryArithmetic7045_53 rl_w23GeometryArithmetic7045_53
  rw [show 29 + 128 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_53_0]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_53_1]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_53_2]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_53_3]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_53_4]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_53_5]
  exact w23GeometryArithmetic7045_53_6

end Koala7000.MiddleBanks

end BundlePiece8

section BundlePiece9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w23GeometryArithmetic7045_54_0 : triRankChunk 76 30 30 13 70 35 0 = 243732 := by decide +kernel
private theorem w23GeometryArithmetic7045_54_1 : triRankChunk 76 30 30 13 35 0 243732 = 508731 := by decide +kernel
theorem w23GeometryArithmetic7045_54 : triRankFastB 76 104 30 30 13 = 508731 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_54_0]
  exact w23GeometryArithmetic7045_54_1

private def cML_w23GeometryArithmetic7045_55 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w23GeometryArithmetic7045_55 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240]
private theorem cMF_w23GeometryArithmetic7045_55 : cFastB 30 30 13 134 30 30 = 252 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_55 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_55 : buildCMid 30 30 13 134 (nmin (104 + 1) 30) 0 = cML_w23GeometryArithmetic7045_55 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_55 : buildRInf 7 252 200 1 = rIL_w23GeometryArithmetic7045_55 := by decide +kernel
private theorem w23GeometryArithmetic7045_55_0 : pluckerChunk 104 30 30 13 134 7 15 cML_w23GeometryArithmetic7045_55 rIL_w23GeometryArithmetic7045_55 252 26 138 0 0 = (148470, 1461900) := by decide +kernel
private theorem w23GeometryArithmetic7045_55_1 : pluckerChunk 104 30 30 13 134 7 15 cML_w23GeometryArithmetic7045_55 rIL_w23GeometryArithmetic7045_55 252 26 112 148470 1461900 = (601978, 10042125) := by decide +kernel
private theorem w23GeometryArithmetic7045_55_2 : pluckerChunk 104 30 30 13 134 7 15 cML_w23GeometryArithmetic7045_55 rIL_w23GeometryArithmetic7045_55 252 26 86 601978 10042125 = (899704, 22987187) := by decide +kernel
private theorem w23GeometryArithmetic7045_55_3 : pluckerChunk 104 30 30 13 134 7 15 cML_w23GeometryArithmetic7045_55 rIL_w23GeometryArithmetic7045_55 252 26 60 899704 22987187 = (1027228, 31664977) := by decide +kernel
private theorem w23GeometryArithmetic7045_55_4 : pluckerChunk 104 30 30 13 134 7 15 cML_w23GeometryArithmetic7045_55 rIL_w23GeometryArithmetic7045_55 252 26 34 1027228 31664977 = (1035894, 32434345) := by decide +kernel
private theorem w23GeometryArithmetic7045_55_5 : pluckerChunk 104 30 30 13 134 7 15 cML_w23GeometryArithmetic7045_55 rIL_w23GeometryArithmetic7045_55 252 26 8 1035894 32434345 = (1035894, 32434345) := by decide +kernel
private theorem w23GeometryArithmetic7045_55_6 : pluckerChunk 104 30 30 13 134 7 15 cML_w23GeometryArithmetic7045_55 rIL_w23GeometryArithmetic7045_55 252 8 0 1035894 32434345 = (1035894, 32434345) := by decide +kernel
theorem w23GeometryArithmetic7045_55 : pluckerUGFast 104 30 30 13 134 7 = (1035894, 32434345) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_55 root_w23GeometryArithmetic7045_55 cm_w23GeometryArithmetic7045_55 rl_w23GeometryArithmetic7045_55
  rw [show 30 + 134 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_55_0]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_55_1]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_55_2]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_55_3]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_55_4]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_55_5]
  exact w23GeometryArithmetic7045_55_6

private def cML_w23GeometryArithmetic7045_56 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w23GeometryArithmetic7045_56 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237]
private theorem cMF_w23GeometryArithmetic7045_56 : cFastB 30 30 13 134 30 30 = 252 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_56 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_56 : buildCMid 30 30 13 134 (nmin (104 + 1) 30) 0 = cML_w23GeometryArithmetic7045_56 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_56 : buildRInf 14 252 200 1 = rIL_w23GeometryArithmetic7045_56 := by decide +kernel
private theorem w23GeometryArithmetic7045_56_0 : pluckerChunk 104 30 30 13 134 14 15 cML_w23GeometryArithmetic7045_56 rIL_w23GeometryArithmetic7045_56 252 26 138 0 0 = (136367, 2297693) := by decide +kernel
private theorem w23GeometryArithmetic7045_56_1 : pluckerChunk 104 30 30 13 134 14 15 cML_w23GeometryArithmetic7045_56 rIL_w23GeometryArithmetic7045_56 252 26 112 136367 2297693 = (539679, 13044404) := by decide +kernel
private theorem w23GeometryArithmetic7045_56_2 : pluckerChunk 104 30 30 13 134 14 15 cML_w23GeometryArithmetic7045_56 rIL_w23GeometryArithmetic7045_56 252 26 86 539679 13044404 = (783767, 25628222) := by decide +kernel
private theorem w23GeometryArithmetic7045_56_3 : pluckerChunk 104 30 30 13 134 14 15 cML_w23GeometryArithmetic7045_56 rIL_w23GeometryArithmetic7045_56 252 26 60 783767 25628222 = (859904, 31348544) := by decide +kernel
private theorem w23GeometryArithmetic7045_56_4 : pluckerChunk 104 30 30 13 134 14 15 cML_w23GeometryArithmetic7045_56 rIL_w23GeometryArithmetic7045_56 252 26 34 859904 31348544 = (860283, 31385604) := by decide +kernel
private theorem w23GeometryArithmetic7045_56_5 : pluckerChunk 104 30 30 13 134 14 15 cML_w23GeometryArithmetic7045_56 rIL_w23GeometryArithmetic7045_56 252 26 8 860283 31385604 = (860283, 31385604) := by decide +kernel
private theorem w23GeometryArithmetic7045_56_6 : pluckerChunk 104 30 30 13 134 14 15 cML_w23GeometryArithmetic7045_56 rIL_w23GeometryArithmetic7045_56 252 8 0 860283 31385604 = (860283, 31385604) := by decide +kernel
theorem w23GeometryArithmetic7045_56 : pluckerUGFast 104 30 30 13 134 14 = (860283, 31385604) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_56 root_w23GeometryArithmetic7045_56 cm_w23GeometryArithmetic7045_56 rl_w23GeometryArithmetic7045_56
  rw [show 30 + 134 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_56_0]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_56_1]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_56_2]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_56_3]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_56_4]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_56_5]
  exact w23GeometryArithmetic7045_56_6

private theorem w23GeometryArithmetic7045_57_0 : triRankChunk 68 28 28 12 70 24 0 = 238539 := by decide +kernel
private theorem w23GeometryArithmetic7045_57_1 : triRankChunk 68 28 28 12 24 0 238539 = 352998 := by decide +kernel
theorem w23GeometryArithmetic7045_57 : triRankFastB 68 93 28 28 12 = 352998 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 70 + 24 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_57_0]
  exact w23GeometryArithmetic7045_57_1

private def cML_w23GeometryArithmetic7045_58 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_w23GeometryArithmetic7045_58 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209]
private theorem cMF_w23GeometryArithmetic7045_58 : cFastB 28 28 12 121 28 28 = 221 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_58 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_58 : buildCMid 28 28 12 121 (nmin (93 + 1) 28) 0 = cML_w23GeometryArithmetic7045_58 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_58 : buildRInf 6 221 200 1 = rIL_w23GeometryArithmetic7045_58 := by decide +kernel
private theorem w23GeometryArithmetic7045_58_0 : pluckerChunk 93 28 28 12 121 6 14 cML_w23GeometryArithmetic7045_58 rIL_w23GeometryArithmetic7045_58 221 26 123 0 0 = (131180, 1161040) := by decide +kernel
private theorem w23GeometryArithmetic7045_58_1 : pluckerChunk 93 28 28 12 121 6 14 cML_w23GeometryArithmetic7045_58 rIL_w23GeometryArithmetic7045_58 221 26 97 131180 1161040 = (475776, 7699515) := by decide +kernel
private theorem w23GeometryArithmetic7045_58_2 : pluckerChunk 93 28 28 12 121 6 14 cML_w23GeometryArithmetic7045_58 rIL_w23GeometryArithmetic7045_58 221 26 71 475776 7699515 = (675781, 16446942) := by decide +kernel
private theorem w23GeometryArithmetic7045_58_3 : pluckerChunk 93 28 28 12 121 6 14 cML_w23GeometryArithmetic7045_58 rIL_w23GeometryArithmetic7045_58 221 26 45 675781 16446942 = (731115, 20134896) := by decide +kernel
private theorem w23GeometryArithmetic7045_58_4 : pluckerChunk 93 28 28 12 121 6 14 cML_w23GeometryArithmetic7045_58 rIL_w23GeometryArithmetic7045_58 221 26 19 731115 20134896 = (731251, 20146951) := by decide +kernel
private theorem w23GeometryArithmetic7045_58_5 : pluckerChunk 93 28 28 12 121 6 14 cML_w23GeometryArithmetic7045_58 rIL_w23GeometryArithmetic7045_58 221 19 0 731251 20146951 = (731251, 20146951) := by decide +kernel
theorem w23GeometryArithmetic7045_58 : pluckerUGFast 93 28 28 12 121 6 = (731251, 20146951) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_58 root_w23GeometryArithmetic7045_58 cm_w23GeometryArithmetic7045_58 rl_w23GeometryArithmetic7045_58
  rw [show 28 + 121 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_58_0]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_58_1]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_58_2]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_58_3]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_58_4]
  exact w23GeometryArithmetic7045_58_5

private def cML_w23GeometryArithmetic7045_59 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_w23GeometryArithmetic7045_59 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem cMF_w23GeometryArithmetic7045_59 : cFastB 28 28 12 121 28 28 = 221 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_59 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_59 : buildCMid 28 28 12 121 (nmin (93 + 1) 28) 0 = cML_w23GeometryArithmetic7045_59 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_59 : buildRInf 12 221 200 1 = rIL_w23GeometryArithmetic7045_59 := by decide +kernel
private theorem w23GeometryArithmetic7045_59_0 : pluckerChunk 93 28 28 12 121 12 14 cML_w23GeometryArithmetic7045_59 rIL_w23GeometryArithmetic7045_59 221 26 123 0 0 = (120806, 1794442) := by decide +kernel
private theorem w23GeometryArithmetic7045_59_1 : pluckerChunk 93 28 28 12 121 12 14 cML_w23GeometryArithmetic7045_59 rIL_w23GeometryArithmetic7045_59 221 26 97 120806 1794442 = (425582, 9665473) := by decide +kernel
private theorem w23GeometryArithmetic7045_59_2 : pluckerChunk 93 28 28 12 121 12 14 cML_w23GeometryArithmetic7045_59 rIL_w23GeometryArithmetic7045_59 221 26 71 425582 9665473 = (583727, 17700552) := by decide +kernel
private theorem w23GeometryArithmetic7045_59_3 : pluckerChunk 93 28 28 12 121 12 14 cML_w23GeometryArithmetic7045_59 rIL_w23GeometryArithmetic7045_59 221 26 45 583727 17700552 = (608922, 19521246) := by decide +kernel
private theorem w23GeometryArithmetic7045_59_4 : pluckerChunk 93 28 28 12 121 12 14 cML_w23GeometryArithmetic7045_59 rIL_w23GeometryArithmetic7045_59 221 26 19 608922 19521246 = (608922, 19521246) := by decide +kernel
private theorem w23GeometryArithmetic7045_59_5 : pluckerChunk 93 28 28 12 121 12 14 cML_w23GeometryArithmetic7045_59 rIL_w23GeometryArithmetic7045_59 221 19 0 608922 19521246 = (608922, 19521246) := by decide +kernel
theorem w23GeometryArithmetic7045_59 : pluckerUGFast 93 28 28 12 121 12 = (608922, 19521246) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_59 root_w23GeometryArithmetic7045_59 cm_w23GeometryArithmetic7045_59 rl_w23GeometryArithmetic7045_59
  rw [show 28 + 121 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_59_0]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_59_1]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_59_2]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_59_3]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_59_4]
  exact w23GeometryArithmetic7045_59_5

end Koala7000.MiddleBanks

end BundlePiece9

section BundlePiece10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w23GeometryArithmetic7045_60 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w23GeometryArithmetic7045_60 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226]
private theorem cMF_w23GeometryArithmetic7045_60 : cFastB 29 29 12 128 29 29 = 234 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_60 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_60 : buildCMid 29 29 12 128 (nmin (99 + 1) 29) 0 = cML_w23GeometryArithmetic7045_60 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_60 : buildRInf 6 234 200 1 = rIL_w23GeometryArithmetic7045_60 := by decide +kernel
private theorem w23GeometryArithmetic7045_60_0 : pluckerChunk 99 29 29 12 128 6 15 cML_w23GeometryArithmetic7045_60 rIL_w23GeometryArithmetic7045_60 234 26 131 0 0 = (141554, 1252474) := by decide +kernel
private theorem w23GeometryArithmetic7045_60_1 : pluckerChunk 99 29 29 12 128 6 15 cML_w23GeometryArithmetic7045_60 rIL_w23GeometryArithmetic7045_60 234 26 105 141554 1252474 = (541833, 8608190) := by decide +kernel
private theorem w23GeometryArithmetic7045_60_2 : pluckerChunk 99 29 29 12 128 6 15 cML_w23GeometryArithmetic7045_60 rIL_w23GeometryArithmetic7045_60 234 26 79 541833 8608190 = (792915, 19407719) := by decide +kernel
private theorem w23GeometryArithmetic7045_60_3 : pluckerChunk 99 29 29 12 128 6 15 cML_w23GeometryArithmetic7045_60 rIL_w23GeometryArithmetic7045_60 234 26 53 792915 19407719 = (886713, 25697656) := by decide +kernel
private theorem w23GeometryArithmetic7045_60_4 : pluckerChunk 99 29 29 12 128 6 15 cML_w23GeometryArithmetic7045_60 rIL_w23GeometryArithmetic7045_60 234 26 27 886713 25697656 = (889758, 25964660) := by decide +kernel
private theorem w23GeometryArithmetic7045_60_5 : pluckerChunk 99 29 29 12 128 6 15 cML_w23GeometryArithmetic7045_60 rIL_w23GeometryArithmetic7045_60 234 26 1 889758 25964660 = (889758, 25964660) := by decide +kernel
private theorem w23GeometryArithmetic7045_60_6 : pluckerChunk 99 29 29 12 128 6 15 cML_w23GeometryArithmetic7045_60 rIL_w23GeometryArithmetic7045_60 234 1 0 889758 25964660 = (889758, 25964660) := by decide +kernel
theorem w23GeometryArithmetic7045_60 : pluckerUGFast 99 29 29 12 128 6 = (889758, 25964660) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_60 root_w23GeometryArithmetic7045_60 cm_w23GeometryArithmetic7045_60 rl_w23GeometryArithmetic7045_60
  rw [show 29 + 128 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_60_0]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_60_1]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_60_2]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_60_3]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_60_4]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_60_5]
  exact w23GeometryArithmetic7045_60_6

private def cML_w23GeometryArithmetic7045_61 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w23GeometryArithmetic7045_61 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214]
private theorem cMF_w23GeometryArithmetic7045_61 : cFastB 29 29 12 128 29 29 = 234 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_61 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_61 : buildCMid 29 29 12 128 (nmin (99 + 1) 29) 0 = cML_w23GeometryArithmetic7045_61 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_61 : buildRInf 14 234 200 1 = rIL_w23GeometryArithmetic7045_61 := by decide +kernel
private theorem w23GeometryArithmetic7045_61_0 : pluckerChunk 99 29 29 12 128 14 15 cML_w23GeometryArithmetic7045_61 rIL_w23GeometryArithmetic7045_61 234 26 131 0 0 = (127722, 2152338) := by decide +kernel
private theorem w23GeometryArithmetic7045_61_1 : pluckerChunk 99 29 29 12 128 14 15 cML_w23GeometryArithmetic7045_61 rIL_w23GeometryArithmetic7045_61 234 26 105 127722 2152338 = (473523, 11595329) := by decide +kernel
private theorem w23GeometryArithmetic7045_61_2 : pluckerChunk 99 29 29 12 128 14 15 cML_w23GeometryArithmetic7045_61 rIL_w23GeometryArithmetic7045_61 234 26 79 473523 11595329 = (666911, 21710876) := by decide +kernel
private theorem w23GeometryArithmetic7045_61_3 : pluckerChunk 99 29 29 12 128 14 15 cML_w23GeometryArithmetic7045_61 rIL_w23GeometryArithmetic7045_61 234 26 53 666911 21710876 = (710242, 24946368) := by decide +kernel
private theorem w23GeometryArithmetic7045_61_4 : pluckerChunk 99 29 29 12 128 14 15 cML_w23GeometryArithmetic7045_61 rIL_w23GeometryArithmetic7045_61 234 26 27 710242 24946368 = (710242, 24946368) := by decide +kernel
private theorem w23GeometryArithmetic7045_61_5 : pluckerChunk 99 29 29 12 128 14 15 cML_w23GeometryArithmetic7045_61 rIL_w23GeometryArithmetic7045_61 234 26 1 710242 24946368 = (710242, 24946368) := by decide +kernel
private theorem w23GeometryArithmetic7045_61_6 : pluckerChunk 99 29 29 12 128 14 15 cML_w23GeometryArithmetic7045_61 rIL_w23GeometryArithmetic7045_61 234 1 0 710242 24946368 = (710242, 24946368) := by decide +kernel
theorem w23GeometryArithmetic7045_61 : pluckerUGFast 99 29 29 12 128 14 = (710242, 24946368) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_61 root_w23GeometryArithmetic7045_61 cm_w23GeometryArithmetic7045_61 rl_w23GeometryArithmetic7045_61
  rw [show 29 + 128 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_61_0]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_61_1]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_61_2]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_61_3]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_61_4]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_61_5]
  exact w23GeometryArithmetic7045_61_6

private theorem w23GeometryArithmetic7045_62_0 : triRankChunk 66 27 27 12 70 21 0 = 230948 := by decide +kernel
private theorem w23GeometryArithmetic7045_62_1 : triRankChunk 66 27 27 12 21 0 230948 = 313894 := by decide +kernel
theorem w23GeometryArithmetic7045_62 : triRankFastB 66 90 27 27 12 = 313894 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_62_0]
  exact w23GeometryArithmetic7045_62_1

private def cML_w23GeometryArithmetic7045_63 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 142, 153, 163, 172, 180, 187, 193, 198, 202, 205, 207]
private def rIL_w23GeometryArithmetic7045_63 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195]
private theorem cMF_w23GeometryArithmetic7045_63 : cFastB 27 27 12 117 27 27 = 208 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_63 : Nat.sqrt 208 = 14 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_63 : buildCMid 27 27 12 117 (nmin (90 + 1) 27) 0 = cML_w23GeometryArithmetic7045_63 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_63 : buildRInf 5 208 200 1 = rIL_w23GeometryArithmetic7045_63 := by decide +kernel
private theorem w23GeometryArithmetic7045_63_0 : pluckerChunk 90 27 27 12 117 5 14 cML_w23GeometryArithmetic7045_63 rIL_w23GeometryArithmetic7045_63 208 26 118 0 0 = (127722, 1002840) := by decide +kernel
private theorem w23GeometryArithmetic7045_63_1 : pluckerChunk 90 27 27 12 117 5 14 cML_w23GeometryArithmetic7045_63 rIL_w23GeometryArithmetic7045_63 208 26 92 127722 1002840 = (442980, 6781279) := by decide +kernel
private theorem w23GeometryArithmetic7045_63_2 : pluckerChunk 90 27 27 12 117 5 14 cML_w23GeometryArithmetic7045_63 rIL_w23GeometryArithmetic7045_63 208 26 66 442980 6781279 = (620534, 14428633) := by decide +kernel
private theorem w23GeometryArithmetic7045_63_3 : pluckerChunk 90 27 27 12 117 5 14 cML_w23GeometryArithmetic7045_63 rIL_w23GeometryArithmetic7045_63 208 26 40 620534 14428633 = (664260, 17291885) := by decide +kernel
private theorem w23GeometryArithmetic7045_63_4 : pluckerChunk 90 27 27 12 117 5 14 cML_w23GeometryArithmetic7045_63 rIL_w23GeometryArithmetic7045_63 208 26 14 664260 17291885 = (664273, 17293031) := by decide +kernel
private theorem w23GeometryArithmetic7045_63_5 : pluckerChunk 90 27 27 12 117 5 14 cML_w23GeometryArithmetic7045_63 rIL_w23GeometryArithmetic7045_63 208 14 0 664273 17293031 = (664273, 17293031) := by decide +kernel
theorem w23GeometryArithmetic7045_63 : pluckerUGFast 90 27 27 12 117 5 = (664273, 17293031) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_63 root_w23GeometryArithmetic7045_63 cm_w23GeometryArithmetic7045_63 rl_w23GeometryArithmetic7045_63
  rw [show 27 + 117 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_63_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_63_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_63_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_63_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_63_4]
  exact w23GeometryArithmetic7045_63_5

private def cML_w23GeometryArithmetic7045_64 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 142, 153, 163, 172, 180, 187, 193, 198, 202, 205, 207]
private def rIL_w23GeometryArithmetic7045_64 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem cMF_w23GeometryArithmetic7045_64 : cFastB 27 27 12 117 27 27 = 208 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_64 : Nat.sqrt 208 = 14 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_64 : buildCMid 27 27 12 117 (nmin (90 + 1) 27) 0 = cML_w23GeometryArithmetic7045_64 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_64 : buildRInf 12 208 200 1 = rIL_w23GeometryArithmetic7045_64 := by decide +kernel
private theorem w23GeometryArithmetic7045_64_0 : pluckerChunk 90 27 27 12 117 12 14 cML_w23GeometryArithmetic7045_64 rIL_w23GeometryArithmetic7045_64 208 26 118 0 0 = (115619, 1717603) := by decide +kernel
private theorem w23GeometryArithmetic7045_64_1 : pluckerChunk 90 27 27 12 117 12 14 cML_w23GeometryArithmetic7045_64 rIL_w23GeometryArithmetic7045_64 208 26 92 115619 1717603 = (385971, 8878142) := by decide +kernel
private theorem w23GeometryArithmetic7045_64_2 : pluckerChunk 90 27 27 12 117 12 14 cML_w23GeometryArithmetic7045_64 rIL_w23GeometryArithmetic7045_64 208 26 66 385971 8878142 = (516569, 15593005) := by decide +kernel
private theorem w23GeometryArithmetic7045_64_3 : pluckerChunk 90 27 27 12 117 12 14 cML_w23GeometryArithmetic7045_64 rIL_w23GeometryArithmetic7045_64 208 26 40 516569 15593005 = (531141, 16646422) := by decide +kernel
private theorem w23GeometryArithmetic7045_64_4 : pluckerChunk 90 27 27 12 117 12 14 cML_w23GeometryArithmetic7045_64 rIL_w23GeometryArithmetic7045_64 208 26 14 531141 16646422 = (531141, 16646422) := by decide +kernel
private theorem w23GeometryArithmetic7045_64_5 : pluckerChunk 90 27 27 12 117 12 14 cML_w23GeometryArithmetic7045_64 rIL_w23GeometryArithmetic7045_64 208 14 0 531141 16646422 = (531141, 16646422) := by decide +kernel
theorem w23GeometryArithmetic7045_64 : pluckerUGFast 90 27 27 12 117 12 = (531141, 16646422) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_64 root_w23GeometryArithmetic7045_64 cm_w23GeometryArithmetic7045_64 rl_w23GeometryArithmetic7045_64
  rw [show 27 + 117 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_64_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_64_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_64_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_64_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_64_4]
  exact w23GeometryArithmetic7045_64_5

private theorem w23GeometryArithmetic7045_65_0 : triRankChunk 64 25 25 11 70 19 0 = 197434 := by decide +kernel
private theorem w23GeometryArithmetic7045_65_1 : triRankChunk 64 25 25 11 19 0 197434 = 259674 := by decide +kernel
theorem w23GeometryArithmetic7045_65 : triRankFastB 64 88 25 25 11 = 259674 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_65_0]
  exact w23GeometryArithmetic7045_65_1

end Koala7000.MiddleBanks

end BundlePiece10

section BundlePiece11

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w23GeometryArithmetic7045_66 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w23GeometryArithmetic7045_66 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165]
private theorem cMF_w23GeometryArithmetic7045_66 : cFastB 25 25 11 113 25 25 = 180 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_66 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_66 : buildCMid 25 25 11 113 (nmin (88 + 1) 25) 0 = cML_w23GeometryArithmetic7045_66 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_66 : buildRInf 5 180 200 1 = rIL_w23GeometryArithmetic7045_66 := by decide +kernel
private theorem w23GeometryArithmetic7045_66_0 : pluckerChunk 88 25 25 11 113 5 13 cML_w23GeometryArithmetic7045_66 rIL_w23GeometryArithmetic7045_66 180 26 112 0 0 = (124039, 975375) := by decide +kernel
private theorem w23GeometryArithmetic7045_66_1 : pluckerChunk 88 25 25 11 113 5 13 cML_w23GeometryArithmetic7045_66 rIL_w23GeometryArithmetic7045_66 180 26 86 124039 975375 = (384080, 6192280) := by decide +kernel
private theorem w23GeometryArithmetic7045_66_2 : pluckerChunk 88 25 25 11 113 5 13 cML_w23GeometryArithmetic7045_66 rIL_w23GeometryArithmetic7045_66 180 26 60 384080 6192280 = (523180, 12453990) := by decide +kernel
private theorem w23GeometryArithmetic7045_66_3 : pluckerChunk 88 25 25 11 113 5 13 cML_w23GeometryArithmetic7045_66 rIL_w23GeometryArithmetic7045_66 180 26 34 523180 12453990 = (550360, 14264168) := by decide +kernel
private theorem w23GeometryArithmetic7045_66_4 : pluckerChunk 88 25 25 11 113 5 13 cML_w23GeometryArithmetic7045_66 rIL_w23GeometryArithmetic7045_66 180 26 8 550360 14264168 = (550360, 14264168) := by decide +kernel
private theorem w23GeometryArithmetic7045_66_5 : pluckerChunk 88 25 25 11 113 5 13 cML_w23GeometryArithmetic7045_66 rIL_w23GeometryArithmetic7045_66 180 8 0 550360 14264168 = (550360, 14264168) := by decide +kernel
theorem w23GeometryArithmetic7045_66 : pluckerUGFast 88 25 25 11 113 5 = (550360, 14264168) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_66 root_w23GeometryArithmetic7045_66 cm_w23GeometryArithmetic7045_66 rl_w23GeometryArithmetic7045_66
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_66_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_66_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_66_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_66_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_66_4]
  exact w23GeometryArithmetic7045_66_5

private def cML_w23GeometryArithmetic7045_67 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w23GeometryArithmetic7045_67 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163]
private theorem cMF_w23GeometryArithmetic7045_67 : cFastB 25 25 11 113 25 25 = 180 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_67 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_67 : buildCMid 25 25 11 113 (nmin (88 + 1) 25) 0 = cML_w23GeometryArithmetic7045_67 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_67 : buildRInf 11 180 200 1 = rIL_w23GeometryArithmetic7045_67 := by decide +kernel
private theorem w23GeometryArithmetic7045_67_0 : pluckerChunk 88 25 25 11 113 11 13 cML_w23GeometryArithmetic7045_67 rIL_w23GeometryArithmetic7045_67 180 26 112 0 0 = (113683, 1576443) := by decide +kernel
private theorem w23GeometryArithmetic7045_67_1 : pluckerChunk 88 25 25 11 113 11 13 cML_w23GeometryArithmetic7045_67 rIL_w23GeometryArithmetic7045_67 180 26 86 113683 1576443 = (340096, 7718326) := by decide +kernel
private theorem w23GeometryArithmetic7045_67_2 : pluckerChunk 88 25 25 11 113 11 13 cML_w23GeometryArithmetic7045_67 rIL_w23GeometryArithmetic7045_67 180 26 60 340096 7718326 = (444824, 13161472) := by decide +kernel
private theorem w23GeometryArithmetic7045_67_3 : pluckerChunk 88 25 25 11 113 11 13 cML_w23GeometryArithmetic7045_67 rIL_w23GeometryArithmetic7045_67 180 26 34 444824 13161472 = (453975, 13824600) := by decide +kernel
private theorem w23GeometryArithmetic7045_67_4 : pluckerChunk 88 25 25 11 113 11 13 cML_w23GeometryArithmetic7045_67 rIL_w23GeometryArithmetic7045_67 180 26 8 453975 13824600 = (453975, 13824600) := by decide +kernel
private theorem w23GeometryArithmetic7045_67_5 : pluckerChunk 88 25 25 11 113 11 13 cML_w23GeometryArithmetic7045_67 rIL_w23GeometryArithmetic7045_67 180 8 0 453975 13824600 = (453975, 13824600) := by decide +kernel
theorem w23GeometryArithmetic7045_67 : pluckerUGFast 88 25 25 11 113 11 = (453975, 13824600) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_67 root_w23GeometryArithmetic7045_67 cm_w23GeometryArithmetic7045_67 rl_w23GeometryArithmetic7045_67
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_67_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_67_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_67_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_67_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_67_4]
  exact w23GeometryArithmetic7045_67_5

private theorem w23GeometryArithmetic7045_68_0 : triRankChunk 61 24 24 10 70 15 0 = 182655 := by decide +kernel
private theorem w23GeometryArithmetic7045_68_1 : triRankChunk 61 24 24 10 15 0 182655 = 216040 := by decide +kernel
theorem w23GeometryArithmetic7045_68 : triRankFastB 61 84 24 24 10 = 216040 := by
  apply triRankFastB_of_chunk
  rw [show 84 + 1 = 70 + 15 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_68_0]
  exact w23GeometryArithmetic7045_68_1

private def cML_w23GeometryArithmetic7045_69 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w23GeometryArithmetic7045_69 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151]
private theorem cMF_w23GeometryArithmetic7045_69 : cFastB 24 24 10 108 24 24 = 165 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_69 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_69 : buildCMid 24 24 10 108 (nmin (84 + 1) 24) 0 = cML_w23GeometryArithmetic7045_69 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_69 : buildRInf 5 165 200 1 = rIL_w23GeometryArithmetic7045_69 := by decide +kernel
private theorem w23GeometryArithmetic7045_69_0 : pluckerChunk 84 24 24 10 108 5 12 cML_w23GeometryArithmetic7045_69 rIL_w23GeometryArithmetic7045_69 165 26 106 0 0 = (115712, 919150) := by decide +kernel
private theorem w23GeometryArithmetic7045_69_1 : pluckerChunk 84 24 24 10 108 5 12 cML_w23GeometryArithmetic7045_69 rIL_w23GeometryArithmetic7045_69 165 26 80 115712 919150 = (334567, 5517046) := by decide +kernel
private theorem w23GeometryArithmetic7045_69_2 : pluckerChunk 84 24 24 10 108 5 12 cML_w23GeometryArithmetic7045_69 rIL_w23GeometryArithmetic7045_69 165 26 54 334567 5517046 = (442272, 10451976) := by decide +kernel
private theorem w23GeometryArithmetic7045_69_3 : pluckerChunk 84 24 24 10 108 5 12 cML_w23GeometryArithmetic7045_69 rIL_w23GeometryArithmetic7045_69 165 26 28 442272 10451976 = (456002, 11364737) := by decide +kernel
private theorem w23GeometryArithmetic7045_69_4 : pluckerChunk 84 24 24 10 108 5 12 cML_w23GeometryArithmetic7045_69 rIL_w23GeometryArithmetic7045_69 165 26 2 456002 11364737 = (456002, 11364737) := by decide +kernel
private theorem w23GeometryArithmetic7045_69_5 : pluckerChunk 84 24 24 10 108 5 12 cML_w23GeometryArithmetic7045_69 rIL_w23GeometryArithmetic7045_69 165 2 0 456002 11364737 = (456002, 11364737) := by decide +kernel
theorem w23GeometryArithmetic7045_69 : pluckerUGFast 84 24 24 10 108 5 = (456002, 11364737) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_69 root_w23GeometryArithmetic7045_69 cm_w23GeometryArithmetic7045_69 rl_w23GeometryArithmetic7045_69
  rw [show 24 + 108 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_69_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_69_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_69_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_69_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_69_4]
  exact w23GeometryArithmetic7045_69_5

private def cML_w23GeometryArithmetic7045_70 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w23GeometryArithmetic7045_70 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159]
private theorem cMF_w23GeometryArithmetic7045_70 : cFastB 24 24 10 108 24 24 = 165 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_70 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_70 : buildCMid 24 24 10 108 (nmin (84 + 1) 24) 0 = cML_w23GeometryArithmetic7045_70 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_70 : buildRInf 10 165 200 1 = rIL_w23GeometryArithmetic7045_70 := by decide +kernel
private theorem w23GeometryArithmetic7045_70_0 : pluckerChunk 84 24 24 10 108 10 12 cML_w23GeometryArithmetic7045_70 rIL_w23GeometryArithmetic7045_70 165 26 106 0 0 = (107150, 1389375) := by decide +kernel
private theorem w23GeometryArithmetic7045_70_1 : pluckerChunk 84 24 24 10 108 10 12 cML_w23GeometryArithmetic7045_70 rIL_w23GeometryArithmetic7045_70 165 26 80 107150 1389375 = (300082, 6588251) := by decide +kernel
private theorem w23GeometryArithmetic7045_70_2 : pluckerChunk 84 24 24 10 108 10 12 cML_w23GeometryArithmetic7045_70 rIL_w23GeometryArithmetic7045_70 165 26 54 300082 6588251 = (381491, 10778083) := by decide +kernel
private theorem w23GeometryArithmetic7045_70_3 : pluckerChunk 84 24 24 10 108 10 12 cML_w23GeometryArithmetic7045_70 rIL_w23GeometryArithmetic7045_70 165 26 28 381491 10778083 = (385482, 11064408) := by decide +kernel
private theorem w23GeometryArithmetic7045_70_4 : pluckerChunk 84 24 24 10 108 10 12 cML_w23GeometryArithmetic7045_70 rIL_w23GeometryArithmetic7045_70 165 26 2 385482 11064408 = (385482, 11064408) := by decide +kernel
private theorem w23GeometryArithmetic7045_70_5 : pluckerChunk 84 24 24 10 108 10 12 cML_w23GeometryArithmetic7045_70 rIL_w23GeometryArithmetic7045_70 165 2 0 385482 11064408 = (385482, 11064408) := by decide +kernel
theorem w23GeometryArithmetic7045_70 : pluckerUGFast 84 24 24 10 108 10 = (385482, 11064408) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_70 root_w23GeometryArithmetic7045_70 cm_w23GeometryArithmetic7045_70 rl_w23GeometryArithmetic7045_70
  rw [show 24 + 108 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_70_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_70_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_70_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_70_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_70_4]
  exact w23GeometryArithmetic7045_70_5

private theorem w23GeometryArithmetic7045_71_0 : triRankChunk 63 26 26 12 70 17 0 = 219365 := by decide +kernel
private theorem w23GeometryArithmetic7045_71_1 : triRankChunk 63 26 26 12 17 0 219365 = 267640 := by decide +kernel
theorem w23GeometryArithmetic7045_71 : triRankFastB 63 86 26 26 12 = 267640 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_71_0]
  exact w23GeometryArithmetic7045_71_1

end Koala7000.MiddleBanks

end BundlePiece11

section BundlePiece12

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w23GeometryArithmetic7045_72 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192, 194]
private def rIL_w23GeometryArithmetic7045_72 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180]
private theorem cMF_w23GeometryArithmetic7045_72 : cFastB 26 26 12 112 26 26 = 195 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_72 : Nat.sqrt 195 = 13 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_72 : buildCMid 26 26 12 112 (nmin (86 + 1) 26) 0 = cML_w23GeometryArithmetic7045_72 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_72 : buildRInf 5 195 200 1 = rIL_w23GeometryArithmetic7045_72 := by decide +kernel
private theorem w23GeometryArithmetic7045_72_0 : pluckerChunk 86 26 26 12 112 5 13 cML_w23GeometryArithmetic7045_72 rIL_w23GeometryArithmetic7045_72 195 26 112 0 0 = (120806, 948800) := by decide +kernel
private theorem w23GeometryArithmetic7045_72_1 : pluckerChunk 86 26 26 12 112 5 13 cML_w23GeometryArithmetic7045_72 rIL_w23GeometryArithmetic7045_72 195 26 86 120806 948800 = (394946, 6174637) := by decide +kernel
private theorem w23GeometryArithmetic7045_72_2 : pluckerChunk 86 26 26 12 112 5 13 cML_w23GeometryArithmetic7045_72 rIL_w23GeometryArithmetic7045_72 195 26 60 394946 6174637 = (538531, 12466962) := by decide +kernel
private theorem w23GeometryArithmetic7045_72_3 : pluckerChunk 86 26 26 12 112 5 13 cML_w23GeometryArithmetic7045_72 rIL_w23GeometryArithmetic7045_72 195 26 34 538531 12466962 = (563846, 14117229) := by decide +kernel
private theorem w23GeometryArithmetic7045_72_4 : pluckerChunk 86 26 26 12 112 5 13 cML_w23GeometryArithmetic7045_72 rIL_w23GeometryArithmetic7045_72 195 26 8 563846 14117229 = (563846, 14117229) := by decide +kernel
private theorem w23GeometryArithmetic7045_72_5 : pluckerChunk 86 26 26 12 112 5 13 cML_w23GeometryArithmetic7045_72 rIL_w23GeometryArithmetic7045_72 195 8 0 563846 14117229 = (563846, 14117229) := by decide +kernel
theorem w23GeometryArithmetic7045_72 : pluckerUGFast 86 26 26 12 112 5 = (563846, 14117229) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_72 root_w23GeometryArithmetic7045_72 cm_w23GeometryArithmetic7045_72 rl_w23GeometryArithmetic7045_72
  rw [show 26 + 112 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_72_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_72_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_72_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_72_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_72_4]
  exact w23GeometryArithmetic7045_72_5

private def cML_w23GeometryArithmetic7045_73 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192, 194]
private def rIL_w23GeometryArithmetic7045_73 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186]
private theorem cMF_w23GeometryArithmetic7045_73 : cFastB 26 26 12 112 26 26 = 195 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_73 : Nat.sqrt 195 = 13 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_73 : buildCMid 26 26 12 112 (nmin (86 + 1) 26) 0 = cML_w23GeometryArithmetic7045_73 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_73 : buildRInf 12 195 200 1 = rIL_w23GeometryArithmetic7045_73 := by decide +kernel
private theorem w23GeometryArithmetic7045_73_0 : pluckerChunk 86 26 26 12 112 12 13 cML_w23GeometryArithmetic7045_73 rIL_w23GeometryArithmetic7045_73 195 26 112 0 0 = (108703, 1615151) := by decide +kernel
private theorem w23GeometryArithmetic7045_73_1 : pluckerChunk 86 26 26 12 112 12 13 cML_w23GeometryArithmetic7045_73 rIL_w23GeometryArithmetic7045_73 195 26 86 108703 1615151 = (340862, 7922644) := by decide +kernel
private theorem w23GeometryArithmetic7045_73_2 : pluckerChunk 86 26 26 12 112 12 13 cML_w23GeometryArithmetic7045_73 rIL_w23GeometryArithmetic7045_73 195 26 60 340862 7922644 = (441199, 13121263) := by decide +kernel
private theorem w23GeometryArithmetic7045_73_3 : pluckerChunk 86 26 26 12 112 12 13 cML_w23GeometryArithmetic7045_73 rIL_w23GeometryArithmetic7045_73 195 26 34 441199 13121263 = (447116, 13549000) := by decide +kernel
private theorem w23GeometryArithmetic7045_73_4 : pluckerChunk 86 26 26 12 112 12 13 cML_w23GeometryArithmetic7045_73 rIL_w23GeometryArithmetic7045_73 195 26 8 447116 13549000 = (447116, 13549000) := by decide +kernel
private theorem w23GeometryArithmetic7045_73_5 : pluckerChunk 86 26 26 12 112 12 13 cML_w23GeometryArithmetic7045_73 rIL_w23GeometryArithmetic7045_73 195 8 0 447116 13549000 = (447116, 13549000) := by decide +kernel
theorem w23GeometryArithmetic7045_73 : pluckerUGFast 86 26 26 12 112 12 = (447116, 13549000) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_73 root_w23GeometryArithmetic7045_73 cm_w23GeometryArithmetic7045_73 rl_w23GeometryArithmetic7045_73
  rw [show 26 + 112 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_73_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_73_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_73_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_73_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_73_4]
  exact w23GeometryArithmetic7045_73_5

private theorem w23GeometryArithmetic7045_74_0 : triRankChunk 65 26 26 11 70 20 0 = 211865 := by decide +kernel
private theorem w23GeometryArithmetic7045_74_1 : triRankChunk 65 26 26 11 20 0 211865 = 283355 := by decide +kernel
theorem w23GeometryArithmetic7045_74 : triRankFastB 65 89 26 26 11 = 283355 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_74_0]
  exact w23GeometryArithmetic7045_74_1

private def cML_w23GeometryArithmetic7045_75 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w23GeometryArithmetic7045_75 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180]
private theorem cMF_w23GeometryArithmetic7045_75 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_75 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_75 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_w23GeometryArithmetic7045_75 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_75 : buildRInf 5 192 200 1 = rIL_w23GeometryArithmetic7045_75 := by decide +kernel
private theorem w23GeometryArithmetic7045_75_0 : pluckerChunk 89 26 26 11 115 5 13 cML_w23GeometryArithmetic7045_75 rIL_w23GeometryArithmetic7045_75 192 26 115 0 0 = (125765, 988880) := by decide +kernel
private theorem w23GeometryArithmetic7045_75_1 : pluckerChunk 89 26 26 11 115 5 13 cML_w23GeometryArithmetic7045_75 rIL_w23GeometryArithmetic7045_75 192 26 89 125765 988880 = (410113, 6455223) := by decide +kernel
private theorem w23GeometryArithmetic7045_75_2 : pluckerChunk 89 26 26 11 115 5 13 cML_w23GeometryArithmetic7045_75 rIL_w23GeometryArithmetic7045_75 192 26 63 410113 6455223 = (565905, 13328895) := by decide +kernel
private theorem w23GeometryArithmetic7045_75_3 : pluckerChunk 89 26 26 11 115 5 13 cML_w23GeometryArithmetic7045_75 rIL_w23GeometryArithmetic7045_75 192 26 37 565905 13328895 = (600085, 15588519) := by decide +kernel
private theorem w23GeometryArithmetic7045_75_4 : pluckerChunk 89 26 26 11 115 5 13 cML_w23GeometryArithmetic7045_75 rIL_w23GeometryArithmetic7045_75 192 26 11 600085 15588519 = (600085, 15588519) := by decide +kernel
private theorem w23GeometryArithmetic7045_75_5 : pluckerChunk 89 26 26 11 115 5 13 cML_w23GeometryArithmetic7045_75 rIL_w23GeometryArithmetic7045_75 192 11 0 600085 15588519 = (600085, 15588519) := by decide +kernel
theorem w23GeometryArithmetic7045_75 : pluckerUGFast 89 26 26 11 115 5 = (600085, 15588519) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_75 root_w23GeometryArithmetic7045_75 cm_w23GeometryArithmetic7045_75 rl_w23GeometryArithmetic7045_75
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_75_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_75_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_75_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_75_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_75_4]
  exact w23GeometryArithmetic7045_75_5

private def cML_w23GeometryArithmetic7045_76 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w23GeometryArithmetic7045_76 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189]
private theorem cMF_w23GeometryArithmetic7045_76 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_76 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_76 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_w23GeometryArithmetic7045_76 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_76 : buildRInf 13 192 200 1 = rIL_w23GeometryArithmetic7045_76 := by decide +kernel
private theorem w23GeometryArithmetic7045_76_0 : pluckerChunk 89 26 26 11 115 13 13 cML_w23GeometryArithmetic7045_76 rIL_w23GeometryArithmetic7045_76 192 26 115 0 0 = (111957, 1776496) := by decide +kernel
private theorem w23GeometryArithmetic7045_76_1 : pluckerChunk 89 26 26 11 115 13 13 cML_w23GeometryArithmetic7045_76 rIL_w23GeometryArithmetic7045_76 192 26 89 111957 1776496 = (349933, 8520819) := by decide +kernel
private theorem w23GeometryArithmetic7045_76_2 : pluckerChunk 89 26 26 11 115 13 13 cML_w23GeometryArithmetic7045_76 rIL_w23GeometryArithmetic7045_76 192 26 63 349933 8520819 = (458094, 14271260) := by decide +kernel
private theorem w23GeometryArithmetic7045_76_3 : pluckerChunk 89 26 26 11 115 13 13 cML_w23GeometryArithmetic7045_76 rIL_w23GeometryArithmetic7045_76 192 26 37 458094 14271260 = (466668, 14903505) := by decide +kernel
private theorem w23GeometryArithmetic7045_76_4 : pluckerChunk 89 26 26 11 115 13 13 cML_w23GeometryArithmetic7045_76 rIL_w23GeometryArithmetic7045_76 192 26 11 466668 14903505 = (466668, 14903505) := by decide +kernel
private theorem w23GeometryArithmetic7045_76_5 : pluckerChunk 89 26 26 11 115 13 13 cML_w23GeometryArithmetic7045_76 rIL_w23GeometryArithmetic7045_76 192 11 0 466668 14903505 = (466668, 14903505) := by decide +kernel
theorem w23GeometryArithmetic7045_76 : pluckerUGFast 89 26 26 11 115 13 = (466668, 14903505) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_76 root_w23GeometryArithmetic7045_76 cm_w23GeometryArithmetic7045_76 rl_w23GeometryArithmetic7045_76
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_76_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_76_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_76_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_76_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_76_4]
  exact w23GeometryArithmetic7045_76_5

private def cML_w23GeometryArithmetic7045_77 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w23GeometryArithmetic7045_77 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163]
private theorem cMF_w23GeometryArithmetic7045_77 : cFastB 24 24 10 108 24 24 = 165 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_77 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_77 : buildCMid 24 24 10 108 (nmin (84 + 1) 24) 0 = cML_w23GeometryArithmetic7045_77 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_77 : buildRInf 11 165 200 1 = rIL_w23GeometryArithmetic7045_77 := by decide +kernel
private theorem w23GeometryArithmetic7045_77_0 : pluckerChunk 84 24 24 10 108 11 12 cML_w23GeometryArithmetic7045_77 rIL_w23GeometryArithmetic7045_77 165 26 106 0 0 = (105441, 1472957) := by decide +kernel
private theorem w23GeometryArithmetic7045_77_1 : pluckerChunk 84 24 24 10 108 11 12 cML_w23GeometryArithmetic7045_77 rIL_w23GeometryArithmetic7045_77 165 26 80 105441 1472957 = (293827, 6745000) := by decide +kernel
private theorem w23GeometryArithmetic7045_77_2 : pluckerChunk 84 24 24 10 108 11 12 cML_w23GeometryArithmetic7045_77 rIL_w23GeometryArithmetic7045_77 165 26 54 293827 6745000 = (370709, 10773032) := by decide +kernel
private theorem w23GeometryArithmetic7045_77_3 : pluckerChunk 84 24 24 10 108 11 12 cML_w23GeometryArithmetic7045_77 rIL_w23GeometryArithmetic7045_77 165 26 28 370709 10773032 = (373684, 10989375) := by decide +kernel
private theorem w23GeometryArithmetic7045_77_4 : pluckerChunk 84 24 24 10 108 11 12 cML_w23GeometryArithmetic7045_77 rIL_w23GeometryArithmetic7045_77 165 26 2 373684 10989375 = (373684, 10989375) := by decide +kernel
private theorem w23GeometryArithmetic7045_77_5 : pluckerChunk 84 24 24 10 108 11 12 cML_w23GeometryArithmetic7045_77 rIL_w23GeometryArithmetic7045_77 165 2 0 373684 10989375 = (373684, 10989375) := by decide +kernel
theorem w23GeometryArithmetic7045_77 : pluckerUGFast 84 24 24 10 108 11 = (373684, 10989375) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_77 root_w23GeometryArithmetic7045_77 cm_w23GeometryArithmetic7045_77 rl_w23GeometryArithmetic7045_77
  rw [show 24 + 108 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_77_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_77_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_77_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_77_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_77_4]
  exact w23GeometryArithmetic7045_77_5

end Koala7000.MiddleBanks

end BundlePiece12

section BundlePiece13

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w23GeometryArithmetic7045_78_0 : triRankChunk 61 24 24 10 70 14 0 = 187824 := by decide +kernel
private theorem w23GeometryArithmetic7045_78_1 : triRankChunk 61 24 24 10 14 0 187824 = 216039 := by decide +kernel
theorem w23GeometryArithmetic7045_78 : triRankFastB 61 83 24 24 10 = 216039 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_78_0]
  exact w23GeometryArithmetic7045_78_1

private def cML_w23GeometryArithmetic7045_79 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w23GeometryArithmetic7045_79 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152]
private theorem cMF_w23GeometryArithmetic7045_79 : cFastB 24 24 10 107 24 24 = 165 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_79 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_79 : buildCMid 24 24 10 107 (nmin (83 + 1) 24) 0 = cML_w23GeometryArithmetic7045_79 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_79 : buildRInf 4 165 200 1 = rIL_w23GeometryArithmetic7045_79 := by decide +kernel
private theorem w23GeometryArithmetic7045_79_0 : pluckerChunk 83 24 24 10 107 4 12 cML_w23GeometryArithmetic7045_79 rIL_w23GeometryArithmetic7045_79 165 26 105 0 0 = (115723, 802822) := by decide +kernel
private theorem w23GeometryArithmetic7045_79_1 : pluckerChunk 83 24 24 10 107 4 12 cML_w23GeometryArithmetic7045_79 rIL_w23GeometryArithmetic7045_79 165 26 79 115723 802822 = (336608, 5121620) := by decide +kernel
private theorem w23GeometryArithmetic7045_79_2 : pluckerChunk 83 24 24 10 107 4 12 cML_w23GeometryArithmetic7045_79 rIL_w23GeometryArithmetic7045_79 165 26 53 336608 5121620 = (446679, 9993123) := by decide +kernel
private theorem w23GeometryArithmetic7045_79_3 : pluckerChunk 83 24 24 10 107 4 12 cML_w23GeometryArithmetic7045_79 rIL_w23GeometryArithmetic7045_79 165 26 27 446679 9993123 = (461774, 10974124) := by decide +kernel
private theorem w23GeometryArithmetic7045_79_4 : pluckerChunk 83 24 24 10 107 4 12 cML_w23GeometryArithmetic7045_79 rIL_w23GeometryArithmetic7045_79 165 26 1 461774 10974124 = (461774, 10974124) := by decide +kernel
private theorem w23GeometryArithmetic7045_79_5 : pluckerChunk 83 24 24 10 107 4 12 cML_w23GeometryArithmetic7045_79 rIL_w23GeometryArithmetic7045_79 165 1 0 461774 10974124 = (461774, 10974124) := by decide +kernel
theorem w23GeometryArithmetic7045_79 : pluckerUGFast 83 24 24 10 107 4 = (461774, 10974124) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_79 root_w23GeometryArithmetic7045_79 cm_w23GeometryArithmetic7045_79 rl_w23GeometryArithmetic7045_79
  rw [show 24 + 107 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_79_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_79_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_79_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_79_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_79_4]
  exact w23GeometryArithmetic7045_79_5

private def cML_w23GeometryArithmetic7045_80 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w23GeometryArithmetic7045_80 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163]
private theorem cMF_w23GeometryArithmetic7045_80 : cFastB 24 24 10 107 24 24 = 165 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_80 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_80 : buildCMid 24 24 10 107 (nmin (83 + 1) 24) 0 = cML_w23GeometryArithmetic7045_80 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_80 : buildRInf 11 165 200 1 = rIL_w23GeometryArithmetic7045_80 := by decide +kernel
private theorem w23GeometryArithmetic7045_80_0 : pluckerChunk 83 24 24 10 107 11 12 cML_w23GeometryArithmetic7045_80 rIL_w23GeometryArithmetic7045_80 165 26 105 0 0 = (103736, 1449203) := by decide +kernel
private theorem w23GeometryArithmetic7045_80_1 : pluckerChunk 83 24 24 10 107 11 12 cML_w23GeometryArithmetic7045_80 rIL_w23GeometryArithmetic7045_80 165 26 79 103736 1449203 = (287832, 6596462) := by decide +kernel
private theorem w23GeometryArithmetic7045_80_2 : pluckerChunk 83 24 24 10 107 11 12 cML_w23GeometryArithmetic7045_80 rIL_w23GeometryArithmetic7045_80 165 26 53 287832 6596462 = (360466, 10390803) := by decide +kernel
private theorem w23GeometryArithmetic7045_80_3 : pluckerChunk 83 24 24 10 107 11 12 cML_w23GeometryArithmetic7045_80 rIL_w23GeometryArithmetic7045_80 165 26 27 360466 10390803 = (362671, 10550991) := by decide +kernel
private theorem w23GeometryArithmetic7045_80_4 : pluckerChunk 83 24 24 10 107 11 12 cML_w23GeometryArithmetic7045_80 rIL_w23GeometryArithmetic7045_80 165 26 1 362671 10550991 = (362671, 10550991) := by decide +kernel
private theorem w23GeometryArithmetic7045_80_5 : pluckerChunk 83 24 24 10 107 11 12 cML_w23GeometryArithmetic7045_80 rIL_w23GeometryArithmetic7045_80 165 1 0 362671 10550991 = (362671, 10550991) := by decide +kernel
theorem w23GeometryArithmetic7045_80 : pluckerUGFast 83 24 24 10 107 11 = (362671, 10550991) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_80 root_w23GeometryArithmetic7045_80 cm_w23GeometryArithmetic7045_80 rl_w23GeometryArithmetic7045_80
  rw [show 24 + 107 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_80_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_80_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_80_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_80_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_80_4]
  exact w23GeometryArithmetic7045_80_5

private def cML_w23GeometryArithmetic7045_81 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w23GeometryArithmetic7045_81 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191]
private theorem cMF_w23GeometryArithmetic7045_81 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_81 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_81 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_w23GeometryArithmetic7045_81 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_81 : buildRInf 14 192 200 1 = rIL_w23GeometryArithmetic7045_81 := by decide +kernel
private theorem w23GeometryArithmetic7045_81_0 : pluckerChunk 89 26 26 11 115 14 13 cML_w23GeometryArithmetic7045_81 rIL_w23GeometryArithmetic7045_81 192 26 115 0 0 = (110231, 1859414) := by decide +kernel
private theorem w23GeometryArithmetic7045_81_1 : pluckerChunk 89 26 26 11 115 14 13 cML_w23GeometryArithmetic7045_81 rIL_w23GeometryArithmetic7045_81 192 26 89 110231 1859414 = (343141, 8691818) := by decide +kernel
private theorem w23GeometryArithmetic7045_81_2 : pluckerChunk 89 26 26 11 115 14 13 cML_w23GeometryArithmetic7045_81 rIL_w23GeometryArithmetic7045_81 192 26 63 343141 8691818 = (446236, 14267077) := by decide +kernel
private theorem w23GeometryArithmetic7045_81_3 : pluckerChunk 89 26 26 11 115 14 13 cML_w23GeometryArithmetic7045_81 rIL_w23GeometryArithmetic7045_81 192 26 37 446236 14267077 = (453200, 14786657) := by decide +kernel
private theorem w23GeometryArithmetic7045_81_4 : pluckerChunk 89 26 26 11 115 14 13 cML_w23GeometryArithmetic7045_81 rIL_w23GeometryArithmetic7045_81 192 26 11 453200 14786657 = (453200, 14786657) := by decide +kernel
private theorem w23GeometryArithmetic7045_81_5 : pluckerChunk 89 26 26 11 115 14 13 cML_w23GeometryArithmetic7045_81 rIL_w23GeometryArithmetic7045_81 192 11 0 453200 14786657 = (453200, 14786657) := by decide +kernel
theorem w23GeometryArithmetic7045_81 : pluckerUGFast 89 26 26 11 115 14 = (453200, 14786657) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_81 root_w23GeometryArithmetic7045_81 cm_w23GeometryArithmetic7045_81 rl_w23GeometryArithmetic7045_81
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_81_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_81_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_81_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_81_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_81_4]
  exact w23GeometryArithmetic7045_81_5

private theorem w23GeometryArithmetic7045_82_0 : triRankChunk 63 25 25 11 70 17 0 = 202853 := by decide +kernel
private theorem w23GeometryArithmetic7045_82_1 : triRankChunk 63 25 25 11 17 0 202853 = 250403 := by decide +kernel
theorem w23GeometryArithmetic7045_82 : triRankFastB 63 86 25 25 11 = 250403 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_82_0]
  exact w23GeometryArithmetic7045_82_1

private def cML_w23GeometryArithmetic7045_83 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w23GeometryArithmetic7045_83 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_w23GeometryArithmetic7045_83 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_83 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_83 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_w23GeometryArithmetic7045_83 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_83 : buildRInf 4 180 200 1 = rIL_w23GeometryArithmetic7045_83 := by decide +kernel
private theorem w23GeometryArithmetic7045_83_0 : pluckerChunk 86 25 25 11 111 4 13 cML_w23GeometryArithmetic7045_83 rIL_w23GeometryArithmetic7045_83 180 26 110 0 0 = (122313, 839557) := by decide +kernel
private theorem w23GeometryArithmetic7045_83_1 : pluckerChunk 86 25 25 11 111 4 13 cML_w23GeometryArithmetic7045_83 rIL_w23GeometryArithmetic7045_83 180 26 84 122313 839557 = (379888, 5629208) := by decide +kernel
private theorem w23GeometryArithmetic7045_83_2 : pluckerChunk 86 25 25 11 111 4 13 cML_w23GeometryArithmetic7045_83 rIL_w23GeometryArithmetic7045_83 180 26 58 379888 5629208 = (517038, 11575278) := by decide +kernel
private theorem w23GeometryArithmetic7045_83_3 : pluckerChunk 86 25 25 11 111 4 13 cML_w23GeometryArithmetic7045_83 rIL_w23GeometryArithmetic7045_83 180 26 32 517038 11575278 = (543258, 13275384) := by decide +kernel
private theorem w23GeometryArithmetic7045_83_4 : pluckerChunk 86 25 25 11 111 4 13 cML_w23GeometryArithmetic7045_83 rIL_w23GeometryArithmetic7045_83 180 26 6 543258 13275384 = (543258, 13275384) := by decide +kernel
private theorem w23GeometryArithmetic7045_83_5 : pluckerChunk 86 25 25 11 111 4 13 cML_w23GeometryArithmetic7045_83 rIL_w23GeometryArithmetic7045_83 180 6 0 543258 13275384 = (543258, 13275384) := by decide +kernel
theorem w23GeometryArithmetic7045_83 : pluckerUGFast 86 25 25 11 111 4 = (543258, 13275384) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_83 root_w23GeometryArithmetic7045_83 cm_w23GeometryArithmetic7045_83 rl_w23GeometryArithmetic7045_83
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_83_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_83_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_83_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_83_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_83_4]
  exact w23GeometryArithmetic7045_83_5

end Koala7000.MiddleBanks

end BundlePiece13

section BundlePiece14

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w23GeometryArithmetic7045_84 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w23GeometryArithmetic7045_84 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168]
private theorem cMF_w23GeometryArithmetic7045_84 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_84 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_84 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_w23GeometryArithmetic7045_84 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_84 : buildRInf 13 180 200 1 = rIL_w23GeometryArithmetic7045_84 := by decide +kernel
private theorem w23GeometryArithmetic7045_84_0 : pluckerChunk 86 25 25 11 111 13 13 cML_w23GeometryArithmetic7045_84 rIL_w23GeometryArithmetic7045_84 180 26 110 0 0 = (106779, 1694557) := by decide +kernel
private theorem w23GeometryArithmetic7045_84_1 : pluckerChunk 86 25 25 11 111 13 13 cML_w23GeometryArithmetic7045_84 rIL_w23GeometryArithmetic7045_84 180 26 84 106779 1694557 = (314239, 7729673) := by decide +kernel
private theorem w23GeometryArithmetic7045_84_2 : pluckerChunk 86 25 25 11 111 13 13 cML_w23GeometryArithmetic7045_84 rIL_w23GeometryArithmetic7045_84 180 26 58 314239 7729673 = (400052, 12326258) := by decide +kernel
private theorem w23GeometryArithmetic7045_84_3 : pluckerChunk 86 25 25 11 111 13 13 cML_w23GeometryArithmetic7045_84 rIL_w23GeometryArithmetic7045_84 180 26 32 400052 12326258 = (403767, 12601065) := by decide +kernel
private theorem w23GeometryArithmetic7045_84_4 : pluckerChunk 86 25 25 11 111 13 13 cML_w23GeometryArithmetic7045_84 rIL_w23GeometryArithmetic7045_84 180 26 6 403767 12601065 = (403767, 12601065) := by decide +kernel
private theorem w23GeometryArithmetic7045_84_5 : pluckerChunk 86 25 25 11 111 13 13 cML_w23GeometryArithmetic7045_84 rIL_w23GeometryArithmetic7045_84 180 6 0 403767 12601065 = (403767, 12601065) := by decide +kernel
theorem w23GeometryArithmetic7045_84 : pluckerUGFast 86 25 25 11 111 13 = (403767, 12601065) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_84 root_w23GeometryArithmetic7045_84 cm_w23GeometryArithmetic7045_84 rl_w23GeometryArithmetic7045_84
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_84_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_84_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_84_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_84_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_84_4]
  exact w23GeometryArithmetic7045_84_5

private theorem w23GeometryArithmetic7045_85_0 : triRankChunk 60 24 24 11 70 13 0 = 188528 := by decide +kernel
private theorem w23GeometryArithmetic7045_85_1 : triRankChunk 60 24 24 11 13 0 188528 = 211685 := by decide +kernel
theorem w23GeometryArithmetic7045_85 : triRankFastB 60 82 24 24 11 = 211685 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_85_0]
  exact w23GeometryArithmetic7045_85_1

private def cML_w23GeometryArithmetic7045_86 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 113, 123, 132, 140, 147, 153, 158, 162, 165, 167]
private def rIL_w23GeometryArithmetic7045_86 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_w23GeometryArithmetic7045_86 : cFastB 24 24 11 106 24 24 = 168 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_86 : Nat.sqrt 168 = 12 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_86 : buildCMid 24 24 11 106 (nmin (82 + 1) 24) 0 = cML_w23GeometryArithmetic7045_86 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_86 : buildRInf 4 168 200 1 = rIL_w23GeometryArithmetic7045_86 := by decide +kernel
private theorem w23GeometryArithmetic7045_86_0 : pluckerChunk 82 24 24 11 106 4 12 cML_w23GeometryArithmetic7045_86 rIL_w23GeometryArithmetic7045_86 168 26 104 0 0 = (114647, 792082) := by decide +kernel
private theorem w23GeometryArithmetic7045_86_1 : pluckerChunk 82 24 24 11 106 4 12 cML_w23GeometryArithmetic7045_86 rIL_w23GeometryArithmetic7045_86 168 26 78 114647 792082 = (335738, 5081098) := by decide +kernel
private theorem w23GeometryArithmetic7045_86_2 : pluckerChunk 82 24 24 11 106 4 12 cML_w23GeometryArithmetic7045_86 rIL_w23GeometryArithmetic7045_86 168 26 52 335738 5081098 = (444028, 9848848) := by decide +kernel
private theorem w23GeometryArithmetic7045_86_3 : pluckerChunk 82 24 24 11 106 4 12 cML_w23GeometryArithmetic7045_86 rIL_w23GeometryArithmetic7045_86 168 26 26 444028 9848848 = (457668, 10729764) := by decide +kernel
private theorem w23GeometryArithmetic7045_86_4 : pluckerChunk 82 24 24 11 106 4 12 cML_w23GeometryArithmetic7045_86 rIL_w23GeometryArithmetic7045_86 168 26 0 457668 10729764 = (457668, 10729764) := by decide +kernel
theorem w23GeometryArithmetic7045_86 : pluckerUGFast 82 24 24 11 106 4 = (457668, 10729764) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_86 root_w23GeometryArithmetic7045_86 cm_w23GeometryArithmetic7045_86 rl_w23GeometryArithmetic7045_86
  rw [show 24 + 106 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_86_0]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_86_1]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_86_2]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_86_3]
  exact w23GeometryArithmetic7045_86_4

private def cML_w23GeometryArithmetic7045_87 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 113, 123, 132, 140, 147, 153, 158, 162, 165, 167]
private def rIL_w23GeometryArithmetic7045_87 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166]
private theorem cMF_w23GeometryArithmetic7045_87 : cFastB 24 24 11 106 24 24 = 168 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_87 : Nat.sqrt 168 = 12 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_87 : buildCMid 24 24 11 106 (nmin (82 + 1) 24) 0 = cML_w23GeometryArithmetic7045_87 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_87 : buildRInf 12 168 200 1 = rIL_w23GeometryArithmetic7045_87 := by decide +kernel
private theorem w23GeometryArithmetic7045_87_0 : pluckerChunk 82 24 24 11 106 12 12 cML_w23GeometryArithmetic7045_87 rIL_w23GeometryArithmetic7045_87 168 26 104 0 0 = (100877, 1507666) := by decide +kernel
private theorem w23GeometryArithmetic7045_87_1 : pluckerChunk 82 24 24 11 106 12 12 cML_w23GeometryArithmetic7045_87 rIL_w23GeometryArithmetic7045_87 168 26 78 100877 1507666 = (279865, 6668894) := by decide +kernel
private theorem w23GeometryArithmetic7045_87_2 : pluckerChunk 82 24 24 11 106 12 12 cML_w23GeometryArithmetic7045_87 rIL_w23GeometryArithmetic7045_87 168 26 52 279865 6668894 = (345537, 10137683) := by decide +kernel
private theorem w23GeometryArithmetic7045_87_3 : pluckerChunk 82 24 24 11 106 12 12 cML_w23GeometryArithmetic7045_87 rIL_w23GeometryArithmetic7045_87 168 26 26 345537 10137683 = (346652, 10219625) := by decide +kernel
private theorem w23GeometryArithmetic7045_87_4 : pluckerChunk 82 24 24 11 106 12 12 cML_w23GeometryArithmetic7045_87 rIL_w23GeometryArithmetic7045_87 168 26 0 346652 10219625 = (346652, 10219625) := by decide +kernel
theorem w23GeometryArithmetic7045_87 : pluckerUGFast 82 24 24 11 106 12 = (346652, 10219625) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_87 root_w23GeometryArithmetic7045_87 cm_w23GeometryArithmetic7045_87 rl_w23GeometryArithmetic7045_87
  rw [show 24 + 106 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_87_0]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_87_1]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_87_2]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_87_3]
  exact w23GeometryArithmetic7045_87_4

private theorem w23GeometryArithmetic7045_88_0 : triRankChunk 66 26 26 11 70 21 0 = 212775 := by decide +kernel
private theorem w23GeometryArithmetic7045_88_1 : triRankChunk 66 26 26 11 21 0 212775 = 293531 := by decide +kernel
theorem w23GeometryArithmetic7045_88 : triRankFastB 66 90 26 26 11 = 293531 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_88_0]
  exact w23GeometryArithmetic7045_88_1

private def cML_w23GeometryArithmetic7045_89 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w23GeometryArithmetic7045_89 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem cMF_w23GeometryArithmetic7045_89 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_89 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_89 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_w23GeometryArithmetic7045_89 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_89 : buildRInf 4 192 200 1 = rIL_w23GeometryArithmetic7045_89 := by decide +kernel
private theorem w23GeometryArithmetic7045_89_0 : pluckerChunk 90 26 26 11 116 4 13 cML_w23GeometryArithmetic7045_89 rIL_w23GeometryArithmetic7045_89 192 26 116 0 0 = (129217, 886673) := by decide +kernel
private theorem w23GeometryArithmetic7045_89_1 : pluckerChunk 90 26 26 11 116 4 13 cML_w23GeometryArithmetic7045_89 rIL_w23GeometryArithmetic7045_89 192 26 90 129217 886673 = (425857, 6172002) := by decide +kernel
private theorem w23GeometryArithmetic7045_89_2 : pluckerChunk 90 26 26 11 116 4 13 cML_w23GeometryArithmetic7045_89 rIL_w23GeometryArithmetic7045_89 192 26 64 425857 6172002 = (594675, 13362224) := by decide +kernel
private theorem w23GeometryArithmetic7045_89_3 : pluckerChunk 90 26 26 11 116 4 13 cML_w23GeometryArithmetic7045_89 rIL_w23GeometryArithmetic7045_89 192 26 38 594675 13362224 = (638897, 16243544) := by decide +kernel
private theorem w23GeometryArithmetic7045_89_4 : pluckerChunk 90 26 26 11 116 4 13 cML_w23GeometryArithmetic7045_89 rIL_w23GeometryArithmetic7045_89 192 26 12 638897 16243544 = (638947, 16247891) := by decide +kernel
private theorem w23GeometryArithmetic7045_89_5 : pluckerChunk 90 26 26 11 116 4 13 cML_w23GeometryArithmetic7045_89 rIL_w23GeometryArithmetic7045_89 192 12 0 638947 16247891 = (638947, 16247891) := by decide +kernel
theorem w23GeometryArithmetic7045_89 : pluckerUGFast 90 26 26 11 116 4 = (638947, 16247891) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_89 root_w23GeometryArithmetic7045_89 cm_w23GeometryArithmetic7045_89 rl_w23GeometryArithmetic7045_89
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_89_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_89_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_89_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_89_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_89_4]
  exact w23GeometryArithmetic7045_89_5

end Koala7000.MiddleBanks

end BundlePiece14

section BundlePiece15

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w23GeometryArithmetic7045_90 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w23GeometryArithmetic7045_90 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w23GeometryArithmetic7045_90 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_90 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_90 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_w23GeometryArithmetic7045_90 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_90 : buildRInf 15 192 200 1 = rIL_w23GeometryArithmetic7045_90 := by decide +kernel
private theorem w23GeometryArithmetic7045_90_0 : pluckerChunk 90 26 26 11 116 15 13 cML_w23GeometryArithmetic7045_90 rIL_w23GeometryArithmetic7045_90 192 26 116 0 0 = (110231, 1969645) := by decide +kernel
private theorem w23GeometryArithmetic7045_90_1 : pluckerChunk 90 26 26 11 116 15 13 cML_w23GeometryArithmetic7045_90 rIL_w23GeometryArithmetic7045_90 192 26 90 110231 1969645 = (343116, 9035459) := by decide +kernel
private theorem w23GeometryArithmetic7045_90_2 : pluckerChunk 90 26 26 11 116 15 13 cML_w23GeometryArithmetic7045_90 rIL_w23GeometryArithmetic7045_90 192 26 64 343116 9035459 = (446185, 14713006) := by decide +kernel
private theorem w23GeometryArithmetic7045_90_3 : pluckerChunk 90 26 26 11 116 15 13 cML_w23GeometryArithmetic7045_90 rIL_w23GeometryArithmetic7045_90 192 26 38 446185 14713006 = (453136, 15238607) := by decide +kernel
private theorem w23GeometryArithmetic7045_90_4 : pluckerChunk 90 26 26 11 116 15 13 cML_w23GeometryArithmetic7045_90 rIL_w23GeometryArithmetic7045_90 192 26 12 453136 15238607 = (453136, 15238607) := by decide +kernel
private theorem w23GeometryArithmetic7045_90_5 : pluckerChunk 90 26 26 11 116 15 13 cML_w23GeometryArithmetic7045_90 rIL_w23GeometryArithmetic7045_90 192 12 0 453136 15238607 = (453136, 15238607) := by decide +kernel
theorem w23GeometryArithmetic7045_90 : pluckerUGFast 90 26 26 11 116 15 = (453136, 15238607) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_90 root_w23GeometryArithmetic7045_90 cm_w23GeometryArithmetic7045_90 rl_w23GeometryArithmetic7045_90
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_90_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_90_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_90_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_90_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_90_4]
  exact w23GeometryArithmetic7045_90_5

private theorem w23GeometryArithmetic7045_91_0 : triRankChunk 63 25 25 12 70 17 0 = 205172 := by decide +kernel
private theorem w23GeometryArithmetic7045_91_1 : triRankChunk 63 25 25 12 17 0 205172 = 253161 := by decide +kernel
theorem w23GeometryArithmetic7045_91 : triRankFastB 63 86 25 25 12 = 253161 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_91_0]
  exact w23GeometryArithmetic7045_91_1

private def cML_w23GeometryArithmetic7045_92 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 116, 127, 137, 146, 154, 161, 167, 172, 176, 179, 181]
private def rIL_w23GeometryArithmetic7045_92 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem cMF_w23GeometryArithmetic7045_92 : cFastB 25 25 12 111 25 25 = 182 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_92 : Nat.sqrt 182 = 13 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_92 : buildCMid 25 25 12 111 (nmin (86 + 1) 25) 0 = cML_w23GeometryArithmetic7045_92 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_92 : buildRInf 4 182 200 1 = rIL_w23GeometryArithmetic7045_92 := by decide +kernel
private theorem w23GeometryArithmetic7045_92_0 : pluckerChunk 86 25 25 12 111 4 13 cML_w23GeometryArithmetic7045_92 rIL_w23GeometryArithmetic7045_92 182 26 110 0 0 = (122535, 839775) := by decide +kernel
private theorem w23GeometryArithmetic7045_92_1 : pluckerChunk 86 25 25 12 111 4 13 cML_w23GeometryArithmetic7045_92 rIL_w23GeometryArithmetic7045_92 182 26 84 122535 839775 = (383368, 5667179) := by decide +kernel
private theorem w23GeometryArithmetic7045_92_2 : pluckerChunk 86 25 25 12 111 4 13 cML_w23GeometryArithmetic7045_92 rIL_w23GeometryArithmetic7045_92 182 26 58 383368 5667179 = (522468, 11684138) := by decide +kernel
private theorem w23GeometryArithmetic7045_92_3 : pluckerChunk 86 25 25 12 111 4 13 cML_w23GeometryArithmetic7045_92 rIL_w23GeometryArithmetic7045_92 182 26 32 522468 11684138 = (549288, 13420609) := by decide +kernel
private theorem w23GeometryArithmetic7045_92_4 : pluckerChunk 86 25 25 12 111 4 13 cML_w23GeometryArithmetic7045_92 rIL_w23GeometryArithmetic7045_92 182 26 6 549288 13420609 = (549288, 13420609) := by decide +kernel
private theorem w23GeometryArithmetic7045_92_5 : pluckerChunk 86 25 25 12 111 4 13 cML_w23GeometryArithmetic7045_92 rIL_w23GeometryArithmetic7045_92 182 6 0 549288 13420609 = (549288, 13420609) := by decide +kernel
theorem w23GeometryArithmetic7045_92 : pluckerUGFast 86 25 25 12 111 4 = (549288, 13420609) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_92 root_w23GeometryArithmetic7045_92 cm_w23GeometryArithmetic7045_92 rl_w23GeometryArithmetic7045_92
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_92_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_92_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_92_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_92_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_92_4]
  exact w23GeometryArithmetic7045_92_5

private def cML_w23GeometryArithmetic7045_93 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 116, 127, 137, 146, 154, 161, 167, 172, 176, 179, 181]
private def rIL_w23GeometryArithmetic7045_93 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w23GeometryArithmetic7045_93 : cFastB 25 25 12 111 25 25 = 182 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_93 : Nat.sqrt 182 = 13 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_93 : buildCMid 25 25 12 111 (nmin (86 + 1) 25) 0 = cML_w23GeometryArithmetic7045_93 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_93 : buildRInf 14 182 200 1 = rIL_w23GeometryArithmetic7045_93 := by decide +kernel
private theorem w23GeometryArithmetic7045_93_0 : pluckerChunk 86 25 25 12 111 14 13 cML_w23GeometryArithmetic7045_93 rIL_w23GeometryArithmetic7045_93 182 26 110 0 0 = (105245, 1774415) := by decide +kernel
private theorem w23GeometryArithmetic7045_93_1 : pluckerChunk 86 25 25 12 111 14 13 cML_w23GeometryArithmetic7045_93 rIL_w23GeometryArithmetic7045_93 182 26 84 105245 1774415 = (310522, 7934807) := by decide +kernel
private theorem w23GeometryArithmetic7045_93_2 : pluckerChunk 86 25 25 12 111 14 13 cML_w23GeometryArithmetic7045_93 rIL_w23GeometryArithmetic7045_93 182 26 58 310522 7934807 = (392841, 12410017) := by decide +kernel
private theorem w23GeometryArithmetic7045_93_3 : pluckerChunk 86 25 25 12 111 14 13 cML_w23GeometryArithmetic7045_93 rIL_w23GeometryArithmetic7045_93 182 26 32 392841 12410017 = (395726, 12625822) := by decide +kernel
private theorem w23GeometryArithmetic7045_93_4 : pluckerChunk 86 25 25 12 111 14 13 cML_w23GeometryArithmetic7045_93 rIL_w23GeometryArithmetic7045_93 182 26 6 395726 12625822 = (395726, 12625822) := by decide +kernel
private theorem w23GeometryArithmetic7045_93_5 : pluckerChunk 86 25 25 12 111 14 13 cML_w23GeometryArithmetic7045_93 rIL_w23GeometryArithmetic7045_93 182 6 0 395726 12625822 = (395726, 12625822) := by decide +kernel
theorem w23GeometryArithmetic7045_93 : pluckerUGFast 86 25 25 12 111 14 = (395726, 12625822) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_93 root_w23GeometryArithmetic7045_93 cm_w23GeometryArithmetic7045_93 rl_w23GeometryArithmetic7045_93
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_93_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_93_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_93_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_93_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_93_4]
  exact w23GeometryArithmetic7045_93_5

private def cML_w23GeometryArithmetic7045_94 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w23GeometryArithmetic7045_94 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w23GeometryArithmetic7045_94 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_94 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_94 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_w23GeometryArithmetic7045_94 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_94 : buildRInf 14 180 200 1 = rIL_w23GeometryArithmetic7045_94 := by decide +kernel
private theorem w23GeometryArithmetic7045_94_0 : pluckerChunk 86 25 25 11 111 14 13 cML_w23GeometryArithmetic7045_94 rIL_w23GeometryArithmetic7045_94 180 26 110 0 0 = (105053, 1772297) := by decide +kernel
private theorem w23GeometryArithmetic7045_94_1 : pluckerChunk 86 25 25 11 111 14 13 cML_w23GeometryArithmetic7045_94 rIL_w23GeometryArithmetic7045_94 180 26 84 105053 1772297 = (307806, 7869478) := by decide +kernel
private theorem w23GeometryArithmetic7045_94_2 : pluckerChunk 86 25 25 11 111 14 13 cML_w23GeometryArithmetic7045_94 rIL_w23GeometryArithmetic7045_94 180 26 58 307806 7869478 = (388955, 12286109) := by decide +kernel
private theorem w23GeometryArithmetic7045_94_3 : pluckerChunk 86 25 25 11 111 14 13 cML_w23GeometryArithmetic7045_94 rIL_w23GeometryArithmetic7045_94 180 26 32 388955 12286109 = (391750, 12495459) := by decide +kernel
private theorem w23GeometryArithmetic7045_94_4 : pluckerChunk 86 25 25 11 111 14 13 cML_w23GeometryArithmetic7045_94 rIL_w23GeometryArithmetic7045_94 180 26 6 391750 12495459 = (391750, 12495459) := by decide +kernel
private theorem w23GeometryArithmetic7045_94_5 : pluckerChunk 86 25 25 11 111 14 13 cML_w23GeometryArithmetic7045_94 rIL_w23GeometryArithmetic7045_94 180 6 0 391750 12495459 = (391750, 12495459) := by decide +kernel
theorem w23GeometryArithmetic7045_94 : pluckerUGFast 86 25 25 11 111 14 = (391750, 12495459) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_94 root_w23GeometryArithmetic7045_94 cm_w23GeometryArithmetic7045_94 rl_w23GeometryArithmetic7045_94
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_94_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_94_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_94_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_94_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_94_4]
  exact w23GeometryArithmetic7045_94_5

private theorem w23GeometryArithmetic7045_95_0 : triRankChunk 60 23 23 10 70 13 0 = 173822 := by decide +kernel
private theorem w23GeometryArithmetic7045_95_1 : triRankChunk 60 23 23 10 13 0 173822 = 196834 := by decide +kernel
theorem w23GeometryArithmetic7045_95 : triRankFastB 60 82 23 23 10 = 196834 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_95_0]
  exact w23GeometryArithmetic7045_95_1

end Koala7000.MiddleBanks

end BundlePiece15

section BundlePiece16

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w23GeometryArithmetic7045_96 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_w23GeometryArithmetic7045_96 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152]
private theorem cMF_w23GeometryArithmetic7045_96 : cFastB 23 23 10 105 23 23 = 154 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_96 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_96 : buildCMid 23 23 10 105 (nmin (82 + 1) 23) 0 = cML_w23GeometryArithmetic7045_96 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_96 : buildRInf 4 154 200 1 = rIL_w23GeometryArithmetic7045_96 := by decide +kernel
private theorem w23GeometryArithmetic7045_96_0 : pluckerChunk 82 23 23 10 105 4 12 cML_w23GeometryArithmetic7045_96 rIL_w23GeometryArithmetic7045_96 154 26 102 0 0 = (112610, 790336) := by decide +kernel
private theorem w23GeometryArithmetic7045_96_1 : pluckerChunk 82 23 23 10 105 4 12 cML_w23GeometryArithmetic7045_96 rIL_w23GeometryArithmetic7045_96 154 26 76 112610 790336 = (313074, 4882326) := by decide +kernel
private theorem w23GeometryArithmetic7045_96_2 : pluckerChunk 82 23 23 10 105 4 12 cML_w23GeometryArithmetic7045_96 rIL_w23GeometryArithmetic7045_96 154 26 50 313074 4882326 = (409846, 9247531) := by decide +kernel
private theorem w23GeometryArithmetic7045_96_3 : pluckerChunk 82 23 23 10 105 4 12 cML_w23GeometryArithmetic7045_96 rIL_w23GeometryArithmetic7045_96 154 26 24 409846 9247531 = (421054, 9981669) := by decide +kernel
private theorem w23GeometryArithmetic7045_96_4 : pluckerChunk 82 23 23 10 105 4 12 cML_w23GeometryArithmetic7045_96 rIL_w23GeometryArithmetic7045_96 154 24 0 421054 9981669 = (421054, 9981669) := by decide +kernel
theorem w23GeometryArithmetic7045_96 : pluckerUGFast 82 23 23 10 105 4 = (421054, 9981669) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_96 root_w23GeometryArithmetic7045_96 cm_w23GeometryArithmetic7045_96 rl_w23GeometryArithmetic7045_96
  rw [show 23 + 105 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_96_0]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_96_1]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_96_2]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_96_3]
  exact w23GeometryArithmetic7045_96_4

private def cML_w23GeometryArithmetic7045_97 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_w23GeometryArithmetic7045_97 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146]
private theorem cMF_w23GeometryArithmetic7045_97 : cFastB 23 23 10 105 23 23 = 154 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_97 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_97 : buildCMid 23 23 10 105 (nmin (82 + 1) 23) 0 = cML_w23GeometryArithmetic7045_97 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_97 : buildRInf 12 154 200 1 = rIL_w23GeometryArithmetic7045_97 := by decide +kernel
private theorem w23GeometryArithmetic7045_97_0 : pluckerChunk 82 23 23 10 105 12 12 cML_w23GeometryArithmetic7045_97 rIL_w23GeometryArithmetic7045_97 154 26 102 0 0 = (99002, 1495097) := by decide +kernel
private theorem w23GeometryArithmetic7045_97_1 : pluckerChunk 82 23 23 10 105 12 12 cML_w23GeometryArithmetic7045_97 rIL_w23GeometryArithmetic7045_97 154 26 76 99002 1495097 = (261372, 6323648) := by decide +kernel
private theorem w23GeometryArithmetic7045_97_2 : pluckerChunk 82 23 23 10 105 12 12 cML_w23GeometryArithmetic7045_97 rIL_w23GeometryArithmetic7045_97 154 26 50 261372 6323648 = (319894, 9461892) := by decide +kernel
private theorem w23GeometryArithmetic7045_97_3 : pluckerChunk 82 23 23 10 105 12 12 cML_w23GeometryArithmetic7045_97 rIL_w23GeometryArithmetic7045_97 154 26 24 319894 9461892 = (320701, 9521844) := by decide +kernel
private theorem w23GeometryArithmetic7045_97_4 : pluckerChunk 82 23 23 10 105 12 12 cML_w23GeometryArithmetic7045_97 rIL_w23GeometryArithmetic7045_97 154 24 0 320701 9521844 = (320701, 9521844) := by decide +kernel
theorem w23GeometryArithmetic7045_97 : pluckerUGFast 82 23 23 10 105 12 = (320701, 9521844) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_97 root_w23GeometryArithmetic7045_97 cm_w23GeometryArithmetic7045_97 rl_w23GeometryArithmetic7045_97
  rw [show 23 + 105 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_97_0]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_97_1]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_97_2]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_97_3]
  exact w23GeometryArithmetic7045_97_4

private def cML_w23GeometryArithmetic7045_98 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w23GeometryArithmetic7045_98 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem cMF_w23GeometryArithmetic7045_98 : cFastB 24 24 10 107 24 24 = 165 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_98 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_98 : buildCMid 24 24 10 107 (nmin (83 + 1) 24) 0 = cML_w23GeometryArithmetic7045_98 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_98 : buildRInf 13 165 200 1 = rIL_w23GeometryArithmetic7045_98 := by decide +kernel
private theorem w23GeometryArithmetic7045_98_0 : pluckerChunk 83 24 24 10 107 13 12 cML_w23GeometryArithmetic7045_98 rIL_w23GeometryArithmetic7045_98 165 26 105 0 0 = (100321, 1602553) := by decide +kernel
private theorem w23GeometryArithmetic7045_98_1 : pluckerChunk 83 24 24 10 107 13 12 cML_w23GeometryArithmetic7045_98 rIL_w23GeometryArithmetic7045_98 165 26 79 100321 1602553 = (275678, 6853604) := by decide +kernel
private theorem w23GeometryArithmetic7045_98_2 : pluckerChunk 83 24 24 10 107 13 12 cML_w23GeometryArithmetic7045_98 rIL_w23GeometryArithmetic7045_98 165 26 53 275678 6853604 = (339751, 10308830) := by decide +kernel
private theorem w23GeometryArithmetic7045_98_3 : pluckerChunk 83 24 24 10 107 13 12 cML_w23GeometryArithmetic7045_98 rIL_w23GeometryArithmetic7045_98 165 26 27 339751 10308830 = (340783, 10385901) := by decide +kernel
private theorem w23GeometryArithmetic7045_98_4 : pluckerChunk 83 24 24 10 107 13 12 cML_w23GeometryArithmetic7045_98 rIL_w23GeometryArithmetic7045_98 165 26 1 340783 10385901 = (340783, 10385901) := by decide +kernel
private theorem w23GeometryArithmetic7045_98_5 : pluckerChunk 83 24 24 10 107 13 12 cML_w23GeometryArithmetic7045_98 rIL_w23GeometryArithmetic7045_98 165 1 0 340783 10385901 = (340783, 10385901) := by decide +kernel
theorem w23GeometryArithmetic7045_98 : pluckerUGFast 83 24 24 10 107 13 = (340783, 10385901) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_98 root_w23GeometryArithmetic7045_98 cm_w23GeometryArithmetic7045_98 rl_w23GeometryArithmetic7045_98
  rw [show 24 + 107 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_98_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_98_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_98_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_98_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_98_4]
  exact w23GeometryArithmetic7045_98_5

private def cML_w23GeometryArithmetic7045_99 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w23GeometryArithmetic7045_99 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_w23GeometryArithmetic7045_99 : cFastB 25 25 11 113 25 25 = 180 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_99 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_99 : buildCMid 25 25 11 113 (nmin (88 + 1) 25) 0 = cML_w23GeometryArithmetic7045_99 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_99 : buildRInf 4 180 200 1 = rIL_w23GeometryArithmetic7045_99 := by decide +kernel
private theorem w23GeometryArithmetic7045_99_0 : pluckerChunk 88 25 25 11 113 4 13 cML_w23GeometryArithmetic7045_99 rIL_w23GeometryArithmetic7045_99 180 26 112 0 0 = (125765, 863115) := by decide +kernel
private theorem w23GeometryArithmetic7045_99_1 : pluckerChunk 88 25 25 11 113 4 13 cML_w23GeometryArithmetic7045_99 rIL_w23GeometryArithmetic7045_99 180 26 86 125765 863115 = (392700, 5834936) := by decide +kernel
private theorem w23GeometryArithmetic7045_99_2 : pluckerChunk 88 25 25 11 113 4 13 cML_w23GeometryArithmetic7045_99 rIL_w23GeometryArithmetic7045_99 180 26 60 392700 5834936 = (539210, 12204026) := by decide +kernel
private theorem w23GeometryArithmetic7045_99_3 : pluckerChunk 88 25 25 11 113 4 13 cML_w23GeometryArithmetic7045_99 rIL_w23GeometryArithmetic7045_99 180 26 34 539210 12204026 = (571660, 14326102) := by decide +kernel
private theorem w23GeometryArithmetic7045_99_4 : pluckerChunk 88 25 25 11 113 4 13 cML_w23GeometryArithmetic7045_99 rIL_w23GeometryArithmetic7045_99 180 26 8 571660 14326102 = (571660, 14326102) := by decide +kernel
private theorem w23GeometryArithmetic7045_99_5 : pluckerChunk 88 25 25 11 113 4 13 cML_w23GeometryArithmetic7045_99 rIL_w23GeometryArithmetic7045_99 180 8 0 571660 14326102 = (571660, 14326102) := by decide +kernel
theorem w23GeometryArithmetic7045_99 : pluckerUGFast 88 25 25 11 113 4 = (571660, 14326102) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_99 root_w23GeometryArithmetic7045_99 cm_w23GeometryArithmetic7045_99 rl_w23GeometryArithmetic7045_99
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_99_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_99_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_99_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_99_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_99_4]
  exact w23GeometryArithmetic7045_99_5

private def cML_w23GeometryArithmetic7045_100 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w23GeometryArithmetic7045_100 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w23GeometryArithmetic7045_100 : cFastB 25 25 11 113 25 25 = 180 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_100 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_100 : buildCMid 25 25 11 113 (nmin (88 + 1) 25) 0 = cML_w23GeometryArithmetic7045_100 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_100 : buildRInf 15 180 200 1 = rIL_w23GeometryArithmetic7045_100 := by decide +kernel
private theorem w23GeometryArithmetic7045_100_0 : pluckerChunk 88 25 25 11 113 15 13 cML_w23GeometryArithmetic7045_100 rIL_w23GeometryArithmetic7045_100 180 26 112 0 0 = (106779, 1908115) := by decide +kernel
private theorem w23GeometryArithmetic7045_100_1 : pluckerChunk 88 25 25 11 113 15 13 cML_w23GeometryArithmetic7045_100 rIL_w23GeometryArithmetic7045_100 180 26 86 106779 1908115 = (314211, 8358679) := by decide +kernel
private theorem w23GeometryArithmetic7045_100_2 : pluckerChunk 88 25 25 11 113 15 13 cML_w23GeometryArithmetic7045_100 rIL_w23GeometryArithmetic7045_100 180 26 60 314211 8358679 = (399998, 13125979) := by decide +kernel
private theorem w23GeometryArithmetic7045_100_3 : pluckerChunk 88 25 25 11 113 15 13 cML_w23GeometryArithmetic7045_100 rIL_w23GeometryArithmetic7045_100 180 26 34 399998 13125979 = (403703, 13407484) := by decide +kernel
private theorem w23GeometryArithmetic7045_100_4 : pluckerChunk 88 25 25 11 113 15 13 cML_w23GeometryArithmetic7045_100 rIL_w23GeometryArithmetic7045_100 180 26 8 403703 13407484 = (403703, 13407484) := by decide +kernel
private theorem w23GeometryArithmetic7045_100_5 : pluckerChunk 88 25 25 11 113 15 13 cML_w23GeometryArithmetic7045_100 rIL_w23GeometryArithmetic7045_100 180 8 0 403703 13407484 = (403703, 13407484) := by decide +kernel
theorem w23GeometryArithmetic7045_100 : pluckerUGFast 88 25 25 11 113 15 = (403703, 13407484) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_100 root_w23GeometryArithmetic7045_100 cm_w23GeometryArithmetic7045_100 rl_w23GeometryArithmetic7045_100
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_100_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_100_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_100_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_100_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_100_4]
  exact w23GeometryArithmetic7045_100_5

private def cML_w23GeometryArithmetic7045_101 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w23GeometryArithmetic7045_101 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w23GeometryArithmetic7045_101 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_101 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_101 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_w23GeometryArithmetic7045_101 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_101 : buildRInf 15 180 200 1 = rIL_w23GeometryArithmetic7045_101 := by decide +kernel
private theorem w23GeometryArithmetic7045_101_0 : pluckerChunk 86 25 25 11 111 15 13 cML_w23GeometryArithmetic7045_101 rIL_w23GeometryArithmetic7045_101 180 26 110 0 0 = (103327, 1846585) := by decide +kernel
private theorem w23GeometryArithmetic7045_101_1 : pluckerChunk 86 25 25 11 111 15 13 cML_w23GeometryArithmetic7045_101 rIL_w23GeometryArithmetic7045_101 180 26 84 103327 1846585 = (301399, 7995973) := by decide +kernel
private theorem w23GeometryArithmetic7045_101_2 : pluckerChunk 86 25 25 11 111 15 13 cML_w23GeometryArithmetic7045_101 rIL_w23GeometryArithmetic7045_101 180 26 58 301399 7995973 = (377937, 12226012) := by decide +kernel
private theorem w23GeometryArithmetic7045_101_3 : pluckerChunk 86 25 25 11 111 15 13 cML_w23GeometryArithmetic7045_101 rIL_w23GeometryArithmetic7045_101 180 26 32 377937 12226012 = (379975, 12380608) := by decide +kernel
private theorem w23GeometryArithmetic7045_101_4 : pluckerChunk 86 25 25 11 111 15 13 cML_w23GeometryArithmetic7045_101 rIL_w23GeometryArithmetic7045_101 180 26 6 379975 12380608 = (379975, 12380608) := by decide +kernel
private theorem w23GeometryArithmetic7045_101_5 : pluckerChunk 86 25 25 11 111 15 13 cML_w23GeometryArithmetic7045_101 rIL_w23GeometryArithmetic7045_101 180 6 0 379975 12380608 = (379975, 12380608) := by decide +kernel
theorem w23GeometryArithmetic7045_101 : pluckerUGFast 86 25 25 11 111 15 = (379975, 12380608) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_101 root_w23GeometryArithmetic7045_101 cm_w23GeometryArithmetic7045_101 rl_w23GeometryArithmetic7045_101
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_101_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_101_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_101_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_101_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_101_4]
  exact w23GeometryArithmetic7045_101_5

end Koala7000.MiddleBanks

end BundlePiece16

section BundlePiece17

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w23GeometryArithmetic7045_102_0 : triRankChunk 57 23 23 10 70 9 0 = 166473 := by decide +kernel
private theorem w23GeometryArithmetic7045_102_1 : triRankChunk 57 23 23 10 9 0 166473 = 174888 := by decide +kernel
theorem w23GeometryArithmetic7045_102 : triRankFastB 57 78 23 23 10 = 174888 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_102_0]
  exact w23GeometryArithmetic7045_102_1

private def cML_w23GeometryArithmetic7045_103 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_w23GeometryArithmetic7045_103 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151]
private theorem cMF_w23GeometryArithmetic7045_103 : cFastB 23 23 10 101 23 23 = 154 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_103 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_103 : buildCMid 23 23 10 101 (nmin (78 + 1) 23) 0 = cML_w23GeometryArithmetic7045_103 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_103 : buildRInf 3 154 200 1 = rIL_w23GeometryArithmetic7045_103 := by decide +kernel
private theorem w23GeometryArithmetic7045_103_0 : pluckerChunk 78 23 23 10 101 3 12 cML_w23GeometryArithmetic7045_103 rIL_w23GeometryArithmetic7045_103 154 26 98 0 0 = (107596, 645619) := by decide +kernel
private theorem w23GeometryArithmetic7045_103_1 : pluckerChunk 78 23 23 10 101 3 12 cML_w23GeometryArithmetic7045_103 rIL_w23GeometryArithmetic7045_103 154 26 72 107596 645619 = (298490, 4226943) := by decide +kernel
private theorem w23GeometryArithmetic7045_103_2 : pluckerChunk 78 23 23 10 101 3 12 cML_w23GeometryArithmetic7045_103 rIL_w23GeometryArithmetic7045_103 154 26 46 298490 4226943 = (386063, 8001431) := by decide +kernel
private theorem w23GeometryArithmetic7045_103_3 : pluckerChunk 78 23 23 10 101 3 12 cML_w23GeometryArithmetic7045_103 rIL_w23GeometryArithmetic7045_103 154 26 20 386063 8001431 = (393967, 8500426) := by decide +kernel
private theorem w23GeometryArithmetic7045_103_4 : pluckerChunk 78 23 23 10 101 3 12 cML_w23GeometryArithmetic7045_103 rIL_w23GeometryArithmetic7045_103 154 20 0 393967 8500426 = (393967, 8500426) := by decide +kernel
theorem w23GeometryArithmetic7045_103 : pluckerUGFast 78 23 23 10 101 3 = (393967, 8500426) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_103 root_w23GeometryArithmetic7045_103 cm_w23GeometryArithmetic7045_103 rl_w23GeometryArithmetic7045_103
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_103_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_103_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_103_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_103_3]
  exact w23GeometryArithmetic7045_103_4

private def cML_w23GeometryArithmetic7045_104 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_w23GeometryArithmetic7045_104 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146]
private theorem cMF_w23GeometryArithmetic7045_104 : cFastB 23 23 10 101 23 23 = 154 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_104 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_104 : buildCMid 23 23 10 101 (nmin (78 + 1) 23) 0 = cML_w23GeometryArithmetic7045_104 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_104 : buildRInf 12 154 200 1 = rIL_w23GeometryArithmetic7045_104 := by decide +kernel
private theorem w23GeometryArithmetic7045_104_0 : pluckerChunk 78 23 23 10 101 12 12 cML_w23GeometryArithmetic7045_104 rIL_w23GeometryArithmetic7045_104 154 26 98 0 0 = (92270, 1393597) := by decide +kernel
private theorem w23GeometryArithmetic7045_104_1 : pluckerChunk 78 23 23 10 101 12 12 cML_w23GeometryArithmetic7045_104 rIL_w23GeometryArithmetic7045_104 154 26 72 92270 1393597 = (238624, 5726484) := by decide +kernel
private theorem w23GeometryArithmetic7045_104_2 : pluckerChunk 78 23 23 10 101 12 12 cML_w23GeometryArithmetic7045_104 rIL_w23GeometryArithmetic7045_104 154 26 46 238624 5726484 = (282170, 8020220) := by decide +kernel
private theorem w23GeometryArithmetic7045_104_3 : pluckerChunk 78 23 23 10 101 12 12 cML_w23GeometryArithmetic7045_104 rIL_w23GeometryArithmetic7045_104 154 26 20 282170 8020220 = (282213, 8023450) := by decide +kernel
private theorem w23GeometryArithmetic7045_104_4 : pluckerChunk 78 23 23 10 101 12 12 cML_w23GeometryArithmetic7045_104 rIL_w23GeometryArithmetic7045_104 154 20 0 282213 8023450 = (282213, 8023450) := by decide +kernel
theorem w23GeometryArithmetic7045_104 : pluckerUGFast 78 23 23 10 101 12 = (282213, 8023450) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_104 root_w23GeometryArithmetic7045_104 cm_w23GeometryArithmetic7045_104 rl_w23GeometryArithmetic7045_104
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_104_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_104_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_104_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_104_3]
  exact w23GeometryArithmetic7045_104_4

private def cML_w23GeometryArithmetic7045_105 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w23GeometryArithmetic7045_105 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152]
private theorem cMF_w23GeometryArithmetic7045_105 : cFastB 24 24 10 108 24 24 = 165 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_105 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_105 : buildCMid 24 24 10 108 (nmin (84 + 1) 24) 0 = cML_w23GeometryArithmetic7045_105 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_105 : buildRInf 4 165 200 1 = rIL_w23GeometryArithmetic7045_105 := by decide +kernel
private theorem w23GeometryArithmetic7045_105_0 : pluckerChunk 84 24 24 10 108 4 12 cML_w23GeometryArithmetic7045_105 rIL_w23GeometryArithmetic7045_105 165 26 106 0 0 = (117428, 814589) := by decide +kernel
private theorem w23GeometryArithmetic7045_105_1 : pluckerChunk 84 24 24 10 108 4 12 cML_w23GeometryArithmetic7045_105 rIL_w23GeometryArithmetic7045_105 165 26 80 117428 814589 = (342603, 5221382) := by decide +kernel
private theorem w23GeometryArithmetic7045_105_2 : pluckerChunk 84 24 24 10 108 4 12 cML_w23GeometryArithmetic7045_105 rIL_w23GeometryArithmetic7045_105 165 26 54 342603 5221382 = (456964, 10291694) := by decide +kernel
private theorem w23GeometryArithmetic7045_105_3 : pluckerChunk 84 24 24 10 108 4 12 cML_w23GeometryArithmetic7045_105 rIL_w23GeometryArithmetic7045_105 165 26 28 456964 10291694 = (474230, 11418164) := by decide +kernel
private theorem w23GeometryArithmetic7045_105_4 : pluckerChunk 84 24 24 10 108 4 12 cML_w23GeometryArithmetic7045_105 rIL_w23GeometryArithmetic7045_105 165 26 2 474230 11418164 = (474230, 11418164) := by decide +kernel
private theorem w23GeometryArithmetic7045_105_5 : pluckerChunk 84 24 24 10 108 4 12 cML_w23GeometryArithmetic7045_105 rIL_w23GeometryArithmetic7045_105 165 2 0 474230 11418164 = (474230, 11418164) := by decide +kernel
theorem w23GeometryArithmetic7045_105 : pluckerUGFast 84 24 24 10 108 4 = (474230, 11418164) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_105 root_w23GeometryArithmetic7045_105 cm_w23GeometryArithmetic7045_105 rl_w23GeometryArithmetic7045_105
  rw [show 24 + 108 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_105_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_105_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_105_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_105_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_105_4]
  exact w23GeometryArithmetic7045_105_5

private def cML_w23GeometryArithmetic7045_106 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w23GeometryArithmetic7045_106 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem cMF_w23GeometryArithmetic7045_106 : cFastB 24 24 10 108 24 24 = 165 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_106 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_106 : buildCMid 24 24 10 108 (nmin (84 + 1) 24) 0 = cML_w23GeometryArithmetic7045_106 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_106 : buildRInf 14 165 200 1 = rIL_w23GeometryArithmetic7045_106 := by decide +kernel
private theorem w23GeometryArithmetic7045_106_0 : pluckerChunk 84 24 24 10 108 14 12 cML_w23GeometryArithmetic7045_106 rIL_w23GeometryArithmetic7045_106 165 26 106 0 0 = (100320, 1702915) := by decide +kernel
private theorem w23GeometryArithmetic7045_106_1 : pluckerChunk 84 24 24 10 108 14 12 cML_w23GeometryArithmetic7045_106 rIL_w23GeometryArithmetic7045_106 165 26 80 100320 1702915 = (275677, 7129323) := by decide +kernel
private theorem w23GeometryArithmetic7045_106_2 : pluckerChunk 84 24 24 10 108 14 12 cML_w23GeometryArithmetic7045_106 rIL_w23GeometryArithmetic7045_106 165 26 54 275677 7129323 = (339750, 10648622) := by decide +kernel
private theorem w23GeometryArithmetic7045_106_3 : pluckerChunk 84 24 24 10 108 14 12 cML_w23GeometryArithmetic7045_106 rIL_w23GeometryArithmetic7045_106 165 26 28 339750 10648622 = (340782, 10726725) := by decide +kernel
private theorem w23GeometryArithmetic7045_106_4 : pluckerChunk 84 24 24 10 108 14 12 cML_w23GeometryArithmetic7045_106 rIL_w23GeometryArithmetic7045_106 165 26 2 340782 10726725 = (340782, 10726725) := by decide +kernel
private theorem w23GeometryArithmetic7045_106_5 : pluckerChunk 84 24 24 10 108 14 12 cML_w23GeometryArithmetic7045_106 rIL_w23GeometryArithmetic7045_106 165 2 0 340782 10726725 = (340782, 10726725) := by decide +kernel
theorem w23GeometryArithmetic7045_106 : pluckerUGFast 84 24 24 10 108 14 = (340782, 10726725) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_106 root_w23GeometryArithmetic7045_106 cm_w23GeometryArithmetic7045_106 rl_w23GeometryArithmetic7045_106
  rw [show 24 + 108 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_106_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_106_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_106_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_106_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_106_4]
  exact w23GeometryArithmetic7045_106_5

private def cML_w23GeometryArithmetic7045_107 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w23GeometryArithmetic7045_107 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164]
private theorem cMF_w23GeometryArithmetic7045_107 : cFastB 24 24 10 107 24 24 = 165 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_107 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_107 : buildCMid 24 24 10 107 (nmin (83 + 1) 24) 0 = cML_w23GeometryArithmetic7045_107 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_107 : buildRInf 3 165 200 1 = rIL_w23GeometryArithmetic7045_107 := by decide +kernel
private theorem w23GeometryArithmetic7045_107_0 : pluckerChunk 83 24 24 10 107 3 12 cML_w23GeometryArithmetic7045_107 rIL_w23GeometryArithmetic7045_107 165 26 105 0 0 = (117441, 696406) := by decide +kernel
private theorem w23GeometryArithmetic7045_107_1 : pluckerChunk 83 24 24 10 107 3 12 cML_w23GeometryArithmetic7045_107 rIL_w23GeometryArithmetic7045_107 165 26 79 117441 696406 = (345196, 4795522) := by decide +kernel
private theorem w23GeometryArithmetic7045_107_2 : pluckerChunk 83 24 24 10 107 3 12 cML_w23GeometryArithmetic7045_107 rIL_w23GeometryArithmetic7045_107 165 26 53 345196 4795522 = (462677, 9800327) := by decide +kernel
private theorem w23GeometryArithmetic7045_107_3 : pluckerChunk 83 24 24 10 107 3 12 cML_w23GeometryArithmetic7045_107 rIL_w23GeometryArithmetic7045_107 165 26 27 462677 9800327 = (481904, 11023584) := by decide +kernel
private theorem w23GeometryArithmetic7045_107_4 : pluckerChunk 83 24 24 10 107 3 12 cML_w23GeometryArithmetic7045_107 rIL_w23GeometryArithmetic7045_107 165 26 1 481904 11023584 = (481904, 11023584) := by decide +kernel
private theorem w23GeometryArithmetic7045_107_5 : pluckerChunk 83 24 24 10 107 3 12 cML_w23GeometryArithmetic7045_107 rIL_w23GeometryArithmetic7045_107 165 1 0 481904 11023584 = (481904, 11023584) := by decide +kernel
theorem w23GeometryArithmetic7045_107 : pluckerUGFast 83 24 24 10 107 3 = (481904, 11023584) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_107 root_w23GeometryArithmetic7045_107 cm_w23GeometryArithmetic7045_107 rl_w23GeometryArithmetic7045_107
  rw [show 24 + 107 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_107_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_107_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_107_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_107_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_107_4]
  exact w23GeometryArithmetic7045_107_5

end Koala7000.MiddleBanks

end BundlePiece17

section BundlePiece18

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w23GeometryArithmetic7045_108 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w23GeometryArithmetic7045_108 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem cMF_w23GeometryArithmetic7045_108 : cFastB 24 24 10 107 24 24 = 165 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_108 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_108 : buildCMid 24 24 10 107 (nmin (83 + 1) 24) 0 = cML_w23GeometryArithmetic7045_108 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_108 : buildRInf 14 165 200 1 = rIL_w23GeometryArithmetic7045_108 := by decide +kernel
private theorem w23GeometryArithmetic7045_108_0 : pluckerChunk 83 24 24 10 107 14 12 cML_w23GeometryArithmetic7045_108 rIL_w23GeometryArithmetic7045_108 165 26 105 0 0 = (98615, 1674040) := by decide +kernel
private theorem w23GeometryArithmetic7045_108_1 : pluckerChunk 83 24 24 10 107 14 12 cML_w23GeometryArithmetic7045_108 rIL_w23GeometryArithmetic7045_108 165 26 79 98615 1674040 = (269682, 6962635) := by decide +kernel
private theorem w23GeometryArithmetic7045_108_2 : pluckerChunk 83 24 24 10 107 14 12 cML_w23GeometryArithmetic7045_108 rIL_w23GeometryArithmetic7045_108 165 26 53 269682 6962635 = (329619, 10242730) := by decide +kernel
private theorem w23GeometryArithmetic7045_108_3 : pluckerChunk 83 24 24 10 107 14 12 cML_w23GeometryArithmetic7045_108 rIL_w23GeometryArithmetic7045_108 165 26 27 329619 10242730 = (330270, 10292037) := by decide +kernel
private theorem w23GeometryArithmetic7045_108_4 : pluckerChunk 83 24 24 10 107 14 12 cML_w23GeometryArithmetic7045_108 rIL_w23GeometryArithmetic7045_108 165 26 1 330270 10292037 = (330270, 10292037) := by decide +kernel
private theorem w23GeometryArithmetic7045_108_5 : pluckerChunk 83 24 24 10 107 14 12 cML_w23GeometryArithmetic7045_108 rIL_w23GeometryArithmetic7045_108 165 1 0 330270 10292037 = (330270, 10292037) := by decide +kernel
theorem w23GeometryArithmetic7045_108 : pluckerUGFast 83 24 24 10 107 14 = (330270, 10292037) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_108 root_w23GeometryArithmetic7045_108 cm_w23GeometryArithmetic7045_108 rl_w23GeometryArithmetic7045_108
  rw [show 24 + 107 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_108_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_108_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_108_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_108_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_108_4]
  exact w23GeometryArithmetic7045_108_5

private theorem w23GeometryArithmetic7045_109_0 : triRankChunk 149 64 64 31 70 134 0 = 534728 := by decide +kernel
private theorem w23GeometryArithmetic7045_109_1 : triRankChunk 149 64 64 31 70 64 534728 = 4469561 := by decide +kernel
private theorem w23GeometryArithmetic7045_109_2 : triRankChunk 149 64 64 31 64 0 4469561 = 8102121 := by decide +kernel
theorem w23GeometryArithmetic7045_109 : triRankFastB 149 203 64 64 31 = 8102121 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 70 + 134 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_109_0]
  rw [show 134 = 70 + 64 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_109_1]
  exact w23GeometryArithmetic7045_109_2

private def cML_w23GeometryArithmetic7045_110 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 623, 653, 682, 710, 737, 763, 788, 812, 835, 857, 878, 898, 917, 935, 952, 968, 983, 997, 1010, 1022, 1033, 1043, 1052, 1060, 1067, 1073, 1078, 1082, 1085, 1087]
private def rIL_w23GeometryArithmetic7045_110 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem cMF_w23GeometryArithmetic7045_110 : cFastB 64 64 31 267 64 64 = 1088 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_110 : Nat.sqrt 1088 = 32 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_110 : buildCMid 64 64 31 267 (nmin (203 + 1) 64) 0 = cML_w23GeometryArithmetic7045_110 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_110 : buildRInf 55 1088 200 1 = rIL_w23GeometryArithmetic7045_110 := by decide +kernel
private theorem w23GeometryArithmetic7045_110_0 : pluckerChunk 203 64 64 31 267 55 32 cML_w23GeometryArithmetic7045_110 rIL_w23GeometryArithmetic7045_110 1088 26 305 0 0 = (236649, 13686420) := by decide +kernel
private theorem w23GeometryArithmetic7045_110_1 : pluckerChunk 203 64 64 31 267 55 32 cML_w23GeometryArithmetic7045_110 rIL_w23GeometryArithmetic7045_110 1088 26 279 236649 13686420 = (1593693, 95714736) := by decide +kernel
private theorem w23GeometryArithmetic7045_110_2 : pluckerChunk 203 64 64 31 267 55 32 cML_w23GeometryArithmetic7045_110 rIL_w23GeometryArithmetic7045_110 1088 26 253 1593693 95714736 = (4356790, 279933347) := by decide +kernel
private theorem w23GeometryArithmetic7045_110_3 : pluckerChunk 203 64 64 31 267 55 32 cML_w23GeometryArithmetic7045_110 rIL_w23GeometryArithmetic7045_110 1088 26 227 4356790 279933347 = (6687300, 488615171) := by decide +kernel
private theorem w23GeometryArithmetic7045_110_4 : pluckerChunk 203 64 64 31 267 55 32 cML_w23GeometryArithmetic7045_110 rIL_w23GeometryArithmetic7045_110 1088 26 201 6687300 488615171 = (8282322, 672856891) := by decide +kernel
private theorem w23GeometryArithmetic7045_110_5 : pluckerChunk 203 64 64 31 267 55 32 cML_w23GeometryArithmetic7045_110 rIL_w23GeometryArithmetic7045_110 1088 26 175 8282322 672856891 = (9142112, 794444243) := by decide +kernel
private theorem w23GeometryArithmetic7045_110_6 : pluckerChunk 203 64 64 31 267 55 32 cML_w23GeometryArithmetic7045_110 rIL_w23GeometryArithmetic7045_110 1088 26 149 9142112 794444243 = (9349423, 829011762) := by decide +kernel
private theorem w23GeometryArithmetic7045_110_7 : pluckerChunk 203 64 64 31 267 55 32 cML_w23GeometryArithmetic7045_110 rIL_w23GeometryArithmetic7045_110 1088 26 123 9349423 829011762 = (9350027, 829129767) := by decide +kernel
private theorem w23GeometryArithmetic7045_110_8 : pluckerChunk 203 64 64 31 267 55 32 cML_w23GeometryArithmetic7045_110 rIL_w23GeometryArithmetic7045_110 1088 26 97 9350027 829129767 = (9350027, 829129767) := by decide +kernel
private theorem w23GeometryArithmetic7045_110_9 : pluckerChunk 203 64 64 31 267 55 32 cML_w23GeometryArithmetic7045_110 rIL_w23GeometryArithmetic7045_110 1088 26 71 9350027 829129767 = (9350027, 829129767) := by decide +kernel
private theorem w23GeometryArithmetic7045_110_10 : pluckerChunk 203 64 64 31 267 55 32 cML_w23GeometryArithmetic7045_110 rIL_w23GeometryArithmetic7045_110 1088 26 45 9350027 829129767 = (9350027, 829129767) := by decide +kernel
private theorem w23GeometryArithmetic7045_110_11 : pluckerChunk 203 64 64 31 267 55 32 cML_w23GeometryArithmetic7045_110 rIL_w23GeometryArithmetic7045_110 1088 26 19 9350027 829129767 = (9350027, 829129767) := by decide +kernel
private theorem w23GeometryArithmetic7045_110_12 : pluckerChunk 203 64 64 31 267 55 32 cML_w23GeometryArithmetic7045_110 rIL_w23GeometryArithmetic7045_110 1088 19 0 9350027 829129767 = (9350027, 829129767) := by decide +kernel
theorem w23GeometryArithmetic7045_110 : pluckerUGFast 203 64 64 31 267 55 = (9350027, 829129767) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_110 root_w23GeometryArithmetic7045_110 cm_w23GeometryArithmetic7045_110 rl_w23GeometryArithmetic7045_110
  rw [show 64 + 267 = 26 + 305 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_110_0]
  rw [show 305 = 26 + 279 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_110_1]
  rw [show 279 = 26 + 253 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_110_2]
  rw [show 253 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_110_3]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_110_4]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_110_5]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_110_6]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_110_7]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_110_8]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_110_9]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_110_10]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_110_11]
  exact w23GeometryArithmetic7045_110_12

private def cML_w23GeometryArithmetic7045_111 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 623, 653, 682, 710, 737, 763, 788, 812, 835, 857, 878, 898, 917, 935, 952, 968, 983, 997, 1010, 1022, 1033, 1043, 1052, 1060, 1067, 1073, 1078, 1082, 1085, 1087]
private def rIL_w23GeometryArithmetic7045_111 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055]
private theorem cMF_w23GeometryArithmetic7045_111 : cFastB 64 64 31 267 64 64 = 1088 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_111 : Nat.sqrt 1088 = 32 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_111 : buildCMid 64 64 31 267 (nmin (203 + 1) 64) 0 = cML_w23GeometryArithmetic7045_111 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_111 : buildRInf 9 1088 200 1 = rIL_w23GeometryArithmetic7045_111 := by decide +kernel
private theorem w23GeometryArithmetic7045_111_0 : pluckerChunk 203 64 64 31 267 9 32 cML_w23GeometryArithmetic7045_111 rIL_w23GeometryArithmetic7045_111 1088 26 305 0 0 = (316183, 3740162) := by decide +kernel
private theorem w23GeometryArithmetic7045_111_1 : pluckerChunk 203 64 64 31 267 9 32 cML_w23GeometryArithmetic7045_111 rIL_w23GeometryArithmetic7045_111 1088 26 279 316183 3740162 = (2180331, 30599988) := by decide +kernel
private theorem w23GeometryArithmetic7045_111_2 : pluckerChunk 203 64 64 31 267 9 32 cML_w23GeometryArithmetic7045_111 rIL_w23GeometryArithmetic7045_111 1088 26 253 2180331 30599988 = (6168453, 107747382) := by decide +kernel
private theorem w23GeometryArithmetic7045_111_3 : pluckerChunk 203 64 64 31 267 9 32 cML_w23GeometryArithmetic7045_111 rIL_w23GeometryArithmetic7045_111 1088 26 227 6168453 107747382 = (9955429, 251157102) := by decide +kernel
private theorem w23GeometryArithmetic7045_111_4 : pluckerChunk 203 64 64 31 267 9 32 cML_w23GeometryArithmetic7045_111 rIL_w23GeometryArithmetic7045_111 1088 26 201 9955429 251157102 = (13023429, 444700088) := by decide +kernel
private theorem w23GeometryArithmetic7045_111_5 : pluckerChunk 203 64 64 31 267 9 32 cML_w23GeometryArithmetic7045_111 rIL_w23GeometryArithmetic7045_111 1088 26 175 13023429 444700088 = (15355941, 652152450) := by decide +kernel
private theorem w23GeometryArithmetic7045_111_6 : pluckerChunk 203 64 64 31 267 9 32 cML_w23GeometryArithmetic7045_111 rIL_w23GeometryArithmetic7045_111 1088 26 149 15355941 652152450 = (16952965, 835268812) := by decide +kernel
private theorem w23GeometryArithmetic7045_111_7 : pluckerChunk 203 64 64 31 267 9 32 cML_w23GeometryArithmetic7045_111 rIL_w23GeometryArithmetic7045_111 1088 26 123 16952965 835268812 = (17816887, 956165060) := by decide +kernel
private theorem w23GeometryArithmetic7045_111_8 : pluckerChunk 203 64 64 31 267 9 32 cML_w23GeometryArithmetic7045_111 rIL_w23GeometryArithmetic7045_111 1088 26 97 17816887 956165060 = (18064589, 996876436) := by decide +kernel
private theorem w23GeometryArithmetic7045_111_9 : pluckerChunk 203 64 64 31 267 9 32 cML_w23GeometryArithmetic7045_111 rIL_w23GeometryArithmetic7045_111 1088 26 71 18064589 996876436 = (18071884, 998249211) := by decide +kernel
private theorem w23GeometryArithmetic7045_111_10 : pluckerChunk 203 64 64 31 267 9 32 cML_w23GeometryArithmetic7045_111 rIL_w23GeometryArithmetic7045_111 1088 26 45 18071884 998249211 = (18071884, 998249211) := by decide +kernel
private theorem w23GeometryArithmetic7045_111_11 : pluckerChunk 203 64 64 31 267 9 32 cML_w23GeometryArithmetic7045_111 rIL_w23GeometryArithmetic7045_111 1088 26 19 18071884 998249211 = (18071884, 998249211) := by decide +kernel
private theorem w23GeometryArithmetic7045_111_12 : pluckerChunk 203 64 64 31 267 9 32 cML_w23GeometryArithmetic7045_111 rIL_w23GeometryArithmetic7045_111 1088 19 0 18071884 998249211 = (18071884, 998249211) := by decide +kernel
theorem w23GeometryArithmetic7045_111 : pluckerUGFast 203 64 64 31 267 9 = (18071884, 998249211) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_111 root_w23GeometryArithmetic7045_111 cm_w23GeometryArithmetic7045_111 rl_w23GeometryArithmetic7045_111
  rw [show 64 + 267 = 26 + 305 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_111_0]
  rw [show 305 = 26 + 279 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_111_1]
  rw [show 279 = 26 + 253 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_111_2]
  rw [show 253 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_111_3]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_111_4]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_111_5]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_111_6]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_111_7]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_111_8]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_111_9]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_111_10]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_111_11]
  exact w23GeometryArithmetic7045_111_12

private theorem w23GeometryArithmetic7045_112_0 : triRankChunk 135 58 58 27 70 115 0 = 489974 := by decide +kernel
private theorem w23GeometryArithmetic7045_112_1 : triRankChunk 135 58 58 27 70 45 489974 = 3964844 := by decide +kernel
private theorem w23GeometryArithmetic7045_112_2 : triRankChunk 135 58 58 27 45 0 3964844 = 5483949 := by decide +kernel
theorem w23GeometryArithmetic7045_112 : triRankFastB 135 184 58 58 27 = 5483949 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_112_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_112_1]
  exact w23GeometryArithmetic7045_112_2

private def cML_w23GeometryArithmetic7045_113 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_w23GeometryArithmetic7045_113 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_w23GeometryArithmetic7045_113 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_113 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_113 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_w23GeometryArithmetic7045_113 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_113 : buildRInf 35 896 200 1 = rIL_w23GeometryArithmetic7045_113 := by decide +kernel
private theorem w23GeometryArithmetic7045_113_0 : pluckerChunk 184 58 58 27 242 35 29 cML_w23GeometryArithmetic7045_113 rIL_w23GeometryArithmetic7045_113 896 26 274 0 0 = (238378, 9018820) := by decide +kernel
private theorem w23GeometryArithmetic7045_113_1 : pluckerChunk 184 58 58 27 242 35 29 cML_w23GeometryArithmetic7045_113 rIL_w23GeometryArithmetic7045_113 896 26 248 238378 9018820 = (1606446, 64350609) := by decide +kernel
private theorem w23GeometryArithmetic7045_113_2 : pluckerChunk 184 58 58 27 242 35 29 cML_w23GeometryArithmetic7045_113 rIL_w23GeometryArithmetic7045_113 896 26 222 1606446 64350609 = (4026310, 184709500) := by decide +kernel
private theorem w23GeometryArithmetic7045_113_3 : pluckerChunk 184 58 58 27 242 35 29 cML_w23GeometryArithmetic7045_113 rIL_w23GeometryArithmetic7045_113 896 26 196 4026310 184709500 = (5914222, 325891450) := by decide +kernel
private theorem w23GeometryArithmetic7045_113_4 : pluckerChunk 184 58 58 27 242 35 29 cML_w23GeometryArithmetic7045_113 rIL_w23GeometryArithmetic7045_113 896 26 170 5914222 325891450 = (7196438, 455008152) := by decide +kernel
private theorem w23GeometryArithmetic7045_113_5 : pluckerChunk 184 58 58 27 242 35 29 cML_w23GeometryArithmetic7045_113 rIL_w23GeometryArithmetic7045_113 896 26 144 7196438 455008152 = (7873108, 540580046) := by decide +kernel
private theorem w23GeometryArithmetic7045_113_6 : pluckerChunk 184 58 58 27 242 35 29 cML_w23GeometryArithmetic7045_113 rIL_w23GeometryArithmetic7045_113 896 26 118 7873108 540580046 = (8017902, 562459667) := by decide +kernel
private theorem w23GeometryArithmetic7045_113_7 : pluckerChunk 184 58 58 27 242 35 29 cML_w23GeometryArithmetic7045_113 rIL_w23GeometryArithmetic7045_113 896 26 92 8017902 562459667 = (8017931, 562464922) := by decide +kernel
private theorem w23GeometryArithmetic7045_113_8 : pluckerChunk 184 58 58 27 242 35 29 cML_w23GeometryArithmetic7045_113 rIL_w23GeometryArithmetic7045_113 896 26 66 8017931 562464922 = (8017931, 562464922) := by decide +kernel
private theorem w23GeometryArithmetic7045_113_9 : pluckerChunk 184 58 58 27 242 35 29 cML_w23GeometryArithmetic7045_113 rIL_w23GeometryArithmetic7045_113 896 26 40 8017931 562464922 = (8017931, 562464922) := by decide +kernel
private theorem w23GeometryArithmetic7045_113_10 : pluckerChunk 184 58 58 27 242 35 29 cML_w23GeometryArithmetic7045_113 rIL_w23GeometryArithmetic7045_113 896 26 14 8017931 562464922 = (8017931, 562464922) := by decide +kernel
private theorem w23GeometryArithmetic7045_113_11 : pluckerChunk 184 58 58 27 242 35 29 cML_w23GeometryArithmetic7045_113 rIL_w23GeometryArithmetic7045_113 896 14 0 8017931 562464922 = (8017931, 562464922) := by decide +kernel
theorem w23GeometryArithmetic7045_113 : pluckerUGFast 184 58 58 27 242 35 = (8017931, 562464922) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_113 root_w23GeometryArithmetic7045_113 cm_w23GeometryArithmetic7045_113 rl_w23GeometryArithmetic7045_113
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_113_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_113_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_113_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_113_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_113_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_113_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_113_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_113_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_113_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_113_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_113_10]
  exact w23GeometryArithmetic7045_113_11

end Koala7000.MiddleBanks

end BundlePiece18

section BundlePiece19

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w23GeometryArithmetic7045_114 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_w23GeometryArithmetic7045_114 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888]
private theorem cMF_w23GeometryArithmetic7045_114 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_114 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_114 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_w23GeometryArithmetic7045_114 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_114 : buildRInf 12 896 200 1 = rIL_w23GeometryArithmetic7045_114 := by decide +kernel
private theorem w23GeometryArithmetic7045_114_0 : pluckerChunk 184 58 58 27 242 12 29 cML_w23GeometryArithmetic7045_114 rIL_w23GeometryArithmetic7045_114 896 26 274 0 0 = (278145, 4125225) := by decide +kernel
private theorem w23GeometryArithmetic7045_114_1 : pluckerChunk 184 58 58 27 242 12 29 cML_w23GeometryArithmetic7045_114 rIL_w23GeometryArithmetic7045_114 896 26 248 278145 4125225 = (1899765, 32379873) := by decide +kernel
private theorem w23GeometryArithmetic7045_114_2 : pluckerChunk 184 58 58 27 242 12 29 cML_w23GeometryArithmetic7045_114 rIL_w23GeometryArithmetic7045_114 896 26 222 1899765 32379873 = (4874800, 107746532) := by decide +kernel
private theorem w23GeometryArithmetic7045_114_3 : pluckerChunk 184 58 58 27 242 12 29 cML_w23GeometryArithmetic7045_114 rIL_w23GeometryArithmetic7045_114 896 26 196 4874800 107746532 = (7369298, 228940128) := by decide +kernel
private theorem w23GeometryArithmetic7045_114_4 : pluckerChunk 184 58 58 27 242 12 29 cML_w23GeometryArithmetic7045_114 rIL_w23GeometryArithmetic7045_114 896 26 170 7369298 228940128 = (9258484, 369594980) := by decide +kernel
private theorem w23GeometryArithmetic7045_114_5 : pluckerChunk 184 58 58 27 242 12 29 cML_w23GeometryArithmetic7045_114 rIL_w23GeometryArithmetic7045_114 896 26 144 9258484 369594980 = (10541974, 498250832) := by decide +kernel
private theorem w23GeometryArithmetic7045_114_6 : pluckerChunk 184 58 58 27 242 12 29 cML_w23GeometryArithmetic7045_114 rIL_w23GeometryArithmetic7045_114 896 26 118 10541974 498250832 = (11220393, 583494624) := by decide +kernel
private theorem w23GeometryArithmetic7045_114_7 : pluckerChunk 184 58 58 27 242 12 29 cML_w23GeometryArithmetic7045_114 rIL_w23GeometryArithmetic7045_114 896 26 92 11220393 583494624 = (11384192, 608051361) := by decide +kernel
private theorem w23GeometryArithmetic7045_114_8 : pluckerChunk 184 58 58 27 242 12 29 cML_w23GeometryArithmetic7045_114 rIL_w23GeometryArithmetic7045_114 896 26 66 11384192 608051361 = (11385504, 608280737) := by decide +kernel
private theorem w23GeometryArithmetic7045_114_9 : pluckerChunk 184 58 58 27 242 12 29 cML_w23GeometryArithmetic7045_114 rIL_w23GeometryArithmetic7045_114 896 26 40 11385504 608280737 = (11385504, 608280737) := by decide +kernel
private theorem w23GeometryArithmetic7045_114_10 : pluckerChunk 184 58 58 27 242 12 29 cML_w23GeometryArithmetic7045_114 rIL_w23GeometryArithmetic7045_114 896 26 14 11385504 608280737 = (11385504, 608280737) := by decide +kernel
private theorem w23GeometryArithmetic7045_114_11 : pluckerChunk 184 58 58 27 242 12 29 cML_w23GeometryArithmetic7045_114 rIL_w23GeometryArithmetic7045_114 896 14 0 11385504 608280737 = (11385504, 608280737) := by decide +kernel
theorem w23GeometryArithmetic7045_114 : pluckerUGFast 184 58 58 27 242 12 = (11385504, 608280737) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_114 root_w23GeometryArithmetic7045_114 cm_w23GeometryArithmetic7045_114 rl_w23GeometryArithmetic7045_114
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_114_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_114_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_114_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_114_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_114_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_114_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_114_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_114_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_114_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_114_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_114_10]
  exact w23GeometryArithmetic7045_114_11

private theorem w23GeometryArithmetic7045_115_0 : triRankChunk 138 59 59 28 70 119 0 = 494564 := by decide +kernel
private theorem w23GeometryArithmetic7045_115_1 : triRankChunk 138 59 59 28 70 49 494564 = 4056590 := by decide +kernel
private theorem w23GeometryArithmetic7045_115_2 : triRankChunk 138 59 59 28 49 0 4056590 = 5943739 := by decide +kernel
theorem w23GeometryArithmetic7045_115 : triRankFastB 138 188 59 59 28 = 5943739 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 70 + 119 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_115_0]
  rw [show 119 = 70 + 49 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_115_1]
  exact w23GeometryArithmetic7045_115_2

private def cML_w23GeometryArithmetic7045_116 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_w23GeometryArithmetic7045_116 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 816, 864, 913]
private theorem cMF_w23GeometryArithmetic7045_116 : cFastB 59 59 28 247 59 59 = 928 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_116 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_116 : buildCMid 59 59 28 247 (nmin (188 + 1) 59) 0 = cML_w23GeometryArithmetic7045_116 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_116 : buildRInf 31 928 200 1 = rIL_w23GeometryArithmetic7045_116 := by decide +kernel
private theorem w23GeometryArithmetic7045_116_0 : pluckerChunk 188 59 59 28 247 31 30 cML_w23GeometryArithmetic7045_116 rIL_w23GeometryArithmetic7045_116 928 26 280 0 0 = (252210, 8533020) := by decide +kernel
private theorem w23GeometryArithmetic7045_116_1 : pluckerChunk 188 59 59 28 247 31 30 cML_w23GeometryArithmetic7045_116 rIL_w23GeometryArithmetic7045_116 928 26 254 252210 8533020 = (1708470, 61594593) := by decide +kernel
private theorem w23GeometryArithmetic7045_116_2 : pluckerChunk 188 59 59 28 247 31 30 cML_w23GeometryArithmetic7045_116 rIL_w23GeometryArithmetic7045_116 928 26 228 1708470 61594593 = (4386265, 182447929) := by decide +kernel
private theorem w23GeometryArithmetic7045_116_3 : pluckerChunk 188 59 59 28 247 31 30 cML_w23GeometryArithmetic7045_116 rIL_w23GeometryArithmetic7045_116 928 26 202 4386265 182447929 = (6544655, 333309679) := by decide +kernel
private theorem w23GeometryArithmetic7045_116_4 : pluckerChunk 188 59 59 28 247 31 30 cML_w23GeometryArithmetic7045_116 rIL_w23GeometryArithmetic7045_116 928 26 176 6544655 333309679 = (8075717, 480038365) := by decide +kernel
private theorem w23GeometryArithmetic7045_116_5 : pluckerChunk 188 59 59 28 247 31 30 cML_w23GeometryArithmetic7045_116 rIL_w23GeometryArithmetic7045_116 928 26 150 8075717 480038365 = (8979451, 590012875) := by decide +kernel
private theorem w23GeometryArithmetic7045_116_6 : pluckerChunk 188 59 59 28 247 31 30 cML_w23GeometryArithmetic7045_116 rIL_w23GeometryArithmetic7045_116 928 26 124 8979451 590012875 = (9280271, 634245230) := by decide +kernel
private theorem w23GeometryArithmetic7045_116_7 : pluckerChunk 188 59 59 28 247 31 30 cML_w23GeometryArithmetic7045_116 rIL_w23GeometryArithmetic7045_116 928 26 98 9280271 634245230 = (9288911, 635733435) := by decide +kernel
private theorem w23GeometryArithmetic7045_116_8 : pluckerChunk 188 59 59 28 247 31 30 cML_w23GeometryArithmetic7045_116 rIL_w23GeometryArithmetic7045_116 928 26 72 9288911 635733435 = (9288911, 635733435) := by decide +kernel
private theorem w23GeometryArithmetic7045_116_9 : pluckerChunk 188 59 59 28 247 31 30 cML_w23GeometryArithmetic7045_116 rIL_w23GeometryArithmetic7045_116 928 26 46 9288911 635733435 = (9288911, 635733435) := by decide +kernel
private theorem w23GeometryArithmetic7045_116_10 : pluckerChunk 188 59 59 28 247 31 30 cML_w23GeometryArithmetic7045_116 rIL_w23GeometryArithmetic7045_116 928 26 20 9288911 635733435 = (9288911, 635733435) := by decide +kernel
private theorem w23GeometryArithmetic7045_116_11 : pluckerChunk 188 59 59 28 247 31 30 cML_w23GeometryArithmetic7045_116 rIL_w23GeometryArithmetic7045_116 928 20 0 9288911 635733435 = (9288911, 635733435) := by decide +kernel
theorem w23GeometryArithmetic7045_116 : pluckerUGFast 188 59 59 28 247 31 = (9288911, 635733435) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_116 root_w23GeometryArithmetic7045_116 cm_w23GeometryArithmetic7045_116 rl_w23GeometryArithmetic7045_116
  rw [show 59 + 247 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_116_0]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_116_1]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_116_2]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_116_3]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_116_4]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_116_5]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_116_6]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_116_7]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_116_8]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_116_9]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_116_10]
  exact w23GeometryArithmetic7045_116_11

private def cML_w23GeometryArithmetic7045_117 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_w23GeometryArithmetic7045_117 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731, 766, 801, 837, 873, 910]
private theorem cMF_w23GeometryArithmetic7045_117 : cFastB 59 59 28 247 59 59 = 928 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_117 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_117 : buildCMid 59 59 28 247 (nmin (188 + 1) 59) 0 = cML_w23GeometryArithmetic7045_117 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_117 : buildRInf 17 928 200 1 = rIL_w23GeometryArithmetic7045_117 := by decide +kernel
private theorem w23GeometryArithmetic7045_117_0 : pluckerChunk 188 59 59 28 247 17 30 cML_w23GeometryArithmetic7045_117 rIL_w23GeometryArithmetic7045_117 928 26 280 0 0 = (276416, 5481692) := by decide +kernel
private theorem w23GeometryArithmetic7045_117_1 : pluckerChunk 188 59 59 28 247 17 30 cML_w23GeometryArithmetic7045_117 rIL_w23GeometryArithmetic7045_117 928 26 254 276416 5481692 = (1887012, 41598519) := by decide +kernel
private theorem w23GeometryArithmetic7045_117_2 : pluckerChunk 188 59 59 28 247 17 30 cML_w23GeometryArithmetic7045_117 rIL_w23GeometryArithmetic7045_117 928 26 228 1887012 41598519 = (4907672, 133554205) := by decide +kernel
private theorem w23GeometryArithmetic7045_117_3 : pluckerChunk 188 59 59 28 247 17 30 cML_w23GeometryArithmetic7045_117 rIL_w23GeometryArithmetic7045_117 928 26 202 4907672 133554205 = (7436349, 271279793) := by decide +kernel
private theorem w23GeometryArithmetic7045_117_4 : pluckerChunk 188 59 59 28 247 17 30 cML_w23GeometryArithmetic7045_117 rIL_w23GeometryArithmetic7045_117 928 26 176 7436349 271279793 = (9337703, 424127059) := by decide +kernel
private theorem w23GeometryArithmetic7045_117_5 : pluckerChunk 188 59 59 28 247 17 30 cML_w23GeometryArithmetic7045_117 rIL_w23GeometryArithmetic7045_117 928 26 150 9337703 424127059 = (10611729, 559475389) := by decide +kernel
private theorem w23GeometryArithmetic7045_117_6 : pluckerChunk 188 59 59 28 247 17 30 cML_w23GeometryArithmetic7045_117 rIL_w23GeometryArithmetic7045_117 928 26 124 10611729 559475389 = (11259342, 644825689) := by decide +kernel
private theorem w23GeometryArithmetic7045_117_7 : pluckerChunk 188 59 59 28 247 17 30 cML_w23GeometryArithmetic7045_117 rIL_w23GeometryArithmetic7045_117 928 26 98 11259342 644825689 = (11388947, 665065228) := by decide +kernel
private theorem w23GeometryArithmetic7045_117_8 : pluckerChunk 188 59 59 28 247 17 30 cML_w23GeometryArithmetic7045_117 rIL_w23GeometryArithmetic7045_117 928 26 72 11388947 665065228 = (11389038, 665081967) := by decide +kernel
private theorem w23GeometryArithmetic7045_117_9 : pluckerChunk 188 59 59 28 247 17 30 cML_w23GeometryArithmetic7045_117 rIL_w23GeometryArithmetic7045_117 928 26 46 11389038 665081967 = (11389038, 665081967) := by decide +kernel
private theorem w23GeometryArithmetic7045_117_10 : pluckerChunk 188 59 59 28 247 17 30 cML_w23GeometryArithmetic7045_117 rIL_w23GeometryArithmetic7045_117 928 26 20 11389038 665081967 = (11389038, 665081967) := by decide +kernel
private theorem w23GeometryArithmetic7045_117_11 : pluckerChunk 188 59 59 28 247 17 30 cML_w23GeometryArithmetic7045_117 rIL_w23GeometryArithmetic7045_117 928 20 0 11389038 665081967 = (11389038, 665081967) := by decide +kernel
theorem w23GeometryArithmetic7045_117 : pluckerUGFast 188 59 59 28 247 17 = (11389038, 665081967) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_117 root_w23GeometryArithmetic7045_117 cm_w23GeometryArithmetic7045_117 rl_w23GeometryArithmetic7045_117
  rw [show 59 + 247 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_117_0]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_117_1]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_117_2]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_117_3]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_117_4]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_117_5]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_117_6]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_117_7]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_117_8]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_117_9]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_117_10]
  exact w23GeometryArithmetic7045_117_11

private theorem w23GeometryArithmetic7045_118_0 : triRankChunk 157 69 69 33 70 145 0 = 599327 := by decide +kernel
private theorem w23GeometryArithmetic7045_118_1 : triRankChunk 157 69 69 33 70 75 599327 = 4940418 := by decide +kernel
private theorem w23GeometryArithmetic7045_118_2 : triRankChunk 157 69 69 33 70 5 4940418 = 10302285 := by decide +kernel
private theorem w23GeometryArithmetic7045_118_3 : triRankChunk 157 69 69 33 5 0 10302285 = 10307675 := by decide +kernel
theorem w23GeometryArithmetic7045_118 : triRankFastB 157 214 69 69 33 = 10307675 := by
  apply triRankFastB_of_chunk
  rw [show 214 + 1 = 70 + 145 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_118_0]
  rw [show 145 = 70 + 75 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_118_1]
  rw [show 75 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_118_2]
  exact w23GeometryArithmetic7045_118_3

private def cML_w23GeometryArithmetic7045_119 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 730, 762, 793, 823, 852, 880, 907, 933, 958, 982, 1005, 1027, 1048, 1068, 1087, 1105, 1122, 1138, 1153, 1167, 1180, 1192, 1203, 1213, 1222, 1230, 1237, 1243, 1248, 1252, 1255, 1257]
private def rIL_w23GeometryArithmetic7045_119 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200]
private theorem cMF_w23GeometryArithmetic7045_119 : cFastB 69 69 33 283 69 69 = 1258 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_119 : Nat.sqrt 1258 = 35 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_119 : buildCMid 69 69 33 283 (nmin (214 + 1) 69) 0 = cML_w23GeometryArithmetic7045_119 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_119 : buildRInf 69 1258 200 1 = rIL_w23GeometryArithmetic7045_119 := by decide +kernel
private theorem w23GeometryArithmetic7045_119_0 : pluckerChunk 214 69 69 33 283 69 35 cML_w23GeometryArithmetic7045_119 rIL_w23GeometryArithmetic7045_119 1258 26 326 0 0 = (231462, 16627008) := by decide +kernel
private theorem w23GeometryArithmetic7045_119_1 : pluckerChunk 214 69 69 33 283 69 35 cML_w23GeometryArithmetic7045_119 rIL_w23GeometryArithmetic7045_119 1258 26 300 231462 16627008 = (1555434, 115196433) := by decide +kernel
private theorem w23GeometryArithmetic7045_119_2 : pluckerChunk 214 69 69 33 283 69 35 cML_w23GeometryArithmetic7045_119 rIL_w23GeometryArithmetic7045_119 1258 26 274 1555434 115196433 = (4452254, 343743392) := by decide +kernel
private theorem w23GeometryArithmetic7045_119_3 : pluckerChunk 214 69 69 33 283 69 35 cML_w23GeometryArithmetic7045_119 rIL_w23GeometryArithmetic7045_119 1258 26 248 4452254 343743392 = (7111300, 607600349) := by decide +kernel
private theorem w23GeometryArithmetic7045_119_4 : pluckerChunk 214 69 69 33 283 69 35 cML_w23GeometryArithmetic7045_119 rIL_w23GeometryArithmetic7045_119 1258 26 222 7111300 607600349 = (8919938, 834118446) := by decide +kernel
private theorem w23GeometryArithmetic7045_119_5 : pluckerChunk 214 69 69 33 283 69 35 cML_w23GeometryArithmetic7045_119 rIL_w23GeometryArithmetic7045_119 1258 26 196 8919938 834118446 = (9879083, 979204672) := by decide +kernel
private theorem w23GeometryArithmetic7045_119_6 : pluckerChunk 214 69 69 33 283 69 35 cML_w23GeometryArithmetic7045_119 rIL_w23GeometryArithmetic7045_119 1258 26 170 9879083 979204672 = (10103125, 1018854225) := by decide +kernel
private theorem w23GeometryArithmetic7045_119_7 : pluckerChunk 214 69 69 33 283 69 35 cML_w23GeometryArithmetic7045_119 rIL_w23GeometryArithmetic7045_119 1258 26 144 10103125 1018854225 = (10103708, 1018974545) := by decide +kernel
private theorem w23GeometryArithmetic7045_119_8 : pluckerChunk 214 69 69 33 283 69 35 cML_w23GeometryArithmetic7045_119 rIL_w23GeometryArithmetic7045_119 1258 26 118 10103708 1018974545 = (10103708, 1018974545) := by decide +kernel
private theorem w23GeometryArithmetic7045_119_9 : pluckerChunk 214 69 69 33 283 69 35 cML_w23GeometryArithmetic7045_119 rIL_w23GeometryArithmetic7045_119 1258 26 92 10103708 1018974545 = (10103708, 1018974545) := by decide +kernel
private theorem w23GeometryArithmetic7045_119_10 : pluckerChunk 214 69 69 33 283 69 35 cML_w23GeometryArithmetic7045_119 rIL_w23GeometryArithmetic7045_119 1258 26 66 10103708 1018974545 = (10103708, 1018974545) := by decide +kernel
private theorem w23GeometryArithmetic7045_119_11 : pluckerChunk 214 69 69 33 283 69 35 cML_w23GeometryArithmetic7045_119 rIL_w23GeometryArithmetic7045_119 1258 26 40 10103708 1018974545 = (10103708, 1018974545) := by decide +kernel
private theorem w23GeometryArithmetic7045_119_12 : pluckerChunk 214 69 69 33 283 69 35 cML_w23GeometryArithmetic7045_119 rIL_w23GeometryArithmetic7045_119 1258 26 14 10103708 1018974545 = (10103708, 1018974545) := by decide +kernel
private theorem w23GeometryArithmetic7045_119_13 : pluckerChunk 214 69 69 33 283 69 35 cML_w23GeometryArithmetic7045_119 rIL_w23GeometryArithmetic7045_119 1258 14 0 10103708 1018974545 = (10103708, 1018974545) := by decide +kernel
theorem w23GeometryArithmetic7045_119 : pluckerUGFast 214 69 69 33 283 69 = (10103708, 1018974545) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_119 root_w23GeometryArithmetic7045_119 cm_w23GeometryArithmetic7045_119 rl_w23GeometryArithmetic7045_119
  rw [show 69 + 283 = 26 + 326 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_119_0]
  rw [show 326 = 26 + 300 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_119_1]
  rw [show 300 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_119_2]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_119_3]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_119_4]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_119_5]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_119_6]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_119_7]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_119_8]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_119_9]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_119_10]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_119_11]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_119_12]
  exact w23GeometryArithmetic7045_119_13

end Koala7000.MiddleBanks

end BundlePiece19

section BundlePiece20

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w23GeometryArithmetic7045_120 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 730, 762, 793, 823, 852, 880, 907, 933, 958, 982, 1005, 1027, 1048, 1068, 1087, 1105, 1122, 1138, 1153, 1167, 1180, 1192, 1203, 1213, 1222, 1230, 1237, 1243, 1248, 1252, 1255, 1257]
private def rIL_w23GeometryArithmetic7045_120 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230]
private theorem cMF_w23GeometryArithmetic7045_120 : cFastB 69 69 33 283 69 69 = 1258 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_120 : Nat.sqrt 1258 = 35 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_120 : buildCMid 69 69 33 283 (nmin (214 + 1) 69) 0 = cML_w23GeometryArithmetic7045_120 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_120 : buildRInf 4 1258 200 1 = rIL_w23GeometryArithmetic7045_120 := by decide +kernel
private theorem w23GeometryArithmetic7045_120_0 : pluckerChunk 214 69 69 33 283 4 35 cML_w23GeometryArithmetic7045_120 rIL_w23GeometryArithmetic7045_120 1258 26 326 0 0 = (343847, 2347743) := by decide +kernel
private theorem w23GeometryArithmetic7045_120_1 : pluckerChunk 214 69 69 33 283 4 35 cML_w23GeometryArithmetic7045_120 rIL_w23GeometryArithmetic7045_120 1258 26 300 343847 2347743 = (2384379, 21528573) := by decide +kernel
private theorem w23GeometryArithmetic7045_120_2 : pluckerChunk 214 69 69 33 283 4 35 cML_w23GeometryArithmetic7045_120 rIL_w23GeometryArithmetic7045_120 1258 26 274 2384379 21528573 = (7110719, 82477207) := by decide +kernel
private theorem w23GeometryArithmetic7045_120_3 : pluckerChunk 214 69 69 33 283 4 35 cML_w23GeometryArithmetic7045_120 rIL_w23GeometryArithmetic7045_120 1258 26 248 7110719 82477207 = (12180380, 211349828) := by decide +kernel
private theorem w23GeometryArithmetic7045_120_4 : pluckerChunk 214 69 69 33 283 4 35 cML_w23GeometryArithmetic7045_120 rIL_w23GeometryArithmetic7045_120 1258 26 222 12180380 211349828 = (16516447, 416906269) := by decide +kernel
private theorem w23GeometryArithmetic7045_120_5 : pluckerChunk 214 69 69 33 283 4 35 cML_w23GeometryArithmetic7045_120 rIL_w23GeometryArithmetic7045_120 1258 26 196 16516447 416906269 = (20010353, 671791666) := by decide +kernel
private theorem w23GeometryArithmetic7045_120_6 : pluckerChunk 214 69 69 33 283 4 35 cML_w23GeometryArithmetic7045_120 rIL_w23GeometryArithmetic7045_120 1258 26 170 20010353 671791666 = (22653851, 932750923) := by decide +kernel
private theorem w23GeometryArithmetic7045_120_7 : pluckerChunk 214 69 69 33 283 4 35 cML_w23GeometryArithmetic7045_120 rIL_w23GeometryArithmetic7045_120 1258 26 144 22653851 932750923 = (24446941, 1155562824) := by decide +kernel
private theorem w23GeometryArithmetic7045_120_8 : pluckerChunk 214 69 69 33 283 4 35 cML_w23GeometryArithmetic7045_120 rIL_w23GeometryArithmetic7045_120 1258 26 118 24446941 1155562824 = (25404374, 1298408668) := by decide +kernel
private theorem w23GeometryArithmetic7045_120_9 : pluckerChunk 214 69 69 33 283 4 35 cML_w23GeometryArithmetic7045_120 rIL_w23GeometryArithmetic7045_120 1258 26 92 25404374 1298408668 = (25694157, 1348663452) := by decide +kernel
private theorem w23GeometryArithmetic7045_120_10 : pluckerChunk 214 69 69 33 283 4 35 cML_w23GeometryArithmetic7045_120 rIL_w23GeometryArithmetic7045_120 1258 26 66 25694157 1348663452 = (25706056, 1351008512) := by decide +kernel
private theorem w23GeometryArithmetic7045_120_11 : pluckerChunk 214 69 69 33 283 4 35 cML_w23GeometryArithmetic7045_120 rIL_w23GeometryArithmetic7045_120 1258 26 40 25706056 1351008512 = (25706056, 1351008512) := by decide +kernel
private theorem w23GeometryArithmetic7045_120_12 : pluckerChunk 214 69 69 33 283 4 35 cML_w23GeometryArithmetic7045_120 rIL_w23GeometryArithmetic7045_120 1258 26 14 25706056 1351008512 = (25706056, 1351008512) := by decide +kernel
private theorem w23GeometryArithmetic7045_120_13 : pluckerChunk 214 69 69 33 283 4 35 cML_w23GeometryArithmetic7045_120 rIL_w23GeometryArithmetic7045_120 1258 14 0 25706056 1351008512 = (25706056, 1351008512) := by decide +kernel
theorem w23GeometryArithmetic7045_120 : pluckerUGFast 214 69 69 33 283 4 = (25706056, 1351008512) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_120 root_w23GeometryArithmetic7045_120 cm_w23GeometryArithmetic7045_120 rl_w23GeometryArithmetic7045_120
  rw [show 69 + 283 = 26 + 326 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_120_0]
  rw [show 326 = 26 + 300 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_120_1]
  rw [show 300 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_120_2]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_120_3]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_120_4]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_120_5]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_120_6]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_120_7]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_120_8]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_120_9]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_120_10]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_120_11]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_120_12]
  exact w23GeometryArithmetic7045_120_13

private theorem w23GeometryArithmetic7045_121_0 : triRankChunk 136 58 58 28 70 116 0 = 491776 := by decide +kernel
private theorem w23GeometryArithmetic7045_121_1 : triRankChunk 136 58 58 28 70 46 491776 = 3986177 := by decide +kernel
private theorem w23GeometryArithmetic7045_121_2 : triRankChunk 136 58 58 28 46 0 3986177 = 5598378 := by decide +kernel
theorem w23GeometryArithmetic7045_121 : triRankFastB 136 185 58 58 28 = 5598378 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 70 + 116 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_121_0]
  rw [show 116 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_121_1]
  exact w23GeometryArithmetic7045_121_2

private def cML_w23GeometryArithmetic7045_122 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 521, 548, 574, 599, 623, 646, 668, 689, 709, 728, 746, 763, 779, 794, 808, 821, 833, 844, 854, 863, 871, 878, 884, 889, 893, 896, 898]
private def rIL_w23GeometryArithmetic7045_122 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_w23GeometryArithmetic7045_122 : cFastB 58 58 28 243 58 58 = 899 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_122 : Nat.sqrt 899 = 29 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_122 : buildCMid 58 58 28 243 (nmin (185 + 1) 58) 0 = cML_w23GeometryArithmetic7045_122 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_122 : buildRInf 34 899 200 1 = rIL_w23GeometryArithmetic7045_122 := by decide +kernel
private theorem w23GeometryArithmetic7045_122_0 : pluckerChunk 185 58 58 28 243 34 29 cML_w23GeometryArithmetic7045_122 rIL_w23GeometryArithmetic7045_122 899 26 275 0 0 = (241836, 8907744) := by decide +kernel
private theorem w23GeometryArithmetic7045_122_1 : pluckerChunk 185 58 58 28 243 34 29 cML_w23GeometryArithmetic7045_122 rIL_w23GeometryArithmetic7045_122 899 26 249 241836 8907744 = (1631952, 63738123) := by decide +kernel
private theorem w23GeometryArithmetic7045_122_2 : pluckerChunk 185 58 58 28 243 34 29 cML_w23GeometryArithmetic7045_122 rIL_w23GeometryArithmetic7045_122 899 26 223 1631952 63738123 = (4104714, 184181592) := by decide +kernel
private theorem w23GeometryArithmetic7045_122_3 : pluckerChunk 185 58 58 28 243 34 29 cML_w23GeometryArithmetic7045_122 rIL_w23GeometryArithmetic7045_122 899 26 197 4104714 184181592 = (6046589, 327383040) := by decide +kernel
private theorem w23GeometryArithmetic7045_122_4 : pluckerChunk 185 58 58 28 243 34 29 cML_w23GeometryArithmetic7045_122 rIL_w23GeometryArithmetic7045_122 899 26 171 6046589 327383040 = (7380740, 460348496) := by decide +kernel
private theorem w23GeometryArithmetic7045_122_5 : pluckerChunk 185 58 58 28 243 34 29 cML_w23GeometryArithmetic7045_122 rIL_w23GeometryArithmetic7045_122 899 26 145 7380740 460348496 = (8107206, 551479731) := by decide +kernel
private theorem w23GeometryArithmetic7045_122_6 : pluckerChunk 185 58 58 28 243 34 29 cML_w23GeometryArithmetic7045_122 rIL_w23GeometryArithmetic7045_122 899 26 119 8107206 551479731 = (8283590, 577987837) := by decide +kernel
private theorem w23GeometryArithmetic7045_122_7 : pluckerChunk 185 58 58 28 243 34 29 cML_w23GeometryArithmetic7045_122 rIL_w23GeometryArithmetic7045_122 899 26 93 8283590 577987837 = (8283981, 578057578) := by decide +kernel
private theorem w23GeometryArithmetic7045_122_8 : pluckerChunk 185 58 58 28 243 34 29 cML_w23GeometryArithmetic7045_122 rIL_w23GeometryArithmetic7045_122 899 26 67 8283981 578057578 = (8283981, 578057578) := by decide +kernel
private theorem w23GeometryArithmetic7045_122_9 : pluckerChunk 185 58 58 28 243 34 29 cML_w23GeometryArithmetic7045_122 rIL_w23GeometryArithmetic7045_122 899 26 41 8283981 578057578 = (8283981, 578057578) := by decide +kernel
private theorem w23GeometryArithmetic7045_122_10 : pluckerChunk 185 58 58 28 243 34 29 cML_w23GeometryArithmetic7045_122 rIL_w23GeometryArithmetic7045_122 899 26 15 8283981 578057578 = (8283981, 578057578) := by decide +kernel
private theorem w23GeometryArithmetic7045_122_11 : pluckerChunk 185 58 58 28 243 34 29 cML_w23GeometryArithmetic7045_122 rIL_w23GeometryArithmetic7045_122 899 15 0 8283981 578057578 = (8283981, 578057578) := by decide +kernel
theorem w23GeometryArithmetic7045_122 : pluckerUGFast 185 58 58 28 243 34 = (8283981, 578057578) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_122 root_w23GeometryArithmetic7045_122 cm_w23GeometryArithmetic7045_122 rl_w23GeometryArithmetic7045_122
  rw [show 58 + 243 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_122_0]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_122_1]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_122_2]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_122_3]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_122_4]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_122_5]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_122_6]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_122_7]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_122_8]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_122_9]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_122_10]
  exact w23GeometryArithmetic7045_122_11

private def cML_w23GeometryArithmetic7045_123 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 521, 548, 574, 599, 623, 646, 668, 689, 709, 728, 746, 763, 779, 794, 808, 821, 833, 844, 854, 863, 871, 878, 884, 889, 893, 896, 898]
private def rIL_w23GeometryArithmetic7045_123 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888]
private theorem cMF_w23GeometryArithmetic7045_123 : cFastB 58 58 28 243 58 58 = 899 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_123 : Nat.sqrt 899 = 29 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_123 : buildCMid 58 58 28 243 (nmin (185 + 1) 58) 0 = cML_w23GeometryArithmetic7045_123 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_123 : buildRInf 12 899 200 1 = rIL_w23GeometryArithmetic7045_123 := by decide +kernel
private theorem w23GeometryArithmetic7045_123_0 : pluckerChunk 185 58 58 28 243 12 29 cML_w23GeometryArithmetic7045_123 rIL_w23GeometryArithmetic7045_123 899 26 275 0 0 = (279874, 4150838) := by decide +kernel
private theorem w23GeometryArithmetic7045_123_1 : pluckerChunk 185 58 58 28 243 12 29 cML_w23GeometryArithmetic7045_123 rIL_w23GeometryArithmetic7045_123 899 26 249 279874 4150838 = (1912518, 32596287) := by decide +kernel
private theorem w23GeometryArithmetic7045_123_2 : pluckerChunk 185 58 58 28 243 12 29 cML_w23GeometryArithmetic7045_123 rIL_w23GeometryArithmetic7045_123 899 26 223 1912518 32596287 = (4919418, 108651031) := by decide +kernel
private theorem w23GeometryArithmetic7045_123_3 : pluckerChunk 185 58 58 28 243 12 29 cML_w23GeometryArithmetic7045_123 rIL_w23GeometryArithmetic7045_123 899 26 197 4919418 108651031 = (7446906, 231307779) := by decide +kernel
private theorem w23GeometryArithmetic7045_123_4 : pluckerChunk 185 58 58 28 243 12 29 cML_w23GeometryArithmetic7045_123 rIL_w23GeometryArithmetic7045_123 899 26 171 7446906 231307779 = (9367071, 374163323) := by decide +kernel
private theorem w23GeometryArithmetic7045_123_5 : pluckerChunk 185 58 58 28 243 12 29 cML_w23GeometryArithmetic7045_123 rIL_w23GeometryArithmetic7045_123 899 26 145 9367071 374163323 = (10679512, 505653955) := by decide +kernel
private theorem w23GeometryArithmetic7045_123_6 : pluckerChunk 185 58 58 28 243 12 29 cML_w23GeometryArithmetic7045_123 rIL_w23GeometryArithmetic7045_123 899 26 119 10679512 505653955 = (11384639, 594232424) := by decide +kernel
private theorem w23GeometryArithmetic7045_123_7 : pluckerChunk 185 58 58 28 243 12 29 cML_w23GeometryArithmetic7045_123 rIL_w23GeometryArithmetic7045_123 899 26 93 11384639 594232424 = (11564385, 621185618) := by decide +kernel
private theorem w23GeometryArithmetic7045_123_8 : pluckerChunk 185 58 58 28 243 12 29 cML_w23GeometryArithmetic7045_123 rIL_w23GeometryArithmetic7045_123 899 26 67 11564385 621185618 = (11566517, 621557588) := by decide +kernel
private theorem w23GeometryArithmetic7045_123_9 : pluckerChunk 185 58 58 28 243 12 29 cML_w23GeometryArithmetic7045_123 rIL_w23GeometryArithmetic7045_123 899 26 41 11566517 621557588 = (11566517, 621557588) := by decide +kernel
private theorem w23GeometryArithmetic7045_123_10 : pluckerChunk 185 58 58 28 243 12 29 cML_w23GeometryArithmetic7045_123 rIL_w23GeometryArithmetic7045_123 899 26 15 11566517 621557588 = (11566517, 621557588) := by decide +kernel
private theorem w23GeometryArithmetic7045_123_11 : pluckerChunk 185 58 58 28 243 12 29 cML_w23GeometryArithmetic7045_123 rIL_w23GeometryArithmetic7045_123 899 15 0 11566517 621557588 = (11566517, 621557588) := by decide +kernel
theorem w23GeometryArithmetic7045_123 : pluckerUGFast 185 58 58 28 243 12 = (11566517, 621557588) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_123 root_w23GeometryArithmetic7045_123 cm_w23GeometryArithmetic7045_123 rl_w23GeometryArithmetic7045_123
  rw [show 58 + 243 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_123_0]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_123_1]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_123_2]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_123_3]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_123_4]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_123_5]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_123_6]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_123_7]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_123_8]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_123_9]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_123_10]
  exact w23GeometryArithmetic7045_123_11

private theorem w23GeometryArithmetic7045_124_0 : triRankChunk 127 54 54 26 70 104 0 = 456013 := by decide +kernel
private theorem w23GeometryArithmetic7045_124_1 : triRankChunk 127 54 54 26 70 34 456013 = 3541885 := by decide +kernel
private theorem w23GeometryArithmetic7045_124_2 : triRankChunk 127 54 54 26 34 0 3541885 = 4260603 := by decide +kernel
theorem w23GeometryArithmetic7045_124 : triRankFastB 127 173 54 54 26 = 4260603 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 70 + 104 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_124_0]
  rw [show 104 = 70 + 34 by decide, triRankChunk_add, Nat.zero_add, w23GeometryArithmetic7045_124_1]
  exact w23GeometryArithmetic7045_124_2

private def cML_w23GeometryArithmetic7045_125 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 458, 483, 507, 530, 552, 573, 593, 612, 630, 647, 663, 678, 692, 705, 717, 728, 738, 747, 755, 762, 768, 773, 777, 780, 782]
private def rIL_w23GeometryArithmetic7045_125 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587, 628, 669, 711, 753]
private theorem cMF_w23GeometryArithmetic7045_125 : cFastB 54 54 26 227 54 54 = 783 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_125 : Nat.sqrt 783 = 27 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_125 : buildCMid 54 54 26 227 (nmin (173 + 1) 54) 0 = cML_w23GeometryArithmetic7045_125 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_125 : buildRInf 26 783 200 1 = rIL_w23GeometryArithmetic7045_125 := by decide +kernel
private theorem w23GeometryArithmetic7045_125_0 : pluckerChunk 173 54 54 26 227 26 27 cML_w23GeometryArithmetic7045_125 rIL_w23GeometryArithmetic7045_125 783 26 255 0 0 = (234920, 6773780) := by decide +kernel
private theorem w23GeometryArithmetic7045_125_1 : pluckerChunk 173 54 54 26 227 26 27 cML_w23GeometryArithmetic7045_125 rIL_w23GeometryArithmetic7045_125 783 26 229 234920 6773780 = (1580940, 49102683) := by decide +kernel
private theorem w23GeometryArithmetic7045_125_2 : pluckerChunk 173 54 54 26 227 26 27 cML_w23GeometryArithmetic7045_125 rIL_w23GeometryArithmetic7045_125 783 26 203 1580940 49102683 = (3680070, 140084559) := by decide +kernel
private theorem w23GeometryArithmetic7045_125_3 : pluckerChunk 173 54 54 26 227 26 27 cML_w23GeometryArithmetic7045_125 rIL_w23GeometryArithmetic7045_125 783 26 177 3680070 140084559 = (5259479, 249307803) := by decide +kernel
private theorem w23GeometryArithmetic7045_125_4 : pluckerChunk 173 54 54 26 227 26 27 cML_w23GeometryArithmetic7045_125 rIL_w23GeometryArithmetic7045_125 783 26 151 5259479 249307803 = (6309580, 349090031) := by decide +kernel
private theorem w23GeometryArithmetic7045_125_5 : pluckerChunk 173 54 54 26 227 26 27 cML_w23GeometryArithmetic7045_125 rIL_w23GeometryArithmetic7045_125 783 26 125 6309580 349090031 = (6830783, 411954647) := by decide +kernel
private theorem w23GeometryArithmetic7045_125_6 : pluckerChunk 173 54 54 26 227 26 27 cML_w23GeometryArithmetic7045_125 rIL_w23GeometryArithmetic7045_125 783 26 99 6830783 411954647 = (6915355, 424174574) := by decide +kernel
private theorem w23GeometryArithmetic7045_125_7 : pluckerChunk 173 54 54 26 227 26 27 cML_w23GeometryArithmetic7045_125 rIL_w23GeometryArithmetic7045_125 783 26 73 6915355 424174574 = (6915355, 424174574) := by decide +kernel
private theorem w23GeometryArithmetic7045_125_8 : pluckerChunk 173 54 54 26 227 26 27 cML_w23GeometryArithmetic7045_125 rIL_w23GeometryArithmetic7045_125 783 26 47 6915355 424174574 = (6915355, 424174574) := by decide +kernel
private theorem w23GeometryArithmetic7045_125_9 : pluckerChunk 173 54 54 26 227 26 27 cML_w23GeometryArithmetic7045_125 rIL_w23GeometryArithmetic7045_125 783 26 21 6915355 424174574 = (6915355, 424174574) := by decide +kernel
private theorem w23GeometryArithmetic7045_125_10 : pluckerChunk 173 54 54 26 227 26 27 cML_w23GeometryArithmetic7045_125 rIL_w23GeometryArithmetic7045_125 783 21 0 6915355 424174574 = (6915355, 424174574) := by decide +kernel
theorem w23GeometryArithmetic7045_125 : pluckerUGFast 173 54 54 26 227 26 = (6915355, 424174574) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_125 root_w23GeometryArithmetic7045_125 cm_w23GeometryArithmetic7045_125 rl_w23GeometryArithmetic7045_125
  rw [show 54 + 227 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_125_0]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_125_1]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_125_2]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_125_3]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_125_4]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_125_5]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_125_6]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_125_7]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_125_8]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_125_9]
  exact w23GeometryArithmetic7045_125_10

end Koala7000.MiddleBanks

end BundlePiece20

section BundlePiece21

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w23GeometryArithmetic7045_126 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 458, 483, 507, 530, 552, 573, 593, 612, 630, 647, 663, 678, 692, 705, 717, 728, 738, 747, 755, 762, 768, 773, 777, 780, 782]
private def rIL_w23GeometryArithmetic7045_126 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747]
private theorem cMF_w23GeometryArithmetic7045_126 : cFastB 54 54 26 227 54 54 = 783 := by decide +kernel
private theorem root_w23GeometryArithmetic7045_126 : Nat.sqrt 783 = 27 := by decide +kernel
private theorem cm_w23GeometryArithmetic7045_126 : buildCMid 54 54 26 227 (nmin (173 + 1) 54) 0 = cML_w23GeometryArithmetic7045_126 := by decide +kernel
private theorem rl_w23GeometryArithmetic7045_126 : buildRInf 18 783 200 1 = rIL_w23GeometryArithmetic7045_126 := by decide +kernel
private theorem w23GeometryArithmetic7045_126_0 : pluckerChunk 173 54 54 26 227 18 27 cML_w23GeometryArithmetic7045_126 rIL_w23GeometryArithmetic7045_126 783 26 255 0 0 = (248752, 5182316) := by decide +kernel
private theorem w23GeometryArithmetic7045_126_1 : pluckerChunk 173 54 54 26 227 18 27 cML_w23GeometryArithmetic7045_126 rIL_w23GeometryArithmetic7045_126 783 26 229 248752 5182316 = (1682964, 38798619) := by decide +kernel
private theorem w23GeometryArithmetic7045_126_2 : pluckerChunk 173 54 54 26 227 18 27 cML_w23GeometryArithmetic7045_126 rIL_w23GeometryArithmetic7045_126 783 26 203 1682964 38798619 = (3954582, 117944226) := by decide +kernel
private theorem w23GeometryArithmetic7045_126_3 : pluckerChunk 173 54 54 26 227 18 27 cML_w23GeometryArithmetic7045_126 rIL_w23GeometryArithmetic7045_126 783 26 177 3954582 117944226 = (5710557, 224086314) := by decide +kernel
private theorem w23GeometryArithmetic7045_126_4 : pluckerChunk 173 54 54 26 227 18 27 cML_w23GeometryArithmetic7045_126 rIL_w23GeometryArithmetic7045_126 783 26 151 5710557 224086314 = (6937224, 329968818) := by decide +kernel
private theorem w23GeometryArithmetic7045_126_5 : pluckerChunk 173 54 54 26 227 18 27 cML_w23GeometryArithmetic7045_126 rIL_w23GeometryArithmetic7045_126 783 26 125 6937224 329968818 = (7634583, 408067596) := by decide +kernel
private theorem w23GeometryArithmetic7045_126_6 : pluckerChunk 173 54 54 26 227 18 27 cML_w23GeometryArithmetic7045_126 rIL_w23GeometryArithmetic7045_126 783 26 99 7634583 408067596 = (7835639, 435541140) := by decide +kernel
private theorem w23GeometryArithmetic7045_126_7 : pluckerChunk 173 54 54 26 227 18 27 cML_w23GeometryArithmetic7045_126 rIL_w23GeometryArithmetic7045_126 783 26 73 7835639 435541140 = (7838583, 436016355) := by decide +kernel
private theorem w23GeometryArithmetic7045_126_8 : pluckerChunk 173 54 54 26 227 18 27 cML_w23GeometryArithmetic7045_126 rIL_w23GeometryArithmetic7045_126 783 26 47 7838583 436016355 = (7838583, 436016355) := by decide +kernel
private theorem w23GeometryArithmetic7045_126_9 : pluckerChunk 173 54 54 26 227 18 27 cML_w23GeometryArithmetic7045_126 rIL_w23GeometryArithmetic7045_126 783 26 21 7838583 436016355 = (7838583, 436016355) := by decide +kernel
private theorem w23GeometryArithmetic7045_126_10 : pluckerChunk 173 54 54 26 227 18 27 cML_w23GeometryArithmetic7045_126 rIL_w23GeometryArithmetic7045_126 783 21 0 7838583 436016355 = (7838583, 436016355) := by decide +kernel
theorem w23GeometryArithmetic7045_126 : pluckerUGFast 173 54 54 26 227 18 = (7838583, 436016355) := by
  apply pluckerUGFast_of_chunk cMF_w23GeometryArithmetic7045_126 root_w23GeometryArithmetic7045_126 cm_w23GeometryArithmetic7045_126 rl_w23GeometryArithmetic7045_126
  rw [show 54 + 227 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_126_0]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_126_1]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_126_2]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_126_3]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_126_4]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_126_5]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_126_6]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_126_7]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_126_8]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w23GeometryArithmetic7045_126_9]
  exact w23GeometryArithmetic7045_126_10

end Koala7000.MiddleBanks

end BundlePiece21
