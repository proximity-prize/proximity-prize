import ProximityPrize.SubmissionLower.MiddleBanks7000Core

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w15OpeningGeometryArithmetic7045_0_0 : triRankChunk 203 89 89 42 70 207 0 = 766561 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_0_1 : triRankChunk 203 89 89 42 70 137 766561 = 6336189 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_0_2 : triRankChunk 203 89 89 42 70 67 6336189 = 20741221 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_0_3 : triRankChunk 203 89 89 42 67 0 20741221 = 28224355 := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_0 : triRankFastB 203 276 89 89 42 = 28224355 := by
  apply triRankFastB_of_chunk
  rw [show 276 + 1 = 70 + 207 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_0_0]
  rw [show 207 = 70 + 137 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_0_1]
  rw [show 137 = 70 + 67 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_0_2]
  exact w15OpeningGeometryArithmetic7045_0_3

private def cML_w15OpeningGeometryArithmetic7045_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1203, 1244, 1284, 1323, 1361, 1398, 1434, 1469, 1503, 1536, 1568, 1599, 1629, 1658, 1686, 1713, 1739, 1764, 1788, 1811, 1833, 1854, 1874, 1893, 1911, 1928, 1944, 1959, 1973, 1986, 1998, 2009, 2019, 2028, 2036, 2043, 2049, 2054, 2058, 2061, 2063]
private def rIL_w15OpeningGeometryArithmetic7045_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889, 1933, 1977, 2022]
private theorem cMF_w15OpeningGeometryArithmetic7045_1 : cFastB 89 89 42 365 89 89 = 2064 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_1 : Nat.sqrt 2064 = 45 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_1 : buildCMid 89 89 42 365 (nmin (276 + 1) 89) 0 = cML_w15OpeningGeometryArithmetic7045_1 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_1 : buildRInf 1 2064 200 1 = rIL_w15OpeningGeometryArithmetic7045_1 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_1_0 : pluckerChunk 276 89 89 42 365 1 45 cML_w15OpeningGeometryArithmetic7045_1 rIL_w15OpeningGeometryArithmetic7045_1 2064 26 428 0 0 = (456232, 1744812) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_1_1 : pluckerChunk 276 89 89 42 365 1 45 cML_w15OpeningGeometryArithmetic7045_1 rIL_w15OpeningGeometryArithmetic7045_1 2064 26 402 456232 1744812 = (3213324, 19323951) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_1_2 : pluckerChunk 276 89 89 42 365 1 45 cML_w15OpeningGeometryArithmetic7045_1 rIL_w15OpeningGeometryArithmetic7045_1 2064 26 376 3213324 19323951 = (10048649, 82755915) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_1_3 : pluckerChunk 276 89 89 42 365 1 45 cML_w15OpeningGeometryArithmetic7045_1 rIL_w15OpeningGeometryArithmetic7045_1 2064 26 350 10048649 82755915 = (21261105, 233604289) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_1_4 : pluckerChunk 276 89 89 42 365 1 45 cML_w15OpeningGeometryArithmetic7045_1 rIL_w15OpeningGeometryArithmetic7045_1 2064 26 324 21261105 233604289 = (32384060, 515334725) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_1_5 : pluckerChunk 276 89 89 42 365 1 45 cML_w15OpeningGeometryArithmetic7045_1 rIL_w15OpeningGeometryArithmetic7045_1 2064 26 298 32384060 515334725 = (42473584, 960592998) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_1_6 : pluckerChunk 276 89 89 42 365 1 45 cML_w15OpeningGeometryArithmetic7045_1 rIL_w15OpeningGeometryArithmetic7045_1 2064 26 272 42473584 960592998 = (51255285, 1559479602) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_1_7 : pluckerChunk 276 89 89 42 365 1 45 cML_w15OpeningGeometryArithmetic7045_1 rIL_w15OpeningGeometryArithmetic7045_1 2064 26 246 51255285 1559479602 = (58645239, 2254040092) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_1_8 : pluckerChunk 276 89 89 42 365 1 45 cML_w15OpeningGeometryArithmetic7045_1 rIL_w15OpeningGeometryArithmetic7045_1 2064 26 220 58645239 2254040092 = (64639929, 2972202446) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_1_9 : pluckerChunk 276 89 89 42 365 1 45 cML_w15OpeningGeometryArithmetic7045_1 rIL_w15OpeningGeometryArithmetic7045_1 2064 26 194 64639929 2972202446 = (69239355, 3641412936) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_1_10 : pluckerChunk 276 89 89 42 365 1 45 cML_w15OpeningGeometryArithmetic7045_1 rIL_w15OpeningGeometryArithmetic7045_1 2064 26 168 69239355 3641412936 = (72444102, 4189226644) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_1_11 : pluckerChunk 276 89 89 42 365 1 45 cML_w15OpeningGeometryArithmetic7045_1 rIL_w15OpeningGeometryArithmetic7045_1 2064 26 142 72444102 4189226644 = (74303505, 4553491898) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_1_12 : pluckerChunk 276 89 89 42 365 1 45 cML_w15OpeningGeometryArithmetic7045_1 rIL_w15OpeningGeometryArithmetic7045_1 2064 26 116 74303505 4553491898 = (75054944, 4719361017) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_1_13 : pluckerChunk 276 89 89 42 365 1 45 cML_w15OpeningGeometryArithmetic7045_1 rIL_w15OpeningGeometryArithmetic7045_1 2064 26 90 75054944 4719361017 = (75164180, 4746174016) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_1_14 : pluckerChunk 276 89 89 42 365 1 45 cML_w15OpeningGeometryArithmetic7045_1 rIL_w15OpeningGeometryArithmetic7045_1 2064 26 64 75164180 4746174016 = (75164180, 4746174016) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_1_15 : pluckerChunk 276 89 89 42 365 1 45 cML_w15OpeningGeometryArithmetic7045_1 rIL_w15OpeningGeometryArithmetic7045_1 2064 26 38 75164180 4746174016 = (75164180, 4746174016) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_1_16 : pluckerChunk 276 89 89 42 365 1 45 cML_w15OpeningGeometryArithmetic7045_1 rIL_w15OpeningGeometryArithmetic7045_1 2064 26 12 75164180 4746174016 = (75164180, 4746174016) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_1_17 : pluckerChunk 276 89 89 42 365 1 45 cML_w15OpeningGeometryArithmetic7045_1 rIL_w15OpeningGeometryArithmetic7045_1 2064 12 0 75164180 4746174016 = (75164180, 4746174016) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_1 : pluckerUGFast 276 89 89 42 365 1 = (75164180, 4746174016) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_1 root_w15OpeningGeometryArithmetic7045_1 cm_w15OpeningGeometryArithmetic7045_1 rl_w15OpeningGeometryArithmetic7045_1
  rw [show 89 + 365 = 26 + 428 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_1_0]
  rw [show 428 = 26 + 402 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_1_1]
  rw [show 402 = 26 + 376 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_1_2]
  rw [show 376 = 26 + 350 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_1_3]
  rw [show 350 = 26 + 324 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_1_4]
  rw [show 324 = 26 + 298 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_1_5]
  rw [show 298 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_1_6]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_1_7]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_1_8]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_1_9]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_1_10]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_1_11]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_1_12]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_1_13]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_1_14]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_1_15]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_1_16]
  exact w15OpeningGeometryArithmetic7045_1_17

private theorem w15OpeningGeometryArithmetic7045_2_0 : triRankChunk 208 91 91 43 70 214 0 = 770649 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_2_1 : triRankChunk 208 91 91 43 70 144 770649 = 6414955 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_2_2 : triRankChunk 208 91 91 43 70 74 6414955 = 21314615 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_2_3 : triRankChunk 208 91 91 43 70 4 21314615 = 30965990 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_2_4 : triRankChunk 208 91 91 43 4 0 30965990 = 30970105 := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_2 : triRankFastB 208 283 91 91 43 = 30970105 := by
  apply triRankFastB_of_chunk
  rw [show 283 + 1 = 70 + 214 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_2_0]
  rw [show 214 = 70 + 144 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_2_1]
  rw [show 144 = 70 + 74 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_2_2]
  rw [show 74 = 70 + 4 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_2_3]
  exact w15OpeningGeometryArithmetic7045_2_4

private def cML_w15OpeningGeometryArithmetic7045_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1253, 1295, 1336, 1376, 1415, 1453, 1490, 1526, 1561, 1595, 1628, 1660, 1691, 1721, 1750, 1778, 1805, 1831, 1856, 1880, 1903, 1925, 1946, 1966, 1985, 2003, 2020, 2036, 2051, 2065, 2078, 2090, 2101, 2111, 2120, 2128, 2135, 2141, 2146, 2150, 2153, 2155]
private def rIL_w15OpeningGeometryArithmetic7045_3 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153]
private theorem cMF_w15OpeningGeometryArithmetic7045_3 : cFastB 91 91 43 374 91 91 = 2156 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_3 : Nat.sqrt 2156 = 46 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_3 : buildCMid 91 91 43 374 (nmin (283 + 1) 91) 0 = cML_w15OpeningGeometryArithmetic7045_3 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_3 : buildRInf 2 2156 200 1 = rIL_w15OpeningGeometryArithmetic7045_3 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_3_0 : pluckerChunk 283 91 91 43 374 2 46 cML_w15OpeningGeometryArithmetic7045_3 rIL_w15OpeningGeometryArithmetic7045_3 2156 26 439 0 0 = (466606, 2250982) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_3_1 : pluckerChunk 283 91 91 43 374 2 46 cML_w15OpeningGeometryArithmetic7045_3 rIL_w15OpeningGeometryArithmetic7045_3 2156 26 413 466606 2250982 = (3289842, 23070579) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_3_2 : pluckerChunk 283 91 91 43 374 2 46 cML_w15OpeningGeometryArithmetic7045_3 rIL_w15OpeningGeometryArithmetic7045_3 2156 26 387 3289842 23070579 = (10299809, 95098310) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_3_3 : pluckerChunk 283 91 91 43 374 2 46 cML_w15OpeningGeometryArithmetic7045_3 rIL_w15OpeningGeometryArithmetic7045_3 2156 26 361 10299809 95098310 = (22083477, 262628066) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_3_4 : pluckerChunk 283 91 91 43 374 2 46 cML_w15OpeningGeometryArithmetic7045_3 rIL_w15OpeningGeometryArithmetic7045_3 2156 26 335 22083477 262628066 = (34007271, 571492630) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_3_5 : pluckerChunk 283 91 91 43 374 2 46 cML_w15OpeningGeometryArithmetic7045_3 rIL_w15OpeningGeometryArithmetic7045_3 2156 26 309 34007271 571492630 = (44853187, 1056169467) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_3_6 : pluckerChunk 283 91 91 43 374 2 46 cML_w15OpeningGeometryArithmetic7045_3 rIL_w15OpeningGeometryArithmetic7045_3 2156 26 283 44853187 1056169467 = (54337939, 1707471847) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_3_7 : pluckerChunk 283 91 91 43 374 2 46 cML_w15OpeningGeometryArithmetic7045_3 rIL_w15OpeningGeometryArithmetic7045_3 2156 26 257 54337939 1707471847 = (62369937, 2466060041) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_3_8 : pluckerChunk 283 91 91 43 374 2 46 cML_w15OpeningGeometryArithmetic7045_3 rIL_w15OpeningGeometryArithmetic7045_3 2156 26 231 62369937 2466060041 = (68944479, 3256815019) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_3_9 : pluckerChunk 283 91 91 43 374 2 46 cML_w15OpeningGeometryArithmetic7045_3 rIL_w15OpeningGeometryArithmetic7045_3 2156 26 205 68944479 3256815019 = (74061565, 4003949069) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_3_10 : pluckerChunk 283 91 91 43 374 2 46 cML_w15OpeningGeometryArithmetic7045_3 rIL_w15OpeningGeometryArithmetic7045_3 2156 26 179 74061565 4003949069 = (77721233, 4631681547) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_3_11 : pluckerChunk 283 91 91 43 374 2 46 cML_w15OpeningGeometryArithmetic7045_3 rIL_w15OpeningGeometryArithmetic7045_3 2156 26 153 77721233 4631681547 = (79953684, 5070601320) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_3_12 : pluckerChunk 283 91 91 43 374 2 46 cML_w15OpeningGeometryArithmetic7045_3 rIL_w15OpeningGeometryArithmetic7045_3 2156 26 127 79953684 5070601320 = (80960547, 5293576916) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_3_13 : pluckerChunk 283 91 91 43 374 2 46 cML_w15OpeningGeometryArithmetic7045_3 rIL_w15OpeningGeometryArithmetic7045_3 2156 26 101 80960547 5293576916 = (81172434, 5345823231) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_3_14 : pluckerChunk 283 91 91 43 374 2 46 cML_w15OpeningGeometryArithmetic7045_3 rIL_w15OpeningGeometryArithmetic7045_3 2156 26 75 81172434 5345823231 = (81173395, 5346086935) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_3_15 : pluckerChunk 283 91 91 43 374 2 46 cML_w15OpeningGeometryArithmetic7045_3 rIL_w15OpeningGeometryArithmetic7045_3 2156 26 49 81173395 5346086935 = (81173395, 5346086935) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_3_16 : pluckerChunk 283 91 91 43 374 2 46 cML_w15OpeningGeometryArithmetic7045_3 rIL_w15OpeningGeometryArithmetic7045_3 2156 26 23 81173395 5346086935 = (81173395, 5346086935) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_3_17 : pluckerChunk 283 91 91 43 374 2 46 cML_w15OpeningGeometryArithmetic7045_3 rIL_w15OpeningGeometryArithmetic7045_3 2156 23 0 81173395 5346086935 = (81173395, 5346086935) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_3 : pluckerUGFast 283 91 91 43 374 2 = (81173395, 5346086935) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_3 root_w15OpeningGeometryArithmetic7045_3 cm_w15OpeningGeometryArithmetic7045_3 rl_w15OpeningGeometryArithmetic7045_3
  rw [show 91 + 374 = 26 + 439 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_3_0]
  rw [show 439 = 26 + 413 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_3_1]
  rw [show 413 = 26 + 387 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_3_2]
  rw [show 387 = 26 + 361 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_3_3]
  rw [show 361 = 26 + 335 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_3_4]
  rw [show 335 = 26 + 309 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_3_5]
  rw [show 309 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_3_6]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_3_7]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_3_8]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_3_9]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_3_10]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_3_11]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_3_12]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_3_13]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_3_14]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_3_15]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_3_16]
  exact w15OpeningGeometryArithmetic7045_3_17

private theorem w15OpeningGeometryArithmetic7045_4_0 : triRankChunk 330 145 145 68 70 380 0 = 1239525 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_4_1 : triRankChunk 330 145 145 68 70 310 1239525 = 9796675 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_4_2 : triRankChunk 330 145 145 68 70 240 9796675 = 33997530 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_4_3 : triRankChunk 330 145 145 68 70 170 33997530 = 81419646 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_4_4 : triRankChunk 330 145 145 68 70 100 81419646 = 151521231 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_4_5 : triRankChunk 330 145 145 68 70 30 151521231 = 192125160 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_4_6 : triRankChunk 330 145 145 68 30 0 192125160 = 193654080 := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_4 : triRankFastB 330 449 145 145 68 = 193654080 := by
  apply triRankFastB_of_chunk
  rw [show 449 + 1 = 70 + 380 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_4_0]
  rw [show 380 = 70 + 310 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_4_1]
  rw [show 310 = 70 + 240 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_4_2]
  rw [show 240 = 70 + 170 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_4_3]
  rw [show 170 = 70 + 100 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_4_4]
  rw [show 100 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_4_5]
  exact w15OpeningGeometryArithmetic7045_4_6

private def cML_w15OpeningGeometryArithmetic7045_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2484, 2553, 2622, 2691, 2760, 2829, 2898, 2967, 3036, 3104, 3171, 3237, 3302, 3366, 3429, 3491, 3552, 3612, 3671, 3729, 3786, 3842, 3897, 3951, 4004, 4056, 4107, 4157, 4206, 4254, 4301, 4347, 4392, 4436, 4479, 4521, 4562, 4602, 4641, 4679, 4716, 4752, 4787, 4821, 4854, 4886, 4917, 4947, 4976, 5004, 5031, 5057, 5082, 5106, 5129, 5151, 5172, 5192, 5211, 5229, 5246, 5262, 5277, 5291, 5304, 5316, 5327, 5337, 5346, 5354, 5361, 5367, 5372, 5376, 5379, 5381]
private def rIL_w15OpeningGeometryArithmetic7045_5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314, 4381, 4448, 4516, 4584, 4653, 4722, 4792, 4862, 4933, 5004, 5076, 5148, 5221, 5294, 5368]
private theorem cMF_w15OpeningGeometryArithmetic7045_5 : cFastB 145 145 68 594 145 145 = 5382 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_5 : Nat.sqrt 5382 = 73 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_5 : buildCMid 145 145 68 594 (nmin (449 + 1) 145) 0 = cML_w15OpeningGeometryArithmetic7045_5 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_5 : buildRInf 8 5382 200 1 = rIL_w15OpeningGeometryArithmetic7045_5 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_0 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 713 0 0 = (743246, 8042138) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_1 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 687 743246 8042138 = (5330322, 69273951) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_2 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 661 5330322 69273951 = (16997409, 258249324) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_3 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 635 16997409 258249324 = (38561793, 671287824) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_4 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 609 38561793 671287824 = (72421866, 1422403784) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_5 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 583 72421866 1422403784 = (119055370, 2637646417) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_6 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 557 119055370 2637646417 = (166669661, 4430807080) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_7 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 531 166669661 4430807080 = (211857379, 6900322979) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_8 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 505 211857379 6900322979 = (254048486, 10095118701) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_9 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 479 254048486 10095118701 = (292839614, 13965870116) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_10 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 453 292839614 13965870116 = (328031518, 18378876085) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_11 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 427 328031518 18378876085 = (359585378, 23153807740) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_12 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 401 359585378 23153807740 = (387501006, 28101513503) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_13 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 375 387501006 28101513503 = (411778402, 33032805310) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_14 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 349 411778402 33032805310 = (432417566, 37758495097) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_15 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 323 432417566 37758495097 = (449418498, 42089394800) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_16 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 297 449418498 42089394800 = (462781198, 45836316355) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_17 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 271 462781198 45836316355 = (472534036, 48819166508) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_18 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 245 472534036 48819166508 = (478921872, 50934640338) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_19 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 219 478921872 50934640338 = (482445496, 52192109194) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_20 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 193 482445496 52192109194 = (483834312, 52725287430) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_21 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 167 483834312 52725287430 = (484046212, 52812628998) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_22 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 141 484046212 52812628998 = (484046212, 52812628998) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_23 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 115 484046212 52812628998 = (484046212, 52812628998) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_24 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 89 484046212 52812628998 = (484046212, 52812628998) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_25 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 63 484046212 52812628998 = (484046212, 52812628998) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_26 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 37 484046212 52812628998 = (484046212, 52812628998) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_27 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 26 11 484046212 52812628998 = (484046212, 52812628998) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_5_28 : pluckerChunk 449 145 145 68 594 8 73 cML_w15OpeningGeometryArithmetic7045_5 rIL_w15OpeningGeometryArithmetic7045_5 5382 11 0 484046212 52812628998 = (484046212, 52812628998) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_5 : pluckerUGFast 449 145 145 68 594 8 = (484046212, 52812628998) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_5 root_w15OpeningGeometryArithmetic7045_5 cm_w15OpeningGeometryArithmetic7045_5 rl_w15OpeningGeometryArithmetic7045_5
  rw [show 145 + 594 = 26 + 713 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_0]
  rw [show 713 = 26 + 687 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_1]
  rw [show 687 = 26 + 661 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_2]
  rw [show 661 = 26 + 635 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_3]
  rw [show 635 = 26 + 609 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_4]
  rw [show 609 = 26 + 583 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_5]
  rw [show 583 = 26 + 557 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_6]
  rw [show 557 = 26 + 531 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_7]
  rw [show 531 = 26 + 505 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_8]
  rw [show 505 = 26 + 479 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_9]
  rw [show 479 = 26 + 453 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_10]
  rw [show 453 = 26 + 427 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_11]
  rw [show 427 = 26 + 401 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_12]
  rw [show 401 = 26 + 375 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_13]
  rw [show 375 = 26 + 349 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_14]
  rw [show 349 = 26 + 323 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_15]
  rw [show 323 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_16]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_17]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_18]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_19]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_20]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_21]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_22]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_23]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_24]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_25]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_26]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_5_27]
  exact w15OpeningGeometryArithmetic7045_5_28

end Koala7000.MiddleBanks

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w15OpeningGeometryArithmetic7045_6_0 : triRankChunk 330 146 146 68 70 380 0 = 1289581 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_6_1 : triRankChunk 330 146 146 68 70 310 1289581 = 10025542 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_6_2 : triRankChunk 330 146 146 68 70 240 10025542 = 34590660 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_6_3 : triRankChunk 330 146 146 68 70 170 34590660 = 82629220 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_6_4 : triRankChunk 330 146 146 68 70 100 82629220 = 153442655 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_6_5 : triRankChunk 330 146 146 68 70 30 153442655 = 194106798 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_6_6 : triRankChunk 330 146 146 68 30 0 194106798 = 195635718 := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_6 : triRankFastB 330 449 146 146 68 = 195635718 := by
  apply triRankFastB_of_chunk
  rw [show 449 + 1 = 70 + 380 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_6_0]
  rw [show 380 = 70 + 310 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_6_1]
  rw [show 310 = 70 + 240 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_6_2]
  rw [show 240 = 70 + 170 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_6_3]
  rw [show 170 = 70 + 100 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_6_4]
  rw [show 100 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_6_5]
  exact w15OpeningGeometryArithmetic7045_6_6

private def cML_w15OpeningGeometryArithmetic7045_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2484, 2553, 2622, 2691, 2760, 2829, 2898, 2967, 3036, 3105, 3173, 3240, 3306, 3371, 3435, 3498, 3560, 3621, 3681, 3740, 3798, 3855, 3911, 3966, 4020, 4073, 4125, 4176, 4226, 4275, 4323, 4370, 4416, 4461, 4505, 4548, 4590, 4631, 4671, 4710, 4748, 4785, 4821, 4856, 4890, 4923, 4955, 4986, 5016, 5045, 5073, 5100, 5126, 5151, 5175, 5198, 5220, 5241, 5261, 5280, 5298, 5315, 5331, 5346, 5360, 5373, 5385, 5396, 5406, 5415, 5423, 5430, 5436, 5441, 5445, 5448, 5450]
private def rIL_w15OpeningGeometryArithmetic7045_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489, 4557, 4626, 4695, 4765, 4835, 4906, 4977, 5049, 5121, 5194, 5267, 5341, 5415]
private theorem cMF_w15OpeningGeometryArithmetic7045_7 : cFastB 146 146 68 595 146 146 = 5451 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_7 : Nat.sqrt 5451 = 73 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_7 : buildCMid 146 146 68 595 (nmin (449 + 1) 146) 0 = cML_w15OpeningGeometryArithmetic7045_7 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_7 : buildRInf 9 5451 200 1 = rIL_w15OpeningGeometryArithmetic7045_7 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_0 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 715 0 0 = (741517, 8764958) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_1 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 689 741517 8764958 = (5317569, 74426118) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_2 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 663 5317569 74426118 = (16955549, 274571422) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_3 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 637 16955549 274571422 = (38463955, 708059436) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_4 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 611 38463955 708059436 = (72232391, 1490948436) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_5 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 585 72232391 1490948436 = (118963031, 2750990285) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_6 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 559 118963031 2750990285 = (166994378, 4602112251) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_7 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 533 166994378 4602112251 = (212539072, 7140641858) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_8 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 507 212539072 7140641858 = (255029951, 10410179354) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_9 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 481 255029951 10410179354 = (294070954, 14355536233) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_10 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 455 294070954 14355536233 = (329464433, 18839541563) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_11 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 429 329464433 18839541563 = (361173162, 23678985133) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_12 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 403 361173162 23678985133 = (389197015, 28682277583) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_13 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 377 389197015 28682277583 = (413535992, 33657805361) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_14 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 351 413535992 33657805361 = (434190093, 38413954915) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_15 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 325 434190093 38413954915 = (451159318, 42759112693) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_16 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 299 451159318 42759112693 = (464443668, 46501665439) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_17 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 273 464443668 46501665439 = (474076711, 49460788226) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_18 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 247 474076711 49460788226 = (480325993, 51539046697) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_19 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 221 480325993 51539046697 = (483718668, 52754847586) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_20 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 195 483718668 52754847586 = (485010504, 53252974926) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_21 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 169 485010504 53252974926 = (485185718, 53325496412) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_22 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 143 485185718 53325496412 = (485185718, 53325496412) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_23 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 117 485185718 53325496412 = (485185718, 53325496412) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_24 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 91 485185718 53325496412 = (485185718, 53325496412) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_25 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 65 485185718 53325496412 = (485185718, 53325496412) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_26 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 39 485185718 53325496412 = (485185718, 53325496412) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_27 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 26 13 485185718 53325496412 = (485185718, 53325496412) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_7_28 : pluckerChunk 449 146 146 68 595 9 73 cML_w15OpeningGeometryArithmetic7045_7 rIL_w15OpeningGeometryArithmetic7045_7 5451 13 0 485185718 53325496412 = (485185718, 53325496412) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_7 : pluckerUGFast 449 146 146 68 595 9 = (485185718, 53325496412) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_7 root_w15OpeningGeometryArithmetic7045_7 cm_w15OpeningGeometryArithmetic7045_7 rl_w15OpeningGeometryArithmetic7045_7
  rw [show 146 + 595 = 26 + 715 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_0]
  rw [show 715 = 26 + 689 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_1]
  rw [show 689 = 26 + 663 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_2]
  rw [show 663 = 26 + 637 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_3]
  rw [show 637 = 26 + 611 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_4]
  rw [show 611 = 26 + 585 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_5]
  rw [show 585 = 26 + 559 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_6]
  rw [show 559 = 26 + 533 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_7]
  rw [show 533 = 26 + 507 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_8]
  rw [show 507 = 26 + 481 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_9]
  rw [show 481 = 26 + 455 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_10]
  rw [show 455 = 26 + 429 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_11]
  rw [show 429 = 26 + 403 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_12]
  rw [show 403 = 26 + 377 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_13]
  rw [show 377 = 26 + 351 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_14]
  rw [show 351 = 26 + 325 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_15]
  rw [show 325 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_16]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_17]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_18]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_19]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_20]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_21]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_22]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_23]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_24]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_25]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_26]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_7_27]
  exact w15OpeningGeometryArithmetic7045_7_28

private def cML_w15OpeningGeometryArithmetic7045_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2484, 2553, 2622, 2691, 2760, 2829, 2898, 2967, 3036, 3105, 3173, 3240, 3306, 3371, 3435, 3498, 3560, 3621, 3681, 3740, 3798, 3855, 3911, 3966, 4020, 4073, 4125, 4176, 4226, 4275, 4323, 4370, 4416, 4461, 4505, 4548, 4590, 4631, 4671, 4710, 4748, 4785, 4821, 4856, 4890, 4923, 4955, 4986, 5016, 5045, 5073, 5100, 5126, 5151, 5175, 5198, 5220, 5241, 5261, 5280, 5298, 5315, 5331, 5346, 5360, 5373, 5385, 5396, 5406, 5415, 5423, 5430, 5436, 5441, 5445, 5448, 5450]
private def rIL_w15OpeningGeometryArithmetic7045_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971, 3027, 3084, 3141, 3199, 3257, 3316, 3375, 3435, 3495, 3556, 3617, 3679, 3741, 3804, 3867, 3931, 3995, 4060, 4125, 4191, 4257, 4324, 4391, 4459, 4527, 4596, 4665, 4735, 4805, 4876, 4947, 5019, 5091, 5164, 5237, 5311, 5385]
private theorem cMF_w15OpeningGeometryArithmetic7045_8 : cFastB 146 146 68 595 146 146 = 5451 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_8 : Nat.sqrt 5451 = 73 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_8 : buildCMid 146 146 68 595 (nmin (449 + 1) 146) 0 = cML_w15OpeningGeometryArithmetic7045_8 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_8 : buildRInf 10 5451 200 1 = rIL_w15OpeningGeometryArithmetic7045_8 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_0 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 715 0 0 = (739788, 9484320) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_1 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 689 739788 9484320 = (5304816, 79552779) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_2 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 663 5304816 79552779 = (16913689, 290809800) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_3 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 637 16913689 290809800 = (38366117, 744635372) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_4 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 611 38366117 744635372 = (72042916, 1559114138) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_5 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 585 72042916 1559114138 = (118637472, 2863419295) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_6 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 559 118637472 2863419295 = (166479518, 4770808191) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_7 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 533 166479518 4770808191 = (211776005, 7374635263) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_8 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 507 211776005 7374635263 = (253972311, 10709570106) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_9 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 481 253972311 10709570106 = (292694410, 14710696658) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_10 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 455 292694410 14710696658 = (327759932, 19235548583) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_11 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 429 327759932 19235548583 = (359140593, 24098800587) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_12 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 403 359140593 24098800587 = (386836378, 29108841935) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_13 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 377 386836378 29108841935 = (410847287, 34074059075) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_14 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 351 410847287 34074059075 = (431173320, 38802838455) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_15 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 325 431173320 38802838455 = (447814477, 43103566523) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_16 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 299 447814477 43103566523 = (460770763, 46784631222) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_17 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 273 460770763 46784631222 = (470081523, 49667142403) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_18 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 247 470081523 49667142403 = (476037421, 51662437385) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_19 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 221 476037421 51662437385 = (479191975, 52801010337) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_20 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 195 479191975 52801010337 = (480327317, 53241967486) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_21 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 169 480327317 53241967486 = (480453223, 53294434646) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_22 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 143 480453223 53294434646 = (480453223, 53294434646) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_23 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 117 480453223 53294434646 = (480453223, 53294434646) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_24 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 91 480453223 53294434646 = (480453223, 53294434646) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_25 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 65 480453223 53294434646 = (480453223, 53294434646) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_26 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 39 480453223 53294434646 = (480453223, 53294434646) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_27 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 26 13 480453223 53294434646 = (480453223, 53294434646) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_8_28 : pluckerChunk 449 146 146 68 595 10 73 cML_w15OpeningGeometryArithmetic7045_8 rIL_w15OpeningGeometryArithmetic7045_8 5451 13 0 480453223 53294434646 = (480453223, 53294434646) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_8 : pluckerUGFast 449 146 146 68 595 10 = (480453223, 53294434646) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_8 root_w15OpeningGeometryArithmetic7045_8 cm_w15OpeningGeometryArithmetic7045_8 rl_w15OpeningGeometryArithmetic7045_8
  rw [show 146 + 595 = 26 + 715 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_0]
  rw [show 715 = 26 + 689 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_1]
  rw [show 689 = 26 + 663 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_2]
  rw [show 663 = 26 + 637 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_3]
  rw [show 637 = 26 + 611 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_4]
  rw [show 611 = 26 + 585 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_5]
  rw [show 585 = 26 + 559 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_6]
  rw [show 559 = 26 + 533 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_7]
  rw [show 533 = 26 + 507 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_8]
  rw [show 507 = 26 + 481 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_9]
  rw [show 481 = 26 + 455 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_10]
  rw [show 455 = 26 + 429 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_11]
  rw [show 429 = 26 + 403 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_12]
  rw [show 403 = 26 + 377 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_13]
  rw [show 377 = 26 + 351 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_14]
  rw [show 351 = 26 + 325 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_15]
  rw [show 325 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_16]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_17]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_18]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_19]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_20]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_21]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_22]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_23]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_24]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_25]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_26]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_8_27]
  exact w15OpeningGeometryArithmetic7045_8_28

private theorem w15OpeningGeometryArithmetic7045_9_0 : triRankChunk 304 136 136 64 70 344 0 = 1284075 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_9_1 : triRankChunk 304 136 136 64 70 274 1284075 = 9786450 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_9_2 : triRankChunk 304 136 136 64 70 204 9786450 = 33333141 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_9_3 : triRankChunk 304 136 136 64 70 134 33333141 = 78366126 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_9_4 : triRankChunk 304 136 136 64 70 64 78366126 = 132236530 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_9_5 : triRankChunk 304 136 136 64 64 0 132236530 = 143985410 := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_9 : triRankFastB 304 413 136 136 64 = 143985410 := by
  apply triRankFastB_of_chunk
  rw [show 413 + 1 = 70 + 344 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_9_0]
  rw [show 344 = 70 + 274 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_9_1]
  rw [show 274 = 70 + 204 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_9_2]
  rw [show 204 = 70 + 134 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_9_3]
  rw [show 134 = 70 + 64 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_9_4]
  exact w15OpeningGeometryArithmetic7045_9_5

private def cML_w15OpeningGeometryArithmetic7045_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2210, 2275, 2340, 2405, 2470, 2535, 2600, 2665, 2729, 2792, 2854, 2915, 2975, 3034, 3092, 3149, 3205, 3260, 3314, 3367, 3419, 3470, 3520, 3569, 3617, 3664, 3710, 3755, 3799, 3842, 3884, 3925, 3965, 4004, 4042, 4079, 4115, 4150, 4184, 4217, 4249, 4280, 4310, 4339, 4367, 4394, 4420, 4445, 4469, 4492, 4514, 4535, 4555, 4574, 4592, 4609, 4625, 4640, 4654, 4667, 4679, 4690, 4700, 4709, 4717, 4724, 4730, 4735, 4739, 4742, 4744]
private def rIL_w15OpeningGeometryArithmetic7045_10 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286, 2334, 2383, 2432, 2482, 2532, 2583, 2634, 2686, 2738, 2791, 2844, 2898, 2952, 3007, 3062, 3118, 3174, 3231, 3288, 3346, 3404, 3463, 3522, 3582, 3642, 3703, 3764, 3826, 3888, 3951, 4014, 4078, 4142, 4207, 4272, 4338, 4404, 4471, 4538, 4606, 4674, 4743]
private theorem cMF_w15OpeningGeometryArithmetic7045_10 : cFastB 136 136 64 549 136 136 = 4745 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_10 : Nat.sqrt 4745 = 68 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_10 : buildCMid 136 136 64 549 (nmin (413 + 1) 136) 0 = cML_w15OpeningGeometryArithmetic7045_10 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_10 : buildRInf 3 4745 200 1 = rIL_w15OpeningGeometryArithmetic7045_10 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_0 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 659 0 0 = (689647, 4014296) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_1 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 633 689647 4014296 = (4934979, 39471594) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_2 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 607 4934979 39471594 = (15699749, 160113598) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_3 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 581 15699749 160113598 = (35528815, 441181116) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_4 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 555 35528815 441181116 = (66548141, 975343170) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_5 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 529 66548141 975343170 = (106135432, 1865136752) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_6 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 503 106135432 1865136752 = (144558008, 3206121164) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_7 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 477 144558008 3206121164 = (180862709, 5082153208) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_8 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 451 180862709 5082153208 = (214512521, 7532319195) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_9 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 425 214512521 7532319195 = (245131794, 10506530313) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_10 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 399 245131794 10506530313 = (272562967, 13876800876) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_11 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 373 272562967 13876800876 = (296786530, 17480256641) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_12 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 347 296786530 17480256641 = (317802473, 21150103042) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_13 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 321 317802473 21150103042 = (335610796, 24719543839) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_14 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 295 335610796 24719543839 = (350211499, 28021782792) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_15 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 269 350211499 28021782792 = (361604662, 30890045021) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_16 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 243 361604662 30890045021 = (369828176, 33168612837) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_17 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 217 369828176 33168612837 = (375107879, 34764455880) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_18 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 191 375107879 34764455880 = (377900747, 35680009831) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_19 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 165 377900747 35680009831 = (378892244, 36031760435) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_20 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 139 378892244 36031760435 = (378994951, 36071041510) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_21 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 113 378994951 36071041510 = (378994951, 36071041510) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_22 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 87 378994951 36071041510 = (378994951, 36071041510) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_23 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 61 378994951 36071041510 = (378994951, 36071041510) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_24 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 35 378994951 36071041510 = (378994951, 36071041510) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_25 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 26 9 378994951 36071041510 = (378994951, 36071041510) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_10_26 : pluckerChunk 413 136 136 64 549 3 68 cML_w15OpeningGeometryArithmetic7045_10 rIL_w15OpeningGeometryArithmetic7045_10 4745 9 0 378994951 36071041510 = (378994951, 36071041510) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_10 : pluckerUGFast 413 136 136 64 549 3 = (378994951, 36071041510) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_10 root_w15OpeningGeometryArithmetic7045_10 cm_w15OpeningGeometryArithmetic7045_10 rl_w15OpeningGeometryArithmetic7045_10
  rw [show 136 + 549 = 26 + 659 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_0]
  rw [show 659 = 26 + 633 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_1]
  rw [show 633 = 26 + 607 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_2]
  rw [show 607 = 26 + 581 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_3]
  rw [show 581 = 26 + 555 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_4]
  rw [show 555 = 26 + 529 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_5]
  rw [show 529 = 26 + 503 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_6]
  rw [show 503 = 26 + 477 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_7]
  rw [show 477 = 26 + 451 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_8]
  rw [show 451 = 26 + 425 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_9]
  rw [show 425 = 26 + 399 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_10]
  rw [show 399 = 26 + 373 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_11]
  rw [show 373 = 26 + 347 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_12]
  rw [show 347 = 26 + 321 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_13]
  rw [show 321 = 26 + 295 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_14]
  rw [show 295 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_15]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_16]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_17]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_18]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_19]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_20]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_21]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_22]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_23]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_24]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_10_25]
  exact w15OpeningGeometryArithmetic7045_10_26

private theorem w15OpeningGeometryArithmetic7045_11_0 : triRankChunk 59 25 25 11 70 11 0 = 200385 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_11_1 : triRankChunk 59 25 25 11 11 0 200385 = 215114 := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_11 : triRankFastB 59 80 25 25 11 = 215114 := by
  apply triRankFastB_of_chunk
  rw [show 80 + 1 = 70 + 11 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_11_0]
  exact w15OpeningGeometryArithmetic7045_11_1

end Koala7000.MiddleBanks

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w15OpeningGeometryArithmetic7045_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w15OpeningGeometryArithmetic7045_12 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178]
private theorem cMF_w15OpeningGeometryArithmetic7045_12 : cFastB 25 25 11 105 25 25 = 180 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_12 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_12 : buildCMid 25 25 11 105 (nmin (80 + 1) 25) 0 = cML_w15OpeningGeometryArithmetic7045_12 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_12 : buildRInf 3 180 200 1 = rIL_w15OpeningGeometryArithmetic7045_12 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_12_0 : pluckerChunk 80 25 25 11 105 3 13 cML_w15OpeningGeometryArithmetic7045_12 rIL_w15OpeningGeometryArithmetic7045_12 180 26 104 0 0 = (113684, 666917) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_12_1 : pluckerChunk 80 25 25 11 105 3 13 cML_w15OpeningGeometryArithmetic7045_12 rIL_w15OpeningGeometryArithmetic7045_12 180 26 78 113684 666917 = (350646, 4684548) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_12_2 : pluckerChunk 80 25 25 11 105 3 13 cML_w15OpeningGeometryArithmetic7045_12 rIL_w15OpeningGeometryArithmetic7045_12 180 26 52 350646 4684548 = (467984, 9519664) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_12_3 : pluckerChunk 80 25 25 11 105 3 13 cML_w15OpeningGeometryArithmetic7045_12 rIL_w15OpeningGeometryArithmetic7045_12 180 26 26 467984 9519664 = (483723, 10493389) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_12_4 : pluckerChunk 80 25 25 11 105 3 13 cML_w15OpeningGeometryArithmetic7045_12 rIL_w15OpeningGeometryArithmetic7045_12 180 26 0 483723 10493389 = (483723, 10493389) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_12 : pluckerUGFast 80 25 25 11 105 3 = (483723, 10493389) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_12 root_w15OpeningGeometryArithmetic7045_12 cm_w15OpeningGeometryArithmetic7045_12 rl_w15OpeningGeometryArithmetic7045_12
  rw [show 25 + 105 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_12_0]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_12_1]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_12_2]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_12_3]
  exact w15OpeningGeometryArithmetic7045_12_4

private theorem w15OpeningGeometryArithmetic7045_13_0 : triRankChunk 146 63 63 29 70 130 0 = 528574 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_13_1 : triRankChunk 146 63 63 29 70 60 528574 = 4388389 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_13_2 : triRankChunk 146 63 63 29 60 0 4388389 = 7497069 := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_13 : triRankFastB 146 199 63 63 29 = 7497069 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 70 + 130 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_13_0]
  rw [show 130 = 70 + 60 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_13_1]
  exact w15OpeningGeometryArithmetic7045_13_2

private def cML_w15OpeningGeometryArithmetic7045_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_w15OpeningGeometryArithmetic7045_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_w15OpeningGeometryArithmetic7045_14 : cFastB 63 63 29 262 63 63 = 1050 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_14 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_14 : buildCMid 63 63 29 262 (nmin (199 + 1) 63) 0 = cML_w15OpeningGeometryArithmetic7045_14 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_14 : buildRInf 48 1050 200 1 = rIL_w15OpeningGeometryArithmetic7045_14 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_14_0 : pluckerChunk 199 63 63 29 262 48 32 cML_w15OpeningGeometryArithmetic7045_14 rIL_w15OpeningGeometryArithmetic7045_14 1050 26 299 0 0 = (241836, 12293448) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_14_1 : pluckerChunk 199 63 63 29 262 48 32 cML_w15OpeningGeometryArithmetic7045_14 rIL_w15OpeningGeometryArithmetic7045_14 1050 26 273 241836 12293448 = (1631952, 86585451) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_14_2 : pluckerChunk 199 63 63 29 262 48 32 cML_w15OpeningGeometryArithmetic7045_14 rIL_w15OpeningGeometryArithmetic7045_14 1050 26 247 1631952 86585451 = (4408053, 253547832) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_14_3 : pluckerChunk 199 63 63 29 262 48 32 cML_w15OpeningGeometryArithmetic7045_14 rIL_w15OpeningGeometryArithmetic7045_14 1050 26 221 4408053 253547832 = (6726967, 447126165) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_14_4 : pluckerChunk 199 63 63 29 262 48 32 cML_w15OpeningGeometryArithmetic7045_14 rIL_w15OpeningGeometryArithmetic7045_14 1050 26 195 6726967 447126165 = (8336081, 623231926) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_14_5 : pluckerChunk 199 63 63 29 262 48 32 cML_w15OpeningGeometryArithmetic7045_14 rIL_w15OpeningGeometryArithmetic7045_14 1050 26 169 8336081 623231926 = (9235434, 744958323) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_14_6 : pluckerChunk 199 63 63 29 262 48 32 cML_w15OpeningGeometryArithmetic7045_14 rIL_w15OpeningGeometryArithmetic7045_14 1050 26 143 9235434 744958323 = (9482629, 784701192) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_14_7 : pluckerChunk 199 63 63 29 262 48 32 cML_w15OpeningGeometryArithmetic7045_14 rIL_w15OpeningGeometryArithmetic7045_14 1050 26 117 9482629 784701192 = (9484978, 785142480) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_14_8 : pluckerChunk 199 63 63 29 262 48 32 cML_w15OpeningGeometryArithmetic7045_14 rIL_w15OpeningGeometryArithmetic7045_14 1050 26 91 9484978 785142480 = (9484978, 785142480) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_14_9 : pluckerChunk 199 63 63 29 262 48 32 cML_w15OpeningGeometryArithmetic7045_14 rIL_w15OpeningGeometryArithmetic7045_14 1050 26 65 9484978 785142480 = (9484978, 785142480) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_14_10 : pluckerChunk 199 63 63 29 262 48 32 cML_w15OpeningGeometryArithmetic7045_14 rIL_w15OpeningGeometryArithmetic7045_14 1050 26 39 9484978 785142480 = (9484978, 785142480) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_14_11 : pluckerChunk 199 63 63 29 262 48 32 cML_w15OpeningGeometryArithmetic7045_14 rIL_w15OpeningGeometryArithmetic7045_14 1050 26 13 9484978 785142480 = (9484978, 785142480) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_14_12 : pluckerChunk 199 63 63 29 262 48 32 cML_w15OpeningGeometryArithmetic7045_14 rIL_w15OpeningGeometryArithmetic7045_14 1050 13 0 9484978 785142480 = (9484978, 785142480) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_14 : pluckerUGFast 199 63 63 29 262 48 = (9484978, 785142480) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_14 root_w15OpeningGeometryArithmetic7045_14 cm_w15OpeningGeometryArithmetic7045_14 rl_w15OpeningGeometryArithmetic7045_14
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_14_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_14_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_14_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_14_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_14_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_14_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_14_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_14_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_14_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_14_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_14_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_14_11]
  exact w15OpeningGeometryArithmetic7045_14_12

private def cML_w15OpeningGeometryArithmetic7045_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_w15OpeningGeometryArithmetic7045_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048]
private theorem cMF_w15OpeningGeometryArithmetic7045_15 : cFastB 63 63 29 262 63 63 = 1050 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_15 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_15 : buildCMid 63 63 29 262 (nmin (199 + 1) 63) 0 = cML_w15OpeningGeometryArithmetic7045_15 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_15 : buildRInf 8 1050 200 1 = rIL_w15OpeningGeometryArithmetic7045_15 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_15_0 : pluckerChunk 199 63 63 29 262 8 32 cML_w15OpeningGeometryArithmetic7045_15 rIL_w15OpeningGeometryArithmetic7045_15 1050 26 299 0 0 = (310996, 3367888) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_15_1 : pluckerChunk 199 63 63 29 262 8 32 cML_w15OpeningGeometryArithmetic7045_15 rIL_w15OpeningGeometryArithmetic7045_15 1050 26 273 310996 3367888 = (2142072, 27923451) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_15_2 : pluckerChunk 199 63 63 29 262 8 32 cML_w15OpeningGeometryArithmetic7045_15 rIL_w15OpeningGeometryArithmetic7045_15 1050 26 247 2142072 27923451 = (5971626, 99133183) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_15_3 : pluckerChunk 199 63 63 29 262 8 32 cML_w15OpeningGeometryArithmetic7045_15 rIL_w15OpeningGeometryArithmetic7045_15 1050 26 221 5971626 99133183 = (9547348, 232284775) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_15_4 : pluckerChunk 199 63 63 29 262 8 32 cML_w15OpeningGeometryArithmetic7045_15 rIL_w15OpeningGeometryArithmetic7045_15 1050 26 195 9547348 232284775 = (12429915, 412183347) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_15_5 : pluckerChunk 199 63 63 29 262 8 32 cML_w15OpeningGeometryArithmetic7045_15 rIL_w15OpeningGeometryArithmetic7045_15 1050 26 169 12429915 412183347 = (14602683, 603919268) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_15_6 : pluckerChunk 199 63 63 29 262 8 32 cML_w15OpeningGeometryArithmetic7045_15 rIL_w15OpeningGeometryArithmetic7045_15 1050 26 143 14602683 603919268 = (16065651, 770583025) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_15_7 : pluckerChunk 199 63 63 29 262 8 32 cML_w15OpeningGeometryArithmetic7045_15 rIL_w15OpeningGeometryArithmetic7045_15 1050 26 117 16065651 770583025 = (16823829, 876021054) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_15_8 : pluckerChunk 199 63 63 29 262 8 32 cML_w15OpeningGeometryArithmetic7045_15 rIL_w15OpeningGeometryArithmetic7045_15 1050 26 91 16823829 876021054 = (17016957, 907547013) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_15_9 : pluckerChunk 199 63 63 29 262 8 32 cML_w15OpeningGeometryArithmetic7045_15 rIL_w15OpeningGeometryArithmetic7045_15 1050 26 65 17016957 907547013 = (17019805, 908081186) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_15_10 : pluckerChunk 199 63 63 29 262 8 32 cML_w15OpeningGeometryArithmetic7045_15 rIL_w15OpeningGeometryArithmetic7045_15 1050 26 39 17019805 908081186 = (17019805, 908081186) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_15_11 : pluckerChunk 199 63 63 29 262 8 32 cML_w15OpeningGeometryArithmetic7045_15 rIL_w15OpeningGeometryArithmetic7045_15 1050 26 13 17019805 908081186 = (17019805, 908081186) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_15_12 : pluckerChunk 199 63 63 29 262 8 32 cML_w15OpeningGeometryArithmetic7045_15 rIL_w15OpeningGeometryArithmetic7045_15 1050 13 0 17019805 908081186 = (17019805, 908081186) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_15 : pluckerUGFast 199 63 63 29 262 8 = (17019805, 908081186) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_15 root_w15OpeningGeometryArithmetic7045_15 cm_w15OpeningGeometryArithmetic7045_15 rl_w15OpeningGeometryArithmetic7045_15
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_15_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_15_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_15_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_15_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_15_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_15_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_15_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_15_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_15_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_15_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_15_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_15_11]
  exact w15OpeningGeometryArithmetic7045_15_12

private theorem w15OpeningGeometryArithmetic7045_16_0 : triRankChunk 136 59 59 28 70 116 0 = 516801 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_16_1 : triRankChunk 136 59 59 28 70 46 516801 = 4119538 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_16_2 : triRankChunk 136 59 59 28 46 0 4119538 = 5743219 := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_16 : triRankFastB 136 185 59 59 28 = 5743219 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 70 + 116 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_16_0]
  rw [show 116 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_16_1]
  exact w15OpeningGeometryArithmetic7045_16_2

private def cML_w15OpeningGeometryArithmetic7045_17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_w15OpeningGeometryArithmetic7045_17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_w15OpeningGeometryArithmetic7045_17 : cFastB 59 59 28 244 59 59 = 928 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_17 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_17 : buildCMid 59 59 28 244 (nmin (185 + 1) 59) 0 = cML_w15OpeningGeometryArithmetic7045_17 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_17 : buildRInf 36 928 200 1 = rIL_w15OpeningGeometryArithmetic7045_17 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_17_0 : pluckerChunk 185 59 59 28 244 36 30 cML_w15OpeningGeometryArithmetic7045_17 rIL_w15OpeningGeometryArithmetic7045_17 928 26 277 0 0 = (238378, 9257198) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_17_1 : pluckerChunk 185 59 59 28 244 36 30 cML_w15OpeningGeometryArithmetic7045_17 rIL_w15OpeningGeometryArithmetic7045_17 928 26 251 238378 9257198 = (1606446, 65957055) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_17_2 : pluckerChunk 185 59 59 28 244 36 30 cML_w15OpeningGeometryArithmetic7045_17 rIL_w15OpeningGeometryArithmetic7045_17 928 26 225 1606446 65957055 = (4097453, 190853716) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_17_3 : pluckerChunk 185 59 59 28 244 36 30 cML_w15OpeningGeometryArithmetic7045_17 rIL_w15OpeningGeometryArithmetic7045_17 928 26 199 4097453 190853716 = (6062559, 338026638) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_17_4 : pluckerChunk 185 59 59 28 244 36 30 cML_w15OpeningGeometryArithmetic7045_17 rIL_w15OpeningGeometryArithmetic7045_17 928 26 173 6062559 338026638 = (7400337, 472897712) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_17_5 : pluckerChunk 185 59 59 28 244 36 30 cML_w15OpeningGeometryArithmetic7045_17 rIL_w15OpeningGeometryArithmetic7045_17 928 26 147 7400337 472897712 = (8110937, 562862514) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_17_6 : pluckerChunk 185 59 59 28 244 36 30 cML_w15OpeningGeometryArithmetic7045_17 rIL_w15OpeningGeometryArithmetic7045_17 928 26 121 8110937 562862514 = (8268029, 586643943) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_17_7 : pluckerChunk 185 59 59 28 244 36 30 cML_w15OpeningGeometryArithmetic7045_17 rIL_w15OpeningGeometryArithmetic7045_17 928 26 95 8268029 586643943 = (8268108, 586658242) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_17_8 : pluckerChunk 185 59 59 28 244 36 30 cML_w15OpeningGeometryArithmetic7045_17 rIL_w15OpeningGeometryArithmetic7045_17 928 26 69 8268108 586658242 = (8268108, 586658242) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_17_9 : pluckerChunk 185 59 59 28 244 36 30 cML_w15OpeningGeometryArithmetic7045_17 rIL_w15OpeningGeometryArithmetic7045_17 928 26 43 8268108 586658242 = (8268108, 586658242) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_17_10 : pluckerChunk 185 59 59 28 244 36 30 cML_w15OpeningGeometryArithmetic7045_17 rIL_w15OpeningGeometryArithmetic7045_17 928 26 17 8268108 586658242 = (8268108, 586658242) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_17_11 : pluckerChunk 185 59 59 28 244 36 30 cML_w15OpeningGeometryArithmetic7045_17 rIL_w15OpeningGeometryArithmetic7045_17 928 17 0 8268108 586658242 = (8268108, 586658242) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_17 : pluckerUGFast 185 59 59 28 244 36 = (8268108, 586658242) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_17 root_w15OpeningGeometryArithmetic7045_17 cm_w15OpeningGeometryArithmetic7045_17 rl_w15OpeningGeometryArithmetic7045_17
  rw [show 59 + 244 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_17_0]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_17_1]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_17_2]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_17_3]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_17_4]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_17_5]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_17_6]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_17_7]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_17_8]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_17_9]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_17_10]
  exact w15OpeningGeometryArithmetic7045_17_11

end Koala7000.MiddleBanks

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w15OpeningGeometryArithmetic7045_18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_w15OpeningGeometryArithmetic7045_18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924]
private theorem cMF_w15OpeningGeometryArithmetic7045_18 : cFastB 59 59 28 244 59 59 = 928 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_18 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_18 : buildCMid 59 59 28 244 (nmin (185 + 1) 59) 0 = cML_w15OpeningGeometryArithmetic7045_18 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_18 : buildRInf 11 928 200 1 = rIL_w15OpeningGeometryArithmetic7045_18 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_18_0 : pluckerChunk 185 59 59 28 244 11 30 cML_w15OpeningGeometryArithmetic7045_18 rIL_w15OpeningGeometryArithmetic7045_18 928 26 277 0 0 = (281603, 3894848) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_18_1 : pluckerChunk 185 59 59 28 244 11 30 cML_w15OpeningGeometryArithmetic7045_18 rIL_w15OpeningGeometryArithmetic7045_18 928 26 251 281603 3894848 = (1925271, 30887430) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_18_2 : pluckerChunk 185 59 59 28 244 11 30 cML_w15OpeningGeometryArithmetic7045_18 rIL_w15OpeningGeometryArithmetic7045_18 928 26 225 1925271 30887430 = (5035823, 104363142) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_18_3 : pluckerChunk 185 59 59 28 244 11 30 cML_w15OpeningGeometryArithmetic7045_18 rIL_w15OpeningGeometryArithmetic7045_18 928 26 199 5035823 104363142 = (7693583, 226615573) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_18_4 : pluckerChunk 185 59 59 28 244 11 30 cML_w15OpeningGeometryArithmetic7045_18 rIL_w15OpeningGeometryArithmetic7045_18 928 26 173 7693583 226615573 = (9725301, 372525415) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_18_5 : pluckerChunk 185 59 59 28 244 11 30 cML_w15OpeningGeometryArithmetic7045_18 rIL_w15OpeningGeometryArithmetic7045_18 928 26 147 9725301 372525415 = (11129691, 509597233) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_18_6 : pluckerChunk 185 59 59 28 244 11 30 cML_w15OpeningGeometryArithmetic7045_18 rIL_w15OpeningGeometryArithmetic7045_18 928 26 121 11129691 509597233 = (11907009, 605243756) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_18_7 : pluckerChunk 185 59 59 28 244 11 30 cML_w15OpeningGeometryArithmetic7045_18 rIL_w15OpeningGeometryArithmetic7045_18 928 26 95 11907009 605243756 = (12129382, 638044619) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_18_8 : pluckerChunk 185 59 59 28 244 11 30 cML_w15OpeningGeometryArithmetic7045_18 rIL_w15OpeningGeometryArithmetic7045_18 928 26 69 12129382 638044619 = (12134917, 638992658) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_18_9 : pluckerChunk 185 59 59 28 244 11 30 cML_w15OpeningGeometryArithmetic7045_18 rIL_w15OpeningGeometryArithmetic7045_18 928 26 43 12134917 638992658 = (12134917, 638992658) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_18_10 : pluckerChunk 185 59 59 28 244 11 30 cML_w15OpeningGeometryArithmetic7045_18 rIL_w15OpeningGeometryArithmetic7045_18 928 26 17 12134917 638992658 = (12134917, 638992658) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_18_11 : pluckerChunk 185 59 59 28 244 11 30 cML_w15OpeningGeometryArithmetic7045_18 rIL_w15OpeningGeometryArithmetic7045_18 928 17 0 12134917 638992658 = (12134917, 638992658) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_18 : pluckerUGFast 185 59 59 28 244 11 = (12134917, 638992658) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_18 root_w15OpeningGeometryArithmetic7045_18 cm_w15OpeningGeometryArithmetic7045_18 rl_w15OpeningGeometryArithmetic7045_18
  rw [show 59 + 244 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_18_0]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_18_1]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_18_2]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_18_3]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_18_4]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_18_5]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_18_6]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_18_7]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_18_8]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_18_9]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_18_10]
  exact w15OpeningGeometryArithmetic7045_18_11

private theorem w15OpeningGeometryArithmetic7045_19_0 : triRankChunk 134 57 57 26 70 114 0 = 463879 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_19_1 : triRankChunk 134 57 57 26 70 44 463879 = 3811140 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_19_2 : triRankChunk 134 57 57 26 44 0 3811140 = 5229525 := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_19 : triRankFastB 134 183 57 57 26 = 5229525 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 70 + 114 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_19_0]
  rw [show 114 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_19_1]
  exact w15OpeningGeometryArithmetic7045_19_2

private def cML_w15OpeningGeometryArithmetic7045_20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_w15OpeningGeometryArithmetic7045_20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587, 628, 669, 711, 753, 796, 839]
private theorem cMF_w15OpeningGeometryArithmetic7045_20 : cFastB 57 57 26 240 57 57 = 864 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_20 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_20 : buildCMid 57 57 26 240 (nmin (183 + 1) 57) 0 = cML_w15OpeningGeometryArithmetic7045_20 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_20 : buildRInf 26 864 200 1 = rIL_w15OpeningGeometryArithmetic7045_20 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_20_0 : pluckerChunk 183 57 57 26 240 26 29 cML_w15OpeningGeometryArithmetic7045_20 rIL_w15OpeningGeometryArithmetic7045_20 864 26 271 0 0 = (252210, 7271970) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_20_1 : pluckerChunk 183 57 57 26 240 26 29 cML_w15OpeningGeometryArithmetic7045_20 rIL_w15OpeningGeometryArithmetic7045_20 864 26 245 252210 7271970 = (1708470, 53052243) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_20_2 : pluckerChunk 183 57 57 26 240 26 29 cML_w15OpeningGeometryArithmetic7045_20 rIL_w15OpeningGeometryArithmetic7045_20 864 26 219 1708470 53052243 = (4231020, 157277107) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_20_3 : pluckerChunk 183 57 57 26 240 26 29 cML_w15OpeningGeometryArithmetic7045_20 rIL_w15OpeningGeometryArithmetic7045_20 864 26 193 4231020 157277107 = (6223868, 290006405) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_20_4 : pluckerChunk 183 57 57 26 240 26 29 cML_w15OpeningGeometryArithmetic7045_20 rIL_w15OpeningGeometryArithmetic7045_20 864 26 167 6223868 290006405 = (7632652, 420356183) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_20_5 : pluckerChunk 183 57 57 26 240 26 29 cML_w15OpeningGeometryArithmetic7045_20 rIL_w15OpeningGeometryArithmetic7045_20 864 26 141 7632652 420356183 = (8457372, 517955057) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_20_6 : pluckerChunk 183 57 57 26 240 26 29 cML_w15OpeningGeometryArithmetic7045_20 rIL_w15OpeningGeometryArithmetic7045_20 864 26 115 8457372 517955057 = (8722442, 555996514) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_20_7 : pluckerChunk 183 57 57 26 240 26 29 cML_w15OpeningGeometryArithmetic7045_20 rIL_w15OpeningGeometryArithmetic7045_20 864 26 89 8722442 555996514 = (8728647, 557043068) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_20_8 : pluckerChunk 183 57 57 26 240 26 29 cML_w15OpeningGeometryArithmetic7045_20 rIL_w15OpeningGeometryArithmetic7045_20 864 26 63 8728647 557043068 = (8728647, 557043068) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_20_9 : pluckerChunk 183 57 57 26 240 26 29 cML_w15OpeningGeometryArithmetic7045_20 rIL_w15OpeningGeometryArithmetic7045_20 864 26 37 8728647 557043068 = (8728647, 557043068) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_20_10 : pluckerChunk 183 57 57 26 240 26 29 cML_w15OpeningGeometryArithmetic7045_20 rIL_w15OpeningGeometryArithmetic7045_20 864 26 11 8728647 557043068 = (8728647, 557043068) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_20_11 : pluckerChunk 183 57 57 26 240 26 29 cML_w15OpeningGeometryArithmetic7045_20 rIL_w15OpeningGeometryArithmetic7045_20 864 11 0 8728647 557043068 = (8728647, 557043068) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_20 : pluckerUGFast 183 57 57 26 240 26 = (8728647, 557043068) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_20 root_w15OpeningGeometryArithmetic7045_20 cm_w15OpeningGeometryArithmetic7045_20 rl_w15OpeningGeometryArithmetic7045_20
  rw [show 57 + 240 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_20_0]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_20_1]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_20_2]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_20_3]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_20_4]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_20_5]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_20_6]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_20_7]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_20_8]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_20_9]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_20_10]
  exact w15OpeningGeometryArithmetic7045_20_11

private def cML_w15OpeningGeometryArithmetic7045_21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_w15OpeningGeometryArithmetic7045_21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856]
private theorem cMF_w15OpeningGeometryArithmetic7045_21 : cFastB 57 57 26 240 57 57 = 864 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_21 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_21 : buildCMid 57 57 26 240 (nmin (183 + 1) 57) 0 = cML_w15OpeningGeometryArithmetic7045_21 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_21 : buildRInf 18 864 200 1 = rIL_w15OpeningGeometryArithmetic7045_21 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_21_0 : pluckerChunk 183 57 57 26 240 18 29 cML_w15OpeningGeometryArithmetic7045_21 rIL_w15OpeningGeometryArithmetic7045_21 864 26 271 0 0 = (266042, 5542186) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_21_1 : pluckerChunk 183 57 57 26 240 18 29 cML_w15OpeningGeometryArithmetic7045_21 rIL_w15OpeningGeometryArithmetic7045_21 864 26 245 266042 5542186 = (1810494, 41727939) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_21_2 : pluckerChunk 183 57 57 26 240 18 29 cML_w15OpeningGeometryArithmetic7045_21 rIL_w15OpeningGeometryArithmetic7045_21 864 26 219 1810494 41727939 = (4520943, 130651048) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_21_3 : pluckerChunk 183 57 57 26 240 18 29 cML_w15OpeningGeometryArithmetic7045_21 rIL_w15OpeningGeometryArithmetic7045_21 864 26 193 4520943 130651048 = (6712483, 257113280) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_21_4 : pluckerChunk 183 57 57 26 240 18 29 cML_w15OpeningGeometryArithmetic7045_21 rIL_w15OpeningGeometryArithmetic7045_21 864 26 167 6712483 257113280 = (8319959, 391527976) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_21_5 : pluckerChunk 183 57 57 26 240 18 29 cML_w15OpeningGeometryArithmetic7045_21 rIL_w15OpeningGeometryArithmetic7045_21 864 26 141 8319959 391527976 = (9343371, 503523808) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_21_6 : pluckerChunk 183 57 57 26 240 18 29 cML_w15OpeningGeometryArithmetic7045_21 rIL_w15OpeningGeometryArithmetic7045_21 864 26 115 9343371 503523808 = (9787939, 563452477) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_21_7 : pluckerChunk 183 57 57 26 240 18 29 cML_w15OpeningGeometryArithmetic7045_21 rIL_w15OpeningGeometryArithmetic7045_21 864 26 89 9787939 563452477 = (9835529, 570997830) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_21_8 : pluckerChunk 183 57 57 26 240 18 29 cML_w15OpeningGeometryArithmetic7045_21 rIL_w15OpeningGeometryArithmetic7045_21 864 26 63 9835529 570997830 = (9835529, 570997830) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_21_9 : pluckerChunk 183 57 57 26 240 18 29 cML_w15OpeningGeometryArithmetic7045_21 rIL_w15OpeningGeometryArithmetic7045_21 864 26 37 9835529 570997830 = (9835529, 570997830) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_21_10 : pluckerChunk 183 57 57 26 240 18 29 cML_w15OpeningGeometryArithmetic7045_21 rIL_w15OpeningGeometryArithmetic7045_21 864 26 11 9835529 570997830 = (9835529, 570997830) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_21_11 : pluckerChunk 183 57 57 26 240 18 29 cML_w15OpeningGeometryArithmetic7045_21 rIL_w15OpeningGeometryArithmetic7045_21 864 11 0 9835529 570997830 = (9835529, 570997830) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_21 : pluckerUGFast 183 57 57 26 240 18 = (9835529, 570997830) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_21 root_w15OpeningGeometryArithmetic7045_21 cm_w15OpeningGeometryArithmetic7045_21 rl_w15OpeningGeometryArithmetic7045_21
  rw [show 57 + 240 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_21_0]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_21_1]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_21_2]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_21_3]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_21_4]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_21_5]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_21_6]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_21_7]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_21_8]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_21_9]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_21_10]
  exact w15OpeningGeometryArithmetic7045_21_11

private theorem w15OpeningGeometryArithmetic7045_22_0 : triRankChunk 124 52 52 21 70 100 0 = 414619 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_22_1 : triRankChunk 124 52 52 21 70 30 414619 = 3177559 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_22_2 : triRankChunk 124 52 52 21 30 0 3177559 = 3673109 := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_22 : triRankFastB 124 169 52 52 21 = 3673109 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 70 + 100 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_22_0]
  rw [show 100 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_22_1]
  exact w15OpeningGeometryArithmetic7045_22_2

private def cML_w15OpeningGeometryArithmetic7045_23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_w15OpeningGeometryArithmetic7045_23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681]
private theorem cMF_w15OpeningGeometryArithmetic7045_23 : cFastB 52 52 21 221 52 52 = 704 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_23 : Nat.sqrt 704 = 26 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_23 : buildCMid 52 52 21 221 (nmin (169 + 1) 52) 0 = cML_w15OpeningGeometryArithmetic7045_23 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_23 : buildRInf 16 704 200 1 = rIL_w15OpeningGeometryArithmetic7045_23 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_23_0 : pluckerChunk 169 52 52 21 221 16 26 cML_w15OpeningGeometryArithmetic7045_23 rIL_w15OpeningGeometryArithmetic7045_23 704 26 247 0 0 = (245294, 4619754) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_23_1 : pluckerChunk 169 52 52 21 221 16 26 cML_w15OpeningGeometryArithmetic7045_23 rIL_w15OpeningGeometryArithmetic7045_23 704 26 221 245294 4619754 = (1647948, 34801035) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_23_2 : pluckerChunk 169 52 52 21 221 16 26 cML_w15OpeningGeometryArithmetic7045_23 rIL_w15OpeningGeometryArithmetic7045_23 704 26 195 1647948 34801035 = (3645874, 104016482) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_23_3 : pluckerChunk 169 52 52 21 221 16 26 cML_w15OpeningGeometryArithmetic7045_23 rIL_w15OpeningGeometryArithmetic7045_23 704 26 169 3645874 104016482 = (5170696, 196084302) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_23_4 : pluckerChunk 169 52 52 21 221 16 26 cML_w15OpeningGeometryArithmetic7045_23 rIL_w15OpeningGeometryArithmetic7045_23 704 26 143 5170696 196084302 = (6219614, 286539186) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_23_5 : pluckerChunk 169 52 52 21 221 16 26 cML_w15OpeningGeometryArithmetic7045_23 rIL_w15OpeningGeometryArithmetic7045_23 704 26 117 6219614 286539186 = (6792633, 350634294) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_23_6 : pluckerChunk 169 52 52 21 221 16 26 cML_w15OpeningGeometryArithmetic7045_23 rIL_w15OpeningGeometryArithmetic7045_23 704 26 91 6792633 350634294 = (6932942, 369741611) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_23_7 : pluckerChunk 169 52 52 21 221 16 26 cML_w15OpeningGeometryArithmetic7045_23 rIL_w15OpeningGeometryArithmetic7045_23 704 26 65 6932942 369741611 = (6933498, 369831612) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_23_8 : pluckerChunk 169 52 52 21 221 16 26 cML_w15OpeningGeometryArithmetic7045_23 rIL_w15OpeningGeometryArithmetic7045_23 704 26 39 6933498 369831612 = (6933498, 369831612) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_23_9 : pluckerChunk 169 52 52 21 221 16 26 cML_w15OpeningGeometryArithmetic7045_23 rIL_w15OpeningGeometryArithmetic7045_23 704 26 13 6933498 369831612 = (6933498, 369831612) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_23_10 : pluckerChunk 169 52 52 21 221 16 26 cML_w15OpeningGeometryArithmetic7045_23 rIL_w15OpeningGeometryArithmetic7045_23 704 13 0 6933498 369831612 = (6933498, 369831612) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_23 : pluckerUGFast 169 52 52 21 221 16 = (6933498, 369831612) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_23 root_w15OpeningGeometryArithmetic7045_23 cm_w15OpeningGeometryArithmetic7045_23 rl_w15OpeningGeometryArithmetic7045_23
  rw [show 52 + 221 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_23_0]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_23_1]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_23_2]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_23_3]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_23_4]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_23_5]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_23_6]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_23_7]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_23_8]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_23_9]
  exact w15OpeningGeometryArithmetic7045_23_10

end Koala7000.MiddleBanks

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w15OpeningGeometryArithmetic7045_24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_w15OpeningGeometryArithmetic7045_24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676]
private theorem cMF_w15OpeningGeometryArithmetic7045_24 : cFastB 52 52 21 221 52 52 = 704 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_24 : Nat.sqrt 704 = 26 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_24 : buildCMid 52 52 21 221 (nmin (169 + 1) 52) 0 = cML_w15OpeningGeometryArithmetic7045_24 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_24 : buildRInf 21 704 200 1 = rIL_w15OpeningGeometryArithmetic7045_24 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_24_0 : pluckerChunk 169 52 52 21 221 21 26 cML_w15OpeningGeometryArithmetic7045_24 rIL_w15OpeningGeometryArithmetic7045_24 704 26 247 0 0 = (236649, 5640354) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_24_1 : pluckerChunk 169 52 52 21 221 21 26 cML_w15OpeningGeometryArithmetic7045_24 rIL_w15OpeningGeometryArithmetic7045_24 704 26 221 236649 5640354 = (1584533, 41389920) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_24_2 : pluckerChunk 169 52 52 21 221 21 26 cML_w15OpeningGeometryArithmetic7045_24 rIL_w15OpeningGeometryArithmetic7045_24 704 26 195 1584533 41389920 = (3481191, 117590976) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_24_3 : pluckerChunk 169 52 52 21 221 21 26 cML_w15OpeningGeometryArithmetic7045_24 rIL_w15OpeningGeometryArithmetic7045_24 704 26 169 3481191 117590976 = (4902169, 211505576) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_24_4 : pluckerChunk 169 52 52 21 221 21 26 cML_w15OpeningGeometryArithmetic7045_24 rIL_w15OpeningGeometryArithmetic7045_24 704 26 143 4902169 211505576 = (5847243, 298407352) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_24_5 : pluckerChunk 169 52 52 21 221 21 26 cML_w15OpeningGeometryArithmetic7045_24 rIL_w15OpeningGeometryArithmetic7045_24 704 26 117 5847243 298407352 = (6316669, 353577667) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_24_6 : pluckerChunk 169 52 52 21 221 21 26 cML_w15OpeningGeometryArithmetic7045_24 rIL_w15OpeningGeometryArithmetic7045_24 704 26 91 6316669 353577667 = (6392134, 364241618) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_24_7 : pluckerChunk 169 52 52 21 221 21 26 cML_w15OpeningGeometryArithmetic7045_24 rIL_w15OpeningGeometryArithmetic7045_24 704 26 65 6392134 364241618 = (6392134, 364241618) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_24_8 : pluckerChunk 169 52 52 21 221 21 26 cML_w15OpeningGeometryArithmetic7045_24 rIL_w15OpeningGeometryArithmetic7045_24 704 26 39 6392134 364241618 = (6392134, 364241618) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_24_9 : pluckerChunk 169 52 52 21 221 21 26 cML_w15OpeningGeometryArithmetic7045_24 rIL_w15OpeningGeometryArithmetic7045_24 704 26 13 6392134 364241618 = (6392134, 364241618) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_24_10 : pluckerChunk 169 52 52 21 221 21 26 cML_w15OpeningGeometryArithmetic7045_24 rIL_w15OpeningGeometryArithmetic7045_24 704 13 0 6392134 364241618 = (6392134, 364241618) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_24 : pluckerUGFast 169 52 52 21 221 21 = (6392134, 364241618) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_24 root_w15OpeningGeometryArithmetic7045_24 cm_w15OpeningGeometryArithmetic7045_24 rl_w15OpeningGeometryArithmetic7045_24
  rw [show 52 + 221 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_24_0]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_24_1]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_24_2]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_24_3]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_24_4]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_24_5]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_24_6]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_24_7]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_24_8]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_24_9]
  exact w15OpeningGeometryArithmetic7045_24_10

private theorem w15OpeningGeometryArithmetic7045_25_0 : triRankChunk 85 35 35 15 70 47 0 = 296726 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_25_1 : triRankChunk 85 35 35 15 47 0 296726 = 834270 := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_25 : triRankFastB 85 116 35 35 15 = 834270 := by
  apply triRankFastB_of_chunk
  rw [show 116 + 1 = 70 + 47 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_25_0]
  exact w15OpeningGeometryArithmetic7045_25_1

private def cML_w15OpeningGeometryArithmetic7045_26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_w15OpeningGeometryArithmetic7045_26 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317]
private theorem cMF_w15OpeningGeometryArithmetic7045_26 : cFastB 35 35 15 151 35 35 = 336 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_26 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_26 : buildCMid 35 35 15 151 (nmin (116 + 1) 35) 0 = cML_w15OpeningGeometryArithmetic7045_26 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_26 : buildRInf 6 336 200 1 = rIL_w15OpeningGeometryArithmetic7045_26 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_26_0 : pluckerChunk 116 35 35 15 151 6 18 cML_w15OpeningGeometryArithmetic7045_26 rIL_w15OpeningGeometryArithmetic7045_26 336 26 160 0 0 = (170947, 1511537) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_26_1 : pluckerChunk 116 35 35 15 151 6 18 cML_w15OpeningGeometryArithmetic7045_26 rIL_w15OpeningGeometryArithmetic7045_26 336 26 134 170947 1511537 = (852622, 11743346) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_26_2 : pluckerChunk 116 35 35 15 151 6 18 cML_w15OpeningGeometryArithmetic7045_26 rIL_w15OpeningGeometryArithmetic7045_26 336 26 108 852622 11743346 = (1390817, 31695409) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_26_3 : pluckerChunk 116 35 35 15 151 6 18 cML_w15OpeningGeometryArithmetic7045_26 rIL_w15OpeningGeometryArithmetic7045_26 336 26 82 1390817 31695409 = (1701881, 51128017) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_26_4 : pluckerChunk 116 35 35 15 151 6 18 cML_w15OpeningGeometryArithmetic7045_26 rIL_w15OpeningGeometryArithmetic7045_26 336 26 56 1701881 51128017 = (1794444, 59077283) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_26_5 : pluckerChunk 116 35 35 15 151 6 18 cML_w15OpeningGeometryArithmetic7045_26 rIL_w15OpeningGeometryArithmetic7045_26 336 26 30 1794444 59077283 = (1795497, 59190610) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_26_6 : pluckerChunk 116 35 35 15 151 6 18 cML_w15OpeningGeometryArithmetic7045_26 rIL_w15OpeningGeometryArithmetic7045_26 336 26 4 1795497 59190610 = (1795497, 59190610) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_26_7 : pluckerChunk 116 35 35 15 151 6 18 cML_w15OpeningGeometryArithmetic7045_26 rIL_w15OpeningGeometryArithmetic7045_26 336 4 0 1795497 59190610 = (1795497, 59190610) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_26 : pluckerUGFast 116 35 35 15 151 6 = (1795497, 59190610) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_26 root_w15OpeningGeometryArithmetic7045_26 cm_w15OpeningGeometryArithmetic7045_26 rl_w15OpeningGeometryArithmetic7045_26
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_26_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_26_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_26_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_26_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_26_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_26_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_26_6]
  exact w15OpeningGeometryArithmetic7045_26_7

private def cML_w15OpeningGeometryArithmetic7045_27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_w15OpeningGeometryArithmetic7045_27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325]
private theorem cMF_w15OpeningGeometryArithmetic7045_27 : cFastB 35 35 15 151 35 35 = 336 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_27 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_27 : buildCMid 35 35 15 151 (nmin (116 + 1) 35) 0 = cML_w15OpeningGeometryArithmetic7045_27 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_27 : buildRInf 17 336 200 1 = rIL_w15OpeningGeometryArithmetic7045_27 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_27_0 : pluckerChunk 116 35 35 15 151 17 18 cML_w15OpeningGeometryArithmetic7045_27 rIL_w15OpeningGeometryArithmetic7045_27 336 26 160 0 0 = (151928, 3015116) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_27_1 : pluckerChunk 116 35 35 15 151 17 18 cML_w15OpeningGeometryArithmetic7045_27 rIL_w15OpeningGeometryArithmetic7045_27 336 26 134 151928 3015116 = (736113, 18812759) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_27_2 : pluckerChunk 116 35 35 15 151 17 18 cML_w15OpeningGeometryArithmetic7045_27 rIL_w15OpeningGeometryArithmetic7045_27 336 26 108 736113 18812759 = (1156585, 40062195) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_27_3 : pluckerChunk 116 35 35 15 151 17 18 cML_w15OpeningGeometryArithmetic7045_27 rIL_w15OpeningGeometryArithmetic7045_27 336 26 82 1156585 40062195 = (1349960, 54673565) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_27_4 : pluckerChunk 116 35 35 15 151 17 18 cML_w15OpeningGeometryArithmetic7045_27 rIL_w15OpeningGeometryArithmetic7045_27 336 26 56 1349960 54673565 = (1368151, 56441540) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_27_5 : pluckerChunk 116 35 35 15 151 17 18 cML_w15OpeningGeometryArithmetic7045_27 rIL_w15OpeningGeometryArithmetic7045_27 336 26 30 1368151 56441540 = (1368151, 56441540) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_27_6 : pluckerChunk 116 35 35 15 151 17 18 cML_w15OpeningGeometryArithmetic7045_27 rIL_w15OpeningGeometryArithmetic7045_27 336 26 4 1368151 56441540 = (1368151, 56441540) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_27_7 : pluckerChunk 116 35 35 15 151 17 18 cML_w15OpeningGeometryArithmetic7045_27 rIL_w15OpeningGeometryArithmetic7045_27 336 4 0 1368151 56441540 = (1368151, 56441540) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_27 : pluckerUGFast 116 35 35 15 151 17 = (1368151, 56441540) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_27 root_w15OpeningGeometryArithmetic7045_27 cm_w15OpeningGeometryArithmetic7045_27 rl_w15OpeningGeometryArithmetic7045_27
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_27_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_27_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_27_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_27_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_27_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_27_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_27_6]
  exact w15OpeningGeometryArithmetic7045_27_7

private theorem w15OpeningGeometryArithmetic7045_28_0 : triRankChunk 145 62 62 27 70 129 0 = 497406 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_28_1 : triRankChunk 145 62 62 27 70 59 497406 = 4199406 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_28_2 : triRankChunk 145 62 62 27 59 0 4199406 = 7124049 := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_28 : triRankFastB 145 198 62 62 27 = 7124049 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_28_0]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_28_1]
  exact w15OpeningGeometryArithmetic7045_28_2

private def cML_w15OpeningGeometryArithmetic7045_29 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 657, 683, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005, 1007]
private def rIL_w15OpeningGeometryArithmetic7045_29 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem cMF_w15OpeningGeometryArithmetic7045_29 : cFastB 62 62 27 260 62 62 = 1008 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_29 : Nat.sqrt 1008 = 31 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_29 : buildCMid 62 62 27 260 (nmin (198 + 1) 62) 0 = cML_w15OpeningGeometryArithmetic7045_29 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_29 : buildRInf 44 1008 200 1 = rIL_w15OpeningGeometryArithmetic7045_29 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_29_0 : pluckerChunk 198 62 62 27 260 44 31 cML_w15OpeningGeometryArithmetic7045_29 rIL_w15OpeningGeometryArithmetic7045_29 1008 26 296 0 0 = (247023, 11568927) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_29_1 : pluckerChunk 198 62 62 27 260 44 31 cML_w15OpeningGeometryArithmetic7045_29 rIL_w15OpeningGeometryArithmetic7045_29 1008 26 270 247023 11568927 = (1670211, 81931173) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_29_2 : pluckerChunk 198 62 62 27 260 44 31 cML_w15OpeningGeometryArithmetic7045_29 rIL_w15OpeningGeometryArithmetic7045_29 1008 26 244 1670211 81931173 = (4440337, 238993204) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_29_3 : pluckerChunk 198 62 62 27 260 44 31 cML_w15OpeningGeometryArithmetic7045_29 rIL_w15OpeningGeometryArithmetic7045_29 1008 26 218 4440337 238993204 = (6731899, 423420616) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_29_4 : pluckerChunk 198 62 62 27 260 44 31 cML_w15OpeningGeometryArithmetic7045_29 rIL_w15OpeningGeometryArithmetic7045_29 1008 26 192 6731899 423420616 = (8342053, 594816100) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_29_5 : pluckerChunk 198 62 62 27 260 44 31 cML_w15OpeningGeometryArithmetic7045_29 rIL_w15OpeningGeometryArithmetic7045_29 1008 26 166 8342053 594816100 = (9270800, 717745794) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_29_6 : pluckerChunk 198 62 62 27 260 44 31 cML_w15OpeningGeometryArithmetic7045_29 rIL_w15OpeningGeometryArithmetic7045_29 1008 26 140 9270800 717745794 = (9556553, 762859165) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_29_7 : pluckerChunk 198 62 62 27 260 44 31 cML_w15OpeningGeometryArithmetic7045_29 rIL_w15OpeningGeometryArithmetic7045_29 1008 26 114 9556553 762859165 = (9562129, 763884807) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_29_8 : pluckerChunk 198 62 62 27 260 44 31 cML_w15OpeningGeometryArithmetic7045_29 rIL_w15OpeningGeometryArithmetic7045_29 1008 26 88 9562129 763884807 = (9562129, 763884807) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_29_9 : pluckerChunk 198 62 62 27 260 44 31 cML_w15OpeningGeometryArithmetic7045_29 rIL_w15OpeningGeometryArithmetic7045_29 1008 26 62 9562129 763884807 = (9562129, 763884807) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_29_10 : pluckerChunk 198 62 62 27 260 44 31 cML_w15OpeningGeometryArithmetic7045_29 rIL_w15OpeningGeometryArithmetic7045_29 1008 26 36 9562129 763884807 = (9562129, 763884807) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_29_11 : pluckerChunk 198 62 62 27 260 44 31 cML_w15OpeningGeometryArithmetic7045_29 rIL_w15OpeningGeometryArithmetic7045_29 1008 26 10 9562129 763884807 = (9562129, 763884807) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_29_12 : pluckerChunk 198 62 62 27 260 44 31 cML_w15OpeningGeometryArithmetic7045_29 rIL_w15OpeningGeometryArithmetic7045_29 1008 10 0 9562129 763884807 = (9562129, 763884807) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_29 : pluckerUGFast 198 62 62 27 260 44 = (9562129, 763884807) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_29 root_w15OpeningGeometryArithmetic7045_29 cm_w15OpeningGeometryArithmetic7045_29 rl_w15OpeningGeometryArithmetic7045_29
  rw [show 62 + 260 = 26 + 296 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_29_0]
  rw [show 296 = 26 + 270 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_29_1]
  rw [show 270 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_29_2]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_29_3]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_29_4]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_29_5]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_29_6]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_29_7]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_29_8]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_29_9]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_29_10]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_29_11]
  exact w15OpeningGeometryArithmetic7045_29_12

end Koala7000.MiddleBanks

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w15OpeningGeometryArithmetic7045_30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 657, 683, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005, 1007]
private def rIL_w15OpeningGeometryArithmetic7045_30 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005]
private theorem cMF_w15OpeningGeometryArithmetic7045_30 : cFastB 62 62 27 260 62 62 = 1008 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_30 : Nat.sqrt 1008 = 31 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_30 : buildCMid 62 62 27 260 (nmin (198 + 1) 62) 0 = cML_w15OpeningGeometryArithmetic7045_30 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_30 : buildRInf 7 1008 200 1 = rIL_w15OpeningGeometryArithmetic7045_30 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_30_0 : pluckerChunk 198 62 62 27 260 7 31 cML_w15OpeningGeometryArithmetic7045_30 rIL_w15OpeningGeometryArithmetic7045_30 1008 26 296 0 0 = (310996, 3056892) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_30_1 : pluckerChunk 198 62 62 27 260 7 31 cML_w15OpeningGeometryArithmetic7045_30 rIL_w15OpeningGeometryArithmetic7045_30 1008 26 270 310996 3056892 = (2142072, 25781379) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_30_2 : pluckerChunk 198 62 62 27 260 7 31 cML_w15OpeningGeometryArithmetic7045_30 rIL_w15OpeningGeometryArithmetic7045_30 1008 26 244 2142072 25781379 = (5870437, 92513883) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_30_3 : pluckerChunk 198 62 62 27 260 7 31 cML_w15OpeningGeometryArithmetic7045_30 rIL_w15OpeningGeometryArithmetic7045_30 1008 26 218 5870437 92513883 = (9305312, 218375268) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_30_4 : pluckerChunk 198 62 62 27 260 7 31 cML_w15OpeningGeometryArithmetic7045_30 rIL_w15OpeningGeometryArithmetic7045_30 1008 26 192 9305312 218375268 = (12075429, 389513310) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_30_5 : pluckerChunk 198 62 62 27 260 7 31 cML_w15OpeningGeometryArithmetic7045_30 rIL_w15OpeningGeometryArithmetic7045_30 1008 26 166 12075429 389513310 = (14164139, 572504248) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_30_6 : pluckerChunk 198 62 62 27 260 7 31 cML_w15OpeningGeometryArithmetic7045_30 rIL_w15OpeningGeometryArithmetic7045_30 1008 26 140 14164139 572504248 = (15571441, 731914954) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_30_7 : pluckerChunk 198 62 62 27 260 7 31 cML_w15OpeningGeometryArithmetic7045_30 rIL_w15OpeningGeometryArithmetic7045_30 1008 26 114 15571441 731914954 = (16302225, 833048754) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_30_8 : pluckerChunk 198 62 62 27 260 7 31 cML_w15OpeningGeometryArithmetic7045_30 rIL_w15OpeningGeometryArithmetic7045_30 1008 26 88 16302225 833048754 = (16489451, 863471421) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_30_9 : pluckerChunk 198 62 62 27 260 7 31 cML_w15OpeningGeometryArithmetic7045_30 rIL_w15OpeningGeometryArithmetic7045_30 1008 26 62 16489451 863471421 = (16492251, 863993998) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_30_10 : pluckerChunk 198 62 62 27 260 7 31 cML_w15OpeningGeometryArithmetic7045_30 rIL_w15OpeningGeometryArithmetic7045_30 1008 26 36 16492251 863993998 = (16492251, 863993998) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_30_11 : pluckerChunk 198 62 62 27 260 7 31 cML_w15OpeningGeometryArithmetic7045_30 rIL_w15OpeningGeometryArithmetic7045_30 1008 26 10 16492251 863993998 = (16492251, 863993998) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_30_12 : pluckerChunk 198 62 62 27 260 7 31 cML_w15OpeningGeometryArithmetic7045_30 rIL_w15OpeningGeometryArithmetic7045_30 1008 10 0 16492251 863993998 = (16492251, 863993998) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_30 : pluckerUGFast 198 62 62 27 260 7 = (16492251, 863993998) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_30 root_w15OpeningGeometryArithmetic7045_30 cm_w15OpeningGeometryArithmetic7045_30 rl_w15OpeningGeometryArithmetic7045_30
  rw [show 62 + 260 = 26 + 296 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_30_0]
  rw [show 296 = 26 + 270 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_30_1]
  rw [show 270 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_30_2]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_30_3]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_30_4]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_30_5]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_30_6]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_30_7]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_30_8]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_30_9]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_30_10]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_30_11]
  exact w15OpeningGeometryArithmetic7045_30_12

private theorem w15OpeningGeometryArithmetic7045_31_0 : triRankChunk 132 57 57 27 70 111 0 = 487362 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_31_1 : triRankChunk 132 57 57 27 70 41 487362 = 3876365 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_31_2 : triRankChunk 132 57 57 27 41 0 3876365 = 5071187 := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_31 : triRankFastB 132 180 57 57 27 = 5071187 := by
  apply triRankFastB_of_chunk
  rw [show 180 + 1 = 70 + 111 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_31_0]
  rw [show 111 = 70 + 41 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_31_1]
  exact w15OpeningGeometryArithmetic7045_31_2

private def cML_w15OpeningGeometryArithmetic7045_32 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865, 867]
private def rIL_w15OpeningGeometryArithmetic7045_32 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_w15OpeningGeometryArithmetic7045_32 : cFastB 57 57 27 237 57 57 = 868 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_32 : Nat.sqrt 868 = 29 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_32 : buildCMid 57 57 27 237 (nmin (180 + 1) 57) 0 = cML_w15OpeningGeometryArithmetic7045_32 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_32 : buildRInf 33 868 200 1 = rIL_w15OpeningGeometryArithmetic7045_32 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_32_0 : pluckerChunk 180 57 57 27 237 33 29 cML_w15OpeningGeometryArithmetic7045_32 rIL_w15OpeningGeometryArithmetic7045_32 868 26 268 0 0 = (234920, 8418220) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_32_1 : pluckerChunk 180 57 57 27 237 33 29 cML_w15OpeningGeometryArithmetic7045_32 rIL_w15OpeningGeometryArithmetic7045_32 868 26 242 234920 8418220 = (1580940, 60169263) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_32_2 : pluckerChunk 180 57 57 27 237 33 29 cML_w15OpeningGeometryArithmetic7045_32 rIL_w15OpeningGeometryArithmetic7045_32 868 26 216 1580940 60169263 = (3891667, 171859485) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_32_3 : pluckerChunk 180 57 57 27 237 33 29 cML_w15OpeningGeometryArithmetic7045_32 rIL_w15OpeningGeometryArithmetic7045_32 868 26 190 3891667 171859485 = (5667103, 302580101) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_32_4 : pluckerChunk 180 57 57 27 237 33 29 cML_w15OpeningGeometryArithmetic7045_32 rIL_w15OpeningGeometryArithmetic7045_32 868 26 164 5667103 302580101 = (6855771, 420885301) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_32_5 : pluckerChunk 180 57 57 27 237 33 29 cML_w15OpeningGeometryArithmetic7045_32 rIL_w15OpeningGeometryArithmetic7045_32 868 26 138 6855771 420885301 = (7458081, 496311571) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_32_6 : pluckerChunk 180 57 57 27 237 33 29 cML_w15OpeningGeometryArithmetic7045_32 rIL_w15OpeningGeometryArithmetic7045_32 868 26 112 7458081 496311571 = (7566592, 512536328) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_32_7 : pluckerChunk 180 57 57 27 237 33 29 cML_w15OpeningGeometryArithmetic7045_32 rIL_w15OpeningGeometryArithmetic7045_32 868 26 86 7566592 512536328 = (7566592, 512536328) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_32_8 : pluckerChunk 180 57 57 27 237 33 29 cML_w15OpeningGeometryArithmetic7045_32 rIL_w15OpeningGeometryArithmetic7045_32 868 26 60 7566592 512536328 = (7566592, 512536328) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_32_9 : pluckerChunk 180 57 57 27 237 33 29 cML_w15OpeningGeometryArithmetic7045_32 rIL_w15OpeningGeometryArithmetic7045_32 868 26 34 7566592 512536328 = (7566592, 512536328) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_32_10 : pluckerChunk 180 57 57 27 237 33 29 cML_w15OpeningGeometryArithmetic7045_32 rIL_w15OpeningGeometryArithmetic7045_32 868 26 8 7566592 512536328 = (7566592, 512536328) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_32_11 : pluckerChunk 180 57 57 27 237 33 29 cML_w15OpeningGeometryArithmetic7045_32 rIL_w15OpeningGeometryArithmetic7045_32 868 8 0 7566592 512536328 = (7566592, 512536328) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_32 : pluckerUGFast 180 57 57 27 237 33 = (7566592, 512536328) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_32 root_w15OpeningGeometryArithmetic7045_32 cm_w15OpeningGeometryArithmetic7045_32 rl_w15OpeningGeometryArithmetic7045_32
  rw [show 57 + 237 = 26 + 268 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_32_0]
  rw [show 268 = 26 + 242 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_32_1]
  rw [show 242 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_32_2]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_32_3]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_32_4]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_32_5]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_32_6]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_32_7]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_32_8]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_32_9]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_32_10]
  exact w15OpeningGeometryArithmetic7045_32_11

private def cML_w15OpeningGeometryArithmetic7045_33 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865, 867]
private def rIL_w15OpeningGeometryArithmetic7045_33 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859]
private theorem cMF_w15OpeningGeometryArithmetic7045_33 : cFastB 57 57 27 237 57 57 = 868 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_33 : Nat.sqrt 868 = 29 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_33 : buildCMid 57 57 27 237 (nmin (180 + 1) 57) 0 = cML_w15OpeningGeometryArithmetic7045_33 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_33 : buildRInf 10 868 200 1 = rIL_w15OpeningGeometryArithmetic7045_33 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_33_0 : pluckerChunk 180 57 57 27 237 10 29 cML_w15OpeningGeometryArithmetic7045_33 rIL_w15OpeningGeometryArithmetic7045_33 868 26 268 0 0 = (274687, 3524625) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_33_1 : pluckerChunk 180 57 57 27 237 10 29 cML_w15OpeningGeometryArithmetic7045_33 rIL_w15OpeningGeometryArithmetic7045_33 868 26 242 274687 3524625 = (1874259, 28198527) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_33_2 : pluckerChunk 180 57 57 27 237 10 29 cML_w15OpeningGeometryArithmetic7045_33 rIL_w15OpeningGeometryArithmetic7045_33 868 26 216 1874259 28198527 = (4736961, 95407524) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_33_3 : pluckerChunk 180 57 57 27 237 10 29 cML_w15OpeningGeometryArithmetic7045_33 rIL_w15OpeningGeometryArithmetic7045_33 868 26 190 4736961 95407524 = (7121251, 206158723) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_33_4 : pluckerChunk 180 57 57 27 237 10 29 cML_w15OpeningGeometryArithmetic7045_33 rIL_w15OpeningGeometryArithmetic7045_33 868 26 164 7121251 206158723 = (8919541, 336123233) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_33_5 : pluckerChunk 180 57 57 27 237 10 29 cML_w15OpeningGeometryArithmetic7045_33 rIL_w15OpeningGeometryArithmetic7045_33 868 26 138 8919541 336123233 = (10131063, 454860735) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_33_6 : pluckerChunk 180 57 57 27 237 10 29 cML_w15OpeningGeometryArithmetic7045_33 rIL_w15OpeningGeometryArithmetic7045_33 868 26 112 10131063 454860735 = (10757113, 532031953) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_33_7 : pluckerChunk 180 57 57 27 237 10 29 cML_w15OpeningGeometryArithmetic7045_33 rIL_w15OpeningGeometryArithmetic7045_33 868 26 86 10757113 532031953 = (10900373, 553121646) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_33_8 : pluckerChunk 180 57 57 27 237 10 29 cML_w15OpeningGeometryArithmetic7045_33 rIL_w15OpeningGeometryArithmetic7045_33 868 26 60 10900373 553121646 = (10901137, 553253200) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_33_9 : pluckerChunk 180 57 57 27 237 10 29 cML_w15OpeningGeometryArithmetic7045_33 rIL_w15OpeningGeometryArithmetic7045_33 868 26 34 10901137 553253200 = (10901137, 553253200) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_33_10 : pluckerChunk 180 57 57 27 237 10 29 cML_w15OpeningGeometryArithmetic7045_33 rIL_w15OpeningGeometryArithmetic7045_33 868 26 8 10901137 553253200 = (10901137, 553253200) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_33_11 : pluckerChunk 180 57 57 27 237 10 29 cML_w15OpeningGeometryArithmetic7045_33 rIL_w15OpeningGeometryArithmetic7045_33 868 8 0 10901137 553253200 = (10901137, 553253200) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_33 : pluckerUGFast 180 57 57 27 237 10 = (10901137, 553253200) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_33 root_w15OpeningGeometryArithmetic7045_33 cm_w15OpeningGeometryArithmetic7045_33 rl_w15OpeningGeometryArithmetic7045_33
  rw [show 57 + 237 = 26 + 268 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_33_0]
  rw [show 268 = 26 + 242 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_33_1]
  rw [show 242 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_33_2]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_33_3]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_33_4]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_33_5]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_33_6]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_33_7]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_33_8]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_33_9]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_33_10]
  exact w15OpeningGeometryArithmetic7045_33_11

private theorem w15OpeningGeometryArithmetic7045_34_0 : triRankChunk 136 59 59 27 70 116 0 = 514395 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_34_1 : triRankChunk 136 59 59 27 70 46 514395 = 4101524 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_34_2 : triRankChunk 136 59 59 27 46 0 4101524 = 5718685 := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_34 : triRankFastB 136 185 59 59 27 = 5718685 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 70 + 116 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_34_0]
  rw [show 116 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_34_1]
  exact w15OpeningGeometryArithmetic7045_34_2

private def cML_w15OpeningGeometryArithmetic7045_35 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_w15OpeningGeometryArithmetic7045_35 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767, 814, 861, 909]
private theorem cMF_w15OpeningGeometryArithmetic7045_35 : cFastB 59 59 27 244 59 59 = 924 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_35 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_35 : buildCMid 59 59 27 244 (nmin (185 + 1) 59) 0 = cML_w15OpeningGeometryArithmetic7045_35 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_35 : buildRInf 30 924 200 1 = rIL_w15OpeningGeometryArithmetic7045_35 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_35_0 : pluckerChunk 185 59 59 27 244 30 30 cML_w15OpeningGeometryArithmetic7045_35 rIL_w15OpeningGeometryArithmetic7045_35 924 26 277 0 0 = (248752, 8167340) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_35_1 : pluckerChunk 185 59 59 27 244 30 30 cML_w15OpeningGeometryArithmetic7045_35 rIL_w15OpeningGeometryArithmetic7045_35 924 26 251 248752 8167340 = (1682964, 58994187) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_35_2 : pluckerChunk 185 59 59 27 244 30 30 cML_w15OpeningGeometryArithmetic7045_35 rIL_w15OpeningGeometryArithmetic7045_35 924 26 225 1682964 58994187 = (4304170, 174758767) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_35_3 : pluckerChunk 185 59 59 27 244 30 30 cML_w15OpeningGeometryArithmetic7045_35 rIL_w15OpeningGeometryArithmetic7045_35 924 26 199 4304170 174758767 = (6404216, 319531265) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_35_4 : pluckerChunk 185 59 59 27 244 30 30 cML_w15OpeningGeometryArithmetic7045_35 rIL_w15OpeningGeometryArithmetic7045_35 924 26 173 6404216 319531265 = (7879638, 459512275) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_35_5 : pluckerChunk 185 59 59 27 244 30 30 cML_w15OpeningGeometryArithmetic7045_35 rIL_w15OpeningGeometryArithmetic7045_35 924 26 147 7879638 459512275 = (8730436, 562221097) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_35_6 : pluckerChunk 185 59 59 27 244 30 30 cML_w15OpeningGeometryArithmetic7045_35 rIL_w15OpeningGeometryArithmetic7045_35 924 26 121 8730436 562221097 = (8989825, 600086837) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_35_7 : pluckerChunk 185 59 59 27 244 30 30 cML_w15OpeningGeometryArithmetic7045_35 rIL_w15OpeningGeometryArithmetic7045_35 924 26 95 8989825 600086837 = (8994312, 600857685) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_35_8 : pluckerChunk 185 59 59 27 244 30 30 cML_w15OpeningGeometryArithmetic7045_35 rIL_w15OpeningGeometryArithmetic7045_35 924 26 69 8994312 600857685 = (8994312, 600857685) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_35_9 : pluckerChunk 185 59 59 27 244 30 30 cML_w15OpeningGeometryArithmetic7045_35 rIL_w15OpeningGeometryArithmetic7045_35 924 26 43 8994312 600857685 = (8994312, 600857685) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_35_10 : pluckerChunk 185 59 59 27 244 30 30 cML_w15OpeningGeometryArithmetic7045_35 rIL_w15OpeningGeometryArithmetic7045_35 924 26 17 8994312 600857685 = (8994312, 600857685) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_35_11 : pluckerChunk 185 59 59 27 244 30 30 cML_w15OpeningGeometryArithmetic7045_35 rIL_w15OpeningGeometryArithmetic7045_35 924 17 0 8994312 600857685 = (8994312, 600857685) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_35 : pluckerUGFast 185 59 59 27 244 30 = (8994312, 600857685) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_35 root_w15OpeningGeometryArithmetic7045_35 cm_w15OpeningGeometryArithmetic7045_35 rl_w15OpeningGeometryArithmetic7045_35
  rw [show 59 + 244 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_35_0]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_35_1]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_35_2]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_35_3]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_35_4]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_35_5]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_35_6]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_35_7]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_35_8]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_35_9]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_35_10]
  exact w15OpeningGeometryArithmetic7045_35_11

end Koala7000.MiddleBanks

end BundlePiece5

section BundlePiece6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w15OpeningGeometryArithmetic7045_36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_w15OpeningGeometryArithmetic7045_36 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796, 830, 865, 900]
private theorem cMF_w15OpeningGeometryArithmetic7045_36 : cFastB 59 59 27 244 59 59 = 924 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_36 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_36 : buildCMid 59 59 27 244 (nmin (185 + 1) 59) 0 = cML_w15OpeningGeometryArithmetic7045_36 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_36 : buildRInf 15 924 200 1 = rIL_w15OpeningGeometryArithmetic7045_36 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_36_0 : pluckerChunk 185 59 59 27 244 15 30 cML_w15OpeningGeometryArithmetic7045_36 rIL_w15OpeningGeometryArithmetic7045_36 924 26 277 0 0 = (274687, 4898060) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_36_1 : pluckerChunk 185 59 59 27 244 15 30 cML_w15OpeningGeometryArithmetic7045_36 rIL_w15OpeningGeometryArithmetic7045_36 924 26 251 274687 4898060 = (1874259, 37569822) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_36_2 : pluckerChunk 185 59 59 27 244 15 30 cML_w15OpeningGeometryArithmetic7045_36 rIL_w15OpeningGeometryArithmetic7045_36 924 26 225 1874259 37569822 = (4865646, 122097323) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_36_3 : pluckerChunk 185 59 59 27 244 15 30 cML_w15OpeningGeometryArithmetic7045_36 rIL_w15OpeningGeometryArithmetic7045_36 924 26 199 4865646 122097323 = (7372184, 252181049) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_36_4 : pluckerChunk 185 59 59 27 244 15 30 cML_w15OpeningGeometryArithmetic7045_36 rIL_w15OpeningGeometryArithmetic7045_36 924 26 173 7372184 252181049 = (9254168, 398608239) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_36_5 : pluckerChunk 185 59 59 27 244 15 30 cML_w15OpeningGeometryArithmetic7045_36 rIL_w15OpeningGeometryArithmetic7045_36 924 26 147 9254168 398608239 = (10511528, 528904717) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_36_6 : pluckerChunk 185 59 59 27 244 15 30 cML_w15OpeningGeometryArithmetic7045_36 rIL_w15OpeningGeometryArithmetic7045_36 924 26 121 10511528 528904717 = (11145560, 610763501) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_36_7 : pluckerChunk 185 59 59 27 244 15 30 cML_w15OpeningGeometryArithmetic7045_36 rIL_w15OpeningGeometryArithmetic7045_36 924 26 95 11145560 610763501 = (11272071, 630167065) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_36_8 : pluckerChunk 185 59 59 27 244 15 30 cML_w15OpeningGeometryArithmetic7045_36 rIL_w15OpeningGeometryArithmetic7045_36 924 26 69 11272071 630167065 = (11272178, 630186403) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_36_9 : pluckerChunk 185 59 59 27 244 15 30 cML_w15OpeningGeometryArithmetic7045_36 rIL_w15OpeningGeometryArithmetic7045_36 924 26 43 11272178 630186403 = (11272178, 630186403) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_36_10 : pluckerChunk 185 59 59 27 244 15 30 cML_w15OpeningGeometryArithmetic7045_36 rIL_w15OpeningGeometryArithmetic7045_36 924 26 17 11272178 630186403 = (11272178, 630186403) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_36_11 : pluckerChunk 185 59 59 27 244 15 30 cML_w15OpeningGeometryArithmetic7045_36 rIL_w15OpeningGeometryArithmetic7045_36 924 17 0 11272178 630186403 = (11272178, 630186403) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_36 : pluckerUGFast 185 59 59 27 244 15 = (11272178, 630186403) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_36 root_w15OpeningGeometryArithmetic7045_36 cm_w15OpeningGeometryArithmetic7045_36 rl_w15OpeningGeometryArithmetic7045_36
  rw [show 59 + 244 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_36_0]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_36_1]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_36_2]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_36_3]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_36_4]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_36_5]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_36_6]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_36_7]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_36_8]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_36_9]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_36_10]
  exact w15OpeningGeometryArithmetic7045_36_11

private theorem w15OpeningGeometryArithmetic7045_37_0 : triRankChunk 135 57 57 26 70 115 0 = 463879 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_37_1 : triRankChunk 135 57 57 26 70 45 463879 = 3818966 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_37_2 : triRankChunk 135 57 57 26 45 0 3818966 = 5321541 := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_37 : triRankFastB 135 184 57 57 26 = 5321541 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_37_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_37_1]
  exact w15OpeningGeometryArithmetic7045_37_2

private def cML_w15OpeningGeometryArithmetic7045_38 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_w15OpeningGeometryArithmetic7045_38 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828]
private theorem cMF_w15OpeningGeometryArithmetic7045_38 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_38 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_38 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_w15OpeningGeometryArithmetic7045_38 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_38 : buildRInf 21 864 200 1 = rIL_w15OpeningGeometryArithmetic7045_38 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_38_0 : pluckerChunk 184 57 57 26 241 21 29 cML_w15OpeningGeometryArithmetic7045_38 rIL_w15OpeningGeometryArithmetic7045_38 864 26 272 0 0 = (262584, 6257964) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_38_1 : pluckerChunk 184 57 57 26 241 21 29 cML_w15OpeningGeometryArithmetic7045_38 rIL_w15OpeningGeometryArithmetic7045_38 864 26 246 262584 6257964 = (1784988, 46497039) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_38_2 : pluckerChunk 184 57 57 26 241 21 29 cML_w15OpeningGeometryArithmetic7045_38 rIL_w15OpeningGeometryArithmetic7045_38 864 26 220 1784988 46497039 = (4445214, 142477072) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_38_3 : pluckerChunk 184 57 57 26 241 21 29 cML_w15OpeningGeometryArithmetic7045_38 rIL_w15OpeningGeometryArithmetic7045_38 864 26 194 4445214 142477072 = (6581062, 273228576) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_38_4 : pluckerChunk 184 57 57 26 241 21 29 cML_w15OpeningGeometryArithmetic7045_38 rIL_w15OpeningGeometryArithmetic7045_38 864 26 168 6581062 273228576 = (8132846, 408452496) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_38_5 : pluckerChunk 184 57 57 26 241 21 29 cML_w15OpeningGeometryArithmetic7045_38 rIL_w15OpeningGeometryArithmetic7045_38 864 26 142 8132846 408452496 = (9100566, 517777504) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_38_6 : pluckerChunk 184 57 57 26 241 21 29 cML_w15OpeningGeometryArithmetic7045_38 rIL_w15OpeningGeometryArithmetic7045_38 864 26 116 9100566 517777504 = (9492367, 571980311) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_38_7 : pluckerChunk 184 57 57 26 241 21 29 cML_w15OpeningGeometryArithmetic7045_38 rIL_w15OpeningGeometryArithmetic7045_38 864 26 90 9492367 571980311 = (9522438, 576860258) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_38_8 : pluckerChunk 184 57 57 26 241 21 29 cML_w15OpeningGeometryArithmetic7045_38 rIL_w15OpeningGeometryArithmetic7045_38 864 26 64 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_38_9 : pluckerChunk 184 57 57 26 241 21 29 cML_w15OpeningGeometryArithmetic7045_38 rIL_w15OpeningGeometryArithmetic7045_38 864 26 38 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_38_10 : pluckerChunk 184 57 57 26 241 21 29 cML_w15OpeningGeometryArithmetic7045_38 rIL_w15OpeningGeometryArithmetic7045_38 864 26 12 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_38_11 : pluckerChunk 184 57 57 26 241 21 29 cML_w15OpeningGeometryArithmetic7045_38 rIL_w15OpeningGeometryArithmetic7045_38 864 12 0 9522438 576860258 = (9522438, 576860258) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_38 : pluckerUGFast 184 57 57 26 241 21 = (9522438, 576860258) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_38 root_w15OpeningGeometryArithmetic7045_38 cm_w15OpeningGeometryArithmetic7045_38 rl_w15OpeningGeometryArithmetic7045_38
  rw [show 57 + 241 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_38_0]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_38_1]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_38_2]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_38_3]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_38_4]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_38_5]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_38_6]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_38_7]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_38_8]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_38_9]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_38_10]
  exact w15OpeningGeometryArithmetic7045_38_11

private theorem w15OpeningGeometryArithmetic7045_39_0 : triRankChunk 114 47 47 18 70 87 0 = 355488 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_39_1 : triRankChunk 114 47 47 18 70 17 355488 = 2434031 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_39_2 : triRankChunk 114 47 47 18 17 0 2434031 = 2532869 := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_39 : triRankFastB 114 156 47 47 18 = 2532869 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 70 + 87 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_39_0]
  rw [show 87 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_39_1]
  exact w15OpeningGeometryArithmetic7045_39_2

private def cML_w15OpeningGeometryArithmetic7045_40 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 417, 434, 450, 465, 479, 492, 504, 515, 525, 534, 542, 549, 555, 560, 564, 567, 569]
private def rIL_w15OpeningGeometryArithmetic7045_40 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540]
private theorem cMF_w15OpeningGeometryArithmetic7045_40 : cFastB 47 47 18 203 47 47 = 570 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_40 : Nat.sqrt 570 = 23 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_40 : buildCMid 47 47 18 203 (nmin (156 + 1) 47) 0 = cML_w15OpeningGeometryArithmetic7045_40 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_40 : buildRInf 15 570 200 1 = rIL_w15OpeningGeometryArithmetic7045_40 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_40_0 : pluckerChunk 156 47 47 18 203 15 23 cML_w15OpeningGeometryArithmetic7045_40 rIL_w15OpeningGeometryArithmetic7045_40 570 26 224 0 0 = (224546, 4004860) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_40_1 : pluckerChunk 156 47 47 18 203 15 23 cML_w15OpeningGeometryArithmetic7045_40 rIL_w15OpeningGeometryArithmetic7045_40 570 26 198 224546 4004860 = (1444403, 29718407) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_40_2 : pluckerChunk 156 47 47 18 203 15 23 cML_w15OpeningGeometryArithmetic7045_40 rIL_w15OpeningGeometryArithmetic7045_40 570 26 172 1444403 29718407 = (2852520, 83483172) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_40_3 : pluckerChunk 156 47 47 18 203 15 23 cML_w15OpeningGeometryArithmetic7045_40 rIL_w15OpeningGeometryArithmetic7045_40 570 26 146 2852520 83483172 = (3875620, 149000897) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_40_4 : pluckerChunk 156 47 47 18 203 15 23 cML_w15OpeningGeometryArithmetic7045_40 rIL_w15OpeningGeometryArithmetic7045_40 570 26 120 3875620 149000897 = (4513400, 206261282) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_40_5 : pluckerChunk 156 47 47 18 203 15 23 cML_w15OpeningGeometryArithmetic7045_40 rIL_w15OpeningGeometryArithmetic7045_40 570 26 94 4513400 206261282 = (4769024, 235605322) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_40_6 : pluckerChunk 156 47 47 18 203 15 23 cML_w15OpeningGeometryArithmetic7045_40 rIL_w15OpeningGeometryArithmetic7045_40 570 26 68 4769024 235605322 = (4785040, 237812043) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_40_7 : pluckerChunk 156 47 47 18 203 15 23 cML_w15OpeningGeometryArithmetic7045_40 rIL_w15OpeningGeometryArithmetic7045_40 570 26 42 4785040 237812043 = (4785040, 237812043) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_40_8 : pluckerChunk 156 47 47 18 203 15 23 cML_w15OpeningGeometryArithmetic7045_40 rIL_w15OpeningGeometryArithmetic7045_40 570 26 16 4785040 237812043 = (4785040, 237812043) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_40_9 : pluckerChunk 156 47 47 18 203 15 23 cML_w15OpeningGeometryArithmetic7045_40 rIL_w15OpeningGeometryArithmetic7045_40 570 16 0 4785040 237812043 = (4785040, 237812043) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_40 : pluckerUGFast 156 47 47 18 203 15 = (4785040, 237812043) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_40 root_w15OpeningGeometryArithmetic7045_40 cm_w15OpeningGeometryArithmetic7045_40 rl_w15OpeningGeometryArithmetic7045_40
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_40_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_40_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_40_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_40_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_40_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_40_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_40_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_40_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_40_8]
  exact w15OpeningGeometryArithmetic7045_40_9

private def cML_w15OpeningGeometryArithmetic7045_41 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 417, 434, 450, 465, 479, 492, 504, 515, 525, 534, 542, 549, 555, 560, 564, 567, 569]
private def rIL_w15OpeningGeometryArithmetic7045_41 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543]
private theorem cMF_w15OpeningGeometryArithmetic7045_41 : cFastB 47 47 18 203 47 47 = 570 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_41 : Nat.sqrt 570 = 23 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_41 : buildCMid 47 47 18 203 (nmin (156 + 1) 47) 0 = cML_w15OpeningGeometryArithmetic7045_41 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_41 : buildRInf 18 570 200 1 = rIL_w15OpeningGeometryArithmetic7045_41 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_41_0 : pluckerChunk 156 47 47 18 203 18 23 cML_w15OpeningGeometryArithmetic7045_41 rIL_w15OpeningGeometryArithmetic7045_41 570 26 224 0 0 = (219359, 4570537) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_41_1 : pluckerChunk 156 47 47 18 203 18 23 cML_w15OpeningGeometryArithmetic7045_41 rIL_w15OpeningGeometryArithmetic7045_41 570 26 198 219359 4570537 = (1407331, 33212667) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_41_2 : pluckerChunk 156 47 47 18 203 18 23 cML_w15OpeningGeometryArithmetic7045_41 rIL_w15OpeningGeometryArithmetic7045_41 570 26 172 1407331 33212667 = (2765306, 89670505) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_41_3 : pluckerChunk 156 47 47 18 203 18 23 cML_w15OpeningGeometryArithmetic7045_41 rIL_w15OpeningGeometryArithmetic7045_41 570 26 146 2765306 89670505 = (3737992, 155283572) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_41_4 : pluckerChunk 156 47 47 18 203 18 23 cML_w15OpeningGeometryArithmetic7045_41 rIL_w15OpeningGeometryArithmetic7045_41 570 26 120 3737992 155283572 = (4325358, 210017771) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_41_5 : pluckerChunk 156 47 47 18 203 18 23 cML_w15OpeningGeometryArithmetic7045_41 rIL_w15OpeningGeometryArithmetic7045_41 570 26 94 4325358 210017771 = (4533965, 234639367) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_41_6 : pluckerChunk 156 47 47 18 203 18 23 cML_w15OpeningGeometryArithmetic7045_41 rIL_w15OpeningGeometryArithmetic7045_41 570 26 68 4533965 234639367 = (4540600, 235578891) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_41_7 : pluckerChunk 156 47 47 18 203 18 23 cML_w15OpeningGeometryArithmetic7045_41 rIL_w15OpeningGeometryArithmetic7045_41 570 26 42 4540600 235578891 = (4540600, 235578891) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_41_8 : pluckerChunk 156 47 47 18 203 18 23 cML_w15OpeningGeometryArithmetic7045_41 rIL_w15OpeningGeometryArithmetic7045_41 570 26 16 4540600 235578891 = (4540600, 235578891) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_41_9 : pluckerChunk 156 47 47 18 203 18 23 cML_w15OpeningGeometryArithmetic7045_41 rIL_w15OpeningGeometryArithmetic7045_41 570 16 0 4540600 235578891 = (4540600, 235578891) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_41 : pluckerUGFast 156 47 47 18 203 18 = (4540600, 235578891) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_41 root_w15OpeningGeometryArithmetic7045_41 cm_w15OpeningGeometryArithmetic7045_41 rl_w15OpeningGeometryArithmetic7045_41
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_41_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_41_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_41_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_41_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_41_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_41_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_41_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_41_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_41_8]
  exact w15OpeningGeometryArithmetic7045_41_9

end Koala7000.MiddleBanks

end BundlePiece6

section BundlePiece7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w15OpeningGeometryArithmetic7045_42 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_w15OpeningGeometryArithmetic7045_42 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316]
private theorem cMF_w15OpeningGeometryArithmetic7045_42 : cFastB 35 35 15 151 35 35 = 336 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_42 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_42 : buildCMid 35 35 15 151 (nmin (116 + 1) 35) 0 = cML_w15OpeningGeometryArithmetic7045_42 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_42 : buildRInf 7 336 200 1 = rIL_w15OpeningGeometryArithmetic7045_42 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_42_0 : pluckerChunk 116 35 35 15 151 7 18 cML_w15OpeningGeometryArithmetic7045_42 rIL_w15OpeningGeometryArithmetic7045_42 336 26 160 0 0 = (169218, 1665516) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_42_1 : pluckerChunk 116 35 35 15 151 7 18 cML_w15OpeningGeometryArithmetic7045_42 rIL_w15OpeningGeometryArithmetic7045_42 336 26 134 169218 1665516 = (841120, 12555192) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_42_2 : pluckerChunk 116 35 35 15 151 7 18 cML_w15OpeningGeometryArithmetic7045_42 rIL_w15OpeningGeometryArithmetic7045_42 336 26 108 841120 12555192 = (1365644, 32828900) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_42_3 : pluckerChunk 116 35 35 15 151 7 18 cML_w15OpeningGeometryArithmetic7045_42 rIL_w15OpeningGeometryArithmetic7045_42 336 26 82 1365644 32828900 = (1663032, 51872288) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_42_4 : pluckerChunk 116 35 35 15 151 7 18 cML_w15OpeningGeometryArithmetic7045_42 rIL_w15OpeningGeometryArithmetic7045_42 336 26 56 1663032 51872288 = (1744074, 58941846) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_42_5 : pluckerChunk 116 35 35 15 151 7 18 cML_w15OpeningGeometryArithmetic7045_42 rIL_w15OpeningGeometryArithmetic7045_42 336 26 30 1744074 58941846 = (1744470, 58985303) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_42_6 : pluckerChunk 116 35 35 15 151 7 18 cML_w15OpeningGeometryArithmetic7045_42 rIL_w15OpeningGeometryArithmetic7045_42 336 26 4 1744470 58985303 = (1744470, 58985303) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_42_7 : pluckerChunk 116 35 35 15 151 7 18 cML_w15OpeningGeometryArithmetic7045_42 rIL_w15OpeningGeometryArithmetic7045_42 336 4 0 1744470 58985303 = (1744470, 58985303) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_42 : pluckerUGFast 116 35 35 15 151 7 = (1744470, 58985303) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_42 root_w15OpeningGeometryArithmetic7045_42 cm_w15OpeningGeometryArithmetic7045_42 rl_w15OpeningGeometryArithmetic7045_42
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_42_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_42_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_42_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_42_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_42_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_42_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_42_6]
  exact w15OpeningGeometryArithmetic7045_42_7

private def cML_w15OpeningGeometryArithmetic7045_43 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_w15OpeningGeometryArithmetic7045_43 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316]
private theorem cMF_w15OpeningGeometryArithmetic7045_43 : cFastB 35 35 15 151 35 35 = 336 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_43 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_43 : buildCMid 35 35 15 151 (nmin (116 + 1) 35) 0 = cML_w15OpeningGeometryArithmetic7045_43 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_43 : buildRInf 15 336 200 1 = rIL_w15OpeningGeometryArithmetic7045_43 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_43_0 : pluckerChunk 116 35 35 15 151 15 18 cML_w15OpeningGeometryArithmetic7045_43 rIL_w15OpeningGeometryArithmetic7045_43 336 26 160 0 0 = (155386, 2772860) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_43_1 : pluckerChunk 116 35 35 15 151 15 18 cML_w15OpeningGeometryArithmetic7045_43 rIL_w15OpeningGeometryArithmetic7045_43 336 26 134 155386 2772860 = (755992, 17790913) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_43_2 : pluckerChunk 116 35 35 15 151 15 18 cML_w15OpeningGeometryArithmetic7045_43 rIL_w15OpeningGeometryArithmetic7045_43 336 26 108 755992 17790913 = (1194586, 39057561) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_43_3 : pluckerChunk 116 35 35 15 151 15 18 cML_w15OpeningGeometryArithmetic7045_43 rIL_w15OpeningGeometryArithmetic7045_43 336 26 82 1194586 39057561 = (1406049, 54625843) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_43_4 : pluckerChunk 116 35 35 15 151 15 18 cML_w15OpeningGeometryArithmetic7045_43 rIL_w15OpeningGeometryArithmetic7045_43 336 26 56 1406049 54625843 = (1431502, 57053578) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_43_5 : pluckerChunk 116 35 35 15 151 15 18 cML_w15OpeningGeometryArithmetic7045_43 rIL_w15OpeningGeometryArithmetic7045_43 336 26 30 1431502 57053578 = (1431502, 57053578) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_43_6 : pluckerChunk 116 35 35 15 151 15 18 cML_w15OpeningGeometryArithmetic7045_43 rIL_w15OpeningGeometryArithmetic7045_43 336 26 4 1431502 57053578 = (1431502, 57053578) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_43_7 : pluckerChunk 116 35 35 15 151 15 18 cML_w15OpeningGeometryArithmetic7045_43 rIL_w15OpeningGeometryArithmetic7045_43 336 4 0 1431502 57053578 = (1431502, 57053578) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_43 : pluckerUGFast 116 35 35 15 151 15 = (1431502, 57053578) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_43 root_w15OpeningGeometryArithmetic7045_43 cm_w15OpeningGeometryArithmetic7045_43 rl_w15OpeningGeometryArithmetic7045_43
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_43_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_43_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_43_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_43_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_43_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_43_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_43_6]
  exact w15OpeningGeometryArithmetic7045_43_7

private theorem w15OpeningGeometryArithmetic7045_44_0 : triRankChunk 80 33 33 15 70 40 0 = 287910 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_44_1 : triRankChunk 80 33 33 15 40 0 287910 = 668974 := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_44 : triRankFastB 80 109 33 33 15 = 668974 := by
  apply triRankFastB_of_chunk
  rw [show 109 + 1 = 70 + 40 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_44_0]
  exact w15OpeningGeometryArithmetic7045_44_1

private def cML_w15OpeningGeometryArithmetic7045_45 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 199, 213, 226, 238, 249, 259, 268, 276, 283, 289, 294, 298, 301, 303]
private def rIL_w15OpeningGeometryArithmetic7045_45 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297]
private theorem cMF_w15OpeningGeometryArithmetic7045_45 : cFastB 33 33 15 142 33 33 = 304 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_45 : Nat.sqrt 304 = 17 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_45 : buildCMid 33 33 15 142 (nmin (109 + 1) 33) 0 = cML_w15OpeningGeometryArithmetic7045_45 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_45 : buildRInf 5 304 200 1 = rIL_w15OpeningGeometryArithmetic7045_45 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_45_0 : pluckerChunk 109 33 33 15 142 5 17 cML_w15OpeningGeometryArithmetic7045_45 rIL_w15OpeningGeometryArithmetic7045_45 304 26 149 0 0 = (160573, 1259530) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_45_1 : pluckerChunk 109 33 33 15 142 5 17 cML_w15OpeningGeometryArithmetic7045_45 rIL_w15OpeningGeometryArithmetic7045_45 304 26 123 160573 1259530 = (750319, 9885128) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_45_2 : pluckerChunk 109 33 33 15 142 5 17 cML_w15OpeningGeometryArithmetic7045_45 rIL_w15OpeningGeometryArithmetic7045_45 304 26 97 750319 9885128 = (1187066, 26166900) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_45_3 : pluckerChunk 109 33 33 15 142 5 17 cML_w15OpeningGeometryArithmetic7045_45 rIL_w15OpeningGeometryArithmetic7045_45 304 26 71 1187066 26166900 = (1418310, 40601788) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_45_4 : pluckerChunk 109 33 33 15 142 5 17 cML_w15OpeningGeometryArithmetic7045_45 rIL_w15OpeningGeometryArithmetic7045_45 304 26 45 1418310 40601788 = (1465296, 44573955) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_45_5 : pluckerChunk 109 33 33 15 142 5 17 cML_w15OpeningGeometryArithmetic7045_45 rIL_w15OpeningGeometryArithmetic7045_45 304 26 19 1465296 44573955 = (1465296, 44573955) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_45_6 : pluckerChunk 109 33 33 15 142 5 17 cML_w15OpeningGeometryArithmetic7045_45 rIL_w15OpeningGeometryArithmetic7045_45 304 19 0 1465296 44573955 = (1465296, 44573955) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_45 : pluckerUGFast 109 33 33 15 142 5 = (1465296, 44573955) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_45 root_w15OpeningGeometryArithmetic7045_45 cm_w15OpeningGeometryArithmetic7045_45 rl_w15OpeningGeometryArithmetic7045_45
  rw [show 33 + 142 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_45_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_45_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_45_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_45_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_45_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_45_5]
  exact w15OpeningGeometryArithmetic7045_45_6

private def cML_w15OpeningGeometryArithmetic7045_46 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 199, 213, 226, 238, 249, 259, 268, 276, 283, 289, 294, 298, 301, 303]
private def rIL_w15OpeningGeometryArithmetic7045_46 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297]
private theorem cMF_w15OpeningGeometryArithmetic7045_46 : cFastB 33 33 15 142 33 33 = 304 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_46 : Nat.sqrt 304 = 17 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_46 : buildCMid 33 33 15 142 (nmin (109 + 1) 33) 0 = cML_w15OpeningGeometryArithmetic7045_46 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_46 : buildRInf 17 304 200 1 = rIL_w15OpeningGeometryArithmetic7045_46 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_46_0 : pluckerChunk 109 33 33 15 142 17 17 cML_w15OpeningGeometryArithmetic7045_46 rIL_w15OpeningGeometryArithmetic7045_46 304 26 149 0 0 = (139825, 2775310) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_46_1 : pluckerChunk 109 33 33 15 142 17 17 cML_w15OpeningGeometryArithmetic7045_46 rIL_w15OpeningGeometryArithmetic7045_46 304 26 123 139825 2775310 = (628822, 16443740) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_46_2 : pluckerChunk 109 33 33 15 142 17 17 cML_w15OpeningGeometryArithmetic7045_46 rIL_w15OpeningGeometryArithmetic7045_46 304 26 97 628822 16443740 = (948336, 33069050) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_46_3 : pluckerChunk 109 33 33 15 142 17 17 cML_w15OpeningGeometryArithmetic7045_46 rIL_w15OpeningGeometryArithmetic7045_46 304 26 71 948336 33069050 = (1063642, 41861446) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_46_4 : pluckerChunk 109 33 33 15 142 17 17 cML_w15OpeningGeometryArithmetic7045_46 rIL_w15OpeningGeometryArithmetic7045_46 304 26 45 1063642 41861446 = (1066081, 42100925) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_46_5 : pluckerChunk 109 33 33 15 142 17 17 cML_w15OpeningGeometryArithmetic7045_46 rIL_w15OpeningGeometryArithmetic7045_46 304 26 19 1066081 42100925 = (1066081, 42100925) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_46_6 : pluckerChunk 109 33 33 15 142 17 17 cML_w15OpeningGeometryArithmetic7045_46 rIL_w15OpeningGeometryArithmetic7045_46 304 19 0 1066081 42100925 = (1066081, 42100925) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_46 : pluckerUGFast 109 33 33 15 142 17 = (1066081, 42100925) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_46 root_w15OpeningGeometryArithmetic7045_46 cm_w15OpeningGeometryArithmetic7045_46 rl_w15OpeningGeometryArithmetic7045_46
  rw [show 33 + 142 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_46_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_46_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_46_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_46_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_46_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_46_5]
  exact w15OpeningGeometryArithmetic7045_46_6

private theorem w15OpeningGeometryArithmetic7045_47_0 : triRankChunk 135 58 58 27 70 115 0 = 489974 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_47_1 : triRankChunk 135 58 58 27 70 45 489974 = 3964844 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_47_2 : triRankChunk 135 58 58 27 45 0 3964844 = 5483949 := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_47 : triRankFastB 135 184 58 58 27 = 5483949 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_47_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_47_1]
  exact w15OpeningGeometryArithmetic7045_47_2

end Koala7000.MiddleBanks

end BundlePiece7

section BundlePiece8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w15OpeningGeometryArithmetic7045_48 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_w15OpeningGeometryArithmetic7045_48 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_w15OpeningGeometryArithmetic7045_48 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_48 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_48 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_w15OpeningGeometryArithmetic7045_48 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_48 : buildRInf 43 896 200 1 = rIL_w15OpeningGeometryArithmetic7045_48 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_48_0 : pluckerChunk 184 58 58 27 242 43 29 cML_w15OpeningGeometryArithmetic7045_48 rIL_w15OpeningGeometryArithmetic7045_48 896 26 274 0 0 = (224546, 10292148) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_48_1 : pluckerChunk 184 58 58 27 242 43 29 cML_w15OpeningGeometryArithmetic7045_48 rIL_w15OpeningGeometryArithmetic7045_48 896 26 248 224546 10292148 = (1504422, 72308121) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_48_2 : pluckerChunk 184 58 58 27 242 43 29 cML_w15OpeningGeometryArithmetic7045_48 rIL_w15OpeningGeometryArithmetic7045_48 896 26 222 1504422 72308121 = (3742614, 201525532) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_48_3 : pluckerChunk 184 58 58 27 242 43 29 cML_w15OpeningGeometryArithmetic7045_48 rIL_w15OpeningGeometryArithmetic7045_48 896 26 196 3742614 201525532 = (5444158, 342349722) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_48_4 : pluckerChunk 184 58 58 27 242 43 29 cML_w15OpeningGeometryArithmetic7045_48 rIL_w15OpeningGeometryArithmetic7045_48 896 26 170 5444158 342349722 = (6540006, 461417528) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_48_5 : pluckerChunk 184 58 58 27 242 43 29 cML_w15OpeningGeometryArithmetic7045_48 rIL_w15OpeningGeometryArithmetic7045_48 896 26 144 6540006 461417528 = (7033322, 527656576) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_48_6 : pluckerChunk 184 58 58 27 242 43 29 cML_w15OpeningGeometryArithmetic7045_48 rIL_w15OpeningGeometryArithmetic7045_48 896 26 118 7033322 527656576 = (7088827, 536447650) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_48_7 : pluckerChunk 184 58 58 27 242 43 29 cML_w15OpeningGeometryArithmetic7045_48 rIL_w15OpeningGeometryArithmetic7045_48 896 26 92 7088827 536447650 = (7088827, 536447650) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_48_8 : pluckerChunk 184 58 58 27 242 43 29 cML_w15OpeningGeometryArithmetic7045_48 rIL_w15OpeningGeometryArithmetic7045_48 896 26 66 7088827 536447650 = (7088827, 536447650) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_48_9 : pluckerChunk 184 58 58 27 242 43 29 cML_w15OpeningGeometryArithmetic7045_48 rIL_w15OpeningGeometryArithmetic7045_48 896 26 40 7088827 536447650 = (7088827, 536447650) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_48_10 : pluckerChunk 184 58 58 27 242 43 29 cML_w15OpeningGeometryArithmetic7045_48 rIL_w15OpeningGeometryArithmetic7045_48 896 26 14 7088827 536447650 = (7088827, 536447650) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_48_11 : pluckerChunk 184 58 58 27 242 43 29 cML_w15OpeningGeometryArithmetic7045_48 rIL_w15OpeningGeometryArithmetic7045_48 896 14 0 7088827 536447650 = (7088827, 536447650) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_48 : pluckerUGFast 184 58 58 27 242 43 = (7088827, 536447650) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_48 root_w15OpeningGeometryArithmetic7045_48 cm_w15OpeningGeometryArithmetic7045_48 rl_w15OpeningGeometryArithmetic7045_48
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_48_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_48_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_48_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_48_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_48_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_48_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_48_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_48_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_48_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_48_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_48_10]
  exact w15OpeningGeometryArithmetic7045_48_11

private def cML_w15OpeningGeometryArithmetic7045_49 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_w15OpeningGeometryArithmetic7045_49 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867]
private theorem cMF_w15OpeningGeometryArithmetic7045_49 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_49 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_49 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_w15OpeningGeometryArithmetic7045_49 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_49 : buildRInf 6 896 200 1 = rIL_w15OpeningGeometryArithmetic7045_49 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_49_0 : pluckerChunk 184 58 58 27 242 6 29 cML_w15OpeningGeometryArithmetic7045_49 rIL_w15OpeningGeometryArithmetic7045_49 896 26 274 0 0 = (288519, 2547789) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_49_1 : pluckerChunk 184 58 58 27 242 6 29 cML_w15OpeningGeometryArithmetic7045_49 rIL_w15OpeningGeometryArithmetic7045_49 896 26 248 288519 2547789 = (1976283, 21820659) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_49_2 : pluckerChunk 184 58 58 27 242 6 29 cML_w15OpeningGeometryArithmetic7045_49 rIL_w15OpeningGeometryArithmetic7045_49 896 26 222 1976283 21820659 = (5117549, 78595172) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_49_3 : pluckerChunk 184 58 58 27 242 6 29 cML_w15OpeningGeometryArithmetic7045_49 rIL_w15OpeningGeometryArithmetic7045_49 896 26 196 5117549 78595172 = (7845867, 183513569) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_49_4 : pluckerChunk 184 58 58 27 242 6 29 cML_w15OpeningGeometryArithmetic7045_49 rIL_w15OpeningGeometryArithmetic7045_49 896 26 170 7845867 183513569 = (9976021, 319653053) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_49_5 : pluckerChunk 184 58 58 27 242 6 29 cML_w15OpeningGeometryArithmetic7045_49 rIL_w15OpeningGeometryArithmetic7045_49 896 26 144 9976021 319653053 = (11500479, 456323873) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_49_6 : pluckerChunk 184 58 58 27 242 6 29 cML_w15OpeningGeometryArithmetic7045_49 rIL_w15OpeningGeometryArithmetic7045_49 896 26 118 11500479 456323873 = (12419257, 562031911) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_49_7 : pluckerChunk 184 58 58 27 242 6 29 cML_w15OpeningGeometryArithmetic7045_49 rIL_w15OpeningGeometryArithmetic7045_49 896 26 92 12419257 562031911 = (12770282, 610992307) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_49_8 : pluckerChunk 184 58 58 27 242 6 29 cML_w15OpeningGeometryArithmetic7045_49 rIL_w15OpeningGeometryArithmetic7045_49 896 26 66 12770282 610992307 = (12802595, 616228262) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_49_9 : pluckerChunk 184 58 58 27 242 6 29 cML_w15OpeningGeometryArithmetic7045_49 rIL_w15OpeningGeometryArithmetic7045_49 896 26 40 12802595 616228262 = (12802595, 616228262) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_49_10 : pluckerChunk 184 58 58 27 242 6 29 cML_w15OpeningGeometryArithmetic7045_49 rIL_w15OpeningGeometryArithmetic7045_49 896 26 14 12802595 616228262 = (12802595, 616228262) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_49_11 : pluckerChunk 184 58 58 27 242 6 29 cML_w15OpeningGeometryArithmetic7045_49 rIL_w15OpeningGeometryArithmetic7045_49 896 14 0 12802595 616228262 = (12802595, 616228262) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_49 : pluckerUGFast 184 58 58 27 242 6 = (12802595, 616228262) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_49 root_w15OpeningGeometryArithmetic7045_49 cm_w15OpeningGeometryArithmetic7045_49 rl_w15OpeningGeometryArithmetic7045_49
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_49_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_49_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_49_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_49_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_49_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_49_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_49_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_49_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_49_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_49_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_49_10]
  exact w15OpeningGeometryArithmetic7045_49_11

private theorem w15OpeningGeometryArithmetic7045_50_0 : triRankChunk 129 55 55 26 70 107 0 = 458985 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_50_1 : triRankChunk 129 55 55 26 70 37 458985 = 3638739 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_50_2 : triRankChunk 129 55 55 26 37 0 3638739 = 4542024 := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_50 : triRankFastB 129 176 55 55 26 = 4542024 := by
  apply triRankFastB_of_chunk
  rw [show 176 + 1 = 70 + 107 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_50_0]
  rw [show 107 = 70 + 37 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_50_1]
  exact w15OpeningGeometryArithmetic7045_50_2

private def cML_w15OpeningGeometryArithmetic7045_51 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_w15OpeningGeometryArithmetic7045_51 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 674, 718, 762, 807]
private theorem cMF_w15OpeningGeometryArithmetic7045_51 : cFastB 55 55 26 231 55 55 = 810 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_51 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_51 : buildCMid 55 55 26 231 (nmin (176 + 1) 55) 0 = cML_w15OpeningGeometryArithmetic7045_51 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_51 : buildRInf 28 810 200 1 = rIL_w15OpeningGeometryArithmetic7045_51 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_51_0 : pluckerChunk 176 55 55 26 231 28 28 cML_w15OpeningGeometryArithmetic7045_51 rIL_w15OpeningGeometryArithmetic7045_51 810 26 260 0 0 = (236649, 7296897) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_51_1 : pluckerChunk 176 55 55 26 231 28 28 cML_w15OpeningGeometryArithmetic7045_51 rIL_w15OpeningGeometryArithmetic7045_51 810 26 234 236649 7296897 = (1593693, 52685025) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_51_2 : pluckerChunk 176 55 55 26 231 28 28 cML_w15OpeningGeometryArithmetic7045_51 rIL_w15OpeningGeometryArithmetic7045_51 810 26 208 1593693 52685025 = (3783596, 150483322) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_51_3 : pluckerChunk 176 55 55 26 231 28 28 cML_w15OpeningGeometryArithmetic7045_51 rIL_w15OpeningGeometryArithmetic7045_51 810 26 182 3783596 150483322 = (5445620, 267397431) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_51_4 : pluckerChunk 176 55 55 26 231 28 28 cML_w15OpeningGeometryArithmetic7045_51 rIL_w15OpeningGeometryArithmetic7045_51 810 26 156 5445620 267397431 = (6560084, 374640008) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_51_5 : pluckerChunk 176 55 55 26 231 28 28 cML_w15OpeningGeometryArithmetic7045_51 rIL_w15OpeningGeometryArithmetic7045_51 810 26 130 6560084 374640008 = (7127244, 443766561) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_51_6 : pluckerChunk 176 55 55 26 231 28 28 cML_w15OpeningGeometryArithmetic7045_51 rIL_w15OpeningGeometryArithmetic7045_51 810 26 104 7127244 443766561 = (7229818, 458741316) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_51_7 : pluckerChunk 176 55 55 26 231 28 28 cML_w15OpeningGeometryArithmetic7045_51 rIL_w15OpeningGeometryArithmetic7045_51 810 26 78 7229818 458741316 = (7229818, 458741316) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_51_8 : pluckerChunk 176 55 55 26 231 28 28 cML_w15OpeningGeometryArithmetic7045_51 rIL_w15OpeningGeometryArithmetic7045_51 810 26 52 7229818 458741316 = (7229818, 458741316) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_51_9 : pluckerChunk 176 55 55 26 231 28 28 cML_w15OpeningGeometryArithmetic7045_51 rIL_w15OpeningGeometryArithmetic7045_51 810 26 26 7229818 458741316 = (7229818, 458741316) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_51_10 : pluckerChunk 176 55 55 26 231 28 28 cML_w15OpeningGeometryArithmetic7045_51 rIL_w15OpeningGeometryArithmetic7045_51 810 26 0 7229818 458741316 = (7229818, 458741316) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_51 : pluckerUGFast 176 55 55 26 231 28 = (7229818, 458741316) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_51 root_w15OpeningGeometryArithmetic7045_51 cm_w15OpeningGeometryArithmetic7045_51 rl_w15OpeningGeometryArithmetic7045_51
  rw [show 55 + 231 = 26 + 260 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_51_0]
  rw [show 260 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_51_1]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_51_2]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_51_3]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_51_4]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_51_5]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_51_6]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_51_7]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_51_8]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_51_9]
  exact w15OpeningGeometryArithmetic7045_51_10

private def cML_w15OpeningGeometryArithmetic7045_52 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_w15OpeningGeometryArithmetic7045_52 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783]
private theorem cMF_w15OpeningGeometryArithmetic7045_52 : cFastB 55 55 26 231 55 55 = 810 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_52 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_52 : buildCMid 55 55 26 231 (nmin (176 + 1) 55) 0 = cML_w15OpeningGeometryArithmetic7045_52 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_52 : buildRInf 13 810 200 1 = rIL_w15OpeningGeometryArithmetic7045_52 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_52_0 : pluckerChunk 176 55 55 26 231 13 28 cML_w15OpeningGeometryArithmetic7045_52 rIL_w15OpeningGeometryArithmetic7045_52 810 26 260 0 0 = (262584, 4157292) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_52_1 : pluckerChunk 176 55 55 26 231 13 28 cML_w15OpeningGeometryArithmetic7045_52 rIL_w15OpeningGeometryArithmetic7045_52 810 26 234 262584 4157292 = (1784988, 32217135) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_52_2 : pluckerChunk 176 55 55 26 231 13 28 cML_w15OpeningGeometryArithmetic7045_52 rIL_w15OpeningGeometryArithmetic7045_52 810 26 208 1784988 32217135 = (4316623, 103956715) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_52_3 : pluckerChunk 176 55 55 26 231 13 28 cML_w15OpeningGeometryArithmetic7045_52 rIL_w15OpeningGeometryArithmetic7045_52 810 26 182 4316623 103956715 = (6340358, 211312994) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_52_4 : pluckerChunk 176 55 55 26 231 13 28 cML_w15OpeningGeometryArithmetic7045_52 rIL_w15OpeningGeometryArithmetic7045_52 810 26 156 6340358 211312994 = (7816534, 327806683) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_52_5 : pluckerChunk 176 55 55 26 231 13 28 cML_w15OpeningGeometryArithmetic7045_52 rIL_w15OpeningGeometryArithmetic7045_52 810 26 130 7816534 327806683 = (8745150, 424964744) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_52_6 : pluckerChunk 176 55 55 26 231 13 28 cML_w15OpeningGeometryArithmetic7045_52 rIL_w15OpeningGeometryArithmetic7045_52 810 26 104 8745150 424964744 = (9134316, 475425561) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_52_7 : pluckerChunk 176 55 55 26 231 13 28 cML_w15OpeningGeometryArithmetic7045_52 rIL_w15OpeningGeometryArithmetic7045_52 810 26 78 9134316 475425561 = (9173766, 481453951) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_52_8 : pluckerChunk 176 55 55 26 231 13 28 cML_w15OpeningGeometryArithmetic7045_52 rIL_w15OpeningGeometryArithmetic7045_52 810 26 52 9173766 481453951 = (9173766, 481453951) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_52_9 : pluckerChunk 176 55 55 26 231 13 28 cML_w15OpeningGeometryArithmetic7045_52 rIL_w15OpeningGeometryArithmetic7045_52 810 26 26 9173766 481453951 = (9173766, 481453951) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_52_10 : pluckerChunk 176 55 55 26 231 13 28 cML_w15OpeningGeometryArithmetic7045_52 rIL_w15OpeningGeometryArithmetic7045_52 810 26 0 9173766 481453951 = (9173766, 481453951) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_52 : pluckerUGFast 176 55 55 26 231 13 = (9173766, 481453951) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_52 root_w15OpeningGeometryArithmetic7045_52 cm_w15OpeningGeometryArithmetic7045_52 rl_w15OpeningGeometryArithmetic7045_52
  rw [show 55 + 231 = 26 + 260 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_52_0]
  rw [show 260 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_52_1]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_52_2]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_52_3]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_52_4]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_52_5]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_52_6]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_52_7]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_52_8]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_52_9]
  exact w15OpeningGeometryArithmetic7045_52_10

private theorem w15OpeningGeometryArithmetic7045_53_0 : triRankChunk 128 54 54 25 70 106 0 = 434258 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_53_1 : triRankChunk 128 54 54 25 70 36 434258 = 3491084 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_53_2 : triRankChunk 128 54 54 25 36 0 3491084 = 4323214 := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_53 : triRankFastB 128 175 54 54 25 = 4323214 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 70 + 106 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_53_0]
  rw [show 106 = 70 + 36 by decide, triRankChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_53_1]
  exact w15OpeningGeometryArithmetic7045_53_2

end Koala7000.MiddleBanks

end BundlePiece8

section BundlePiece9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w15OpeningGeometryArithmetic7045_54 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_w15OpeningGeometryArithmetic7045_54 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762]
private theorem cMF_w15OpeningGeometryArithmetic7045_54 : cFastB 54 54 25 229 54 54 = 780 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_54 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_54 : buildCMid 54 54 25 229 (nmin (175 + 1) 54) 0 = cML_w15OpeningGeometryArithmetic7045_54 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_54 : buildRInf 22 780 200 1 = rIL_w15OpeningGeometryArithmetic7045_54 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_54_0 : pluckerChunk 175 54 54 25 229 22 27 cML_w15OpeningGeometryArithmetic7045_54 rIL_w15OpeningGeometryArithmetic7045_54 780 26 257 0 0 = (245294, 6091518) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_54_1 : pluckerChunk 175 54 54 25 229 22 27 cML_w15OpeningGeometryArithmetic7045_54 rIL_w15OpeningGeometryArithmetic7045_54 780 26 231 245294 6091518 = (1657458, 44842587) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_54_2 : pluckerChunk 175 54 54 25 229 22 27 cML_w15OpeningGeometryArithmetic7045_54 rIL_w15OpeningGeometryArithmetic7045_54 780 26 205 1657458 44842587 = (3872304, 131750576) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_54_3 : pluckerChunk 175 54 54 25 229 22 27 cML_w15OpeningGeometryArithmetic7045_54 rIL_w15OpeningGeometryArithmetic7045_54 780 26 179 3872304 131750576 = (5570338, 242140856) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_54_4 : pluckerChunk 175 54 54 25 229 22 27 cML_w15OpeningGeometryArithmetic7045_54 rIL_w15OpeningGeometryArithmetic7045_54 780 26 153 5570338 242140856 = (6741092, 348554904) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_54_5 : pluckerChunk 175 54 54 25 229 22 27 cML_w15OpeningGeometryArithmetic7045_54 rIL_w15OpeningGeometryArithmetic7045_54 780 26 127 6741092 348554904 = (7384571, 423574348) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_54_6 : pluckerChunk 175 54 54 25 229 22 27 cML_w15OpeningGeometryArithmetic7045_54 rIL_w15OpeningGeometryArithmetic7045_54 780 26 101 7384571 423574348 = (7544895, 446196920) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_54_7 : pluckerChunk 175 54 54 25 229 22 27 cML_w15OpeningGeometryArithmetic7045_54 rIL_w15OpeningGeometryArithmetic7045_54 780 26 75 7544895 446196920 = (7545461, 446291866) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_54_8 : pluckerChunk 175 54 54 25 229 22 27 cML_w15OpeningGeometryArithmetic7045_54 rIL_w15OpeningGeometryArithmetic7045_54 780 26 49 7545461 446291866 = (7545461, 446291866) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_54_9 : pluckerChunk 175 54 54 25 229 22 27 cML_w15OpeningGeometryArithmetic7045_54 rIL_w15OpeningGeometryArithmetic7045_54 780 26 23 7545461 446291866 = (7545461, 446291866) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_54_10 : pluckerChunk 175 54 54 25 229 22 27 cML_w15OpeningGeometryArithmetic7045_54 rIL_w15OpeningGeometryArithmetic7045_54 780 23 0 7545461 446291866 = (7545461, 446291866) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_54 : pluckerUGFast 175 54 54 25 229 22 = (7545461, 446291866) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_54 root_w15OpeningGeometryArithmetic7045_54 cm_w15OpeningGeometryArithmetic7045_54 rl_w15OpeningGeometryArithmetic7045_54
  rw [show 54 + 229 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_54_0]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_54_1]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_54_2]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_54_3]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_54_4]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_54_5]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_54_6]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_54_7]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_54_8]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_54_9]
  exact w15OpeningGeometryArithmetic7045_54_10

private def cML_w15OpeningGeometryArithmetic7045_55 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_w15OpeningGeometryArithmetic7045_55 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762]
private theorem cMF_w15OpeningGeometryArithmetic7045_55 : cFastB 54 54 25 229 54 54 = 780 := by decide +kernel
private theorem root_w15OpeningGeometryArithmetic7045_55 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem cm_w15OpeningGeometryArithmetic7045_55 : buildCMid 54 54 25 229 (nmin (175 + 1) 54) 0 = cML_w15OpeningGeometryArithmetic7045_55 := by decide +kernel
private theorem rl_w15OpeningGeometryArithmetic7045_55 : buildRInf 19 780 200 1 = rIL_w15OpeningGeometryArithmetic7045_55 := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_55_0 : pluckerChunk 175 54 54 25 229 19 27 cML_w15OpeningGeometryArithmetic7045_55 rIL_w15OpeningGeometryArithmetic7045_55 780 26 257 0 0 = (250481, 5468784) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_55_1 : pluckerChunk 175 54 54 25 229 19 27 cML_w15OpeningGeometryArithmetic7045_55 rIL_w15OpeningGeometryArithmetic7045_55 780 26 231 250481 5468784 = (1695717, 40787268) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_55_2 : pluckerChunk 175 54 54 25 229 19 27 cML_w15OpeningGeometryArithmetic7045_55 rIL_w15OpeningGeometryArithmetic7045_55 780 26 205 1695717 40787268 = (3976019, 122879165) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_55_3 : pluckerChunk 175 54 54 25 229 19 27 cML_w15OpeningGeometryArithmetic7045_55 rIL_w15OpeningGeometryArithmetic7045_55 780 26 179 3976019 122879165 = (5741471, 231749225) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_55_4 : pluckerChunk 175 54 54 25 229 19 27 cML_w15OpeningGeometryArithmetic7045_55 rIL_w15OpeningGeometryArithmetic7045_55 780 26 153 5741471 231749225 = (6979643, 340148789) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_55_5 : pluckerChunk 175 54 54 25 229 19 27 cML_w15OpeningGeometryArithmetic7045_55 rIL_w15OpeningGeometryArithmetic7045_55 780 26 127 6979643 340148789 = (7690535, 420659241) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_55_6 : pluckerChunk 175 54 54 25 229 19 27 cML_w15OpeningGeometryArithmetic7045_55 rIL_w15OpeningGeometryArithmetic7045_55 780 26 101 7690535 420659241 = (7902638, 449930451) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_55_7 : pluckerChunk 175 54 54 25 229 19 27 cML_w15OpeningGeometryArithmetic7045_55 rIL_w15OpeningGeometryArithmetic7045_55 780 26 75 7902638 449930451 = (7906264, 450520540) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_55_8 : pluckerChunk 175 54 54 25 229 19 27 cML_w15OpeningGeometryArithmetic7045_55 rIL_w15OpeningGeometryArithmetic7045_55 780 26 49 7906264 450520540 = (7906264, 450520540) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_55_9 : pluckerChunk 175 54 54 25 229 19 27 cML_w15OpeningGeometryArithmetic7045_55 rIL_w15OpeningGeometryArithmetic7045_55 780 26 23 7906264 450520540 = (7906264, 450520540) := by decide +kernel
private theorem w15OpeningGeometryArithmetic7045_55_10 : pluckerChunk 175 54 54 25 229 19 27 cML_w15OpeningGeometryArithmetic7045_55 rIL_w15OpeningGeometryArithmetic7045_55 780 23 0 7906264 450520540 = (7906264, 450520540) := by decide +kernel
theorem w15OpeningGeometryArithmetic7045_55 : pluckerUGFast 175 54 54 25 229 19 = (7906264, 450520540) := by
  apply pluckerUGFast_of_chunk cMF_w15OpeningGeometryArithmetic7045_55 root_w15OpeningGeometryArithmetic7045_55 cm_w15OpeningGeometryArithmetic7045_55 rl_w15OpeningGeometryArithmetic7045_55
  rw [show 54 + 229 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_55_0]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_55_1]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_55_2]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_55_3]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_55_4]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_55_5]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_55_6]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_55_7]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_55_8]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w15OpeningGeometryArithmetic7045_55_9]
  exact w15OpeningGeometryArithmetic7045_55_10

end Koala7000.MiddleBanks

end BundlePiece9
